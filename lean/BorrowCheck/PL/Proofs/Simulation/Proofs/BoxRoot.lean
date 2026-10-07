module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.VState

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Boxing the pending root (`Rv-New`)

The pending block `φ` of the root becomes the (actual) box block; the new pending
root holds the box, whose fresh PL block holds the pointer to `φ`. -/

variable {D : BC.DeclCtx}

theorem Values.boxes_of_mem {w : LLBC.Value} {vs : List LLBC.Value} (hw : w ∈ vs) :
    ∀ b ∈ w.boxes, b ∈ LLBC.Values.boxes vs := by
  induction vs with
  | nil => cases hw
  | cons u us ih =>
      intro b hb
      simp only [LLBC.Values.boxes, List.mem_append]
      rcases List.mem_cons.mp hw with h | h
      · subst h
        exact .inl hb
      · exact .inr (ih h b hb)

theorem Read.boxes_sub {v w : LLBC.Value} {P : LLBC.PathElems} (h : LLBC.Read v P w) :
    ∀ b ∈ w.boxes, b ∈ v.boxes := by
  induction h with
  | base _ hw =>
      subst hw
      exact fun _ h => h
  | derefBox hv _ _ ih =>
      subst hv
      intro b hb
      simp only [LLBC.Value.boxes, List.mem_cons]
      exact .inr (ih b hb)
  | mutBorrow hv _ _ ih | shrLoan hv _ _ ih | cyclicMutBorrow hv _ _ ih | resLoan hv _ _ ih
  | cyclicResLoan hv _ _ ih =>
      subst hv
      intro b hb
      simp only [LLBC.Value.boxes]
      exact ih b hb
  | fieldTuple hv hf _ _ ih | fieldAdt hv hf _ _ ih =>
      subst hv
      intro b hb
      simp only [LLBC.Value.boxes]
      exact Values.boxes_of_mem (List.mem_of_getElem? hf) b (ih b hb)

theorem EnvRead.box_mem {Ω : LLBC.Env} {ρ : LLBC.Path} {b : LLBC.BoxId} {v : LLBC.Value}
    (h : LLBC.EnvRead Ω ρ (.box b v)) : b ∈ Ω.boxSet := by
  cases h with
  | base hl hr =>
      obtain ⟨b', hb⟩ := Env.lookup_mem_bindings hl
      unfold LLBC.Env.boxSet
      exact List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨_, hb,
        Read.boxes_sub hr b (by simp [LLBC.Value.boxes])⟩)

/-- Old path ↦ new path: the root's subtree moves below the box. -/
def bf (ρ : LLBC.Path) : LLBC.Path := if ρ.pos = 0 then ⟨0, .deref :: ρ.projs⟩ else ρ

theorem bf_zero (X : LLBC.PathElems) : bf ⟨0, X⟩ = ⟨0, .deref :: X⟩ := rfl

theorem bf_shift (ρ : LLBC.Path) : bf (shift ρ) = shift ρ := by
  unfold bf
  exact if_neg (Nat.succ_ne_zero _)

theorem bf_snoc (ρ : LLBC.Path) (e : LLBC.PathElem) : bf (ρ ++ [e]) = bf ρ ++ [e] := by
  obtain ⟨i, X⟩ := ρ
  cases i with
  | zero => rfl
  | succ i =>
      show bf (shift ((⟨i, X⟩ : LLBC.Path) ++ [e])) = bf (shift ⟨i, X⟩) ++ [e]
      rw [bf_shift, bf_shift]
      rfl

theorem bf_inj {a c : LLBC.Path} (h : bf a = bf c) : a = c := by
  obtain ⟨i, X⟩ := a
  obtain ⟨j, Y⟩ := c
  cases i with
  | zero =>
      cases j with
      | zero =>
          rw [bf_zero, bf_zero] at h
          cases h
          rfl
      | succ j =>
          rw [bf_zero, show (⟨j + 1, Y⟩ : LLBC.Path) = shift ⟨j, Y⟩ from rfl, bf_shift] at h
          cases h
  | succ i =>
      cases j with
      | zero =>
          rw [bf_zero, show (⟨i + 1, X⟩ : LLBC.Path) = shift ⟨i, X⟩ from rfl, bf_shift] at h
          cases h
      | succ j =>
          rw [show (⟨i + 1, X⟩ : LLBC.Path) = shift ⟨i, X⟩ from rfl,
            show (⟨j + 1, Y⟩ : LLBC.Path) = shift ⟨j, Y⟩ from rfl, bf_shift, bf_shift] at h
          exact h

theorem bf_ne_root (ρ : LLBC.Path) : bf ρ ≠ ⟨0, []⟩ := by
  obtain ⟨i, X⟩ := ρ
  cases i with
  | zero =>
      rw [bf_zero]
      intro h
      cases h
  | succ i =>
      rw [show (⟨i + 1, X⟩ : LLBC.Path) = shift ⟨i, X⟩ from rfl, bf_shift]
      intro h
      cases h

section Box

variable {Ω : LLBC.Env} {tmp : String} {w : LLBC.Value} {b : LLBC.BoxId}

theorem readBox_inv {X : LLBC.PathElems} {x : LLBC.Value} (h : LLBC.Read (.box b w) X x) :
    (X = [] ∧ x = .box b w) ∨ ∃ X', X = .deref :: X' ∧ LLBC.Read w X' x := by
  cases h with
  | base hX hx => exact .inl ⟨hX, hx⟩
  | derefBox hv hX hQ =>
      cases hv
      exact .inr ⟨_, hX, hQ⟩
  | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv | cyclicResLoan hv
  | fieldTuple hv | fieldAdt hv => cases hv

theorem boxRead_cases {ρ : LLBC.Path} {x : LLBC.Value}
    (h : LLBC.EnvRead (Ω.cons (.named tmp) (.box b w)) ρ x) :
    (ρ = ⟨0, []⟩ ∧ x = .box b w) ∨
      ∃ ρ₀, ρ = bf ρ₀ ∧ LLBC.EnvRead (Ω.cons (.named tmp) w) ρ₀ x := by
  rcases EnvRead.cons_cases h with ⟨X, rfl, hX⟩ | ⟨ρ₀, rfl, h₀⟩
  · rcases readBox_inv hX with ⟨rfl, rfl⟩ | ⟨X', rfl, hX'⟩
    · exact .inl ⟨rfl, rfl⟩
    · exact .inr ⟨⟨0, X'⟩, rfl, EnvRead.cons_zero.mpr hX'⟩
  · exact .inr ⟨shift ρ₀, (bf_shift ρ₀).symm, h₀.shift⟩

theorem boxRead_fwd {ρ₀ : LLBC.Path} {x : LLBC.Value}
    (h : LLBC.EnvRead (Ω.cons (.named tmp) w) ρ₀ x) :
    LLBC.EnvRead (Ω.cons (.named tmp) (.box b w)) (bf ρ₀) x := by
  rcases EnvRead.cons_cases h with ⟨X, rfl, hX⟩ | ⟨ρ₁, rfl, h₁⟩
  · rw [bf_zero]
    exact EnvRead.cons_zero.mpr (.derefBox rfl rfl hX)
  · rw [bf_shift]
    exact h₁.shift

end Box

section BoxInv

variable {Ω : LLBC.Env} {tmp : String} {w : LLBC.Value} {b : LLBC.BoxId}

theorem boxFresh_read (hb : b ∉ Ω.boxSet ∪ w.boxSet) {ρ₀ : LLBC.Path} {x : LLBC.Value}
    (h : LLBC.EnvRead (Ω.cons (.named tmp) w) ρ₀ (.box b x)) : False := by
  rcases EnvRead.cons_cases h with ⟨X, _, hX⟩ | ⟨ρ₁, _, h₁⟩
  · exact hb (Finset.mem_union_right _ (List.mem_toFinset.mpr
      (Read.boxes_sub hX b (by simp [LLBC.Value.boxes]))))
  · exact hb (Finset.mem_union_left _ (EnvRead.box_mem h₁))

theorem EnvInv.boxWrap (h : EnvInv D (Ω.cons (.named tmp) w)) (hb : b ∉ Ω.boxSet ∪ w.boxSet) :
    EnvInv D (Ω.cons (.named tmp) (.box b w)) where
  layoutWf b' u hm := by
    simp only [LLBC.Env.cons, LLBC.Env.bindings, List.filterMap_cons, List.mem_cons,
      Prod.mk.injEq] at hm
    rcases hm with ⟨_, rfl⟩ | hm
    · have hw : LayoutWf D w := h.layoutWf (.named tmp) w (by
        simp [LLBC.Env.cons, LLBC.Env.bindings])
      obtain ⟨τ, hτ⟩ : ∃ τ, w.layout D = some τ := by
        cases hw with
        | intro hl _ _ => exact hl
      refine .intro ⟨.box τ, by simp [LLBC.Value.layout, hτ]⟩ (fun u hu => ?_) trivial
      simp only [children, List.mem_singleton] at hu
      subst hu
      exact hw
    · exact h.layoutWf b' u (by
        simp only [LLBC.Env.cons, LLBC.Env.bindings, List.filterMap_cons, List.mem_cons]
        exact .inr hm)
  loanUnique ρ ρ' v v' ℓ hr hr' hl hl' := by
    rcases boxRead_cases hr with ⟨_, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
    · cases hl
    rcases boxRead_cases hr' with ⟨_, rfl⟩ | ⟨ρ₀', rfl, h₀'⟩
    · cases hl'
    rw [h.loanUnique _ _ v v' ℓ h₀ h₀' hl hl']
  exclusiveUnique ρ ρ' v v' ℓ hr hr' hl hl' := by
    rcases boxRead_cases hr with ⟨_, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
    · cases hl
    rcases boxRead_cases hr' with ⟨_, rfl⟩ | ⟨ρ₀', rfl, h₀'⟩
    · cases hl'
    rw [h.exclusiveUnique _ _ v v' ℓ h₀ h₀' hl hl']
  exclusiveLoanLinked ρ v_l ℓ hr hl := by
    rcases boxRead_cases hr with ⟨_, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
    · cases hl
    obtain ⟨ρ', v_b, hb', hlink⟩ := h.exclusiveLoanLinked _ v_l ℓ h₀ hl
    exact ⟨_, v_b, boxRead_fwd hb', hlink⟩
  exclusiveLinked ρ v_b ℓ hr hl := by
    rcases boxRead_cases hr with ⟨_, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
    · cases hl
    obtain ⟨ρ', v_l, hl', hlink⟩ := h.exclusiveLinked _ v_b ℓ h₀ hl
    exact ⟨_, v_l, boxRead_fwd hl', hlink⟩
  shrBorrowLoan ρ_b ρ_l ℓ τ v_l hsb hl hloan := by
    rcases boxRead_cases hsb with ⟨_, he⟩ | ⟨ρ₀, rfl, h₀⟩
    · cases he
    rcases boxRead_cases hl with ⟨_, rfl⟩ | ⟨ρ₀', rfl, h₀'⟩
    · cases hloan
    exact h.shrBorrowLoan _ _ ℓ τ v_l h₀ h₀' hloan
  boxUnique ρ ρ' id_box v w' hr hr' := by
    rcases boxRead_cases hr with ⟨rfl, he⟩ | ⟨ρ₀, rfl, h₀⟩
    · cases he
      rcases boxRead_cases hr' with ⟨rfl, _⟩ | ⟨ρ₀', rfl, h₀'⟩
      · rfl
      · exact (boxFresh_read hb h₀').elim
    · rcases boxRead_cases hr' with ⟨rfl, he'⟩ | ⟨ρ₀', rfl, h₀'⟩
      · cases he'
        exact (boxFresh_read hb h₀).elim
      · rw [h.boxUnique _ _ id_box v w' h₀ h₀']
  acyclic ℓ k hd := by
    have key : ∀ ℓ₁ ℓ₂ k', BorrowDep (Ω.cons (.named tmp) (.box b w)) ℓ₁ ℓ₂ k' →
        BorrowDep (Ω.cons (.named tmp) w) ℓ₁ ℓ₂ k' := by
      intro ℓ₁ ℓ₂ k' hd'
      induction hd' with
      | borrow hread hcur hpath hex hk =>
          rcases boxRead_cases hread with ⟨_, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
          · cases hcur
          · exact .borrow h₀ hcur hpath hex hk
      | loan hread hcur hpath hex hk =>
          rcases boxRead_cases hread with ⟨_, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
          · cases hcur
          · exact .loan h₀ hcur hpath hex hk
      | trans _ _ hn ih₁ ih₂ => exact .trans ih₁ ih₂ hn
    exact h.acyclic ℓ k (key ℓ ℓ k hd)

end BoxInv

section BoxSep

variable {Ω : LLBC.Env} {tmp : String} {w : LLBC.Value} {b : LLBC.BoxId} {σ : IdSubst}
  {φ φ' : BlockId} {Ω_l : Env}

/-- σ with the new box `b` stored in the block `φ`. -/
def boxσ (σ : IdSubst) (b : LLBC.BoxId) (φ : BlockId)
    (hσ : ∀ b' i, σ.box b' = some i → i ≠ φ) : IdSubst where
  box b' := open Classical in if b' = b then some φ else σ.box b'
  loan := σ.loan
  box_inj b₁ b₂ i h₁ h₂ := by
    by_cases e₁ : b₁ = b
    · by_cases e₂ : b₂ = b
      · rw [e₁, e₂]
      · rw [if_pos e₁] at h₁
        rw [if_neg e₂] at h₂
        cases h₁
        exact absurd rfl (hσ _ _ h₂)
    · by_cases e₂ : b₂ = b
      · rw [if_neg e₁] at h₁
        rw [if_pos e₂] at h₂
        cases h₂
        exact absurd rfl (hσ _ _ h₁)
      · rw [if_neg e₁] at h₁
        rw [if_neg e₂] at h₂
        exact σ.box_inj _ _ _ h₁ h₂

theorem boxRead_bwd {ρ₀ : LLBC.Path} {x : LLBC.Value}
    (h : LLBC.EnvRead (Ω.cons (.named tmp) (.box b w)) (bf ρ₀) x) :
    LLBC.EnvRead (Ω.cons (.named tmp) w) ρ₀ x := by
  rcases boxRead_cases h with ⟨he, _⟩ | ⟨ρ₁, he, h₁⟩
  · exact absurd he (bf_ne_root ρ₀)
  · rw [bf_inj he]
    exact h₁

theorem boxLoc_cases (hb : b ∉ Ω.boxSet ∪ w.boxSet) (hσ : ∀ b' i, σ.box b' = some i → i ≠ φ)
    {ρ : LLBC.Path} {q : Path}
    (hl : Loc (.binding tmp φ' :: Ω_l) (Ω.cons (.named tmp) (.box b w)) (boxσ σ b φ hσ) ρ q) :
    (ρ = ⟨0, []⟩ ∧ q = ⟨φ', []⟩) ∨
      ∃ ρ₀, ρ = bf ρ₀ ∧ Loc (.binding tmp φ :: Ω_l) (Ω.cons (.named tmp) w) σ ρ₀ q := by
  induction hl with
  | binder hm hρ hq =>
      subst hρ hq
      cases hm with
      | here h1 _ hi =>
          cases h1
          subst hi
          exact .inl ⟨rfl, rfl⟩
      | frame h1 => cases h1
      | binder h1 h2 hm' hi =>
          cases h1
          cases h2
          subst hi
          exact .inr ⟨shift ⟨_, []⟩, by rw [bf_shift]; rfl,
            .binder (.binder rfl rfl hm' rfl) rfl rfl⟩
      | anon h2 => cases h2
  | loan hread hloan hσ' =>
      rcases boxRead_cases hread with ⟨_, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
      · cases hloan
      · exact .inr ⟨ρ₀, rfl, .loan h₀ hloan hσ'⟩
  | mutBorrow hread hσ' hρ =>
      subst hρ
      rcases boxRead_cases hread with ⟨_, he⟩ | ⟨ρ₀, rfl, h₀⟩
      · cases he
      · exact .inr ⟨_, (bf_snoc _ _).symm, .mutBorrow h₀ hσ' rfl⟩
  | cyclicMutBorrow hread hσ' hρ =>
      subst hρ
      rcases boxRead_cases hread with ⟨_, he⟩ | ⟨ρ₀, rfl, h₀⟩
      · cases he
      · exact .inr ⟨_, (bf_snoc _ _).symm, .cyclicMutBorrow h₀ hσ' rfl⟩
  | @box ρ_b ρ' q' b' v i hread hσb hρ hq =>
      subst hρ hq
      rcases boxRead_cases hread with ⟨rfl, he⟩ | ⟨ρ₀, rfl, h₀⟩
      · cases he
        have hi : i = φ := by
          have : (boxσ σ b φ hσ).box b = some i := hσb
          simp [boxσ] at this
          exact this.symm
        subst hi
        exact .inr ⟨⟨0, []⟩, rfl, .binder (.here rfl rfl rfl) rfl rfl⟩
      · have hne : b' ≠ b := fun he => by
          subst he
          exact boxFresh_read hb h₀
        have hσb' : σ.box b' = some i := by
          have : (boxσ σ b φ hσ).box b' = some i := hσb
          simpa [boxσ, hne] using this
        exact .inr ⟨_, (bf_snoc _ _).symm, .box h₀ hσb' rfl rfl⟩
  | field _ hread hf hρ hq ih =>
      subst hρ hq
      rcases ih with ⟨rfl, _⟩ | ⟨ρ₀, rfl, h₀⟩
      · rcases boxRead_cases hread with ⟨_, rfl⟩ | ⟨ρ₁, he, _⟩
        · rcases hf with ⟨_, he, _⟩ | ⟨_, _, _, _, he, _⟩
          · cases he
          · cases he
        · exact absurd he.symm (bf_ne_root ρ₁)
      · exact .inr ⟨_, (bf_snoc _ _).symm, .field h₀ (boxRead_bwd hread) hf rfl rfl⟩
  | transparentLoan _ hread ht hρ ih =>
      subst hρ
      rcases ih with ⟨rfl, _⟩ | ⟨ρ₀, rfl, h₀⟩
      · rcases boxRead_cases hread with ⟨_, rfl⟩ | ⟨ρ₁, he, _⟩
        · rcases ht with ⟨_, _, he⟩ | ⟨_, _, _, he⟩ | ⟨_, _, _, he⟩
          · cases he
          · cases he
          · cases he
        · exact absurd he.symm (bf_ne_root ρ₁)
      · exact .inr ⟨_, (bf_snoc _ _).symm, .transparentLoan h₀ (boxRead_bwd hread) ht rfl⟩

theorem InPlace.bf {a c : LLBC.Path} {Pi : PathElems}
    (h : InPlace (Ω.cons (.named tmp) w) a Pi c) :
    InPlace (Ω.cons (.named tmp) (.box b w)) (Sim.bf a) Pi (Sim.bf c) := by
  induction h with
  | base hPi hρ =>
      subst hρ
      exact .base hPi rfl
  | field hread hf _ hPi ih =>
      rw [bf_snoc] at ih
      exact .field (boxRead_fwd hread) hf ih hPi
  | transparentLoan hread ht _ ih =>
      rw [bf_snoc] at ih
      exact .transparentLoan (boxRead_fwd hread) ht ih
  | mutLoan hl hb' _ ih =>
      rw [bf_snoc] at ih
      exact .mutLoan (boxRead_fwd hl) (boxRead_fwd hb') ih
  | cyclicMutLoan hl hb' _ ih =>
      rw [bf_snoc] at ih
      exact .cyclicMutLoan (boxRead_fwd hl) (boxRead_fwd hb') ih

theorem boxReach_bwd {ρ : LLBC.Path} (hr : Reach (Ω.cons (.named tmp) (.box b w)) ρ) :
    ρ = ⟨0, []⟩ ∨ ∃ ρ₀, ρ = bf ρ₀ ∧ Reach (Ω.cons (.named tmp) w) ρ₀ := by
  induction hr with
  | @root ρ₁ i x v hget hρ =>
      subst hρ
      cases i with
      | zero => exact .inl rfl
      | succ i =>
          refine .inr ⟨shift ⟨i, []⟩, by rw [bf_shift]; rfl, .root (x := x) (v := v) ?_ rfl⟩
          simpa [LLBC.Env.cons] using hget
  | @child ρ₁ ρ₂ x v' e _ hread hstep he hρ ih =>
      subst hρ
      rcases ih with rfl | ⟨ρ₀, rfl, h₀⟩
      · rcases boxRead_cases hread with ⟨_, rfl⟩ | ⟨ρ₁, he', _⟩
        · rcases readBox_inv hstep with ⟨hX, _⟩ | ⟨X', hX, hX'⟩
          · cases hX
          · cases hX
            cases read_nil_inv hX'
            exact .inr ⟨⟨0, []⟩, rfl, .root (x := tmp) (v := w) (by simp [LLBC.Env.cons]) rfl⟩
        · exact absurd he'.symm (bf_ne_root ρ₁)
      · exact .inr ⟨_, (bf_snoc _ _).symm, .child h₀ (boxRead_bwd hread) hstep he rfl⟩
  | mutLoan _ hread hb' hρ ih =>
      subst hρ
      rcases ih with rfl | ⟨ρ₀, rfl, h₀⟩
      · rcases boxRead_cases hread with ⟨_, he⟩ | ⟨ρ₁, he', _⟩
        · cases he
        · exact absurd he'.symm (bf_ne_root ρ₁)
      · rcases boxRead_cases hb' with ⟨_, he⟩ | ⟨ρ_b, rfl, hb₀⟩
        · cases he
        · exact .inr ⟨_, (bf_snoc _ _).symm, .mutLoan h₀ (boxRead_bwd hread) hb₀ rfl⟩
  | cyclicMutLoan _ hread hb' hρ ih =>
      subst hρ
      rcases ih with rfl | ⟨ρ₀, rfl, h₀⟩
      · rcases boxRead_cases hread with ⟨_, he⟩ | ⟨ρ₁, he', _⟩
        · cases he
        · exact absurd he'.symm (bf_ne_root ρ₁)
      · rcases boxRead_cases hb' with ⟨_, he⟩ | ⟨ρ_b, rfl, hb₀⟩
        · cases he
        · exact .inr ⟨_, (bf_snoc _ _).symm, .cyclicMutLoan h₀ (boxRead_bwd hread) hb₀ rfl⟩
  | shrBorrow _ hread hl hρ ih =>
      subst hρ
      rcases ih with rfl | ⟨ρ₀, rfl, h₀⟩
      · rcases boxRead_cases hread with ⟨_, he⟩ | ⟨ρ₁, he', _⟩
        · cases he
        · exact absurd he'.symm (bf_ne_root ρ₁)
      · rcases boxRead_cases hl with ⟨_, he⟩ | ⟨ρ_l, rfl, hl₀⟩
        · cases he
        · exact .inr ⟨_, (bf_snoc _ _).symm, .shrBorrow h₀ (boxRead_bwd hread) hl₀ rfl⟩
  | resBorrow _ hread hl hρ ih =>
      subst hρ
      rcases ih with rfl | ⟨ρ₀, rfl, h₀⟩
      · rcases boxRead_cases hread with ⟨_, he⟩ | ⟨ρ₁, he', _⟩
        · cases he
        · exact absurd he'.symm (bf_ne_root ρ₁)
      · rcases boxRead_cases hl with ⟨_, he⟩ | ⟨ρ_l, rfl, hl₀⟩
        · cases he
        · exact .inr ⟨_, (bf_snoc _ _).symm, .resBorrow h₀ (boxRead_bwd hread) hl₀ rfl⟩
  | cyclicResBorrow _ hread hl hρ ih =>
      subst hρ
      rcases ih with rfl | ⟨ρ₀, rfl, h₀⟩
      · rcases boxRead_cases hread with ⟨_, he⟩ | ⟨ρ₁, he', _⟩
        · cases he
        · exact absurd he'.symm (bf_ne_root ρ₁)
      · rcases boxRead_cases hl with ⟨_, he⟩ | ⟨ρ_l, rfl, hl₀⟩
        · cases he
        · exact .inr ⟨_, (bf_snoc _ _).symm, .cyclicResBorrow h₀ (boxRead_bwd hread) hl₀ rfl⟩

end BoxSep

theorem VInv.boxWrap {S : State} {tmp : String} {φ : BlockId} {v_l : Value} {Ω : LLBC.Env}
    {w : LLBC.Value}
    (h : VInv D S tmp (S.heap.update φ (.value v_l)) [.binding tmp φ] (Ω.cons (.named tmp) w))
    {b : LLBC.BoxId} (hb : b ∉ Ω.boxSet ∪ w.boxSet) {τ_op : BC.Value} (hτ : v_l.HasLayout D τ_op) :
    ∃ φ', φ' ∉ (S.heap.update φ (.value v_l)).dom ∧
      VInv D ⟨S.heap.update φ (.value v_l), S.env⟩ tmp
        ((S.heap.update φ (.value v_l)).update φ' (.value (.ptr ⟨φ, []⟩ (.box τ_op))))
        [.binding tmp φ'] (Ω.cons (.named tmp) (.box b w)) := by
  obtain ⟨σ, hn⟩ := h.nInv
  have hφS : φ ∉ S.heap.dom := (h.pend tmp φ (List.mem_cons_self ..)).2.1
  set H₀ := S.heap.update φ (.value v_l) with hH₀
  obtain ⟨φ', hφ'⟩ := fresh_block H₀.dom
  have hφφ' : φ ≠ φ' := fun he => hφ' (he ▸ Heap.mem_dom_update.mpr (.inl rfl))
  have hσ : ∀ b' i, σ.box b' = some i → i ≠ φ := fun b' i hbx he =>
    hn.sep.boxFresh b' i tmp hbx (he ▸ List.mem_cons_self ..)
  have hSH : ∀ i, i ∈ S.heap.dom → i ∈ H₀.dom := fun i hi => Heap.mem_dom_update.mpr (.inr hi)
  have henvS : ∀ x i, EnvElem.binding x i ∈ S.env → i ∈ S.heap.dom := h.closed.1
  have hold : ∀ m q, Loc (.binding tmp φ :: S.env) (Ω.cons (.named tmp) w) σ m q →
      q.id_block ≠ φ' := fun m q hl he => hφ' (he ▸ hn.dom m q hl)
  set σ' := boxσ σ b φ hσ with hσ'
  have hsep' : Separated (.binding tmp φ' :: S.env) (Ω.cons (.named tmp) (.box b w)) σ' :=
    { locUnique := fun ρ q q' hl hl' => by
        rcases boxLoc_cases hb hσ hl with ⟨rfl, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
        · rcases boxLoc_cases hb hσ hl' with ⟨_, rfl⟩ | ⟨ρ₁, he, _⟩
          · rfl
          · exact absurd he.symm (bf_ne_root ρ₁)
        · rcases boxLoc_cases hb hσ hl' with ⟨he, _⟩ | ⟨ρ₁, he, h₁⟩
          · exact absurd he (bf_ne_root ρ₀)
          · cases bf_inj he
            exact hn.sep.locUnique _ _ _ h₀ h₁
      inPlace := fun ρa ρb q Pi va vb hla hlb hra hrb hca hcb => by
        rcases boxLoc_cases hb hσ hla with ⟨rfl, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
        · rcases boxLoc_cases hb hσ hlb with ⟨rfl, hq⟩ | ⟨ρ₁, rfl, h₁⟩
          · have hPi : Pi = [] := by
              have := congrArg (fun q : Path => q.projs.length) hq
              simp only at this
              change ([] ++ Pi).length = 0 at this
              exact List.eq_nil_of_length_eq_zero (by simpa using this)
            subst hPi
            exact .base rfl rfl
          · exact absurd rfl (hold _ _ h₁)
        · rcases boxLoc_cases hb hσ hlb with ⟨rfl, hq⟩ | ⟨ρ₁, rfl, h₁⟩
          · exact (hold _ _ h₀ (congrArg Path.id_block hq)).elim
          · exact InPlace.bf (hn.sep.inPlace _ _ q Pi va vb h₀ h₁ (boxRead_bwd hra)
              (boxRead_bwd hrb) hca hcb)
      boxFresh := fun b' i x hbx hm => by
        by_cases hbb : b' = b
        · have hi : i = φ := by
            have : σ'.box b' = some i := hbx
            simp [hσ', boxσ, hbb] at this
            exact this.symm
          subst hi
          rcases List.mem_cons.mp hm with he | hm
          · cases he
            exact hφφ' rfl
          · exact hφS (henvS _ _ hm)
        · have hbx' : σ.box b' = some i := by
            have : σ'.box b' = some i := hbx
            simpa [hσ', boxσ, hbb] using this
          rcases List.mem_cons.mp hm with he | hm
          · cases he
            exact hφ' (hn.boxDom _ _ hbx')
          · exact hn.sep.boxFresh b' i x hbx' (List.mem_cons_of_mem _ hm)
      blocksDistinct := by
        have hnd := hn.sep.blocksDistinct
        change ((EnvElem.binding tmp φ :: S.env).filterMap _).Nodup at hnd
        change ((EnvElem.binding tmp φ' :: S.env).filterMap _).Nodup
        rw [List.filterMap_cons] at hnd ⊢
        refine List.nodup_cons.mpr ⟨fun hm => ?_, (List.nodup_cons.mp hnd).2⟩
        obtain ⟨e, he, hfe⟩ := List.mem_filterMap.mp hm
        cases e with
        | binding y j =>
            cases hfe
            exact hφ' (hSH _ (henvS _ _ he))
        | frame => cases hfe }
  have henv' := EnvInv.boxWrap hn.env hb
  have hlay := hn.rootLay
  have hrel' : ∀ n, EnvRel D (H₀.update φ' (.value (.ptr ⟨φ, []⟩ (.box τ_op))))
      (Ω.cons (.named tmp) (.box b w)) σ' n (.binding tmp φ' :: S.env)
      (Ω.cons (.named tmp) (.box b w)) := by
    refine EnvRel.ofLocal henv' (.binder ((hn.rel 1).aligned.uncons) rfl rfl) ?_
    intro ρ q hr hl
    rcases boxLoc_cases hb hσ hl with ⟨rfl, rfl⟩ | ⟨ρ₀, rfl, h₀⟩
    · refine ⟨.box b w, _, root_read Ω tmp _, .base rfl (Heap.lookup_update_self _ _ _)
        (.empty rfl rfl), ?_, φ, _, v_l, rfl, by simp [hσ', boxσ], ?_⟩
      · obtain ⟨τl, τw, hl₁, hw₁, hc⟩ := hlay
        rw [hτ] at hl₁
        cases hl₁
        exact ⟨.box τ_op, .box τw, by simp [Value.layout], by simp [LLBC.Value.layout, hw₁],
          .box rfl rfl hc⟩
      · exact (HeapRead.update_fresh hφ' (.base rfl (Heap.lookup_update_self _ _ _)
          (.empty rfl rfl)))
    · rcases boxReach_bwd hr with he | ⟨ρ₁, he, hr₁⟩
      · exact absurd he (bf_ne_root ρ₀)
      cases bf_inj he
      obtain ⟨u, x, hu, hx, hok, _⟩ := Reach.localOK hn.env hn.sep hn.rel hr₁ h₀
      refine ⟨u, x, boxRead_fwd hu, HeapRead.update_fresh hφ' hx, ?_⟩
      refine hok.transportH (R := fun a c => a = c) (.refl rfl) (LayRel.refl u)
        (fun _ _ hp => hp) (fun b' i hbx => ?_) (fun _ _ _ _ _ hb' => ⟨_, _, boxRead_fwd hb'⟩)
        (fun _ _ _ _ _ _ hb' => ⟨_, _, _, boxRead_fwd hb'⟩)
        (fun _ _ _ _ _ _ hl' => ⟨_, _, _, boxRead_fwd hl'⟩)
        (fun _ _ _ _ _ _ hl' => ⟨_, _, _, boxRead_fwd hl'⟩)
        (fun _ _ _ _ _ hsl => ?_) (fun _ _ _ _ _ _ hh => HeapRead.update_fresh hφ' hh)
        (fun _ _ _ _ _ _ _ _ _ hh => HeapRead.update_fresh hφ' hh)
        (fun _ _ _ _ _ _ hh => HeapRead.update_fresh hφ' hh)
        (fun _ _ _ _ _ _ hh => HeapRead.update_fresh hφ' hh)
        (fun _ _ _ _ _ _ hh => HeapRead.update_fresh hφ' hh)
      · have hbb : b' ≠ b := fun he' => by
          subst he'
          obtain ⟨ρ', w', _, hrw⟩ := hn.usedBox _ _ hbx
          exact boxFresh_read hb hrw
        show σ'.box b' = some i
        simpa [hσ', boxσ, hbb] using hbx
      · rcases boxRead_cases hsl with ⟨_, he'⟩ | ⟨ρ₁, rfl, h₁⟩
        · cases he'
        · exact ⟨_, _, h₁⟩
  have hφ'S : φ' ∉ H₀.dom := hφ'
  refine ⟨φ', hφ', ⟨State.Closed.update h.closed φ (.value v_l) (fun v hv => by
      cases hv
      exact h.vals φ v_l (Heap.lookup_update_self _ _ _)), HeapExt.update hφ'S _,
    fun x i hm => ?_, fun hm => by simp at hm, fun i hi => ?_, fun i w' hw' => ?_, henv', σ',
    hsep', hrel'⟩⟩
  · simp only [List.mem_singleton, EnvElem.binding.injEq] at hm
    obtain ⟨rfl, rfl⟩ := hm
    exact ⟨rfl, hφ'S, Heap.mem_dom_update.mpr (.inl rfl)⟩
  · rcases Heap.mem_dom_update.mp hi with rfl | hi
    · exact .inr ⟨tmp, List.mem_singleton_self _⟩
    · exact .inl hi
  · by_cases hi : i = φ'
    · subst hi
      rw [Heap.lookup_update_self] at hw'
      cases hw'
      intro j hj
      simp only [Value.ids_ptr, Finset.mem_singleton] at hj
      subst hj
      exact Heap.mem_dom_update.mpr (.inl rfl)
    · rw [Heap.lookup_update_ne _ _ hi] at hw'
      exact (h.vals i w' hw').trans (hSH)

end BorrowCheck.PL.Sim

end
