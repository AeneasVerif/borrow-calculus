/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.HiddenValidEnd —
  `hidden_constraints_valid(kill(Γ, Α), Ω)` (`doc/Proofs/llbca.typ`, § Lifetime contexts) along
  the lifetime-ending phase of Reorg-EndLifetimes.

  - `HiddenConstraintsValid.killSet`: killing lifetimes keeps the hidden constraints valid (a
    constraint of `kill(Γ, Α)` is one of `Γ`, and the orderings only grow);
  - `HiddenConstraintsValid.of_hcvPositions`: an environment change which keeps every position,
    and at every position the head inspected by `hidden_constraints_valid` (`Value.hcvHead`: the
    initial lifetimes of the mutable borrows and reserved loans, the hidden lists of the ADT
    values, the identifiers of the cyclic values and the initial lifetimes of the cyclic
    reserved values, the shared loans, whose lifetime may only be ended when dead), keeps the
    hidden constraints valid;
  - its instances: a write of a node with the same children and the same head (the
    lifetime-ending rules which only end a lifetime stored in a node), ending the hard shared
    borrows (`Env.endHardShrBorrows`), and the metadata ending (`Env.EndLifetimes`);
  - `ReorgEnd.Checked.hiddenConstraintsValid`: the transport along the ReorgEnd steps.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.CheckedTrace
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.SharedBorrows.EndShrBorrowsLinks
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SameShapeWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnlargePreserve
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.CyclicSetsEq

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Killing lifetimes -/

/-- Every constraint of a lifetime context has a live shorter lifetime. -/
theorem LftCtx.hconstraints_shorter_live {Γ : LftCtx} {c : BC.LftConstraint}
    (hc : c ∈ Γ.hconstraints) : BC.LftLive Γ c.shorter :=
  (Γ.liveValid c (Finset.mem_filter.mp hc).1).1

/-- `hidden_constraints_valid` survives killing lifetimes: a hidden constraint of `kill(Γ, Α)`
    is one of `Γ`, and the orderings of `Γ` hold in `kill(Γ, Α)`. -/
theorem HiddenConstraintsValid.killSet {Γ : LftCtx} {Α : Finset BC.Lifetime} {Ω : Env}
    (h : HiddenConstraintsValid Γ Ω) : HiddenConstraintsValid (Γ.killSet Α) Ω := by
  intro c hc
  have hc' : c ∈ Γ.hconstraints := by
    obtain ⟨hcc, hlong⟩ := Finset.mem_filter.mp hc
    refine Finset.mem_filter.mpr ⟨?_, (Finset.mem_inter.mp hlong).1⟩
    simp only [LftCtx.killSet, BC.LftCtx.killSet, Finset.mem_filter] at hcc
    exact hcc.1
  obtain ⟨π_l, vis, ℓ, ρ, v_l, v, hr, hle, hadt, hlog⟩ := h c hc'
  exact ⟨π_l, vis, ℓ, ρ, v_l, v, hr, hle.killSet_mono Α, hadt,
    hlog.map_le (fun _ hx => hx.killSet_mono Α)⟩

/-! ### The heads inspected by `hidden_constraints_valid` -/

/-- Proof-only: the head of a value as inspected by `hidden_constraints_valid`. -/
inductive HcvHead where
  | mutBorrow (α₀ : Lifetime)
  | resLoan (α₀ : Lifetime)
  | cyclicMutBorrow (ℓ : LoanId)
  | cyclicResLoan (ℓ : LoanId) (β₀ : Lifetime)
  | adt (ηs : List Lifetime)
  | cyclicMutLoan (ℓ : LoanId)
  | cyclicResBorrow (ℓ : LoanId) (β₀ : Lifetime)
  | shrLoan (ρ : Option Lifetime)
  | other

/-- Proof-only: the head of `v` inspected by `hidden_constraints_valid`. -/
def Value.hcvHead : Value → HcvHead
  | .mutBorrow _ α₀ _ _ _ _ => .mutBorrow α₀
  | .resLoan _ _ α₀ _ _ _ _ _ _ _ _ => .resLoan α₀
  | .cyclicMutBorrow ℓ _ _ _ _ _ _ _ => .cyclicMutBorrow ℓ
  | .cyclicResLoan _ ℓ _ β₀ _ _ _ _ => .cyclicResLoan ℓ β₀
  | .adt _ _ _ _ _ _ ηs => .adt ηs
  | .cyclicMutLoan _ ℓ _ _ _ _ => .cyclicMutLoan ℓ
  | .cyclicResBorrow ℓ _ β₀ _ _ _ _ _ => .cyclicResBorrow ℓ β₀
  | .shrLoan _ _ ρ _ => .shrLoan ρ
  | _ => .other

theorem Value.hcvHead_eq_mutBorrow {v : Value} {α₀ : Lifetime}
    (h : v.hcvHead = .mutBorrow α₀) :
    ∃ ℓ α τ_p_0 τ_p c, v = .mutBorrow ℓ α₀ α τ_p_0 τ_p c := by
  cases v with
  | mutBorrow ℓ α₀' α τ_p_0 τ_p c =>
      simp only [Value.hcvHead, HcvHead.mutBorrow.injEq] at h
      subst h
      exact ⟨ℓ, α, τ_p_0, τ_p, c, rfl⟩
  | _ => simp [Value.hcvHead] at h

theorem Value.hcvHead_eq_resLoan {v : Value} {α₀ : Lifetime}
    (h : v.hcvHead = .resLoan α₀) :
    ∃ res ℓ α τ_p c vis β₀ β τ_f τs, v = .resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs := by
  cases v with
  | resLoan res ℓ α₀' α τ_p c vis β₀ β τ_f τs =>
      simp only [Value.hcvHead, HcvHead.resLoan.injEq] at h
      subst h
      exact ⟨res, ℓ, α, τ_p, c, vis, β₀, β, τ_f, τs, rfl⟩
  | _ => simp [Value.hcvHead] at h

theorem Value.hcvHead_eq_cyclicMutBorrow {v : Value} {ℓ : LoanId}
    (h : v.hcvHead = .cyclicMutBorrow ℓ) :
    ∃ Α_c α τ_p_0 τ_p τ_c_0 τ_c c, v = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c := by
  cases v with
  | cyclicMutBorrow ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c c =>
      simp only [Value.hcvHead, HcvHead.cyclicMutBorrow.injEq] at h
      subst h
      exact ⟨Α_c, α, τ_p_0, τ_p, τ_c_0, τ_c, c, rfl⟩
  | _ => simp [Value.hcvHead] at h

theorem Value.hcvHead_eq_cyclicResLoan {v : Value} {ℓ : LoanId} {β₀ : Lifetime}
    (h : v.hcvHead = .cyclicResLoan ℓ β₀) :
    ∃ vis Α_c β τ_f τs c, v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c := by
  cases v with
  | cyclicResLoan vis ℓ' Α_c β₀' β τ_f τs c =>
      simp only [Value.hcvHead, HcvHead.cyclicResLoan.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨vis, Α_c, β, τ_f, τs, c, rfl⟩
  | _ => simp [Value.hcvHead] at h

theorem Value.hcvHead_eq_adt {v : Value} {ηs : List Lifetime}
    (h : v.hcvHead = .adt ηs) :
    ∃ T n cons αs? τs vs, v = .adt T n cons αs? τs vs ηs := by
  cases v with
  | adt T n cons αs? τs vs ηs' =>
      simp only [Value.hcvHead, HcvHead.adt.injEq] at h
      subst h
      exact ⟨T, n, cons, αs?, τs, vs, rfl⟩
  | _ => simp [Value.hcvHead] at h

theorem Value.hcvHead_eq_cyclicMutLoan {v : Value} {ℓ : LoanId}
    (h : v.hcvHead = .cyclicMutLoan ℓ) :
    ∃ vis Α_c α τ_f τs, v = .cyclicMutLoan vis ℓ Α_c α τ_f τs := by
  cases v with
  | cyclicMutLoan vis ℓ' Α_c α τ_f τs =>
      simp only [Value.hcvHead, HcvHead.cyclicMutLoan.injEq] at h
      subst h
      exact ⟨vis, Α_c, α, τ_f, τs, rfl⟩
  | _ => simp [Value.hcvHead] at h

theorem Value.hcvHead_eq_cyclicResBorrow {v : Value} {ℓ : LoanId} {β₀ : Lifetime}
    (h : v.hcvHead = .cyclicResBorrow ℓ β₀) :
    ∃ Α_c β τ_f_0 τ_f τ_p τs, v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs := by
  cases v with
  | cyclicResBorrow ℓ' Α_c β₀' β τ_f_0 τ_f τ_p τs =>
      simp only [Value.hcvHead, HcvHead.cyclicResBorrow.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Α_c, β, τ_f_0, τ_f, τ_p, τs, rfl⟩
  | _ => simp [Value.hcvHead] at h

theorem Value.hcvHead_eq_shrLoan {v : Value} {ρ : Option Lifetime}
    (h : v.hcvHead = .shrLoan ρ) :
    ∃ vis ℓ v_l, v = .shrLoan vis ℓ ρ v_l := by
  cases v with
  | shrLoan vis ℓ ρ' v_l =>
      simp only [Value.hcvHead, HcvHead.shrLoan.injEq] at h
      subst h
      exact ⟨vis, ℓ, v_l, rfl⟩
  | _ => simp [Value.hcvHead] at h

/-- A write strictly below a node keeps its head. -/
theorem Write.hcvHead_eq {v n out : Value} {P : PathElems}
    (h : Write v P n out) (hP : P ≠ []) : v.hcvHead = out.hcvHead := by
  cases h with
  | base hp _ => exact (hP hp).elim
  | var hv _ ho _ | derefBox hv _ ho _ | derefMutBorrow hv _ ho _
  | cyclicMutBorrow hv _ ho _ | virtualMutLoan hv _ ho _
  | fakeMutLoan hv _ ho _ | bot hv _ ho _ | shrLoan hv _ ho _ | activatedResBorrow hv _ ho _
  | resLoan hv _ ho _ | activatedResLoan hv _ ho _ | ghost hv _ ho _ | cyclicResLoan hv _ ho _
  | fieldTuple hv _ _ ho _ | fieldAdt hv _ _ ho _ | ifThenElse hv _ ho _ =>
      subst hv ho
      rfl

/-- Proof-only: the head of a value may change along the lifetime ending only by ending the
    lifetime of a shared loan, when it is dead. -/
def HcvHead.Rel (Γ : BC.LftCtx) (h h' : HcvHead) : Prop :=
  h = h' ∨ ∃ ρ, h = .shrLoan ρ ∧ h' = .shrLoan none ∧ BC.LftDead Γ ρ

theorem HcvHead.Rel.refl {Γ : BC.LftCtx} (h : HcvHead) : HcvHead.Rel Γ h h := .inl rfl

theorem HcvHead.Rel.trans {Γ : BC.LftCtx} {h₁ h₂ h₃ : HcvHead}
    (h₁₂ : HcvHead.Rel Γ h₁ h₂) (h₂₃ : HcvHead.Rel Γ h₂ h₃) : HcvHead.Rel Γ h₁ h₃ := by
  rcases h₁₂ with rfl | ⟨ρ, rfl, rfl, hd⟩
  case inl => exact h₂₃
  case inr =>
    rcases h₂₃ with rfl | ⟨ρ', hρ', rfl, -⟩
    case inl => exact .inr ⟨ρ, rfl, rfl, hd⟩
    case inr =>
      cases hρ'
      exact .inr ⟨ρ, rfl, rfl, hd⟩

/-- The source head of a related pair whose target head is not a shared loan is the target
    head. -/
theorem HcvHead.Rel.eq_of_right {Γ : BC.LftCtx} {h h' : HcvHead} (hr : HcvHead.Rel Γ h h')
    (hne : ∀ ρ, h' ≠ .shrLoan ρ) : h = h' := by
  rcases hr with heq | ⟨ρ, -, rfl, -⟩
  case inl => exact heq
  case inr => exact (hne none rfl).elim

/-- The target head of a related pair whose source head is not a shared loan is the source
    head. -/
theorem HcvHead.Rel.eq_of_left {Γ : BC.LftCtx} {h h' : HcvHead} (hr : HcvHead.Rel Γ h h')
    (hne : ∀ ρ, h ≠ .shrLoan ρ) : h = h' := by
  rcases hr with heq | ⟨ρ, rfl, -, -⟩
  case inl => exact heq
  case inr => exact (hne ρ rfl).elim

/-! ### Changes keeping the positions and the heads -/

/-- Proof-only: `Ω'` has the positions of `Ω`, with related heads. -/
def Env.HcvPositions (Γ : BC.LftCtx) (Ω Ω' : Env) : Prop :=
  (∀ {π : Path} {v : Value}, EnvRead Ω π v →
    ∃ v', EnvRead Ω' π v' ∧ HcvHead.Rel Γ v.hcvHead v'.hcvHead) ∧
  (∀ {π : Path} {v' : Value}, EnvRead Ω' π v' →
    ∃ v, EnvRead Ω π v ∧ HcvHead.Rel Γ v.hcvHead v'.hcvHead)

theorem Env.HcvPositions.refl {Γ : BC.LftCtx} (Ω : Env) : Env.HcvPositions Γ Ω Ω :=
  ⟨fun {_ v} hr => ⟨v, hr, .refl _⟩, fun {_ v} hr => ⟨v, hr, .refl _⟩⟩

theorem Env.HcvPositions.trans {Γ : BC.LftCtx} {Ω₁ Ω₂ Ω₃ : Env}
    (h₁₂ : Env.HcvPositions Γ Ω₁ Ω₂) (h₂₃ : Env.HcvPositions Γ Ω₂ Ω₃) :
    Env.HcvPositions Γ Ω₁ Ω₃ := by
  constructor
  · intro π v hr
    obtain ⟨v₂, hr₂, hh₂⟩ := h₁₂.1 hr
    obtain ⟨v₃, hr₃, hh₃⟩ := h₂₃.1 hr₂
    exact ⟨v₃, hr₃, hh₂.trans hh₃⟩
  · intro π v hr
    obtain ⟨v₂, hr₂, hh₂⟩ := h₂₃.2 hr
    obtain ⟨v₁, hr₁, hh₁⟩ := h₁₂.2 hr₂
    exact ⟨v₁, hr₁, hh₁.trans hh₂⟩

private theorem EnvRead.read_of_append {Ω : Env} {π : Path} {a w : Value} {P : PathElems}
    (ha : EnvRead Ω π a) (hw : EnvRead Ω (π ++ P) w) : Read a P w := by
  obtain ⟨a', ha', hr⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hw
  have he : a' = a := EnvRead.det ha' ha
  subst he
  exact hr

/-- **`hidden_constraints_valid` along a change keeping the positions and the heads.** -/
theorem HiddenConstraintsValid.of_hcvPositions {Γ : LftCtx} {Ω Ω' : Env}
    (hpos : Env.HcvPositions Γ Ω Ω') (h : HiddenConstraintsValid Γ Ω) :
    HiddenConstraintsValid Γ Ω' := by
  intro c hc
  have hlive := LftCtx.hconstraints_shorter_live hc
  obtain ⟨π_l, vis, ℓ, ρ, v_l, v, hr, hle, ⟨T, n, cons, αs?, τs, vs, ηs, rfl, hη⟩, hlog⟩ :=
    h c hc
  let R : Value → Value → Prop := fun a a' => ∃ π, EnvRead Ω π a ∧ EnvRead Ω' π a'
  have hRhead : ∀ {a a' : Value}, R a a' → HcvHead.Rel Γ a.hcvHead a'.hcvHead := by
    intro a a' ⟨π, ha, ha'⟩
    obtain ⟨y, hy, hh⟩ := hpos.1 ha
    have he : y = a' := EnvRead.det hy ha'
    subst he
    exact hh
  have hRread : ∀ {a a' w : Value} {P : PathElems}, R a a' → Read a P w →
      ∃ w', Read a' P w' ∧ R w w' := by
    intro a a' w P ⟨π, ha, ha'⟩ hw
    obtain ⟨w', hw', -⟩ := hpos.1 (ha.append hw)
    exact ⟨w', EnvRead.read_of_append ha' hw', π ++ P, ha.append hw, hw'⟩
  have hRback : ∀ {a a' w' : Value} {P : PathElems}, R a a' → Read a' P w' →
      ∃ w, Read a P w ∧ R w w' := by
    intro a a' w' P ⟨π, ha, ha'⟩ hw'
    obtain ⟨w, hw, -⟩ := hpos.2 (ha'.append hw')
    exact ⟨w, EnvRead.read_of_append ha hw, π ++ P, hw, ha'.append hw'⟩
  have hcond : ∀ {a a' : Value} {P : PathElems}, R a a' →
      HiddenPathConds Γ c.shorter a P → HiddenPathConds Γ c.shorter a' P := by
    intro a a' P hR hP
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro P₁ P₂ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hPe hb
      obtain ⟨w, hw, hRw⟩ := hRback hR hb
      have he := (hRhead hRw).eq_of_right (fun _ h => by cases h)
      obtain ⟨Α', α', τ'_p_0, τ'_p, τ'_c_0, τ'_c, c', rfl⟩ := Value.hcvHead_eq_cyclicMutBorrow he
      exact hP.1 P₁ P₂ ℓ' Α' α' τ'_p_0 τ'_p τ'_c_0 τ'_c c' hPe hw
    · intro P₁ P₂ vis' ℓ' Α_c β₀ β τ_f τs' v_c hPe hb
      obtain ⟨w, hw, hRw⟩ := hRback hR hb
      have he := (hRhead hRw).eq_of_right (fun _ h => by cases h)
      obtain ⟨vis'', Α', β', τ'_f, τs'', c', rfl⟩ := Value.hcvHead_eq_cyclicResLoan he
      exact hP.2.1 P₁ P₂ vis'' ℓ' Α' β₀ β' τ'_f τs'' c' hPe hw
    · intro P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hPe hb
      obtain ⟨w, hw, hRw⟩ := hRback hR hb
      have he := (hRhead hRw).eq_of_right (fun _ h => by cases h)
      obtain ⟨ℓ'', α', τ'_p_0, τ'_p, c', rfl⟩ := Value.hcvHead_eq_mutBorrow he
      exact hP.2.2.1 P₁ P₂ ℓ'' α₀ α' τ'_p_0 τ'_p c' hPe hw
    · intro P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs' hPe hb
      obtain ⟨w, hw, hRw⟩ := hRback hR hb
      have he := (hRhead hRw).eq_of_right (fun _ h => by cases h)
      obtain ⟨res', ℓ'', α', τ'_p, c', vis'', β₀', β', τ'_f, τs'', rfl⟩ :=
        Value.hcvHead_eq_resLoan he
      exact hP.2.2.2 P₁ P₂ res' ℓ'' α₀ α' τ'_p c' vis'' β₀' β' τ'_f τs'' hPe hw
  -- the justifying shared loan
  obtain ⟨y, hy, hhy⟩ := hpos.1 hr
  rcases hhy with he | ⟨ρ', hρ', -, hdead⟩
  case inr =>
    simp only [Value.hcvHead, HcvHead.shrLoan.injEq] at hρ'
    subst hρ'
    have hd := BC.LftDead.leDead hdead hle
    cases hd with
    | mem hn => exact (hn hlive).elim
  case inl =>
    obtain ⟨vis', ℓ', v'_l, rfl⟩ := Value.hcvHead_eq_shrLoan he.symm
    have hR₀ : R v_l v'_l :=
      ⟨π_l ++ [PathElem.loan], hr.append (Read.shrLoan rfl rfl (Read.base rfl rfl)),
        hy.append (Read.shrLoan rfl rfl (Read.base rfl rfl))⟩
    obtain ⟨x, hx, hRx⟩ := hlog.transport id R R (fun _ h => h)
      (fun {a a' w P} hR hw hP => by
        obtain ⟨w', hw', hRw⟩ := hRread hR hw
        exact ⟨P, w', hw', hcond hR hP, hRw⟩)
      (fun {vis ℓ Α α τ_f τs w'} hR => by
        have he := (hRhead hR).eq_of_left (fun _ h => by cases h)
        obtain ⟨vis', Α', α', τ_f', τs', rfl⟩ := Value.hcvHead_eq_cyclicMutLoan he.symm
        exact ⟨vis', Α', α', τ_f', τs', rfl⟩)
      (fun {π ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c} hb => by
        obtain ⟨z, hz, hhz⟩ := hpos.1 hb
        have he := hhz.eq_of_left (fun _ h => by cases h)
        obtain ⟨Α', β', τ_p_0', τ_p', τ_c_0', τ_c', c', rfl⟩ :=
          Value.hcvHead_eq_cyclicMutBorrow he.symm
        exact ⟨π, Α', β', τ_p_0', τ_p', τ_c_0', τ_c', c', hz,
          π ++ [PathElem.cycle], hb.append (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl)),
          hz.append (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))⟩)
      (fun {ℓ Α β₀ β τ_f_0 τ_f τ_p τs w'} hR => by
        have he := (hRhead hR).eq_of_left (fun _ h => by cases h)
        obtain ⟨Α', β', τ_f_0', τ_f', τ_p', τs', rfl⟩ := Value.hcvHead_eq_cyclicResBorrow he.symm
        exact ⟨Α', β', τ_f_0', τ_f', τ_p', τs', rfl⟩)
      (fun {π vis ℓ Α β₀ β τ_f τs v_c} hl => by
        obtain ⟨z, hz, hhz⟩ := hpos.1 hl
        have he := hhz.eq_of_left (fun _ h => by cases h)
        obtain ⟨vis', Α', β', τ_f', τs', c', rfl⟩ := Value.hcvHead_eq_cyclicResLoan he.symm
        exact ⟨π, vis', Α', β', τ_f', τs', c', hz,
          π ++ [PathElem.loan], hl.append (Read.cyclicResLoan rfl rfl (Read.base rfl rfl)),
          hz.append (Read.cyclicResLoan rfl rfl (Read.base rfl rfl))⟩)
      hR₀
    have he := (hRhead hRx).eq_of_left (fun _ h => by cases h)
    obtain ⟨T', n', cons', αs'?, τs', vs', rfl⟩ := Value.hcvHead_eq_adt he.symm
    exact ⟨π_l, vis', ℓ', ρ, v'_l, _, hy, hle, ⟨T', n', cons', αs'?, τs', vs', ηs, rfl, hη⟩, hx⟩

/-! ### Instances -/

/-- A write of a node with the same children and a related head keeps the positions. -/
theorem EnvWrite.hcvPositions {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hc : ∀ e, old.childAt e = new.childAt e) (hh : HcvHead.Rel Γ old.hcvHead new.hcvHead) :
    Env.HcvPositions Γ Ω Ω' := by
  obtain ⟨hl, hrv⟩ := hr
  obtain ⟨hl', hwv, hΩ⟩ := hw
  rename_i v₀ v₁ v'
  have he : v₁ = v₀ := Option.some.inj (hl'.symm.trans hl)
  subst he hΩ
  constructor
  · intro ρ x hx
    obtain ⟨hlx, hrx⟩ := hx
    rename_i root
    by_cases hpos : π.pos = ρ.pos
    · rw [← hpos, hl] at hlx
      cases hlx
      have hlook : (Env.update Ω π.pos v').lookup ρ.pos = some v' :=
        hpos ▸ Env.lookup_update_self hl
      by_cases hPR : π.projs <+: ρ.projs
      · obtain ⟨S, hS⟩ := hPR
        rw [← hS] at hrx
        obtain ⟨m, hm, hms⟩ := hrx.split
        have he := hm.det hrv
        subst he
        cases S with
        | nil =>
            have he := hms.det (.base rfl rfl)
            subst he
            refine ⟨new, .base hlook ?_, hh⟩
            rw [← hS, List.append_nil]
            exact hwv.readback
        | cons e S =>
            obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hms
            rw [hc e] at hce
            refine ⟨x, .base hlook ?_, .refl _⟩
            rw [← hS]
            exact hwv.readback.append (Read.cons_iff.mpr ⟨c, hce, hcs⟩)
      · by_cases hRP : ρ.projs <+: π.projs
        · obtain ⟨S, hS⟩ := hRP
          have hS' : S ≠ [] := by
            rintro rfl
            exact hPR (by rw [← hS, List.append_nil])
          rw [← hS] at hwv
          obtain ⟨v₁, v₁', hv₁, hw₁, hw₀⟩ := Write.split hwv
          have he := hv₁.det hrx
          subst he
          exact ⟨v₁', .base hlook hw₀.readback, .inl (hw₁.hcvHead_eq hS')⟩
        · exact ⟨x, .base hlook ((hwv.read_disjoint_value ⟨hPR, hRP⟩).mpr hrx), .refl _⟩
    · exact ⟨x, .base (by rw [Env.lookup_update_ne hpos]; exact hlx) hrx, .refl _⟩
  · intro ρ x hx
    obtain ⟨hlx, hrx⟩ := hx
    rename_i root
    by_cases hpos : π.pos = ρ.pos
    · rw [← hpos, Env.lookup_update_self hl] at hlx
      cases hlx
      have hlook := hl
      rw [hpos] at hlook
      rcases hwv.read_cases hrx with ⟨_, hs⟩ | ⟨S, hR, hn⟩ | ⟨S, hS', hS, old', hold, hwo⟩
      · exact ⟨x, .base hlook hs, .refl _⟩
      · cases S with
        | nil =>
            have he := hn.det (.base rfl rfl)
            subst he
            refine ⟨old, .base hlook ?_, hh⟩
            rw [hR, List.append_nil]
            exact hrv
        | cons e S =>
            obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hn
            rw [← hc e] at hce
            refine ⟨x, .base hlook ?_, .refl _⟩
            rw [hR]
            exact hrv.append (Read.cons_iff.mpr ⟨c, hce, hcs⟩)
      · exact ⟨old', .base hlook hold, .inl (hwo.hcvHead_eq hS)⟩
    · rw [Env.lookup_update_ne hpos] at hlx
      exact ⟨x, .base hlx hrx, .refl _⟩

/-- Ending the hard shared borrows keeps the heads. -/
theorem Value.hcvHead_endHardShrBorrows (Ξ : BC.LftCtx) (v : Value) :
    (v.endHardShrBorrows Ξ).hcvHead = v.hcvHead := by
  cases v with
  | shrBorrow ℓ α₀ τ₀ α τ =>
      by_cases h : BC.LftLive Ξ α₀
      · simp only [Value.endHardShrBorrows, h, not_true_eq_false, ↓reduceIte]
      · simp only [Value.endHardShrBorrows, h, not_false_eq_true, ↓reduceIte, Value.hcvHead]
  | bot o τ =>
      cases o with
      | none => rfl
      | some w => rfl
  | _ => rfl

/-- Ending the hard shared borrows keeps the positions and the heads. -/
theorem Env.hcvPositions_endHardShrBorrows {Γ Ξ : BC.LftCtx} (Ω : Env) :
    Env.HcvPositions Γ Ω (Ω.endHardShrBorrows Ξ) := by
  constructor
  · intro π v hr
    exact ⟨v.endHardShrBorrows Ξ, hr.endHardShrBorrows,
      .inl (Value.hcvHead_endHardShrBorrows Ξ v).symm⟩
  · intro π v' hr
    obtain ⟨v, hv, rfl⟩ := EnvRead.endHardShrBorrows_inv hr
    exact ⟨v, hv, .inl (Value.hcvHead_endHardShrBorrows Ξ v).symm⟩

/-- The metadata ending keeps the heads. -/
theorem Value.EndLifetimes.hcvHead_eq {D : BC.DeclCtx} {Γ : LftCtx} {v v' : Value}
    (h : Value.EndLifetimes D Γ v v') : v.hcvHead = v'.hcvHead := by
  cases h with
  | lit hv hv' | var hv hv' _ | mutLoan hv hv' _ _ _ | cyclicMutLoan hv hv' _ _ _
  | fakeMutLoan hv hv' _ | shrLoan hv hv' _ | shrBorrow hv hv' _ _
  | deadShrBorrow hv hv' _ _ | resBorrow hv hv' _ _ _ _ _
  | activatedResBorrow hv hv' _ _ _ | cyclicResBorrow hv hv' _ _ _ _ _
  | resLoan hv hv' _ _ _ _ _ | activatedResLoan hv hv' _ _ _ _ | ghost hv hv' _
  | cyclicResLoan hv hv' _ _ _ _ | box hv hv' _ | botNone hv hv' _ | botSome hv hv' _ _
  | tuple hv hv' _ _ | mutBorrow hv hv' _ _ _ | deadMutBorrow hv hv' _ _ _ _
  | cyclicMutBorrow hv hv' _ _ _ _ _ | virtualMutLoan hv hv' _ _ _ _
  | adt hv hv' _ _ _ _ _ _ | cons hv hv' _ _ _ _ | fnPtr hv hv' _ _ _ _
  | ifThenElse hv hv' _ _ _ =>
      subst hv hv'
      rfl

/-- The metadata ending keeps the positions and the heads. -/
theorem Env.EndLifetimes.hcvPositions {D : BC.DeclCtx} {Γ : LftCtx} {Ξ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.EndLifetimes D Γ Ω Ω') : Env.HcvPositions Ξ Ω Ω' := by
  constructor
  · intro π v hr
    obtain ⟨v', hv', hend⟩ := h.envRead_left hr
    exact ⟨v', hv', .inl hend.hcvHead_eq⟩
  · intro π v' hr
    obtain ⟨v, hv, hend⟩ := h.envRead_right hr
    exact ⟨v, hv, .inl hend.hcvHead_eq⟩

/-! ### Along the ReorgEnd steps -/

/-- **`hidden_constraints_valid` along one ReorgEnd step.** -/
theorem DirectReorgEnd.hiddenConstraintsValid {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (_hwf : Env.WellFormed D Δ Γ Ω true) (_hcr : Ω.CyclicResPairsUnderVar)
    (hstep : DirectReorgEnd D Δ Γ Ω Ω') (h : HiddenConstraintsValid Γ Ω) :
    HiddenConstraintsValid Γ Ω' := by
  cases hstep with
  | deadMutBorrow hr hw =>
      exact h.of_hcvPositions (hw.hcvPositions hr
        (fun e => by cases e with | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
        (.refl _))
  | deadShrBorrow hr hw =>
      exact h.of_hcvPositions (hw.hcvPositions hr
        (fun e => by cases e with | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
        (.refl _))
  | shrBorrowKeep hr _ _ hw =>
      exact h.of_hcvPositions (hw.hcvPositions hr
        (fun e => by cases e with | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
        (.refl _))
  | shrBorrowKill hr _ hw =>
      exact h.of_hcvPositions (hw.hcvPositions hr
        (fun e => by cases e with | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
        (.refl _))
  | shrLoan hr hd hw =>
      exact h.of_hcvPositions (hw.hcvPositions hr
        (fun e => by cases e with | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
        (.inr ⟨_, rfl, rfl, hd⟩))
  | mutBorrowKeep hr _ _ hw =>
      exact h.of_hcvPositions (hw.hcvPositions hr
        (fun e => by cases e with | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
        (.refl _))
  | fakeMutLoan hr _ hw =>
      exact h.of_hcvPositions (hw.hcvPositions hr
        (fun e => by cases e with | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
        (.refl _))
  | cyclicMutBorrowKeep hr hw =>
      exact h.of_hcvPositions (hw.hcvPositions hr
        (fun e => by cases e with | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
        (.refl _))
  | cyclicMutLoan hr _ hw =>
      exact h.of_hcvPositions (hw.hcvPositions hr
        (fun e => by cases e with | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
        (.refl _))
  | resBorrowKeep hr _ _ hw =>
      exact h.of_hcvPositions (hw.hcvPositions hr
        (fun e => by cases e with | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
        (.refl _))
  | cyclicResBorrowKeep hr _ _ hw =>
      exact h.of_hcvPositions (hw.hcvPositions hr
        (fun e => by cases e with | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
        (.refl _))
  | activatedResBorrow hr _ _ hw =>
      exact h.of_hcvPositions (hw.hcvPositions hr
        (fun e => by cases e with | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
        (.refl _))
  | resLoanKeep hr _ _ hw =>
      exact h.of_hcvPositions (hw.hcvPositions hr
        (fun e => by cases e with | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
        (.refl _))
  | activatedResLoan hr _ _ hw =>
      exact h.of_hcvPositions (hw.hcvPositions hr
        (fun e => by cases e with | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
        (.refl _))
  | enlargeCyclicSets he =>
      exact h.of_cyclicSetsEq he.cyclicSetsEq
  | mutBorrowKill =>
      -- TODO(exadt-w3): ReorgEnd-MutableBorrow-Kill. No segment dereferences the killed
      -- borrow (`λ ≤ α₀` with `α₀` dead and `λ` live); a justification whose shared loan or jump
      -- target lies in the moved content moves with it (segment transport across
      -- `subtyped_val_sequence`, `Subtype.segTargets`).
      sorry
  | virtualMutLoan =>
      -- TODO(exadt-w3): ReorgEnd-VirtualMutableLoan. As ReorgEnd-MutableBorrow-Kill: the
      -- content moves under a fake mutable loan at the same place (segment transport across
      -- `subtyped_val_sequence`).
      sorry
  | mutBorrowCyclic =>
      -- TODO(exadt-w3): ReorgEnd-MutableBorrow-Cyclic. No segment dereferences the borrow
      -- (`α₀` dead); the content is now under the cyclic mutable borrow (entered by `cycle`,
      -- not by the path segments), the loan is a cyclic mutable loan: positions below the
      -- borrow change from `deref` to `cycle`.
      sorry
  | cyclicMutBorrow =>
      -- TODO(exadt-w3): ReorgEnd-CyclicMutableBorrow (dissolve). A jump from the cyclic mutable
      -- loan `ℓ` to the content becomes a read at the loan's place (content moved there, segment
      -- transport across `subtyped_val_sequence`); no segment entered the content directly
      -- (path conditions).
      sorry
  | resBorrowActivate =>
      -- TODO(exadt-w3): ReorgEnd-ReservedBorrow-Activate. No segment enters the reserved loan
      -- (`λ ≤ α₀`, `α₀` dead); the content moves below the activated borrow (segment transport
      -- across `subtyped_val_sequence`).
      sorry
  | resBorrowCyclic =>
      -- TODO(exadt-w3): ReorgEnd-ReservedBorrow-Cyclic. No segment enters the reserved loan
      -- (`α₀` dead); the loan becomes a cyclic reserved loan whose content is reached only
      -- through the jumps.
      sorry
  | cyclicResBorrow =>
      -- TODO(exadt-w3): ReorgEnd-CyclicReservedBorrow (dissolve). A jump from the cyclic
      -- reserved borrow (`λ ≤ β₀`) becomes a dereference of `MB(ℓ, β₀, …)` (same condition), the
      -- content being moved below it (segment transport across `subtyped_val_sequence`).
      sorry
  | cyclicResBorrowMutReturn =>
      -- TODO(exadt-w3): ReorgEnd-CyclicReservedBorrow-MutableReturn. A jump to the content needs
      -- `λ ≤ β₀` with `β₀` dead: none; the content moves to the loan's place.
      sorry

/-- **`hidden_constraints_valid` along a checked ReorgEnd trace.** -/
theorem ReorgEnd.Checked.hiddenConstraintsValid {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (hsteps : ReorgEnd.Checked D Δ Γ Ω Ω') (h : HiddenConstraintsValid Γ Ω) :
    HiddenConstraintsValid Γ Ω' := by
  induction hsteps with
  | refl => exact h
  | tail _ hlast ih => exact hlast.2.2.hiddenConstraintsValid hlast.1 hlast.2.1 ih

end BorrowCheck.LLBCA

end
