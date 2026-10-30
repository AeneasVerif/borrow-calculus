/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.HiddenValidSteps —
  `hidden_constraints_valid(Γ, Ω)` (`doc/Proofs/llbca.typ`, § Lifetime contexts) along the ReorgEnd
  steps of the lifetime-ending phase.

  - `Env.HcvMove`: an environment change moving a content `c` at `s` to `c'` at `t`, related by a
    relation `T` tracking the logical reads (`Value.HcvTrack`, `Typing/HiddenTrack.lean`); outside
    the moved content the positions are kept with related heads, except at *blocked* positions
    (a mutable borrow or a reserved loan of dead initial lifetime, a cyclic mutable borrow, a
    cyclic reserved loan, a leaf without head: no segment for a live lifetime goes through or ends
    at one) and at *dissolved jumps* (a cyclic mutable loan or a cyclic reserved borrow whose
    partner held `c`, now reaching `c'` by an ordinary read);
  - `HiddenConstraintsValid.of_hcvMove`: such a change keeps the hidden constraints valid;
  - its instances: the six ReorgEnd rules moving a content through `subtyped_val_sequence`;
  - `DirectReorgEnd.hiddenConstraintsValid`, `ReorgEnd.Checked.hiddenConstraintsValid`.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.HiddenValidEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenReadTransport

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Blocked values -/

/-- Proof-only: a value through which, and at which, no segment of a logical read for a live
    lifetime goes: a mutable borrow or a reserved loan of dead initial lifetime, a cyclic mutable
    borrow, a cyclic reserved loan (the path conditions), or a leaf without head. -/
def Value.HcvBlocked (Γ : BC.LftCtx) (v : Value) : Prop :=
  (∃ α₀, (v.hcvHead = .mutBorrow α₀ ∨ v.hcvHead = .resLoan α₀) ∧ BC.LftDead Γ (some α₀)) ∨
    (∃ ℓ, v.hcvHead = .cyclicMutBorrow ℓ) ∨ (∃ ℓ β₀, v.hcvHead = .cyclicResLoan ℓ β₀) ∨
    (v.hcvHead = .other ∧ ∀ e, v.childAt e = none)

theorem Value.HcvEnd.not_blocked {Γ : BC.LftCtx} {w : Value} (hE : w.HcvEnd)
    (hb : w.HcvBlocked Γ) : False := by
  cases w with
  | adt | cyclicMutLoan | cyclicResBorrow => simp [Value.HcvBlocked, Value.hcvHead] at hb
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | virtualMutLoan
  | cyclicMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | resLoan | activatedResLoan | ghost | cyclicResLoan | box | bot
  | fnPtr | ifThenElse =>
      simp [Value.HcvEnd, Value.hcvHead] at hE

/-- **No segment for a live lifetime goes through or ends at a blocked value.** -/
theorem Value.HcvBlocked.no_seg {Γ : BC.LftCtx} {«λ» : Lifetime} (hlive : BC.LftLive Γ «λ»)
    {a w x : Value} {P₁ P₂ : PathElems} (hr : Read a (P₁ ++ P₂) w)
    (hP : HiddenPathConds Γ «λ» a (P₁ ++ P₂)) (hE : w.HcvEnd) (hx : Read a P₁ x)
    (hb : x.HcvBlocked Γ) : False := by
  obtain ⟨y, hy, hyw⟩ := Read.split hr
  have hxw : Read x P₂ w := by
    rw [← hy.det hx]
    exact hyw
  cases P₂ with
  | nil =>
      have he := hxw.det (.base rfl rfl)
      subst he
      exact hE.not_blocked hb
  | cons e P₃ =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hxw
      rcases hb with ⟨α₀, hhead | hhead, hd⟩ | ⟨ℓ, hhead⟩ | ⟨ℓ, β₀, hhead⟩ | ⟨-, hleaf⟩
      · obtain ⟨ℓ, α, τ_p_0, τ_p, c', rfl⟩ := Value.hcvHead_eq_mutBorrow hhead
        cases e with
        | deref => exact live_not_dead_of_le hlive (hP.2.2.1 P₁ P₃ ℓ α₀ α τ_p_0 τ_p c' rfl hx) hd
        | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
      · obtain ⟨res, ℓ, α, τ_p, c', vis, β₀, β, τ_f, τs, rfl⟩ := Value.hcvHead_eq_resLoan hhead
        cases e with
        | loan =>
            exact live_not_dead_of_le hlive
              (hP.2.2.2 P₁ P₃ res ℓ α₀ α τ_p c' vis β₀ β τ_f τs rfl hx) hd
        | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
      · obtain ⟨Α, β, τ_p_0, τ_p, τ_c_0, τ_c, c', rfl⟩ := Value.hcvHead_eq_cyclicMutBorrow hhead
        cases e with
        | cycle => exact hP.1 P₁ P₃ ℓ Α β τ_p_0 τ_p τ_c_0 τ_c c' rfl hx
        | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc
      · obtain ⟨vis, Α, β, τ_f, τs, c', rfl⟩ := Value.hcvHead_eq_cyclicResLoan hhead
        cases e with
        | loan => exact hP.2.1 P₁ P₃ vis ℓ Α β₀ β τ_f τs c' rfl hx
        | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
      · rw [hleaf e] at hc
        cases hc

/-! ### Paths -/

/-- Proof-only: `q` is at or below `s`. -/
def Path.Below (s q : Path) : Prop := q.pos = s.pos ∧ s.projs <+: q.projs

theorem Path.Below.refl (s : Path) : Path.Below s s := ⟨rfl, List.prefix_refl _⟩

theorem Path.Below.append {s q : Path} (h : Path.Below s q) (P : PathElems) :
    Path.Below s (q ++ P) :=
  ⟨h.1, h.2.trans (List.prefix_append _ _)⟩

private theorem Path.ext_of' {p q : Path} (h₁ : p.pos = q.pos) (h₂ : p.projs = q.projs) :
    p = q := by
  obtain ⟨a, b⟩ := p
  obtain ⟨c, d⟩ := q
  simp only at h₁ h₂
  subst h₁ h₂
  rfl

theorem Path.append_append' (q : Path) (P₁ P₂ : PathElems) :
    q ++ (P₁ ++ P₂) = (q ++ P₁) ++ P₂ :=
  Path.ext_of' rfl (by simp)

theorem Path.append_nil' (q : Path) : q ++ ([] : PathElems) = q :=
  Path.ext_of' rfl (by simp)

/-- Entering `s` from outside: the first position of the read path at or below `s` is `s`. -/
theorem Path.Below.entry {s q : Path} {P : PathElems} (hq : ¬ Path.Below s q)
    (h : Path.Below s (q ++ P)) : ∃ P₁ P₂, P = P₁ ++ P₂ ∧ P₁ ≠ [] ∧ s = q ++ P₁ := by
  obtain ⟨hpos, hpre⟩ := h
  simp only [Path.append_pos, Path.append_projs] at hpos hpre
  rcases List.prefix_or_prefix_of_prefix hpre (List.prefix_append q.projs P) with h₁ | h₁
  · exact (hq ⟨hpos, h₁⟩).elim
  · obtain ⟨P₁, hP₁⟩ := h₁
    have hP₁' : q.projs ++ P₁ <+: q.projs ++ P := by rw [hP₁]; exact hpre
    obtain ⟨P₂, hP₂⟩ := (List.prefix_append_right_inj q.projs).mp hP₁'
    refine ⟨P₁, P₂, hP₂.symm, ?_, Path.ext_of' hpos.symm (by simp [hP₁])⟩
    rintro rfl
    exact hq ⟨hpos, by rw [← hP₁, List.append_nil]⟩

/-- A position strictly above the entry point is not at or below `s`. -/
theorem Path.Below.not_of_strict {s q : Path} {P₁ P₀ : PathElems} (hs : s = q ++ P₁)
    (hlt : P₀.length < P₁.length) : ¬ Path.Below s (q ++ P₀) := by
  rintro ⟨-, hpre⟩
  have := hpre.length_le
  subst hs
  simp only [Path.append_projs, List.length_append] at this
  omega

/-! ### Moving a content -/

/-- Proof-only: `Ω'` arises from `Ω` by moving the content `c` at `s` to `c'` at `t`; outside
    `s`, the positions are kept with related heads, except at the blocked positions `Bad` and at
    the dissolved jumps `J` (a cyclic mutable loan or a cyclic reserved borrow whose partner,
    blocked, held `c`; it now reaches `c'` by an ordinary read below projections `W` satisfying
    the path conditions under the jump's condition). `s` is entered from outside only at `s = t`
    (an in-place change), or below a blocked position. Every jump to a blocked partner comes from
    a dissolved jump (or needs a dead initial lifetime). -/
structure Env.HcvMove (Γ : BC.LftCtx) (Ω Ω' : Env) (Bad J : Path → Prop) (s t : Path)
    (c c' : Value) : Prop where
  src : EnvRead Ω s c
  tgt : EnvRead Ω' t c'
  entry : s = t ∨ ∃ (s₀ : Path) (e : PathElem), s = s₀ ++ [e] ∧ Bad s₀
  fwd : ∀ {q : Path} {v : Value}, EnvRead Ω q v → ¬ Bad q → ¬ Path.Below s q →
    ∃ v', EnvRead Ω' q v' ∧ (J q ∨ HcvHead.Rel Γ v.hcvHead v'.hcvHead)
  bad : ∀ {q : Path} {v : Value}, EnvRead Ω q v → Bad q → v.HcvBlocked Γ
  jHead : ∀ {q : Path} {v : Value}, EnvRead Ω q v → J q →
    (∃ ℓ, v.hcvHead = .cyclicMutLoan ℓ) ∨ (∃ ℓ β₀, v.hcvHead = .cyclicResBorrow ℓ β₀)
  jNotBad : ∀ {q : Path}, J q → ¬ Bad q
  jNotBelow : ∀ {q : Path}, J q → ¬ Path.Below s q
  jCml : ∀ {q π : Path} {vis : Bool} {ℓ : LoanId} {Α Α' : BC.LftSet} {α β : Option Lifetime}
    {τ_f τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {τs : List BC.Value} {v_c : Value}, J q →
    EnvRead Ω q (.cyclicMutLoan vis ℓ Α α τ_f τs) →
    EnvRead Ω π (.cyclicMutBorrow ℓ Α' β τ_p_0 τ_p τ_c_0 τ_c v_c) →
    v_c = c ∧ ∃ X W, EnvRead Ω' q X ∧ Read X W c' ∧ ∀ «λ», HiddenPathConds Γ «λ» X W
  jCrb : ∀ {q π : Path} {ℓ : LoanId} {Α Α' : BC.LftSet} {β₀ β' : Lifetime}
    {β : Option Lifetime} {τ_f_0 τ_f τ_p τ'_f : BC.Value} {τs τs' : List BC.Value}
    {vis : Bool} {v_c : Value}, J q →
    EnvRead Ω q (.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs) →
    EnvRead Ω π (.cyclicResLoan vis ℓ Α' β₀ β' τ'_f τs' v_c) →
    v_c = c ∧ ∃ X W, EnvRead Ω' q X ∧ Read X W c' ∧
      ∀ «λ», BC.LftLe Γ (some «λ») (some β₀) → HiddenPathConds Γ «λ» X W
  badCmb : ∀ {π q : Path} {ℓ : LoanId} {Α Α' : BC.LftSet} {β α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value} {v_c : Value} {vis : Bool},
    Bad π → EnvRead Ω π (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c) →
    EnvRead Ω q (.cyclicMutLoan vis ℓ Α' α τ_f τs) → J q
  badCrl : ∀ {π q : Path} {vis : Bool} {ℓ : LoanId} {Α Α' : BC.LftSet} {β₀ β : Lifetime}
    {β' : Option Lifetime} {τ_f τ_f_0 τ'_f τ_p : BC.Value} {τs τs' : List BC.Value}
    {v_c : Value}, Bad π → EnvRead Ω π (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c) →
    EnvRead Ω q (.cyclicResBorrow ℓ Α' β₀ β' τ_f_0 τ'_f τ_p τs') →
    J q ∨ BC.LftDead Γ (some β₀)

/-- Proof-only: the values of `Ω` related to their images in `Ω'` along an `Env.HcvMove`: at a
    position at or below `s`, by `T`; elsewhere, the value at the same position (unless blocked). -/
def Env.HcvMoveRel (Ω Ω' : Env) (Bad : Path → Prop) (s : Path) (T : Value → Value → Prop)
    (a a' : Value) : Prop :=
  ∃ q, EnvRead Ω q a ∧
    ((Path.Below s q ∧ T a a') ∨ (¬ Path.Below s q ∧ (¬ Bad q → EnvRead Ω' q a')))

private theorem EnvRead.read_of_append' {Ω : Env} {π : Path} {a w : Value} {P : PathElems}
    (ha : EnvRead Ω π a) (hw : EnvRead Ω (π ++ P) w) : Read a P w := by
  obtain ⟨a', ha', hr⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hw
  have he : a' = a := EnvRead.det ha' ha
  subst he
  exact hr

private theorem EnvRead.det' {Ω : Env} {π : Path} {a b : Value} (ha : EnvRead Ω π a)
    (hb : EnvRead Ω π b) : a = b :=
  EnvRead.det (π := π.projs) (pos := π.pos) ha hb

private theorem EnvRead.append' {Ω : Env} {π : Path} {a w : Value} {P : PathElems}
    (ha : EnvRead Ω π a) (hr : Read a P w) : EnvRead Ω (π ++ P) w :=
  EnvRead.append (π₀ := π.projs) (pos := π.pos) ha hr

/-- The path conditions transport to a read whose strict prefixes have related heads. -/
theorem HiddenPathConds.of_relHeads {Γ Γk : BC.LftCtx} {«λ» : Lifetime} {a a' : Value}
    {P : PathElems}
    (hrefl : ∀ {P₁ P₂ : PathElems} {X' : Value}, P = P₁ ++ P₂ → P₂ ≠ [] → Read a' P₁ X' →
      ∃ X, Read a P₁ X ∧ HcvHead.Rel Γk X.hcvHead X'.hcvHead)
    (h : HiddenPathConds Γ «λ» a P) : HiddenPathConds Γ «λ» a' P := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro P₁ P₂ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hPe hb
    obtain ⟨X, hX, hrel⟩ := hrefl hPe (by simp) hb
    have he := hrel.eq_of_right (fun _ h => by cases h)
    obtain ⟨Α', α', τ'_p_0, τ'_p, τ'_c_0, τ'_c, c', rfl⟩ := Value.hcvHead_eq_cyclicMutBorrow he
    exact h.1 P₁ P₂ ℓ' Α' α' τ'_p_0 τ'_p τ'_c_0 τ'_c c' hPe hX
  · intro P₁ P₂ vis' ℓ' Α_c β₀ β τ_f τs' v_c hPe hb
    obtain ⟨X, hX, hrel⟩ := hrefl hPe (by simp) hb
    have he := hrel.eq_of_right (fun _ h => by cases h)
    obtain ⟨vis'', Α', β', τ'_f, τs'', c', rfl⟩ := Value.hcvHead_eq_cyclicResLoan he
    exact h.2.1 P₁ P₂ vis'' ℓ' Α' β₀ β' τ'_f τs'' c' hPe hX
  · intro P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hPe hb
    obtain ⟨X, hX, hrel⟩ := hrefl hPe (by simp) hb
    have he := hrel.eq_of_right (fun _ h => by cases h)
    obtain ⟨ℓ'', α', τ'_p_0, τ'_p, c', rfl⟩ := Value.hcvHead_eq_mutBorrow he
    exact h.2.2.1 P₁ P₂ ℓ'' α₀ α' τ'_p_0 τ'_p c' hPe hX
  · intro P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs' hPe hb
    obtain ⟨X, hX, hrel⟩ := hrefl hPe (by simp) hb
    have he := hrel.eq_of_right (fun _ h => by cases h)
    obtain ⟨res', ℓ'', α', τ'_p, c', vis'', β₀', β', τ'_f, τs'', rfl⟩ :=
      Value.hcvHead_eq_resLoan he
    exact h.2.2.2 P₁ P₂ res' ℓ'' α₀ α' τ'_p c' vis'' β₀' β' τ'_f τs'' hPe hX

/-- The path conditions of a read path hold for its prefixes. -/
theorem HiddenPathConds.prefix {Γ : BC.LftCtx} {«λ» : Lifetime} {a : Value} {P₁ P₂ : PathElems}
    (h : HiddenPathConds Γ «λ» a (P₁ ++ P₂)) : HiddenPathConds Γ «λ» a P₁ :=
  ⟨fun Q₁ Q₂ ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c hQ hb =>
      h.1 Q₁ (Q₂ ++ P₂) ℓ' Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c (by rw [hQ]; simp) hb,
    fun Q₁ Q₂ vis' ℓ' Α_c β₀ β τ_f τs v_c hQ hb =>
      h.2.1 Q₁ (Q₂ ++ P₂) vis' ℓ' Α_c β₀ β τ_f τs v_c (by rw [hQ]; simp) hb,
    fun Q₁ Q₂ ℓ' α₀ α τ_p_0 τ_p v_c hQ hb =>
      h.2.2.1 Q₁ (Q₂ ++ P₂) ℓ' α₀ α τ_p_0 τ_p v_c (by rw [hQ]; simp) hb,
    fun Q₁ Q₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hQ hb =>
      h.2.2.2 Q₁ (Q₂ ++ P₂) res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs (by rw [hQ]; simp) hb⟩

/-- The path conditions of a read path hold for its suffixes. -/
theorem ShcPath.drop {Γ : BC.LftCtx} {«λ» : Lifetime} :
    ∀ {P₁ P₂ : PathElems} {a b : Value}, ShcPath Γ «λ» a (P₁ ++ P₂) → Read a P₁ b →
      ShcPath Γ «λ» b P₂
  | [], _, _, _, h, hr => by
      have he := Read.det hr (.base rfl rfl)
      subst he
      exact h
  | _ :: _, _, _, _, h, hr => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact ShcPath.drop (h.tail hc) hrc

namespace Env.HcvMove

variable {Γ : BC.LftCtx} {Ω Ω' : Env} {Bad J : Path → Prop} {s t : Path} {c c' : Value}

/-- No segment for a live lifetime goes through or ends at a blocked position. -/
theorem notBad_of_seg (hm : Env.HcvMove Γ Ω Ω' Bad J s t c c') {«λ» : Lifetime}
    (hlive : BC.LftLive Γ «λ») {q : Path} {a w : Value} {P : PathElems} (ha : EnvRead Ω q a)
    (hr : Read a P w) (hP : HiddenPathConds Γ «λ» a P) (hE : w.HcvEnd) {P₁ P₂ : PathElems}
    (hPe : P = P₁ ++ P₂) : ¬ Bad (q ++ P₁) := by
  intro hbad
  subst hPe
  obtain ⟨x, hx, -⟩ := Read.split hr
  exact Value.HcvBlocked.no_seg hlive hr hP hE hx (hm.bad (ha.append' hx) hbad)

/-- A position holding a value with a child is not a dissolved jump. -/
theorem notJ_of_child (hm : Env.HcvMove Γ Ω Ω' Bad J s t c c') {q : Path} {v : Value}
    (hv : EnvRead Ω q v) {e : PathElem} {c₁ : Value} (hc : v.childAt e = some c₁) : ¬ J q := by
  intro hJ
  rcases hm.jHead hv hJ with ⟨ℓ, h⟩ | ⟨ℓ, β₀, h⟩
  · obtain ⟨vis, Α, α, τ_f, τs, rfl⟩ := Value.hcvHead_eq_cyclicMutLoan h
    cases e with
    | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  · obtain ⟨Α, β, τ_f_0, τ_f, τ_p, τs, rfl⟩ := Value.hcvHead_eq_cyclicResBorrow h
    cases e with
    | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- The image of a position of a segment from a position outside `s`, itself outside `s`. -/
theorem prefixImg (hm : Env.HcvMove Γ Ω Ω' Bad J s t c c') {«λ» : Lifetime}
    (hlive : BC.LftLive Γ «λ») {q : Path} {a a' w : Value} {P Q₁ Q₂ : PathElems}
    (ha : EnvRead Ω q a) (ha' : EnvRead Ω' q a') (hr : Read a P w)
    (hP : HiddenPathConds Γ «λ» a P) (hE : w.HcvEnd) (hQ : P = Q₁ ++ Q₂)
    (hout : ¬ Path.Below s (q ++ Q₁)) :
    ∃ X X', Read a Q₁ X ∧ Read a' Q₁ X' ∧ EnvRead Ω' (q ++ Q₁) X' ∧
      (J (q ++ Q₁) ∨ HcvHead.Rel Γ X.hcvHead X'.hcvHead) := by
  have hr' : Read a (Q₁ ++ Q₂) w := hQ ▸ hr
  obtain ⟨X, hX, -⟩ := Read.split hr'
  have hnb := hm.notBad_of_seg hlive ha hr hP hE hQ
  obtain ⟨X', hX', hrel⟩ := hm.fwd (ha.append' hX) hnb hout
  exact ⟨X, X', hX, EnvRead.read_of_append' ha' hX', hX', hrel⟩

/-- The path conditions of the image of a prefix of a segment from a position outside `s`, whose
    strict prefixes stay outside `s`. -/
theorem prefixConds (hm : Env.HcvMove Γ Ω Ω' Bad J s t c c') {«λ» : Lifetime}
    (hlive : BC.LftLive Γ «λ») {q : Path} {a a' w : Value} {P P₁ P₂ : PathElems}
    (ha : EnvRead Ω q a) (ha' : EnvRead Ω' q a') (hr : Read a P w)
    (hP : HiddenPathConds Γ «λ» a P) (hE : w.HcvEnd) (hPe : P = P₁ ++ P₂)
    (hout : ∀ Q₁ Q₂, P₁ = Q₁ ++ Q₂ → Q₂ ≠ [] → ¬ Path.Below s (q ++ Q₁)) :
    HiddenPathConds Γ «λ» a' P₁ := by
  have hP₁ : HiddenPathConds Γ «λ» a P₁ := HiddenPathConds.prefix (P₂ := P₂) (hPe ▸ hP)
  refine HiddenPathConds.of_relHeads (Γk := Γ) (fun {Q₁ Q₂ Y'} hQ hne hY' => ?_) hP₁
  have hQ' : P = Q₁ ++ (Q₂ ++ P₂) := by rw [hPe, hQ, List.append_assoc]
  obtain ⟨Y, Y'', hY, hY'', -, hrelY⟩ :=
    hm.prefixImg hlive ha ha' hr hP hE hQ' (hout Q₁ Q₂ hQ hne)
  have he := hY''.det hY'
  subst he
  refine ⟨Y, hY, ?_⟩
  rcases hrelY with hJ | hrelY
  · -- a position strictly inside the read path has a child
    exfalso
    obtain ⟨e, Q₃, rfl⟩ : ∃ e Q₃, Q₂ = e :: Q₃ := by
      cases Q₂ with
      | nil => exact (hne rfl).elim
      | cons e Q₃ => exact ⟨e, Q₃, rfl⟩
    have hr' : Read a (Q₁ ++ (e :: (Q₃ ++ P₂))) w := by rw [hQ'] at hr; simpa using hr
    obtain ⟨Z, hZ, hZw⟩ := Read.split hr'
    have he := hZ.det hY
    subst he
    obtain ⟨c₁, hc₁, -⟩ := Read.cons_iff.mp hZw
    exact hm.notJ_of_child (ha.append' hZ) hc₁ hJ
  · exact hrelY

/-- **The walk of a segment from a position outside `s`.** Either it stays outside `s`, and is
    read at the same positions of `Ω'`, or it enters `s` (then `s = t`), its part outside `s`
    being read in `Ω'` down to `c'`. -/
theorem walk (hm : Env.HcvMove Γ Ω Ω' Bad J s t c c') {«λ» : Lifetime}
    (hlive : BC.LftLive Γ «λ») {q : Path} {a a' w : Value} {P : PathElems}
    (ha : EnvRead Ω q a) (hq : ¬ Path.Below s q) (ha' : EnvRead Ω' q a')
    (hr : Read a P w) (hP : HiddenPathConds Γ «λ» a P) (hE : w.HcvEnd) :
    (¬ Path.Below s (q ++ P) ∧ ∃ w', Read a' P w' ∧ HiddenPathConds Γ «λ» a' P ∧
      EnvRead Ω' (q ++ P) w' ∧ (J (q ++ P) ∨ HcvHead.Rel Γ w.hcvHead w'.hcvHead)) ∨
    (∃ P₁ P₂, P = P₁ ++ P₂ ∧ s = q ++ P₁ ∧ s = t ∧ Read c P₂ w ∧
      HiddenPathConds Γ «λ» c P₂ ∧ Read a' P₁ c' ∧ HiddenPathConds Γ «λ» a' P₁) := by
  by_cases hB : Path.Below s (q ++ P)
  · obtain ⟨P₁, P₂, hPe, hne, hs⟩ := Path.Below.entry hq hB
    have hst : s = t := by
      rcases hm.entry with h | ⟨s₀, e, hs₀, hbad⟩
      · exact h
      · exfalso
        obtain ⟨P₀, e', rfl⟩ : ∃ P₀ e', P₁ = P₀ ++ [e'] := by
          rcases List.eq_nil_or_concat P₁ with h | ⟨P₀, e', h⟩
          · exact (hne h).elim
          · exact ⟨P₀, e', by rw [h, List.concat_eq_append]⟩
        have hpar : s₀ = q ++ P₀ := by
          have h₁ := congrArg Path.projs (hs₀.symm.trans hs)
          have h₂ := congrArg Path.pos (hs₀.symm.trans hs)
          simp only [Path.append_projs, Path.append_pos, ← List.append_assoc] at h₁ h₂
          exact Path.ext_of' h₂ (by simpa using (List.append_inj' h₁ rfl).1)
        subst hpar
        exact hm.notBad_of_seg hlive ha hr hP hE (P₂ := [e'] ++ P₂)
          (by rw [hPe, List.append_assoc]) hbad
    refine .inr ⟨P₁, P₂, hPe, hs, hst, ?_⟩
    have hr' : Read a (P₁ ++ P₂) w := hPe ▸ hr
    obtain ⟨X, hX, hXw⟩ := Read.split hr'
    have hXc : X = c := by
      have h₁ : EnvRead Ω s X := by rw [hs]; exact ha.append' hX
      exact h₁.det' hm.src
    subst hXc
    refine ⟨hXw, ShcPath.drop (hPe ▸ hP) hX, ?_, ?_⟩
    · have ht : EnvRead Ω' (q ++ P₁) c' := by rw [← hs, hst]; exact hm.tgt
      exact EnvRead.read_of_append' ha' ht
    · refine hm.prefixConds hlive ha ha' hr hP hE hPe (fun Q₁ Q₂ hQ hQne => ?_)
      refine Path.Below.not_of_strict hs ?_
      have := congrArg List.length hQ
      have hlen : Q₂.length ≠ 0 := fun h => hQne (List.eq_nil_of_length_eq_zero h)
      simp only [List.length_append] at this
      omega
  · refine .inl ⟨hB, ?_⟩
    have hout : ∀ Q₁ Q₂, P = Q₁ ++ Q₂ → ¬ Path.Below s (q ++ Q₁) := by
      intro Q₁ Q₂ hQ hb
      exact hB (by rw [hQ, Path.append_append']; exact hb.append Q₂)
    obtain ⟨X, X', hX, hX', hX'e, hrel⟩ :=
      hm.prefixImg hlive ha ha' hr hP hE (Q₂ := []) (by simp) (hout P [] (by simp))
    have he := hX.det hr
    subst he
    exact ⟨X', hX', hm.prefixConds hlive ha ha' hr hP hE (P₂ := []) (by simp)
      (fun Q₁ Q₂ hQ _ => hout Q₁ (Q₂) (by rw [hQ])), hX'e, hrel⟩

/-- `s` is entered from a position which is not blocked only when `s = t`. -/
theorem entry_eq (hm : Env.HcvMove Γ Ω Ω' Bad J s t c c') {q : Path} {e : PathElem}
    (hs : s = q ++ [e]) (hnb : ¬ Bad q) : s = t := by
  rcases hm.entry with h | ⟨s₀, e', hs₀, hbad⟩
  · exact h
  · exfalso
    have h₁ := congrArg Path.projs (hs₀.symm.trans hs)
    have h₂ := congrArg Path.pos (hs₀.symm.trans hs)
    simp only [Path.append_projs, Path.append_pos] at h₁ h₂
    have hpar : s₀ = q := Path.ext_of' h₂ (List.append_inj' h₁ rfl).1
    subst hpar
    exact hnb hbad

/-- The children of related values outside `s` (at an unblocked position) are related. -/
theorem childRel (hm : Env.HcvMove Γ Ω Ω' Bad J s t c c') {T : Value → Value → Prop}
    (hT : T c c') {q : Path} {a a' b b' : Value} {e : PathElem} (ha : EnvRead Ω q a)
    (hq : ¬ Path.Below s q) (hnb : ¬ Bad q) (ha' : EnvRead Ω' q a')
    (hb : a.childAt e = some b) (hb' : a'.childAt e = some b') :
    Env.HcvMoveRel Ω Ω' Bad s T b b' := by
  have hqe : EnvRead Ω (q ++ [e]) b := ha.append' (Read.cons_iff.mpr ⟨b, hb, .base rfl rfl⟩)
  have hqe' : EnvRead Ω' (q ++ [e]) b' := ha'.append' (Read.cons_iff.mpr ⟨b', hb', .base rfl rfl⟩)
  by_cases hB : Path.Below s (q ++ [e])
  · obtain ⟨P₁, P₂, hPe, hne, hs⟩ := Path.Below.entry hq hB
    have hP₁ : P₁ = [e] := by
      cases P₁ with
      | nil => exact (hne rfl).elim
      | cons e₁ P₁ =>
          cases P₁ with
          | nil =>
              simp only [List.cons_append, List.nil_append, List.cons.injEq] at hPe
              rw [hPe.1]
          | cons e₂ P₁ => simp at hPe
    subst hP₁
    have hst := hm.entry_eq hs hnb
    have hbc : b = c := hqe.det' (hs ▸ hm.src)
    have hbc' : b' = c' := hqe'.det' (hs ▸ hst ▸ hm.tgt)
    subst hbc hbc'
    exact ⟨s, hm.src, .inl ⟨Path.Below.refl s, hT⟩⟩
  · exact ⟨q ++ [e], hqe, .inr ⟨hB, fun _ => hqe'⟩⟩

/-- The image of a cyclic mutable borrow targeted by a jump which is not dissolved. -/
theorem cmbImage (hm : Env.HcvMove Γ Ω Ω' Bad J s t c c') {T : Value → Value → Prop}
    (hT : T c c') (hanchor : Value.AnchorTargets Γ T c c') {π q : Path} {ℓ : LoanId}
    {Α Α'' : BC.LftSet} {β α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value}
    {τs : List BC.Value} {v_c : Value} {vis : Bool}
    (hb : EnvRead Ω π (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hl : EnvRead Ω q (.cyclicMutLoan vis ℓ Α'' α τ_f τs)) (hqJ : ¬ J q) :
    ∃ π' Α' β' τ_p_0' τ_p' τ_c_0' τ_c' v_c',
      EnvRead Ω' π' (.cyclicMutBorrow ℓ Α' β' τ_p_0' τ_p' τ_c_0' τ_c' v_c') ∧
      Env.HcvMoveRel Ω Ω' Bad s T v_c v_c' := by
  by_cases hbad : Bad π
  · exact (hqJ (hm.badCmb hbad hb hl)).elim
  by_cases hin : Path.Below s π
  · obtain ⟨hpos, S, hS⟩ := hin
    have hπ : π = s ++ S := Path.ext_of' hpos (by rw [← hS]; rfl)
    rw [hπ] at hb
    have hcS : Read c S (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c) :=
      EnvRead.read_of_append' hm.src hb
    obtain ⟨S', w', hS', ha⟩ := hanchor.read hcS trivial
    obtain ⟨Α', β', τ_p_0', τ_p', τ_c_0', τ_c', v_c', rfl, hTc⟩ := ha
    exact ⟨t ++ S', Α', β', τ_p_0', τ_p', τ_c_0', τ_c', v_c', hm.tgt.append' hS',
      s ++ (S ++ [PathElem.cycle]),
      by rw [Path.append_append']; exact hb.append' (Read.cyclicMutBorrow rfl rfl (.base rfl rfl)),
      .inl ⟨(Path.Below.refl s).append _, hTc⟩⟩
  · obtain ⟨y, hy, hrel⟩ := hm.fwd hb hbad hin
    rcases hrel with hJ | hrel
    · exfalso
      rcases hm.jHead hb hJ with ⟨_, h⟩ | ⟨_, _, h⟩
      · cases h
      · cases h
    · have he := hrel.eq_of_left (fun _ h => by cases h)
      obtain ⟨Α', β', τ_p_0', τ_p', τ_c_0', τ_c', v_c', rfl⟩ :=
        Value.hcvHead_eq_cyclicMutBorrow he.symm
      exact ⟨π, Α', β', τ_p_0', τ_p', τ_c_0', τ_c', v_c', hy,
        hm.childRel hT hb hin hbad hy (e := .cycle) rfl rfl⟩

/-- The image of a cyclic reserved loan targeted by a jump which is not dissolved. -/
theorem crlImage (hm : Env.HcvMove Γ Ω Ω' Bad J s t c c') {T : Value → Value → Prop}
    (hT : T c c') (hanchor : Value.AnchorTargets Γ T c c') {π q : Path} {vis : Bool}
    {ℓ : LoanId} {Α Α'' : BC.LftSet} {β₀ β : Lifetime} {β'' : Option Lifetime}
    {τ_f τ_f_0 τ'_f τ_p : BC.Value} {τs τs'' : List BC.Value} {v_c : Value}
    (hl : EnvRead Ω π (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c))
    (hb : EnvRead Ω q (.cyclicResBorrow ℓ Α'' β₀ β'' τ_f_0 τ'_f τ_p τs'')) (hqJ : ¬ J q)
    (hnd : ¬ BC.LftDead Γ (some β₀)) :
    ∃ π' vis' Α' β' τ_f' τs' v_c',
      EnvRead Ω' π' (.cyclicResLoan vis' ℓ Α' β₀ β' τ_f' τs' v_c') ∧
      Env.HcvMoveRel Ω Ω' Bad s T v_c v_c' := by
  by_cases hbad : Bad π
  · rcases hm.badCrl hbad hl hb with hJ | hd
    · exact (hqJ hJ).elim
    · exact (hnd hd).elim
  by_cases hin : Path.Below s π
  · obtain ⟨hpos, S, hS⟩ := hin
    have hπ : π = s ++ S := Path.ext_of' hpos (by rw [← hS]; rfl)
    rw [hπ] at hl
    have hcS : Read c S (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c) :=
      EnvRead.read_of_append' hm.src hl
    obtain ⟨S', w', hS', ha⟩ := hanchor.read hcS trivial
    obtain ⟨vis', Α', β', τ_f', τs', v_c', rfl, hTc⟩ := ha
    exact ⟨t ++ S', vis', Α', β', τ_f', τs', v_c', hm.tgt.append' hS',
      s ++ (S ++ [PathElem.loan]),
      by rw [Path.append_append']; exact hl.append' (Read.cyclicResLoan rfl rfl (.base rfl rfl)),
      .inl ⟨(Path.Below.refl s).append _, hTc⟩⟩
  · obtain ⟨y, hy, hrel⟩ := hm.fwd hl hbad hin
    rcases hrel with hJ | hrel
    · exfalso
      rcases hm.jHead hl hJ with ⟨_, h⟩ | ⟨_, _, h⟩
      · cases h
      · cases h
    · have he := hrel.eq_of_left (fun _ h => by cases h)
      obtain ⟨vis', Α', β', τ_f', τs', v_c', rfl⟩ := Value.hcvHead_eq_cyclicResLoan he.symm
      exact ⟨π, vis', Α', β', τ_f', τs', v_c', hy,
        hm.childRel hT hl hin hbad hy (e := .loan) rfl rfl⟩

end Env.HcvMove

/-- **`hidden_constraints_valid` along the move of a content** whose relation tracks the logical
    reads for every live shorter lifetime. -/
theorem HiddenConstraintsValid.of_hcvMove {Γ : LftCtx} {Ω Ω' : Env} {Bad J : Path → Prop}
    {s t : Path} {c c' : Value} {T : Value → Value → Prop}
    (hm : Env.HcvMove Γ Ω Ω' Bad J s t c c') (hT : T c c')
    (htrack : ∀ {«λ» : Lifetime}, BC.LftLive Γ «λ» → ∀ {a b : Value}, T a b →
      Value.HcvTrack Γ «λ» T a b)
    (h : HiddenConstraintsValid Γ Ω) : HiddenConstraintsValid Γ Ω' := by
  intro cst hc
  have hlive := LftCtx.hconstraints_shorter_live hc
  obtain ⟨v_l, x, ⟨Tn, n, cons, αs?, τs, vs, ηs, rfl, hη⟩, hroot, hlog⟩ := h cst hc
  have hanchor : Value.AnchorTargets Γ T c c' := (htrack hlive hT).anchor
  -- the segments ending at an ADT value
  have hfin : ∀ {v v' w : Value} {P : PathElems}, Env.HcvMoveRel Ω Ω' Bad s T v v' →
      Read v P w → HiddenPathConds Γ cst.shorter v P → (∃ ηs, w.hcvHead = .adt ηs) →
      ∃ w', HiddenLogicalRead Γ Ω' cst.shorter v' w' ∧ Value.HiddenKey w w' := by
    intro v v' w P hR hw hP hE
    obtain ⟨ηs₀, hadt⟩ := hE
    obtain ⟨Tn₀, n₀, cons₀, αs₀?, τs₀, vs₀, rfl⟩ := Value.hcvHead_eq_adt hadt
    have hk : Value.HiddenKey (.adt Tn₀ n₀ cons₀ αs₀? τs₀ vs₀ ηs₀)
        (.adt Tn₀ n₀ cons₀ αs₀? τs₀ vs₀ ηs₀) := ⟨_, _, _, _, _, _, rfl⟩
    have hEnd : (Value.adt Tn₀ n₀ cons₀ αs₀? τs₀ vs₀ ηs₀).HcvEnd := .inl ⟨ηs₀, rfl⟩
    obtain ⟨q, hv, ⟨-, hTv⟩ | ⟨hq, hv'⟩⟩ := hR
    · obtain ⟨P', w', hw', hP', hk'⟩ :=
        (htrack hlive hTv).seg hw hP hk (fun _ _ _ _ _ _ _ _ h => by cases h)
      exact ⟨w', .read hw' hP', hk'⟩
    · have hnb : ¬ Bad q := by
        have := hm.notBad_of_seg hlive hv hw hP hEnd (P₁ := []) (P₂ := P) rfl
        rwa [Path.append_nil'] at this
      rcases hm.walk hlive hv hq (hv' hnb) hw hP hEnd with
        ⟨-, w', hw', hP', -, hJ | hrel⟩ | ⟨P₁, P₂, -, -, -, hc₂, hP₂, hc₁', hP₁'⟩
      · exfalso
        rcases hm.jHead (hv.append' hw) hJ with ⟨_, h⟩ | ⟨_, _, h⟩
        · cases h
        · cases h
      · exact ⟨w', .read hw' hP',
          Value.HiddenKey.of_hcvHead hk (hrel.eq_of_left (fun _ h => by cases h))⟩
      · obtain ⟨P₂', w', hw', hP₂', hk'⟩ :=
          (htrack hlive hT).seg hc₂ hP₂ hk (fun _ _ _ _ _ _ _ _ h => by cases h)
        exact ⟨w', .read (Read.append hc₁' hw') (ShcPath.append hP₁' hc₁' hP₂'), hk'⟩
  -- the jumps from a cyclic mutable loan
  have hcml : ∀ {v v' : Value} {P : PathElems} {vis : Bool} {ℓ : LoanId} {Α Α' : BC.LftSet}
      {α β : Option Lifetime} {τ_f τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {τs : List BC.Value}
      {π : Path} {v_c : Value}, Env.HcvMoveRel Ω Ω' Bad s T v v' →
      Read v P (.cyclicMutLoan vis ℓ Α α τ_f τs) → HiddenPathConds Γ cst.shorter v P →
      EnvRead Ω π (.cyclicMutBorrow ℓ Α' β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ c'', Env.HcvMoveRel Ω Ω' Bad s T v_c c'' ∧
        ∀ y, HiddenLogicalRead Γ Ω' cst.shorter c'' y →
          HiddenLogicalRead Γ Ω' cst.shorter v' y := by
    intro v v' P vis ℓ Α Α' α β τ_f τ_p_0 τ_p τ_c_0 τ_c τs π v_c hR hw hP hb
    have hk : Value.HiddenKey (.cyclicMutLoan vis ℓ Α α τ_f τs)
        (.cyclicMutLoan vis ℓ Α α τ_f τs) := ⟨_, _, _, _, _, rfl⟩
    have hEnd : (Value.cyclicMutLoan vis ℓ Α α τ_f τs).HcvEnd := .inr (.inl ⟨ℓ, rfl⟩)
    obtain ⟨q, hv, ⟨hin, hTv⟩ | ⟨hq, hv'⟩⟩ := hR
    · obtain ⟨P', w', hw', hP', vis', Α₁, α₁, τ_f₁, τs₁, rfl⟩ :=
        (htrack hlive hTv).seg hw hP hk (fun _ _ _ _ _ _ _ _ h => by cases h)
      obtain ⟨π', Α₂, β₂, τ_p_0', τ_p', τ_c_0', τ_c', v_c', hb', hRc⟩ :=
        hm.cmbImage hT hanchor hb (hv.append' hw) (fun hJ => hm.jNotBelow hJ (hin.append P))
      exact ⟨v_c', hRc, fun y hy => .cml hw' hP' hb' hy⟩
    · have hnb : ¬ Bad q := by
        have := hm.notBad_of_seg hlive hv hw hP hEnd (P₁ := []) (P₂ := P) rfl
        rwa [Path.append_nil'] at this
      rcases hm.walk hlive hv hq (hv' hnb) hw hP hEnd with
        ⟨-, w', hw', hP', hw'e, hJrel⟩ | ⟨P₁, P₂, hPe, hs, -, hc₂, hP₂, hc₁', hP₁'⟩
      · by_cases hJ : J (q ++ P)
        · obtain ⟨rfl, X, W, hX, hXW, hcond⟩ := hm.jCml hJ (hv.append' hw) hb
          have he := hX.det' hw'e
          subst he
          exact ⟨c', ⟨s, hm.src, .inl ⟨Path.Below.refl s, hT⟩⟩, fun y hy =>
            HiddenLogicalRead.prepend (Read.append hw' hXW)
              (ShcPath.append hP' hw' (hcond cst.shorter)) hy⟩
        · rcases hJrel with hJ' | hrel
          · exact (hJ hJ').elim
          · obtain ⟨vis', Α₁, α₁, τ_f₁, τs₁, rfl⟩ :=
              Value.hcvHead_eq_cyclicMutLoan (hrel.eq_of_left (fun _ h => by cases h)).symm
            obtain ⟨π', Α₂, β₂, τ_p_0', τ_p', τ_c_0', τ_c', v_c', hb', hRc⟩ :=
              hm.cmbImage hT hanchor hb (hv.append' hw) hJ
            exact ⟨v_c', hRc, fun y hy => .cml hw' hP' hb' hy⟩
      · obtain ⟨P₂', w', hw', hP₂', vis', Α₁, α₁, τ_f₁, τs₁, rfl⟩ :=
          (htrack hlive hT).seg hc₂ hP₂ hk (fun _ _ _ _ _ _ _ _ h => by cases h)
        have hpos : EnvRead Ω (q ++ P) (.cyclicMutLoan vis ℓ Α α τ_f τs) := hv.append' hw
        have hin : Path.Below s (q ++ P) := by
          rw [hPe, Path.append_append', ← hs]
          exact (Path.Below.refl s).append P₂
        obtain ⟨π', Α₂, β₂, τ_p_0', τ_p', τ_c_0', τ_c', v_c', hb', hRc⟩ :=
          hm.cmbImage hT hanchor hb hpos (fun hJ => hm.jNotBelow hJ hin)
        exact ⟨v_c', hRc, fun y hy =>
          .cml (Read.append hc₁' hw') (ShcPath.append hP₁' hc₁' hP₂') hb' hy⟩
  -- the jumps from a cyclic reserved borrow
  have hcrb : ∀ {v v' : Value} {P : PathElems} {vis : Bool} {ℓ : LoanId} {Α Α' : BC.LftSet}
      {β₀ β' : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f τ_p τ'_f : BC.Value}
      {τs τs' : List BC.Value} {π : Path} {v_c : Value}, Env.HcvMoveRel Ω Ω' Bad s T v v' →
      Read v P (.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs) →
      HiddenPathConds Γ cst.shorter v P →
      EnvRead Ω π (.cyclicResLoan vis ℓ Α' β₀ β' τ'_f τs' v_c) →
      BC.LftLe Γ (some cst.shorter) (some β₀) →
      ∃ c'', Env.HcvMoveRel Ω Ω' Bad s T v_c c'' ∧
        ∀ y, HiddenLogicalRead Γ Ω' cst.shorter c'' y →
          HiddenLogicalRead Γ Ω' cst.shorter v' y := by
    intro v v' P vis ℓ Α Α' β₀ β' β τ_f_0 τ_f τ_p τ'_f τs τs' π v_c hR hw hP hl hβ
    have hk : Value.HiddenKey (.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs)
        (.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs) := ⟨_, _, _, _, _, _, rfl⟩
    have hEnd : (Value.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs).HcvEnd :=
      .inr (.inr ⟨ℓ, β₀, rfl⟩)
    have hjump : ∀ ℓ' Α'' β₀' β'' τ_f_0' τ_f' τ_p' τs'',
        Value.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs =
          .cyclicResBorrow ℓ' Α'' β₀' β'' τ_f_0' τ_f' τ_p' τs'' →
        BC.LftLe Γ (some cst.shorter) (some β₀') := by
      intro ℓ' Α'' β₀' β'' τ_f_0' τ_f' τ_p' τs'' he
      simp only [Value.cyclicResBorrow.injEq] at he
      obtain ⟨-, -, rfl, -⟩ := he
      exact hβ
    have hnd : ¬ BC.LftDead Γ (some β₀) := live_not_dead_of_le hlive hβ
    obtain ⟨q, hv, ⟨hin, hTv⟩ | ⟨hq, hv'⟩⟩ := hR
    · obtain ⟨P', w', hw', hP', Α₁, β₁, τ_f_0₁, τ_f₁, τ_p₁, τs₁, rfl⟩ :=
        (htrack hlive hTv).seg hw hP hk hjump
      obtain ⟨π', vis₂, Α₂, β₂, τ_f₂, τs₂, v_c', hl', hRc⟩ :=
        hm.crlImage hT hanchor hl (hv.append' hw) (fun hJ => hm.jNotBelow hJ (hin.append P)) hnd
      exact ⟨v_c', hRc, fun y hy => .crb hw' hP' hl' hβ hy⟩
    · have hnb : ¬ Bad q := by
        have := hm.notBad_of_seg hlive hv hw hP hEnd (P₁ := []) (P₂ := P) rfl
        rwa [Path.append_nil'] at this
      rcases hm.walk hlive hv hq (hv' hnb) hw hP hEnd with
        ⟨-, w', hw', hP', hw'e, hJrel⟩ | ⟨P₁, P₂, hPe, hs, -, hc₂, hP₂, hc₁', hP₁'⟩
      · by_cases hJ : J (q ++ P)
        · obtain ⟨rfl, X, W, hX, hXW, hcond⟩ := hm.jCrb hJ (hv.append' hw) hl
          have he := hX.det' hw'e
          subst he
          exact ⟨c', ⟨s, hm.src, .inl ⟨Path.Below.refl s, hT⟩⟩, fun y hy =>
            HiddenLogicalRead.prepend (Read.append hw' hXW)
              (ShcPath.append hP' hw' (hcond cst.shorter hβ)) hy⟩
        · rcases hJrel with hJ' | hrel
          · exact (hJ hJ').elim
          · obtain ⟨Α₁, β₁, τ_f_0₁, τ_f₁, τ_p₁, τs₁, rfl⟩ :=
              Value.hcvHead_eq_cyclicResBorrow (hrel.eq_of_left (fun _ h => by cases h)).symm
            obtain ⟨π', vis₂, Α₂, β₂, τ_f₂, τs₂, v_c', hl', hRc⟩ :=
              hm.crlImage hT hanchor hl (hv.append' hw) hJ hnd
            exact ⟨v_c', hRc, fun y hy => .crb hw' hP' hl' hβ hy⟩
      · obtain ⟨P₂', w', hw', hP₂', Α₁, β₁, τ_f_0₁, τ_f₁, τ_p₁, τs₁, rfl⟩ :=
          (htrack hlive hT).seg hc₂ hP₂ hk hjump
        have hpos : EnvRead Ω (q ++ P) (.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs) :=
          hv.append' hw
        have hin : Path.Below s (q ++ P) := by
          rw [hPe, Path.append_append', ← hs]
          exact (Path.Below.refl s).append P₂
        obtain ⟨π', vis₂, Α₂, β₂, τ_f₂, τs₂, v_c', hl', hRc⟩ :=
          hm.crlImage hT hanchor hl hpos (fun hJ => hm.jNotBelow hJ hin) hnd
        exact ⟨v_c', hRc, fun y hy =>
          .crb (Read.append hc₁' hw') (ShcPath.append hP₁' hc₁' hP₂') hl' hβ hy⟩
  -- the root
  obtain ⟨v'_l, hroot', hR₀⟩ : ∃ v'_l, HiddenRoot Γ Ω' cst.shorter v'_l ∧
      Env.HcvMoveRel Ω Ω' Bad s T v_l v'_l := by
    cases hroot with
    | anon _ | bot _ =>
        -- TODO(exadt-w3): a forgotten root (7e3b11d9) along the move of a content: an
        -- anonymous binding or a bottom holding a value keeps a related image in `Ω'`, which
        -- `Env.HcvMove` does not track yet.
        exact sorry
    | @sharedLoan π_l vis ℓ ρ hr hle =>
      have hρ : ¬ BC.LftDead Γ ρ := live_not_dead_of_le hlive hle
      have hnbl : ¬ Bad π_l := by
        intro hbad
        rcases hm.bad hr hbad with ⟨_, h | h, -⟩ | ⟨_, h⟩ | ⟨_, _, h⟩ | ⟨h, -⟩
        · cases h
        · cases h
        · cases h
        · cases h
        · cases h
      obtain ⟨π', vis', ℓ', ρ', v'_l, hr', hle', hR₀⟩ : ∃ π' vis' ℓ' ρ' v'_l,
          EnvRead Ω' π' (.shrLoan vis' ℓ' ρ' v'_l) ∧ BC.LftLe Γ ρ ρ' ∧
          Env.HcvMoveRel Ω Ω' Bad s T v_l v'_l := by
        by_cases hin : Path.Below s π_l
        · obtain ⟨hpos, S, hS⟩ := hin
          have hπ : π_l = s ++ S := Path.ext_of' hpos (by rw [← hS]; rfl)
          rw [hπ] at hr
          obtain ⟨S', w', hS', ha⟩ := hanchor.read (EnvRead.read_of_append' hm.src hr) hρ
          obtain ⟨-, vis', ρ', v'_l, rfl, hle', hTc⟩ := ha
          exact ⟨t ++ S', vis', ℓ, ρ', v'_l, hm.tgt.append' hS', hle',
            s ++ (S ++ [PathElem.loan]),
            by rw [Path.append_append']; exact hr.append' (Read.shrLoan rfl rfl (.base rfl rfl)),
            .inl ⟨(Path.Below.refl s).append _, hTc⟩⟩
        · obtain ⟨y, hy, hrel⟩ := hm.fwd hr hnbl hin
          rcases hrel with hJ | hrel
          · exfalso
            rcases hm.jHead hr hJ with ⟨_, h⟩ | ⟨_, _, h⟩
            · cases h
            · cases h
          · rcases hrel with he | ⟨ρ₀, hρ₀, -, hdead⟩
            · obtain ⟨vis', ℓ', v'_l, rfl⟩ := Value.hcvHead_eq_shrLoan he.symm
              exact ⟨π_l, vis', ℓ', ρ, v'_l, hy, BC.LftLe.refl rfl,
                hm.childRel hT hr hin hnbl hy (e := .loan) rfl rfl⟩
            · simp only [Value.hcvHead, HcvHead.shrLoan.injEq] at hρ₀
              subst hρ₀
              exact (hρ hdead).elim
      exact ⟨v'_l, .sharedLoan hr' (hle.trans hle'), hR₀⟩
  obtain ⟨y, hy, hky⟩ := hlog.transportK (Γ' := Γ) (Ω' := Ω') (μ := cst.shorter)
    (Env.HcvMoveRel Ω Ω' Bad s T) Value.HiddenKey (fun w => ∃ ηs, w.hcvHead = .adt ηs)
    hfin hcml hcrb ⟨ηs, rfl⟩ hR₀
  obtain ⟨Tn', n', cons', αs'?, τs', vs', rfl⟩ := hky
  exact ⟨v'_l, _, ⟨Tn', n', cons', αs'?, τs', vs', ηs, rfl, hη⟩, hroot', hy⟩

/-! ### Instances: the ReorgEnd rules moving a content -/

/-- A position at or below a node, other than the node, lies below one of its children. -/
private theorem notUnder_of_children {Ω : Env} {s π q : Path} {old v : Value}
    (hold : EnvRead Ω π old) (hv : EnvRead Ω q v) (hne : q ≠ π)
    (hch : ∀ e c, old.childAt e = some c → Path.Below s (π ++ [e])) (hq : ¬ Path.Below s q) :
    ¬ (q.pos = π.pos ∧ π.projs <+: q.projs) := by
  rintro ⟨hpos, S, hS⟩
  cases S with
  | nil => exact hne (Path.ext_of' hpos (by rw [← hS, List.append_nil]))
  | cons e S =>
      have hq' : q = π ++ (e :: S) := Path.ext_of' hpos hS.symm
      subst hq'
      have hr := EnvRead.read_of_append' hold hv
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      refine hq ?_
      have he : π ++ (e :: S) = (π ++ [e]) ++ S := Path.append_append' π [e] S
      rw [he]
      exact (hch e c hc).append S

/-- No position other than a leaf lies at or below it. -/
private theorem notUnder_of_leaf {Ω : Env} {π q : Path} {old v : Value}
    (hold : EnvRead Ω π old) (hv : EnvRead Ω q v) (hne : q ≠ π)
    (hleaf : ∀ e, old.childAt e = none) : ¬ (q.pos = π.pos ∧ π.projs <+: q.projs) := by
  rintro ⟨hpos, S, hS⟩
  cases S with
  | nil => exact hne (Path.ext_of' hpos (by rw [← hS, List.append_nil]))
  | cons e S =>
      have hq' : q = π ++ (e :: S) := Path.ext_of' hpos hS.symm
      subst hq'
      have hr := EnvRead.read_of_append' hold hv
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      rw [hleaf e] at hc
      cases hc

private theorem envRead_written {Ω Ω' : Env} {π : Path} {n x : Value} {W : PathElems}
    (hw : EnvWrite Ω π n Ω') (hr : Read n W x) : EnvRead Ω' (π ++ W) x :=
  (EnvWrite.read_append (pos := π.pos) (π := π.projs) hw).mpr hr

private theorem envRead_written_self {Ω Ω' : Env} {π : Path} {n : Value}
    (hw : EnvWrite Ω π n Ω') : EnvRead Ω' π n := by
  have h := envRead_written hw (W := []) (.base rfl rfl)
  rwa [Path.append_nil'] at h

/-- The head conditions of a fake mutable loan entered by `loan` are vacuous. -/
private theorem fmlWrap (vis : Bool) (α : Option Lifetime) (v : Value) (Γk : BC.LftCtx) :
    ∃ W, Read (if vis then .fakeMutLoan α v else v) W v ∧
      ∀ «λ», HiddenPathConds Γk «λ» (if vis then .fakeMutLoan α v else v) W := by
  cases vis with
  | false => exact ⟨[], .base rfl rfl, fun _ => ShcPath.nil⟩
  | true =>
      refine ⟨[.loan], Read.cons_iff.mpr ⟨v, rfl, .base rfl rfl⟩, fun «λ» => ?_⟩
      have hh : HiddenHeadCond Γk «λ» (.fakeMutLoan α v) .loan :=
        HiddenHeadCond.of_ne (fun _ _ _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)
          (fun _ _ _ _ _ _ _ _ _ _ _ h => by cases h)
      exact ShcPath.step rfl hh.1 hh.2.1 hh.2.2.1 hh.2.2.2 ShcPath.nil

private theorem hcvTrack_endSteps {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ {«λ» : Lifetime}, BC.LftLive Γ «λ» → ∀ {a b : Value}, Value.HcvEndSteps D Δ Γ a b →
      Value.HcvTrack Γ «λ» (Value.HcvEndSteps D Δ Γ) a b :=
  fun hlive _ _ h => h.hcvTrack hlive

/-- **ReorgEnd-MutableBorrow-Kill keeps the hidden constraints valid.** The killed borrow (of
    dead initial lifetime) and the loan (a leaf) are blocked; the content moves to the loan's
    place through `subtyped_val_sequence`. -/
theorem HiddenConstraintsValid.mutBorrowKill {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω' : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId} {α₀ α_l : Lifetime}
    {α α'_l : Option Lifetime} {τ_p_0 τ_p τ_f : BC.Value} {τs : List BC.Value}
    {v_c v_f n_b : Value} {Α_l : BC.LftSet} {Λ : Finset LoanId}
    (hb : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c))
    (hl : EnvRead Ω π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs)) (hd : BC.LftDead Γ (some α₀))
    (hw₁ : EnvWrite Ω π_b n_b Ω₁)
    (hseq : subtypedValSequence D Δ (.ext Γ) Α_l Λ v_c (τ_f :: τs) v_f)
    (hw₂ : EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) Ω')
    (h : HiddenConstraintsValid Γ Ω) : HiddenConstraintsValid Γ Ω' := by
  obtain ⟨W, hXW, -⟩ := fmlWrap vis_l α'_l v_f Γ
  refine h.of_hcvMove (Bad := fun q => q = π_b ∨ q = π_l) (J := fun _ => False)
    (s := π_b ++ [PathElem.deref]) (t := π_l ++ W) ⟨?_, envRead_written hw₂ hXW, .inr ⟨π_b, .deref, rfl,
      .inl rfl⟩, ?_, ?_, fun _ h => h.elim, fun h => h.elim, fun h => h.elim, fun h => h.elim,
      fun h => h.elim, ?_, ?_⟩ (subtypedValSequence.hcvEndSteps hseq) hcvTrack_endSteps
  · exact hb.append' (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)
  · intro q v hv hbad hq
    have h₁ := notUnder_of_children hb hv (fun h => hbad (.inl h)) (fun e c hc => by
      cases e with
      | deref => exact Path.Below.refl _
      | var | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc) hq
    have h₂ := notUnder_of_leaf hl hv (fun h => hbad (.inr h)) (fun e => by
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
    obtain ⟨v₁, hv₁, he₁⟩ := hw₁.hcvHead_outside hv h₁
    obtain ⟨v', hv', he₂⟩ := hw₂.hcvHead_outside hv₁ h₂
    exact ⟨v', hv', .inr (.inl (he₁.trans he₂))⟩
  · intro q v hv hbad
    rcases hbad with rfl | rfl
    · have he := hv.det' hb
      subst he
      exact .inl ⟨α₀, .inl rfl, hd⟩
    · have he := hv.det' hl
      subst he
      exact .inr (.inr (.inr ⟨rfl, fun e => by
        cases e with
        | var | deref | loan | bot | cycle | field | ifThenElse => rfl⟩))
  · intro π q _ _ _ _ _ _ _ _ _ _ _ _ _ hbad hcmb _
    rcases hbad with rfl | rfl
    · cases hcmb.det' hb
    · cases hcmb.det' hl
  · intro π q _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbad hcrl _
    rcases hbad with rfl | rfl
    · cases hcrl.det' hb
    · cases hcrl.det' hl

/-- **ReorgEnd-VirtualMutableLoan keeps the hidden constraints valid.** The content moves in
    place, below a fake mutable loan, through `subtyped_val_sequence`. -/
theorem HiddenConstraintsValid.virtualMutLoan {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {π_l : Path} {α₀ α : Lifetime} {α' : Option Lifetime} {v v_f : Value}
    {τ_f : BC.Value} {τs : List BC.Value} {Α_l : BC.LftSet} {Λ : Finset LoanId}
    (hl : EnvRead Ω π_l (.virtualMutLoan α₀ α v τ_f τs))
    (hseq : subtypedValSequence D Δ (.ext Γ) Α_l Λ v (τ_f :: τs) v_f)
    (hw : EnvWrite Ω π_l (.fakeMutLoan α' v_f) Ω')
    (h : HiddenConstraintsValid Γ Ω) : HiddenConstraintsValid Γ Ω' := by
  refine h.of_hcvMove (Bad := fun _ => False) (J := fun _ => False)
    (s := π_l ++ [PathElem.loan]) (t := π_l ++ [PathElem.loan]) ⟨?_, ?_, .inl rfl, ?_, fun _ h => h.elim,
      fun _ h => h.elim, fun h => h.elim, fun h => h.elim, fun h => h.elim, fun h => h.elim,
      fun h => h.elim, fun h => h.elim⟩ (subtypedValSequence.hcvEndSteps hseq) hcvTrack_endSteps
  · exact hl.append' (Read.cons_iff.mpr ⟨v, rfl, .base rfl rfl⟩)
  · exact envRead_written hw (Read.cons_iff.mpr ⟨v_f, rfl, .base rfl rfl⟩)
  · intro q x hx _ hq
    by_cases hql : q = π_l
    · subst hql
      have he := hx.det' hl
      subst he
      exact ⟨_, envRead_written_self hw, .inr (.inl rfl)⟩
    · have h₁ := notUnder_of_children hl hx hql (fun e c hc => by
        cases e with
        | loan => exact Path.Below.refl _
        | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc) hq
      obtain ⟨v', hv', he⟩ := hw.hcvHead_outside hx h₁
      exact ⟨v', hv', .inr (.inl he)⟩

/-- **ReorgEnd-CyclicMutableBorrow keeps the hidden constraints valid.** The cyclic mutable
    borrow is blocked (no segment enters it); its content moves to the loan's place through
    `subtyped_val_sequence`, the jump from the loan becoming an ordinary read. -/
theorem HiddenConstraintsValid.cyclicMutBorrowDissolve {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {allowDead : Bool} {Ω Ω₁ Ω' : Env} {π_b π_l : Path} {vis_l : Bool}
    {ℓ : LoanId} {Α_c : BC.LftSet} {α_l β : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Value} {τs : List BC.Value} {v_c v_f n_b : Value}
    {Α_l : BC.LftSet} {Λ : Finset LoanId} (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hb : EnvRead Ω π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c))
    (hl : EnvRead Ω π_l (.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs))
    (hdisj : Path.Disjoint π_b π_l) (hw₁ : EnvWrite Ω π_b n_b Ω₁)
    (hseq : subtypedValSequence D Δ (.ext Γ) Α_l Λ v_c (τ_f :: τs) v_f)
    (hw₂ : EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α_l v_f else v_f) Ω')
    (h : HiddenConstraintsValid Γ Ω) : HiddenConstraintsValid Γ Ω' := by
  obtain ⟨W, hXW, hXc⟩ := fmlWrap vis_l α_l v_f Γ
  refine h.of_hcvMove (Bad := fun q => q = π_b) (J := fun q => q = π_l)
    (s := π_b ++ [PathElem.cycle]) (t := π_l ++ W) ⟨?_, envRead_written hw₂ hXW,
      .inr ⟨π_b, .cycle, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    (subtypedValSequence.hcvEndSteps hseq) hcvTrack_endSteps
  · exact hb.append' (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)
  · intro q v hv hbad hq
    by_cases hql : q = π_l
    · subst hql
      exact ⟨_, envRead_written_self hw₂, .inl rfl⟩
    · have h₁ := notUnder_of_children hb hv hbad (fun e c hc => by
      cases e with
      | cycle => exact Path.Below.refl _
      | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc) hq
      have h₂ := notUnder_of_leaf hl hv hql (fun e => by
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
      obtain ⟨v₁, hv₁, he₁⟩ := hw₁.hcvHead_outside hv h₁
      obtain ⟨v', hv', he₂⟩ := hw₂.hcvHead_outside hv₁ h₂
      exact ⟨v', hv', .inr (.inl (he₁.trans he₂))⟩
  · intro q v hv hbad
    subst hbad
    have he := hv.det' hb
    subst he
    exact .inr (.inl ⟨ℓ, rfl⟩)
  · intro q v hv hJ
    subst hJ
    have he := hv.det' hl
    subst he
    exact .inl ⟨ℓ, rfl⟩
  · intro q hJ hbad
    subst hJ hbad
    exact hdisj.1 ⟨rfl, List.prefix_refl _⟩
  · intro q hJ hbelow
    subst hJ
    exact hdisj.1 ⟨hbelow.1.symm, (List.prefix_append _ _).trans hbelow.2⟩
  · intro q π vis ℓ' Α Α' α β' τ_f' τ_p_0' τ_p' τ_c_0' τ_c' τs' v_c' hJ hcml hcmb
    subst hJ
    cases hcml.det' hl
    have hπ : π = π_b := hwf.borrowUnique hb hcmb rfl rfl
    subst hπ
    cases hcmb.det' hb
    exact ⟨rfl, _, W, envRead_written_self hw₂, hXW, hXc⟩
  · intro q π _ _ _ _ _ _ _ _ _ _ _ _ _ _ hJ hcrb _
    subst hJ
    cases hcrb.det' hl
  · intro π q _ _ _ _ _ _ _ _ _ _ _ _ _ hbad hcmb hcml
    subst hbad
    cases hcmb.det' hb
    exact hwf.loanUnique hl hcml rfl rfl
  · intro π q _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbad hcrl _
    subst hbad
    cases hcrl.det' hb

/-- **ReorgEnd-ReservedBorrow-Activate keeps the hidden constraints valid.** The reserved loan
    (of dead initial lifetime) and the reserved borrow (a leaf) are blocked; the content moves
    below the new mutable borrow through `subtyped_val_sequence`. -/
theorem HiddenConstraintsValid.resBorrowActivate {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω' : Env} {π_l π_b : Path} {res_l res_b vis : Bool} {ℓ : LoanId}
    {α₀ α_b β₀ : Lifetime} {α_l β_b β_l : Option Lifetime}
    {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Value} {τ_s_l τ_s_b : List BC.Value}
    {v_c v_p n_l n_b : Value} {Α : BC.LftSet} {Λ : Finset LoanId}
    (hl : EnvRead Ω π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l))
    (hb : EnvRead Ω π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b))
    (hd : BC.LftDead Γ (some α₀))
    (hseq : subtypedValSequence D Δ (.ext Γ) Α Λ v_c (τ_p_b :: τ_s_b) v_p)
    (hw₁ : EnvWrite Ω π_l n_l Ω₁) (hw₂ : EnvWrite Ω₁ π_b n_b Ω')
    (htgt : ∃ W, Read n_b W v_p)
    (h : HiddenConstraintsValid Γ Ω) : HiddenConstraintsValid Γ Ω' := by
  obtain ⟨W, hW⟩ := htgt
  refine h.of_hcvMove (Bad := fun q => q = π_l ∨ q = π_b) (J := fun _ => False)
    (s := π_l ++ [PathElem.loan]) (t := π_b ++ W) ⟨?_, envRead_written hw₂ hW,
      .inr ⟨π_l, .loan, rfl, .inl rfl⟩, ?_, ?_, fun _ h => h.elim, fun h => h.elim,
      fun h => h.elim, fun h => h.elim, fun h => h.elim, ?_, ?_⟩
    (subtypedValSequence.hcvEndSteps hseq) hcvTrack_endSteps
  · exact hl.append' (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)
  · intro q v hv hbad hq
    have h₁ := notUnder_of_children hl hv (fun h => hbad (.inl h)) (fun e c hc => by
      cases e with
      | loan => exact Path.Below.refl _
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc) hq
    have h₂ := notUnder_of_leaf hb hv (fun h => hbad (.inr h)) (fun e => by
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
    obtain ⟨v₁, hv₁, he₁⟩ := hw₁.hcvHead_outside hv h₁
    obtain ⟨v', hv', he₂⟩ := hw₂.hcvHead_outside hv₁ h₂
    exact ⟨v', hv', .inr (.inl (he₁.trans he₂))⟩
  · intro q v hv hbad
    rcases hbad with rfl | rfl
    · have he := hv.det' hl
      subst he
      exact .inl ⟨α₀, .inr rfl, hd⟩
    · have he := hv.det' hb
      subst he
      exact .inr (.inr (.inr ⟨rfl, fun e => by
        cases e with
        | var | deref | loan | bot | cycle | field | ifThenElse => rfl⟩))
  · intro π q _ _ _ _ _ _ _ _ _ _ _ _ _ hbad hcmb _
    rcases hbad with rfl | rfl
    · cases hcmb.det' hl
    · cases hcmb.det' hb
  · intro π q _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbad hcrl _
    rcases hbad with rfl | rfl
    · cases hcrl.det' hl
    · cases hcrl.det' hb

/-- **ReorgEnd-CyclicReservedBorrow keeps the hidden constraints valid.** The cyclic reserved
    loan is blocked (no segment enters it); its content moves below the new mutable borrow
    `MB(ℓ, β₀, …)` at the borrow's place through `subtyped_val_sequence`: the jump from the cyclic
    reserved borrow (`λ ≤ β₀`) becomes a dereference of that borrow (same condition). -/
theorem HiddenConstraintsValid.cyclicResBorrowDissolve {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {allowDead : Bool} {Ω Ω₁ Ω' : Env} {π_l π_b : Path} {vis : Bool}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime}
    {τ_f τ_b_0 τ_b τ_p : BC.Value} {τs τs' : List BC.Value} {v_c v_p n_l : Value}
    {Α : BC.LftSet} {Λ : Finset LoanId} (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs'))
    (hdisj : Path.Disjoint π_l π_b)
    (hseq : subtypedValSequence D Δ (.ext Γ) Α Λ v_c (τ_p :: τs') v_p)
    (hw₁ : EnvWrite Ω π_l n_l Ω₁) (hw₂ : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) Ω')
    (h : HiddenConstraintsValid Γ Ω) : HiddenConstraintsValid Γ Ω' := by
  refine h.of_hcvMove (Bad := fun q => q = π_l) (J := fun q => q = π_b)
    (s := π_l ++ [PathElem.loan]) (t := π_b ++ [PathElem.deref]) ⟨?_,
      envRead_written hw₂ (Read.cons_iff.mpr ⟨v_p, rfl, .base rfl rfl⟩),
      .inr ⟨π_l, .loan, rfl, rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    (subtypedValSequence.hcvEndSteps hseq) hcvTrack_endSteps
  · exact hl.append' (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)
  · intro q v hv hbad hq
    by_cases hqb : q = π_b
    · subst hqb
      exact ⟨_, envRead_written_self hw₂, .inl rfl⟩
    · have h₁ := notUnder_of_children hl hv hbad (fun e c hc => by
      cases e with
      | loan => exact Path.Below.refl _
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc) hq
      have h₂ := notUnder_of_leaf hb hv hqb (fun e => by
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => rfl)
      obtain ⟨v₁, hv₁, he₁⟩ := hw₁.hcvHead_outside hv h₁
      obtain ⟨v', hv', he₂⟩ := hw₂.hcvHead_outside hv₁ h₂
      exact ⟨v', hv', .inr (.inl (he₁.trans he₂))⟩
  · intro q v hv hbad
    subst hbad
    have he := hv.det' hl
    subst he
    exact .inr (.inr (.inl ⟨ℓ, β₀, rfl⟩))
  · intro q v hv hJ
    subst hJ
    have he := hv.det' hb
    subst he
    exact .inr ⟨ℓ, β₀, rfl⟩
  · intro q hJ hbad
    subst hJ hbad
    exact hdisj.1 ⟨rfl, List.prefix_refl _⟩
  · intro q hJ hbelow
    subst hJ
    exact hdisj.1 ⟨hbelow.1.symm, (List.prefix_append _ _).trans hbelow.2⟩
  · intro q π _ _ _ _ _ _ _ _ _ _ _ _ _ hJ hcml _
    subst hJ
    cases hcml.det' hb
  · intro q π ℓ' Α Α' β₀' β' β'' τ_f_0' τ_f' τ_p' τ'_f τs₁ τs₂ vis' v_c' hJ hcrb hcrl
    subst hJ
    cases hcrb.det' hb
    have hπ : π = π_l := hwf.loanUnique hl hcrl rfl rfl
    subst hπ
    cases hcrl.det' hl
    refine ⟨rfl, _, [PathElem.deref], envRead_written_self hw₂,
      Read.cons_iff.mpr ⟨v_p, rfl, .base rfl rfl⟩, fun lam hlam => ?_⟩
    exact ShcPath.step rfl (fun _ _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ _ _ _ h => by cases h)
      (fun _ _ _ _ _ _ _ h => by
        cases h
        exact hlam)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h) ShcPath.nil
  · intro π q _ _ _ _ _ _ _ _ _ _ _ _ _ hbad hcmb _
    subst hbad
    cases hcmb.det' hl
  · intro π q _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbad hcrl hcrb
    subst hbad
    cases hcrl.det' hl
    exact .inl (hwf.borrowUnique hb hcrb rfl rfl)

/-- **ReorgEnd-CyclicReservedBorrow-MutableReturn keeps the hidden constraints valid.** The
    cyclic reserved loan is blocked (no segment enters it), and the jump through the cyclic
    reserved borrow needs `λ ≤ β₀` with `β₀` dead; the content (the borrow overwritten by a dead
    mutable borrow, then both `subtyped_val_sequence`s) moves to the loan's place. -/
theorem HiddenConstraintsValid.cyclicResBorrowMutReturn {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω' : Env} {π_l : Path} {Pi_b : PathElems} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β_l : Lifetime} {β_b β'_l : Option Lifetime}
    {τ_f τ_b_0 τ_b τ_p : BC.Value} {τs τs' : List BC.Value} {v_c v'_c v_p v_f : Value}
    {Α₁ Α₂ : BC.LftSet} {Λ₁ Λ₂ : Finset LoanId}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c))
    (hcrb : Read v_c Pi_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs'))
    (hd : BC.LftDead Γ (some β₀))
    (hwc : Write v_c Pi_b (.deadMutBorrow none τ_b_0 τ_b τ_p (latestFuture τ_p τs') []) v'_c)
    (hseq₁ : subtypedValSequence D Δ (.ext Γ) Α₁ Λ₁ v'_c (τ_p :: τs') v_p)
    (hseq₂ : subtypedValSequence D Δ (.ext Γ) Α₂ Λ₂ v_p (τ_f :: τs) v_f)
    (hw : EnvWrite Ω π_l (if vis then .fakeMutLoan β'_l v_f else v_f) Ω')
    (h : HiddenConstraintsValid Γ Ω) : HiddenConstraintsValid Γ Ω' := by
  obtain ⟨W, hXW, -⟩ := fmlWrap vis β'_l v_f Γ
  have hT : Value.HcvEndSteps D Δ Γ v_c v_f :=
    (Value.HcvEndSteps.single (.killCrb hcrb hd hwc rfl (fun e => by
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => rfl))).trans
      ((subtypedValSequence.hcvEndSteps hseq₁).trans (subtypedValSequence.hcvEndSteps hseq₂))
  refine h.of_hcvMove (Bad := fun q => q = π_l) (J := fun _ => False)
    (s := π_l ++ [PathElem.loan]) (t := π_l ++ W) ⟨?_, envRead_written hw hXW,
      .inr ⟨π_l, .loan, rfl, rfl⟩, ?_, ?_, fun _ h => h.elim, fun h => h.elim,
      fun h => h.elim, fun h => h.elim, fun h => h.elim, ?_, ?_⟩ hT hcvTrack_endSteps
  · exact hl.append' (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)
  · intro q v hv hbad hq
    have h₁ := notUnder_of_children hl hv hbad (fun e c hc => by
      cases e with
      | loan => exact Path.Below.refl _
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc) hq
    obtain ⟨v', hv', he⟩ := hw.hcvHead_outside hv h₁
    exact ⟨v', hv', .inr (.inl he)⟩
  · intro q v hv hbad
    subst hbad
    have he := hv.det' hl
    subst he
    exact .inr (.inr (.inl ⟨ℓ, β₀, rfl⟩))
  · intro π q _ _ _ _ _ _ _ _ _ _ _ _ _ hbad hcmb _
    subst hbad
    cases hcmb.det' hl
  · intro π q _ _ _ _ _ _ _ _ _ _ _ _ _ _ hbad hcrl _
    subst hbad
    cases hcrl.det' hl
    exact .inr hd

/-! ### Along the ReorgEnd steps -/

/-- **`hidden_constraints_valid` along one ReorgEnd step.** -/
theorem DirectReorgEnd.hiddenConstraintsValid {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (hwf : Env.WellFormed D Δ Γ Ω true)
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
  | mutBorrowKill hb hl _ hd _ hw₁ _ _ hseq hw₂ =>
      exact HiddenConstraintsValid.mutBorrowKill hb hl hd hw₁ hseq hw₂ h
  | virtualMutLoan hl _ _ _ _ hseq hw =>
      exact HiddenConstraintsValid.virtualMutLoan hl hseq hw h
  | mutBorrowCyclic hb hl hd _ hwc hw =>
      exact h.of_hcvMap (Env.hcvMap_mutBorrowCyclic hb hl hd hwc hw)
  | cyclicMutBorrow hb hl hdisj hw₁ _ _ hseq hw₂ =>
      exact HiddenConstraintsValid.cyclicMutBorrowDissolve hwf hb hl hdisj hw₁ hseq hw₂ h
  | resBorrowActivate hl hb hd _ _ _ hseq hvb hvb' _ _ _ _ _ hw₁ hw₂ =>
      subst hvb hvb'
      refine HiddenConstraintsValid.resBorrowActivate hl hb hd hseq hw₁ hw₂ ?_ h
      split
      · exact ⟨[PathElem.loan, PathElem.deref],
          Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩⟩⟩
      · exact ⟨[PathElem.deref], Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩⟩
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l
      hl hrb hd _ _ hwc _ _ hvl hvl' hvl'' hw =>
      have hnew : ∃ W : PathElems, ∀ {X : PathElems} {x : Value}, Read v'_c X x →
          Read v''_l (W ++ X) x := by
        have h₁ : ∀ {X : PathElems} {x : Value}, Read v'_c X x →
            Read v_l ([PathElem.loan] ++ X) x :=
          fun hx => by
            rw [hvl]
            exact Read.cyclicResLoan rfl rfl hx
        have h₂ : ∃ W₂ : PathElems, ∀ {X : PathElems} {x : Value}, Read v'_c X x →
            Read v'_l (W₂ ++ X) x := by
          rw [hvl']
          split
          · exact ⟨[PathElem.loan, PathElem.loan], fun hx => Read.fakeMutLoan rfl rfl (h₁ hx)⟩
          · exact ⟨[PathElem.loan], fun hx => h₁ hx⟩
        obtain ⟨W₂, h₂⟩ := h₂
        rw [hvl'']
        split
        · exact ⟨PathElem.loan :: W₂, fun hx => Read.activatedResLoan rfl rfl (h₂ hx)⟩
        · exact ⟨W₂, fun hx => h₂ hx⟩
      obtain ⟨W, hm⟩ := Env.hcvMap_resBorrowCyclic hl hrb hd hwc hw hnew
      exact h.of_hcvMap hm
  | cyclicResBorrow hl hb hdisj _ _ hseq hw₁ hw₂ =>
      exact HiddenConstraintsValid.cyclicResBorrowDissolve hwf hl hb hdisj hseq hw₁ hw₂ h
  | cyclicResBorrowMutReturn hl hcrb hd hwc hseq₁ _ _ hseq₂ _ hvf hw =>
      subst hvf
      exact HiddenConstraintsValid.cyclicResBorrowMutReturn hl hcrb hd hwc hseq₁ hseq₂ hw h

/-- **`hidden_constraints_valid` along a checked ReorgEnd trace.** -/
theorem ReorgEnd.Checked.hiddenConstraintsValid {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (hsteps : ReorgEnd.Checked D Δ Γ Ω Ω') (h : HiddenConstraintsValid Γ Ω) :
    HiddenConstraintsValid Γ Ω' := by
  induction hsteps with
  | refl => exact h
  | tail _ hlast ih => exact hlast.2.2.hiddenConstraintsValid hlast.1 ih

end BorrowCheck.LLBCA

end
