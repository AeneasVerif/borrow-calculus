module

public import BorrowCheck.BC.EvalStatement
public import BorrowCheck.BC.Proofs.Lifetime

@[expose] public section

/-! # Frozen orderings persist along evaluation

Along a BC evaluation, the frozen lifetimes stay frozen and every ordering between them
persists: no rule unfreezes a lifetime, ends a frozen lifetime (`endable_lifetime_ctx`), or
renames it (`Reorg-CollapseLifetimes` and `Reorg-SubstLifetimes` fix the frozen lifetimes).
Together with the premise of `Eval-Loop`, this lets a loop be re-entered from the state reached
at a `continue`: an ordering between lifetimes frozen there that the fixed point derives already
holds there. -/

namespace BorrowCheck.BC

/-- `Γ'` keeps the frozen lifetimes of `Γ` and every ordering between them. -/
def LftCtx.FrozenPersists (Γ Γ' : LftCtx) : Prop :=
  Γ.frozen ⊆ Γ'.frozen ∧
    ∀ γ ∈ Γ.frozen, ∀ γ' ∈ Γ.frozen, LftLe Γ (some γ) (some γ') → LftLe Γ' (some γ) (some γ')

namespace LftCtx.FrozenPersists

theorem refl (Γ : LftCtx) : Γ.FrozenPersists Γ :=
  ⟨fun _ h => h, fun _ _ _ _ h => h⟩

theorem trans {Γ Γ' Γ'' : LftCtx} (h₁ : Γ.FrozenPersists Γ') (h₂ : Γ'.FrozenPersists Γ'') :
    Γ.FrozenPersists Γ'' :=
  ⟨fun _ h => h₂.1 (h₁.1 h), fun γ hγ γ' hγ' h =>
    h₂.2 γ (h₁.1 hγ) γ' (h₁.1 hγ') (h₁.2 γ hγ γ' hγ' h)⟩

theorem of_le {Γ Γ' : LftCtx} (h : Γ.Le Γ') : Γ.FrozenPersists Γ' :=
  ⟨fun α hα => h.2.1 α hα, fun _ _ _ _ hle => h.2.2 _ _ hle⟩

end LftCtx.FrozenPersists

/-- Orderings from a live lifetime survive adding constraints. -/
private theorem lftLe_of_live_mono {Γ Γ' : LftCtx}
    (hc : Γ.constraints ⊆ Γ'.constraints) {a b : Option Lifetime} (h : LftLe Γ a b) :
    ∀ x, a = some x → LftLive Γ x → LftLe Γ' a b := by
  induction h with
  | refl heq => exact fun _ _ _ => .refl heq
  | assum h => exact fun _ _ _ => .assum (hc h)
  | trans h₁ _ ih₁ ih₂ =>
      intro x hx hlx
      obtain ⟨y, rfl, hly⟩ := h₁.live_right x hx hlx
      exact .trans (ih₁ x hx hlx) (ih₂ y rfl hly)
  | deadLe hd =>
      intro x hx hlx
      subst hx
      cases hd with
      | mem hn => exact absurd hlx hn

/-- Orderings from a live lifetime are mapped by any lifetime substitution. -/
private theorem lftLe_substLifetimes_of_live {Γ : LftCtx} {σ : Lifetime → Lifetime}
    {a b : Option Lifetime} (h : LftLe Γ a b) :
    ∀ x, a = some x → LftLive Γ x →
      ∃ y, b = some y ∧ LftLe (LftCtx.substLifetimes σ Γ) (some (σ x)) (some (σ y)) := by
  induction h with
  | refl heq =>
      intro x hx _
      exact ⟨x, heq ▸ hx, .refl rfl⟩
  | assum hc =>
      intro x hx _
      cases hx
      exact ⟨_, rfl, .assum (Finset.mem_image.mpr ⟨_, hc, rfl⟩)⟩
  | trans h₁ _ ih₁ ih₂ =>
      intro x hx hlx
      obtain ⟨y, rfl, hy⟩ := ih₁ x hx hlx
      obtain ⟨y', hy', hly⟩ := h₁.live_right x hx hlx
      cases hy'
      obtain ⟨z, rfl, hz⟩ := ih₂ y rfl hly
      exact ⟨z, rfl, .trans hy hz⟩
  | deadLe hd =>
      intro x hx hlx
      subst hx
      cases hd with
      | mem hn => exact absurd hlx hn

private theorem frozenPersists_substLifetimes {Γ : LftCtx} {σ : Lifetime → Lifetime}
    (hfixed : ∀ α ∈ Γ.frozen, σ α = α) :
    Γ.FrozenPersists (LftCtx.substLifetimes σ Γ) := by
  refine ⟨fun α hα => Finset.mem_image.mpr ⟨α, hα, hfixed α hα⟩, ?_⟩
  intro γ hγ γ' hγ' hle
  obtain ⟨y, hy, hσ⟩ := lftLe_substLifetimes_of_live (σ := σ) hle γ rfl (Γ.frozenLive hγ)
  cases hy
  rwa [hfixed γ hγ, hfixed γ' hγ'] at hσ

theorem DirectReorg.frozenPersists {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ω Ω' : Env} (h : DirectReorg D Δ Γ Ω Γ' Ω') : Γ.FrozenPersists Γ' := by
  classical
  cases h with
  | @endLifetimes Alpha hend _ _ hΓ =>
      subst hΓ
      have hkeep : ∀ α ∈ Γ.frozen, α ∈ (Γ.killSet Alpha).frozen := by
        intro α hα
        by_contra hn
        apply hend
        refine ⟨α, hα, .mem fun hl => hn ?_⟩
        exact Finset.mem_filter.mpr ⟨hα, (Finset.mem_filter.mp hl).2⟩
      exact ⟨hkeep, fun _ _ _ _ hle => LftLe.killSet_mono _ hle⟩
  | equiv hle _ _ => exact .of_le hle
  | freshLifetime _ hΓ _ =>
      subst hΓ
      exact ⟨fun _ h => h, fun γ hγ _ _ hle =>
        lftLe_of_live_mono (Γ := Γ) (Γ' := Γ.addLive _) (fun _ h => h) hle γ rfl (Γ.frozenLive hγ)⟩
  | @addConstraint α β hα hβ _ hΓ _ =>
      subst hΓ
      exact ⟨fun _ h => h, fun γ hγ _ _ hle =>
        lftLe_of_live_mono (Γ := Γ) (Γ' := Γ.addConstraint ⟨α, β⟩ hα hβ)
          (fun _ h => Finset.mem_insert_of_mem h) hle γ rfl (Γ.frozenLive hγ)⟩
  | collapseLifetimes _ _ hnot hfixed hΓ _ =>
      subst hΓ
      exact frozenPersists_substLifetimes fun α hα =>
        hfixed α (fun he => hnot (he ▸ hα))
  | substLifetimes _ hfixed hΓ _ =>
      subst hΓ
      exact frozenPersists_substLifetimes hfixed
  | subtype hΓ _ _ => subst hΓ; exact .refl _
  | freshSymbolic _ _ _ hΓ => subst hΓ; exact .refl _
  | addIfThenElseTrue _ _ _ _ _ _ hΓ => subst hΓ; exact .refl _
  | addIfThenElseFalse _ _ _ _ _ _ hΓ => subst hΓ; exact .refl _

theorem Reorg.frozenPersists {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ω Ω' : Env} (h : Reorg D Δ Γ Ω Γ' Ω') : Γ.FrozenPersists Γ' := by
  have key : ∀ s t : LftCtx × Env,
      Relation.ReflTransGen (fun s t : LftCtx × Env => DirectReorg D Δ s.1 s.2 t.1 t.2) s t →
      s.1.FrozenPersists t.1 := by
    intro s t hst
    induction hst with
    | refl => exact .refl _
    | tail _ hstep ih => exact ih.trans hstep.frozenPersists
  exact key (Γ, Ω) (Γ', Ω') h

/-- Every state outcome of `Out` keeps the frozen lifetimes of `Γ` and their orderings. -/
def Outcome.FrozenPersistSet (Γ : LftCtx) (Out : Set Outcome) : Prop :=
  ∀ o ∈ Out, ∀ r Γ' Ω', o = .state r Γ' Ω' → Γ.FrozenPersists Γ'

private theorem Outcome.lift_state {o : Outcome} {r : Result} {Γ' : LftCtx} {Ω' : Env}
    (h : o.lift = some (.state r Γ' Ω')) : ∃ r', o = .state r' Γ' Ω' := by
  match o, h with
  | .state .«return» _ _, h => cases h; exact ⟨_, rfl⟩
  | .state (.break 0) _ _, h => cases h; exact ⟨_, rfl⟩
  | .state (.break (_ + 1)) _ _, h => cases h; exact ⟨_, rfl⟩
  | .state (.continue (_ + 1)) _ _, h => cases h; exact ⟨_, rfl⟩

/-- An outcome set whose states all keep the context `Γ`. -/
private theorem frozenPersistSet_of_same {Γ : LftCtx} {Out : Set Outcome}
    (h : ∀ o ∈ Out, ∀ r Γ' Ω', o = .state r Γ' Ω' → Γ' = Γ) :
    Outcome.FrozenPersistSet Γ Out := fun o ho r Γ' Ω' he =>
  h o ho r Γ' Ω' he ▸ .refl _

/-- The `Eval-Block-Seq` case of the shrinking: shrink the statement's outcomes, then the
    tail's outcomes after every remaining unit outcome. -/
private theorem shrinkFrozen_seq {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {b : Block} {Out : Set Outcome} {s : Statement} {b_tail : Block} {Γ' : LftCtx} {Ω' : Env}
    {Out_s : Set Outcome} {cont : Outcome → Set Outcome}
    (hb : b = s :: b_tail) (hr : Reorg D Δ Γ Ω Γ' Ω')
    (hnonunit : ∀ o ∈ Out_s, (∀ Γ_o Ω_o, o ≠ .state .unit Γ_o Ω_o) → cont o = {o})
    (hOut : Out = {o' | ∃ o ∈ Out_s, o' ∈ cont o})
    (hs : ∃ Out' ⊆ Out_s, EvalStmt D Δ Γ' Ω' s Out' ∧ Outcome.FrozenPersistSet Γ' Out')
    (iht : ∀ o ∈ Out_s, ∀ Γ_o Ω_o, o = .state .unit Γ_o Ω_o →
      ∃ Out' ⊆ cont o, EvalBlock D Δ Γ_o Ω_o b_tail Out' ∧ Outcome.FrozenPersistSet Γ_o Out') :
    ∃ Out' ⊆ Out, EvalBlock D Δ Γ Ω b Out' ∧ Outcome.FrozenPersistSet Γ Out' := by
  obtain ⟨Os, hOs, hes, hps⟩ := hs
  have hc : ∀ o, ∃ C, (o ∈ Os → ∀ Γ_o Ω_o, o = .state .unit Γ_o Ω_o →
        C ⊆ cont o ∧ EvalBlock D Δ Γ_o Ω_o b_tail C ∧ Outcome.FrozenPersistSet Γ_o C) ∧
      ((∀ Γ_o Ω_o, o ≠ .state .unit Γ_o Ω_o) → C = {o}) := by
    intro o
    by_cases hu : ∃ Γ_o Ω_o, o = .state .unit Γ_o Ω_o
    · obtain ⟨Γ_o, Ω_o, rfl⟩ := hu
      by_cases hm : Outcome.state .unit Γ_o Ω_o ∈ Os
      · obtain ⟨C, hC, he, hp⟩ := iht _ (hOs hm) Γ_o Ω_o rfl
        refine ⟨C, fun _ Γ₁ Ω₁ he' => ?_, fun hne => absurd rfl (hne Γ_o Ω_o)⟩
        cases he'
        exact ⟨hC, he, hp⟩
      · exact ⟨∅, fun h => absurd h hm, fun hne => absurd rfl (hne Γ_o Ω_o)⟩
    · exact ⟨{o}, fun _ Γ_o Ω_o he => absurd ⟨Γ_o, Ω_o, he⟩ hu, fun _ => rfl⟩
  choose cont' hcont' using hc
  subst hOut
  refine ⟨{o' | ∃ o ∈ Os, o' ∈ cont' o}, ?_,
    .seq hb hr hes (fun o ho Γ_o Ω_o he => ((hcont' o).1 ho Γ_o Ω_o he).2.1)
      (fun o _ hne => (hcont' o).2 hne) rfl, ?_⟩
  · rintro o' ⟨o, ho, ho'⟩
    refine ⟨o, hOs ho, ?_⟩
    by_cases hu : ∃ Γ_o Ω_o, o = .state .unit Γ_o Ω_o
    · obtain ⟨Γ_o, Ω_o, he⟩ := hu
      exact ((hcont' o).1 ho Γ_o Ω_o he).1 ho'
    · have hne : ∀ Γ_o Ω_o, o ≠ .state .unit Γ_o Ω_o :=
        fun Γ_o Ω_o he => hu ⟨Γ_o, Ω_o, he⟩
      rw [hnonunit o (hOs ho) hne]
      rw [(hcont' o).2 hne] at ho'
      exact ho'
  · rintro o' ⟨o, ho, ho'⟩ r Γ₂ Ω₂ rfl
    by_cases hu : ∃ Γ_o Ω_o, o = .state .unit Γ_o Ω_o
    · obtain ⟨Γ_o, Ω_o, he⟩ := hu
      have hp₁ := hps o ho .unit Γ_o Ω_o he
      have hp₂ := ((hcont' o).1 ho Γ_o Ω_o he).2.2 _ ho' r Γ₂ Ω₂ rfl
      exact hr.frozenPersists.trans (hp₁.trans hp₂)
    · have hne : ∀ Γ_o Ω_o, o ≠ .state .unit Γ_o Ω_o :=
        fun Γ_o Ω_o he => hu ⟨Γ_o, Ω_o, he⟩
      rw [(hcont' o).2 hne, Set.mem_singleton_iff] at ho'
      subst ho'
      exact hr.frozenPersists.trans (hps _ ho r Γ₂ Ω₂ rfl)

/-- **Frozen orderings persist along evaluation.** BC's branching rules only ask the outcome
    set to *contain* the outcomes of the branches, so an outcome set may contain outcomes that
    no evaluation reaches; every derivation can however be shrunk to one whose state outcomes
    all keep the frozen lifetimes of the initial context and every ordering between them. -/
theorem EvalStmt.shrinkFrozen {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {s : Statement} {Out : Set Outcome} (h : EvalStmt D Δ Γ Ω s Out) :
    EvalStmt D Δ Γ Ω s Out →
      ∃ Out' ⊆ Out, EvalStmt D Δ Γ Ω s Out' ∧ Outcome.FrozenPersistSet Γ Out' := by
  induction h using EvalStmt.rec
    (motive_2 := fun Γ Ω b Out _ => EvalBlock D Δ Γ Ω b Out →
      ∃ Out' ⊆ Out, EvalBlock D Δ Γ Ω b Out' ∧ Outcome.FrozenPersistSet Γ Out') with
  | assign _ _ _ _ _ _ hOut =>
      intro hself
      subst hOut
      exact ⟨_, fun _ h => h, hself, frozenPersistSet_of_same fun o ho r Γ' Ω' he => by
        cases ho; cases he; rfl⟩
  | abort _ hOut =>
      intro hself
      subst hOut
      exact ⟨_, fun _ h => h, hself, fun o ho r Γ' Ω' he => by cases ho; cases he⟩
  | nop _ hOut =>
      intro hself
      subst hOut
      exact ⟨_, fun _ h => h, hself, frozenPersistSet_of_same fun o ho r Γ' Ω' he => by
        cases ho; cases he; rfl⟩
  | «return» _ hOut =>
      intro hself
      subst hOut
      exact ⟨_, fun _ h => h, hself, frozenPersistSet_of_same fun o ho r Γ' Ω' he => by
        cases ho; cases he; rfl⟩
  | «break» _ hOut =>
      intro hself
      subst hOut
      exact ⟨_, fun _ h => h, hself, frozenPersistSet_of_same fun o ho r Γ' Ω' he => by
        cases ho; cases he; rfl⟩
  | «continue» _ hOut =>
      intro hself
      subst hOut
      exact ⟨_, fun _ h => h, hself, frozenPersistSet_of_same fun o ho r Γ' Ω' he => by
        cases ho; cases he; rfl⟩
  | free _ _ _ _ _ hOut =>
      intro hself
      subst hOut
      exact ⟨_, fun _ h => h, hself, frozenPersistSet_of_same fun o ho r Γ' Ω' he => by
        cases ho; cases he; rfl⟩
  | @switch Γ Ω s Out p π τ_lit branches fallback outs out_other hs hacc hlit hcover hbr0 hsub
      hoth0 hsubOther ihb ihOther =>
      intro _
      have hbr : ∀ lv, ∃ O, ∀ b, branches[lv]? = some b →
          O ⊆ outs lv ∧ EvalBlock D Δ Γ Ω b O ∧ Outcome.FrozenPersistSet Γ O := by
        intro lv
        cases hb : branches[lv]? with
        | none => exact ⟨∅, fun b h => by cases h⟩
        | some b =>
            obtain ⟨O, hO, he, hp⟩ := ihb lv b hb (hbr0 lv b hb)
            exact ⟨O, fun b' hb' => by cases hb'; exact ⟨hO, he, hp⟩⟩
      choose outs' houts' using hbr
      obtain ⟨Oo, hOo⟩ : ∃ O, ∀ b, fallback = some b →
          O ⊆ out_other ∧ EvalBlock D Δ Γ Ω b O ∧ Outcome.FrozenPersistSet Γ O := by
        cases hf : fallback with
        | none => exact ⟨∅, fun b h => by cases h⟩
        | some b =>
            obtain ⟨O, hO, he, hp⟩ := ihOther b hf (hoth0 b hf)
            exact ⟨O, fun b' hb' => by cases hb'; exact ⟨hO, he, hp⟩⟩
      refine ⟨{o | (∃ lv b, branches[lv]? = some b ∧ o ∈ outs' lv) ∨
          (∃ b, fallback = some b ∧ o ∈ Oo)}, ?_,
        .switch hs hacc hlit hcover (fun lv b hb => (houts' lv b hb).2.1)
          (fun lv b hb o ho => Or.inl ⟨lv, b, hb, ho⟩) (fun b hb => (hOo b hb).2.1)
          (fun b hb o ho => Or.inr ⟨b, hb, ho⟩), ?_⟩
      · rintro o (⟨lv, b, hb, ho⟩ | ⟨b, hb, ho⟩)
        · exact hsub lv b hb ((houts' lv b hb).1 ho)
        · exact hsubOther b hb ((hOo b hb).1 ho)
      · rintro o (⟨lv, b, hb, ho⟩ | ⟨b, hb, ho⟩)
        · exact (houts' lv b hb).2.2 o ho
        · exact (hOo b hb).2.2 o ho
  | matchCons hs hacc hget hb hsub ih =>
      intro _
      obtain ⟨O, hO, he, hp⟩ := ih hb
      exact ⟨O, fun _ h => hsub (hO h), .matchCons hs hacc hget he (fun _ h => h), hp⟩
  | @matchAdt Γ Ω s Out p π T τs T_d branches αs Ωs outs hs hacc hdecl hbounds hcover hwrites
      hbr0 hsub ih =>
      intro _
      have hbr : ∀ k, ∃ O, ∀ b, branches[k]? = some b →
          O ⊆ outs k ∧ EvalBlock D Δ Γ (Ωs k) b O ∧ Outcome.FrozenPersistSet Γ O := by
        intro k
        cases hb : branches[k]? with
        | none => exact ⟨∅, fun b h => by cases h⟩
        | some b =>
            obtain ⟨O, hO, he, hp⟩ := ih k b hb (hbr0 k b hb)
            exact ⟨O, fun b' hb' => by cases hb'; exact ⟨hO, he, hp⟩⟩
      choose outs' houts' using hbr
      refine ⟨{o | ∃ k b, branches[k]? = some b ∧ o ∈ outs' k}, ?_,
        .matchAdt hs hacc hdecl hbounds hcover hwrites (fun k b hb => (houts' k b hb).2.1)
          (fun k b hb o ho => ⟨k, b, hb, ho⟩), ?_⟩
      · rintro o ⟨k, b, hb, ho⟩
        exact hsub k b hb ((houts' k b hb).1 ho)
      · rintro o ⟨k, b, hb, ho⟩
        exact (houts' k b hb).2.2 o ho
  | loop hs hle hsub hfrozen hvalid hbody hnot hback hOut ih =>
      intro _
      obtain ⟨O, hO, he, hp⟩ := ih hbody
      subst hOut
      refine ⟨{o' | ∃ o ∈ O, o.lift = some o'}, ?_, .loop hs hle hsub hfrozen hvalid he
        (fun o ho => hnot o (hO ho)) (fun o ho => hback o (hO ho)) rfl, ?_⟩
      · rintro o' ⟨o, ho, hl⟩
        exact ⟨o, hO ho, hl⟩
      · rintro o' ⟨o, ho, hl⟩ r Γ' Ω' rfl
        obtain ⟨r', rfl⟩ := Outcome.lift_state hl
        exact (LftCtx.FrozenPersists.of_le hle).trans (hp _ ho r' Γ' Ω' rfl)
  | call =>
      rename_i hOut
      intro hself
      subst hOut
      refine ⟨_, fun _ h => h, hself, frozenPersistSet_of_same fun o ho r Γ' Ω' he => ?_⟩
      rcases ho with ho | ho
      · cases ho
        cases he
      · cases ho
        cases he
        rfl
  | callPtr =>
      rename_i hOut
      intro hself
      subst hOut
      refine ⟨_, fun _ h => h, hself, frozenPersistSet_of_same fun o ho r Γ' Ω' he => ?_⟩
      rcases ho with ho | ho
      · cases ho
        cases he
      · cases ho
        cases he
        rfl
  | switchSymbolic hs hdom ht hf hacc hexpT hbT hexpF hbF hsub ihT ihF =>
      intro _
      obtain ⟨OT, hOT, heT, hpT⟩ := ihT hbT
      obtain ⟨OF, hOF, heF, hpF⟩ := ihF hbF
      refine ⟨OT ∪ OF, ?_,
        .switchSymbolic hs hdom ht hf hacc hexpT heT hexpF heF (fun _ h => h), ?_⟩
      · rintro o (ho | ho)
        · exact hsub (Or.inl (hOT ho))
        · exact hsub (Or.inr (hOF ho))
      · rintro o (ho | ho)
        · exact hpT o ho
        · exact hpF o ho
  | empty _ hr hOut =>
      rename_i hself
      subst hOut
      exact ⟨_, fun _ h => h, hself, fun o ho r Γ' Ω' he => by
        cases ho; cases he; exact hr.frozenPersists⟩
  | @seq Γ Ω b Out s b_tail Γ' Ω' Out_s cont hb hr hstmt htail hnonunit hOut ihs iht =>
      exact shrinkFrozen_seq hb hr hnonunit hOut (ihs hstmt)
        (fun o ho Γ_o Ω_o he => iht o ho Γ_o Ω_o he (htail o ho Γ_o Ω_o he))

/-- **Frozen orderings persist along evaluation**, for blocks (see `EvalStmt.shrinkFrozen`). -/
theorem EvalBlock.shrinkFrozen {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {b : Block} {Out : Set Outcome} (h : EvalBlock D Δ Γ Ω b Out) :
    ∃ Out' ⊆ Out, EvalBlock D Δ Γ Ω b Out' ∧ Outcome.FrozenPersistSet Γ Out' := by
  induction b generalizing Γ Ω Out with
  | nil =>
      cases h with
      | empty _ hr hOut =>
          subst hOut
          exact ⟨_, fun _ h => h, .empty rfl hr rfl, fun o ho r Γ' Ω' he => by
            cases ho; cases he; exact hr.frozenPersists⟩
      | seq hb => cases hb
  | cons s b_tail ih =>
      cases h with
      | empty hb => cases hb
      | seq hb hr hstmt htail hnonunit hOut =>
          cases hb
          exact shrinkFrozen_seq rfl hr hnonunit hOut (hstmt.shrinkFrozen hstmt)
            (fun o ho Γ_o Ω_o he => ih (htail o ho Γ_o Ω_o he))

end BorrowCheck.BC

end
