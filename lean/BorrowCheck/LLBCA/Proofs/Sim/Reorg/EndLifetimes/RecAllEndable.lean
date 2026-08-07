import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Basic
import BorrowCheck.BC.Proofs.Path

namespace BorrowCheck.BC

inductive Value.VisibleRead : Value → PathElems → Value → Prop where
  | base : ∀ {source target : Value} {P : PathElems},
      P = [] →
      target = source →
      VisibleRead source P target
  | derefBox : ∀ {source target inner : Value}
      {P Q : PathElems},
      source = .box inner →
      P = .deref :: Q →
      VisibleRead inner Q target →
      VisibleRead source P target
  | derefMutBorrow : ∀ {source target : Value}
      {P Q : PathElems} {α : Option Lifetime}
      {τ_p τ_c : Value},
      source = .mutBorrow α τ_p τ_c →
      P = .deref :: Q →
      VisibleRead τ_c Q target →
      VisibleRead source P target
  | mutLoan : ∀ {source target : Value}
      {P Q : PathElems} {α : Option Lifetime}
      {τ : Value},
      source = .mutLoan α τ →
      P = .loan :: Q →
      VisibleRead τ Q target →
      VisibleRead source P target
  | shrLoan : ∀ {source target : Value}
      {P Q : PathElems} {α : Option Lifetime}
      {τ : Value},
      source = .shrLoan α τ →
      P = .loan :: Q →
      VisibleRead τ Q target →
      VisibleRead source P target
  | fieldFst : ∀ {source target τ₀ τ₁ : Value}
      {P Q : PathElems},
      source = .pair τ₀ τ₁ →
      P = .fst :: Q →
      VisibleRead τ₀ Q target →
      VisibleRead source P target
  | fieldSnd : ∀ {source target τ₀ τ₁ : Value}
      {P Q : PathElems},
      source = .pair τ₀ τ₁ →
      P = .snd :: Q →
      VisibleRead τ₁ Q target →
      VisibleRead source P target

theorem Value.VisibleRead.toRead
    {source target : Value} {P : PathElems}
    (h : source.VisibleRead P target) :
    Read source P target := by
  induction h with
  | base hP htarget =>
      exact .base hP htarget
  | derefBox hsource hP hinner ih =>
      exact .derefBox hsource hP ih
  | derefMutBorrow hsource hP hinner ih =>
      exact .derefMutBorrow hsource hP ih
  | mutLoan hsource hP hinner ih =>
      exact .mutLoan hsource hP ih
  | shrLoan hsource hP hinner ih =>
      exact .shrLoan hsource hP ih
  | fieldFst hsource hP hinner ih =>
      exact .fieldFst hsource hP ih
  | fieldSnd hsource hP hinner ih =>
      exact .fieldSnd hsource hP ih

theorem Value.VisibleRead.split
    {source target : Value} {P₀ P₁ : PathElems}
    (h : source.VisibleRead (P₀ ++ P₁) target) :
    ∃ middle,
      source.VisibleRead P₀ middle ∧
      middle.VisibleRead P₁ target := by
  induction P₀ generalizing source with
  | nil =>
      exact ⟨source, .base rfl rfl, h⟩
  | cons e P ih =>
      cases h with
      | base hpath htarget =>
          simp at hpath
      | derefBox hsource hpath hinner =>
          injection hpath with he htail
          subst e
          subst htail
          obtain ⟨middle, h₀, h₁⟩ := ih hinner
          exact ⟨middle,
            .derefBox hsource rfl h₀, h₁⟩
      | derefMutBorrow hsource hpath hinner =>
          injection hpath with he htail
          subst e
          subst htail
          obtain ⟨middle, h₀, h₁⟩ := ih hinner
          exact ⟨middle,
            .derefMutBorrow hsource rfl h₀, h₁⟩
      | mutLoan hsource hpath hinner =>
          injection hpath with he htail
          subst e
          subst htail
          obtain ⟨middle, h₀, h₁⟩ := ih hinner
          exact ⟨middle, .mutLoan hsource rfl h₀, h₁⟩
      | shrLoan hsource hpath hinner =>
          injection hpath with he htail
          subst e
          subst htail
          obtain ⟨middle, h₀, h₁⟩ := ih hinner
          exact ⟨middle, .shrLoan hsource rfl h₀, h₁⟩
      | fieldFst hsource hpath hinner =>
          injection hpath with he htail
          subst e
          subst htail
          obtain ⟨middle, h₀, h₁⟩ := ih hinner
          exact ⟨middle, .fieldFst hsource rfl h₀, h₁⟩
      | fieldSnd hsource hpath hinner =>
          injection hpath with he htail
          subst e
          subst htail
          obtain ⟨middle, h₀, h₁⟩ := ih hinner
          exact ⟨middle, .fieldSnd hsource rfl h₀, h₁⟩

theorem Value.VisibleRead.no_strict_shared_prefix
    {source target : Value} {P Q : PathElems}
    {β : Option Lifetime} {τ : Value}
    (hvisible : source.VisibleRead P target)
    (hprefix : Q <+: P) (hne : Q ≠ P)
    (hshared : Read source Q (.shrBorrow β τ)) :
    False := by
  obtain ⟨suffix, hpath⟩ :=
    PathElems.isPrefix_exists_append hprefix
  subst P
  obtain ⟨middle, hpre, hrest⟩ :=
    hvisible.split
  have hmiddle :=
    Read.det hpre.toRead hshared
  subst middle
  cases suffix with
  | nil =>
      exact hne (by simp)
  | cons e suffix =>
      cases hrest with
      | base hpath htarget =>
          simp at hpath
      | derefBox hsource hpath hinner =>
          simp at hsource
      | derefMutBorrow hsource hpath hinner =>
          simp at hsource
      | mutLoan hsource hpath hinner =>
          simp at hsource
      | shrLoan hsource hpath hinner =>
          simp at hsource
      | fieldFst hsource hpath hinner =>
          simp at hsource
      | fieldSnd hsource hpath hinner =>
          simp at hsource

private theorem PathElems.cons_prefix
    (e : PathElem) {P Q : PathElems}
    (h : P <+: Q) :
    e :: P <+: e :: Q := by
  obtain ⟨suffix, hsuffix⟩ := h
  exact ⟨suffix, by simp [hsuffix]⟩

theorem Read.visible_or_shared_prefix
    {source target : Value} {P : PathElems}
    (hread : Read source P target) :
    source.VisibleRead P target ∨
    ∃ (Q : PathElems) (β : Option Lifetime) (τ : Value),
      Q <+: P ∧ Q ≠ P ∧
      Read source Q (.shrBorrow β τ) := by
  induction hread with
  | base hP htarget =>
      exact Or.inl (.base hP htarget)
  | derefBox hsource hP hinner ih =>
      subst hsource
      subst hP
      rcases ih with hvisible |
          ⟨Q, β, τ, hprefix, hne, hshared⟩
      · exact Or.inl (.derefBox rfl rfl hvisible)
      · exact Or.inr ⟨.deref :: Q, β, τ,
          PathElems.cons_prefix .deref hprefix,
          by
            intro heq
            injection heq with _ htail
            exact hne htail,
          .derefBox rfl rfl hshared⟩
  | derefMutBorrow hsource hP hinner ih =>
      subst hsource
      subst hP
      rcases ih with hvisible |
          ⟨Q, β, τ, hprefix, hne, hshared⟩
      · exact Or.inl (.derefMutBorrow rfl rfl hvisible)
      · exact Or.inr ⟨.deref :: Q, β, τ,
          PathElems.cons_prefix .deref hprefix,
          by
            intro heq
            injection heq with _ htail
            exact hne htail,
          .derefMutBorrow rfl rfl hshared⟩
  | derefShrBorrow hsource hP hinner ih =>
      subst hsource
      subst hP
      exact Or.inr ⟨[], _, _,
        List.nil_prefix, by simp,
        .base rfl rfl⟩
  | mutLoan hsource hP hinner ih =>
      subst hsource
      subst hP
      rcases ih with hvisible |
          ⟨Q, β, τ, hprefix, hne, hshared⟩
      · exact Or.inl (.mutLoan rfl rfl hvisible)
      · exact Or.inr ⟨.loan :: Q, β, τ,
          PathElems.cons_prefix .loan hprefix,
          by
            intro heq
            injection heq with _ htail
            exact hne htail,
          .mutLoan rfl rfl hshared⟩
  | shrLoan hsource hP hinner ih =>
      subst hsource
      subst hP
      rcases ih with hvisible |
          ⟨Q, β, τ, hprefix, hne, hshared⟩
      · exact Or.inl (.shrLoan rfl rfl hvisible)
      · exact Or.inr ⟨.loan :: Q, β, τ,
          PathElems.cons_prefix .loan hprefix,
          by
            intro heq
            injection heq with _ htail
            exact hne htail,
          .shrLoan rfl rfl hshared⟩
  | fieldFst hsource hP hinner ih =>
      subst hsource
      subst hP
      rcases ih with hvisible |
          ⟨Q, β, τ, hprefix, hne, hshared⟩
      · exact Or.inl (.fieldFst rfl rfl hvisible)
      · exact Or.inr ⟨.fst :: Q, β, τ,
          PathElems.cons_prefix .fst hprefix,
          by
            intro heq
            injection heq with _ htail
            exact hne htail,
          .fieldFst rfl rfl hshared⟩
  | fieldSnd hsource hP hinner ih =>
      subst hsource
      subst hP
      rcases ih with hvisible |
          ⟨Q, β, τ, hprefix, hne, hshared⟩
      · exact Or.inl (.fieldSnd rfl rfl hvisible)
      · exact Or.inr ⟨.snd :: Q, β, τ,
          PathElems.cons_prefix .snd hprefix,
          by
            intro heq
            injection heq with _ htail
            exact hne htail,
          .fieldSnd rfl rfl hshared⟩

theorem Value.recAllEndable_iff_visible
    {Γ : LftCtx} {Alpha : Finset Lifetime} :
    ∀ {τ : Value},
      τ.recAllEndable Γ Alpha ↔
      ∀ {P : PathElems} {α : Option Lifetime}
        {τ_p τ_c : Value},
        τ.VisibleRead P (.mutBorrow α τ_p τ_c) →
        (α = none ∨ LftMem α Alpha) →
        Forgettable (Γ.killSet Alpha) none false
          (.mutBorrow α τ_p τ_c) := by
  intro τ
  induction τ with
  | lit l =>
      constructor
      · intro hrec P α τ_p τ_c hread hpending
        cases hread with
        | base hP htarget =>
            simp at htarget
        | derefBox hsource hP hinner =>
            simp at hsource
        | derefMutBorrow hsource hP hinner =>
            simp at hsource
        | mutLoan hsource hP hinner =>
            simp at hsource
        | shrLoan hsource hP hinner =>
            simp at hsource
        | fieldFst hsource hP hinner =>
            simp at hsource
        | fieldSnd hsource hP hinner =>
            simp at hsource
      · intro hvisible
        trivial
  | pair τ₀ τ₁ ih₀ ih₁ =>
      constructor
      · intro hrec P α τ_p τ_c hread hpending
        cases hread with
        | base hP htarget =>
            simp at htarget
        | fieldFst hsource hP hinner =>
            injection hsource
            subst_vars
            exact ih₀.mp hrec.1 hinner hpending
        | fieldSnd hsource hP hinner =>
            injection hsource
            subst_vars
            exact ih₁.mp hrec.2 hinner hpending
        | derefBox hsource hP hinner =>
            simp at hsource
        | derefMutBorrow hsource hP hinner =>
            simp at hsource
        | mutLoan hsource hP hinner =>
            simp at hsource
        | shrLoan hsource hP hinner =>
            simp at hsource
      · intro hvisible
        constructor
        · apply ih₀.mpr
          intro P α τ_p τ_c hread hpending
          exact hvisible
            (.fieldFst rfl rfl hread) hpending
        · apply ih₁.mpr
          intro P α τ_p τ_c hread hpending
          exact hvisible
            (.fieldSnd rfl rfl hread) hpending
  | mutBorrow β σ_p σ_c ihp ihc =>
      constructor
      · intro hrec P α τ_p τ_c hread hpending
        cases hread with
        | base hP htarget =>
            injection htarget
            subst_vars
            exact hrec.1 hpending
        | derefMutBorrow hsource hP hinner =>
            injection hsource
            subst_vars
            exact ihc.mp hrec.2 hinner hpending
        | derefBox hsource hP hinner =>
            simp at hsource
        | mutLoan hsource hP hinner =>
            simp at hsource
        | shrLoan hsource hP hinner =>
            simp at hsource
        | fieldFst hsource hP hinner =>
            simp at hsource
        | fieldSnd hsource hP hinner =>
            simp at hsource
      · intro hvisible
        constructor
        · intro hpending
          exact hvisible (.base rfl rfl) hpending
        · apply ihc.mpr
          intro P α τ_p τ_c hread hpending
          exact hvisible
            (.derefMutBorrow rfl rfl hread) hpending
  | shrBorrow β σ ih =>
      constructor
      · intro hrec P α τ_p τ_c hread hpending
        cases hread with
        | base hP htarget =>
            simp at htarget
        | derefBox hsource hP hinner =>
            simp at hsource
        | derefMutBorrow hsource hP hinner =>
            simp at hsource
        | mutLoan hsource hP hinner =>
            simp at hsource
        | shrLoan hsource hP hinner =>
            simp at hsource
        | fieldFst hsource hP hinner =>
            simp at hsource
        | fieldSnd hsource hP hinner =>
            simp at hsource
      · intro hvisible
        trivial
  | mutLoan β σ ih =>
      constructor
      · intro hrec P α τ_p τ_c hread hpending
        cases hread with
        | base hP htarget =>
            simp at htarget
        | mutLoan hsource hP hinner =>
            injection hsource
            subst_vars
            exact ih.mp hrec hinner hpending
        | derefBox hsource hP hinner =>
            simp at hsource
        | derefMutBorrow hsource hP hinner =>
            simp at hsource
        | shrLoan hsource hP hinner =>
            simp at hsource
        | fieldFst hsource hP hinner =>
            simp at hsource
        | fieldSnd hsource hP hinner =>
            simp at hsource
      · intro hvisible
        apply ih.mpr
        intro P α τ_p τ_c hread hpending
        exact hvisible (.mutLoan rfl rfl hread) hpending
  | shrLoan β σ ih =>
      constructor
      · intro hrec P α τ_p τ_c hread hpending
        cases hread with
        | base hP htarget =>
            simp at htarget
        | shrLoan hsource hP hinner =>
            injection hsource
            subst_vars
            exact ih.mp hrec hinner hpending
        | derefBox hsource hP hinner =>
            simp at hsource
        | derefMutBorrow hsource hP hinner =>
            simp at hsource
        | mutLoan hsource hP hinner =>
            simp at hsource
        | fieldFst hsource hP hinner =>
            simp at hsource
        | fieldSnd hsource hP hinner =>
            simp at hsource
      · intro hvisible
        apply ih.mpr
        intro P α τ_p τ_c hread hpending
        exact hvisible (.shrLoan rfl rfl hread) hpending
  | box σ ih =>
      constructor
      · intro hrec P α τ_p τ_c hread hpending
        cases hread with
        | base hP htarget =>
            simp at htarget
        | derefBox hsource hP hinner =>
            injection hsource
            subst_vars
            exact ih.mp hrec hinner hpending
        | derefMutBorrow hsource hP hinner =>
            simp at hsource
        | mutLoan hsource hP hinner =>
            simp at hsource
        | shrLoan hsource hP hinner =>
            simp at hsource
        | fieldFst hsource hP hinner =>
            simp at hsource
        | fieldSnd hsource hP hinner =>
            simp at hsource
      · intro hvisible
        apply ih.mpr
        intro P α τ_p τ_c hread hpending
        exact hvisible (.derefBox rfl rfl hread) hpending
  | bot σ =>
      constructor
      · intro hrec P α τ_p τ_c hread hpending
        cases hread with
        | base hP htarget =>
            simp at htarget
        | derefBox hsource hP hinner =>
            simp at hsource
        | derefMutBorrow hsource hP hinner =>
            simp at hsource
        | mutLoan hsource hP hinner =>
            simp at hsource
        | shrLoan hsource hP hinner =>
            simp at hsource
        | fieldFst hsource hP hinner =>
            simp at hsource
        | fieldSnd hsource hP hinner =>
            simp at hsource
      · intro hvisible
        trivial

theorem allEndable_iff_recAllEndable
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω : Env} :
    AllEndable Γ Alpha Ω ↔
      Ω.recAllEndable Γ Alpha := by
  constructor
  · intro hall
    cases Ω with
    | mk bindings =>
      intro p hp
      obtain ⟨i, hi, hget⟩ :=
        List.getElem_of_mem hp
      have hget' : bindings[i]? = some p :=
        List.getElem?_eq_some_iff.mpr ⟨hi, hget⟩
      apply Value.recAllEndable_iff_visible.mpr
      intro P α τ_p τ_c hvisible hpending
      have hlook :
          (Env.mk bindings).lookup i = some p.2 := by
        unfold Env.lookup
        rw [hget']
        rfl
      have hread : EnvRead
          (Env.mk bindings) ⟨i, P⟩
          (.mutBorrow α τ_p τ_c) :=
        .base hlook hvisible.toRead
      rcases hall hread hpending with
        ⟨π', β, τ, hprefix, hne, hshared⟩ |
        hforget
      · cases hshared with
        | base hlook' hinner =>
            cases π' with
            | mk pos Q =>
                have hpos := hprefix.1
                change pos = i at hpos
                subst pos
                have hroot :=
                  Option.some.inj (hlook.symm.trans hlook')
                subst_vars
                have hQNe : Q ≠ P := by
                  intro heq
                  apply hne
                  exact congrArg₂ Path.mk rfl heq
                exfalso
                exact hvisible.no_strict_shared_prefix
                  hprefix.2 hQNe hinner
      · exact hforget
  · intro hrec π α τ_p τ_c hread hpending
    cases hread with
    | base hlook hinner =>
        obtain ⟨p, hp, hvalue⟩ :=
          Option.map_eq_some_iff.mp hlook
        subst hvalue
        have hroot :=
          hrec p (List.mem_of_getElem? hp)
        rcases hinner.visible_or_shared_prefix with
          hvisible |
          ⟨Q, β, τ, hprefix, hne, hshared⟩
        · exact Or.inr
            (Value.recAllEndable_iff_visible.mp
              hroot hvisible hpending)
        · exact Or.inl ⟨⟨π.pos, Q⟩, β, τ,
            ⟨rfl, hprefix⟩,
            by
              intro heq
              exact hne (congrArg Path.projs heq),
            .base hlook hshared⟩

theorem Value.recAllEndable_of_forgettable
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {track : Option Lifetime} {inside : Bool}
    {τ : Value}
    (hall : τ.AllLive Γ)
    (hforget : Forgettable (Γ.killSet Alpha)
      track inside τ) :
    τ.recAllEndable Γ Alpha := by
  induction hsize : sizeOf τ using Nat.strong_induction_on
      generalizing τ track inside with
  | h n ih =>
    cases hforget with
    | box htarget hinner =>
      rename_i inner
      subst htarget
      exact ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (τ := inner) hall hinner rfl
    | pair htarget h₀ h₁ =>
      rename_i left right
      subst htarget
      exact ⟨ih (sizeOf left) (by
            simp at hsize ⊢
            omega) (τ := left) hall.1 h₀ rfl,
        ih (sizeOf right) (by
            simp at hsize ⊢
            omega) (τ := right) hall.2 h₁ rfl⟩
    | lit htarget =>
      subst htarget
      trivial
    | mutBorrow htarget hsub hinner =>
      rename_i β τ_p τ_c
      subst htarget
      constructor
      · intro hpending
        exact .mutBorrow rfl hsub hinner
      · exact ih (sizeOf τ_c) (by
            simp at hsize ⊢
            omega) (τ := τ_c) hall.2.2 hinner rfl
    | shrBorrow htarget =>
      subst htarget
      trivial
    | mutLoan htarget hinner hallow =>
      rename_i β inner
      subst htarget
      exact ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (τ := inner) hall.2 hinner rfl
    | shrLoan htarget hinner hallow =>
      rename_i β inner
      subst htarget
      exact ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (τ := inner) hall.2 hinner rfl
    | bot htarget =>
      subst htarget
      trivial

private theorem pending_target_of_subtype
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hΓ : BorrowCheck.LLBCA.LftCtxWellFormed Γ)
    (hgroup : IsEndableLftGroup Γ Alpha)
    {α β : Option Lifetime}
    (hαLive : LftLiveOpt Γ α)
    (hβLive : LftLiveOpt Γ β)
    (hle : LftLe (Γ.killSet Alpha) β α)
    (hpending : α = none ∨ LftMem α Alpha) :
    β = none ∨ LftMem β Alpha := by
  have hdeadAlpha :
      LftDead (Γ.killSet Alpha) α := by
    rcases hpending with hnone | hmem
    · subst α
      exact LftDead.empty
    · cases α with
      | none => exact LftDead.empty
      | some α =>
          exact LftDead.mem (fun hlive => hlive.2 hmem)
  have hdeadBeta :
      LftDead (Γ.killSet Alpha) β :=
    .leDead hdeadAlpha hle
  cases β with
  | none =>
      exact Or.inl rfl
  | some β =>
      exact Or.inr
        (BorrowCheck.LLBCA.BC.IsEndableLftGroup.mem_of_dead_killSet
          hgroup hΓ hβLive hdeadBeta)

theorem Value.recAllEndable_subtype_left
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hΓ : BorrowCheck.LLBCA.LftCtxWellFormed Γ)
    (hgroup : IsEndableLftGroup Γ Alpha)
    {τ τ' : Value}
    (hsub : Subtype (Γ.killSet Alpha) τ τ')
    (hall : τ.AllLive Γ)
    (hall' : τ'.AllLive Γ)
    (hrec : τ'.recAllEndable Γ Alpha) :
    τ.recAllEndable Γ Alpha := by
  have key :
      ∀ {Δ : LftCtx} {source target : Value},
        Subtype Δ source target →
        Δ = Γ.killSet Alpha →
        source.AllLive Γ →
        target.AllLive Γ →
        target.recAllEndable Γ Alpha →
        source.recAllEndable Γ Alpha := by
    intro Δ source target h
    apply Subtype.rec (t := h)
      (motive_1 := fun Δ source target _ =>
        Δ = Γ.killSet Alpha →
        source.AllLive Γ →
        target.AllLive Γ →
        target.recAllEndable Γ Alpha →
        source.recAllEndable Γ Alpha)
      (motive_2 := fun _ _ _ _ _ => True)
    case refl =>
      intro Δ source target heq hΔ hall hall' hrec
      subst target
      exact hrec
    case mutBorrow =>
      intro Δ source target α β τ_p τ'_p τ_c τ'_c
        hsource htarget hle hp hc ihp ihc
        hΔ hall hall' hrec
      subst source
      subst target
      subst Δ
      constructor
      · intro hpending
        have hpending' :=
          pending_target_of_subtype hΓ hgroup
            hall.1 hall'.1 hle hpending
        have hforget' := hrec.1 hpending'
        exact (Subtype.mutBorrow rfl rfl hle hp hc).forgettable_left
          hforget'
      · exact ihc rfl hall.2.2 hall'.2.2 hrec.2
    case shrBorrow =>
      intros
      subst_vars
      trivial
    case mutLoan =>
      intro Δ source target α β τ τ'
        hsource htarget hle hinner ih hΔ hall hall' hrec
      subst source
      subst target
      exact ih hΔ hall.2 hall'.2 hrec
    case shrLoan =>
      intro Δ source target α β τ τ'
        hsource htarget hle hinner ih hΔ hall hall' hrec
      subst source
      subst target
      exact ih hΔ hall.2 hall'.2 hrec
    case box =>
      intro Δ source target τ τ'
        hsource htarget hinner ih hΔ hall hall' hrec
      subst source
      subst target
      exact ih hΔ hall hall' hrec
    case pair =>
      intro Δ source target τ₀ τ₁ τ'₀ τ'₁
        hsource htarget h₀ h₁ ih₀ ih₁
        hΔ hall hall' hrec
      subst source
      subst target
      exact ⟨ih₀ hΔ hall.1 hall'.1 hrec.1,
        ih₁ hΔ hall.2 hall'.2 hrec.2⟩
    case bot =>
      intro Δ source target sourceTy botTy
        hsource htarget hforget hcompat ihForget
        hΔ hall hall' hrec
      subst source
      subst target
      subst Δ
      exact Value.recAllEndable_of_forgettable
        hall hforget
    case mutBorrowDeadRight =>
      intro Δ source target α τ_p τ_c
        htarget hdead hforget hcompat hshape ihForget
        hΔ hall hall' hrec
      subst target
      subst Δ
      exact Value.recAllEndable_of_forgettable
        hall hforget
    case shrBorrowDeadRight =>
      intro Δ source target α τ
        htarget hdead hforget hshape ihForget
        hΔ hall hall' hrec
      subst target
      subst Δ
      exact Value.recAllEndable_of_forgettable
        hall hforget
    case mutLoanDeadLeft =>
      intro Δ source target α τ τ'
        hsource htarget hdead hinner ih
        hΔ hall hall' hrec
      subst source
      subst target
      exact ih hΔ hall.2 hall' hrec
    case shrLoanDeadLeft =>
      intro Δ source target α τ τ'
        hsource htarget hdead hinner ih
        hΔ hall hall' hrec
      subst source
      subst target
      exact ih hΔ hall.2 hall' hrec
    case mutLoanRight =>
      intro Δ source target α τ τ'
        hsource htarget hinner hforget ihInner ihForget
        hΔ hall hall' hrec
      subst source
      subst target
      subst Δ
      exact Value.recAllEndable_of_forgettable
        hall hforget
    case mutLoanSame =>
      intro Δ source target α τ τ'
        hsource htarget hinner ih
        hΔ hall hall' hrec
      subst source
      subst target
      exact ih hΔ hall hall'.2 hrec
    case shrLoanRight =>
      intro Δ source target α τ τ'
        hsource htarget hinner ih
        hΔ hall hall' hrec
      subst source
      subst target
      exact ih hΔ hall hall'.2 hrec
    case box => intros; trivial
    case pair => intros; trivial
    case lit => intros; trivial
    case mutBorrow => intros; trivial
    case shrBorrow => intros; trivial
    case mutLoan => intros; trivial
    case shrLoan => intros; trivial
    case bot => intros; trivial
  exact key hsub rfl hall hall' hrec

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

theorem latestFuture.recAllEndable
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value}
    (hbase : τ_f.recAllEndable Γ Alpha)
    (hall : ∀ τ ∈ τs, τ.recAllEndable Γ Alpha) :
    (latestFuture τ_f τs).recAllEndable Γ Alpha := by
  induction τs generalizing τ_f with
  | nil =>
      exact hbase
  | cons τ τs ih =>
      exact ih (hall τ (by simp))
        (fun value hvalue =>
          hall value (by simp [hvalue]))

theorem Value.AllEndable.read_mutBorrow
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {hidden : Bool} {v r : Value} {P : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hrec : v.AllEndable Γ Alpha hidden)
    (hread : Read v P r)
    (htarget : r = .mutBorrow ℓ α₀ α τ_p v_c)
    (hpending : α = none ∨ BC.LftMem α Alpha) :
    Forgettable (Γ.killSet Alpha) none false
      (.mutBorrow ℓ α₀ α τ_p v_c) := by
  induction hread generalizing hidden ℓ α₀ α τ_p v_c with
  | base hP hr =>
      subst_vars
      exact hrec.1 hpending
  | derefBox hv hP hinner ih =>
      subst hv
      exact ih hrec htarget hpending
  | derefMutBorrow hv hP hinner ih =>
      subst hv
      exact ih hrec.2 htarget hpending
  | deadMutBorrow hv hP hinner ih =>
      subst hv
      exact ih hrec htarget hpending
  | deadShrBorrow hv hP hinner ih =>
      subst hv
      exact ih hrec htarget hpending
  | virtualMutLoan hv hP hinner ih =>
      subst hv
      exact ih hrec.1 htarget hpending
  | fakeMutLoan hv hP hinner ih =>
      subst hv
      exact ih hrec htarget hpending
  | bot hv hP hinner ih =>
      subst hv
      exact ih hrec htarget hpending
  | shrLoan hv hP hinner ih =>
      subst hv
      exact ih hrec htarget hpending
  | fieldFst hv hP hinner ih =>
      subst hv
      exact ih hrec.1 htarget hpending
  | fieldSnd hv hP hinner ih =>
      subst hv
      exact ih hrec.2 htarget hpending

theorem Value.AllEndable.read
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {hidden : Bool} {v r : Value} {P : BC.PathElems}
    (hrec : v.AllEndable Γ Alpha hidden)
    (hread : Read v P r) :
    ∃ hidden', r.AllEndable Γ Alpha hidden' := by
  induction hread generalizing hidden with
  | base hP hr =>
      subst_vars
      exact ⟨hidden, hrec⟩
  | derefBox hv hP hinner ih =>
      subst hv
      exact ih hrec
  | derefMutBorrow hv hP hinner ih =>
      subst hv
      exact ih hrec.2
  | deadMutBorrow hv hP hinner ih =>
      subst hv
      exact ih hrec
  | deadShrBorrow hv hP hinner ih =>
      subst hv
      exact ih hrec
  | virtualMutLoan hv hP hinner ih =>
      subst hv
      exact ih hrec.1
  | fakeMutLoan hv hP hinner ih =>
      subst hv
      exact ih hrec
  | bot hv hP hinner ih =>
      subst hv
      exact ih hrec
  | shrLoan hv hP hinner ih =>
      subst hv
      exact ih hrec
  | fieldFst hv hP hinner ih =>
      subst hv
      exact ih hrec.1
  | fieldSnd hv hP hinner ih =>
      subst hv
      exact ih hrec.2

theorem Value.AllEndable.read_with_forgettable
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {hidden : Bool} {v r : Value} {P : BC.PathElems}
    (hwf : v.WellFormed (Γ.killSet Alpha))
    (hrec : v.AllEndable Γ Alpha hidden)
    (hhidden : hidden = true →
      ∃ track inside,
        Forgettable (Γ.killSet Alpha) track inside v)
    (hread : Read v P r) :
    ∃ hidden',
      r.AllEndable Γ Alpha hidden' ∧
      (hidden' = true →
        ∃ track inside,
          Forgettable (Γ.killSet Alpha) track inside r) := by
  induction hread generalizing hidden with
  | base hP hr =>
      subst_vars
      exact ⟨hidden, hrec, hhidden⟩
  | derefBox hv hP hinner ih =>
      subst hv
      apply ih hwf hrec
      intro htrue
      obtain ⟨track, inside, hforget⟩ := hhidden htrue
      cases hforget with
      | box heq hforget =>
          injection heq
          subst_vars
          exact ⟨track, inside, hforget⟩
      | lit heq => simp at heq
      | pair heq _ _ => simp at heq
      | mutBorrow heq _ _ _ => simp at heq
      | deadMutBorrow heq _ => simp at heq
      | mutLoan heq _ => simp at heq
      | virtualMutLoan heq _ _ => simp at heq
      | fakeMutLoan heq _ _ => simp at heq
      | shrLoan heq _ _ => simp at heq
      | shrBorrow heq => simp at heq
      | deadShrBorrow heq => simp at heq
      | bot heq => simp at heq
  | derefMutBorrow hv hP hinner ih =>
      subst hv
      apply ih hwf.2.2 hrec.2
      intro htrue
      obtain ⟨track, inside, hforget⟩ := hhidden htrue
      cases hforget with
      | mutBorrow heq hto hsub hforget =>
          injection heq
          subst_vars
          exact ⟨_, _, hforget⟩
      | lit heq => simp at heq
      | pair heq _ _ => simp at heq
      | deadMutBorrow heq _ => simp at heq
      | mutLoan heq _ => simp at heq
      | virtualMutLoan heq _ _ => simp at heq
      | fakeMutLoan heq _ _ => simp at heq
      | shrLoan heq _ _ => simp at heq
      | shrBorrow heq => simp at heq
      | deadShrBorrow heq => simp at heq
      | box heq _ => simp at heq
      | bot heq => simp at heq
  | deadMutBorrow hv hP hinner ih =>
      subst hv
      exact ih hwf.2.2.2.2 hrec (fun _ =>
        ⟨none, false, hwf.2.2.2.1⟩)
  | deadShrBorrow hv hP hinner ih =>
      subst hv
      exact ih hwf.2.2.2 hrec (fun _ =>
        ⟨none, false, hwf.2.2.1⟩)
  | virtualMutLoan hv hP hinner ih =>
      subst hv
      exact ih hwf.1 hrec.1 (fun _ =>
        ⟨_, true, hwf.2.2.2.2⟩)
  | fakeMutLoan hv hP hinner ih =>
      subst hv
      apply ih hwf hrec
      intro htrue
      obtain ⟨track, inside, hforget⟩ := hhidden htrue
      cases hforget with
      | fakeMutLoan heq hallow hforget =>
          injection heq
          subst_vars
          exact ⟨track, inside, hforget⟩
      | lit heq => simp at heq
      | pair heq _ _ => simp at heq
      | mutBorrow heq _ _ _ => simp at heq
      | deadMutBorrow heq _ => simp at heq
      | mutLoan heq _ => simp at heq
      | virtualMutLoan heq _ _ => simp at heq
      | shrLoan heq _ _ => simp at heq
      | shrBorrow heq => simp at heq
      | deadShrBorrow heq => simp at heq
      | box heq _ => simp at heq
      | bot heq => simp at heq
  | bot hv hP hinner ih =>
      subst hv
      exact ih hwf.2.2 hrec (fun _ =>
        ⟨none, false, hwf.1⟩)
  | shrLoan hv hP hinner ih =>
      subst hv
      apply ih hwf hrec
      intro htrue
      obtain ⟨track, inside, hforget⟩ := hhidden htrue
      cases hforget with
      | shrLoan heq hallow hforget =>
          injection heq
          subst_vars
          exact ⟨track, inside, hforget⟩
      | lit heq => simp at heq
      | pair heq _ _ => simp at heq
      | mutBorrow heq _ _ _ => simp at heq
      | deadMutBorrow heq _ => simp at heq
      | mutLoan heq _ => simp at heq
      | virtualMutLoan heq _ _ => simp at heq
      | fakeMutLoan heq _ _ => simp at heq
      | shrBorrow heq => simp at heq
      | deadShrBorrow heq => simp at heq
      | box heq _ => simp at heq
      | bot heq => simp at heq
  | fieldFst hv hP hinner ih =>
      subst hv
      apply ih hwf.1 hrec.1
      intro htrue
      obtain ⟨track, inside, hforget⟩ := hhidden htrue
      cases hforget with
      | pair heq hleft hright =>
          injection heq
          subst_vars
          exact ⟨track, inside, hleft⟩
      | lit heq => simp at heq
      | mutBorrow heq _ _ _ => simp at heq
      | deadMutBorrow heq _ => simp at heq
      | mutLoan heq _ => simp at heq
      | virtualMutLoan heq _ _ => simp at heq
      | fakeMutLoan heq _ _ => simp at heq
      | shrLoan heq _ _ => simp at heq
      | shrBorrow heq => simp at heq
      | deadShrBorrow heq => simp at heq
      | box heq _ => simp at heq
      | bot heq => simp at heq
  | fieldSnd hv hP hinner ih =>
      subst hv
      apply ih hwf.2 hrec.2
      intro htrue
      obtain ⟨track, inside, hforget⟩ := hhidden htrue
      cases hforget with
      | pair heq hleft hright =>
          injection heq
          subst_vars
          exact ⟨track, inside, hright⟩
      | lit heq => simp at heq
      | mutBorrow heq _ _ _ => simp at heq
      | deadMutBorrow heq _ => simp at heq
      | mutLoan heq _ => simp at heq
      | virtualMutLoan heq _ _ => simp at heq
      | fakeMutLoan heq _ _ => simp at heq
      | shrLoan heq _ _ => simp at heq
      | shrBorrow heq => simp at heq
      | deadShrBorrow heq => simp at heq
      | box heq _ => simp at heq
      | bot heq => simp at heq

theorem AllEndable.read_mutBorrow
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env}
    (hrec : AllEndable Γ Alpha Ω)
    {π : BC.Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value}
    (hread : EnvRead Ω π
      (.mutBorrow ℓ α₀ α τ_p v_c))
    (hpending : α = none ∨ BC.LftMem α Alpha) :
    Forgettable (Γ.killSet Alpha) none false
      (.mutBorrow ℓ α₀ α τ_p v_c) := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨p, hp, hvalue⟩ :=
        Option.map_eq_some_iff.mp hlook
      have hroot :=
        hrec p (List.mem_of_getElem? hp)
      rw [hvalue] at hroot
      exact hroot.read_mutBorrow hinner rfl hpending

theorem AllEndable.read
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env}
    (hrec : AllEndable Γ Alpha Ω)
    {π : BC.Path} {v : Value}
    (hread : EnvRead Ω π v) :
    ∃ hidden, v.AllEndable Γ Alpha hidden := by
  cases hread with
  | base hlook hinner =>
      obtain ⟨p, hp, hvalue⟩ :=
        Option.map_eq_some_iff.mp hlook
      have hroot :=
        hrec p (List.mem_of_getElem? hp)
      rw [hvalue] at hroot
      exact hroot.read hinner

theorem Env.ReorgInvariant.read_allEndable
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.ReorgInvariant Γ Alpha Ω'_r Ω)
    {π : BC.Path} {v : Value}
    (hread : EnvRead Ω π v) :
    ∃ hidden,
      v.AllEndable Γ Alpha hidden ∧
      (hidden = true →
        ∃ track inside,
          Forgettable (Γ.killSet Alpha) track inside v) := by
  cases hread with
  | @base root hlook hinner =>
      obtain ⟨⟨binder, source⟩, hp, hvalue⟩ :=
        Option.map_eq_some_iff.mp hlook
      change source = root at hvalue
      subst source
      have hmem := List.mem_of_getElem? hp
      have hrootEndable := hinv.2.2.1 (binder, root) hmem
      have hrootWf :=
        hinv.2.2.2.2.2.1.bindingsWf (binder, root) hmem
      apply hrootEndable.read_with_forgettable hrootWf
      · cases binder with
        | mk binder ty =>
            cases binder with
            | anon =>
                intro _
                exact ⟨none, false,
                  hinv.2.2.2.2.2.2.1 hmem rfl⟩
            | named x =>
                intro hfalse
                simp at hfalse
      · exact hinner

theorem subtypeSequence.recAllEndable_all
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    (hΓ : LftCtxWellFormed Γ)
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    {τ_f : BC.Value} {τs : List BC.Value}
    (hseq : subtypeSequence (Γ.killSet Alpha) τ_f τs)
    (hbaseLive : τ_f.AllLive Γ)
    (hallLive : ∀ τ ∈ τs, τ.AllLive Γ)
    (hlatest :
      (latestFuture τ_f τs).recAllEndable Γ Alpha) :
    τ_f.recAllEndable Γ Alpha ∧
      ∀ τ ∈ τs, τ.recAllEndable Γ Alpha := by
  induction τs generalizing τ_f with
  | nil =>
      exact ⟨hlatest, by
        intro τ hτ
        simp at hτ⟩
  | cons τ τs ih =>
      have htail :=
        ih hseq.2 (hallLive τ (by simp))
          (fun value hvalue =>
            hallLive value (by simp [hvalue]))
          hlatest
      have hbase :=
        BC.Value.recAllEndable_subtype_left
          hΓ hgroup hseq.1 hbaseLive
          (hallLive τ (by simp)) htail.1
      exact ⟨hbase, by
        intro value hvalue
        simp only [List.mem_cons] at hvalue
        rcases hvalue with rfl | hvalue
        · exact htail.1
        · exact htail.2 value hvalue⟩

theorem Value.AllEndable.hide
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} :
    ∀ {v : Value},
      v.AllEndable Γ Alpha false →
      v.AllEndable Γ Alpha true := by
  intro v h
  induction hsize : sizeOf v using Nat.strong_induction_on
      generalizing v with
  | h n ih =>
    cases v with
    | lit =>
        trivial
    | pair v₀ v₁ =>
        exact ⟨ih (sizeOf v₀) (by
            simp at hsize ⊢
            omega) h.1 rfl,
          ih (sizeOf v₁) (by
            simp at hsize ⊢
            omega) h.2 rfl⟩
    | mutLoan =>
        simp [Value.AllEndable]
    | mutBorrow ℓ α₀ α τ_p current =>
        exact ⟨h.1, ih (sizeOf current) (by
          simp at hsize ⊢
          omega) h.2 rfl⟩
    | deadMutBorrow α τ_p τ_c inner =>
        cases inner with
        | none => trivial
        | some v => exact h
    | virtualMutLoan =>
        exact ⟨h.1, by simp⟩
    | fakeMutLoan α inner =>
        have hinner :
            inner.AllEndable Γ Alpha false := h
        exact ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hinner rfl
    | shrLoan ℓ α inner =>
        have hinner :
            inner.AllEndable Γ Alpha false := h
        exact ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hinner rfl
    | shrBorrow =>
        trivial
    | deadShrBorrow α τ inner =>
        cases inner with
        | none => trivial
        | some v => exact h
    | box inner =>
        have hinner :
            inner.AllEndable Γ Alpha false := h
        exact ih (sizeOf inner) (by
          simp at hsize ⊢
          omega) (v := inner) hinner rfl
    | bot inner τ =>
        cases inner with
        | none => trivial
        | some v => exact h

end BorrowCheck.LLBCA
