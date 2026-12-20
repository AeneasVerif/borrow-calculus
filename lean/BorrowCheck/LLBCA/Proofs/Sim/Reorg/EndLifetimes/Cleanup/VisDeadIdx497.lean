module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.OutDRNS465

/-!
# VIS-DEAD at a non-empty index (round m497B, P5a of `reports/bc3-wI-m495.md`)

`reports/bc3-wB-m497.md`. The fold's LLBCα field index `Α = Value.alphaAt ∅ root Q` enters VIS-DEAD
(`Value.visDeadK_m440B`, `Value.visDeadNS_m465A`) only at the crossed borrow `Y`'s CONTENT
comparison, at `filterLe view(Y) (alphaS Α …)`. Every crossing the walk gate selects at the current
frame has a dead / empty view or a hidden unprotected one (MB well-formedness `view ≤ α₀`,
`Env.lftLe_unprot_m99B`); either way its content index is EMPTY when no member of `Α` is hidden
(`BC.LftSet.filterLe_sel_m495I`, `Env.selFlt_m497B`). So VIS-DEAD runs at `Α` itself
(`Value.visDeadKA_m495I`, `Value.visDeadNSA_m497B`), and the Dead-Right crossing it returns is
tracked at `Α` — what `Env.FoldDeadRightAt.of_deadRightAlongN_m440B` consumes. A hidden member of
`Α` comes only from a VISIBLE shared loan of a hidden lifetime crossed on the folded spine
(`Value.alphaAt_noHidden_m497B`): that remainder is R10.3's (P5b).

The m495I lemmas are ported verbatim from the investigator's scratch
`bcsr-par/w4/lean/BorrowCheck/LLBCA/Proofs/Tests/M495IVisDeadIdxScratch.lean` /
`M495IAlphaSNoHidScratch.lean` (names kept). Proof-only; no rule, invariant or definition of the
simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Below a non-live lifetime there are only dead lifetimes (no stored constraint reaches a
    non-live lifetime). (Round m495I.) -/
theorem BC.LftLe.dead_of_le_dead_m495I {Γ : BC.LftCtx} {s t : Option Lifetime}
    (h : BC.LftLe Γ s t) : BC.LftDead Γ t → BC.LftDead Γ s := by
  induction h with
  | refl heq => exact fun hd => heq ▸ hd
  | assum hc =>
      intro hd
      cases hd with
      | dead heq hnl =>
          cases heq
          exact absurd (Γ.liveValid _ hc).2 hnl
      | emptyDead heq => cases heq
  | trans _ _ ih₁ ih₂ => exact fun hd => ih₁ (ih₂ hd)
  | deadLe hd => exact fun _ => hd

/-- **The content index of a borrow with a dead view is empty** (`filterLe` keeps only LIVE
    lifetimes below the view). (Round m495I.) -/
theorem BC.LftSet.filterLe_dead_m495I {Γ : BC.LftCtx} {a : Option Lifetime}
    (ha : BC.LftDead Γ a) (Α : BC.LftSet) : BC.LftSet.filterLe Γ a Α = ∅ := by
  cases a with
  | none => rfl
  | some a =>
      unfold BC.LftSet.filterLe
      ext x
      simp only [Finset.mem_image, Finset.mem_filter, Finset.notMem_empty, iff_false, not_exists,
        not_and]
      intro γ ⟨hγ, hle, _⟩ _
      have hd := BC.LftLe.dead_of_le_dead_m495I hle ha
      cases hd with
      | dead heq hnl =>
          cases heq
          exact hnl hγ
      | emptyDead heq => cases heq

/-- **The content index of a borrow whose view is hidden and unprotected in `Γ^Ω` is empty**, when
    no member of the index is hidden or above an upward target: a live lifetime below the view is
    hidden (and unprotected, `Env.lftLe_unprot_m99B`), and a hidden lifetime is below hidden ones or
    above an upward target (`Env.hctx_lftLe_hidden`). (Round m495I.) -/
theorem BC.LftSet.filterLe_hidUnprot_m495I {Γ : BC.LftCtx} {Ω : Env}
    (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hup : Env.UpWf Γ Ω) {a : Lifetime} (ha : a ∈ Ω.hidden)
    (hap : a ∉ Env.prot Γ Ω) {Α : BC.LftSet}
    (hΑ : ∀ β, some β ∈ Α → β ∉ Ω.hidden ∧
      ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe (Env.hctx Γ Ω) (some c.longer) (some β)) :
    BC.LftSet.filterLe (Env.hctx Γ Ω) (some a) Α = ∅ := by
  unfold BC.LftSet.filterLe
  ext x
  simp only [Finset.mem_image, Finset.mem_filter, Finset.notMem_empty, iff_false, not_exists,
    not_and]
  intro γ ⟨hγ, hle, hβ⟩ _
  obtain ⟨β, hβΑ, hγβ⟩ := hβ
  have hγd : ¬ BC.LftDead (Env.hctx Γ Ω) (some γ) := fun hd => by
    cases hd with
    | dead heq hnl' =>
        cases heq
        exact hnl' hγ
    | emptyDead heq => cases heq
  obtain ⟨g, hg, hgh, -⟩ := Env.lftLe_unprot_m99B hnl hle rfl ha hap hγd
  cases hg
  rcases Env.hctx_lftLe_hidden hnl hup hγβ γ rfl hgh with ⟨y, hy, hyh⟩ | ⟨c, hcu, y, hy, hcy⟩
  · exact (hΑ y (Option.some_injective _ hy ▸ hβΑ)).1 hyh
  · exact (hΑ y (Option.some_injective _ hy ▸ hβΑ)).2 c hcu
      (Env.lftLe_hctx_of_live hcy c.longer rfl (hup.1 c hcu).2)

/-- **Every crossing the gate selects at the current frame has its content compared at `∅`**
    (round m495I): a mutable borrow with `α₀` hidden and unprotected and its view below `α₀` in
    `Γ^Ω` (MB well-formedness) has a dead view or a hidden-unprotected one
    (`Env.lftLe_unprot_m99B`); either way its content index is empty, when no member of the
    index is hidden or above an upward target. -/
theorem BC.LftSet.filterLe_sel_m495I {Γ : BC.LftCtx} {Ω : Env}
    (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hup : Env.UpWf Γ Ω) {α₀ : Lifetime} {α : Option Lifetime}
    (hα₀ : α₀ ∈ Ω.hidden) (hap : α₀ ∉ Env.prot Γ Ω)
    (hle : BC.LftLe (Env.hctx Γ Ω) α (some α₀)) {Α : BC.LftSet}
    (hΑ : ∀ β, some β ∈ Α → β ∉ Ω.hidden ∧
      ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe (Env.hctx Γ Ω) (some c.longer) (some β)) :
    BC.LftSet.filterLe (Env.hctx Γ Ω) α Α = ∅ := by
  by_cases hd : BC.LftDead (Env.hctx Γ Ω) α
  · exact BC.LftSet.filterLe_dead_m495I hd Α
  · obtain ⟨a, rfl, ha, hap'⟩ := Env.lftLe_unprot_m99B hnl hle rfl hα₀ hap hd
    exact BC.LftSet.filterLe_hidUnprot_m495I hnl hup ha hap' hΑ

/-- `filterLe` keeps "no hidden member and no upward-target successor". (Round m497B.) -/
theorem BC.LftSet.filterLe_noHidden_m497B {Γ : BC.LftCtx} {Ω : Env}
    (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hup : Env.UpWf Γ Ω) (a : Option Lifetime) {Α : BC.LftSet}
    (h : ∀ β, some β ∈ Α → β ∉ Ω.hidden ∧
      ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe (Env.hctx Γ Ω) (some c.longer) (some β)) :
    ∀ β, some β ∈ BC.LftSet.filterLe (Env.hctx Γ Ω) a Α → β ∉ Ω.hidden ∧
      ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe (Env.hctx Γ Ω) (some c.longer) (some β) := by
  intro β hβ
  unfold BC.LftSet.filterLe at hβ
  split at hβ
  · simp at hβ
  · simp only [Finset.mem_image, Finset.mem_filter, Option.some.injEq] at hβ
    obtain ⟨γ, ⟨-, -, b, hb, hγb⟩, rfl⟩ := hβ
    refine ⟨fun hγh => ?_, fun c hcu hcγ => ?_⟩
    · rcases Env.hctx_lftLe_hidden hnl hup hγb γ rfl hγh with ⟨y, hy, hyh⟩ | ⟨c, hcu, y, hy, hcy⟩
      · exact (h y (Option.some_injective _ hy ▸ hb)).1 hyh
      · exact (h y (Option.some_injective _ hy ▸ hb)).2 c hcu
          (Env.lftLe_hctx_of_live hcy c.longer rfl (hup.1 c hcu).2)
    · exact (h b hb).2 c hcu (hcγ.trans hγb)

/-- The index tracked along a structural path keeps "no hidden member and no upward-target
    successor". (Round m495I.) -/
theorem BC.Ty.alphaS_noHidden_m495I {Γ : BC.LftCtx} {Ω : Env}
    (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hup : Env.UpWf Γ Ω) (Α : BC.LftSet) (σ : BC.Ty)
    (Q : BC.PathElems)
    (h : ∀ β, some β ∈ Α → β ∉ Ω.hidden ∧
      ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe (Env.hctx Γ Ω) (some c.longer) (some β)) :
    ∀ β, some β ∈ BC.Ty.alphaS (Env.hctx Γ Ω) Α σ Q → β ∉ Ω.hidden ∧
      ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe (Env.hctx Γ Ω) (some c.longer) (some β) := by
  fun_induction BC.Ty.alphaS (Env.hctx Γ Ω) Α σ Q with
  | case1 Α τ P ih => exact ih h
  | case2 Α a _ τ_c P ih => exact ih (BC.LftSet.filterLe_noHidden_m497B hnl hup _ h)
  | case3 Α τs i P τ _ ih => exact ih h
  | case4 => exact h
  | case5 Α _ _ _ υs k P υ _ ih => exact ih h
  | case6 => exact h
  | case7 => exact h

/-- **The fold's LLBCα index has no hidden member or upward-target successor unless its folded
    spine crosses a VISIBLE shared loan of such a lifetime** (round m497B). -/
theorem Value.alphaAt_noHidden_m497B {Γ : BC.LftCtx} {Ω : Env}
    (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hup : Env.UpWf Γ Ω) :
    ∀ (Q : PathElems) (v : Value) (Α : BC.LftSet), v.FoldedSpineAlong Q →
      (∀ β, some β ∈ Α → β ∉ Ω.hidden ∧
        ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe (Env.hctx Γ Ω) (some c.longer) (some β)) →
      (∀ (Q₁ Q₂ : PathElems) (ℓ : LoanId) (η : Lifetime) (u : Value), Q = Q₁ ++ .loan :: Q₂ →
        Read v Q₁ (.shrLoan true ℓ (some η) u) → η ∉ Ω.hidden ∧
          ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe (Env.hctx Γ Ω) (some c.longer) (some η)) →
      ∀ β, some β ∈ Value.alphaAt (Env.hctx Γ Ω) Α v Q → β ∉ Ω.hidden ∧
        ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe (Env.hctx Γ Ω) (some c.longer) (some β)
  | [], _, _, _, hΑ, _ => by simpa only [Value.alphaAt] using hΑ
  | e :: Q, v, Α, hs, hΑ, hsl => by
      /- the path below a child `c` of `v` (read by `e`) inherits the shared-loan premise -/
      have hdown : ∀ c, v.childAt e = some c →
          ∀ (Q₁ Q₂ : PathElems) (ℓ : LoanId) (η : Lifetime) (u : Value), Q = Q₁ ++ .loan :: Q₂ →
            Read c Q₁ (.shrLoan true ℓ (some η) u) → η ∉ Ω.hidden ∧
              ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe (Env.hctx Γ Ω) (some c.longer) (some η) :=
        fun c hc Q₁ Q₂ ℓ η u he hr =>
          hsl (e :: Q₁) Q₂ ℓ η u (by rw [he]; rfl) (Read.cons_iff.mpr ⟨c, hc, hr⟩)
      cases v with
      | box d =>
          cases e with
          | deref =>
              simp only [Value.alphaAt]
              exact Value.alphaAt_noHidden_m497B hnl hup Q d Α hs hΑ (hdown d rfl)
          | var | loan | cycle | bot | field | ifThenElse => exact (show False from hs).elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p d =>
          cases e with
          | deref =>
              simp only [Value.alphaAt]
              exact Value.alphaAt_noHidden_m497B hnl hup Q d _ hs
                (BC.LftSet.filterLe_noHidden_m497B hnl hup _ hΑ) (hdown d rfl)
          | var | loan | cycle | bot | field | ifThenElse => exact (show False from hs).elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hs'⟩ := hs
              simp only [Value.alphaAt, hc]
              exact Value.alphaAt_noHidden_m497B hnl hup Q c Α hs' hΑ (hdown c (by simp [Value.childAt, hc]))
          | var | loan | cycle | bot | deref | ifThenElse => exact (show False from hs).elim
      | adt T n cons αs τs vs ηs ζ φ =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hs'⟩ := hs
              simp only [Value.alphaAt, hc]
              exact Value.alphaAt_noHidden_m497B hnl hup Q c Α hs' hΑ (hdown c (by simp [Value.childAt, hc]))
          | var | loan | cycle | bot | deref | ifThenElse => exact (show False from hs).elim
      | variants T n τs vs V =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hs'⟩ := hs
              simp only [Value.alphaAt, hc]
              exact Value.alphaAt_noHidden_m497B hnl hup Q c Α hs' hΑ (hdown c (by simp [Value.childAt, hc]))
          | var | loan | cycle | bot | deref | ifThenElse => exact (show False from hs).elim
      | fakeMutLoan a d =>
          cases e with
          | loan =>
              simp only [Value.alphaAt]
              exact Value.alphaAt_noHidden_m497B hnl hup Q d Α hs hΑ (hdown d rfl)
          | var | field | cycle | bot | deref | ifThenElse => exact (show False from hs).elim
      | shrLoan vis ℓ a d =>
          cases e with
          | loan =>
              simp only [Value.alphaAt]
              refine Value.alphaAt_noHidden_m497B hnl hup Q d _ hs ?_ (hdown d rfl)
              cases vis with
              | false => simpa only [Bool.false_eq_true, if_false] using hΑ
              | true =>
                  simp only [if_true, Finset.mem_insert]
                  rintro β (hβ | hβ)
                  · subst hβ
                    exact hsl [] Q ℓ β d rfl (.base rfl rfl)
                  · exact hΑ β hβ
          | var | field | cycle | bot | deref | ifThenElse => exact (show False from hs).elim
      | resLoan res ℓ α₀ α τ_p d l₁ l₂ l₃ l₄ l₅ =>
          cases e with
          | loan =>
              cases res with
              | true =>
                  simp only [Value.alphaAt]
                  exact Value.alphaAt_noHidden_m497B hnl hup Q d _ hs
                    (BC.LftSet.filterLe_noHidden_m497B hnl hup _ hΑ) (hdown d rfl)
              | false => exact (show False from hs).elim
          | var | field | cycle | bot | deref | ifThenElse => exact (show False from hs).elim
      | activatedResLoan a b c τ σ d =>
          cases e with
          | loan =>
              simp only [Value.alphaAt]
              exact Value.alphaAt_noHidden_m497B hnl hup Q d Α hs hΑ (hdown d rfl)
          | var | field | cycle | bot | deref | ifThenElse => exact (show False from hs).elim
      | activatedResBorrow a b c τ d =>
          cases e with
          | loan =>
              simp only [Value.alphaAt]
              exact Value.alphaAt_noHidden_m497B hnl hup Q d Α hs hΑ (hdown d rfl)
          | var | field | cycle | bot | deref | ifThenElse => exact (show False from hs).elim
      | ifThenElse a b d c f =>
          cases e with
          | ifThenElse =>
              simp only [Value.alphaAt]
              exact Value.alphaAt_noHidden_m497B hnl hup Q d Α hs hΑ (hdown d rfl)
          | var | field | cycle | bot | deref | loan => exact (show False from hs).elim
      | _ => cases e with | _ => exact (show False from hs).elim

/-- **A hidden or upward-target-successor member of the fold's LLBCα index is a visible shared
    loan on its folded spine** (round m497B). -/
theorem Value.alphaAt_hiddenSL_m497B {Γ : BC.LftCtx} {Ω : Env}
    (hnl : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hup : Env.UpWf Γ Ω) {root : Value} {Q : PathElems}
    (hQ : root.FoldedSpineAlong Q)
    (hH : ∃ η, some η ∈ Value.alphaAt (Env.hctx Γ Ω) ∅ root Q ∧
      (η ∈ Ω.hidden ∨ ∃ c ∈ Ω.upConstraints, BC.LftLe (Env.hctx Γ Ω) (some c.longer) (some η))) :
    ∃ (Q₁ Q₂ : PathElems) (ℓ : LoanId) (η : Lifetime) (u : Value), Q = Q₁ ++ .loan :: Q₂ ∧
      Read root Q₁ (.shrLoan true ℓ (some η) u) ∧
      (η ∈ Ω.hidden ∨ ∃ c ∈ Ω.upConstraints, BC.LftLe (Env.hctx Γ Ω) (some c.longer) (some η)) := by
  by_contra hn
  obtain ⟨η, hη, hηh⟩ := hH
  have hok := Value.alphaAt_noHidden_m497B hnl hup Q root ∅ hQ (by simp) (fun Q₁ Q₂ ℓ η' u he hr =>
    ⟨fun hh => hn ⟨Q₁, Q₂, ℓ, η', u, he, hr, .inl hh⟩,
      fun c hcu hle => hn ⟨Q₁, Q₂, ℓ, η', u, he, hr, .inr ⟨c, hcu, hle⟩⟩⟩) η hη
  rcases hηh with hh | ⟨c, hcu, hle⟩
  · exact hok.1 hh
  · exact hok.2 c hcu hle

/-- **The walk gate's current-frame selection compares the crossed content at `∅`** (round m497B). -/
theorem Env.selFlt_m497B {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω) {i : Nat} {root : Value} {Q : PathElems}
    (hcur : i < Ω.curFrame.bindings.length) {α₀ : Lifetime} {α : Option Lifetime}
    (hle : BC.LftLe (Env.hctx Γ Ω) α (some α₀))
    (hsel : Env.WalkGate D Γ Tr Ω i root Q α₀ α ∨ Env.DrMemberSel_m294A Γ Ω i α₀ α)
    {Α : BC.LftSet}
    (hΑ : ∀ β, some β ∈ Α → β ∉ Ω.hidden ∧
      ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe (Env.hctx Γ Ω) (some c.longer) (some β)) :
    BC.LftSet.filterLe (Env.hctx Γ Ω) α Α = ∅ := by
  have hoff : ∀ d, Ω.curFrame.bindings.length ≤ Call.Env.outOffset (d + 1) Ω := fun d => by
    simp only [Call.Env.outOffset]
    omega
  rcases hsel with
    (⟨hge₂, -⟩ | ⟨d, hd, -⟩ | ⟨hs, -⟩ | ⟨hge₂, -⟩ | ⟨rfl, -⟩ | ⟨a, rfl, ha, -⟩) | ⟨hge₂, -⟩
  · exact absurd hge₂ (by omega)
  · exact absurd (le_trans (hoff d) hd) (by omega)
  · rcases hs with hα | ⟨ho, -⟩
    · obtain ⟨hαh, hαp⟩ := Finset.mem_sdiff.mp hα
      exact BC.LftSet.filterLe_sel_m495I hhw.not_live hup (List.mem_toFinset.mp hαh) hαp hle hΑ
    · exact absurd ho (by simp only [Env.OutsideCurFrame]; omega)
  · exact absurd hge₂ (by omega)
  · rfl
  · obtain ⟨hah, hap⟩ := Finset.mem_sdiff.mp ha
    exact BC.LftSet.filterLe_sel_m495I hhw.not_live hup (List.mem_toFinset.mp hah) hap
      (.reflOld rfl) hΑ
  · exact absurd hge₂ (by omega)

/-- **`Env.selFlt_m497B` at a crossing of a fold's field** (round m497B). -/
theorem Env.selFltK_m497B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop} {Ω : Env}
    {ad : Bool} (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω) (hwf : Env.WellFormed D Δ Γ Ω ad)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    (hb : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hcur : i < Ω.curFrame.bindings.length) {P₁ : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrY : Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hsel : Env.WalkGate D Γ Tr Ω i root Q α₀ α ∨ Env.DrMemberSel_m294A Γ Ω i α₀ α)
    (hnh : ∀ η, some η ∈ Value.alphaAt (Env.hctx Γ Ω) ∅ root Q → η ∉ Ω.hidden ∧
      ∀ c ∈ Ω.upConstraints, ¬ BC.LftLe (Env.hctx Γ Ω) (some c.longer) (some η)) :
    BC.LftSet.filterLe (Env.hctx Γ Ω) α
      (BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
        (PathElems.toBCS P₁)) = ∅ := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hb]
  have hEY : EnvRead Ω ⟨i, Q ++ .field k :: P₁⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    .base hl (hrK.append (Read.cons_iff.mpr ⟨_, by simp [Value.childAt, hk], hrY⟩))
  exact Env.selFlt_m497B hhw hup hcur (hwf.view_le_init hEY) hsel
    (BC.Ty.alphaS_noHidden_m495I hhw.not_live hup _ _ _ hnh)

/-- **VIS-DEAD at any index** (round m495I; `Value.visDeadK_m440B` with the field `fv` typed at an
    arbitrary index `Α` — the fold's LLBCα value index — in place of `∅`). The only place the
    index enters the old proof is the crossed borrow `Y`'s CONTENT comparison, at
    `filterLe view(Y) (alphaS Α fv P₁)`; when that is empty (`hflt`: every selected crossing at
    the current frame — dead or `∅` view, `BC.LftSet.filterLe_dead_m495I`; hidden unprotected
    view with a non-hidden index, `BC.LftSet.filterLe_hidUnprot_m495I`), the proof is the old one
    and the Dead-Right crossing it returns is tracked at `Α`. -/
theorem Value.visDeadKA_m495I {Δ : TyVarCtx} {Γh : BC.LftCtx} {Α : BC.LftSet}
    {fv f' C : Value} {F : BC.Ty} {P P₁ P₂ : PathElems} {β : Option Lifetime}
    {τ'_p τ'_c : BC.Ty} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w w' : Value}
    (hfw : fv.toBC.WellFormed D Δ.toBC) (hFw : F.WellFormed D Δ.toBC)
    (hsub : BC.SubtypeTF D Δ.toBC Γh Α fv.toBC F)
    (hflt : BC.LftSet.filterLe Γh α (BC.Ty.alphaS Γh Α fv.toBC (PathElems.toBCS P₁)) = ∅)
    (hgY : ∀ (b : Option Lifetime) (p c : BC.Ty),
      BC.Ty.StructAt F (PathElems.toBCS P₁) (.mutBorrow (BC.LftVar.ofOpt b) p c) →
      BC.LftDead Γh b → BC.Subtype D Δ.toBC Γh ∅ c p)
    (hP : fv.StructAlong P)
    (hnode : BC.Ty.StructAt F (PathElems.toBCS P) (.mutBorrow β τ'_p τ'_c))
    (hrC : Read fv P C)
    (hwP : Write fv P (.deadMutBorrow β τ'_p τ'_p τ'_c τ'_c (some C)) f')
    (hPe : P = P₁ ++ .deref :: P₂)
    (hrY : Read fv P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hrY' : Read f' P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w'))
    (hnt : ¬ HasType D Δ Γh ∅ w' τ_p) :
    BC.SubtypeTF.DeadRightAlong D Δ.toBC Γh Α fv.toBC F (PathElems.toBCS P) ∨
    ∃ (b : Option Lifetime) (p c : BC.Ty),
      BC.Ty.StructAt F (PathElems.toBCS P₁) (.mutBorrow b p c) ∧ ¬ BC.LftDead Γh b ∧
      BC.LftGe Γh α b := by
  subst hPe
  obtain ⟨hP₁, hw₂⟩ := Value.StructAlong.split_fw hP hrY
  change w.StructAlong P₂ at hw₂
  obtain ⟨y, hy, hyC⟩ := Read.split hrC
  cases Read.det hy hrY
  obtain ⟨c₀, hc₀, hrw⟩ := Read.cons_iff.mp hyC
  simp only [Value.childAt, Option.some.injEq] at hc₀
  subst hc₀
  obtain ⟨w'', hww, hrY''⟩ := Write.crossed_content hwP hrY
  cases Read.det hrY'' hrY'
  have htoP : PathElems.toBCS (P₁ ++ .deref :: P₂) =
      PathElems.toBCS P₁ ++ .deref :: PathElems.toBCS P₂ := by
    rw [PathElems.toBCS_append_m409B]
    rfl
  rw [htoP] at hnode ⊢
  obtain ⟨m, hm, hmu⟩ := BC.Ty.StructAt.split_drr hnode
  have hσY : BC.Ty.StructAt fv.toBC (PathElems.toBCS P₁)
      (.mutBorrow α τ_p w.toBC) := by
    have h := Read.structAt_toBC hrY hP₁
    simp only [Value.toBC] at h
    exact h
  have hwY := hσY.wellFormed hfw
  obtain ⟨-, -, hwfw, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwY
  have hwm := hm.wellFormed hFw
  rcases BC.SubtypeTF.structPath_inv hσY hfw hsub with ⟨τu, hstu, hsubY, -⟩ |
      ⟨Q₁, e, Q₂, τ₁, hQe, hst₁, hnh⟩ | ⟨Q₁, Q₂, a₁, b₁, t₁, t₂, t₃, t₄, hQ, hσ₁, hτ₁, hdr⟩
  · cases hstu.det hm
    cases hmu with
    | box _ => cases hsubY with | _ => simp only [reduceCtorEq] at *
    | @mutBorrow x p c _ _ hcu =>
        obtain ⟨-, hwp, -, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwm
        obtain ⟨b, rfl, ⟨hge, hp, hc, -⟩ | hodr⟩ :=
          BC.SubtypeTF.mutBorrow_cong_or_dr_m440B hsubY hwp
        · rw [hflt] at hc
          by_cases hb : BC.LftDead Γh b
          · have hgood : BC.Subtype D Δ.toBC Γh ∅ c p := by
              refine hgY b p c ?_ hb
              rw [← BC.LftVar.monadLift_eq_ofOpt]
              exact hm
            have hσw : BC.Ty.StructAt w.toBC (PathElems.toBCS P₂) C.toBC :=
              Read.structAt_toBC hrw hw₂
            rcases BC.SubtypeTF.structPath_inv hσw hwfw hc with ⟨τc, hstc, -, hrebC⟩ |
                ⟨Z₁, e', Z₂, τ₂, hZe, hst₂, hnh₂⟩ |
                ⟨Z₁, Z₂, a₂, b₂, s₁, s₂, s₃, s₄, hZ, hσ₂, hτ₂, hdr₂⟩
            · cases hstc.det hcu
              have hrep := Write.toBC_replaceAt_struct P₂ hw₂ hrw hww
              have h' := hrebC _ _ hrep (by
                rw [BC.Ty.alphaS_empty]
                exact .refl (by simp [Value.toBC]))
              exact absurd (BC.Subtype.trans (BC.Subtype.trans h'.toSubtype hgood)
                hp.toSubtype) hnt
            · rw [hZe] at hcu
              exact absurd (hcu.prefix_structHead hst₂) hnh₂
            · left
              refine ⟨PathElems.toBCS P₁ ++ .deref :: Z₁, Z₂, a₂, b₂, s₁, s₂, s₃, s₄,
                by rw [hZ]; simp, BC.Ty.StructAt.append_m440B hσY (.mutBorrow hσ₂),
                BC.Ty.StructAt.append_m440B hm (.mutBorrow hτ₂), ?_⟩
              rw [BC.Ty.alphaS_append_drr hσY]
              simp only [BC.Ty.alphaS, BC.LftVar.toFree?_monadLift]
              rw [hflt, BC.Ty.alphaS_empty]
              rw [BC.Ty.alphaS_empty] at hdr₂
              exact hdr₂
          · exact .inr ⟨b, p, c, hm, hb, hge⟩
        · left
          exact ⟨PathElems.toBCS P₁, PathElems.toBCS P₂, α, b, τ_p, w.toBC, p, c, rfl, hσY, hm,
            hodr⟩
  · rw [hQe] at hm
    have hm' : BC.Ty.StructAt F (Q₁ ++ e :: (Q₂ ++ .deref :: PathElems.toBCS P₂))
        (.mutBorrow β τ'_p τ'_c) := by
      rw [hQe] at hnode
      simpa using hnode
    exact absurd (hm'.prefix_structHead hst₁) hnh
  · left
    exact ⟨Q₁, Q₂ ++ .deref :: PathElems.toBCS P₂, a₁, b₁, t₁, t₂, t₃, t₄, by rw [hQ]; simp,
      hσ₁, hτ₁, hdr⟩

/-- **VIS-DEAD at a failing crossing, at any index** (round m497B; the R-NS twin of
    `Value.visDeadKA_m495I`: `Value.visDeadNS_m465A` with the field `fv` typed at an arbitrary
    index `Α` and the crossed borrow's content compared at `∅`, `hflt`). The Dead-Right crossing it
    returns is tracked at `Α`; the (NB) shape is typed at the index tracked to `Y`. -/
theorem Value.visDeadNSA_m497B {Δ : TyVarCtx} {Γh : BC.LftCtx} {Α : BC.LftSet} {fv : Value}
    {F : BC.Ty} {P₁ : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w w' : Value}
    (hfw : fv.toBC.WellFormed D Δ.toBC) (hFw : F.WellFormed D Δ.toBC)
    (hsub : BC.SubtypeTF D Δ.toBC Γh Α fv.toBC F)
    (hflt : BC.LftSet.filterLe Γh α (BC.Ty.alphaS Γh Α fv.toBC (PathElems.toBCS P₁)) = ∅)
    (hgY : ∀ (b : Option Lifetime) (p c : BC.Ty),
      BC.Ty.StructAt F (PathElems.toBCS P₁) (.mutBorrow (BC.LftVar.ofOpt b) p c) →
      BC.LftDead Γh b → BC.Subtype D Δ.toBC Γh ∅ c p)
    (hP₁ : fv.StructAlong P₁)
    (hrY : Read fv P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnt : ¬ HasType D Δ Γh ∅ w' τ_p) :
    BC.SubtypeTF.DeadRightAlong D Δ.toBC Γh Α fv.toBC F (PathElems.toBCS (P₁ ++ [.deref])) ∨
    Env.OutDRNSShape_m465A D Δ Γh (BC.Ty.alphaS Γh Α fv.toBC (PathElems.toBCS P₁)) F P₁ α τ_p
      w w' := by
  have htoP : PathElems.toBCS (P₁ ++ [.deref]) = PathElems.toBCS P₁ ++ [.deref] := by
    rw [PathElems.toBCS_append_m409B]
    rfl
  rw [htoP]
  have hσY : BC.Ty.StructAt fv.toBC (PathElems.toBCS P₁) (.mutBorrow α τ_p w.toBC) := by
    have h := Read.structAt_toBC hrY hP₁
    simp only [Value.toBC] at h
    exact h
  rcases BC.SubtypeTF.structPath_inv hσY hfw hsub with ⟨m, hm, hsubY, -⟩ |
      ⟨Q₁, e, Q₂, τ₁, hQe, hst₁, hnh⟩ | ⟨Q₁, Q₂, a₁, b₁, t₁, t₂, t₃, t₄, hQ, hσ₁, hτ₁, hdr⟩
  · by_cases hmb : ∃ (x : Option BC.LftVar) (p c : BC.Ty), m = .mutBorrow x p c
    · obtain ⟨x, p, c, rfl⟩ := hmb
      have hwm := hm.wellFormed hFw
      obtain ⟨-, hwp, -, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwm
      obtain ⟨b, rfl, ⟨hge, hp, hc, -⟩ | hodr⟩ :=
        BC.SubtypeTF.mutBorrow_cong_or_dr_m440B hsubY hwp
      · rw [hflt] at hc
        by_cases hb : BC.LftDead Γh b
        · -- a dead congruence node: good, so the new content misses its current
          have hgood : BC.Subtype D Δ.toBC Γh ∅ c p := by
            refine hgY b p c ?_ hb
            rw [← BC.LftVar.monadLift_eq_ofOpt]
            exact hm
          exact .inr (.inr (.inr (.inr ⟨b, p, c, hm, hb, hp, hc, fun h' =>
            hnt (BC.Subtype.trans (BC.Subtype.trans h'.toSubtype hgood) hp.toSubtype)⟩)))
        · exact .inr (.inr (.inr (.inl ⟨b, p, c, hm, hb, hge⟩)))
      · left
        exact ⟨PathElems.toBCS P₁, [], α, b, τ_p, w.toBC, p, c, rfl, hσY, hm, hodr⟩
    · exact .inr (.inr (.inl ⟨m, hm, hmb, hsubY⟩))
  · exact .inr (.inl ⟨Q₁, e, Q₂, τ₁, hQe, hst₁, hnh⟩)
  · left
    exact ⟨Q₁, Q₂ ++ [.deref], a₁, b₁, t₁, t₂, t₃, t₄, by rw [hQ]; simp, hσ₁, hτ₁, hdr⟩

end BorrowCheck.LLBCA

end
