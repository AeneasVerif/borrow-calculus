module

public import BorrowCheck.BC.Proofs.ExtAddConsumed
public import BorrowCheck.BC.Proofs.ExtMonoGen
public import BorrowCheck.BC.Proofs.ExtEquivCtx
public import BorrowCheck.LLBCA.LftCtx
public import BorrowCheck.LLBCA.Subtyping

@[expose] public section

/-! # BC-origin subtyping steps

The subtyping steps the simulation takes come from BC: they are valid in `toBC(Γ)`, which has
no hidden lifetime. A step valid in `Γ` itself may use a hidden lifetime it does not mention (as
the witness of an `adt_lft_forgettable` premise, say), and is then not an extended step in a
context consuming that lifetime (K1(a) is false, `reports/exadt-par-w3.md`, Session 10).

`BCOriginStep D δ Γ Α τ τ'` is the form the proofs consume (Lean-only): the step is an extended
step binding nothing and consuming any set `C` of hidden lifetimes of `Γ` that neither endpoint
nor `Α` mentions, in every weakening of `Γ`. `BCOriginStep.of_toBC` derives it from a plain step
in `toBC(Γ)` whose endpoints avoid the hidden lifetimes (K1(a)′,
`BC.ExtSubtype.of_subtype_addLiveChain`), when the hidden lifetimes are ranked
(`LftCtx.HiddenRanked`): every constraint whose shorter side is hidden has its longer side
later in the ranking, so that `Γ` is reached from `toBC(Γ)` by making the hidden lifetimes live
one after the other, each above existing lifetimes (`LftCtx.HiddenRanked.addLiveChain`). -/

namespace BorrowCheck.LLBCA

/-! ### Ranked hidden lifetimes -/

/-- Every constraint of `Γ` whose shorter side is a lifetime of the list has its longer side
    later in the list. Proof-only. -/
def LftCtx.RankedTail (Γ : LftCtx) : List BC.Lifetime → Prop
  | [] => True
  | η :: rest => (∀ c ∈ Γ.constraints, c.shorter = η → c.longer ∈ rest) ∧ Γ.RankedTail rest

/-- Lean-only: the hidden lifetimes of `Γ` admit a ranking in which every constraint whose
    shorter side is hidden has its longer side ranked later (the constraints between hidden
    lifetimes are acyclic and irreflexive). Proof-only. -/
def LftCtx.HiddenRanked (Γ : LftCtx) : Prop :=
  ∃ ls : List BC.Lifetime, ls.Nodup ∧ ls.toFinset = Γ.hidden ∧ Γ.RankedTail ls

/-- When no constraint has a hidden shorter side, any enumeration of the hidden lifetimes is a
    ranking. -/
theorem LftCtx.HiddenRanked.of_shorter_visible {Γ : LftCtx}
    (h : ∀ c ∈ Γ.constraints, c.shorter ∉ Γ.hidden) : Γ.HiddenRanked := by
  refine ⟨Γ.hidden.toList, Finset.nodup_toList _, Finset.toList_toFinset _, ?_⟩
  have key : ∀ ls : List BC.Lifetime, (∀ η ∈ ls, η ∈ Γ.hidden) → Γ.RankedTail ls := by
    intro ls
    induction ls with
    | nil =>
      intro _
      trivial
    | cons η rest ih =>
      intro hls
      refine ⟨fun c hc hsh => ?_, ih (fun x hx => hls x (List.mem_cons_of_mem _ hx))⟩
      exact absurd (hsh ▸ hls η List.mem_cons_self) (h c hc)
  exact key _ (fun η hη => Finset.mem_toList.mp hη)

/-- The lifetime context of `Γ` restricted to its visible lifetimes and the hidden lifetimes
    of `S`. Proof-only. -/
def LftCtx.partialBC (Γ : LftCtx) (S : Finset BC.Lifetime) : BC.LftCtx where
  live := (Γ.live \ Γ.hidden) ∪ S
  frozen := Γ.frozen
  constraints := Γ.constraints.filter
    (fun c => c.shorter ∈ (Γ.live \ Γ.hidden) ∪ S ∧ c.longer ∈ (Γ.live \ Γ.hidden) ∪ S)
  frozenLive := by
    intro α hα
    refine Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨Γ.frozenLive hα, fun hh => ?_⟩)
    have h := Finset.mem_inter.mpr ⟨hh, hα⟩
    rw [Γ.hiddenFrozen] at h
    exact Finset.notMem_empty _ h
  liveValid := by
    intro c hc
    exact (Finset.mem_filter.mp hc).2

private theorem bcLftCtx_eq {A B : BC.LftCtx} (h1 : A.live = B.live) (h2 : A.frozen = B.frozen)
    (h3 : A.constraints = B.constraints) : A = B := by
  cases A
  cases B
  simp only at h1 h2 h3
  subst h1 h2 h3
  rfl

theorem LftCtx.partialBC_empty (Γ : LftCtx) : Γ.partialBC ∅ = Γ.toBC := by
  have hc : Γ.constraints.filter
      (fun c => c.shorter ∈ (Γ.live \ Γ.hidden) ∪ ∅ ∧ c.longer ∈ (Γ.live \ Γ.hidden) ∪ ∅) =
      Γ.constraints.filter (fun c => c.shorter ∉ Γ.hidden ∧ c.longer ∉ Γ.hidden) := by
    apply Finset.filter_congr
    intro c hc
    have hv := Γ.liveValid c hc
    simp only [Finset.union_empty, Finset.mem_sdiff]
    constructor
    · intro h
      exact ⟨h.1.2, h.2.2⟩
    · intro h
      exact ⟨⟨hv.1, h.1⟩, ⟨hv.2, h.2⟩⟩
  exact bcLftCtx_eq (Finset.union_empty _) rfl hc

theorem LftCtx.partialBC_hidden (Γ : LftCtx) : Γ.partialBC Γ.hidden = Γ.toLftCtx := by
  have hl : (Γ.live \ Γ.hidden) ∪ Γ.hidden = Γ.live := Finset.sdiff_union_of_subset Γ.hiddenLive
  have hc : Γ.constraints.filter
      (fun c => c.shorter ∈ (Γ.live \ Γ.hidden) ∪ Γ.hidden ∧
        c.longer ∈ (Γ.live \ Γ.hidden) ∪ Γ.hidden) = Γ.constraints := by
    rw [hl]
    exact Finset.filter_true_of_mem (fun c hc => Γ.liveValid c hc)
  exact bcLftCtx_eq hl rfl hc

/-- One hidden lifetime made live above the existing lifetimes. -/
theorem LftCtx.addLiveAbove_partialBC {Γ : LftCtx} {S : Finset BC.Lifetime} {η : BC.Lifetime}
    (hη : η ∈ Γ.hidden) (hηS : η ∉ S)
    (hrank : ∀ c ∈ Γ.constraints, c.shorter = η → c.longer ∉ insert η S) :
    (Γ.partialBC S).AddLiveAbove η (Γ.partialBC (insert η S)) := by
  have hηV : η ∉ Γ.live \ Γ.hidden := fun h => (Finset.mem_sdiff.mp h).2 hη
  have hηL : η ∉ (Γ.live \ Γ.hidden) ∪ S := by
    simp only [Finset.mem_union, not_or]
    exact ⟨hηV, hηS⟩
  have hins : (Γ.live \ Γ.hidden) ∪ insert η S = insert η ((Γ.live \ Γ.hidden) ∪ S) :=
    Finset.union_insert _ _ _
  refine ⟨?_, ?_, rfl, ?_, ?_⟩
  · rw [BC.LftCtx.lifetimes_eq_live]
    exact hηL
  · exact hins
  · intro c hc
    obtain ⟨hc, hs, hl⟩ := Finset.mem_filter.mp hc
    refine Finset.mem_filter.mpr ⟨hc, ?_, ?_⟩
    · rw [hins]
      exact Finset.mem_insert_of_mem hs
    · rw [hins]
      exact Finset.mem_insert_of_mem hl
  · intro c hc
    obtain ⟨hcΓ, hs, hl⟩ := Finset.mem_filter.mp hc
    rw [hins] at hs hl
    by_cases hsη : c.shorter = η
    case pos =>
      have hlh : c.longer ∈ Γ.hidden := Γ.hiddenConstraints c hcΓ (hsη ▸ hη)
      exfalso
      apply hrank c hcΓ hsη
      rcases Finset.mem_insert.mp hl with he | hl
      · rw [he]
        exact Finset.mem_insert_self _ _
      · rcases Finset.mem_union.mp hl with hv | hS
        · exact absurd hlh (Finset.mem_sdiff.mp hv).2
        · exact Finset.mem_insert_of_mem hS
    case neg =>
      have hs' : c.shorter ∈ (Γ.live \ Γ.hidden) ∪ S := by
        rcases Finset.mem_insert.mp hs with he | hs
        · exact absurd he hsη
        · exact hs
      rcases Finset.mem_insert.mp hl with he | hl
      · exact Or.inr ⟨he, hsη⟩
      · exact Or.inl (Finset.mem_filter.mpr ⟨hcΓ, hs', hl⟩)

private theorem LftCtx.addLiveChain_partialBC {Γ : LftCtx} :
    ∀ (rest : List BC.Lifetime) (S : Finset BC.Lifetime), rest.Nodup → (∀ η ∈ rest, η ∉ S) →
      S ∪ rest.toFinset = Γ.hidden → Γ.RankedTail rest →
      BC.LftCtx.AddLiveChain rest (Γ.partialBC S) (Γ.partialBC Γ.hidden)
  | [], S, _, _, hS, _ => by
    have hS' : S = Γ.hidden := by simpa only [List.toFinset_nil, Finset.union_empty] using hS
    subst hS'
    rfl
  | η :: rest, S, hnd, hdisj, hS, hrank => by
    have hηrest : η ∉ rest := (List.nodup_cons.mp hnd).1
    have hη : η ∈ Γ.hidden := by
      rw [← hS]
      exact Finset.mem_union_right _ (List.mem_toFinset.mpr List.mem_cons_self)
    refine ⟨Γ.partialBC (insert η S), LftCtx.addLiveAbove_partialBC hη
      (hdisj η List.mem_cons_self) (fun c hc hsh hm => ?_), ?_⟩
    · have hlr : c.longer ∈ rest := hrank.1 c hc hsh
      rcases Finset.mem_insert.mp hm with he | hm
      · exact hηrest (he ▸ hlr)
      · exact hdisj c.longer (List.mem_cons_of_mem _ hlr) hm
    · refine LftCtx.addLiveChain_partialBC rest (insert η S) (List.nodup_cons.mp hnd).2
        (fun x hx hm => ?_) ?_ hrank.2
      · rcases Finset.mem_insert.mp hm with he | hm
        · exact hηrest (he ▸ hx)
        · exact hdisj x (List.mem_cons_of_mem _ hx) hm
      · rw [← hS, List.toFinset_cons, Finset.insert_union, Finset.union_insert]

/-- **The bridge `toBC(Γ)` → `Γ`**: with ranked hidden lifetimes, `Γ` is reached from
    `toBC(Γ)` by making the hidden lifetimes live one after the other, each above existing
    lifetimes. -/
theorem LftCtx.HiddenRanked.addLiveChain {Γ : LftCtx} (h : Γ.HiddenRanked) :
    ∃ ls : List BC.Lifetime, ls.Nodup ∧ ls.toFinset = Γ.hidden ∧
      BC.LftCtx.AddLiveChain ls Γ.toBC Γ.toLftCtx := by
  obtain ⟨ls, hnd, hls, hrank⟩ := h
  refine ⟨ls, hnd, hls, ?_⟩
  have key := LftCtx.addLiveChain_partialBC ls ∅ hnd (fun _ _ hm => Finset.notMem_empty _ hm)
    (by rw [Finset.empty_union, hls]) hrank
  rwa [LftCtx.partialBC_empty, LftCtx.partialBC_hidden] at key

/-! ### BC-origin steps -/

/-- Lean-only (the conclusion of K1(a)′): `τ ≤ τ'` is a BC-origin step of `Γ` at `Α`: in every
    weakening `Γ_e` of `Γ`, it is an extended step binding nothing and consuming any set `C` of
    hidden lifetimes of `Γ` which neither endpoint mentions outside layout annotations
    (`lifetimes_nl`, which the forbidden checks read). Proof-only. -/
def BCOriginStep (D : BC.DeclCtx) (δ : BC.TyVarCtx) (Γ : LftCtx) (Α : BC.LftSet)
    (τ τ' : BC.Value) : Prop :=
  ∀ (Γe : BC.LftCtx) (C : Finset BC.Lifetime), BC.Ctx.Le Γ.toLftCtx Γe → C ⊆ Γ.hidden →
    (∀ c ∈ C, c ∉ τ.lifetimes ∧ c ∉ τ'.lifetimes) →
    BC.ExtSubtype D δ ⟨Γe, ∅, C⟩ Α .regular τ τ'

namespace BCOriginStep

variable {D : BC.DeclCtx} {δ : BC.TyVarCtx} {Γ : LftCtx}

/-- In `⟨Γ_e, ∅, C⟩`, a type avoiding `C` has no forbidden lifetime. -/
theorem noForbidden {Γe : BC.LftCtx} {C : Finset BC.Lifetime} {τ : BC.Value}
    (h : ∀ c ∈ C, c ∉ τ.lifetimes) :
    (⟨Γe, ∅, C⟩ : BC.ExtLftCtx).NoForbidden τ := by
  simp only [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden, Finset.empty_union]
  apply Finset.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨hxτ, hxC⟩ := Finset.mem_inter.mp hx
  exact h x hxC hxτ

/-- In `⟨Γ_e, ∅, C⟩`, an optional lifetime outside `C` is not forbidden. -/
theorem notForbidden {Γe : BC.LftCtx} {C : Finset BC.Lifetime} {a : Option BC.Lifetime}
    (h : ∀ c ∈ C, a ≠ some c) : (⟨Γe, ∅, C⟩ : BC.ExtLftCtx).NotForbidden a := by
  intro x hx hm
  simp only [BC.ExtLftCtx.forbidden, Finset.empty_union] at hm
  exact h x hm hx

theorem seal_eq (Γe : BC.LftCtx) (C : Finset BC.Lifetime) :
    (⟨Γe, ∅, C⟩ : BC.ExtLftCtx).seal = ⟨Γe, ∅, C⟩ := by
  simp only [BC.ExtLftCtx.seal, BC.ExtLftCtx.forbidden, Finset.empty_union]

theorem restrict_eq (Γe : BC.LftCtx) (C : Finset BC.Lifetime) (α : Option BC.Lifetime) :
    (⟨Γe, ∅, C⟩ : BC.ExtLftCtx).restrict α = ⟨Γe, ∅, C⟩ := by
  simp only [BC.ExtLftCtx.restrict, Finset.filter_empty, Finset.union_empty]

/-- A reflexive step is a BC-origin step. -/
theorem refl {Α : BC.LftSet} {τ τ' : BC.Value} (he : τ = τ') : BCOriginStep D δ Γ Α τ τ' := by
  intro Γe C _ _ hav
  subst he
  exact .refl rfl rfl (noForbidden fun c hc => (hav c hc).1)

/-- ExtSubtype-MutableLoan with an unchanged future: a BC-origin step. -/
theorem mutLoan_le {Α : BC.LftSet} {α β : Option BC.Lifetime} {τ : BC.Value}
    (hle : BC.LftLe Γ.toLftCtx α β) :
    BCOriginStep D δ Γ Α (.mutLoan α τ) (.mutLoan β τ) := by
  intro Γe C hΓe _ hav
  have h := fun c hc => hav c hc
  simp only [BC.Value.lifetimes, Finset.mem_union, not_or, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftVar.not_mem_freeLifetimes_ofOpt] at h
  refine .mutLoan rfl rfl (hΓe.lftLe hle)
    ⟨notForbidden fun c hc => (h c hc).1.1, notForbidden fun c hc => (h c hc).2.1⟩ ?_
  rw [seal_eq]
  exact .refl rfl rfl (noForbidden fun c hc => (h c hc).1.2)

/-- ExtSubtype-MutableBorrow with an unchanged promise and a BC-origin content step: a
    BC-origin step. -/
theorem mutBorrow_ge {Α : BC.LftSet} {α β : Option BC.Lifetime} {τ_p τ_c τ'_c : BC.Value}
    (hge : BC.LftGe Γ.toLftCtx α β) (hc : BCOriginStep D δ Γ ∅ τ_c τ'_c) :
    BCOriginStep D δ Γ Α (.mutBorrow α τ_p τ_c) (.mutBorrow β τ_p τ'_c) := by
  intro Γe C hΓe hCH hav
  have h := fun c hc => hav c hc
  simp only [BC.Value.lifetimes, Finset.mem_union, not_or, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftVar.not_mem_freeLifetimes_ofOpt] at h
  refine .mutBorrow rfl rfl (hΓe.lftLe hge)
    ⟨notForbidden fun c hc => (h c hc).1.1.1, notForbidden fun c hc => (h c hc).2.1.1⟩ ?_
    ((hc Γe C hΓe hCH fun c hc => ⟨(h c hc).1.2, (h c hc).2.2⟩).retarget_alpha
      (fun β hβ => absurd hβ (Finset.notMem_empty β)))
  rw [seal_eq]
  exact .refl rfl rfl (noForbidden fun c hc => (h c hc).1.1.2)

/-- ExtSubtype-SharedBorrow with an unchanged pointee: a BC-origin step. -/
theorem shrBorrow_ge {Α : BC.LftSet} {α β : Option BC.Lifetime} {τ : BC.Value}
    (hge : BC.LftGe Γ.toLftCtx α β) :
    BCOriginStep D δ Γ Α (.shrBorrow α τ) (.shrBorrow β τ) := by
  intro Γe C hΓe _ hav
  have h := fun c hc => hav c hc
  simp only [BC.Value.lifetimes, Finset.mem_union, not_or, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftVar.not_mem_freeLifetimes_ofOpt] at h
  refine .shrBorrow rfl rfl (hΓe.lftLe hge)
    ⟨notForbidden fun c hc => (h c hc).1.1, notForbidden fun c hc => (h c hc).2.1⟩ ?_
  rw [seal_eq]
  exact .refl rfl rfl (noForbidden fun c hc => (h c hc).1.2)

/-- ExtSubtype-SharedLoan with an unchanged content: a BC-origin step. -/
theorem shrLoan_le {Α : BC.LftSet} {α β : Option BC.Lifetime} {τ : BC.Value}
    (hle : BC.LftLe Γ.toLftCtx α β) :
    BCOriginStep D δ Γ Α (.shrLoan α τ) (.shrLoan β τ) := by
  intro Γe C hΓe _ hav
  have h := fun c hc => hav c hc
  simp only [BC.Value.lifetimes, Finset.mem_union, not_or, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftVar.not_mem_freeLifetimes_ofOpt] at h
  refine .shrLoan rfl rfl (hΓe.lftLe hle)
    ⟨notForbidden fun c hc => (h c hc).1.1, notForbidden fun c hc => (h c hc).2.1⟩ ?_
  rw [restrict_eq]
  exact .refl rfl rfl (noForbidden fun c hc => (h c hc).1.2)

/-- ExtSubtype-ReservedLoan with unchanged types: a BC-origin step. -/
theorem resLoan_lft {Α : BC.LftSet} {α α' β β' : Option BC.Lifetime} {τ_p τ_c τ_f : BC.Value}
    (hge : BC.LftGe Γ.toLftCtx α α') (hle : BC.LftLe Γ.toLftCtx β β') :
    BCOriginStep D δ Γ Α (.resLoan α τ_p τ_c β τ_f) (.resLoan α' τ_p τ_c β' τ_f) := by
  intro Γe C hΓe _ hav
  have h := fun c hc => hav c hc
  simp only [BC.Value.lifetimes, Finset.mem_union, not_or, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftVar.not_mem_freeLifetimes_ofOpt] at h
  refine .resLoan rfl rfl (hΓe.lftLe hge) (hΓe.lftLe hle)
    ⟨notForbidden fun c hc => (h c hc).1.1.1.1.1, notForbidden fun c hc => (h c hc).2.1.1.1.1,
      notForbidden fun c hc => (h c hc).1.1.2, notForbidden fun c hc => (h c hc).2.1.2⟩ ?_
    (.refl rfl rfl (noForbidden fun c hc => (h c hc).1.1.1.2)) ?_
  · rw [seal_eq]
    exact .refl rfl rfl (noForbidden fun c hc => (h c hc).1.1.1.1.2)
  · rw [seal_eq]
    exact .refl rfl rfl (noForbidden fun c hc => (h c hc).1.2)

/-- ExtSubtype-ReservedBorrow with unchanged types: a BC-origin step. -/
theorem resBorrow_lft {Α : BC.LftSet} {α α' β β' : Option BC.Lifetime} {τ_p τ_f : BC.Value}
    (hle : BC.LftLe Γ.toLftCtx α α') (hge : BC.LftGe Γ.toLftCtx β β') :
    BCOriginStep D δ Γ Α (.resBorrow α τ_p β τ_f) (.resBorrow α' τ_p β' τ_f) := by
  intro Γe C hΓe _ hav
  have h := fun c hc => hav c hc
  simp only [BC.Value.lifetimes, Finset.mem_union, not_or, BC.LftVar.monadLift_eq_ofOpt,
    BC.LftVar.not_mem_freeLifetimes_ofOpt] at h
  refine .resBorrow rfl rfl (hΓe.lftLe hle) (hΓe.lftLe hge)
    ⟨notForbidden fun c hc => (h c hc).1.1.1.1, notForbidden fun c hc => (h c hc).2.1.1.1,
      notForbidden fun c hc => (h c hc).1.1.2, notForbidden fun c hc => (h c hc).2.1.2⟩ ?_ ?_
  · rw [seal_eq]
    exact .refl rfl rfl (noForbidden fun c hc => (h c hc).1.1.1.2)
  · rw [seal_eq]
    exact .refl rfl rfl (noForbidden fun c hc => (h c hc).1.2)

/-- A BC-origin step at `∅` is one at every index. -/
theorem of_empty_alpha {Α : BC.LftSet} {τ τ' : BC.Value} (h : BCOriginStep D δ Γ ∅ τ τ') :
    BCOriginStep D δ Γ Α τ τ' := by
  intro Γe C hle hCH hav
  exact (h Γe C hle hCH hav).retarget_alpha
    (fun β hβ => absurd hβ (Finset.notMem_empty β))

/-- The BC-origin step in a killed weakening: the form Forgettable-MutableBorrow and
    -ReservedLoan prepend to their chains. -/
theorem kill {Α : BC.LftSet} {τ τ' : BC.Value} (h : BCOriginStep D δ Γ Α τ τ')
    {Γe : BC.LftCtx} {C : Finset BC.Lifetime} (hle : BC.Ctx.Le Γ.toLftCtx Γe) (hCH : C ⊆ Γ.hidden)
    (hav : ∀ c ∈ C, c ∉ τ.lifetimes ∧ c ∉ τ'.lifetimes) (β : Option BC.Lifetime) :
    BC.ExtSubtype D δ (((BC.ExtLftCtx.ext Γe).withConsumed C).kill β) Α .regular τ τ' := by
  have hk : ((BC.ExtLftCtx.ext Γe).withConsumed C).kill β = ⟨Γe.kill β, ∅, C⟩ := by
    simp only [BC.ExtLftCtx.kill, BC.ExtLftCtx.ext, BC.ExtLftCtx.withConsumed,
      Finset.empty_inter]
  rw [hk]
  exact h _ C (hle.trans (BC.Ctx.Le.kill_self Γe β)) hCH hav

/-- **The leaf step of the growth write-backs** (`ForgettableU.write_back_grow`,
    `HasType.write_back_grow_of_step`, whose leaf hypotheses range over the contexts `LeafCtx`
    reached from the root): in a context binding nothing, weakening `Γ` and consuming only
    lifetimes of `K ⊆ hidden(Γ)`, a BC-origin step whose smaller endpoint avoids `K` is an
    extended step, and that endpoint has no forbidden lifetime (the larger one has none by
    hypothesis). -/
theorem leafStep {τ τ' : BC.Value} {K : Finset BC.Lifetime} (h : BCOriginStep D δ Γ ∅ τ τ')
    (hK : K ⊆ Γ.hidden) (hτK : ∀ c ∈ K, c ∉ τ.lifetimes) {Γx : BC.ExtLftCtx} {Α : BC.LftSet}
    (hΓ : Γx.exists = ∅) (hle : BC.Ctx.Le Γ.toLftCtx Γx.ctx) (hΓK : Γx.consumed ⊆ K)
    (hnf : Γx.NoForbidden τ') :
    BC.ExtSubtype D δ Γx Α .regular τ τ' ∧ Γx.NoForbidden τ := by
  obtain ⟨ctx, ex, co⟩ := Γx
  simp only at hΓ hle hΓK
  subst hΓ
  have hforb : ∀ x, x ∈ co → x ∈ (⟨ctx, ∅, co⟩ : BC.ExtLftCtx).forbidden := by
    intro x hx
    simp only [BC.ExtLftCtx.forbidden, Finset.empty_union]
    exact hx
  have hτ' : ∀ c ∈ co, c ∉ τ'.lifetimes := by
    intro c hc hm
    have hi := Finset.mem_inter.mpr ⟨hm, hforb c hc⟩
    simp only [BC.ExtLftCtx.NoForbidden] at hnf
    rw [hnf] at hi
    exact Finset.notMem_empty c hi
  exact ⟨(h ctx co hle (hΓK.trans hK) fun c hc => ⟨hτK c (hΓK hc), hτ' c hc⟩).retarget_alpha
    (fun β hβ => absurd hβ (Finset.notMem_empty β)), noForbidden fun c hc => hτK c (hΓK hc)⟩

/-- **BC-origin steps from `toBC(Γ)`** (K1(a)′ through the ranking bridge): a plain step valid
    in `toBC(Γ)` whose endpoints and enclosing shared-loan set avoid the hidden lifetimes is a
    BC-origin step of `Γ`. -/
theorem of_toBC (hD : D.WellFormed) {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : BC.Subtype D δ Γ.toBC Α τ τ') (hrank : Γ.HiddenRanked)
    (hτ : ∀ x ∈ Γ.hidden, x ∉ τ.allLifetimes) (hτ' : ∀ x ∈ Γ.hidden, x ∉ τ'.allLifetimes)
    (hΑ : ∀ x ∈ Γ.hidden, ∀ β ∈ Α, β ≠ some x)
    (hw : τ.WellFormed D δ) (hw' : τ'.WellFormed D δ) :
    BCOriginStep D δ Γ Α τ τ' := by
  intro Γe C hle hCH _
  obtain ⟨ls, hnd, hls, hch⟩ := hrank.addLiveChain
  have hmem : ∀ l ∈ ls, l ∈ Γ.hidden := fun l hl => hls ▸ List.mem_toFinset.mpr hl
  have hext : BC.ExtSubtype D δ ⟨Γ.toLftCtx, ∅, C⟩ Α .regular τ τ' :=
    BC.ExtSubtype.of_subtype_addLiveChain h hch hnd (by rw [hls]; exact hCH)
      (fun l hl => hΑ l (hmem l hl)) (fun l hl => hτ l (hmem l hl))
      (fun l hl => hτ' l (hmem l hl))
  refine (BC.ExtSubtype.mono_gen.1 hext hD hw hw' ⟨Γe, ∅, C⟩ Α .regular
    ⟨hle, subset_rfl, subset_rfl, subset_rfl, fun x hx => absurd hx (Finset.notMem_empty x)⟩
    (Or.inr (BC.ExtLftCtx.Cone.of_exists_empty rfl)) (fun β hβ => Or.inl hβ) (Or.inl rfl)
    (fun ρ hρ => by cases hρ))

end BCOriginStep

end BorrowCheck.LLBCA

end
