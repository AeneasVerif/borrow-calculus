module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.CyclicSetsEq


@[expose] public section

/-! # Contained fold anchors

`anchors_contained(Γ, v)` (`doc/Proofs/llbca.typ`, § Self-referential values, *Contained fold
anchors*) along reads, writes, subtyping and context changes, and its preservation by the steps
that keep the simulation invariant (`Env.SimInvariant.anchorsContained`). -/

namespace BorrowCheck.LLBCA

/-- A write below a bottom keeps the fold anchors dead: a bottom's content is not checked. -/
theorem Write.anchorsDead_of_bot {Γ : BC.LftCtx} {w w' nt : Value} {P : PathElems}
    (h : Write w P nt w') (hP : PathElem.bot ∈ P) : w.AnchorsDead Γ → w'.AnchorsDead Γ := by
  induction h with
  | base hP' _ => subst hP'; simp at hP
  | bot hv _ hout _ _ | deadShrBorrow hv _ hout _ _ | deadMutBorrow hv _ hout _ _ => subst hv hout; intro; trivial
  | var hv hP' hout _ ih | derefBox hv hP' hout _ ih | derefMutBorrow hv hP' hout _ ih
  | pinnedMutBorrow hv hP' hout _ ih | cyclicMutBorrow hv hP' hout _ ih
  | virtualMutLoan hv hP' hout _ ih | fakeMutLoan hv hP' hout _ ih | shrLoan hv hP' hout _ ih
  | activatedResBorrow hv hP' hout _ ih | resLoan hv hP' hout _ ih
  | activatedResLoan hv hP' hout _ ih | cyclicResLoan hv hP' hout _ ih
  | ifThenElse hv hP' hout _ ih =>
      subst hv hP' hout
      exact ih (by simpa using hP)
  | fieldTuple hv hl hP' hout _ ih =>
      subst hv hP' hout
      intro ha
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact Values.AnchorsDead.set ha
        (ih (by simpa using hP) (hget ▸ Values.AnchorsDead.get ha _ hi))
  | fieldAdt hv hl hP' hout _ ih =>
      subst hv hP' hout
      rintro ⟨hζ, ha⟩
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact ⟨hζ, Values.AnchorsDead.set ha
        (ih (by simpa using hP) (hget ▸ Values.AnchorsDead.get ha _ hi))⟩
  | fieldVariants hv hl hP' hout _ ih =>
      subst hv hP' hout
      intro ha
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact Values.AnchorsDead.set ha
        (ih (by simpa using hP) (hget ▸ Values.AnchorsDead.get ha _ hi))

/-- An environment write keeps every binding's fold anchors dead when it writes below a bottom
    or writes a value whose fold anchors are dead. -/
theorem EnvWrite.anchorsDead {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω')
    (hnew : PathElem.bot ∈ π.projs ∨ new.AnchorsDead Γ)
    (hall : ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsDead Γ) :
    ∀ b v, (b, v) ∈ Ω'.bindings → v.AnchorsDead Γ := by
  cases hw with
  | @base root out hl hwv hΩ =>
      subst hΩ
      obtain ⟨⟨b₀, r⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hl
      simp only at hv
      subst hv
      intro b v hp
      rw [Env.bindings_update _ _ _ hget] at hp
      rcases List.mem_or_eq_of_mem_set hp with hp | heq
      · exact hall b v hp
      · simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have hroot := hall _ _ (List.mem_of_getElem? hget)
        rcases hnew with hbot | hnew
        · exact hwv.anchorsDead_of_bot hbot hroot
        · exact hwv.anchorsDead hnew hroot

mutual
theorem Value.anchorsDead_eraseCyclicSets {Γ : BC.LftCtx} :
    ∀ (v : Value), v.eraseCyclicSets.AnchorsDead Γ = v.AnchorsDead Γ
  | .var _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .tuple vs => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Values.anchorsDead_eraseCyclicSets vs]
  | .variants _ _ _ vs _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Values.anchorsDead_eraseCyclicSets vs]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .pinnedMutBorrow _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .fakeMutLoan _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .shrLoan _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .box v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Value.anchorsDead_eraseCyclicSets v]
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead, Values.anchorsDead_eraseCyclicSets vs]
  | .bot (some v) _ | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead]
  | .cyclicMutLoan .. | .cyclicResBorrow .. | .bot none _ | .lit .. | .mutLoan .. | .shrBorrow ..
  | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none | .resBorrow .. | .fnPtr .. => by
      simp only [Value.eraseCyclicSets, Value.AnchorsDead]

theorem Values.anchorsDead_eraseCyclicSets {Γ : BC.LftCtx} :
    ∀ (vs : List Value),
      Values.AnchorsDead Γ (Values.eraseCyclicSets vs) = Values.AnchorsDead Γ vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.eraseCyclicSets, Values.AnchorsDead, Value.anchorsDead_eraseCyclicSets v,
        Values.anchorsDead_eraseCyclicSets vs]
end

mutual
theorem Value.anchorsContained_eraseCyclicSets {Γ : BC.LftCtx} :
    ∀ (v : Value), v.eraseCyclicSets.AnchorsContained Γ = v.AnchorsContained Γ
  | .var _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Value.anchorsContained_eraseCyclicSets v]
  | .tuple vs => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Values.anchorsContained_eraseCyclicSets vs]
  | .variants _ _ _ vs _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Values.anchorsContained_eraseCyclicSets vs]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained, Value.anchorsDead_eraseCyclicSets v,
        Value.anchorsContained_eraseCyclicSets v]
  | .pinnedMutBorrow _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained, Value.anchorsDead_eraseCyclicSets v,
        Value.anchorsContained_eraseCyclicSets v]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained, Value.anchorsDead_eraseCyclicSets v,
        Value.anchorsContained_eraseCyclicSets v]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained, Value.anchorsDead_eraseCyclicSets v,
        Value.anchorsContained_eraseCyclicSets v]
  | .fakeMutLoan _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Value.anchorsContained_eraseCyclicSets v]
  | .shrLoan _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Value.anchorsContained_eraseCyclicSets v]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Value.anchorsContained_eraseCyclicSets v]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained, Value.anchorsDead_eraseCyclicSets v,
        Value.anchorsContained_eraseCyclicSets v]
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Value.anchorsContained_eraseCyclicSets v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained, Value.anchorsDead_eraseCyclicSets v,
        Value.anchorsContained_eraseCyclicSets v]
  | .box v => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Value.anchorsContained_eraseCyclicSets v]
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Value.anchorsContained_eraseCyclicSets v]
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Values.anchorsContained_eraseCyclicSets vs]
  | .bot (some v) _ | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained,
        Value.anchorsContained_eraseCyclicSets v]
  | .cyclicMutLoan .. | .cyclicResBorrow .. | .bot none _ | .lit .. | .mutLoan .. | .shrBorrow ..
  | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none | .resBorrow .. | .fnPtr .. => by
      simp only [Value.eraseCyclicSets, Value.AnchorsContained]

theorem Values.anchorsContained_eraseCyclicSets {Γ : BC.LftCtx} :
    ∀ (vs : List Value),
      Values.AnchorsContained Γ (Values.eraseCyclicSets vs) = Values.AnchorsContained Γ vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.eraseCyclicSets, Values.AnchorsContained,
        Value.anchorsContained_eraseCyclicSets v, Values.anchorsContained_eraseCyclicSets vs]
end

theorem Values.AnchorsContained.get {Γ : BC.LftCtx} :
    ∀ {vs : List Value}, Values.AnchorsContained Γ vs →
      ∀ k (hk : k < vs.length), vs[k].AnchorsContained Γ
  | _ :: _, h, 0, _ => h.1
  | _ :: _, h, k + 1, hk => Values.AnchorsContained.get h.2 k (by simpa using hk)

theorem Values.AnchorsContained.of_get {Γ : BC.LftCtx} :
    ∀ {vs : List Value}, (∀ k (hk : k < vs.length), vs[k].AnchorsContained Γ) →
      Values.AnchorsContained Γ vs
  | [], _ => trivial
  | _ :: _, h =>
      ⟨h 0 (by simp), Values.AnchorsContained.of_get fun k hk => h (k + 1) (by simpa using hk)⟩

theorem Values.AnchorsContained.set {Γ : BC.LftCtx} {vs : List Value} {i : Nat} {x : Value}
    (h : Values.AnchorsContained Γ vs) (hx : x.AnchorsContained Γ) :
    Values.AnchorsContained Γ (vs.set i x) := by
  refine Values.AnchorsContained.of_get fun k hk => ?_
  by_cases hki : i = k
  · subst hki
    rw [List.getElem_set_self]
    exact hx
  · rw [List.getElem_set_ne hki]
    exact Values.AnchorsContained.get h k (by simpa using hk)

/-- Fold anchors dead in `Γ` are dead in `kill(Γ, α^?)`. -/
theorem Value.AnchorsDead.kill {Γ : BC.LftCtx} {v : Value} (α : Option Lifetime)
    (h : v.AnchorsDead Γ) : v.AnchorsDead (Γ.killOpt α) :=
  h.mono fun _ hζ => hζ.kill_mono α

open Classical in
/-- A lifetime dead in `kill(K, α)` is dead in `kill(kill(K, Α'), α)`: a derivation of `ζ ≤ α`
    survives the kill of `Α'` unless `ζ` is killed with it. -/
theorem BC.LftDead.kill_killSet {K : BC.LftCtx} (A : Finset Lifetime) {a : Lifetime}
    {ζ : Option Lifetime} (h : BC.LftDead (K.killOpt (some a)) ζ) :
    BC.LftDead ((K.kill A).killOpt (some a)) ζ := by
  cases ζ with
  | none => exact .emptyDead rfl
  | some z =>
      refine .dead rfl fun hl => ?_
      obtain ⟨hlA, hnle⟩ := BC.LftLive.kill_some_iff.mp hl
      have hzK : BC.LftLive K z := (Finset.mem_filter.mp hlA).1
      cases h with
      | dead hdeq hn => cases hdeq; exact hnle ((BC.LftLive.le_of_not_live_kill hzK hn).killSet_mono A)
      | emptyDead hdeq => cases hdeq

mutual
/-- Contained fold anchors survive killing more lifetimes. -/
theorem Value.AnchorsContained.killSet {K : BC.LftCtx} (A : Finset Lifetime) :
    ∀ {v : Value}, v.AnchorsContained K → v.AnchorsContained (K.kill A)
  | .lit _ _, _ => trivial
  | .var _ v, h => Value.AnchorsContained.killSet A (v := v) h
  | .tuple vs, h => Values.AnchorsContained.killSet A (vs := vs) h
  | .variants _ _ _ vs _, h => Values.AnchorsContained.killSet A (vs := vs) h
  | .mutLoan .., _ => trivial
  | .mutBorrow _ _ _ _ _ v, h =>
      ⟨h.1.mono fun _ hζ => BC.LftDead.kill_killSet A hζ, Value.AnchorsContained.killSet A (v := v) h.2⟩
  | .pinnedMutBorrow _ _ _ _ _ _ v, h =>
      ⟨h.1.mono fun _ hζ => BC.LftDead.kill_killSet A hζ, Value.AnchorsContained.killSet A (v := v) h.2⟩
  | .deadMutBorrow _ _ _ _ _ none, _ => trivial
  | .deadMutBorrow _ _ _ _ _ (some v), h => Value.AnchorsContained.killSet A (v := v) h
  | .cyclicMutLoan .., _ => trivial
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, h =>
      ⟨h.1.mono fun _ hζ => BC.LftDead.killSet_mono A hζ,
        Value.AnchorsContained.killSet A (v := v) h.2⟩
  | .virtualMutLoan _ _ v _ _, h =>
      ⟨h.1.mono fun _ hζ => BC.LftDead.kill_killSet A hζ, Value.AnchorsContained.killSet A (v := v) h.2⟩
  | .fakeMutLoan _ v, h => Value.AnchorsContained.killSet A (v := v) h
  | .shrLoan _ _ _ v, h => Value.AnchorsContained.killSet A (v := v) h
  | .shrBorrow .., _ => trivial
  | .deadShrBorrow _ _ _ none, _ => trivial
  | .deadShrBorrow _ _ _ (some v), h => Value.AnchorsContained.killSet A (v := v) h
  | .resBorrow .., _ => trivial
  | .activatedResBorrow _ _ _ _ v, h => Value.AnchorsContained.killSet A (v := v) h
  | .cyclicResBorrow .., _ => trivial
  | .resLoan _ _ _ _ _ v _ _ _ _ _, h =>
      ⟨h.1.mono fun _ hζ => BC.LftDead.kill_killSet A hζ, Value.AnchorsContained.killSet A (v := v) h.2⟩
  | .activatedResLoan _ _ _ _ _ v, h => Value.AnchorsContained.killSet A (v := v) h
  | .cyclicResLoan _ _ _ _ _ _ _ v, h =>
      ⟨h.1.mono fun _ hζ => BC.LftDead.killSet_mono A hζ,
        Value.AnchorsContained.killSet A (v := v) h.2⟩
  | .box v, h => Value.AnchorsContained.killSet A (v := v) h
  | .adt _ _ _ _ _ vs _ _ _, h => Values.AnchorsContained.killSet A (vs := vs) h
  | .bot none _, _ => trivial
  | .bot (some v) _, h => Value.AnchorsContained.killSet A (v := v) h
  | .fnPtr .., _ => trivial
  | .ifThenElse _ _ v _ _, h => Value.AnchorsContained.killSet A (v := v) h

theorem Values.AnchorsContained.killSet {K : BC.LftCtx} (A : Finset Lifetime) :
    ∀ {vs : List Value}, Values.AnchorsContained K vs → Values.AnchorsContained (K.kill A) vs
  | [], _ => trivial
  | _ :: _, ⟨h, hs⟩ =>
      ⟨Value.AnchorsContained.killSet A h, Values.AnchorsContained.killSet A hs⟩
end

/-! ### Changes of context -/

mutual
/-- Contained fold anchors move to a context in which every `kill(·, α^?)` kills at least the
    lifetimes killed in the old one. -/
theorem Value.AnchorsContained.mono_kill {K K' : BC.LftCtx}
    (hd : ∀ (α ζ : Option Lifetime), BC.LftDead (K.killOpt α) ζ → BC.LftDead (K'.killOpt α) ζ) :
    ∀ {v : Value}, v.AnchorsContained K → v.AnchorsContained K'
  | .lit _ _, _ => trivial
  | .var _ v, h => Value.AnchorsContained.mono_kill hd (v := v) h
  | .tuple vs, h => Values.AnchorsContained.mono_kill hd (vs := vs) h
  | .variants _ _ _ vs _, h => Values.AnchorsContained.mono_kill hd (vs := vs) h
  | .mutLoan .., _ => trivial
  | .mutBorrow _ α₀ _ _ _ v, h =>
      ⟨h.1.mono (hd (some α₀)), Value.AnchorsContained.mono_kill hd (v := v) h.2⟩
  | .pinnedMutBorrow _ α₀ _ _ _ _ v, h =>
      ⟨h.1.mono (hd (some α₀)), Value.AnchorsContained.mono_kill hd (v := v) h.2⟩
  | .deadMutBorrow _ _ _ _ _ none, _ => trivial
  | .deadMutBorrow _ _ _ _ _ (some v), h => Value.AnchorsContained.mono_kill hd (v := v) h
  | .cyclicMutLoan .., _ => trivial
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, h =>
      ⟨h.1.mono (hd none), Value.AnchorsContained.mono_kill hd (v := v) h.2⟩
  | .virtualMutLoan α₀ _ v _ _, h =>
      ⟨h.1.mono (hd (some α₀)), Value.AnchorsContained.mono_kill hd (v := v) h.2⟩
  | .fakeMutLoan _ v, h => Value.AnchorsContained.mono_kill hd (v := v) h
  | .shrLoan _ _ _ v, h => Value.AnchorsContained.mono_kill hd (v := v) h
  | .shrBorrow .., _ => trivial
  | .deadShrBorrow _ _ _ none, _ => trivial
  | .deadShrBorrow _ _ _ (some v), h => Value.AnchorsContained.mono_kill hd (v := v) h
  | .resBorrow .., _ => trivial
  | .activatedResBorrow _ _ _ _ v, h => Value.AnchorsContained.mono_kill hd (v := v) h
  | .cyclicResBorrow .., _ => trivial
  | .resLoan _ _ α₀ _ _ v _ _ _ _ _, h =>
      ⟨h.1.mono (hd (some α₀)), Value.AnchorsContained.mono_kill hd (v := v) h.2⟩
  | .activatedResLoan _ _ _ _ _ v, h => Value.AnchorsContained.mono_kill hd (v := v) h
  | .cyclicResLoan _ _ _ _ _ _ _ v, h =>
      ⟨h.1.mono (hd none), Value.AnchorsContained.mono_kill hd (v := v) h.2⟩
  | .box v, h => Value.AnchorsContained.mono_kill hd (v := v) h
  | .adt _ _ _ _ _ vs _ _ _, h => Values.AnchorsContained.mono_kill hd (vs := vs) h
  | .bot none _, _ => trivial
  | .bot (some v) _, h => Value.AnchorsContained.mono_kill hd (v := v) h
  | .fnPtr .., _ => trivial
  | .ifThenElse _ _ v _ _, h => Value.AnchorsContained.mono_kill hd (v := v) h

theorem Values.AnchorsContained.mono_kill {K K' : BC.LftCtx}
    (hd : ∀ (α ζ : Option Lifetime), BC.LftDead (K.killOpt α) ζ → BC.LftDead (K'.killOpt α) ζ) :
    ∀ {vs : List Value}, Values.AnchorsContained K vs → Values.AnchorsContained K' vs
  | [], _ => trivial
  | _ :: _, ⟨h, hs⟩ =>
      ⟨Value.AnchorsContained.mono_kill hd h, Values.AnchorsContained.mono_kill hd hs⟩
end

/-- Contained fold anchors move along a weakening of the context. -/
theorem Value.AnchorsContained.ctxLe {K K' : BC.LftCtx} (hle : BC.Ctx.Le K K') {v : Value}
    (h : v.AnchorsContained K) : v.AnchorsContained K' :=
  h.mono_kill fun α _ hζ => (hle.kill α).lftDead hζ

/-- An optional lifetime valid in `K` and dead in `Γ` is dead in `Γ'` when every lifetime live in
    `K` and dead in `Γ` is. -/
theorem BC.LftDead.of_liveOpt {K Γ Γ' : BC.LftCtx}
    (hd : ∀ z, BC.LftLive K z → BC.LftDead Γ (some z) → BC.LftDead Γ' (some z))
    {ζ : Option Lifetime} (hl : BC.LftValid K ζ) (h : BC.LftDead Γ ζ) : BC.LftDead Γ' ζ := by
  cases ζ with
  | none => exact .emptyDead rfl
  | some z => exact hd z (BC.LftValid_some.mp hl) h

mutual
/-- Dead fold anchors of a value with valid lifetimes in `K` move to a context killing every
    lifetime live in `K` that the old one kills. -/
theorem Value.AnchorsDead.mono_valid {K Γ Γ' : BC.LftCtx}
    (hd : ∀ z, BC.LftLive K z → BC.LftDead Γ (some z) → BC.LftDead Γ' (some z)) :
    ∀ {v : Value}, v.AllValidLifetimes K → v.AnchorsDead Γ → v.AnchorsDead Γ'
  | .lit _ _, _, _ => trivial
  | .var _ v, hv, h => Value.AnchorsDead.mono_valid hd (v := v) hv h
  | .tuple vs, hv, h => Values.AnchorsDead.mono_valid hd (vs := vs) hv h
  | .variants _ _ _ vs _, hv, h => Values.AnchorsDead.mono_valid hd (vs := vs) hv.1 h
  | .mutLoan .., _, _ => trivial
  | .mutBorrow _ _ _ _ _ v, hv, h => Value.AnchorsDead.mono_valid hd (v := v) hv.2.2.2.2 h
  | .pinnedMutBorrow _ _ _ _ _ _ v, hv, h =>
      Value.AnchorsDead.mono_valid hd (v := v) hv.2.2.2.2.2 h
  | .deadMutBorrow .., _, _ => trivial
  | .cyclicMutLoan .., _, _ => trivial
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, hv, h =>
      Value.AnchorsDead.mono_valid hd (v := v) hv.2.2.2.2.2.2 h
  | .virtualMutLoan _ _ v _ _, hv, h => Value.AnchorsDead.mono_valid hd (v := v) hv.2.2.1 h
  | .fakeMutLoan _ v, hv, h => Value.AnchorsDead.mono_valid hd (v := v) hv.2 h
  | .shrLoan _ _ _ v, hv, h => Value.AnchorsDead.mono_valid hd (v := v) hv.2 h
  | .shrBorrow .., _, _ => trivial
  | .deadShrBorrow .., _, _ => trivial
  | .resBorrow .., _, _ => trivial
  | .activatedResBorrow _ _ _ _ v, hv, h => Value.AnchorsDead.mono_valid hd (v := v) hv.2.2.1 h
  | .cyclicResBorrow .., _, _ => trivial
  | .resLoan _ _ _ _ _ v _ _ _ _ _, hv, h =>
      Value.AnchorsDead.mono_valid hd (v := v) hv.2.2.2.2.1 h
  | .activatedResLoan _ _ _ _ _ v, hv, h => Value.AnchorsDead.mono_valid hd (v := v) hv.2.2.1 h
  | .cyclicResLoan _ _ _ _ _ _ _ v, hv, h =>
      Value.AnchorsDead.mono_valid hd (v := v) hv.2.2.2.1 h
  | .box v, hv, h => Value.AnchorsDead.mono_valid hd (v := v) hv h
  | .adt _ _ _ none _ vs _ _ _, hv, h =>
      ⟨BC.LftDead.of_liveOpt hd hv.1 h.1, Values.AnchorsDead.mono_valid hd (vs := vs) hv.2 h.2⟩
  | .adt _ _ _ (some (_, _)) _ vs _ _ _, hv, h =>
      ⟨BC.LftDead.of_liveOpt hd hv.2.2.2.1 h.1,
        Values.AnchorsDead.mono_valid hd (vs := vs) hv.2.2.2.2 h.2⟩
  | .bot _ _, _, _ => trivial
  | .fnPtr .., _, _ => trivial
  | .ifThenElse _ _ v _ _, hv, h => Value.AnchorsDead.mono_valid hd (v := v) hv.1 h

theorem Values.AnchorsDead.mono_valid {K Γ Γ' : BC.LftCtx}
    (hd : ∀ z, BC.LftLive K z → BC.LftDead Γ (some z) → BC.LftDead Γ' (some z)) :
    ∀ {vs : List Value}, Values.AllValidLifetimes K vs → Values.AnchorsDead Γ vs →
      Values.AnchorsDead Γ' vs
  | [], _, _ => trivial
  | _ :: _, hv, h =>
      ⟨Value.AnchorsDead.mono_valid hd hv.1 h.1, Values.AnchorsDead.mono_valid hd hv.2 h.2⟩
end

mutual
/-- Contained fold anchors of a value with valid lifetimes in `K` move to a context in which
    every `kill(·, α^?)` kills the lifetimes live in `K` killed in the old one. -/
theorem Value.AnchorsContained.mono_valid {K K' : BC.LftCtx}
    (hd : ∀ (α : Option Lifetime) z, BC.LftLive K z → BC.LftDead (K.killOpt α) (some z) →
      BC.LftDead (K'.killOpt α) (some z)) :
    ∀ {v : Value}, v.AllValidLifetimes K → v.AnchorsContained K → v.AnchorsContained K'
  | .lit _ _, _, _ => trivial
  | .var _ v, hv, h => Value.AnchorsContained.mono_valid hd (v := v) hv h
  | .tuple vs, hv, h => Values.AnchorsContained.mono_valid hd (vs := vs) hv h
  | .variants _ _ _ vs _, hv, h => Values.AnchorsContained.mono_valid hd (vs := vs) hv.1 h
  | .mutLoan .., _, _ => trivial
  | .mutBorrow _ α₀ _ _ _ v, hv, h =>
      ⟨h.1.mono_valid (hd (some α₀)) hv.2.2.2.2,
        Value.AnchorsContained.mono_valid hd (v := v) hv.2.2.2.2 h.2⟩
  | .pinnedMutBorrow _ α₀ _ _ _ _ v, hv, h =>
      ⟨h.1.mono_valid (hd (some α₀)) hv.2.2.2.2.2,
        Value.AnchorsContained.mono_valid hd (v := v) hv.2.2.2.2.2 h.2⟩
  | .deadMutBorrow _ _ _ _ _ none, _, _ => trivial
  | .deadMutBorrow _ _ _ _ _ (some v), hv, h =>
      Value.AnchorsContained.mono_valid hd (v := v) hv.2.2.2.2.2 h
  | .cyclicMutLoan .., _, _ => trivial
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, hv, h =>
      ⟨h.1.mono_valid (hd none) hv.2.2.2.2.2.2,
        Value.AnchorsContained.mono_valid hd (v := v) hv.2.2.2.2.2.2 h.2⟩
  | .virtualMutLoan α₀ _ v _ _, hv, h =>
      ⟨h.1.mono_valid (hd (some α₀)) hv.2.2.1,
        Value.AnchorsContained.mono_valid hd (v := v) hv.2.2.1 h.2⟩
  | .fakeMutLoan _ v, hv, h => Value.AnchorsContained.mono_valid hd (v := v) hv.2 h
  | .shrLoan _ _ _ v, hv, h => Value.AnchorsContained.mono_valid hd (v := v) hv.2 h
  | .shrBorrow .., _, _ => trivial
  | .deadShrBorrow _ _ _ none, _, _ => trivial
  | .deadShrBorrow _ _ _ (some v), hv, h =>
      Value.AnchorsContained.mono_valid hd (v := v) hv.2.2.2 h
  | .resBorrow .., _, _ => trivial
  | .activatedResBorrow _ _ _ _ v, hv, h =>
      Value.AnchorsContained.mono_valid hd (v := v) hv.2.2.1 h
  | .cyclicResBorrow .., _, _ => trivial
  | .resLoan _ _ α₀ _ _ v _ _ _ _ _, hv, h =>
      ⟨h.1.mono_valid (hd (some α₀)) hv.2.2.2.2.1,
        Value.AnchorsContained.mono_valid hd (v := v) hv.2.2.2.2.1 h.2⟩
  | .activatedResLoan _ _ _ _ _ v, hv, h =>
      Value.AnchorsContained.mono_valid hd (v := v) hv.2.2.1 h
  | .cyclicResLoan _ _ _ _ _ _ _ v, hv, h =>
      ⟨h.1.mono_valid (hd none) hv.2.2.2.1,
        Value.AnchorsContained.mono_valid hd (v := v) hv.2.2.2.1 h.2⟩
  | .box v, hv, h => Value.AnchorsContained.mono_valid hd (v := v) hv h
  | .adt _ _ _ none _ vs _ _ _, hv, h => Values.AnchorsContained.mono_valid hd (vs := vs) hv.2 h
  | .adt _ _ _ (some (_, _)) _ vs _ _ _, hv, h =>
      Values.AnchorsContained.mono_valid hd (vs := vs) hv.2.2.2.2 h
  | .bot none _, _, _ => trivial
  | .bot (some v) _, hv, h => Value.AnchorsContained.mono_valid hd (v := v) hv h
  | .fnPtr .., _, _ => trivial
  | .ifThenElse _ _ v _ _, hv, h => Value.AnchorsContained.mono_valid hd (v := v) hv.1 h

theorem Values.AnchorsContained.mono_valid {K K' : BC.LftCtx}
    (hd : ∀ (α : Option Lifetime) z, BC.LftLive K z → BC.LftDead (K.killOpt α) (some z) →
      BC.LftDead (K'.killOpt α) (some z)) :
    ∀ {vs : List Value}, Values.AllValidLifetimes K vs → Values.AnchorsContained K vs →
      Values.AnchorsContained K' vs
  | [], _, _ => trivial
  | _ :: _, hv, h =>
      ⟨Value.AnchorsContained.mono_valid hd hv.1 h.1,
        Values.AnchorsContained.mono_valid hd hv.2 h.2⟩
end

/-- A lifetime live in `K` and dead in `kill(K, α^?)` is below `α^?` in `K`, hence dead in
    `kill(K', α^?)` for every `K'` deriving the orderings of `K`. -/
theorem BC.LftDead.kill_of_lftLe {K K' : BC.LftCtx}
    (hle : ∀ z b, BC.LftLive K z → BC.LftLe K (some z) b → BC.LftLe K' (some z) b)
    (α : Option Lifetime) {z : Lifetime}
    (hz : BC.LftLive K z) (h : BC.LftDead (K.killOpt α) (some z)) :
    BC.LftDead (K'.killOpt α) (some z) := by
  cases h with
  | dead hdeq hn =>
      cases hdeq
      have hzα := hle _ _ hz (BC.LftLive.le_of_not_live_kill hz hn)
      rcases α with _ | a
      · exact (hn hz).elim
      · exact .dead rfl fun hl => (BC.LftLive.kill_some_iff.mp hl).2 hzα
  | emptyDead hdeq => cases hdeq

/-- Contained fold anchors of a value with valid lifetimes in `K` move to a context deriving
    the orderings of `K` from its live lifetimes (which may make live a lifetime dead in `K`). -/
theorem Value.AnchorsContained.of_lftLe {K K' : BC.LftCtx}
    (hle : ∀ z b, BC.LftLive K z → BC.LftLe K (some z) b → BC.LftLe K' (some z) b) {v : Value}
    (hv : v.AllValidLifetimes K) (h : v.AnchorsContained K) : v.AnchorsContained K' :=
  h.mono_valid (fun α _ hz hd => BC.LftDead.kill_of_lftLe hle α hz hd) hv

/-- At the entry of `Reorg-EndLifetimes`, the contained fold anchors of the simulation invariant
    hold in `kill(Γ, Α)^Ω` (kill commutation, `Env.hctx_killSet_le`). -/
theorem Env.SimInvariant.anchorsContained_end {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) (hup : Env.UpWf Γ Ω) (Alpha : Finset Lifetime)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live) :
    ∀ b v, (b, v) ∈ Ω.bindings →
      v.AnchorsContained (Env.hctx (Γ.kill Alpha) Ω) := by
  intro b v hv
  have hac : Env.AnchorsContained Γ Ω := hinv.anchorsContained
  exact ((hac b v hv).killSet (Alpha.filter (· ∉ Ω.hidden))).ctxLe
    (Env.hctx_killSet_le hX hup Alpha hup_live)

/-- Subtyping sets no fold anchor, in every context. It does not keep the contained fold anchors
    in general: Subtype-Bot-Bot-Value may wrap a Subtype-VirtualMutableLoan-Right below a bottom,
    whose content has no dead anchors; see `Value.ACKept`. -/
theorem Subtype.anchors {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {v v' : Value} (hs : Subtype D Δ Γ Α Λ v v') {Γa : BC.LftCtx} :
    v.AnchorsDead Γa → v'.AnchorsDead Γa := by
  apply Subtype.rec (t := hs)
    (motive := fun _ _ v v' _ => v.AnchorsDead Γa → v'.AnchorsDead Γa)
  case refl => intros; subst_vars; assumption
  case transRule =>
    intro _ _ _ _ _ _ _ ih₀ ih₁ h
    exact ih₁ (ih₀ h)
  case literalValue | mutLoan | cyclicMutLoan | shrBorrow
  | resBorrow | cyclicResBorrow | fnPtr | botBotEmpty | symbolicElim | symbolicSubtype
  | deadMutBorrow | deadShrBorrow =>
    intros
    subst_vars
    trivial
  case bot | botBotValue | deadMutBorrowValue | deadShrBorrowValue | mutBorrowDeadRight
  | shrBorrowDeadRight =>
    intros
    subst_vars
    trivial
  case cyclicMutBorrow | pinnedMutBorrow | cyclicResLoan | activatedResBorrowRight
  | activatedResLoanRight =>
    intros
    subst_vars
    assumption
  case virtualMutLoanRight | virtualMutLoan | mutBorrow | resLoan | fakeMutLoan | shrLoan
  | activatedResBorrow | activatedResLoan | box | ifThenElse | fakeMutLoanDeadLeft
  | shrLoanDeadLeft | activatedResBorrowLeft | activatedResLoanLeft | fakeMutLoanRight =>
    intros
    subst_vars
    rename_i ih h
    exact ih h
  case shrLoanRight =>
    intro _ _ v v' _ _ _ _ _ hv hv' _ _ _ _ ih h
    subst hv hv'
    exact ih h
  case virtualMutLoanDeadLeft =>
    intro _ _ v v' v_inner _ _ τ_f τ_s vl hv _ hlen h0 hlast _ _ ih h
    subst hv
    have hall : ∀ i (hi : i < vl.length), v_inner.AnchorsDead Γa → vl[i].AnchorsDead Γa := by
      intro i hi
      induction i with
      | zero => exact h0 ▸ id
      | succ i ihi => exact fun h => (ih i (by simp at hlen ⊢; omega)) (ihi (by omega) h)
    have hl := hall (τ_f :: τ_s).length (by simp at hlen ⊢; omega)
    rw [hlast] at hl
    exact hl h
  case tuple =>
    intro _ _ v v' vs vs' hv hv' hlen _ ih h
    subst hv hv'
    exact Values.AnchorsDead.of_get fun k hk =>
      (ih k (by omega)) (Values.AnchorsDead.get h k (by omega))
  case adt =>
    intro _ _ v v' _ _ _ cons' _ _ _ _ vs vs' _ _ _ _ _ hv hv' _ _ _ _ _ _ _ hζ _ hlen _ _ ih h
    subst hv hv' hζ
    refine ⟨?_, Values.AnchorsDead.of_get fun k hk =>
        (ih k (by omega)) (Values.AnchorsDead.get h.2 k (by omega))⟩
    cases cons' with
    | true => exact BC.LftDead.emptyDead rfl
    | false => exact h.1
  case variants =>
    intros
    rename_i hv hv' _ _ _ _ _ _ _ _ _ _ _ _ _ hlen _ ih h
    subst hv hv'
    exact Values.AnchorsDead.of_get fun k hk =>
      (ih k (by omega)) (Values.AnchorsDead.get h k (by omega))
  case consVariants =>
    intros
    rename_i hv hv' _ _ _ _ hlen _ ih h
    subst hv hv'
    exact Values.AnchorsDead.of_get fun k hk =>
      (ih k (by omega)) (Values.AnchorsDead.get h.2 k (by omega))
  case variantsCons =>
    intros
    rename_i hv hv' _ _ _ hlen _ ih h
    subst hv hv'
    exact ⟨BC.LftDead.emptyDead rfl, Values.AnchorsDead.of_get fun k hk =>
      (ih k (by omega)) (Values.AnchorsDead.get h k (by omega))⟩
  case variantsAdt =>
    intros
    rename_i hv hv' _ _ hlen _ _ _ _ _ _ _ ih h
    subst hv hv'
    exact ⟨BC.LftDead.emptyDead rfl, Values.AnchorsDead.of_get fun k hk =>
      (ih k (by omega)) (Values.AnchorsDead.get h k (by omega))⟩

/-- A subtyped-value sequence sets no fold anchor. -/
theorem subtypedValSequence.anchors {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Γa : BC.LftCtx} : ∀ {Λ : Finset LoanId} {v : Value} {τs : List BC.Ty}
    {v_f : Value}, subtypedValSequence D Δ Γ Α Λ v τs v_f →
      v.AnchorsDead Γa → v_f.AnchorsDead Γa
  | _, _, [], _, h => h ▸ id
  | _, _, _ :: _, _, ⟨_, hs, _, _, hrest⟩ =>
      fun h => subtypedValSequence.anchors hrest (hs.anchors h)

/-- A read keeps the contained fold anchors. -/
theorem Read.anchorsContained {Γ : BC.LftCtx} {w r : Value} {P : PathElems} (h : Read w P r) :
    w.AnchorsContained Γ → r.AnchorsContained Γ := by
  induction h with
  | base _ hv => subst hv; exact id
  | var hv hp _ ih | derefBox hv hp _ ih | fakeMutLoan hv hp _ ih
  | shrLoan hv hp _ ih | activatedResBorrow hv hp _ ih | activatedResLoan hv hp _ ih
  | ifThenElse hv hp _ ih | bot hv hp _ ih | deadShrBorrow hv hp _ ih | deadMutBorrow hv hp _ ih =>
      subst hv hp
      exact ih
  | derefMutBorrow hv hp _ ih | pinnedMutBorrow hv hp _ ih | cyclicMutBorrow hv hp _ ih
  | resLoan hv hp _ ih | cyclicResLoan hv hp _ ih | virtualMutLoan hv hp _ ih =>
      subst hv hp
      exact fun h => ih h.2
  | fieldTuple hv hl hp _ ih | fieldAdt hv hl hp _ ih | fieldVariants hv hl hp _ ih =>
      subst hv hp
      intro ha
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      exact ih (hget ▸ Values.AnchorsContained.get ha _ hi)

/-- A write keeps the fold anchors dead when the written value has dead anchors wherever the
    overwritten one has. -/
theorem Write.anchorsDead_of_read {Γ : BC.LftCtx} {w w' nt old : Value} {P : PathElems}
    (h : Write w P nt w') (hr : Read w P old)
    (hnd : old.AnchorsDead Γ → nt.AnchorsDead Γ) : w.AnchorsDead Γ → w'.AnchorsDead Γ := by
  by_cases hb : PathElem.bot ∈ P
  · exact h.anchorsDead_of_bot hb
  · exact fun hw => h.anchorsDead (hnd (hr.anchorsDead hb hw)) hw

/-- A write keeps the contained fold anchors when the written value keeps them and has dead
    anchors in every `kill(Γ, α^?)` in which the overwritten one has (the contexts in which the
    enclosing containers check their contents). -/
theorem Write.anchorsContained {Γ : BC.LftCtx} {w w' nt old : Value} {P : PathElems}
    (h : Write w P nt w') (hr : Read w P old) (hnc : nt.AnchorsContained Γ)
    (hnd : ∀ α : Option Lifetime, old.AnchorsDead (Γ.killOpt α) → nt.AnchorsDead (Γ.killOpt α)) :
    w.AnchorsContained Γ → w'.AnchorsContained Γ := by
  induction h generalizing old with
  | base hp hout =>
      subst hp hout
      intro
      exact hnc
  | var hv hp hout hw ih | derefBox hv hp hout hw ih
  | fakeMutLoan hv hp hout hw ih | bot hv hp hout hw ih | deadShrBorrow hv hp hout hw ih | deadMutBorrow hv hp hout hw ih | shrLoan hv hp hout hw ih
  | activatedResBorrow hv hp hout hw ih | activatedResLoan hv hp hout hw ih
  | ifThenElse hv hp hout hw ih =>
      subst hv hp hout
      exact ih (hr.after_child rfl) hnc hnd
  | derefMutBorrow hv hp hout hw ih | pinnedMutBorrow hv hp hout hw ih
  | resLoan hv hp hout hw ih | virtualMutLoan hv hp hout hw ih =>
      subst hv hp hout
      have hr' := hr.after_child rfl
      exact fun hc => ⟨hw.anchorsDead_of_read hr' (hnd _) hc.1, ih hr' hnc hnd hc.2⟩
  | cyclicMutBorrow hv hp hout hw ih | cyclicResLoan hv hp hout hw ih =>
      subst hv hp hout
      have hr' := hr.after_child rfl
      exact fun hc => ⟨hw.anchorsDead_of_read hr' (hnd none) hc.1, ih hr' hnc hnd hc.2⟩
  | @fieldTuple v v_n out v_i v_i' vs i projs Pi hv hl hp hout hw ih =>
      subst hv hp hout
      intro ha
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      have hr' := hr.after_child (child := v_i) (by simp [Value.childAt, hl])
      exact Values.AnchorsContained.set ha
        (ih hr' hnc hnd (hget ▸ Values.AnchorsContained.get ha _ hi))
  | @fieldAdt v v_n out υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hl hp hout hw ih =>
      subst hv hp hout
      intro ha
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      have hr' := hr.after_child (child := υ_f) (by simp [Value.childAt, hl])
      exact Values.AnchorsContained.set ha
        (ih hr' hnc hnd (hget ▸ Values.AnchorsContained.get ha _ hi))
  | @fieldVariants v v_n out υ_f υ' T n τs υs V f projs Pi hv hl hp hout hw ih =>
      subst hv hp hout
      intro ha
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hl
      have hr' := hr.after_child (child := υ_f) (by simp [Value.childAt, hl])
      exact Values.AnchorsContained.set ha
        (ih hr' hnc hnd (hget ▸ Values.AnchorsContained.get ha _ hi))


/-- A write outside bottoms keeps the dead and contained fold anchors when the written value
    keeps those of the overwritten one. -/
theorem Write.acKept {w w' nt old : Value} {P : PathElems} (h : Write w P nt w')
    (hr : Read w P old) (hP : PathElem.bot ∉ P) (hk : old.ACKept nt) : w.ACKept w' := fun hd =>
  ⟨h.anchorsDead_of_read hr (fun hd' => (hk hd').1) hd,
    fun hc => h.anchorsContained hr ((hk (hr.anchorsDead hP hd)).2 (hr.anchorsContained hc))
      (fun _ hd' => (hk hd').1) hc⟩

/-- A write, at any path, keeps the dead and contained fold anchors when the written value keeps
    those of the overwritten one. -/
theorem Write.anchors_of_anchors {Γa : BC.LftCtx} {w w' nt old : Value} {P : PathElems}
    (h : Write w P nt w') (hr : Read w P old)
    (hk : ∀ {Γa : BC.LftCtx}, (old.AnchorsDead Γa → nt.AnchorsDead Γa) ∧
      (old.AnchorsContained Γa → nt.AnchorsContained Γa)) :
    (w.AnchorsDead Γa → w'.AnchorsDead Γa) ∧
      (w.AnchorsContained Γa → w'.AnchorsContained Γa) :=
  ⟨h.anchorsDead_of_read hr hk.1,
    fun hc => h.anchorsContained hr (hk.2 (hr.anchorsContained hc)) (fun _ => hk.1) hc⟩

theorem Value.ACKept.of_anchors {v v' : Value}
    (hk : ∀ {Γa : BC.LftCtx}, (v.AnchorsDead Γa → v'.AnchorsDead Γa) ∧
      (v.AnchorsContained Γa → v'.AnchorsContained Γa)) : v.ACKept v' := fun hd =>
  ⟨hk.1 hd, hk.2⟩

/-- Replacing a field of an ADT keeps the dead and contained fold anchors when the new field
    keeps those of the old one. -/
theorem Value.anchors_setField {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {k : Nat} (hk : k < vs.length) {u : Value} {Γa : BC.LftCtx}
    (hu : (vs[k].AnchorsDead Γa → u.AnchorsDead Γa) ∧
      (vs[k].AnchorsContained Γa → u.AnchorsContained Γa)) :
    ((Value.adt T n cons αs τs vs ηs ζ φ).AnchorsDead Γa →
      (Value.adt T n cons αs τs (vs.set k u) ηs ζ φ).AnchorsDead Γa) ∧
    ((Value.adt T n cons αs τs vs ηs ζ φ).AnchorsContained Γa →
      (Value.adt T n cons αs τs (vs.set k u) ηs ζ φ).AnchorsContained Γa) :=
  ⟨fun hd => ⟨hd.1, hd.2.set (hu.1 (hd.2.get k hk))⟩,
    fun hc => Values.AnchorsContained.set hc (hu.2 (Values.AnchorsContained.get hc k hk))⟩

/-- An environment write keeps every binding's contained fold anchors under the conditions of
    `Write.anchorsContained`. -/
theorem EnvWrite.anchorsContained {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) (hnc : new.AnchorsContained Γ)
    (hnd : ∀ α : Option Lifetime, old.AnchorsDead (Γ.killOpt α) → new.AnchorsDead (Γ.killOpt α))
    (hall : ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained Γ) :
    ∀ b v, (b, v) ∈ Ω'.bindings → v.AnchorsContained Γ := by
  cases hw with
  | @base root out hl hwv hΩ =>
      subst hΩ
      cases hr with
      | base hl' hinner =>
          have he := Option.some.inj (hl'.symm.trans hl)
          subst he
          obtain ⟨⟨b₀, r⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hl
          simp only at hv
          subst hv
          intro b v hp
          rw [Env.bindings_update _ _ _ hget] at hp
          rcases List.mem_or_eq_of_mem_set hp with hp | heq
          · exact hall b v hp
          · simp only [Prod.mk.injEq] at heq
            obtain ⟨rfl, rfl⟩ := heq
            exact hwv.anchorsContained hinner hnc hnd (hall _ _ (List.mem_of_getElem? hget))

/-- A value read in an environment whose bindings keep their contained fold anchors keeps
    them. -/
theorem EnvRead.anchorsContained {Γ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value}
    (hr : EnvRead Ω π v) (hall : ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained Γ) :
    v.AnchorsContained Γ := by
  cases hr with
  | base hl hinner =>
      obtain ⟨⟨b, r⟩, hget, hv⟩ := Option.map_eq_some_iff.mp hl
      simp only at hv
      subst hv
      exact hinner.anchorsContained (hall _ _ (List.mem_of_getElem? hget))

/-- The content of a reserved loan read in an environment with contained fold anchors has dead
    fold anchors once the loan's initial lifetime is dead. -/
theorem EnvRead.resLoan_anchorsDead {Γ : BC.LftCtx} {Ω : Env} {π : Path} {res vis : Bool}
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α_l β_l : Option Lifetime} {p_l f_l : BC.Ty}
    {ts_l : List BC.Ty} {current : Value}
    (hr : EnvRead Ω π (.resLoan res ℓ α₀ α_l p_l current vis β₀ β_l f_l ts_l))
    (hall : ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained Γ)
    (hdead : BC.LftDead Γ (some α₀)) : current.AnchorsDead Γ := by
  have h := (hr.anchorsContained hall).1
  rwa [BC.LftCtx.kill_eq_of_dead hdead] at h

/-- The content of a mutable borrow read in an environment with contained fold anchors has dead
    fold anchors once the borrow's initial lifetime is dead. -/
theorem EnvRead.mutBorrow_anchorsDead {Γ : BC.LftCtx} {Ω : Env} {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_0 τ : BC.Ty} {v : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_0 τ v))
    (hall : ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained Γ)
    (hdead : BC.LftDead Γ (some α₀)) : v.AnchorsDead Γ := by
  have h := (hr.anchorsContained hall).1
  rwa [BC.LftCtx.kill_eq_of_dead hdead] at h

/-- The content of a pinned mutable borrow read in an environment with contained fold anchors
    has dead fold anchors once the borrow's initial lifetime is dead. -/
theorem EnvRead.pinnedMutBorrow_anchorsDead {Γ : BC.LftCtx} {Ω : Env} {π : Path} {ℓ : LoanId}
    {α₀ : Lifetime} {β_c : Option Lifetime} {τ_0 τ τ_c : BC.Ty} {v : Value}
    (hr : EnvRead Ω π (.pinnedMutBorrow ℓ α₀ β_c τ_0 τ τ_c v))
    (hall : ∀ b v, (b, v) ∈ Ω.bindings → v.AnchorsContained Γ)
    (hdead : BC.LftDead Γ (some α₀)) : v.AnchorsDead Γ := by
  have h := (hr.anchorsContained hall).1
  rwa [BC.LftCtx.kill_eq_of_dead hdead] at h


/-! ### Environments -/

/-- The contained fold anchors of an environment whose bindings are old bindings, or values
    with contained fold anchors, in a context weakening the old one. -/
theorem Env.AnchorsContained.of_bindings {Γ Γ' : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.AnchorsContained Γ Ω)
    (hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω'))
    (hb : ∀ b v, (b, v) ∈ Ω'.bindings →
      (∃ b', (b', v) ∈ Ω.bindings) ∨ v.AnchorsContained (Env.hctx Γ' Ω')) :
    Env.AnchorsContained Γ' Ω' := by
  intro b v hv
  rcases hb b v hv with ⟨b', hv'⟩ | hc
  · exact (h b' v hv').ctxLe hle
  · exact hc

/-- Keeping the hidden lifetimes (as a set) keeps the context of the contained fold anchors. -/
theorem BC.Ctx.Le.extend_nil_iff (Γ : BC.LftCtx) {X Y : List Lifetime}
    (h : ∀ a, a ∈ Y ↔ a ∈ X) : BC.Ctx.Le (Γ.extend X []) (Γ.extend Y []) :=
  BC.Ctx.Le.extend_nil_subset Γ fun a ha => (h a).mp ha

/-- The contained fold anchors of an environment whose bindings are old bindings, with the same
    hidden lifetimes, at least the old anchor pairs, and at least the old upward constraints. -/
theorem Env.AnchorsContained.of_subset {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Env.AnchorsContained Γ Ω) (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors)
    (hb : ∀ b v, (b, v) ∈ Ω'.bindings → ∃ b', (b', v) ∈ Ω.bindings)
    (hu : Ω.upConstraints ⊆ Ω'.upConstraints := by simp) :
    Env.AnchorsContained Γ Ω' :=
  h.of_bindings (Env.hctx_le_of_anchors (fun x hx => (hhid x).mp hx) ha
    (Env.hctx_up_of_sub hu (fun x hx => .inl ((hhid x).mpr hx))
      (fun _ _ hl hnh => ⟨hl, fun h => hnh ((hhid _).mp h)⟩)))
    fun b v hv => .inl (hb b v hv)

/-- Pushing a value with contained fold anchors and no hidden lifetime. -/
theorem Env.AnchorsContained.consAnon {Γ : BC.LftCtx} {Ω : Env} {v : Value}
    (h : Env.AnchorsContained Γ Ω) (hv : v.hidden = [])
    (hc : v.AnchorsContained (Env.hctx Γ Ω)) :
    Env.AnchorsContained Γ (Env.consAnon v Ω) := by
  intro b w hw
  rw [Env.hctx_consAnon_of_hidden_nil hv]
  rcases List.mem_cons.mp (by simpa only [Env.bindings_consAnon] using hw) with he | hw
  · obtain ⟨-, rfl⟩ := Prod.mk.inj he
    exact hc
  · exact h b w hw

/-- An environment write of a value with contained fold anchors and at least the anchor pairs of
    the overwritten one, dead wherever the overwritten one has dead anchors, keeping the hidden
    lifetimes. -/
theorem Env.AnchorsContained.envWrite {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {old new : Value}
    (h : Env.AnchorsContained Γ Ω) (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old)
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (ha : old.anchorList.Subperm new.anchorList)
    (hnc : new.AnchorsContained (Env.hctx Γ Ω))
    (hnd : ∀ α : Option Lifetime, old.AnchorsDead ((Env.hctx Γ Ω).killOpt α) →
      new.AnchorsDead ((Env.hctx Γ Ω).killOpt α)) :
    Env.AnchorsContained Γ Ω' := by
  have hu : Ω.upConstraints ⊆ Ω'.upConstraints := by
    cases hw with
    | base _ _ hΩ => subst hΩ; exact Finset.Subset.refl _
  exact fun b v hv =>
    (hw.anchorsContained hr hnc hnd h b v hv).ctxLe
      (Env.hctx_le_of_anchors (fun x hx => (hhid x).mp hx) (hw.anchors_sub hr ha)
        (Env.hctx_up_of_sub hu (fun x hx => .inl ((hhid x).mpr hx))
          (fun _ _ hl hnh => ⟨hl, fun h => hnh ((hhid _).mp h)⟩)))

/-- Moving a value read in the environment to a new anonymous binding, writing in its place a
    value without fold anchors, keeps the contained fold anchors. -/
theorem Env.AnchorsContained.moveOut {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {v new : Value}
    (h : Env.AnchorsContained Γ Ω) (hr : EnvRead Ω π v) (hw : EnvWrite Ω π new Ω')
    (hnc : new.AnchorsContained (Env.hctx Γ Ω))
    (hnd : ∀ α : Option Lifetime, new.AnchorsDead ((Env.hctx Γ Ω).killOpt α))
    (hhid : ∀ a, a ∈ (Env.consAnon v Ω').hidden ↔ a ∈ Ω.hidden) :
    Env.AnchorsContained Γ (Env.consAnon v Ω') := by
  have hu : Ω.upConstraints ⊆ (Env.consAnon v Ω').upConstraints := by
    cases hw with
    | base _ _ hΩ => subst hΩ; exact Finset.Subset.refl _
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ (Env.consAnon v Ω')) :=
    Env.hctx_le_of_anchors (fun x hx => (hhid x).mp hx) (fun p hp => by
      rw [Env.anchors_consAnon, List.mem_append]
      exact (hw.anchors_mem hr p hp).symm)
      (Env.hctx_up_of_sub hu (fun x hx => .inl ((hhid x).mpr hx))
        (fun _ _ hl hnh => ⟨hl, fun h => hnh ((hhid _).mp h)⟩))
  intro b w hw'
  rcases List.mem_cons.mp (by simpa only [Env.bindings_consAnon] using hw') with he | hw'
  · obtain ⟨-, rfl⟩ := Prod.mk.inj he
    exact (hr.anchorsContained h).ctxLe hle
  · exact (hw.anchorsContained hr hnc (fun α _ => hnd α) h b w hw').ctxLe hle

/-- Replacing the values `vals` on top of the held stack by a value `w` whose contained fold
    anchors follow from theirs, and which keeps their anchor pairs (a tuple or a constructor
    application of them). -/
theorem Env.AnchorsContained.consAnon_stack {Γ : BC.LftCtx} {Ω : Env} {vals : List Value}
    {w : Value} (h : Env.AnchorsContained Γ (Env.consAnonList vals.reverse Ω))
    (hhid : ∀ a, a ∈ (Env.consAnon w Ω).hidden ↔ a ∈ (Env.consAnonList vals.reverse Ω).hidden)
    (ha : ∀ p, (∃ v ∈ vals, p ∈ v.anchorList) → p ∈ w.anchorList)
    (hw : ∀ K, Values.AnchorsContained K vals → w.AnchorsContained K) :
    Env.AnchorsContained Γ (Env.consAnon w Ω) := by
  have hu : (Env.consAnonList vals.reverse Ω).upConstraints ⊆ (Env.consAnon w Ω).upConstraints := by
    simp
  have hle : BC.Ctx.Le (Env.hctx Γ (Env.consAnonList vals.reverse Ω))
      (Env.hctx Γ (Env.consAnon w Ω)) :=
    Env.hctx_le_of_anchors (fun x hx => (hhid x).mp hx) (fun p hp => by
      rw [Env.anchors_consAnonList, List.mem_append, List.mem_flatMap] at hp
      rw [Env.anchors_consAnon, List.mem_append]
      rcases hp with ⟨v, hv, hpv⟩ | hp
      · exact .inl (ha p ⟨v, List.mem_reverse.mp hv, hpv⟩)
      · exact .inr hp)
      (Env.hctx_up_of_sub hu (fun x hx => .inl ((hhid x).mpr hx))
        (fun _ _ hl hnh => ⟨hl, fun h => hnh ((hhid _).mp h)⟩))
  intro b u hu
  rcases List.mem_cons.mp (by simpa only [Env.bindings_consAnon] using hu) with he | hu
  · obtain ⟨-, rfl⟩ := Prod.mk.inj he
    refine (hw _ (Values.AnchorsContained.of_get fun k hk => h .anon _ ?_)).ctxLe hle
    simp only [Env.bindings_consAnonList, List.mem_append, List.mem_map]
    exact Or.inl ⟨vals[k], List.mem_reverse.mpr (List.getElem_mem hk), rfl⟩
  · exact (h b u (by
      simp only [Env.bindings_consAnonList, List.mem_append]
      exact Or.inr hu)).ctxLe hle

/-- The closing End keeps the fold anchors dead and contained, in every context: EndValue-Adt
    only replaces an anchor by `∅`, and every container keeps its initial lifetime. -/
theorem Value.EndLifetimes.anchors {D : BC.DeclCtx} {Ξ : BC.LftCtx} {v v' : Value}
    (h : v.EndLifetimes D Ξ v') :
    (∀ {Γa : BC.LftCtx}, v.AnchorsDead Γa → v'.AnchorsDead Γa) ∧
      (∀ {Γa : BC.LftCtx}, v.AnchorsContained Γa → v'.AnchorsContained Γa) := by
  induction h with
  | lit | mutLoan | cyclicMutLoan | shrBorrow | deadShrBorrowNone | resBorrow | cyclicResBorrow
  | botNone | deadMutBorrowNone | fnPtr =>
      subst_vars
      exact ⟨fun _ => trivial, fun _ => trivial⟩
  | var hv hv' _ ih | fakeMutLoan hv hv' _ ih | shrLoan hv hv' _ ih | box hv hv' _ ih
  | activatedResBorrow hv hv' _ _ _ ih
  | ifThenElse hv hv' _ _ _ ih | activatedResLoan hv hv' _ _ _ _ ih =>
      subst hv hv'
      exact ih
  | botSome hv hv' _ _ ih | deadMutBorrowSome hv hv' _ _ _ _ _ ih
  | deadShrBorrowSome hv hv' _ _ _ ih =>
      subst hv hv'
      exact ⟨fun _ => trivial, ih.2⟩
  | mutBorrow hv hv' _ _ _ ih | pinnedMutBorrow hv hv' _ _ _ _ ih
  | cyclicMutBorrow hv hv' _ _ _ _ _ ih | resLoan hv hv' _ _ _ _ _ ih
  | cyclicResLoan hv hv' _ _ _ _ ih | virtualMutLoan hv hv' _ _ _ _ ih =>
      subst hv hv'
      exact ⟨ih.1, fun hc => ⟨ih.1 hc.1, ih.2 hc.2⟩⟩
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      exact ⟨fun ha => Values.AnchorsDead.of_get fun k hk =>
          (ih k (by omega)).1 (Values.AnchorsDead.get ha k (by omega)),
        fun ha => Values.AnchorsContained.of_get fun k hk =>
          (ih k (by omega)).2 (Values.AnchorsContained.get ha k (by omega))⟩
  | variants hv hv' hlen _ _ ih =>
      subst hv hv'
      exact ⟨fun ha => Values.AnchorsDead.of_get fun k hk =>
          (ih k (by omega)).1 (Values.AnchorsDead.get ha k (by omega)),
        fun ha => Values.AnchorsContained.of_get fun k hk =>
          (ih k (by omega)).2 (Values.AnchorsContained.get ha k (by omega))⟩
  | adt hv hv' _ _ _ _ _ hlen _ hζ ih =>
      subst hv hv' hζ
      refine ⟨fun ⟨hd, ha⟩ => ⟨?_, Values.AnchorsDead.of_get fun k hk =>
          (ih k (by omega)).1 (Values.AnchorsDead.get ha k (by omega))⟩,
        fun ha => Values.AnchorsContained.of_get fun k hk =>
          (ih k (by omega)).2 (Values.AnchorsContained.get ha k (by omega))⟩
      unfold BC.LftCtx.endLft
      split
      · exact .emptyDead rfl
      · exact hd
  | cons hv hv' _ _ hlen _ ih =>
      subst hv hv'
      exact ⟨fun ⟨hd, ha⟩ => ⟨hd, Values.AnchorsDead.of_get fun k hk =>
          (ih k (by omega)).1 (Values.AnchorsDead.get ha k (by omega))⟩,
        fun ha => Values.AnchorsContained.of_get fun k hk =>
          (ih k (by omega)).2 (Values.AnchorsContained.get ha k (by omega))⟩

/-- A write in the environment followed by the push of a new anonymous value `w`: the written
    value keeps the contained fold anchors of the overwritten one, `w` has contained fold
    anchors, and the written value and `w` keep the anchor pairs of the overwritten one. -/
theorem Env.AnchorsContained.writePush {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {old new w : Value} (h : Env.AnchorsContained Γ Ω) (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω') (hnc : new.AnchorsContained (Env.hctx Γ Ω))
    (hnd : ∀ α : Option Lifetime, old.AnchorsDead ((Env.hctx Γ Ω).killOpt α) →
      new.AnchorsDead ((Env.hctx Γ Ω).killOpt α))
    (hwc : w.AnchorsContained (Env.hctx Γ Ω))
    (hhid : ∀ a, a ∈ (Env.consAnon w Ω').hidden ↔ a ∈ Ω.hidden)
    (ha : old.anchorList.Subperm (new.anchorList ++ w.anchorList)) :
    Env.AnchorsContained Γ (Env.consAnon w Ω') := by
  have hu : Ω.upConstraints ⊆ (Env.consAnon w Ω').upConstraints := by
    cases hw with
    | base _ _ hΩ => subst hΩ; exact Finset.Subset.refl _
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ (Env.consAnon w Ω')) :=
    Env.hctx_le_of_anchors (fun x hx => (hhid x).mp hx) (fun p hp => by
      rw [Env.anchors_consAnon]
      have e := (hw.anchors_perm hr).count_eq p
      have hc := ha.count_le p
      have hpos := List.count_pos_iff.mpr hp
      simp only [List.count_append] at e hc
      exact List.count_pos_iff.mp (by rw [List.count_append]; omega))
      (Env.hctx_up_of_sub hu (fun x hx => .inl ((hhid x).mpr hx))
        (fun _ _ hl hnh => ⟨hl, fun h => hnh ((hhid _).mp h)⟩))
  intro b u hu
  rcases List.mem_cons.mp (by simpa only [Env.bindings_consAnon] using hu) with he | hu
  · obtain ⟨-, rfl⟩ := Prod.mk.inj he
    exact hwc.ctxLe hle
  · exact (hw.anchorsContained hr hnc hnd h b u hu).ctxLe hle

/-- Replacing a binding by a value whose contained fold anchors follow from the old one's, with
    the same hidden lifetimes and at least its anchor pairs. -/
theorem Env.AnchorsContained.update {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {v v' : Value}
    (h : Env.AnchorsContained Γ Ω) (hlook : Ω.lookup i = some v)
    (hhid : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden)
    (ha : ∀ p ∈ v.anchorList, p ∈ v'.anchorList)
    (hv : v.AnchorsContained (Env.hctx Γ Ω) → v'.AnchorsContained (Env.hctx Γ Ω)) :
    Env.AnchorsContained Γ (Ω.update i v') := by
  obtain ⟨⟨b₀, r⟩, hget, hr⟩ := Option.map_eq_some_iff.mp hlook
  simp only at hr
  subst hr
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ (Ω.update i v')) := by
    refine Env.hctx_le_of_anchors (fun x hx => (hhid x).mp hx) (fun p hp => ?_)
      (Env.hctx_up_of_sub (Finset.Subset.refl _) (fun x hx => .inl ((hhid x).mpr hx))
        (fun _ _ hl hnh => ⟨hl, fun h => hnh ((hhid _).mp h)⟩))
    rcases List.mem_append.mp ((Env.anchors_update_perm (v' := v') hlook).mem_iff.mpr
        (List.mem_append_left _ hp)) with h | h
    · exact h
    · rw [Env.anchors_eq_flatMap, Env.bindings_update _ _ _ hget]
      have hi : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
      refine List.mem_flatMap.mpr ⟨(b₀, v'), ?_, ha p h⟩
      have hm := List.getElem_mem (l := Ω.bindings.set i (b₀, v')) (by simpa using hi)
      rwa [List.getElem_set_self] at hm
  intro b u hu
  rw [Env.bindings_update _ _ _ hget] at hu
  rcases List.mem_or_eq_of_mem_set hu with hu | heq
  · exact (h b u hu).ctxLe hle
  · simp only [Prod.mk.injEq] at heq
    obtain ⟨-, rfl⟩ := heq
    exact (hv (h _ _ (List.mem_of_getElem? hget))).ctxLe hle

end BorrowCheck.LLBCA

end
