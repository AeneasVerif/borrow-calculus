/-
  BorrowCheck.LLBCA.Proofs.Sim.Operand.HeldPinned — the held-value fact.

  `hidden_pinned` only constrains named bindings. A held operand or rvalue result is written into
  a named binding by an assignment, and becomes a named binding at call entry, so the simulations
  output `Env.HeldPinned` for their results. Its sources: the copied shared borrows take their
  current lifetime as initial lifetime, which BC's copied type shows (`Copy.initLfts_subset_toBC`),
  moves only go through visible paths of named bindings (`Env.heldPinned_moveOut`), and the new
  borrows' initial lifetimes are live in `Γ` (`Env.HeldPinned.of_live`).
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.Held
public import BorrowCheck.LLBCA.Proofs.ProtWP2

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem Values.mem_initLfts {a : Lifetime} :
    ∀ {vs : List Value}, a ∈ Values.initLfts vs ↔ ∃ v ∈ vs, a ∈ v.initLfts
  | [] => by simp [Values.initLfts]
  | v :: vs => by
      simp only [Values.initLfts, Finset.mem_union, List.mem_cons, exists_eq_or_imp,
        Values.mem_initLfts (vs := vs)]

theorem Values.mem_hidden {a : Lifetime} :
    ∀ {vs : List Value}, a ∈ Values.hidden vs ↔ ∃ v ∈ vs, a ∈ v.hidden
  | [] => by simp [Values.hidden]
  | v :: vs => by
      simp only [Values.hidden, List.mem_append, List.mem_cons, exists_eq_or_imp,
        Values.mem_hidden (vs := vs)]

theorem Env.mem_hidden_consAnonList {a : Lifetime} {vs : List Value} {Ω : Env} :
    a ∈ (Env.consAnonList vs Ω).hidden ↔ (∃ v ∈ vs, a ∈ v.hidden) ∨ a ∈ Ω.hidden := by
  rw [Env.hidden_consAnonList, List.mem_append, List.mem_flatMap]

/-- The initial lifetimes of a copy are its current shared-borrow lifetimes, which its BC view
    shows. -/
theorem Copy.initLfts_subset_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Value} (h : Copy D Δ Γ v v') : v'.initLfts ⊆ v'.toBC.lifetimes := by
  induction h with
  | var _ hv' _ _ _ =>
      subst hv'
      simp [Value.initLfts]
  | lit _ hv' =>
      subst hv'
      simp [Value.initLfts]
  | literalValue _ hv' _ =>
      subst hv'
      simp [Value.initLfts]
  | shrBorrow _ hv' _ _ =>
      subst hv'
      intro a ha
      simp only [Value.initLfts, reduceCtorEq, ↓reduceIte, Finset.mem_singleton] at ha
      subst ha
      simp [Value.toBC, BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
  | @tuple v v' vs vs' hv hv' hlen hcp ih =>
      subst hv'
      intro a ha
      simp only [Value.initLfts] at ha
      obtain ⟨u, hu, hau⟩ := Values.mem_initLfts.mp ha
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      have h' := ih i (by omega) hau
      simp only [Value.toBC, BC.Ty.lifetimes]
      exact mem_foldl_union_lifetimes.mpr
        (Or.inr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem hi, rfl⟩, h'⟩)
  | @adt v v' T T_d n cons cons' αs? αs'? τs τs' υs υs' φ φ' hv hv' hlen hcp hd hcons' hne hφ
      hlenτ hcompat hfields ih =>
      subst hv'
      intro a ha
      cases cons' with
      | false => simp [Value.initLfts] at ha
      | true =>
          simp only [Value.initLfts] at ha
          obtain ⟨u, hu, hau⟩ := Values.mem_initLfts.mp ha
          obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
          have h' := ih k (by omega) hau
          simp only [Value.toBC, BC.Ty.lifetimes]
          exact mem_foldl_union_lifetimes.mpr
            (Or.inr ⟨_, List.mem_map.mpr ⟨_, List.getElem_mem hk, rfl⟩, h'⟩)
  | @adtVariants v v' T T_d n cons αs? τs τs' υs υs' V' σ φ hv hv' hlen hcp hd hex hlenτ
      hcompat hVlen hlk hσ hlens hcomps hval ih =>
      subst hv'
      intro a ha
      by_cases hn : n < V'.length
      · simp only [Value.initLfts, hn, ↓reduceIte] at ha
        obtain ⟨u, hu, hau⟩ := Values.mem_initLfts.mp ha
        obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hu
        have h' := ih k (by omega) hau
        simp only [Value.toBC]
        refine BC.Ty.mem_lifetimes_variants.mpr ⟨_, ?_, _,
          List.mem_map.mpr ⟨_, List.getElem_mem hk, rfl⟩, h'⟩
        exact List.mem_of_getElem? (by rw [List.getElem?_set_self hn])
      · simp [Value.initLfts, hn] at ha
  | variantsSkip _ _ ih => exact ih
  | shrLoan _ _ ih => exact ih
  | virtualMutLoanSkip _ _ ih => exact ih
  | fakeMutLoanSkip _ _ ih => exact ih
  | activatedResBorrowSkip _ _ ih => exact ih
  | activatedResLoanSkip _ _ ih => exact ih
  | botSkip _ _ ih | deadShrBorrowSkip _ _ ih | deadMutBorrowSkip _ _ ih => exact ih
  | symbolicElim _ hv' _ _ =>
      subst hv'
      simp [Value.initLfts]
  | ifThenElseSkip _ _ ih => exact ih
  | @ifThenElse source target v v' s b τ_i_0 τ τ' hs ht hcp hcompat hval ih =>
      subst ht
      intro a ha
      simp only [Value.initLfts] at ha
      have h' := ih ha
      cases b with
      | true => simp [Value.toBC, BC.Ty.lifetimes, h']
      | false => simp [Value.toBC, BC.Ty.lifetimes, h']
  | fnPtr _ hv' =>
      subst hv'
      simp [Value.initLfts]

/-- Held values whose initial lifetimes are live in `Γ` carry no hidden one. -/
theorem Env.HeldPinned.of_live {Γ : LftCtx} {held : List Value} {Ω : Env}
    (hhw : Env.HiddenWf Γ (Env.consAnonList held Ω))
    (h : ∀ v ∈ held, ∀ a ∈ v.initLfts, BC.LftLive Γ a) : Env.HeldPinned Γ held Ω :=
  fun v hv a ha hm => (hhw.not_live a hm (h v hv a ha)).elim

/-- A value moved out of a visible path of a named binding carries no hidden initial lifetime. -/
theorem Env.heldPinned_moveOut {Ω Ω' : Env} {π : Path} {v nv : Value}
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π nv Ω') (hvis : Ω.VisiblePath π)
    (hhid : nv.hidden = []) (hp : Ω.HiddenPinned Γ) : Env.HeldPinned Γ [v] Ω' := by
  intro u hu a ha hm
  simp only [List.mem_singleton] at hu
  subst hu
  have hH := Env.mem_hidden_movePlace hr hw hhid rfl a
  change a ∈ (Env.consAnon u Ω').hidden at hm
  change a ∈ Env.prot Γ (Env.consAnon u Ω')
  rw [Env.prot_congr_perm rfl (Env.anchors_movePlace hr hw hhid)]
  obtain ⟨x, root, hget, hvisA⟩ := hvis
  cases hr with
  | base hlook hread =>
      have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
      have hroot := Option.some.inj (hl.symm.trans hlook)
      subst hroot
      exact hp x root (List.mem_of_getElem? hget)
        (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (hH.mp hm), hread.initLfts_subset hvisA ha⟩)

/-- `hidden_pinned` for the bindings above the bottom `N` ones, all anonymous: the held prefix
    of an operand evaluation, positionally. -/
def Env.AnonPinnedAbove (Γ : LftCtx) (N : Nat) (E : Env) : Prop :=
  ∀ i, i + N < E.bindings.length →
    ∃ v, E.bindings[i]? = some (BC.Binder.anon, v) ∧
      ∀ a ∈ v.initLfts, a ∈ E.hidden → a ∈ Env.prot Γ E

theorem Env.consAnonList_bindings_getElem?_lt {held : List Value} {Ω : Env} {i : Nat}
    (hi : i < held.length) :
    (Env.consAnonList held Ω).bindings[i]? = some (BC.Binder.anon, held[i]) := by
  rw [Env.bindings_consAnonList, List.getElem?_append_left (by simpa using hi),
    List.getElem?_map, List.getElem?_eq_getElem hi]
  rfl

theorem Env.consAnonList_bindings_getElem?_add {held : List Value} {Ω : Env} {i : Nat} :
    (Env.consAnonList held Ω).bindings[i + held.length]? = Ω.bindings[i]? := by
  rw [Env.bindings_consAnonList, List.getElem?_append_right (by simp)]
  simp

theorem Env.AnonPinnedAbove.of_heldPinned {held : List Value} {Ω : Env}
    (h : Env.HeldPinned Γ held Ω) :
    Env.AnonPinnedAbove Γ Ω.bindings.length (Env.consAnonList held Ω) := by
  intro i hi
  simp only [Env.bindings_consAnonList, List.length_append, List.length_map] at hi
  have hih : i < held.length := by omega
  exact ⟨held[i], Env.consAnonList_bindings_getElem?_lt hih, h _ (List.getElem_mem hih)⟩

theorem Env.AnonPinnedAbove.heldPinned {held : List Value} {Ω : Env}
    (h : Env.AnonPinnedAbove Γ Ω.bindings.length (Env.consAnonList held Ω)) :
    Env.HeldPinned Γ held Ω := by
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
  obtain ⟨w, hw, hpin⟩ := h i (by simp [Env.bindings_consAnonList]; omega)
  rw [Env.consAnonList_bindings_getElem?_lt hi] at hw
  cases hw
  exact hpin

/-- Pushing a value whose hidden initial lifetimes are protected on an environment whose anonymous
    bindings are kept, whose hidden lifetimes are among the old ones and whose anchor pairs (with
    the pushed value's) include the old ones. -/
theorem Env.AnonPinnedAbove.push {N : Nat} {E E₂ : Env} {v : Value}
    (h : Env.AnonPinnedAbove Γ N E) (hlen : E₂.bindings.length = E.bindings.length)
    (hanon : ∀ (i : Nat) (w : Value), E.bindings[i]? = some (BC.Binder.anon, w) →
      E₂.bindings[i]? = some (BC.Binder.anon, w))
    (hhid : ∀ a, a ∈ (Env.consAnon v E₂).hidden → a ∈ E.hidden)
    (hA : ∀ p ∈ E.anchors, p ∈ (Env.consAnon v E₂).anchors)
    (hv : Env.HeldPinned Γ [v] E₂) : Env.AnonPinnedAbove Γ N (Env.consAnon v E₂) := by
  intro i hi
  simp only [Env.bindings_consAnon, List.length_cons] at hi
  cases i with
  | zero =>
      exact ⟨v, rfl, hv v (List.mem_singleton_self _)⟩
  | succ i =>
      obtain ⟨w, hw, hpin⟩ := h i (by omega)
      exact ⟨w, by simpa [Env.bindings_consAnon] using hanon i w hw,
        fun a ha hm => Env.prot_mono_of_anchors subset_rfl hA (hpin a ha (hhid a hm))⟩

/-- Packing the top held values into one value (a tuple or a constructor application). -/
theorem Env.AnonPinnedAbove.pack {N : Nat} {Ω : Env} {vals : List Value} {w : Value}
    (h : Env.AnonPinnedAbove Γ N (Env.consAnonList vals.reverse Ω))
    (hinit : ∀ a ∈ w.initLfts, ∃ u ∈ vals, a ∈ u.initLfts)
    (hhid : ∀ a, a ∈ w.hidden → ∃ u ∈ vals, a ∈ u.hidden)
    (hA : ∀ p ∈ (Env.consAnonList vals.reverse Ω).anchors, p ∈ (Env.consAnon w Ω).anchors) :
    Env.AnonPinnedAbove Γ N (Env.consAnon w Ω) := by
  have hH : ∀ a, a ∈ (Env.consAnon w Ω).hidden →
      a ∈ (Env.consAnonList vals.reverse Ω).hidden := by
    intro a ha
    rw [Env.hidden_consAnon, List.mem_append] at ha
    rw [Env.mem_hidden_consAnonList]
    rcases ha with ha | ha
    · obtain ⟨u, hu, hau⟩ := hhid a ha
      exact Or.inl ⟨u, List.mem_reverse.mpr hu, hau⟩
    · exact Or.inr ha
  have hlenE : (Env.consAnonList vals.reverse Ω).bindings.length =
      vals.length + Ω.bindings.length := by
    simp [Env.bindings_consAnonList]
  intro i hi
  simp only [Env.bindings_consAnon, List.length_cons] at hi
  cases i with
  | zero =>
      refine ⟨w, rfl, fun a ha hm => ?_⟩
      obtain ⟨u, hu, hau⟩ := hinit a ha
      obtain ⟨j, hj, hju⟩ := List.getElem_of_mem (List.mem_reverse.mpr hu)
      obtain ⟨u', hu', hpin⟩ := h j (by rw [hlenE]; simp only [List.length_reverse] at hj; omega)
      rw [Env.consAnonList_bindings_getElem?_lt hj] at hu'
      cases hu'
      exact Env.prot_mono_of_anchors subset_rfl hA (hpin a (hju ▸ hau) (hH a hm))
  | succ i =>
      obtain ⟨u, hu, hpin⟩ := h (i + vals.reverse.length) (by
        rw [hlenE, List.length_reverse]; omega)
      rw [Env.consAnonList_bindings_getElem?_add] at hu
      exact ⟨u, by simpa [Env.bindings_consAnon] using hu,
        fun a ha hm => Env.prot_mono_of_anchors subset_rfl hA (hpin a ha (hH a hm))⟩

/-- A write into a named binding keeps the anonymous bindings and the length. -/
theorem EnvWrite.anon_kept {Ω Ω' : Env} {π : Path} {nv : Value}
    (hw : EnvWrite Ω π nv Ω') (hnamed : ∀ w, Ω.bindings[π.pos]? ≠ some (BC.Binder.anon, w)) :
    Ω'.bindings.length = Ω.bindings.length ∧
      ∀ (i : Nat) (w : Value), Ω.bindings[i]? = some (BC.Binder.anon, w) → Ω'.bindings[i]? = some (BC.Binder.anon, w) := by
  cases hw with
  | base hlook hwrite hΩ =>
      subst hΩ
      obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.mp hlook
      obtain ⟨b, r⟩ := q
      have hget : Ω.bindings[π.pos]? = some (b, r) := hq
      rw [Env.bindings_update Ω π.pos _ hget]
      refine ⟨List.length_set .., fun i w hi => ?_⟩
      by_cases hpos : π.pos = i
      · subst hpos
        exact absurd hi (hnamed w)
      · rw [List.getElem?_set_ne hpos]
        exact hi

/-- A BC copy only has lifetimes of its source. -/
theorem BC.Copy.lifetimes_subset {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ τ' : BC.Ty}
    (h : BC.Copy D Δ τ τ') : τ'.lifetimes ⊆ τ.lifetimes := by
  induction h with
  | lit hv hv' | var hv hv' _ | shrBorrow hv hv' | symbolic hv hv' | fnPtr hv hv'
  | adt hv hv' _ _ _ _ =>
      subst hv hv'
      exact fun _ h => h
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      intro a ha
      simp only [BC.Ty.lifetimes] at ha ⊢
      obtain hn | ⟨σ, hσ, haσ⟩ := mem_foldl_union_lifetimes.mp ha
      · simp at hn
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
        exact mem_foldl_union_lifetimes.mpr
          (Or.inr ⟨_, List.getElem_mem (by omega), ih i (by omega) haσ⟩)
  | cons hv hv' hlen _ ih =>
      subst hv hv'
      intro a ha
      simp only [BC.Ty.lifetimes] at ha ⊢
      obtain hn | ⟨σ, hσ, haσ⟩ := mem_foldl_union_lifetimes.mp ha
      · simp at hn
      · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
        exact mem_foldl_union_lifetimes.mpr
          (Or.inr ⟨_, List.getElem_mem (by omega), ih i (by omega) haσ⟩)
  | variants hv hv' _ hnone hlen _ ih =>
      subst hv hv'
      intro a ha
      obtain ⟨υs', hυs', υ', hυ', ha'⟩ := BC.Ty.mem_lifetimes_variants.mp ha
      obtain ⟨n, hn'⟩ := BC.Variants.exists_lookup_of_mem hυs'
      obtain ⟨υs, hn⟩ := Option.ne_none_iff_exists'.mp
        (fun h => by rw [(hnone n).mp h] at hn'; cases hn')
      obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hυ'
      have hk : k < υs.length := by rw [hlen n υs υs' ⟨hn, hn'⟩]; exact hk'
      exact BC.Ty.mem_lifetimes_variants.mpr ⟨υs, BC.Variants.lookup_mem hn, _,
        List.getElem_mem hk, ih n υs υs' ⟨hn, hn'⟩ k hk hk' ha'⟩
  | shrLoan hv _ ih =>
      subst hv
      intro a ha
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact Or.inr (ih ha)
  | ifThenElse hv hv' _ _ ih₀ ih₁ =>
      subst hv hv'
      intro a ha
      simp only [BC.Ty.lifetimes, Finset.mem_union] at ha ⊢
      rcases ha with ha | ha
      · exact Or.inl (ih₀ ha)
      · exact Or.inr (ih₁ ha)

private theorem chain_bindings_length {Ωs : List Env} {n : Nat} (henvs : Ωs.length = n + 1)
    (h : ∀ i (hi : i < n), (Ωs[i + 1]'(by omega)).bindings.length =
      (Ωs[i]'(by omega)).bindings.length) :
    (Ωs[n]'(by omega)).bindings.length = (Ωs[0]'(by omega)).bindings.length := by
  have key : ∀ k (hk : k ≤ n),
      (Ωs[k]'(by omega)).bindings.length = (Ωs[0]'(by omega)).bindings.length := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ihk => exact (h k (by omega)).trans (ihk (by omega))
  exact key n le_rfl

/-- Operand evaluation keeps the number of bindings of the environment. -/
theorem EvalOp.bindings_length {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {op : BC.Operand} {v : Value} (h : EvalOp D Δ Γ Ω op v Ω') :
    Ω'.bindings.length = Ω.bindings.length := by
  induction h with
  | move _ _ _ _ hw =>
      cases hw with
      | base hlook _ hΩ =>
          subst hΩ
          obtain ⟨q, hq, -⟩ := Option.map_eq_some_iff.mp hlook
          rw [Env.bindings_update _ _ _ hq, List.length_set]
  | copy _ _ _ he => rw [he]
  | lit _ _ he => rw [he]
  | literalValue _ _ he => rw [he]
  | tuple _ _ henvs hstart hend _ _ ih =>
      rw [← hend, ← hstart]
      exact chain_bindings_length henvs (fun i hi => by
        have h := ih i hi
        simp only [Env.bindings_consAnonList, List.length_append] at h
        omega)
  | cons _ _ henvs hstart _ _ _ _ _ _ _ _ _ hend ih =>
      rw [← hend, hstart]
      exact chain_bindings_length henvs (fun i hi => by
        have h := ih i hi
        simp only [Env.bindings_consAnonList, List.length_append] at h
        omega)

/-- One step of the held stack keeps `hidden_pinned` of the held values above every depth. -/
def Env.AnonPinnedStep (Γ : LftCtx) (E E' : Env) : Prop :=
  ∀ N, Env.AnonPinnedAbove Γ N E → Env.AnonPinnedAbove Γ N E'

theorem Env.AnonPinnedStep.heldPinned {held held' : List Value} {Ω Ω' : Env}
    (h : Env.AnonPinnedStep Γ (Env.consAnonList held Ω) (Env.consAnonList held' Ω'))
    (hlen : Ω'.bindings.length = Ω.bindings.length) (hp : Env.HeldPinned Γ held Ω) :
    Env.HeldPinned Γ held' Ω' := by
  have h' := h _ (Env.AnonPinnedAbove.of_heldPinned hp)
  rw [← hlen] at h'
  exact h'.heldPinned

/-- Pushing a value without hidden lifetimes nor hidden initial lifetimes. -/
theorem Env.AnonPinnedAbove.push_same {N : Nat} {E : Env} {v : Value}
    (h : Env.AnonPinnedAbove Γ N E) (hhid : v.hidden = []) (hv : Env.HeldPinned Γ [v] E) :
    Env.AnonPinnedAbove Γ N (Env.consAnon v E) :=
  h.push rfl (fun _ _ hi => hi)
    (fun a ha => by rwa [Env.hidden_consAnon, hhid, List.nil_append] at ha)
    (fun p hp => by rw [Env.anchors_consAnon]; exact List.mem_append_right _ hp) hv

/-- The held-value fact only depends on the values of the environment. -/
theorem Env.HeldPinned.of_values_eq {held : List Value} {Ω Ω' : Env}
    (h : Env.HeldPinned Γ held Ω) (heq : Ω'.bindings.map Prod.snd = Ω.bindings.map Prod.snd) :
    Env.HeldPinned Γ held Ω' := by
  have hP : Env.prot Γ (Env.consAnonList held Ω') = Env.prot Γ (Env.consAnonList held Ω) :=
    Env.prot_congr_perm rfl fun p => by
      rw [Env.anchors_consAnonList, Env.anchors_consAnonList, Env.anchors_of_values_eq heq]
  have hH : ∀ a, a ∈ (Env.consAnonList held Ω').hidden → a ∈ (Env.consAnonList held Ω).hidden := by
    intro a ha
    rw [Env.mem_hidden_consAnonList] at ha ⊢
    refine ha.imp_right fun ha => ?_
    have e : ∀ E : Env, E.hidden = (E.bindings.map Prod.snd).flatMap Value.hidden := by
      intro E
      simp only [Env.hidden, List.flatMap_map]
    rw [e] at ha ⊢
    rwa [heq] at ha
  exact fun v hv a ha hm => by exact hP ▸ h v hv a ha (hH a hm)

mutual
/-- The initial lifetimes BC sees are live in every context the value is valid in. -/
theorem Value.initLfts_live {Γ : LftCtx} :
    ∀ (v : Value), v.AllValidLifetimes Γ → ∀ a ∈ v.initLfts, BC.LftLive Γ a
  | .mutBorrow _ _ _ _ _ v_c, h, a, ha => by
      simp only [Value.initLfts, Finset.mem_union, Finset.mem_singleton] at ha
      rcases ha with rfl | ha
      · exact h.1
      · exact Value.initLfts_live v_c h.2.2.2.2 a ha
  | .mutLoan .., h, a, ha => by
      simp only [Value.initLfts, Finset.mem_singleton] at ha
      subst ha
      exact h.1
  | .virtualMutLoan .., h, a, ha => by
      simp only [Value.initLfts, Finset.mem_singleton] at ha
      subst ha
      exact h.1
  | .shrBorrow _ _ _ α _, h, a, ha => by
      simp only [Value.initLfts] at ha
      split at ha
      · simp at ha
      · simp only [Finset.mem_singleton] at ha
        subst ha
        exact h.1
  | .resBorrow _ _ _ _ _ _ _ β _ _, h, a, ha => by
      simp only [Value.initLfts, Finset.mem_union, Finset.mem_singleton] at ha
      rcases ha with rfl | ha
      · exact h.1
      · split at ha
        · simp at ha
        · simp only [Finset.mem_singleton] at ha
          subst ha
          exact h.2.2.1
  | .cyclicResBorrow _ _ _ β _ _ _ _, h, a, ha => by
      simp only [Value.initLfts] at ha
      split at ha
      · simp at ha
      · simp only [Finset.mem_singleton] at ha
        subst ha
        exact h.1
  | .resLoan res _ _ _ _ v_c _ _ _ _ _, h, a, ha => by
      simp only [Value.initLfts, Finset.mem_union, Finset.mem_insert,
        Finset.mem_singleton] at ha
      rcases ha with (rfl | rfl) | ha
      · exact h.1
      · exact h.2.2.1
      · cases res with
        | true => exact Value.initLfts_live v_c h.2.2.2.2.1 a ha
        | false => simp at ha
  | .cyclicResLoan .., h, a, ha => by
      simp only [Value.initLfts, Finset.mem_singleton] at ha
      subst ha
      exact h.1
  | .tuple vs, h, a, ha => Values.initLfts_live vs h a ha
  | .fakeMutLoan _ v, h, a, ha => Value.initLfts_live v h.2 a ha
  | .shrLoan _ _ _ v, h, a, ha => Value.initLfts_live v h.2 a ha
  | .box v, h, a, ha => Value.initLfts_live v h a ha
  | .adt _ _ true none _ vs _ _ _, h, a, ha => Values.initLfts_live vs h.2 a ha
  | .adt _ _ true (some _) _ vs _ _ _, h, a, ha => Values.initLfts_live vs h.2.2.2.2 a ha
  | .adt _ _ false _ _ _ _ _ _, _, a, ha => by simp [Value.initLfts] at ha
  | .ifThenElse _ _ v _ _, h, a, ha => Value.initLfts_live v h.1 a ha
  | .variants _ n _ vs V, h, a, ha => by
      by_cases hn : n < V.length
      · simp only [Value.initLfts, hn, ↓reduceIte] at ha
        exact Values.initLfts_live vs h.1 a ha
      · simp [Value.initLfts, hn] at ha
  | .lit .., _, a, ha => by simp [Value.initLfts] at ha
  | .var .., _, a, ha => by simp [Value.initLfts] at ha
  | .deadMutBorrow .., _, a, ha => by simp [Value.initLfts] at ha
  | .cyclicMutLoan .., _, a, ha => by simp [Value.initLfts] at ha
  | .cyclicMutBorrow .., _, a, ha => by simp [Value.initLfts] at ha
  | .pinnedMutBorrow .., _, a, ha => by simp [Value.initLfts] at ha
  | .deadShrBorrow .., _, a, ha => by simp [Value.initLfts] at ha
  | .activatedResBorrow .., _, a, ha => by simp [Value.initLfts] at ha
  | .activatedResLoan .., _, a, ha => by simp [Value.initLfts] at ha
  | .bot .., _, a, ha => by simp [Value.initLfts] at ha
  | .fnPtr .., _, a, ha => by simp [Value.initLfts] at ha

theorem Values.initLfts_live {Γ : LftCtx} :
    ∀ (vs : List Value), Values.AllValidLifetimes Γ vs → ∀ a ∈ Values.initLfts vs,
      BC.LftLive Γ a
  | [], _, a, ha => by simp [Values.initLfts] at ha
  | v :: vs, h, a, ha => by
      simp only [Values.initLfts, Finset.mem_union] at ha
      rcases ha with ha | ha
      · exact Value.initLfts_live v h.1 a ha
      · exact Values.initLfts_live vs h.2 a ha
end

end BorrowCheck.LLBCA

end
