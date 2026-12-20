module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnlargeBack

@[expose] public section

/-! # Environments equal up to stored cyclic sets

`Γ ⊢ Ω ≈_cyclic Ω'` only rewrites the sets `Α_c` stored in cyclic pairs. This
module introduces the proof-only relation `Env.CyclicSetsEq Ω Ω'` — the two
environments agree once every stored cyclic set is erased — and transports
reads, place evaluation and the BC view along it. -/

namespace BorrowCheck.LLBCA

/-- Erase the sets stored in the cyclic values of every binding. -/
def Env.eraseCyclicSets (Ω : Env) : Env :=
  ⟨Ω.elems.map fun
    | .binding b v => .binding b v.eraseCyclicSets
    | .frame => .frame,
   Ω.upConstraints⟩

/-- `Ω` and `Ω'` are equal up to the sets stored in cyclic values. -/
def Env.CyclicSetsEq (Ω Ω' : Env) : Prop :=
  Ω.eraseCyclicSets = Ω'.eraseCyclicSets

mutual
theorem Value.hidden_eraseCyclicSets : ∀ (v : Value), v.eraseCyclicSets.hidden = v.hidden
  | .var _ v => by simp only [Value.eraseCyclicSets, Value.hidden, Value.hidden_eraseCyclicSets v]
  | .tuple vs => by
      simp only [Value.eraseCyclicSets, Value.hidden, Values.hidden_eraseCyclicSets vs]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.hidden, Value.hidden_eraseCyclicSets v]
  | .pinnedMutBorrow _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.hidden, Value.hidden_eraseCyclicSets v]
  | .cyclicMutLoan .. => by simp only [Value.eraseCyclicSets, Value.hidden]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.hidden, Value.hidden_eraseCyclicSets v]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.eraseCyclicSets, Value.hidden, Value.hidden_eraseCyclicSets v]
  | .fakeMutLoan _ v => by
      simp only [Value.eraseCyclicSets, Value.hidden, Value.hidden_eraseCyclicSets v]
  | .shrLoan _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.hidden, Value.hidden_eraseCyclicSets v]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.hidden, Value.hidden_eraseCyclicSets v]
  | .cyclicResBorrow .. => by simp only [Value.eraseCyclicSets, Value.hidden]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.eraseCyclicSets, Value.hidden, Value.hidden_eraseCyclicSets v]
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.hidden, Value.hidden_eraseCyclicSets v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.hidden, Value.hidden_eraseCyclicSets v]
  | .box v => by simp only [Value.eraseCyclicSets, Value.hidden, Value.hidden_eraseCyclicSets v]
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.eraseCyclicSets, Value.hidden, Values.hidden_eraseCyclicSets vs]
  | .variants _ _ _ vs _ => by
      simp only [Value.eraseCyclicSets, Value.hidden, Values.hidden_eraseCyclicSets vs]
  | .bot (some v) _ => by
      simp only [Value.eraseCyclicSets, Value.hidden, Value.hidden_eraseCyclicSets v]
  | .deadMutBorrow _ _ _ _ _ (some v) => by
      simp only [Value.eraseCyclicSets, Value.hidden, Value.hidden_eraseCyclicSets v]
  | .deadShrBorrow _ _ _ (some v) => by
      simp only [Value.eraseCyclicSets, Value.hidden, Value.hidden_eraseCyclicSets v]
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.eraseCyclicSets, Value.hidden, Value.hidden_eraseCyclicSets v]
  | .lit .. | .mutLoan .. | .shrBorrow .. | .deadMutBorrow _ _ _ _ _ none
  | .deadShrBorrow _ _ _ none
  | .resBorrow .. | .bot none _ | .fnPtr .. => by simp only [Value.eraseCyclicSets]

theorem Values.hidden_eraseCyclicSets :
    ∀ (vs : List Value), Values.hidden (Values.eraseCyclicSets vs) = Values.hidden vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.eraseCyclicSets, Values.hidden, Value.hidden_eraseCyclicSets v,
        Values.hidden_eraseCyclicSets vs]
end

theorem Env.hidden_eraseCyclicSets (Ω : Env) : Ω.eraseCyclicSets.hidden = Ω.hidden := by
  obtain ⟨elems, -⟩ := Ω
  simp only [Env.eraseCyclicSets, Env.hidden, Env.bindings]
  induction elems with
  | nil => rfl
  | cons e es ih =>
      cases e with
      | frame => simpa using ih
      | binding b v => simpa [Value.hidden_eraseCyclicSets] using ih

theorem Env.CyclicSetsEq.hidden {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω') :
    Ω'.hidden = Ω.hidden := by
  rw [← Env.hidden_eraseCyclicSets Ω, ← Env.hidden_eraseCyclicSets Ω']
  exact congrArg Env.hidden h.symm

mutual
theorem Value.folds_eraseCyclicSets : ∀ (v : Value), v.eraseCyclicSets.folds = v.folds
  | .var _ v => by simp only [Value.eraseCyclicSets, Value.folds, Value.folds_eraseCyclicSets v]
  | .tuple vs => by
      simp only [Value.eraseCyclicSets, Value.folds, Values.folds_eraseCyclicSets vs]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.folds, Value.folds_eraseCyclicSets v]
  | .pinnedMutBorrow _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.folds, Value.folds_eraseCyclicSets v]
  | .cyclicMutLoan .. => by simp only [Value.eraseCyclicSets, Value.folds]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.folds, Value.folds_eraseCyclicSets v]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.eraseCyclicSets, Value.folds, Value.folds_eraseCyclicSets v]
  | .fakeMutLoan _ v => by
      simp only [Value.eraseCyclicSets, Value.folds, Value.folds_eraseCyclicSets v]
  | .shrLoan _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.folds, Value.folds_eraseCyclicSets v]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.folds, Value.folds_eraseCyclicSets v]
  | .cyclicResBorrow .. => by simp only [Value.eraseCyclicSets, Value.folds]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.eraseCyclicSets, Value.folds, Value.folds_eraseCyclicSets v]
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.folds, Value.folds_eraseCyclicSets v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.folds, Value.folds_eraseCyclicSets v]
  | .box v => by simp only [Value.eraseCyclicSets, Value.folds, Value.folds_eraseCyclicSets v]
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.eraseCyclicSets, Value.folds, Values.folds_eraseCyclicSets vs]
  | .variants _ _ _ vs _ => by
      simp only [Value.eraseCyclicSets, Value.folds, Values.folds_eraseCyclicSets vs]
  | .bot (some v) _ => by
      simp only [Value.eraseCyclicSets, Value.folds, Value.folds_eraseCyclicSets v]
  | .deadMutBorrow _ _ _ _ _ (some v) => by
      simp only [Value.eraseCyclicSets, Value.folds, Value.folds_eraseCyclicSets v]
  | .deadShrBorrow _ _ _ (some v) => by
      simp only [Value.eraseCyclicSets, Value.folds, Value.folds_eraseCyclicSets v]
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.eraseCyclicSets, Value.folds, Value.folds_eraseCyclicSets v]
  | .lit .. | .mutLoan .. | .shrBorrow .. | .deadMutBorrow _ _ _ _ _ none
  | .deadShrBorrow _ _ _ none
  | .resBorrow .. | .bot none _ | .fnPtr .. => by simp only [Value.eraseCyclicSets]

theorem Values.folds_eraseCyclicSets :
    ∀ (vs : List Value), Values.folds (Values.eraseCyclicSets vs) = Values.folds vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.eraseCyclicSets, Values.folds, Value.folds_eraseCyclicSets v,
        Values.folds_eraseCyclicSets vs]
end

theorem Env.folds_eraseCyclicSets (Ω : Env) : Ω.eraseCyclicSets.folds = Ω.folds := by
  obtain ⟨elems, -⟩ := Ω
  simp only [Env.eraseCyclicSets, Env.folds, Env.bindings]
  induction elems with
  | nil => rfl
  | cons e es ih =>
      cases e with
      | frame => simpa using ih
      | binding b v => simpa [Value.folds_eraseCyclicSets] using ih

theorem Env.CyclicSetsEq.folds {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω') :
    Ω'.folds = Ω.folds := by
  rw [← Env.folds_eraseCyclicSets Ω, ← Env.folds_eraseCyclicSets Ω']
  exact congrArg Env.folds h.symm

theorem Env.CyclicSetsEq.upConstraints {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω') :
    Ω'.upConstraints = Ω.upConstraints := by
  have h' : Ω'.eraseCyclicSets.upConstraints = Ω.eraseCyclicSets.upConstraints :=
    congrArg Env.upConstraints h.symm
  exact h'

theorem Env.CyclicSetsEq.hctx {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω') (Γ : BC.LftCtx) :
    Env.hctx Γ Ω' = Env.hctx Γ Ω :=
  Env.hctx_eq_of_folds h.folds h.upConstraints

theorem Env.CyclicSetsEq.refl (Ω : Env) : Env.CyclicSetsEq Ω Ω := rfl

theorem Env.CyclicSetsEq.symm {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω') :
    Env.CyclicSetsEq Ω' Ω := Eq.symm h

theorem Env.CyclicSetsEq.trans {Ω₁ Ω₂ Ω₃ : Env} (h₁ : Env.CyclicSetsEq Ω₁ Ω₂)
    (h₂ : Env.CyclicSetsEq Ω₂ Ω₃) : Env.CyclicSetsEq Ω₁ Ω₃ := Eq.trans h₁ h₂

theorem Env.eraseCyclicSets_bindings (Ω : Env) :
    Ω.eraseCyclicSets.bindings = Ω.bindings.map (fun p => (p.1, p.2.eraseCyclicSets)) := by
  cases Ω with
  | mk es _ =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => exact ih
          | binding b v => exact congrArg (List.cons (b, v.eraseCyclicSets)) ih

/-- `Env.eraseCyclicSets` preserves `Env.UpWf`. -/
theorem Env.UpWf.eraseCyclicSets {Γ : BC.LftCtx} {Ω : Env} (h : Env.UpWf Γ Ω) :
    Env.UpWf Γ Ω.eraseCyclicSets := by
  refine h.congr (Finset.Subset.refl _)
    (fun _ hx => by rw [Env.hidden_eraseCyclicSets]; exact hx)
    (fun _ hp => by simp only [Env.anchors, Env.folds_eraseCyclicSets] at hp; exact hp)
    (fun x v hb β hβ => ?_)
  rw [Env.eraseCyclicSets_bindings, List.mem_map] at hb
  obtain ⟨⟨b₁, v₁⟩, hb₁, heq⟩ := hb
  simp only [Prod.mk.injEq] at heq
  obtain ⟨rfl, rfl⟩ := heq
  rw [Value.toBC_eraseCyclicSets] at hβ
  exact ⟨x, v₁, hb₁, hβ⟩

/-- `Env.CyclicSetsEq` preserves `Env.UpWf`. -/
theorem Env.UpWf.of_cyclicSetsEq {Γ : BC.LftCtx} {Ω Ω' : Env} (h : Env.UpWf Γ Ω)
    (heq : Env.CyclicSetsEq Ω Ω') : Env.UpWf Γ Ω' := by
  have h1 := h.eraseCyclicSets
  rw [heq] at h1
  refine h1.congr (Finset.Subset.refl _)
    (fun _ hx => by rw [Env.hidden_eraseCyclicSets] at hx; exact hx)
    (fun _ hp => by simp only [Env.anchors, Env.folds_eraseCyclicSets]; exact hp)
    (fun x v hb β hβ => ?_)
  exact ⟨x, v.eraseCyclicSets, by
    rw [Env.eraseCyclicSets_bindings]
    exact List.mem_map.mpr ⟨(BC.Binder.named x, v), hb, rfl⟩,
    by rwa [Value.toBC_eraseCyclicSets]⟩

theorem Env.eraseCyclicSets_curFrame (Ω : Env) :
    Ω.eraseCyclicSets.curFrame = Ω.curFrame.eraseCyclicSets := by
  cases Ω with
  | mk es _ =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              have h := congrArg Env.elems ih
              simp only [Env.eraseCyclicSets, Env.curFrame, List.map_cons,
                List.takeWhile_cons] at h ⊢
              simp only [↓reduceIte, List.map_cons, h]

theorem Env.lookup_eraseCyclicSets (Ω : Env) (i : Nat) :
    Ω.eraseCyclicSets.lookup i = (Ω.lookup i).map Value.eraseCyclicSets := by
  simp only [Env.lookup, Env.eraseCyclicSets_bindings, List.getElem?_map, Option.map_map]
  rfl

theorem Env.findVarPos_eraseCyclicSets (Ω : Env) (x : String) :
    Ω.eraseCyclicSets.findVarPos x = Ω.findVarPos x := by
  simp only [Env.findVarPos, Env.eraseCyclicSets_curFrame, Env.eraseCyclicSets_bindings,
    List.findIdx?_map]
  rfl

theorem Env.CyclicSetsEq.findVarPos {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω') (x : String) :
    Ω.findVarPos x = Ω'.findVarPos x := by
  rw [← Env.findVarPos_eraseCyclicSets, h, Env.findVarPos_eraseCyclicSets]

theorem Env.CyclicSetsEq.lookup {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω') {i : Nat}
    {v : Value} (hl : Ω.lookup i = some v) :
    ∃ v', Ω'.lookup i = some v' ∧ v.eraseCyclicSets = v'.eraseCyclicSets := by
  have he := Env.lookup_eraseCyclicSets Ω i
  rw [h, Env.lookup_eraseCyclicSets, hl, Option.map_some] at he
  obtain ⟨v', hv', hev⟩ := Option.map_eq_some_iff.mp he
  exact ⟨v', hv', hev.symm⟩

/-- Reads transport along values equal up to stored cyclic sets. -/
theorem Read.cyclicSetsEq {v v₁ r : Value} {P : PathElems} (h : Read v P r)
    (he : v.eraseCyclicSets = v₁.eraseCyclicSets) :
    ∃ r₁, Read v₁ P r₁ ∧ r.eraseCyclicSets = r₁.eraseCyclicSets := by
  have hr := h.eraseCyclicSets
  rw [he] at hr
  obtain ⟨r₁, hr₁, hre⟩ := Read.of_eraseCyclicSets hr
  exact ⟨r₁, hr₁, hre⟩

/-- Environment reads transport along `Env.CyclicSetsEq`. -/
theorem EnvRead.cyclicSetsEq {Ω Ω' : Env} {π : Path} {v : Value} (h : EnvRead Ω π v)
    (hΩ : Env.CyclicSetsEq Ω Ω') :
    ∃ v', EnvRead Ω' π v' ∧ v.eraseCyclicSets = v'.eraseCyclicSets := by
  cases h with
  | base hl hr =>
      obtain ⟨v₀', hl', he₀⟩ := hΩ.lookup hl
      obtain ⟨v', hr', he⟩ := hr.cyclicSetsEq he₀
      exact ⟨v', .base hl' hr', he⟩

private theorem updateElems_eraseCyclicSets :
    ∀ (es : List EnvElem) (i : Nat) (w : Value),
      (Env.eraseCyclicSets ⟨Env.updateElems es i w, ∅⟩).elems =
        Env.updateElems (Env.eraseCyclicSets ⟨es, ∅⟩).elems i w.eraseCyclicSets
  | [], _, _ => rfl
  | .frame :: t, i, w => by
      simp only [Env.eraseCyclicSets, Env.updateElems, List.map_cons]
      exact congrArg (List.cons .frame) (updateElems_eraseCyclicSets t i w)
  | .binding _ _ :: _, 0, _ => rfl
  | .binding b v :: t, i + 1, w => by
      simp only [Env.eraseCyclicSets, Env.updateElems, List.map_cons]
      exact congrArg (List.cons (.binding b v.eraseCyclicSets))
        (updateElems_eraseCyclicSets t i w)

theorem Env.eraseCyclicSets_update (Ω : Env) (i : Nat) (w : Value) :
    (Ω.update i w).eraseCyclicSets = Ω.eraseCyclicSets.update i w.eraseCyclicSets := by
  cases Ω with
  | mk es U => exact congrArg (fun es' => Env.mk es' U) (updateElems_eraseCyclicSets es i w)

private theorem updateElems_self :
    ∀ (es : List EnvElem) (i : Nat) (v : Value),
      (Env.mk es ∅).lookup i = some v → Env.updateElems es i v = es
  | [], _, _, _ => rfl
  | .frame :: t, i, v, h => by
      simp only [Env.updateElems]
      exact congrArg (List.cons .frame) (updateElems_self t i v (by simpa using h))
  | .binding b w :: t, 0, v, h => by
      simp only [Env.lookup, Env.bindings_cons_binding, List.getElem?_cons_zero,
        Option.map_some, Option.some.injEq] at h
      subst h
      rfl
  | .binding b w :: t, i + 1, v, h => by
      simp only [Env.updateElems]
      exact congrArg (List.cons (.binding b w)) (updateElems_self t i v (by simpa using h))

private theorem Env.update_lookup_self {Ω : Env} {i : Nat} {v : Value}
    (hl : Ω.lookup i = some v) : Ω.update i v = Ω := by
  cases Ω with
  | mk es U => exact congrArg (fun es' => Env.mk es' U) (updateElems_self es i v hl)

/-- Writing, at a path, a value equal up to stored cyclic sets to the one read
    there yields an environment equal up to stored cyclic sets. -/
theorem EnvWrite.cyclicSetsEq {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old)
    (he : new.eraseCyclicSets = old.eraseCyclicSets) : Env.CyclicSetsEq Ω Ω' := by
  cases hw with
  | @base v v' hl hwrite henv =>
      subst henv
      cases hr with
      | @base v₀ hl₀ hread =>
          rw [hl] at hl₀
          cases hl₀
          have hself := hread.write_self.eraseCyclicSets
          have hnew := hwrite.eraseCyclicSets
          rw [he] at hnew
          have hv' := hnew.det hself
          have hle : Ω.eraseCyclicSets.lookup π.pos = some v.eraseCyclicSets := by
            rw [Env.lookup_eraseCyclicSets, hl, Option.map_some]
          show Ω.eraseCyclicSets = (Ω.update π.pos v').eraseCyclicSets
          rw [Env.eraseCyclicSets_update, hv', Env.update_lookup_self hle]

theorem DirectEnlargeCyclicSets.cyclicSetsEq {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : DirectEnlargeCyclicSets Γ Ω Ω') : Env.CyclicSetsEq Ω Ω' := by
  cases h with
  | mutable hb hl _ _ hwb hwl =>
      have hl₁ := hwb.enlargeMut_loan_read hb hl
      exact (hwb.cyclicSetsEq hb (by simp [Value.eraseCyclicSets])).trans
        (hwl.cyclicSetsEq hl₁ (by simp [Value.eraseCyclicSets]))
  | reserved hl hb _ _ hwl hwb =>
      have hb₁ := hwl.enlargeRes_borrow_read hl hb
      exact (hwl.cyclicSetsEq hl (by simp [Value.eraseCyclicSets])).trans
        (hwb.cyclicSetsEq hb₁ (by simp [Value.eraseCyclicSets]))

/-- `Γ ⊢ Ω ≈_cyclic Ω'` implies that `Ω` and `Ω'` are equal up to stored cyclic sets. -/
theorem EnlargeCyclicSets.cyclicSetsEq {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : EnlargeCyclicSets Γ Ω Ω') : Env.CyclicSetsEq Ω Ω' :=
  EnlargeCyclicSets.lift Env.CyclicSetsEq.refl (fun h₁ h₂ => h₁.trans h₂)
    (fun hd => hd.cyclicSetsEq) h

private theorem bindingsToBC_eraseCyclicSets :
    ∀ (ps : List (Binder × Value)),
      bindingsToBC (ps.map (fun p => (p.1, p.2.eraseCyclicSets))) = bindingsToBC ps
  | [] => rfl
  | (b, v) :: ps => by
      have ht := bindingsToBC_eraseCyclicSets ps
      cases b with
      | anon => simpa only [List.map_cons, bindingsToBC, List.filterMap_cons] using ht
      | named x =>
          simp only [List.map_cons, bindingsToBC, List.filterMap_cons] at ht ⊢
          rw [Value.toBC_eraseCyclicSets, ht]

theorem Env.toBC_eraseCyclicSets (Ω : Env) : Ω.eraseCyclicSets.toBC = Ω.toBC := by
  simp only [Env.toBC, Env.eraseCyclicSets_curFrame, Env.eraseCyclicSets_bindings,
    bindingsToBC_eraseCyclicSets]

/-- Stored cyclic sets are invisible to BC. -/
theorem Env.CyclicSetsEq.toBC {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω') :
    Ω.toBC = Ω'.toBC := by
  rw [← Env.toBC_eraseCyclicSets, h, Env.toBC_eraseCyclicSets]

theorem Env.CyclicSetsEq.toBCWithSymbolicIds {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω')
    (σ : SymbolicId → SymbolicId) : Ω.toBCWithSymbolicIds σ = Ω'.toBCWithSymbolicIds σ := by
  rw [Env.toBCWithSymbolicIds, Env.toBCWithSymbolicIds, h.toBC]

/-! ### Inverting erasure on non-cyclic constructors -/

theorem Value.eq_box_of_eraseCyclicSets {v : Value} {c : Value}
    (h : v.eraseCyclicSets = .box c) :
    ∃ u, v = .box u ∧ u.eraseCyclicSets = c := by
  match v, h with
  | .box u, h =>
      simp only [Value.eraseCyclicSets, Value.box.injEq] at h
      exact ⟨u, rfl, h⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_ifThenElse_of_eraseCyclicSets {v : Value} {s : SymbolicId} {b : Bool} {τ_i_0 τ : BC.Ty}
    {c : Value}
    (h : v.eraseCyclicSets = .ifThenElse s b c τ_i_0 τ) :
    ∃ u, v = .ifThenElse s b u τ_i_0 τ ∧ u.eraseCyclicSets = c := by
  match v, h with
  | .ifThenElse _ _ u _ _, h =>
      simp only [Value.eraseCyclicSets, Value.ifThenElse.injEq] at h
      exact ⟨u, by simp only [h], by simp only [h]⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h | .bot none _, h
  | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_mutBorrow_of_eraseCyclicSets {v : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {c : Value}
    (h : v.eraseCyclicSets = .mutBorrow ℓ α₀ α τ_p_0 τ_p c) :
    ∃ u, v = .mutBorrow ℓ α₀ α τ_p_0 τ_p u ∧ u.eraseCyclicSets = c := by
  match v, h with
  | .mutBorrow _ _ _ _ _ u, h =>
      simp only [Value.eraseCyclicSets, Value.mutBorrow.injEq] at h
      exact ⟨u, by simp only [h], by simp only [h]⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .cyclicMutLoan .., h
  | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h | .shrLoan .., h
  | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h | .cyclicResBorrow .., h
  | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h | .box .., h
  | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_pinnedMutBorrow_of_eraseCyclicSets {v : Value} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {c : Value}
    (h : v.eraseCyclicSets = .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c c) :
    ∃ u, v = .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c u ∧ u.eraseCyclicSets = c := by
  match v, h with
  | .pinnedMutBorrow _ _ _ _ _ _ u, h =>
      simp only [Value.eraseCyclicSets, Value.pinnedMutBorrow.injEq] at h
      exact ⟨u, by simp only [h], by simp only [h]⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .cyclicMutLoan .., h
  | .cyclicMutBorrow .., h | .mutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h | .shrLoan .., h
  | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h | .cyclicResBorrow .., h
  | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h | .box .., h
  | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_shrLoan_of_eraseCyclicSets {v : Value} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {c : Value}
    (h : v.eraseCyclicSets = .shrLoan vis ℓ α c) :
    ∃ u, v = .shrLoan vis ℓ α u ∧ u.eraseCyclicSets = c := by
  match v, h with
  | .shrLoan _ _ _ u, h =>
      simp only [Value.eraseCyclicSets, Value.shrLoan.injEq] at h
      exact ⟨u, by simp only [h], by simp only [h]⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h | .cyclicResBorrow .., h
  | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h | .box .., h
  | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_virtualMutLoan_of_eraseCyclicSets {v : Value} {α₀ α : Lifetime} {τ_f : BC.Ty}
    {τs : List BC.Ty} {c : Value}
    (h : v.eraseCyclicSets = .virtualMutLoan α₀ α c τ_f τs) :
    ∃ u, v = .virtualMutLoan α₀ α u τ_f τs ∧ u.eraseCyclicSets = c := by
  match v, h with
  | .virtualMutLoan _ _ u _ _, h =>
      simp only [Value.eraseCyclicSets, Value.virtualMutLoan.injEq] at h
      exact ⟨u, by simp only [h], by simp only [h]⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .fakeMutLoan .., h | .shrLoan .., h
  | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h | .cyclicResBorrow .., h
  | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h | .box .., h
  | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_fakeMutLoan_of_eraseCyclicSets {v : Value} {α : Option Lifetime} {c : Value}
    (h : v.eraseCyclicSets = .fakeMutLoan α c) :
    ∃ u, v = .fakeMutLoan α u ∧ u.eraseCyclicSets = c := by
  match v, h with
  | .fakeMutLoan _ u, h =>
      simp only [Value.eraseCyclicSets, Value.fakeMutLoan.injEq] at h
      exact ⟨u, by simp only [h], by simp only [h]⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .shrLoan .., h
  | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h | .cyclicResBorrow .., h
  | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h | .box .., h
  | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_bot_of_eraseCyclicSets {v : Value} {τ : BC.Ty} {c : Value}
    (h : v.eraseCyclicSets = .bot (some c) τ) :
    ∃ u, v = .bot (some u) τ ∧ u.eraseCyclicSets = c := by
  match v, h with
  | .bot (some u) _, h =>
      simp only [Value.eraseCyclicSets, Value.bot.injEq, Option.some.injEq] at h
      exact ⟨u, by simp only [h], by simp only [h]⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_deadMutBorrowSome_of_eraseCyclicSets {v : Value} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {c : Value}
    (h : v.eraseCyclicSets = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some c)) :
    ∃ u, v = .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some u) ∧ u.eraseCyclicSets = c := by
  match v, h with
  | .deadMutBorrow _ _ _ _ _ (some u), h =>
      simp only [Value.eraseCyclicSets, Value.deadMutBorrow.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨u, rfl, rfl⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h
  | .deadMutBorrow _ _ _ _ _ none, h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_deadShrBorrowSome_of_eraseCyclicSets {v : Value} {α : Option Lifetime}
    {τ₀ τ : BC.Ty} {c : Value}
    (h : v.eraseCyclicSets = .deadShrBorrow α τ₀ τ (some c)) :
    ∃ u, v = .deadShrBorrow α τ₀ τ (some u) ∧ u.eraseCyclicSets = c := by
  match v, h with
  | .deadShrBorrow _ _ _ (some u), h =>
      simp only [Value.eraseCyclicSets, Value.deadShrBorrow.injEq, Option.some.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl⟩ := h
      exact ⟨u, rfl, rfl⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .adt .., h
  | .deadMutBorrow _ _ _ _ _ none, h | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_activatedResBorrow_of_eraseCyclicSets {v : Value} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {c : Value}
    (h : v.eraseCyclicSets = .activatedResBorrow α τ_p β τ_f c) :
    ∃ u, v = .activatedResBorrow α τ_p β τ_f u ∧ u.eraseCyclicSets = c := by
  match v, h with
  | .activatedResBorrow _ _ _ _ u, h =>
      simp only [Value.eraseCyclicSets, Value.activatedResBorrow.injEq] at h
      exact ⟨u, by simp only [h], by simp only [h]⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .cyclicResBorrow .., h
  | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h | .box .., h
  | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_resLoan_of_eraseCyclicSets {v : Value} {res vis : Bool} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {c : Value}
    (h : v.eraseCyclicSets = .resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs) :
    ∃ u, v = .resLoan res ℓ α₀ α τ_p u vis β₀ β τ_f τs ∧ u.eraseCyclicSets = c := by
  match v, h with
  | .resLoan _ _ _ _ _ u _ _ _ _ _, h =>
      simp only [Value.eraseCyclicSets, Value.resLoan.injEq] at h
      exact ⟨u, by simp only [h], by simp only [h]⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .activatedResLoan .., h | .cyclicResLoan .., h | .box .., h
  | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_activatedResLoan_of_eraseCyclicSets {v : Value} {α β : Option Lifetime}
    {τ_p τ_c τ_f : BC.Ty} {c : Value}
    (h : v.eraseCyclicSets = .activatedResLoan α τ_p τ_c β τ_f c) :
    ∃ u, v = .activatedResLoan α τ_p τ_c β τ_f u ∧ u.eraseCyclicSets = c := by
  match v, h with
  | .activatedResLoan _ _ _ _ _ u, h =>
      simp only [Value.eraseCyclicSets, Value.activatedResLoan.injEq] at h
      exact ⟨u, by simp only [h], by simp only [h]⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .cyclicResLoan .., h | .box .., h
  | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_tuple_of_eraseCyclicSets {v : Value} {c : List Value}
    (h : v.eraseCyclicSets = .tuple c) :
    ∃ u, v = .tuple u ∧ Values.eraseCyclicSets u = c := by
  match v, h with
  | .tuple u, h =>
      simp only [Value.eraseCyclicSets, Value.tuple.injEq] at h
      exact ⟨u, rfl, h⟩
  | .lit .., h | .var .., h | .mutLoan .., h | .mutBorrow .., h | .cyclicMutLoan .., h
  | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h | .shrLoan .., h
  | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h | .cyclicResBorrow .., h
  | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h | .box .., h
  | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_adt_of_eraseCyclicSets {v : Value} {T : String} {n : Nat} {cons : Bool}
    {αs? : Option AdtHeader}
    {τs : List BC.Ty} {c : List Value}
    (h : v.eraseCyclicSets = .adt T n cons αs? τs c ηs ζ φ) :
    ∃ u, v = .adt T n cons αs? τs u ηs ζ φ ∧ Values.eraseCyclicSets u = c := by
  match v, h with
  | .adt _ _ _ _ _ u _ _ _, h =>
      simp only [Value.eraseCyclicSets, Value.adt.injEq] at h
      exact ⟨u, by simp only [h], by simp only [h]⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_variants_of_eraseCyclicSets {v : Value} {T : String} {n : Nat}
    {τs : List BC.Ty} {c : List Value} {V : List (Option (List BC.Ty))}
    (h : v.eraseCyclicSets = .variants T n τs c V) :
    ∃ u, v = .variants T n τs u V ∧ Values.eraseCyclicSets u = c := by
  match v, h with
  | .variants _ _ _ u _, h =>
      simp only [Value.eraseCyclicSets, Value.variants.injEq] at h
      exact ⟨u, by simp only [h], by simp only [h]⟩
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .shrBorrow .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .box .., h | .ifThenElse .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h | .adt .., h =>
      simp [Value.eraseCyclicSets] at h

theorem Value.eq_shrBorrow_of_eraseCyclicSets {v : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ : BC.Ty} {α : Option Lifetime} {τ : BC.Ty}
    (h : v.eraseCyclicSets = .shrBorrow ℓ α₀ τ₀ α τ) : v = .shrBorrow ℓ α₀ τ₀ α τ := by
  match v, h with
  | .shrBorrow .., h => exact h
  | .lit .., h | .var .., h | .tuple .., h | .mutLoan .., h | .mutBorrow .., h
  | .cyclicMutLoan .., h | .cyclicMutBorrow .., h | .virtualMutLoan .., h | .fakeMutLoan .., h
  | .shrLoan .., h | .box .., h | .resBorrow .., h | .activatedResBorrow .., h
  | .cyclicResBorrow .., h | .resLoan .., h | .activatedResLoan .., h | .cyclicResLoan .., h
  | .ifThenElse .., h | .adt .., h | .deadMutBorrow _ _ _ _ _ none, h
  | .deadMutBorrow _ _ _ _ _ (some _), h
  | .deadShrBorrow _ _ _ none, h | .deadShrBorrow _ _ _ (some _), h
  | .bot none _, h | .bot (some _) _, h =>
      simp [Value.eraseCyclicSets] at h

private theorem EnvRead.child {Ω : Env} {π : Path} {v c : Value} {e : PathElem}
    (h : EnvRead Ω π v) (hc : v.childAt e = some c) : EnvRead Ω (π ++ [e]) c :=
  EnvRead.append h (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)

private theorem Values.getElem?_eraseCyclicSets {us vs : List Value}
    (h : Values.eraseCyclicSets us = Values.eraseCyclicSets vs) {i : Nat} {v : Value}
    (hv : vs[i]? = some v) :
    ∃ u, us[i]? = some u ∧ v.eraseCyclicSets = u.eraseCyclicSets := by
  rw [Values.eraseCyclicSets_eq_map, Values.eraseCyclicSets_eq_map] at h
  have hi := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, hv, Option.map_some] at hi
  obtain ⟨u, hu, he⟩ := Option.map_eq_some_iff.mp hi
  exact ⟨u, hu, he.symm⟩

/-- **Place evaluation transports along `Env.CyclicSetsEq`.** Start from a value
    equal up to stored cyclic sets, read at the same path of the target
    environment; the halves of every cyclic pair of the target agree on their
    stored set, so the cyclic jumps still find their partner. -/
theorem PlaceEval.cyclicSetsEq {Γ : BC.LftCtx} {Ω Ω' : Env} {π π' : Path} {v w : Value}
    {P : Projs} {k : Capa} (h : PlaceEval Γ Ω π v P k w π')
    (hΩ : Env.CyclicSetsEq Ω Ω') (ha : Ω'.CyclicSetsAgree) :
    ∀ {v₁ : Value}, EnvRead Ω' π v₁ → v.eraseCyclicSets = v₁.eraseCyclicSets →
      ∃ w₁, PlaceEval Γ Ω' π v₁ P k w₁ π' ∧ w.eraseCyclicSets = w₁.eraseCyclicSets := by
  induction h with
  | base hP hv =>
      intro v₁ _ he
      subst hv
      exact ⟨v₁, .base hP rfl, he⟩
  | ifThenElse hs _ ih =>
      intro v₁ hr he
      subst hs
      obtain ⟨u, rfl, hu⟩ := Value.eq_ifThenElse_of_eraseCyclicSets he.symm
      obtain ⟨w₁, hp, hw⟩ := ih (hr.child rfl) hu.symm
      exact ⟨w₁, .ifThenElse rfl hp, hw⟩
  | derefBox hs hP _ ih =>
      intro v₁ hr he
      subst hs
      obtain ⟨u, rfl, hu⟩ := Value.eq_box_of_eraseCyclicSets he.symm
      obtain ⟨w₁, hp, hw⟩ := ih (hr.child rfl) hu.symm
      exact ⟨w₁, .derefBox rfl hP hp, hw⟩
  | derefMutBorrow hs hP hk _ ih =>
      intro v₁ hr he
      subst hs
      obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he.symm
      obtain ⟨w₁, hp, hw⟩ := ih (hr.child rfl) hu.symm
      exact ⟨w₁, .derefMutBorrow rfl hP hk hp, hw⟩
  | derefPinnedMutBorrow hs hP hk _ ih =>
      intro v₁ hr he
      subst hs
      obtain ⟨u, rfl, hu⟩ := Value.eq_pinnedMutBorrow_of_eraseCyclicSets he.symm
      obtain ⟨w₁, hp, hw⟩ := ih (hr.child rfl) hu.symm
      exact ⟨w₁, .derefPinnedMutBorrow rfl hP hk hp, hw⟩
  | derefMutBorrowDerefCapa hs hP hk hle _ ih =>
      intro v₁ hr he
      subst hs
      obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he.symm
      obtain ⟨w₁, hp, hw⟩ := ih (hr.child rfl) hu.symm
      exact ⟨w₁, .derefMutBorrowDerefCapa rfl hP hk hle hp, hw⟩
  | derefShrBorrow hs hl hk _ ih =>
      intro v₁ hr he
      subst hs
      have hv₁ := Value.eq_shrBorrow_of_eraseCyclicSets he.symm
      subst hv₁
      obtain ⟨x, hx, hxe⟩ := hl.cyclicSetsEq hΩ
      obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets hxe.symm
      obtain ⟨w₁, hp, hw⟩ := ih (hx.child rfl) hu.symm
      exact ⟨w₁, .derefShrBorrow rfl hx hk hp, hw⟩
  | enterSharedLoan hs hk _ ih =>
      intro v₁ hr he
      subst hs
      obtain ⟨u, rfl, hu⟩ := Value.eq_shrLoan_of_eraseCyclicSets he.symm
      obtain ⟨w₁, hp, hw⟩ := ih (hr.child rfl) hu.symm
      exact ⟨w₁, .enterSharedLoan rfl hk hp, hw⟩
  | enterVirtualMutLoan hs hk _ ih =>
      intro v₁ hr he
      subst hs
      obtain ⟨u, rfl, hu⟩ := Value.eq_virtualMutLoan_of_eraseCyclicSets he.symm
      obtain ⟨w₁, hp, hw⟩ := ih (hr.child rfl) hu.symm
      exact ⟨w₁, .enterVirtualMutLoan rfl hk hp, hw⟩
  | enterFakeMutLoan hs _ ih =>
      intro v₁ hr he
      subst hs
      obtain ⟨u, rfl, hu⟩ := Value.eq_fakeMutLoan_of_eraseCyclicSets he.symm
      obtain ⟨w₁, hp, hw⟩ := ih (hr.child rfl) hu.symm
      exact ⟨w₁, .enterFakeMutLoan rfl hp, hw⟩
  | cyclicMutLoan hs hb _ ih =>
      intro v₁ hr he
      subst hs
      obtain ⟨Α₁, rfl⟩ := Value.eq_cyclicMutLoan_of_eraseCyclicSets he.symm
      obtain ⟨x, hx, hxe⟩ := hb.cyclicSetsEq hΩ
      obtain ⟨Α₂, u, rfl⟩ := Value.eq_cyclicMutBorrow_of_eraseCyclicSets hxe.symm
      have hA := ha.1 hr hx
      subst hA
      simp only [Value.eraseCyclicSets, Value.cyclicMutBorrow.injEq] at hxe
      obtain ⟨w₁, hp, hw⟩ := ih (hx.child rfl) hxe.2.2.2.2.2.2.2
      exact ⟨w₁, .cyclicMutLoan rfl hx hp, hw⟩
  | enterVirtualBottom hs _ ih =>
      intro v₁ hr he
      subst hs
      obtain ⟨u, rfl, hu⟩ := Value.eq_bot_of_eraseCyclicSets he.symm
      obtain ⟨w₁, hp, hw⟩ := ih (hr.child rfl) hu.symm
      exact ⟨w₁, .enterVirtualBottom rfl hp, hw⟩
  | enterDeadMutBorrow hs _ ih =>
      intro v₁ hr he
      subst hs
      obtain ⟨u, rfl, hu⟩ := Value.eq_deadMutBorrowSome_of_eraseCyclicSets he.symm
      obtain ⟨w₁, hp, hw⟩ := ih (hr.child rfl) hu.symm
      exact ⟨w₁, .enterDeadMutBorrow rfl hp, hw⟩
  | enterDeadShrBorrow hs _ ih =>
      intro v₁ hr he
      subst hs
      obtain ⟨u, rfl, hu⟩ := Value.eq_deadShrBorrowSome_of_eraseCyclicSets he.symm
      obtain ⟨w₁, hp, hw⟩ := ih (hr.child rfl) hu.symm
      exact ⟨w₁, .enterDeadShrBorrow rfl hp, hw⟩
  | enterActivatedResBorrow hs _ ih =>
      intro v₁ hr he
      subst hs
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResBorrow_of_eraseCyclicSets he.symm
      obtain ⟨w₁, hp, hw⟩ := ih (hr.child rfl) hu.symm
      exact ⟨w₁, .enterActivatedResBorrow rfl hp, hw⟩
  | cyclicResBorrow hs hP hk hl _ ih =>
      intro v₁ hr he
      subst hs
      obtain ⟨Α₁, rfl⟩ := Value.eq_cyclicResBorrow_of_eraseCyclicSets he.symm
      obtain ⟨x, hx, hxe⟩ := hl.cyclicSetsEq hΩ
      obtain ⟨Α₂, u, rfl⟩ := Value.eq_cyclicResLoan_of_eraseCyclicSets hxe.symm
      have hA := ha.2 hx hr
      subst hA
      simp only [Value.eraseCyclicSets, Value.cyclicResLoan.injEq] at hxe
      obtain ⟨w₁, hp, hw⟩ := ih (hx.child rfl) hxe.2.2.2.2.2.2.2
      exact ⟨w₁, .cyclicResBorrow rfl hP hk hx hp, hw⟩
  | enterReservedLoan hs hk _ ih =>
      intro v₁ hr he
      subst hs
      obtain ⟨u, rfl, hu⟩ := Value.eq_resLoan_of_eraseCyclicSets he.symm
      obtain ⟨w₁, hp, hw⟩ := ih (hr.child rfl) hu.symm
      exact ⟨w₁, .enterReservedLoan rfl hk hp, hw⟩
  | enterActivatedResLoan hs _ ih =>
      intro v₁ hr he
      subst hs
      obtain ⟨u, rfl, hu⟩ := Value.eq_activatedResLoan_of_eraseCyclicSets he.symm
      obtain ⟨w₁, hp, hw⟩ := ih (hr.child rfl) hu.symm
      exact ⟨w₁, .enterActivatedResLoan rfl hp, hw⟩
  | fieldTuple hs hi hP _ ih =>
      intro v₁ hr he
      subst hs
      obtain ⟨us, rfl, hus⟩ := Value.eq_tuple_of_eraseCyclicSets he.symm
      obtain ⟨u, hu, hue⟩ := Values.getElem?_eraseCyclicSets hus hi
      obtain ⟨w₁, hp, hw⟩ := ih (hr.child hu) hue
      exact ⟨w₁, .fieldTuple rfl hu hP hp, hw⟩
  | fieldAdt hs hi hP _ ih =>
      intro v₁ hr he
      subst hs
      obtain ⟨us, rfl, hus⟩ := Value.eq_adt_of_eraseCyclicSets he.symm
      obtain ⟨u, hu, hue⟩ := Values.getElem?_eraseCyclicSets hus hi
      obtain ⟨w₁, hp, hw⟩ := ih (hr.child hu) hue
      exact ⟨w₁, .fieldAdt rfl hu hP hp, hw⟩
  | fieldVariants hs hi hP _ ih =>
      intro v₁ hr he
      subst hs
      obtain ⟨us, rfl, hus⟩ := Value.eq_variants_of_eraseCyclicSets he.symm
      obtain ⟨u, hu, hue⟩ := Values.getElem?_eraseCyclicSets hus hi
      obtain ⟨w₁, hp, hw⟩ := ih (hr.child hu) hue
      exact ⟨w₁, .fieldVariants rfl hu hP hp, hw⟩

/-- Place evaluation from a variable transports along `Env.CyclicSetsEq`. -/
theorem Place.cyclicSetsEq {Γ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place} {k : Capa}
    {w : Value} {π : Path} (h : Place Γ Ω p k w π) (hΩ : Env.CyclicSetsEq Ω Ω')
    (ha : Ω'.CyclicSetsAgree) :
    ∃ w₁, Place Γ Ω' p k w₁ π ∧ w.eraseCyclicSets = w₁.eraseCyclicSets := by
  cases h with
  | base hx hl hp =>
      obtain ⟨v₁, hl₁, he⟩ := hΩ.lookup hl
      obtain ⟨w₁, hp₁, hw⟩ := hp.cyclicSetsEq hΩ ha (.base hl₁ (.base rfl rfl)) he
      exact ⟨w₁, .base (by rw [← hΩ.findVarPos]; exact hx) hl₁ (by rw [hΩ.hctx]; exact hp₁), hw⟩

/-- `Γ ⊢ Ω ≈_cyclic Ω'` transports place evaluation, provided the halves of every
    cyclic pair of `Ω` agree on their stored set and identifiers are unique. -/
theorem PlaceEval.enlargeCyclicSets {Γ Γ₀ : BC.LftCtx} {Ω Ω' : Env} {π π' : Path}
    {v w : Value} {P : Projs} {k : Capa} (h : PlaceEval Γ Ω π v P k w π')
    (he : EnlargeCyclicSets Γ₀ Ω Ω') (ha : Ω.CyclicSetsAgree)
    (hlu : Ω.LoansUnique) (hbu : Ω.BorrowsUnique) {v₁ : Value}
    (hr : EnvRead Ω' π v₁) (hv : v.eraseCyclicSets = v₁.eraseCyclicSets) :
    ∃ w₁, PlaceEval Γ Ω' π v₁ P k w₁ π' ∧ w.eraseCyclicSets = w₁.eraseCyclicSets :=
  h.cyclicSetsEq he.cyclicSetsEq (he.readsBack_agree ha hlu hbu).2 hr hv

theorem Place.enlargeCyclicSets {Γ Γ₀ : BC.LftCtx} {Ω Ω' : Env} {p : BC.Place} {k : Capa}
    {w : Value} {π : Path} (h : Place Γ Ω p k w π)
    (he : EnlargeCyclicSets Γ₀ Ω Ω') (ha : Ω.CyclicSetsAgree)
    (hlu : Ω.LoansUnique) (hbu : Ω.BorrowsUnique) :
    ∃ w₁, Place Γ Ω' p k w₁ π ∧ w.eraseCyclicSets = w₁.eraseCyclicSets :=
  h.cyclicSetsEq he.cyclicSetsEq (he.readsBack_agree ha hlu hbu).2

/-! ### Loan identifiers -/

mutual
theorem Value.loans_eraseCyclicSets : (v : Value) → v.eraseCyclicSets.loans = v.loans
  | .var _ v => by
      simp only [Value.eraseCyclicSets, Value.loans, Value.loans_eraseCyclicSets v]
  | .tuple vs => by
      simp only [Value.eraseCyclicSets, Value.loans, Values.loans_eraseCyclicSets vs]
  | .mutBorrow _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.loans, Value.loans_eraseCyclicSets v]
  | .pinnedMutBorrow _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.loans, Value.loans_eraseCyclicSets v]
  | .cyclicMutBorrow _ _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.loans, Value.loans_eraseCyclicSets v]
  | .virtualMutLoan _ _ v _ _ => by
      simp only [Value.eraseCyclicSets, Value.loans, Value.loans_eraseCyclicSets v]
  | .fakeMutLoan _ v => by
      simp only [Value.eraseCyclicSets, Value.loans, Value.loans_eraseCyclicSets v]
  | .shrLoan _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.loans, Value.loans_eraseCyclicSets v]
  | .activatedResBorrow _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.loans, Value.loans_eraseCyclicSets v]
  | .resLoan _ _ _ _ _ v _ _ _ _ _ => by
      simp only [Value.eraseCyclicSets, Value.loans, Value.loans_eraseCyclicSets v]
  | .activatedResLoan _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.loans, Value.loans_eraseCyclicSets v]
  | .cyclicResLoan _ _ _ _ _ _ _ v => by
      simp only [Value.eraseCyclicSets, Value.loans, Value.loans_eraseCyclicSets v]
  | .box v => by
      simp only [Value.eraseCyclicSets, Value.loans, Value.loans_eraseCyclicSets v]
  | .adt _ _ _ _ _ vs _ _ _ => by
      simp only [Value.eraseCyclicSets, Value.loans, Values.loans_eraseCyclicSets vs]
  | .variants _ _ _ vs _ => by
      simp only [Value.eraseCyclicSets, Value.loans, Values.loans_eraseCyclicSets vs]
  | .bot (some v) _ => by
      simp only [Value.eraseCyclicSets, Value.loans, Value.loans_eraseCyclicSets v]
  | .deadMutBorrow _ _ _ _ _ (some v) => by
      simp only [Value.eraseCyclicSets, Value.loans, Value.loans_eraseCyclicSets v]
  | .deadShrBorrow _ _ _ (some v) => by
      simp only [Value.eraseCyclicSets, Value.loans, Value.loans_eraseCyclicSets v]
  | .ifThenElse _ _ v _ _ => by
      simp only [Value.eraseCyclicSets, Value.loans, Value.loans_eraseCyclicSets v]
  | .lit .. | .mutLoan .. | .cyclicMutLoan .. | .shrBorrow .. | .resBorrow ..
  | .cyclicResBorrow .. | .deadMutBorrow _ _ _ _ _ none | .deadShrBorrow _ _ _ none
  | .bot none _ | .fnPtr .. => rfl

theorem Values.loans_eraseCyclicSets :
    (vs : List Value) → Values.loans (Values.eraseCyclicSets vs) = Values.loans vs
  | [] => rfl
  | v :: vs => by
      simp only [Values.eraseCyclicSets, Values.loans, Value.loans_eraseCyclicSets v,
        Values.loans_eraseCyclicSets vs]
end

theorem Env.loans_eraseCyclicSets (Ω : Env) : Ω.eraseCyclicSets.loans = Ω.loans := by
  simp only [Env.loans, Env.eraseCyclicSets_bindings, List.flatMap_map,
    Value.loans_eraseCyclicSets]

theorem Env.CyclicSetsEq.loans {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω') :
    Ω.loans = Ω'.loans := by
  rw [← Env.loans_eraseCyclicSets, h, Env.loans_eraseCyclicSets]

theorem Env.CyclicSetsEq.loanSet {Ω Ω' : Env} (h : Env.CyclicSetsEq Ω Ω') :
    Ω.loanSet = Ω'.loanSet := by
  rw [Env.loanSet, Env.loanSet, h.loans]

/-- Values equal up to stored cyclic sets designate the same loan. -/
theorem Value.loanId_eq_of_eraseCyclicSets {v v' : Value}
    (h : v.eraseCyclicSets = v'.eraseCyclicSets) : v.loanId = v'.loanId := by
  rw [← Value.loanId_eraseCyclicSets, h, Value.loanId_eraseCyclicSets]

/-- Values equal up to stored cyclic sets designate the same mutable borrow. -/
theorem Value.mutBorrowId_eq_of_eraseCyclicSets {v v' : Value}
    (h : v.eraseCyclicSets = v'.eraseCyclicSets) : v.mutBorrowId = v'.mutBorrowId := by
  rw [← Value.mutBorrowId_eraseCyclicSets, h, Value.mutBorrowId_eraseCyclicSets]

end BorrowCheck.LLBCA

end
