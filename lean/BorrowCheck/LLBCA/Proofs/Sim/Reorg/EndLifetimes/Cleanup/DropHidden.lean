module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Subtype
public import BorrowCheck.LLBCA.Proofs.ExpandTyping

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # Dropping the hidden shared loans of the empty lifetime

`Env.ReorgInvariant.finish` exits the lifetime-ending phase at the **permissive**
well-formedness mode: `ReorgEnd-SharedLoan` retargets a shared loan of a dead
lifetime to `∅` while preserving its visibility, so the phase necessarily
produces *hidden* shared loans at `∅` whose only enclosing justifier is itself
dead — a shape the strict mode rejects, and one that no further retargeting can
repair (`report-proof-z20` §3.2–§3.5).

This module computes the closing drop of hidden shared loans at `∅`.
The drop leaves CRL retained currents fixed: ordinary annotated subtyping
does not modify them, and local well-formedness checks them permissively
even when the enclosing value is checked strictly.

* Outside a fixed CRL current, `Subtype-SharedLoan-Dead-Left` drops a shared loan
  of a dead lifetime irrespective of its visibility, and `Lft-Empty-Dead`
  gives `Γ ⊢ dead(∅)`.
* It leaves `Ω.toBC` **unchanged**: `toBC`'s hidden-SL case erases a hidden
  shared loan outright, so the dropped node had no BC image at all
  (`Value.toBC_dropDeadHidden`).
* Outside the fixed payloads, it is exactly sufficient: `Env.AllValidLifetimes`
  forces every *remaining* hidden shared loan to carry `some a` with `a` live,
  hence not dead, hence its
  permissive-mode justification is already the live-justifier disjunct — which
  is the strict-mode one. The drop is precisely the difference between the two
  modes (`Value.WellFormed.dropDeadHidden`).

The five **BC-invisible payloads** — the value under a `.var` wrapper and the
values retained by `DMB`, `DSB`, `CMB` and `CRL` — are left untouched: `Value.toBC`
erases them and `Subtype` carries them *invariantly*
(`Subtype-DeadMutableBorrow`, `-DeadSharedBorrow`, `-CyclicMutableBorrow`,
`-CyclicReservedLoan`), so the closing subtype cannot modify them.
They are exactly the payloads
`Value.WellFormed` checks at the permissive mode in either mode, so leaving them
alone is not merely allowed but required. -/

mutual
/-- Erase every hidden shared loan of the empty lifetime, structurally.

    The recursion deliberately stops at the five BC-invisible payloads. -/
noncomputable def Value.dropDeadHidden : Value → Value
  | .lit q lv => .lit q lv
  | .fnPtr f τs τ_fn τ_fn_0 => .fnPtr f τs τ_fn τ_fn_0
  | .resLoan res ℓ a₀ α p c vis b₀ β f ts => .resLoan res ℓ a₀ α p c.dropDeadHidden vis b₀ β f ts
  | .resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f => .resBorrow res_b ℓ a₀ α p ts b₀ β f₀ f
  | .activatedResLoan α p c β f v => .activatedResLoan α p c β f v.dropDeadHidden
  | .activatedResBorrow α p β f v => .activatedResBorrow α p β f v.dropDeadHidden
  | .cyclicResLoan vis ℓ Α_c b₀ β f ts c => .cyclicResLoan vis ℓ Α_c b₀ β f ts c
  | .cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts => .cyclicResBorrow ℓ Α_c b₀ β f₀ f p ts
  | .var name v => .var name v
  | .tuple vs => .tuple (Values.dropDeadHidden vs)
  | .mutLoan vis ℓ α₀ α τ_f τs => .mutLoan vis ℓ α₀ α τ_f τs
  | .mutBorrow ℓ α₀ α τ_p_0 τ_p c => .mutBorrow ℓ α₀ α τ_p_0 τ_p c.dropDeadHidden
  | .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c => .deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c
  | .cyclicMutLoan vis ℓ Α_c α τ_f τs => .cyclicMutLoan vis ℓ Α_c α τ_f τs
  | .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c => .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c
  | .virtualMutLoan α₀ α v τ_f τs =>
      .virtualMutLoan α₀ α v.dropDeadHidden τ_f τs
  | .fakeMutLoan α v => .fakeMutLoan α v.dropDeadHidden
  | .shrLoan false _ none v => v.dropDeadHidden
  | .shrLoan false ℓ (some a) v => .shrLoan false ℓ (some a) v.dropDeadHidden
  | .shrLoan true ℓ α v => .shrLoan true ℓ α v.dropDeadHidden
  | .shrBorrow ℓ α₀ τ₀ α τ => .shrBorrow ℓ α₀ τ₀ α τ
  | .deadShrBorrow α τ₀ τ => .deadShrBorrow α τ₀ τ
  | .box v => .box v.dropDeadHidden
  | .adt T n? cons αs τs vs ηs τ_h_0? => .adt T n? cons αs τs (Values.dropDeadHidden vs) ηs τ_h_0?
  | .bot none τ => .bot none τ
  | .bot (some v) τ => .bot (some v.dropDeadHidden) τ
  | .ifThenElse s b v τ_i_0 τ => .ifThenElse s b v.dropDeadHidden τ_i_0 τ

noncomputable def Values.dropDeadHidden : List Value → List Value
  | [] => []
  | v :: vs => v.dropDeadHidden :: Values.dropDeadHidden vs
end

/-- The pointwise environment-level drop: frames are left where they are. -/
noncomputable def Env.dropDeadHidden (Ω : Env) : Env :=
  ⟨Ω.elems.map fun e =>
    match e with
    | .binding b v => .binding b v.dropDeadHidden
    | .frame => .frame⟩

@[simp] theorem Env.frames_dropDeadHidden (Ω : Env) :
    Ω.dropDeadHidden.frames = Ω.frames :=
  Env.frames_map _ (fun _ _ => ⟨_, _, rfl⟩) rfl Ω

@[simp] theorem Env.bindings_dropDeadHidden (Ω : Env) :
    Ω.dropDeadHidden.bindings =
      Ω.bindings.map (fun p => (p.1, p.2.dropDeadHidden)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => simpa [Env.dropDeadHidden] using ih
          | binding b v => simpa [Env.dropDeadHidden] using ih

@[simp] theorem Env.outFrames_bindings_dropDeadHidden (Ω : Env) :
    Ω.dropDeadHidden.outFrames.bindings =
      Ω.outFrames.bindings.map (fun p => (p.1, p.2.dropDeadHidden)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame =>
              simpa [Env.dropDeadHidden, Env.outFrames] using
                Env.bindings_dropDeadHidden ⟨rest⟩
          | binding b v => exact ih

@[simp] theorem Env.curFrame_bindings_dropDeadHidden (Ω : Env) :
    Ω.dropDeadHidden.curFrame.bindings =
      Ω.curFrame.bindings.map (fun p => (p.1, p.2.dropDeadHidden)) := by
  cases Ω with
  | mk elems =>
      induction elems with
      | nil => rfl
      | cons e rest ih =>
          cases e with
          | frame => rfl
          | binding b v => simpa [Env.dropDeadHidden] using ih

@[simp] theorem Values.dropDeadHidden_length {vs : List Value} :
    (Values.dropDeadHidden vs).length = vs.length := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      simp only [Values.dropDeadHidden, List.length_cons, ih]

theorem Values.dropDeadHidden_getElem {vs : List Value} {i : Nat}
    (hi : i < vs.length) :
    (Values.dropDeadHidden vs)[i]'(by simpa using hi) =
      vs[i].dropDeadHidden := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simp only [Values.dropDeadHidden, List.getElem_cons_succ]
          exact ih (by simpa using hi)

theorem Values.dropDeadHidden_getElem? {vs : List Value} {i : Nat}
    {v : Value} (hget : vs[i]? = some v) :
    (Values.dropDeadHidden vs)[i]? = some v.dropDeadHidden := by
  induction vs generalizing i with
  | nil => simp at hget
  | cons w vs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst hget
          rfl
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simpa only [Values.dropDeadHidden, List.getElem?_cons_succ]
            using ih hget

theorem Values.dropDeadHidden_eq_map {vs : List Value} :
    Values.dropDeadHidden vs = vs.map Value.dropDeadHidden := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Values.dropDeadHidden, List.map_cons, ih]

/-! ### The hidden lists are unchanged -/

/-- `η` belongs to the hidden list of an ADT read somewhere in `v`. -/
private def HasHid (v : Value) (η : Lifetime) : Prop :=
  ∃ (Pi : PathElems) (T : String) (n : Nat) (cons : Bool)
    (αs? : Option (List (Option Lifetime))) (τs : List BC.Value) (υs : List Value)
    (ηs : List Lifetime) (τ_h_0? : Option BC.Value),
    Read v Pi (.adt T n cons αs? τs υs ηs τ_h_0?) ∧ η ∈ ηs

/-- The hidden list of `v` itself (empty unless `v` is an ADT). -/
private def rootHid : Value → List Lifetime
  | .adt _ _ _ _ _ _ ηs _ => ηs
  | _ => []

private theorem hasHid_iff {v : Value} {η : Lifetime} :
    HasHid v η ↔ η ∈ rootHid v ∨ ∃ e c, v.childAt e = some c ∧ HasHid c η := by
  constructor
  · rintro ⟨Pi, T, n, c, a, t, u, ηs, p, hr, hη⟩
    cases Pi with
    | nil =>
        have he := Read.det hr (.base rfl rfl)
        subst he
        exact Or.inl hη
    | cons e P =>
        obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
        exact Or.inr ⟨e, c', hc', P, T, n, c, a, t, u, ηs, p, hr', hη⟩
  · rintro (h | ⟨e, c', hc', P, T, n, c, a, t, u, ηs, p, hr', hη⟩)
    · match v, h with
      | .adt T n c a t u ηs p, h => exact ⟨[], T, n, c, a, t, u, ηs, p, .base rfl rfl, h⟩
    · exact ⟨e :: P, T, n, c, a, t, u, ηs, p, Read.cons_iff.mpr ⟨c', hc', hr'⟩, hη⟩

private theorem rootHid_dropDeadHidden :
    ∀ (v : Value), (∀ ℓ w, v ≠ .shrLoan false ℓ none w) →
      rootHid v.dropDeadHidden = rootHid v
  | .shrLoan false ℓ none w, h => absurd rfl (h ℓ w)
  | .shrLoan false _ (some _) _, _ => rfl
  | .shrLoan true _ _ _, _ => rfl
  | .adt .., _ => rfl
  | .bot none _, _ => rfl
  | .bot (some _) _, _ => rfl
  | .lit .., _ | .fnPtr .., _ | .resLoan .., _ | .resBorrow .., _
  | .activatedResLoan .., _ | .activatedResBorrow .., _ | .cyclicResLoan .., _
  | .cyclicResBorrow .., _ | .var .., _ | .tuple .., _ | .mutLoan .., _ | .mutBorrow .., _
  | .deadMutBorrow .., _ | .cyclicMutLoan .., _ | .cyclicMutBorrow .., _
  | .virtualMutLoan .., _ | .fakeMutLoan .., _ | .shrBorrow .., _ | .deadShrBorrow .., _
  | .box .., _ | .ifThenElse .., _ => rfl

/-- Away from an erased loan, the drop either leaves a node alone or drops its
    children. -/
private theorem childAt_dropDeadHidden :
    ∀ (v : Value), (∀ ℓ w, v ≠ .shrLoan false ℓ none w) →
      v.dropDeadHidden = v ∨
        ∀ e, v.dropDeadHidden.childAt e = (v.childAt e).map Value.dropDeadHidden
  | .shrLoan false ℓ none w, h => absurd rfl (h ℓ w)
  | .shrLoan false _ (some _) _, _ => Or.inr fun e => match e with
      | .loan => rfl | .var | .deref | .cycle | .bot | .field _ | .ifThenElse => rfl
  | .shrLoan true _ _ _, _ => Or.inr fun e => match e with
      | .loan => rfl | .var | .deref | .cycle | .bot | .field _ | .ifThenElse => rfl
  | .adt _ _ _ _ _ vs _ _, _ => Or.inr fun e => match e with
      | .field f => by
          simp only [Value.dropDeadHidden, Value.childAt, Values.dropDeadHidden_eq_map,
            List.getElem?_map]
      | .var | .deref | .cycle | .bot | .loan | .ifThenElse => rfl
  | .tuple vs, _ => Or.inr fun e => match e with
      | .field f => by
          simp only [Value.dropDeadHidden, Value.childAt, Values.dropDeadHidden_eq_map,
            List.getElem?_map]
      | .var | .deref | .cycle | .bot | .loan | .ifThenElse => rfl
  | .bot none _, _ => Or.inl rfl
  | .bot (some _) _, _ => Or.inr fun e => match e with
      | .bot => rfl | .var | .deref | .cycle | .loan | .field _ | .ifThenElse => rfl
  | .resLoan .., _ | .activatedResLoan .., _ | .activatedResBorrow .., _
  | .virtualMutLoan .., _ | .fakeMutLoan .., _ => Or.inr fun e => match e with
      | .loan => rfl | .var | .deref | .cycle | .bot | .field _ | .ifThenElse => rfl
  | .mutBorrow .., _ | .box .., _ => Or.inr fun e => match e with
      | .deref => rfl | .var | .loan | .cycle | .bot | .field _ | .ifThenElse => rfl
  | .ifThenElse .., _ => Or.inr fun e => match e with
      | .ifThenElse => rfl | .var | .deref | .cycle | .bot | .field _ | .loan => rfl
  | .lit .., _ | .fnPtr .., _ | .resBorrow .., _ | .cyclicResLoan .., _
  | .cyclicResBorrow .., _ | .var .., _ | .mutLoan .., _ | .deadMutBorrow .., _
  | .cyclicMutLoan .., _ | .cyclicMutBorrow .., _ | .shrBorrow .., _
  | .deadShrBorrow .., _ => Or.inl rfl

private theorem hasHid_dropDeadHidden (η : Lifetime) :
    ∀ (v : Value), HasHid v.dropDeadHidden η ↔ HasHid v η := by
  intro v
  induction v using (measure (fun v : Value => sizeOf v)).wf.induction with
  | h v ih =>
      by_cases hsl : ∃ ℓ w, v = .shrLoan false ℓ none w
      · obtain ⟨ℓ, w, rfl⟩ := hsl
        have hw : sizeOf w < sizeOf (Value.shrLoan false ℓ none w) := by
          simp only [Value.shrLoan.sizeOf_spec]
          omega
        rw [show (Value.shrLoan false ℓ none w).dropDeadHidden = w.dropDeadHidden from rfl,
          ih w hw, hasHid_iff (v := .shrLoan false ℓ none w)]
        constructor
        · intro h
          exact Or.inr ⟨.loan, w, rfl, h⟩
        · rintro (h | ⟨e, c, hc, h⟩)
          · simp [rootHid] at h
          · cases e with
            | loan =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                exact h
            | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
      · have hne : ∀ ℓ w, v ≠ .shrLoan false ℓ none w := fun ℓ w he => hsl ⟨ℓ, w, he⟩
        rcases childAt_dropDeadHidden v hne with heq | hch
        · rw [heq]
        · rw [hasHid_iff, hasHid_iff (v := v), rootHid_dropDeadHidden v hne]
          refine or_congr Iff.rfl ⟨?_, ?_⟩
          · rintro ⟨e, c, hc, h⟩
            rw [hch e] at hc
            obtain ⟨c', hc', rfl⟩ := Option.map_eq_some_iff.mp hc
            exact ⟨e, c', hc', (ih c' (Value.sizeOf_childAt hc')).mp h⟩
          · rintro ⟨e, c, hc, h⟩
            refine ⟨e, c.dropDeadHidden, ?_, (ih c (Value.sizeOf_childAt hc)).mpr h⟩
            rw [hch e, hc]
            rfl

theorem Value.hiddenLists_dropDeadHidden (v : Value) :
    v.dropDeadHidden.hiddenLists = v.hiddenLists :=
  Value.hiddenLists_congr (hasHid_dropDeadHidden · v)

/-! ### The BC image is unchanged -/

mutual
/-- **The drop leaves the BC view alone.** Every erased node is a *hidden*
    shared loan, which `toBC`'s hidden-SL case erases anyway, and every other
    clause is a congruence for `Value.toBC`. -/
theorem Value.toBC_dropDeadHidden :
    ∀ v : Value, v.dropDeadHidden.toBC = v.toBC
  | .lit .. => rfl
  | .fnPtr .. => rfl
  | .resLoan res _ _ _ _ c vis _ _ _ _ => by
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.dropDeadHidden, Value.toBC]
          | true => simp only [Value.dropDeadHidden, Value.toBC]
      | true => simp only [Value.dropDeadHidden, Value.toBC, Value.toBC_dropDeadHidden c]
  | .resBorrow .. => rfl
  | .activatedResLoan .. | .activatedResBorrow .. => by simp only [Value.dropDeadHidden, Value.toBC]
  | .cyclicResLoan vis .. => by
      cases vis with
      | false | true => simp only [Value.dropDeadHidden, Value.toBC]
  | .cyclicResBorrow .. => rfl
  | .var _ _ => rfl
  | .tuple vs => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Values.dropDeadHidden_eq_map, List.map_map]
      exact congrArg BC.Value.tuple (Values.toBC_dropDeadHidden vs)
  | .mutLoan _ _ _ _ _ _ => rfl
  | .mutBorrow _ _ _ _ _ c => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Value.toBC_dropDeadHidden c]
  | .deadMutBorrow _ _ _ _ _ => rfl
  | .cyclicMutLoan _ _ _ _ _ _ => rfl
  | .cyclicMutBorrow _ _ _ _ _ _ _ _ => rfl
  | .virtualMutLoan _ _ _ _ _ => by
      simp only [Value.dropDeadHidden, Value.toBC]
  | .fakeMutLoan _ v => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Value.toBC_dropDeadHidden v]
  | .shrLoan false _ none v => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Value.toBC_dropDeadHidden v]
  | .shrLoan false _ (some _) v => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Value.toBC_dropDeadHidden v]
  | .shrLoan true _ _ v => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Value.toBC_dropDeadHidden v]
  | .shrBorrow _ _ _ _ _ => rfl
  | .deadShrBorrow _ _ _ => rfl
  | .box v => by
      simp only [Value.dropDeadHidden, Value.toBC,
        Value.toBC_dropDeadHidden v]
  | .adt T n cons αs τs vs _ _ => by
      cases cons with
      | false =>
          cases αs with
          | none => simp only [Value.dropDeadHidden, Value.toBC]
          | some lfts => simp only [Value.dropDeadHidden, Value.toBC]
      | true =>
          simp only [Value.dropDeadHidden, Value.toBC,
            Values.dropDeadHidden_eq_map, List.map_map]
          exact congrArg (BC.Value.cons T n τs)
            (Values.toBC_dropDeadHidden vs)
  | .bot none _ => rfl
  | .bot (some _) _ => by
      simp only [Value.dropDeadHidden, Value.toBC]
  | .ifThenElse s b v τ_i_0 τ => by
      simp only [Value.dropDeadHidden, Value.toBC, Value.toBC_dropDeadHidden v]

theorem Values.toBC_dropDeadHidden :
    ∀ vs : List Value,
      vs.map (fun v => v.dropDeadHidden.toBC) = vs.map Value.toBC
  | [] => rfl
  | v :: vs => by
      simp only [List.map_cons, Value.toBC_dropDeadHidden v,
        Values.toBC_dropDeadHidden vs]
end

theorem Env.toBC_dropDeadHidden (Ω : Env) :
    Ω.dropDeadHidden.toBC = Ω.toBC := by
  unfold Env.toBC bindingsToBC
  rw [Env.curFrame_bindings_dropDeadHidden]
  refine congrArg BC.Env.mk ?_
  simp only [List.filterMap_map]
  refine List.filterMap_congr ?_
  intro p _
  cases hb : p.1 with
  | anon => simp [hb]
  | named x => simp [hb, Value.toBC_dropDeadHidden p.2]

/-- Dropping hidden empty-lifetime loans preserves the total functional image. -/
theorem ToBC.dropDeadHidden {v : Value} {τ : BC.Value} (h : v.toBC = τ) :
    v.dropDeadHidden.toBC = τ :=
  (Value.toBC_dropDeadHidden v).trans h

/-! ### Typing and compatibility transport -/

theorem CompatType.dropDeadHidden {v : Value} {τ : BC.Value}
    (h : CompatType D v τ) : CompatType D v.dropDeadHidden τ := by
  simpa only [CompatType, Value.toBC_dropDeadHidden] using h

theorem HasType.dropDeadHidden {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {v : Value} {τ : BC.Value} (h : HasType D Δ Γ Α v τ) :
    HasType D Δ Γ Α v.dropDeadHidden τ := by
  simpa only [HasType, Value.toBC_dropDeadHidden] using h

/-! ### Lifetime validity -/

mutual
theorem Value.AllValidLifetimes.dropDeadHidden {Γ : BC.LftCtx} :
    ∀ {v : Value}, v.AllValidLifetimes Γ →
      v.dropDeadHidden.AllValidLifetimes Γ
  | .lit .., h => h
  | .fnPtr .., h => h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Value.AllValidLifetimes.dropDeadHidden (v := c) h.2.2.2.2.1, h.2.2.2.2.2⟩
  | .resBorrow .., h | .cyclicResBorrow .., h => h
  | .activatedResLoan _ _ _ _ _ c, h | .activatedResBorrow _ _ _ _ c, h =>
      ⟨h.1, h.2.1, Value.AllValidLifetimes.dropDeadHidden (v := c) h.2.2.1, h.2.2.2⟩
  | .cyclicResLoan .., h => h
  | .var _ _, h => h
  | .tuple vs, h =>
      Values.AllValidLifetimes.dropDeadHidden (Γ := Γ) (vs := vs) h
  | .mutLoan _ _ _ _ _ _, h => h
  | .mutBorrow _ _ _ _ _ c, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Value.AllValidLifetimes.dropDeadHidden (v := c) h.2.2.2.2⟩
  | .deadMutBorrow _ _ _ _ _, h => h
  | .cyclicMutLoan _ _ _ _ _ _, h => h
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, h => h
  | .virtualMutLoan _ _ w _ _, h =>
      ⟨h.1, h.2.1,
        Value.AllValidLifetimes.dropDeadHidden (v := w) h.2.2.1,
        h.2.2.2.1, h.2.2.2.2⟩
  | .fakeMutLoan _ w, h =>
      ⟨h.1, Value.AllValidLifetimes.dropDeadHidden (v := w) h.2⟩
  | .shrLoan false _ none w, h =>
      Value.AllValidLifetimes.dropDeadHidden (v := w) h.2
  | .shrLoan false _ (some _) w, h =>
      ⟨h.1, Value.AllValidLifetimes.dropDeadHidden (v := w) h.2⟩
  | .shrLoan true _ _ w, h =>
      ⟨h.1, Value.AllValidLifetimes.dropDeadHidden (v := w) h.2⟩
  | .shrBorrow _ _ _ _ _, h => h
  | .deadShrBorrow _ _ _, h => h
  | .box w, h => Value.AllValidLifetimes.dropDeadHidden (v := w) h
  | .adt _ _ _ αs _ vs _ _, h => by
      cases αs with
      | none => exact ⟨Values.AllValidLifetimes.dropDeadHidden (Γ := Γ) (vs := vs) h.1, h.2⟩
      | some lfts =>
          exact ⟨h.1, h.2.1,
            Values.AllValidLifetimes.dropDeadHidden (Γ := Γ) (vs := vs) h.2.2.1, h.2.2.2⟩
  | .bot none _, h => h
  | .bot (some w) _, h =>
      Value.AllValidLifetimes.dropDeadHidden (v := w) h
  | .ifThenElse s b v τ_i_0 τ, h =>
      ⟨Value.AllValidLifetimes.dropDeadHidden (v := v) h.1, h.2⟩

theorem Values.AllValidLifetimes.dropDeadHidden {Γ : BC.LftCtx} :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs →
      Values.AllValidLifetimes Γ (Values.dropDeadHidden vs)
  | [], h => h
  | v :: vs, h =>
      ⟨Value.AllValidLifetimes.dropDeadHidden (v := v) h.1,
        Values.AllValidLifetimes.dropDeadHidden (vs := vs) h.2⟩
end

mutual
/-- The drop keeps the lifetimes of the erased view valid: it only removes
    hidden loans, whose lifetimes the erasure ignores anyway. -/
theorem Value.AllValidLifetimes.erase_dropDeadHidden {Γ : BC.LftCtx} :
    ∀ {v : Value}, v.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γ →
      v.dropDeadHidden.eraseHiddenLoanLifetimes.eraseCyclicSets.AllValidLifetimes Γ
  | .lit .., h => h
  | .fnPtr .., h => h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Value.AllValidLifetimes.erase_dropDeadHidden (v := c) h.2.2.2.2.1, h.2.2.2.2.2⟩
  | .resBorrow .., h | .cyclicResBorrow .., h => h
  | .activatedResLoan _ _ _ _ _ c, h | .activatedResBorrow _ _ _ _ c, h =>
      ⟨h.1, h.2.1, Value.AllValidLifetimes.erase_dropDeadHidden (v := c) h.2.2.1, h.2.2.2⟩
  | .cyclicResLoan .., h => h
  | .var _ _, h => h
  | .tuple vs, h =>
      Values.AllValidLifetimes.erase_dropDeadHidden (Γ := Γ) (vs := vs) h
  | .mutLoan _ _ _ _ _ _, h => h
  | .mutBorrow _ _ _ _ _ c, h =>
      ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1,
        Value.AllValidLifetimes.erase_dropDeadHidden (v := c) h.2.2.2.2⟩
  | .deadMutBorrow _ _ _ _ _, h => h
  | .cyclicMutLoan _ _ _ _ _ _, h => h
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, h => h
  | .virtualMutLoan _ _ w _ _, h =>
      ⟨h.1, h.2.1,
        Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h.2.2.1,
        h.2.2.2.1, h.2.2.2.2⟩
  | .fakeMutLoan _ w, h =>
      ⟨h.1, Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h.2⟩
  | .shrLoan false _ none w, h =>
      Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h.2
  | .shrLoan false _ (some _) w, h =>
      ⟨h.1, Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h.2⟩
  | .shrLoan true _ _ w, h =>
      ⟨h.1, Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h.2⟩
  | .shrBorrow _ _ _ _ _, h => h
  | .deadShrBorrow _ _ _, h => h
  | .box w, h => Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h
  | .adt _ _ _ αs _ vs _ _, h => by
      cases αs with
      | none => exact ⟨Values.AllValidLifetimes.erase_dropDeadHidden (Γ := Γ) (vs := vs) h.1, h.2⟩
      | some lfts =>
          exact ⟨h.1, h.2.1,
            Values.AllValidLifetimes.erase_dropDeadHidden (Γ := Γ) (vs := vs) h.2.2.1, h.2.2.2⟩
  | .bot none _, h => h
  | .bot (some w) _, h =>
      Value.AllValidLifetimes.erase_dropDeadHidden (v := w) h
  | .ifThenElse s b v τ_i_0 τ, h =>
      ⟨Value.AllValidLifetimes.erase_dropDeadHidden (v := v) h.1, h.2⟩

theorem Values.AllValidLifetimes.erase_dropDeadHidden {Γ : BC.LftCtx} :
    ∀ {vs : List Value},
      Values.AllValidLifetimes Γ
        (Values.eraseCyclicSets (Values.eraseHiddenLoanLifetimes vs)) →
      Values.AllValidLifetimes Γ
        (Values.eraseCyclicSets (Values.eraseHiddenLoanLifetimes (Values.dropDeadHidden vs)))
  | [], h => h
  | v :: vs, h =>
      ⟨Value.AllValidLifetimes.erase_dropDeadHidden (v := v) h.1,
        Values.AllValidLifetimes.erase_dropDeadHidden (vs := vs) h.2⟩
end

theorem Env.AllValidLifetimes.dropDeadHidden {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.AllValidLifetimes Γ Ω) :
    Env.AllValidLifetimes Γ Ω.dropDeadHidden := by
  intro p hp
  simp only [Env.bindings_dropDeadHidden, List.mem_map] at hp
  obtain ⟨q, hq, rfl⟩ := hp
  exact Value.AllValidLifetimes.dropDeadHidden (h q hq)

/-! ### Forgettability -/

mutual
/-- **Forgettability survives the drop.** Every clause is a congruence except
    `Forgettable-SharedLoan`, which puts no side condition on a *hidden* loan, so
    forgetting the erased node is exactly forgetting its content.

    `Forgettable` sits in a mutual block with `Subtype`, so `induction` is not
    available: the transport descends the *value* and inverts the derivation at
    each node. -/
theorem Forgettable.dropDeadHidden {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (v : Value) {Α : BC.LftSet} {inside : Bool},
      Forgettable D Δ Γ Α inside v →
      Forgettable D Δ Γ Α inside v.dropDeadHidden
  | .lit .., _, _, h => h
  | .fnPtr .., _, _, h => h
  | .resBorrow .., _, _, h | .cyclicResBorrow .., _, _, h => h
  | .resLoan _ _ _ _ _ c _ _ _ _ _, Α, inside, h => by
      cases h with
      | resLoan hv hnl hHl hpre ht hc hf =>
          cases hv
          exact .resLoan rfl (by rw [Value.NotInHiddenLists, Value.hiddenLists_dropDeadHidden]; exact hnl)
            (by rw [Value.hiddenLists_dropDeadHidden]; exact hHl)
            (by simpa only [Value.toBC_dropDeadHidden] using hpre) ht
            (Forgettable.dropDeadHidden c hc) hf
      | _ => simp only [reduceCtorEq] at *
  | .activatedResLoan _ _ _ _ _ c, Α, inside, h => by
      cases h with
      | activatedResLoan hv hf hc =>
          cases hv
          exact .activatedResLoan rfl hf (Forgettable.dropDeadHidden c hc)
      | _ => simp only [reduceCtorEq] at *
  | .activatedResBorrow _ _ _ _ c, Α, inside, h => by
      cases h with
      | activatedResBorrow hv hf hc =>
          cases hv
          exact .activatedResBorrow rfl hf (Forgettable.dropDeadHidden c hc)
      | _ => simp only [reduceCtorEq] at *
  | .cyclicResLoan .., Α, inside, h => by
      cases h with
      | cyclicResLoan hv hf => cases hv; exact .cyclicResLoan rfl hf
      | _ => simp only [reduceCtorEq] at *
  | .var _ _, _, _, h => h
  | .mutLoan _ _ _ _ _ _, _, _, h => h
  | .deadMutBorrow _ _ _ _ _, _, _, h => h
  | .cyclicMutLoan _ _ _ _ _ _, _, _, h => h
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, _, _, h => h
  | .shrBorrow _ _ _ _ _, _, _, _ => .shrBorrow rfl
  | .deadShrBorrow _ _ _, _, _, _ => .deadShrBorrow rfl
  | .bot none _, _, _, h => h
  | .bot (some _) _, _, _, _ => .bot rfl
  | .tuple vs, Α, inside, h => by
      cases h with
      | tuple hv hall =>
          cases hv
          exact .tuple (vs := Values.dropDeadHidden vs) rfl
            (Forgettables.dropDeadHidden vs hall)
      | _ => simp only [reduceCtorEq] at *
  | .mutBorrow _ _ _ _ _ c, Α, inside, h => by
      cases h with
      | mutBorrow hv hnl hHl hpre hsub hinner =>
          cases hv
          exact .mutBorrow rfl (by rw [Value.NotInHiddenLists, Value.hiddenLists_dropDeadHidden]; exact hnl)
            (by rw [Value.hiddenLists_dropDeadHidden]; exact hHl)
            (by simpa only [Value.toBC_dropDeadHidden] using hpre) hsub
            (Forgettable.dropDeadHidden c hinner)
      | _ => simp only [reduceCtorEq] at *
  | .virtualMutLoan _ _ w _ _, Α, inside, h => by
      cases h with
      | virtualMutLoan hv hbc hinner =>
          cases hv
          exact .virtualMutLoan rfl hbc (Forgettable.dropDeadHidden w hinner)
      | _ => simp only [reduceCtorEq] at *
  | .fakeMutLoan _ w, Α, inside, h => by
      cases h with
      | fakeMutLoan hv hguard hinner =>
          cases hv
          exact .fakeMutLoan rfl hguard (Forgettable.dropDeadHidden w hinner)
      | _ => simp only [reduceCtorEq] at *
  | .shrLoan false _ none w, Α, inside, h => by
      cases h with
      | shrLoan hv hguard hinner =>
          cases hv
          simpa only [Value.dropDeadHidden]
            using Forgettable.dropDeadHidden w (hinner.of_shrLoan_alpha (fun h => nomatch h))
      | _ => simp only [reduceCtorEq] at *
  | .shrLoan false _ (some _) w, Α, inside, h => by
      cases h with
      | shrLoan hv hguard hinner =>
          cases hv
          exact .shrLoan rfl hguard (Forgettable.dropDeadHidden w hinner)
      | _ => simp only [reduceCtorEq] at *
  | .shrLoan true _ _ w, Α, inside, h => by
      cases h with
      | shrLoan hv hguard hinner =>
          cases hv
          exact .shrLoan rfl hguard (Forgettable.dropDeadHidden w hinner)
      | _ => simp only [reduceCtorEq] at *
  | .box w, Α, inside, h => by
      cases h with
      | box hv hinner =>
          cases hv
          exact .box rfl (Forgettable.dropDeadHidden w hinner)
      | _ => simp only [reduceCtorEq] at *
  | .adt _ _ _ _ _ vs _ _, Α, inside, h => by
      cases h with
      | adt hv hd hlenα hlenτ hm hlenvs hcons hall =>
          cases hv
          exact .adt (vs := Values.dropDeadHidden vs) rfl hd hlenα hlenτ hm
            (by simpa using hlenvs) hcons
            (Forgettables.dropDeadHidden vs hall)
      | _ => simp only [reduceCtorEq] at *
  | .ifThenElse s b v τ_i_0 τ, Α, inside, h => by
      cases h with
      | ifThenElse hv hc ht =>
          cases hv
          exact .ifThenElse rfl (Forgettable.dropDeadHidden v hc) ht
      | lit hv | var hv | tuple hv | mutBorrow hv | deadMutBorrow hv | mutLoan hv
      | cyclicMutLoan hv | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv
      | shrLoan hv | shrBorrow hv | deadShrBorrow hv | resLoan hv | resBorrow hv
      | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv | cyclicResBorrow hv
      | box hv | adt hv | bot hv | fnPtr hv => cases hv

/-- The list companion of `Forgettable.dropDeadHidden`. -/
theorem Forgettables.dropDeadHidden {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (vs : List Value) {Α : BC.LftSet} {inside : Bool},
      (∀ i (hi : i < vs.length), Forgettable D Δ Γ Α inside vs[i]) →
      ∀ i (hi : i < (Values.dropDeadHidden vs).length),
        Forgettable D Δ Γ Α inside (Values.dropDeadHidden vs)[i]
  | [], _, _, _, i, hi => absurd hi (by simp [Values.dropDeadHidden])
  | v :: vs, Α, inside, hall, 0, _ =>
      Forgettable.dropDeadHidden v (hall 0 (by simp))
  | v :: vs, Α, inside, hall, (i + 1), hi =>
      Forgettables.dropDeadHidden vs
        (fun j hj => hall (j + 1) (by simpa using hj)) i
        (by simpa using hi)
end

/-! ### Well-formedness: the permissive mode becomes the strict one -/

/-- A function pointer that is permissively well formed, and whose lifetimes are
    valid, is strictly well formed: the conditions (*) of the permissive mode are
    stated for the instantiation whose dead lifetimes are replaced by `∅`, which
    is the instantiation itself when its lifetimes are valid. -/
theorem Value.WellFormed.fnPtr_strict_of_permissive (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {f : String} {τs : List BC.Value}
    {τ_fn τ_fn_0 : BC.Value}
    (hall : (Value.fnPtr f τs τ_fn τ_fn_0).AllValidLifetimes Γ)
    (h : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α true) :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α false :=
  h.fnPtr_toStrict hD hall

mutual
/-- **The drop is exactly the difference between the two well-formedness
    modes.**

    `allowDead` reaches `Value.WellFormed` only through the hidden shared-loan
    clause, whose permissive disjunct is `Γ ⊢ dead(α?)`. `Env.AllValidLifetimes`
    forces every hidden shared loan that the drop *keeps* to carry `some a` with
    `a` live, so that disjunct is unavailable there and the justification is
    already the strict one; every loan for which it is available carries `∅` and
    is erased.

    The five BC-invisible payloads are checked at the permissive mode in either
    mode, so leaving them untouched is exactly right. -/
theorem Value.WellFormed.dropDeadHidden (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    :
    ∀ (v : Value) {Α : BC.LftSet},
      v.AllValidLifetimes Γ →
      v.WellFormed D Δ Γ Α true →
      v.dropDeadHidden.WellFormed D Δ Γ Α false
  | .lit .., _, _, h => h
  | .fnPtr .., _, hall, h => Value.WellFormed.fnPtr_strict_of_permissive hD hall h
  | .resBorrow .., _, _, h => h
  | .cyclicResBorrow .., _, hall, h => ⟨h.1, CyclicCover.of_live h.2.1 hall.2.2.1, h.2.2⟩
  | .resLoan _ _ _ _ _ c _ _ _ _ _, Α, hall, h => by
      refine ⟨h.1, h.2.1, h.2.2.1,
        Value.WellFormed.dropDeadHidden hD c hall.2.2.2.2.1 h.2.2.2.1,
        CompatType.dropDeadHidden h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1,
        ?_, h.2.2.2.2.2.2.2.2⟩
      intro hv
      obtain ⟨hd, ht, hf⟩ := h.2.2.2.2.2.2.2.1 hv
      exact ⟨hd, HasType.dropDeadHidden ht, Forgettable.dropDeadHidden c hf⟩
  | .activatedResLoan _ _ _ _ _ c, Α, hall, h =>
      ⟨h.1, h.2.1, Value.WellFormed.dropDeadHidden hD c hall.2.2.1 h.2.2.1,
        HasType.dropDeadHidden h.2.2.2⟩
  | .activatedResBorrow _ _ _ _ c, Α, hall, h =>
      ⟨h.1, Value.WellFormed.dropDeadHidden hD c hall.2.2.1 h.2.1, HasType.dropDeadHidden h.2.2⟩
  | .cyclicResLoan .., _, _, h => h
  | .var _ _, _, _, h => h
  | .mutLoan _ _ _ _ _ _, _, _, h => h
  | .deadMutBorrow _ _ _ _ _, _, _, h => h
  | .cyclicMutLoan _ _ _ _ _ _, _, hall, h => ⟨h.1, CyclicCover.of_live h.2.1 hall.2.1, h.2.2⟩
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, _, _, h => h
  | .shrBorrow _ _ _ _ _, _, _, h => h
  | .deadShrBorrow _ _ _, _, _, h => h
  | .bot none _, _, _, h => h
  | .tuple vs, Α, hall, h =>
      Values.WellFormed.dropDeadHidden hD vs hall h
  | .mutBorrow _ _ _ _ _ c, Α, hall, h =>
      ⟨h.1, CompatType.dropDeadHidden h.2.1, h.2.2.1,
        Value.WellFormed.dropDeadHidden hD c hall.2.2.2.2 h.2.2.2.1,
        h.2.2.2.2⟩
  | .virtualMutLoan _ _ w _ _, Α, hall, h =>
      ⟨Value.WellFormed.dropDeadHidden hD w hall.2.2.1 h.1,
        h.2.1, HasType.dropDeadHidden h.2.2.1, h.2.2.2.1,
        Forgettable.dropDeadHidden w h.2.2.2.2.1, h.2.2.2.2.2⟩
  | .fakeMutLoan _ w, Α, hall, h =>
      Value.WellFormed.dropDeadHidden hD w hall.2 h
  | .box w, Α, hall, h =>
      Value.WellFormed.dropDeadHidden hD w hall h
  | .bot (some w) _, Α, hall, h =>
      ⟨Forgettable.dropDeadHidden w h.1, CompatType.dropDeadHidden h.2.1,
        Value.WellFormed.dropDeadHidden hD w hall h.2.2.1, h.2.2.2⟩
  | .shrLoan false _ none w, Α, hall, h =>
      Value.WellFormed.dropDeadHidden hD w hall.2 h.2
  | .shrLoan false _ (some a) w, Α, hall, h => by
      refine ⟨fun _ => ?_,
        Value.WellFormed.dropDeadHidden hD w hall.2 h.2⟩
      rcases h.1 rfl with ⟨_, hdead⟩ | hjust
      · exact absurd hall.1 hdead.not_live
      · exact Or.inr hjust
  | .shrLoan true _ _ w, Α, hall, h =>
      ⟨by simp, Value.WellFormed.dropDeadHidden hD w hall.2 h.2⟩
  | .adt _ _ _ αs _ vs _ _, _Α, hall, h => by
      obtain ⟨hvs, hwfa, T_d, hd, hshape, hn, hτ, hα, hηs, hfold, hlenf, hcompat, htype,
        hpin, hpinNone⟩ := h
      have hfieldsLive : Values.AllValidLifetimes Γ vs := by
        cases αs with
        | none => exact hall.1
        | some lfts => exact hall.2.2.1
      refine ⟨Values.WellFormed.dropDeadHidden hD vs hfieldsLive hvs, hwfa, T_d, hd, hshape, hn,
        hτ, hα, hηs, hfold, by simpa using hlenf, ?_, ?_, hpin, hpinNone⟩
      · dsimp only
        intro k hk hk'
        have hk₀ : k < vs.length := by simpa using hk
        rw [Values.dropDeadHidden_getElem hk₀]
        exact CompatType.dropDeadHidden (hcompat k hk₀ hk')
      · intro αs' hαs
        dsimp only
        intro k hk hk'
        have hk₀ : k < vs.length := by simpa using hk
        rw [Values.dropDeadHidden_getElem hk₀]
        exact HasType.dropDeadHidden (htype αs' hαs k hk₀ hk')
  | .ifThenElse s b v τ_i_0 τ, Α, hall, h =>
      ⟨Value.WellFormed.dropDeadHidden hD v hall.1 h.1, h.2.1, CompatType.dropDeadHidden h.2.2.1,
        h.2.2.2⟩

/-- The list companion of `Value.WellFormed.dropDeadHidden`. -/
theorem Values.WellFormed.dropDeadHidden (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} :
    ∀ (vs : List Value) {Α : BC.LftSet},
      Values.AllValidLifetimes Γ vs →
      Values.WellFormed D Δ Γ Α vs true →
      Values.WellFormed D Δ Γ Α (Values.dropDeadHidden vs) false
  | [], _, _, _ => trivial
  | v :: vs, _, hall, h =>
      ⟨Value.WellFormed.dropDeadHidden hD v hall.1 h.1,
        Values.WellFormed.dropDeadHidden hD vs hall.2 h.2⟩
end

/-! ### The subtyping derivation -/

mutual
/-- The one-step subtype certificate. Each erased node is discharged by
    `Subtype-SharedLoan-Dead-Left` at `Lft-Empty-Dead`; every other node is the
    congruence rule for its own shape, and the five BC-invisible payloads are
    reached by `Subtype-Refl`.

    The guard of `Subtype-SharedLoan` — `vis' = false → dead(β?) ∨ ∃ γ ∈ Α,
    β? ≤ γ` — is the permissive well-formedness clause with its liveness
    requirement forgotten. -/
theorem Subtype.dropDeadHidden (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (v : Value) {Α : BC.LftSet} {Λ : Finset LoanId},
      v.WellFormed D Δ Γ Α true →
      Subtype D Δ Γ Α Λ v v.dropDeadHidden
  | .lit .., _, _, _ => .refl rfl
  | .fnPtr .., _, _, _ => .refl rfl
  | .resBorrow .., _, _, _ | .cyclicResBorrow .., _, _, _ => .refl rfl
  | .resLoan _ _ _ _ _ c _ _ _ _ _, Α, Λ, h =>
      .resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
        (Subtype.dropDeadHidden hD c h.2.2.2.1) ⟨[], by simp⟩ h.2.2.2.2.2.2.1
        (fun hv => (h.2.2.2.2.2.2.2.1 hv).1)
        (fun hv => Forgettable.dropDeadHidden c (h.2.2.2.2.2.2.2.1 hv).2.2)
        (fun hv => HasType.dropDeadHidden (h.2.2.2.2.2.2.2.1 hv).2.1)
        h.2.2.2.2.2.2.2.2.1
  | .activatedResLoan _ _ _ _ _ c, Α, Λ, h =>
      .activatedResLoan rfl rfl (.refl rfl) h.1
        (Subtype.dropDeadHidden hD c h.2.2.1) (HasType.dropDeadHidden h.2.2.2)
  | .activatedResBorrow _ _ _ _ c, Α, Λ, h =>
      .activatedResBorrow rfl rfl (.refl rfl)
        (Subtype.dropDeadHidden hD c h.2.1) (HasType.dropDeadHidden h.2.2)
  | .cyclicResLoan .., _, _, _ => .refl rfl
  | .var _ _, _, _, _ => .refl rfl
  | .mutLoan _ _ _ _ _ _, _, _, _ => .refl rfl
  | .deadMutBorrow _ _ _ _ _, _, _, _ => .refl rfl
  | .cyclicMutLoan _ _ _ _ _ _, _, _, _ => .refl rfl
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, _, _, _ => .refl rfl
  | .shrBorrow _ _ _ _ _, _, _, _ => .refl rfl
  | .deadShrBorrow _ _ _, _, _, _ => .refl rfl
  | .bot none _, _, _, _ => .refl rfl
  | .mutBorrow _ _ _ _ _ c, Α, Λ, h =>
      .mutBorrow rfl rfl (.refl rfl) (.refl rfl)
        (Subtype.dropDeadHidden hD c h.2.2.2.1)
  | .fakeMutLoan _ w, Α, Λ, h =>
      .fakeMutLoan rfl rfl (.refl rfl) (Subtype.dropDeadHidden hD w h)
  | .box w, Α, Λ, h =>
      .box rfl rfl (Subtype.dropDeadHidden hD w h)
  | .shrLoan false _ none w, Α, Λ, h =>
      .shrLoanDeadLeft rfl .empty
        (Subtype.dropDeadHidden hD w ((Value.WellFormed.seal_iff hD).mpr h.2))
  | .shrLoan false _ (some a) w, Α, Λ, h =>
      .shrLoan rfl rfl (.refl rfl)
        (fun _ => ((h.1 rfl).imp And.right
          (fun hj => ⟨hj.choose, hj.choose_spec.1, hj.choose_spec.2.1⟩)))
        (Subtype.dropDeadHidden hD w ((Value.WellFormed.seal_iff hD).mpr h.2))
  | .shrLoan true _ _ w, Α, Λ, h =>
      .shrLoan rfl rfl (.refl rfl) (by simp)
        (Subtype.dropDeadHidden hD w ((Value.WellFormed.seal_iff hD).mpr h.2))
  | .bot (some w) _, Α, Λ, h =>
      .botBotValue rfl rfl (.refl rfl) (Subtype.dropDeadHidden hD w h.2.2.1)
        (Forgettable.dropDeadHidden w h.1)
        (CompatType.dropDeadHidden h.2.1)
  | .virtualMutLoan _ _ w _ _, Α, Λ, h => by
      exact .virtualMutLoan rfl rfl (.refl rfl) (List.prefix_rfl)
        (Subtype.dropDeadHidden hD w h.1) h.2.2.2.1
        (by simpa only [HasType, Value.toBC_dropDeadHidden] using h.2.2.1)
        (Forgettable.of_empty_alpha
          (Forgettable.dropDeadHidden w h.2.2.2.2.1))
  | .tuple vs, Α, Λ, h => by
      refine .tuple (vs' := Values.dropDeadHidden vs) rfl rfl
        (by simp) (fun i hi => ?_)
      rw [Values.dropDeadHidden_getElem hi]
      exact Subtypes.dropDeadHidden hD vs h i hi _
  | .adt T n cons αs τs vs ηs τ_h_0?, Α, Λ, h => by
      obtain ⟨hvs, -, T_d, hd, hshape, hn, -, hα, hηs, hfold, -, -, htype, -, hpinNone⟩ := h
      have hstep : Γ.HiddenStep cons ηs cons ηs := by
        cases cons with
        | true => exact Or.inl ⟨rfl, rfl, Or.inl rfl⟩
        | false => exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))
      refine .adt (vs' := Values.dropDeadHidden vs) rfl rfl hshape hshape hstep
        (fun _ hne => ⟨T_d, hd, hηs.resolve_left hne⟩) rfl (fun _ _ => .refl rfl) ?_
        (fun hc => hpinNone (Or.inl hc)) (fun _ hc => by simp [hc.2]) (by simp)
        (fun k hk => ?_) (fun hcons => ?_)
      · intro lfts lfts' hleft hright
        have he := Option.some.inj (hleft.symm.trans hright)
        subst lfts'
        exact .refl rfl
      · rw [Values.dropDeadHidden_getElem hk]
        exact Subtypes.dropDeadHidden hD vs hvs k hk _
      · subst cons
        cases αs with
        | none => simp at hshape
        | some lfts =>
            have hlenη : ηs.length = (T_d.ctorExists n).length := by
              rcases hηs with hnil | hlen
              · subst hnil
                by_cases hex : T_d.ctorExists n = []
                · simp [hex]
                · exact absurd rfl (hfold ⟨rfl, hex⟩)
              · exact hlen
            refine ⟨T_d, lfts, rfl, hd, hα lfts rfl, hn, hlenη, ?_⟩
            intro τf hτf k hk hk'
            subst hτf
            have hk₀ : k < vs.length := by simpa using hk
            have ht := HasType.dropDeadHidden (htype lfts ⟨rfl, rfl⟩ k hk₀ hk')
            rw [← Values.dropDeadHidden_getElem hk₀] at ht
            exact ht
  | .ifThenElse s b v τ_i_0 τ, Α, Λ, h =>
      .ifThenElse rfl rfl (Subtype.dropDeadHidden hD v h.1) (.refl rfl)

/-- The list companion of `Subtype.dropDeadHidden`. -/
theorem Subtypes.dropDeadHidden (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (vs : List Value) {Α : BC.LftSet},
      Values.WellFormed D Δ Γ Α vs true →
      ∀ (i : Nat) (hi : i < vs.length) (Λ : Finset LoanId),
        Subtype D Δ Γ Α Λ vs[i] vs[i].dropDeadHidden
  | [], _, _, i, hi, _ => absurd hi (by simp)
  | v :: vs, Α, h, 0, _, Λ => Subtype.dropDeadHidden hD v h.1
  | v :: vs, Α, h, (i + 1), hi, Λ =>
      Subtypes.dropDeadHidden hD vs h.2 i (by simpa using hi) Λ
end

/-! ### Reflecting reads back across the drop

The drop deletes `PathElem.loan` steps, so a read into the image has to be
traced back to a read into the source. The correspondence carries an
**unavoidable disjunction**: at the five BC-invisible payloads the drop is the
identity on the *whole* subtree, so the reached value is the source node itself
rather than its image. -/

theorem Values.dropDeadHidden_getElem?_inv {vs : List Value} {i : Nat}
    {u : Value} (hget : (Values.dropDeadHidden vs)[i]? = some u) :
    ∃ w : Value, vs[i]? = some w ∧ u = w.dropDeadHidden := by
  induction vs generalizing i with
  | nil => simp [Values.dropDeadHidden] at hget
  | cons v vs ih =>
      cases i with
      | zero =>
          simp only [Values.dropDeadHidden, List.getElem?_cons_zero,
            Option.some.injEq] at hget
          exact ⟨v, rfl, hget.symm⟩
      | succ i =>
          simp only [Values.dropDeadHidden, List.getElem?_cons_succ] at hget
          obtain ⟨w, hw, hu⟩ := ih hget
          exact ⟨w, by simpa using hw, hu⟩

mutual
/-- Every read into the dropped value comes from a read into the source. -/
theorem Read.dropDeadHidden_reflect :
    ∀ (v : Value) {Q : PathElems} {u : Value},
      Read v.dropDeadHidden Q u →
      ∃ (Q' : PathElems) (u' : Value),
        Read v Q' u' ∧ (u = u'.dropDeadHidden ∨ u = u')
  | .lit .., Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .fnPtr .., Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .resBorrow .., Q, u, h | .cyclicResBorrow .., Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .resLoan _ _ _ _ _ c _ _ _ _ _, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hp hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | resLoan hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hd⟩ := Read.dropDeadHidden_reflect c hi
          exact ⟨.loan :: Q', u', .resLoan rfl rfl hr, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .activatedResLoan _ _ _ _ _ c, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hp hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | activatedResLoan hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hd⟩ := Read.dropDeadHidden_reflect c hi
          exact ⟨.loan :: Q', u', .activatedResLoan rfl rfl hr, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .activatedResBorrow _ _ _ _ c, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hp hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | activatedResBorrow hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hd⟩ := Read.dropDeadHidden_reflect c hi
          exact ⟨.loan :: Q', u', .activatedResBorrow rfl rfl hr, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .cyclicResLoan .., Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .var _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .mutLoan _ _ _ _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .deadMutBorrow _ _ _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .cyclicMutLoan _ _ _ _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .shrBorrow _ _ _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .deadShrBorrow _ _ _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .bot none _, Q, u, h => ⟨Q, u, h, Or.inr rfl⟩
  | .mutBorrow _ _ _ _ _ c, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | derefMutBorrow hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect c hinner
          exact ⟨.deref :: Q', u', .derefMutBorrow rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .virtualMutLoan _ _ w _ _, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | virtualMutLoan hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w hinner
          exact ⟨.loan :: Q', u', .virtualMutLoan rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .fakeMutLoan _ w, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | fakeMutLoan hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w hinner
          exact ⟨.loan :: Q', u', .fakeMutLoan rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .box w, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | derefBox hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w hinner
          exact ⟨.deref :: Q', u', .derefBox rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .bot (some w) _, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | bot hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w hinner
          exact ⟨.bot :: Q', u', .bot rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .shrLoan false _ none w, Q, u, h => by
      obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w h
      exact ⟨.loan :: Q', u', .shrLoan rfl rfl hread, hd⟩
  | .shrLoan false _ (some _) w, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | shrLoan hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w hinner
          exact ⟨.loan :: Q', u', .shrLoan rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .shrLoan true _ _ w, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | shrLoan hv hq hinner =>
          cases hv
          obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect w hinner
          exact ⟨.loan :: Q', u', .shrLoan rfl rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .tuple vs, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | fieldTuple hv hget hq hinner =>
          cases hv
          obtain ⟨w, hw, rfl⟩ := Values.dropDeadHidden_getElem?_inv hget
          obtain ⟨Q', u', hread, hd⟩ :=
            Reads.dropDeadHidden_reflect vs hw hinner
          exact ⟨.field _ :: Q', u', .fieldTuple rfl hw rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .adt _ _ _ _ _ vs _ _, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hq hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | fieldAdt hv hget hq hinner =>
          cases hv
          obtain ⟨w, hw, rfl⟩ := Values.dropDeadHidden_getElem?_inv hget
          obtain ⟨Q', u', hread, hd⟩ :=
            Reads.dropDeadHidden_reflect vs hw hinner
          exact ⟨.field _ :: Q', u', .fieldAdt rfl hw rfl hread, hd⟩
      | _ => simp only [reduceCtorEq] at *
  | .ifThenElse s b v τ_i_0 τ, Q, u, h => by
      simp only [Value.dropDeadHidden] at h
      cases h with
      | base hp hu => exact ⟨[], _, .base rfl rfl, Or.inl hu⟩
      | ifThenElse hv hp hi =>
          cases hv
          obtain ⟨Q', u', hr, hd⟩ := Read.dropDeadHidden_reflect v hi
          exact ⟨.ifThenElse :: Q', u', .ifThenElse rfl rfl hr, hd⟩
      | var hv | derefBox hv | derefMutBorrow hv
      | cyclicMutBorrow hv | virtualMutLoan hv | fakeMutLoan hv | bot hv | shrLoan hv
      | resLoan hv | activatedResLoan hv | activatedResBorrow hv | cyclicResLoan hv
      | fieldTuple hv | fieldAdt hv => cases hv

/-- The list companion of `Read.dropDeadHidden_reflect`. -/
theorem Reads.dropDeadHidden_reflect :
    ∀ (vs : List Value) {i : Nat} {w : Value}, vs[i]? = some w →
      ∀ {Q : PathElems} {u : Value},
        Read w.dropDeadHidden Q u →
        ∃ (Q' : PathElems) (u' : Value),
          Read w Q' u' ∧ (u = u'.dropDeadHidden ∨ u = u')
  | [], i, w, hget, _, _, _ => absurd hget (by simp)
  | v :: vs, 0, w, hget, Q, u, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      exact Read.dropDeadHidden_reflect v h
  | _ :: vs, (i + 1), w, hget, Q, u, h =>
      Reads.dropDeadHidden_reflect vs
        (by simpa using hget) h
end

/-! ### Peeling a dropped stack off a recovered head

The source node whose image is a `MB` / `SB` need not be that node itself: the
drop may have erased a stack of hidden shared loans above it. Those are recovered
by extending the path with `PathElem.loan` steps. -/

theorem Value.dropDeadHidden_eq_mutBorrow :
    ∀ (v : Value) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Value} {c : Value},
      v.dropDeadHidden = .mutBorrow ℓ α₀ α τ_p_0 τ_p c →
      ∃ (Q : PathElems) (c' : Value),
        Read v Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p c')
  | .resLoan .., _, _, _, _, _, _, h | .resBorrow .., _, _, _, _, _, _, h
  | .activatedResLoan .., _, _, _, _, _, _, h | .activatedResBorrow .., _, _, _, _, _, _, h
  | .cyclicResLoan .., _, _, _, _, _, _, h | .cyclicResBorrow .., _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .mutBorrow _ _ _ _ _ c', _, _, _, _, _, _, h => by
      cases h
      exact ⟨[], c', .base rfl rfl⟩
  | .shrLoan false _ none w, _, _, _, _, _, _, h => by
      obtain ⟨Q, c', hread⟩ := Value.dropDeadHidden_eq_mutBorrow w h
      exact ⟨.loan :: Q, c', .shrLoan rfl rfl hread⟩
  | .lit .., _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .fnPtr .., _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .var _ _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .tuple _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .mutLoan _ _ _ _ _ _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .deadMutBorrow _ _ _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .cyclicMutLoan _ _ _ _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .virtualMutLoan _ _ _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .fakeMutLoan _ _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .shrLoan false _ (some _) _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .shrLoan true _ _ _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .shrBorrow _ _ _ _ _, _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .deadShrBorrow _ _ _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .box _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .adt _ _ _ _ _ _ _ _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .bot none _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .bot (some _) _, _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .ifThenElse .., _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h

theorem Value.dropDeadHidden_eq_shrBorrow :
    ∀ (v : Value) {ℓ : LoanId} {α₀ : Lifetime}
      {τ₀ : BC.Value} {α : Option Lifetime} {τ : BC.Value},
      v.dropDeadHidden = .shrBorrow ℓ α₀ τ₀ α τ →
      ∃ Q : PathElems, Read v Q (.shrBorrow ℓ α₀ τ₀ α τ)
  | .resLoan .., _, _, _, _, _, h | .resBorrow .., _, _, _, _, _, h
  | .activatedResLoan .., _, _, _, _, _, h | .activatedResBorrow .., _, _, _, _, _, h
  | .cyclicResLoan .., _, _, _, _, _, h | .cyclicResBorrow .., _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .shrBorrow _ _ _ _ _, _, _, _, _, _, h => by
      cases h
      exact ⟨[], .base rfl rfl⟩
  | .shrLoan false _ none w, _, _, _, _, _, h => by
      obtain ⟨Q, hread⟩ := Value.dropDeadHidden_eq_shrBorrow w h
      exact ⟨.loan :: Q, .shrLoan rfl rfl hread⟩
  | .lit .., _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .fnPtr .., _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .var _ _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .tuple _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .mutLoan _ _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .mutBorrow _ _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .deadMutBorrow _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .cyclicMutLoan _ _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .cyclicMutBorrow _ _ _ _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .virtualMutLoan _ _ _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .fakeMutLoan _ _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .shrLoan false _ (some _) _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .shrLoan true _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .deadShrBorrow _ _ _, _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h
  | .box _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .adt _ _ _ _ _ _ _ _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .bot none _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .bot (some _) _, _, _, _, _, _, h => by simp [Value.dropDeadHidden] at h
  | .ifThenElse .., _, _, _, _, _, h => by
      simp [Value.dropDeadHidden] at h

/-- A mutable borrow found in the image is a mutable borrow of the source, up to
    a stack of erased hidden shared loans. -/
theorem Read.dropDeadHidden_mutBorrow {v : Value} {Q : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value}
    {c : Value} (h : Read v.dropDeadHidden Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p c)) :
    ∃ (Q' : PathElems) (c' : Value),
      Read v Q' (.mutBorrow ℓ α₀ α τ_p_0 τ_p c') := by
  obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect v h
  rcases hd with hd | hd
  · obtain ⟨Qp, c', hpeel⟩ := Value.dropDeadHidden_eq_mutBorrow u' hd.symm
    exact ⟨Q' ++ Qp, c', hread.append hpeel⟩
  · exact ⟨Q', c, by rw [← hd] at hread; exact hread⟩

/-- The same for a shared borrow, which the drop leaves untouched. -/
theorem Read.dropDeadHidden_shrBorrow {v : Value} {Q : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ : BC.Value}
    (h : Read v.dropDeadHidden Q (.shrBorrow ℓ α₀ τ₀ α τ)) :
    ∃ Q' : PathElems, Read v Q' (.shrBorrow ℓ α₀ τ₀ α τ) := by
  obtain ⟨Q', u', hread, hd⟩ := Read.dropDeadHidden_reflect v h
  rcases hd with hd | hd
  · obtain ⟨Qp, hpeel⟩ := Value.dropDeadHidden_eq_shrBorrow u' hd.symm
    exact ⟨Q' ++ Qp, hread.append hpeel⟩
  · exact ⟨Q', by rw [← hd] at hread; exact hread⟩

theorem Value.MutBorrowLinked.dropDeadHidden {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {v : Value} (h : v.MutBorrowLinked D Δ Γ Ω) :
    v.dropDeadHidden.MutBorrowLinked D Δ Γ Ω := by
  intro Q ℓ α_b₀ α_b τ_p_0 τ_p v_c hread
  obtain ⟨Q', c', hsource⟩ := Read.dropDeadHidden_mutBorrow hread
  exact h hsource

theorem Value.SharedBorrowLinked.dropDeadHidden {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {v : Value} (h : v.SharedBorrowLinked D Δ Γ Ω) :
    v.dropDeadHidden.SharedBorrowLinked D Δ Γ Ω := by
  intro Q ℓ α₀ τ₀ α τ hread
  obtain ⟨Q', hsource⟩ := Read.dropDeadHidden_shrBorrow hread
  exact h hsource

/-! ### The environment-level step

The drop is one `Reorg-Subtype`. Every field of `Env.WellFormed` beyond
`bindingsWf` is cross-value and is re-established by the existing
`RetargetedBindings` machinery, which the drop instantiates binding by binding.
Only `bindingsWf`, `allLive`, the three `Linked` obligations and the per-binding
`Subtype` derivation are specific to the drop. -/

private theorem dropBindingsAux {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true) :
    ∀ (pre suffix : List (Binder × Value)) (Λ : Finset LoanId),
      Ω.bindings = pre ++ suffix →
      RetargetedBindings D Δ Γ Ω Λ suffix
        (suffix.map fun p => (p.1, p.2.dropDeadHidden)) := by
  intro pre suffix
  induction suffix generalizing pre with
  | nil => intro Λ _; exact .nil
  | cons head tail ih =>
      intro Λ hbindings
      obtain ⟨b, v⟩ := head
      have hget : Ω.bindings[pre.length]? = some (b, v) := by
        rw [hbindings]
        simp
      have hread : EnvRead Ω ⟨pre.length, []⟩ v :=
        EnvRead.base (by
          unfold Env.lookup
          rw [hget]
          rfl) (Read.base rfl rfl)
      have hal_v : Value.AllValidLifetimes Γ v :=
        hwf.allLive_read hread
      have hwt_v : Value.WellFormed D Δ Γ ∅ v true :=
        hwf.bindingsWf (b, v) (List.mem_of_getElem? hget)
      have hwt_out : Value.WellFormed D Δ Γ ∅ v.dropDeadHidden :=
        Value.WellFormed.dropDeadHidden hwf.declsWf v hal_v hwt_v
      have hborrow_v : v.MutBorrowLinked D Δ Γ Ω := by
        intro Q ℓ α_b₀ α_b τ_p_0 τ_p v_c hr
        exact hwf.mbToMl (hread.append hr)
      have hshared_v : v.SharedBorrowLinked D Δ Γ Ω := by
        intro Q ℓ α₀ τ₀ α τ hr
        exact hwf.sbToSl (hread.append hr)
      have hbindings_tail :
          Ω.bindings = (pre ++ [(b, v)]) ++ tail := by
        simpa [List.append_assoc] using hbindings
      exact .cons
        ⟨rfl,
          fun _ hforget => Forgettable.dropDeadHidden v hforget,
          Subtype.dropDeadHidden hwf.declsWf v hwt_v,
          Value.AllValidLifetimes.dropDeadHidden hal_v,
          hwt_out, hwt_out.mutLoanLinked (hD := hwf.declsWf),
          hborrow_v.dropDeadHidden, hshared_v.dropDeadHidden⟩
        (Subtype.dropDeadHidden hwf.declsWf v hwt_v)
        (ih (pre ++ [(b, v)]) _ hbindings_tail)

/-- The drop, as a `RetargetedBindings` bundle over the whole environment. -/
theorem Env.dropDeadHidden_retargets {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true) :
    RetargetedBindings D Δ Γ Ω Ω.loanSet
      Ω.bindings Ω.dropDeadHidden.bindings := by
  rw [Env.bindings_dropDeadHidden]
  exact dropBindingsAux hwf [] Ω.bindings Ω.loanSet (by simp)

/-- The drop of the hidden shared loans keeps `hidden_wf`: it is a sealed step on every
    binding (so it keeps or drops the lists) and leaves the BC views unchanged. -/
theorem Env.dropDeadHidden_hiddenWf (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω true) (hhid : Env.HiddenWf Γ Ω) :
    Env.HiddenWf Γ Ω.dropDeadHidden := by
  refine hhid.of_kept ?_ ?_
  · rw [Env.bindings_dropDeadHidden, List.forall₂_map_right_iff, List.forall₂_same]
    intro p hp
    have hwtS : p.2.WellFormed D Δ Γ.seal ∅ true :=
      (Value.WellFormed.seal_iff hD).mpr (hwf.bindingsWf p hp)
    exact (Subtype.dropDeadHidden hD p.2 (Λ := ∅) hwtS).listsKept rfl
  · intro x v hm
    rw [Env.bindings_dropDeadHidden] at hm
    obtain ⟨⟨b, w⟩, hp, he⟩ := List.mem_map.mp hm
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    rw [Value.toBC_dropDeadHidden]
    exact hhid.2.2 x w hp

/-- **The closing step of `Reorg-EndLifetimes`.**

    One `Reorg-Subtype` that drops every hidden shared loan of the empty
    lifetime. It lands at the *strict* well-formedness mode and leaves the BC
    view untouched, which is what `Env.ReorgInvariant`'s pinned
    `Ω.toBC = Ω'_r` needs. -/
theorem Env.dropDeadHidden_sim (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω true)
    (hdrop : Env.AnonDroppable D Δ Γ Ω)
    (hclosed : Env.ClosedCycles Ω)
    (hacyc : Ω.BorrowDepAcyclic)
    (hfrozen : Env.OuterFramesFrozen Γ Ω)
    (hhid : Env.HiddenWf Γ Ω) :
    ∃ Ω' : Env,
      Reorg D Δ Γ Ω Γ Ω' ∧
      Env.SimInvariant D Δ Γ [] Ω' ∧
      Ω'.toBC = Ω.toBC := by
  have hbindings := Env.dropDeadHidden_retargets hwf
  refine ⟨Ω.dropDeadHidden,
    Reorg.single (DirectReorg.subtype rfl
      (hbindings.envSubtype (Env.frames_dropDeadHidden Ω).symm)
      (Env.AllValidLifetimes.dropDeadHidden hwf.allLive)),
    hbindings.simInvariant_of_permissive_hiddenWf hD hwf hdrop hclosed hacyc
      (by
        intro p hp
        rw [Env.outFrames_bindings_dropDeadHidden] at hp
        obtain ⟨q, hq, hpq⟩ := List.mem_map.mp hp
        subst hpq
        exact Value.AllValidLifetimes.erase_dropDeadHidden (hfrozen q hq))
      (Env.dropDeadHidden_hiddenWf hD hwf hhid),
    Env.toBC_dropDeadHidden Ω⟩

end BorrowCheck.LLBCA

end
