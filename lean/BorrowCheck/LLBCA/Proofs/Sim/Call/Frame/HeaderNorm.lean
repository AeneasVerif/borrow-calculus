module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.CallerKillStepsH
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.InsideFolded
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViews
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWalkEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterWalkEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActNorm

/-!
# Headers across a NORM (R27.12 §2; item 4 of the F7 round)

A NORM (`Env.NormStepAtDepthF`, `Env.ActNormStep`, and the pass's own NORMs) rewrites one mutable
borrow `M` below a folded value `K` into the same borrow with the view `∅`. It keeps every BC header
(`Env.BCHeaderAt.of_normWrite`), so a borrow that is header-less after the step was header-less
before it (`Env.BCHeaderless.of_normWrite`): the stored part `CallerKillStepsN` of the target pulls
its premise back to the source. Headers read only shapes (named and visible paths, folded values
and their fields, declared field types) and BC views above folded values, which the NORM keeps.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A folded value is not visible along any of its fields. -/
theorem Value.not_visibleAlong_folded {T : String} {n : Nat} {αs? : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {e : PathElem} {P : PathElems} :
    ¬ (Value.adt T n false αs? τs vs ηs ζ φ).VisibleAlong (e :: P) := by
  intro h
  obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp h
  simp [Value.visibleChildAt] at hc

/-- Two mutable borrows differing only in their view have the same visible paths. -/
theorem Value.visibleAlong_mutBorrow_view {ℓ : LoanId} {α₀ : Lifetime} {α β : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (T : PathElems) :
    (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).VisibleAlong T ↔
      (Value.mutBorrow ℓ α₀ β τ_p_0 τ_p w).VisibleAlong T := by
  cases T with
  | nil => simp [Value.visibleAlong_nil]
  | cons e T =>
      simp only [Value.visibleAlong_cons]
      cases e with
      | deref => simp [Value.visibleChildAt]
      | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt]

theorem Value.visibleAlongUpToFolded_mutBorrow_view {ℓ : LoanId} {α₀ : Lifetime}
    {α β : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} (T : PathElems) :
    (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).VisibleAlongUpToFolded T ↔
      (Value.mutBorrow ℓ α₀ β τ_p_0 τ_p w).VisibleAlongUpToFolded T := by
  cases T with
  | nil => simp [Value.visibleAlongUpToFolded_nil]
  | cons e T =>
      simp only [Value.visibleAlongUpToFolded_cons]
      cases e with
      | deref => simp [Value.upToFoldedChildAt]
      | loan | bot | var | cycle | field | ifThenElse => simp [Value.upToFoldedChildAt]

/-- Below the root, two mutable borrows differing only in their view read the same values. -/
theorem Value.read_mutBorrow_view {ℓ : LoanId} {α₀ : Lifetime} {α β : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w x : Value} {e : PathElem} {T : PathElems} :
    Read (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (e :: T) x ↔
      Read (Value.mutBorrow ℓ α₀ β τ_p_0 τ_p w) (e :: T) x := by
  simp only [Read.cons_iff, Value.childAt_mutBorrow_view (α := α) (β := β) e]


/-- A visible path's prefixes are visible. -/
theorem Value.VisibleAlong.prefix {v : Value} :
    ∀ {A B : PathElems}, v.VisibleAlong (A ++ B) → v.VisibleAlong A
  | [], _, _ => Value.visibleAlong_nil v
  | e :: A, B, h => by
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp h
      exact Value.visibleAlong_cons.mpr ⟨c, hc, Value.VisibleAlong.prefix hcv⟩

/-- **A write of a borrow differing only in its view keeps the visible paths.** -/
theorem Write.visibleAlong_view {x x' : Value} {S : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α β : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hw : Write x S (.mutBorrow ℓ α₀ β τ_p_0 τ_p w) x')
    (hr : Read x S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (R : PathElems) (hv : x.VisibleAlong R) :
    x'.VisibleAlong R := by
  by_cases hR : ∃ e T, R = S ++ e :: T
  · obtain ⟨e, T, rfl⟩ := hR
    have hS : x.VisibleAlong S := hv.prefix
    have hold := Value.visibleAlong_append_read hv hr
    have hS' : x'.VisibleAlong S :=
      (hw.visibleAlong_iff S (fun e' T' h => by simp at h)).mpr hS
    exact hS'.append hw.readback ((Value.visibleAlong_mutBorrow_view _).mp hold)
  · exact (hw.visibleAlong_iff R (fun e T h => hR ⟨e, T, h⟩)).mpr hv

/-- Visibility in its binding of a path below a read one splits at the read value. -/
theorem EnvRead.visibleInBinding_append {Ω : Env} {π : Path} {r : Value} (hr : EnvRead Ω π r)
    (S : PathElems) : Ω.VisibleInBinding (π ++ S) ↔ Ω.VisibleInBinding π ∧ r.VisibleAlong S := by
  cases hr with
  | @base root hl hread =>
      obtain ⟨⟨b, r₀⟩, hp, hpv⟩ := Option.map_eq_some_iff.mp hl
      change r₀ = root at hpv
      subst hpv
      have hget : Ω.bindings[π.pos]? = some (b, r₀) := hp
      unfold Env.VisibleInBinding
      change (∃ b' u, Ω.bindings[π.pos]? = some (b', u) ∧ u.VisibleAlong (π.projs ++ S)) ↔
        (∃ b' u, Ω.bindings[π.pos]? = some (b', u) ∧ u.VisibleAlong π.projs) ∧ r.VisibleAlong S
      rw [hget]
      constructor
      · rintro ⟨b', u, hu, hvis⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨⟨_, _, rfl, ((hread.visibleAlong_append S).mp hvis).1⟩,
          ((hread.visibleAlong_append S).mp hvis).2⟩
      · rintro ⟨⟨b', u, hu, hvis⟩, hS⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨_, _, rfl, (hread.visibleAlong_append S).mpr ⟨hvis, hS⟩⟩

/-- `EnvRead.visibleInBinding_append` up to folded values. -/
theorem EnvRead.visibleUpToFoldedInBinding_append {Ω : Env} {π : Path} {r : Value}
    (hr : EnvRead Ω π r) (S : PathElems) :
    Ω.VisibleUpToFoldedInBinding (π ++ S) ↔
      Ω.VisibleUpToFoldedInBinding π ∧ r.VisibleAlongUpToFolded S := by
  cases hr with
  | @base root hl hread =>
      obtain ⟨⟨b, r₀⟩, hp, hpv⟩ := Option.map_eq_some_iff.mp hl
      change r₀ = root at hpv
      subst hpv
      have hget : Ω.bindings[π.pos]? = some (b, r₀) := hp
      unfold Env.VisibleUpToFoldedInBinding
      change (∃ b' u, Ω.bindings[π.pos]? = some (b', u) ∧
          u.VisibleAlongUpToFolded (π.projs ++ S)) ↔
        (∃ b' u, Ω.bindings[π.pos]? = some (b', u) ∧ u.VisibleAlongUpToFolded π.projs) ∧
          r.VisibleAlongUpToFolded S
      rw [hget]
      constructor
      · rintro ⟨b', u, hu, hvis⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨⟨_, _, rfl, ((hread.visibleAlongUpToFolded_append S).mp hvis).1⟩,
          ((hread.visibleAlongUpToFolded_append S).mp hvis).2⟩
      · rintro ⟨⟨b', u, hu, hvis⟩, hS⟩
        simp only [Option.some.injEq, Prod.mk.injEq] at hu
        obtain ⟨rfl, rfl⟩ := hu
        exact ⟨_, _, rfl, (hread.visibleAlongUpToFolded_append S).mpr ⟨hvis, hS⟩⟩

/-- `EnvRead.visibleUpToFoldedInBinding_append` after a write at the path. -/
theorem EnvWrite.visibleUpToFoldedInBinding_append {Ω Ω' : Env} {π : Path} {nv : Value}
    (hw : EnvWrite Ω π nv Ω') (S : PathElems) :
    Ω'.VisibleUpToFoldedInBinding (π ++ S) ↔
      Ω.VisibleUpToFoldedInBinding π ∧ nv.VisibleAlongUpToFolded S := by
  rw [EnvRead.visibleUpToFoldedInBinding_append hw.read_written,
    hw.visibleUpToFoldedInBinding_iff π (fun e S he => by
      have h : π.projs = π.projs ++ e :: S := congrArg Path.projs he
      simp at h)]

section NormWrite

/-- A node whose BC view does not read its children and below which nothing is visible: a
    folded value, an activated reserved node, a pinned or cyclic mutable borrow. The NORMs write
    below one (`Env.NormStepAtDepthF`: the folded value; `Env.ActNormStep`: the activated
    node). -/
def Value.HeaderBarrier (K : Value) : Prop :=
  K.IsContentContainer ∧ ∀ e P, ¬ K.VisibleAlong (e :: P)

theorem Value.HeaderBarrier.folded {T : String} {n : Nat} {αs? : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} :
    (Value.adt T n false αs? τs vs ηs ζ φ).HeaderBarrier :=
  ⟨trivial, fun _ _ => Value.not_visibleAlong_folded⟩

theorem Value.HeaderBarrier.activatedResBorrow {α : Option Lifetime} {τ_p : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} :
    (Value.activatedResBorrow α τ_p β τ_f c).HeaderBarrier :=
  ⟨trivial, fun _ _ h => by
    obtain ⟨c', hc, -⟩ := Value.visibleAlong_cons.mp h
    simp [Value.visibleChildAt] at hc⟩

theorem Value.HeaderBarrier.activatedResLoan {α : Option Lifetime} {τ_p τ_c : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} :
    (Value.activatedResLoan α τ_p τ_c β τ_f c).HeaderBarrier :=
  ⟨trivial, fun _ _ h => by
    obtain ⟨c', hc, -⟩ := Value.visibleAlong_cons.mp h
    simp [Value.visibleChildAt] at hc⟩

variable {Ω Ω' : Env} {p : Nat} {Q P : PathElems} {e₀ : PathElem} {K : Value} {ℓ : LoanId}
  {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
  (hK : EnvRead Ω ⟨p, Q⟩ K) (hKb : K.HeaderBarrier)
  (hr : EnvRead Ω ⟨p, Q ++ e₀ :: P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
  (hw : EnvWrite Ω ⟨p, Q ++ e₀ :: P⟩ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) Ω')
include hK hKb hr hw

omit hr hw in
/-- No path below the barrier is visible. -/
theorem Env.not_visibleInBinding_inFold {e : PathElem} {P₁ : PathElems} :
    ¬ Ω.VisibleInBinding ⟨p, Q ++ e :: P₁⟩ := by
  intro hv
  have h := (EnvRead.visibleInBinding_append hK (e :: P₁)).mp hv
  exact hKb.2 e P₁ h.2

/-- **Visible paths are kept.** -/
theorem Env.visibleInBinding_normWrite {q : Path} (hq : Ω.VisibleInBinding q) : Ω'.VisibleInBinding q := by
  by_cases hext : ∃ (e : PathElem) (S : PathElems), q = (⟨p, Q ++ e₀ :: P⟩ : Path) ++ (e :: S)
  · obtain ⟨e, S, rfl⟩ := hext
    have h := (EnvRead.visibleInBinding_append hr (e :: S)).mp hq
    exact absurd h.1 (Env.not_visibleInBinding_inFold hK hKb)
  · exact (hw.visibleInBinding_iff q fun e S h => hext ⟨e, S, h⟩).mpr hq

omit hK hKb in
/-- **Visible-up-to-folded paths are kept.** -/
theorem Env.visibleUpToFoldedInBinding_normWrite {q : Path} (hq : Ω.VisibleUpToFoldedInBinding q) :
    Ω'.VisibleUpToFoldedInBinding q := by
  by_cases hext : ∃ (e : PathElem) (S : PathElems), q = (⟨p, Q ++ e₀ :: P⟩ : Path) ++ (e :: S)
  · obtain ⟨e, S, rfl⟩ := hext
    have h := (EnvRead.visibleUpToFoldedInBinding_append hr (e :: S)).mp hq
    exact (hw.visibleUpToFoldedInBinding_append (e :: S)).mpr
      ⟨h.1, (Value.visibleAlongUpToFolded_mutBorrow_view _).mp h.2⟩
  · exact (hw.visibleUpToFoldedInBinding_iff q fun e S h => hext ⟨e, S, h⟩).mpr hq


/-- **Reads at visible paths keep their BC view**: above the folded value the write is hidden by
    it (`Value.toBC_wrapFoldedField`), below it nothing is visible. -/
theorem Env.read_visible_normWrite {q : Path} (hq : Ω.VisibleInBinding q) {v : Value}
    (hv : EnvRead Ω q v) : ∃ v', EnvRead Ω' q v' ∧ v'.toBC = v.toBC := by
  obtain ⟨qp, qP⟩ := q
  by_cases h1 : Path.IsPrefix ⟨p, Q ++ e₀ :: P⟩ ⟨qp, qP⟩
  · exfalso
    obtain ⟨hpos, t, ht⟩ := h1
    simp only at hpos ht
    subst hpos ht
    exact Env.not_visibleInBinding_inFold hK hKb (P₁ := P ++ t) (by simpa using hq)
  by_cases h2 : Path.IsPrefix ⟨qp, qP⟩ ⟨p, Q ++ e₀ :: P⟩
  · obtain ⟨hpos, t, ht⟩ := h2
    simp only at hpos ht
    subst hpos
    obtain ⟨a', hQ, hta⟩ : ∃ a', Q = qP ++ a' ∧ t = a' ++ e₀ :: P := by
      rcases List.append_eq_append_iff.mp ht with ⟨a', hQ, hta⟩ | ⟨c', hqP, hc'⟩
      · exact ⟨a', hQ, hta⟩
      · cases c' with
        | nil =>
            simp only [List.append_nil, List.nil_append] at hqP hc'
            exact ⟨[], by simp [hqP], by simp [hc']⟩
        | cons e c'' =>
            simp only [List.cons_append, List.cons.injEq] at hc'
            obtain ⟨rfl, -⟩ := hc'
            subst hqP
            exact absurd hq (Env.not_visibleInBinding_inFold hK hKb)
    · subst hQ hta
      have hw' : EnvWrite Ω ⟨qp, qP ++ (a' ++ e₀ :: P)⟩
          (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) Ω' := by simpa using hw
      obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := EnvWrite.split hw'
      cases EnvRead.det hr₁ hv
      have hr' : EnvRead Ω' ⟨qp, qP⟩ v₁' := by
        have h := (EnvWrite.read_append (π' := []) hw₀ (r := v₁')).mpr (.base rfl rfl)
        simpa using h
      refine ⟨v₁', hr', ?_⟩
      obtain ⟨K₀, K₀', hrK, hwK, hwo⟩ := Write.split hw₁
      have hK₀ : EnvRead Ω ⟨qp, qP ++ a'⟩ K₀ := EnvRead.append hv hrK
      cases EnvRead.det hK₀ hK
      obtain ⟨-, K₁', -, -, hwK₁⟩ := Write.split (π₀ := [e₀]) (π₁ := P) hwK
      have hKK : K₀'.toBC = K.toBC := Write.toBC_container hKb.1 hwK₁
      exact Write.toBC_congr hwo hrK hKK
  · exact ⟨v, (EnvWrite.read_disjoint hw ⟨h1, h2⟩).mpr hv, rfl⟩

omit hKb in
/-- **Folded values are kept**, with the same header; a visible position in a field stays
    visible. -/
theorem Env.readFold_normWrite {πf : Path} {T' : String} {n' : Nat} {hdr : Option AdtHeader}
    {τs' : List BC.Ty} {vs' : List Value} {ηs' : List Lifetime} {ζ' : Option Lifetime}
    {φ' : Bool} (hf : EnvRead Ω πf (.adt T' n' false hdr τs' vs' ηs' ζ' φ')) :
    ∃ vs'', EnvRead Ω' πf (.adt T' n' false hdr τs' vs'' ηs' ζ' φ') ∧
      ∀ (j : Nat) (v : Value) (R : PathElems), vs'[j]? = some v → v.VisibleAlong R →
        ∃ v'', vs''[j]? = some v'' ∧ v''.VisibleAlong R := by
  obtain ⟨fp, fP⟩ := πf
  by_cases h1 : Path.IsPrefix ⟨p, Q ++ e₀ :: P⟩ ⟨fp, fP⟩
  · obtain ⟨hpos, t, ht⟩ := h1
    simp only at hpos ht
    subst hpos ht
    obtain ⟨x, hx, hxt⟩ := EnvRead.split hf
    cases EnvRead.det hx hr
    cases t with
    | nil => cases Read.det hxt (.base rfl rfl)
    | cons e t' =>
        refine ⟨vs', (EnvWrite.read_append hw).mpr (Value.read_mutBorrow_view.mp hxt),
          fun j v R hj hvR => ⟨v, hj, hvR⟩⟩
  by_cases h2 : Path.IsPrefix ⟨fp, fP⟩ ⟨p, Q ++ e₀ :: P⟩
  · obtain ⟨hpos, t, ht⟩ := h2
    simp only at hpos ht
    subst hpos
    have hw' : EnvWrite Ω ⟨fp, fP ++ t⟩ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) Ω' := by
      rw [ht]; exact hw
    have hr' : EnvRead Ω ⟨fp, fP ++ t⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      rw [ht]; exact hr
    obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := EnvWrite.split hw'
    cases EnvRead.det hr₁ hf
    obtain ⟨x, hx, hxt⟩ := EnvRead.split hr'
    cases EnvRead.det hx hf
    have hread' : EnvRead Ω' ⟨fp, fP⟩ v₁' := by
      have h := (EnvWrite.read_append (π' := []) hw₀ (r := v₁')).mpr (.base rfl rfl)
      simpa using h
    cases hw₁ with
    | base hP hout =>
        subst hP hout
        exfalso
        exact h1 ⟨rfl, by rw [← ht]; simp⟩
    | fieldAdt hv hget hP hout hin =>
        cases hv
        subst hP hout
        rename_i υ_j υ' j t'
        refine ⟨vs'.set j υ', hread', fun j' v R hj' hvR => ?_⟩
        by_cases hjj : j' = j
        · subst hjj
          rw [hget] at hj'
          cases hj'
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hxt
          simp only [Value.childAt, hget, Option.some.injEq] at hc
          subst hc
          exact ⟨υ', List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1,
            Write.visibleAlong_view hin hrc R hvR⟩
        · exact ⟨v, by rw [List.getElem?_set_ne (Ne.symm hjj)]; exact hj', hvR⟩
    | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
    | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | fieldTuple | fieldVariants | ifThenElse => simp_all
  · exact ⟨vs', (EnvWrite.read_disjoint hw ⟨h1, h2⟩).mpr hf, fun j v R hj hvR => ⟨v, hj, hvR⟩⟩

/-- **A NORM below a folded value keeps every BC header** (item 4). -/
theorem Env.BCHeaderAt.of_normWrite {D : BC.DeclCtx} {π : Path} {β : Option Lifetime}
    {P' C : BC.Ty} (h : Ω.BCHeaderAt D π β P' C) : Ω'.BCHeaderAt D π β P' C := by
  cases h with
  | visible hvis hrd hbc =>
      obtain ⟨v', hrd', he⟩ := Env.read_visible_normWrite hK hKb hr hw hvis hrd
      exact .visible (Env.visibleInBinding_normWrite hK hKb hr hw hvis) hrd' (he.trans hbc)
  | folded hpos hprojs hvf hfold hkv hvisR hd hτf hst =>
      obtain ⟨vs'', hfold', hvs⟩ := Env.readFold_normWrite hK hr hw hfold
      obtain ⟨v'', hkv'', hvis''⟩ := hvs _ _ _ hkv hvisR
      exact .folded hpos hprojs (Env.visibleUpToFoldedInBinding_normWrite hr hw hvf) hfold' hkv''
        hvis'' hd hτf hst

/-- **Header-lessness pulls back across a NORM below a folded value** (item 4): the premise of
    the stored part `CallerKillStepsN` read after the step holds before it. -/
theorem Env.BCHeaderless.of_normWrite {D : BC.DeclCtx} {π : Path} (h : Ω'.BCHeaderless D π) :
    Ω.BCHeaderless D π :=
  fun β P' C hh => h β P' C (Env.BCHeaderAt.of_normWrite hK hKb hr hw hh)

end NormWrite


/-- An activated reserved node is a header barrier. -/
theorem Value.HeaderBarrier.of_actStored {u : Value} {τ_s : BC.Ty}
    (h : u.actStored = some τ_s) : u.HeaderBarrier := by
  cases u with
  | activatedResBorrow => exact .activatedResBorrow
  | activatedResLoan => exact .activatedResLoan
  | _ => simp [Value.actStored] at h

/-- **Header-lessness pulls back across a NORM at depth** (item 4). -/
theorem Env.NormStepAtDepthF.headerless_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.NormStepAtDepthF D Δ Γ i Ω Ω') {π : Path}
    (hπ : Ω'.BCHeaderless D π) : Ω.BCHeaderless D π := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
    f', act, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwK₁ : Write (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P)
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    .fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP
  have hrM : EnvRead Ω ⟨i, Q ++ .field k :: P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    .base hl (hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrc⟩))
  have hwM : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
      (Ω.update i out) := .base hl (Write.append hrK hwK₁ hwK) rfl
  exact Env.BCHeaderless.of_normWrite (.base hl hrK) Value.HeaderBarrier.folded hrM hwM hπ

/-- **Header-lessness pulls back across an ActNorm** (item 4, R24.3). -/
theorem Env.ActNormStep.headerless_back {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env} (h : Env.ActNormStep D Δ Γ i Ω Ω') {π : Path}
    (hπ : Ω'.BCHeaderless D π) : Ω.BCHeaderless D π := by
  obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
    hc, -, -, hrc, hwP, -, -, -, -, rfl⟩ := h
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  exact Env.BCHeaderless.of_normWrite (.base hl hrK) (Value.HeaderBarrier.of_actStored hs)
    (.base hl hrAll) (.base hl hwAll rfl) hπ

end BorrowCheck.LLBCA

end
