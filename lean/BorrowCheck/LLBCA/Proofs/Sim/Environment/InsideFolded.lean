module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Place

@[expose] public section

namespace BorrowCheck.LLBCA

/-- `inside_folded_hiding` transports along a map of paths that sends every strict-prefix read of
    the source path to a strict-prefix read of the target path with the same value. -/
theorem Env.InsideFoldedHiding.of_prefixReads {Ω Ω' : Env} {π π' : Path} {α₀ : Lifetime}
    (hmap : ∀ (Q : PathElems) (e : PathElem) (S : PathElems) (T : String) (n : Nat)
      (αs : Option (List (Option Lifetime))) (τs : List BC.Value) (υs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      π.projs = Q ++ e :: S → EnvRead Ω ⟨π.pos, Q⟩ (.adt T n false αs τs υs ηs ζ φ) →
      ∃ Q' e' S', π'.projs = Q' ++ e' :: S' ∧
        EnvRead Ω' ⟨π'.pos, Q'⟩ (.adt T n false αs τs υs ηs ζ φ))
    (h : Ω.InsideFoldedHiding π α₀) : Ω'.InsideFoldedHiding π' α₀ := by
  obtain ⟨⟨k, Q⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hη⟩ := h
  simp only at hpos
  subst hpos
  obtain ⟨Q', e', S', hprojs', hr'⟩ := hmap Q e S T n αs τs υs ηs ζ φ hprojs hr
  exact ⟨⟨π'.pos, Q'⟩, e', S', T, n, αs, τs, υs, ηs, ζ, φ, rfl, hprojs', hr', hη⟩

/-- Variant of `Env.InsideFoldedHiding.of_prefixReads` where the folded ancestor may change its
    type arguments and its fields. -/
theorem Env.InsideFoldedHiding.of_prefixReads' {Ω Ω' : Env} {π π' : Path} {α₀ : Lifetime}
    (hmap : ∀ (Q : PathElems) (e : PathElem) (S : PathElems) (T : String) (n : Nat)
      (αs : Option (List (Option Lifetime))) (τs : List BC.Value) (υs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      π.projs = Q ++ e :: S → EnvRead Ω ⟨π.pos, Q⟩ (.adt T n false αs τs υs ηs ζ φ) →
      ∃ Q' e' S' τs' υs', π'.projs = Q' ++ e' :: S' ∧
        EnvRead Ω' ⟨π'.pos, Q'⟩ (.adt T n false αs τs' υs' ηs ζ φ))
    (h : Ω.InsideFoldedHiding π α₀) : Ω'.InsideFoldedHiding π' α₀ := by
  obtain ⟨⟨k, Q⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hη⟩ := h
  simp only at hpos
  subst hpos
  obtain ⟨Q', e', S', τs', υs', hprojs', hr'⟩ := hmap Q e S T n αs τs υs ηs ζ φ hprojs hr
  exact ⟨⟨π'.pos, Q'⟩, e', S', T, n, αs, τs', υs', ηs, ζ, φ, rfl, hprojs', hr', hη⟩

theorem Env.insideFoldedHiding_consAnon_succ {v : Value} {Ω : Env} {k : Nat} {P : PathElems}
    {α₀ : Lifetime} :
    (Env.consAnon v Ω).InsideFoldedHiding ⟨k + 1, P⟩ α₀ ↔ Ω.InsideFoldedHiding ⟨k, P⟩ α₀ := by
  constructor
  · exact Env.InsideFoldedHiding.of_prefixReads fun Q e S _ _ _ _ _ _ _ _ hP hr =>
      ⟨Q, e, S, hP, consAnon_envRead_succ.mp hr⟩
  · exact Env.InsideFoldedHiding.of_prefixReads fun Q e S _ _ _ _ _ _ _ _ hP hr =>
      ⟨Q, e, S, hP, consAnon_envRead_succ.mpr hr⟩

/-- Unboxing the anonymous value on top of the stack: the folded ancestors of a path into the
    content are read below the `deref`. -/
theorem Env.insideFoldedHiding_consAnon_unbox {v : Value} {Ω : Env} {P : PathElems}
    {α₀ : Lifetime}
    (h : (Env.consAnon (.box v) Ω).InsideFoldedHiding ⟨0, PathElem.deref :: P⟩ α₀) :
    (Env.consAnon v Ω).InsideFoldedHiding ⟨0, P⟩ α₀ := by
  refine Env.InsideFoldedHiding.of_prefixReads (fun Q e S T n αs τs υs ηs ζ φ hP hr => ?_) h
  have hread := consAnon_envRead_zero.mp hr
  cases Q with
  | nil => cases Read.det hread (.base rfl rfl)
  | cons e₀ Q =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, hP⟩ := hP
      obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hread
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact ⟨Q, e, S, hP, consAnon_envRead_zero.mpr hcS⟩

/-- A write strictly below a value keeps its folded-ADT header, hence its hidden lifetimes. -/
theorem Write.foldedHiding_iff {old nv r : Value} {e : PathElem} {S : PathElems}
    {α₀ : Lifetime} (h : Write old (e :: S) nv r) :
    (∃ T n αs τs υs ηs ζ φ, r = .adt T n false αs τs υs ηs ζ φ ∧ α₀ ∈ ηs) ↔
      (∃ T n αs τs υs ηs ζ φ, old = .adt T n false αs τs υs ηs ζ φ ∧ α₀ ∈ ηs) := by
  cases h with
  | base hP => cases hP
  | fieldAdt hv hf hP hout hw =>
      subst hv hout
      constructor
      · rintro ⟨T, n, αs, τs, υs, ηs, ζ, φ, he, hη⟩
        cases he
        exact ⟨_, _, _, _, _, _, _, _, rfl, hη⟩
      · rintro ⟨T, n, αs, τs, υs, ηs, ζ, φ, he, hη⟩
        cases he
        exact ⟨_, _, _, _, _, _, _, _, rfl, hη⟩
  | _ => simp_all

/-- A path `q` read through a strict extension of `π` strictly extends `π`. -/
theorem Path.strictExt_of_prefix {π q : Path} {Q S' : PathElems} {e : PathElem}
    {S : PathElems} (hQ : q.projs = Q ++ e :: S) (hρ : (⟨q.pos, Q⟩ : Path) = π ++ S') :
    ∃ (e' : PathElem) (S'' : PathElems), q = π ++ (e' :: S'') := by
  obtain ⟨qp, qP⟩ := q
  obtain ⟨πp, πP⟩ := π
  simp only at hQ
  have hpos : qp = πp := congrArg Path.pos hρ
  have hproj : Q = πP ++ S' := congrArg Path.projs hρ
  subst hpos hQ hproj
  cases hS : S' ++ e :: S with
  | nil => simp at hS
  | cons e' S'' =>
      refine ⟨e', S'', ?_⟩
      change (⟨qp, πP ++ S' ++ e :: S⟩ : Path) = ⟨qp, πP ++ (e' :: S'')⟩
      rw [List.append_assoc, hS]

/-- `inside_folded_hiding` is unchanged by a write at `π` on the paths that do not strictly
    extend `π`. -/
theorem EnvWrite.insideFoldedHiding_iff {Ω Ω' : Env} {π : Path} {nv : Value}
    (hw : EnvWrite Ω π nv Ω') (q : Path)
    (hq : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) {α₀ : Lifetime} :
    Ω'.InsideFoldedHiding q α₀ ↔ Ω.InsideFoldedHiding q α₀ := by
  constructor
  · rintro ⟨ρ, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hQ, hr, hη⟩
    obtain ⟨ρp, Q⟩ := ρ
    simp only at hpos hQ
    subst hpos
    rcases EnvWrite.read_cases hw hr with ⟨-, hr₀⟩ | ⟨S', hρ, -⟩ |
        ⟨S', hπ, hne, old, hold, hW⟩
    · exact ⟨⟨q.pos, Q⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hQ, hr₀, hη⟩
    · obtain ⟨e', S'', he⟩ := Path.strictExt_of_prefix hQ hρ
      exact absurd he (hq e' S'')
    · cases S' with
      | nil => exact absurd rfl hne
      | cons s₀ S'' =>
          obtain ⟨T', n', αs', τs', υs', ηs', ζ', φ', rfl, hη'⟩ :=
            (Write.foldedHiding_iff hW).mp ⟨T, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩
          exact ⟨⟨q.pos, Q⟩, e, S, T', n', αs', τs', υs', ηs', ζ', φ', rfl, hQ, hold, hη'⟩
  · rintro ⟨ρ, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hQ, hr, hη⟩
    obtain ⟨ρp, Q⟩ := ρ
    simp only at hpos hQ
    subst hpos
    by_cases h1 : π.IsPrefix ⟨q.pos, Q⟩
    · obtain ⟨hp1, R, hR⟩ := h1
      have hρ : (⟨q.pos, Q⟩ : Path) = π ++ R := by
        obtain ⟨πp, πP⟩ := π
        simp only at hp1 hR
        subst hp1 hR
        rfl
      obtain ⟨e', S'', he⟩ := Path.strictExt_of_prefix hQ hρ
      exact absurd he (hq e' S'')
    · by_cases h2 : (⟨q.pos, Q⟩ : Path).IsPrefix π
      · obtain ⟨hp2, R, hR⟩ := h2
        obtain ⟨πp, πP⟩ := π
        simp only at hp2 hR
        subst hp2 hR
        cases R with
        | nil =>
            exact absurd ⟨rfl, by simp⟩ h1
        | cons r₀ R' =>
            obtain ⟨v₁, v₁', hr₁, hW, hw₀⟩ := EnvWrite.split hw
            have he := EnvRead.det hr₁ hr
            subst he
            obtain ⟨T', n', αs', τs', υs', ηs', ζ', φ', hv', hη'⟩ :=
              (Write.foldedHiding_iff hW).mpr ⟨T, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩
            subst hv'
            exact ⟨⟨q.pos, Q⟩, e, S, T', n', αs', τs', υs', ηs', ζ', φ', rfl, hQ,
              EnvWrite.read_written hw₀, hη'⟩
      · exact ⟨⟨q.pos, Q⟩, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hQ,
          (EnvWrite.read_disjoint hw ⟨h1, h2⟩).mpr hr, hη⟩

/-- A folded ancestor of a path is a folded ancestor of its extensions. -/
theorem Env.InsideFoldedHiding.append {Ω : Env} {π : Path} {α₀ : Lifetime}
    (h : Ω.InsideFoldedHiding π α₀) (T : PathElems) : Ω.InsideFoldedHiding (π ++ T) α₀ := by
  obtain ⟨ρ, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hQ, hr, hη⟩ := h
  refine ⟨ρ, e, S ++ T, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, ?_, hr, hη⟩
  change π.projs ++ T = ρ.projs ++ e :: (S ++ T)
  rw [hQ]
  simp

/-- A folded value read below `π` hides its lifetimes from the paths below it. -/
theorem Env.InsideFoldedHiding.of_read {Ω : Env} {π : Path} {v r : Value} {a : PathElems}
    {e : PathElem} {S : PathElems} {α₀ : Lifetime} (hr : EnvRead Ω π v) (ha : Read v a r)
    (hf : ∃ Tau n αs τs υs ηs ζ φ, r = .adt Tau n false αs τs υs ηs ζ φ ∧ α₀ ∈ ηs) :
    Ω.InsideFoldedHiding (π ++ (a ++ e :: S)) α₀ := by
  obtain ⟨Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩ := hf
  obtain ⟨πp, πP⟩ := π
  refine ⟨⟨πp, πP ++ a⟩, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, ?_, hr.append ha, hη⟩
  change πP ++ (a ++ e :: S) = (πP ++ a) ++ e :: S
  rw [List.append_assoc]

/-- The folded ancestors of `π ++ T` lie above `π`, or inside the value at `π`. -/
theorem Env.InsideFoldedHiding.append_cases {Ω : Env} {π : Path} {v : Value} {T : PathElems}
    {α₀ : Lifetime} (hr : EnvRead Ω π v) (h : Ω.InsideFoldedHiding (π ++ T) α₀) :
    Ω.InsideFoldedHiding π α₀ ∨
      ∃ a e S r, T = a ++ e :: S ∧ Read v a r ∧
        ∃ Tau n αs τs υs ηs ζ φ, r = .adt Tau n false αs τs υs ηs ζ φ ∧ α₀ ∈ ηs := by
  obtain ⟨⟨ρp, Q⟩, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hQ, hrQ, hη⟩ := h
  obtain ⟨πp, πP⟩ := π
  change ρp = πp at hpos
  change πP ++ T = Q ++ e :: S at hQ
  subst hpos
  rcases List.append_eq_append_iff.mp hQ with ⟨a', hQ', hT⟩ | ⟨c', hπ, hc⟩
  · subst hQ'
    obtain ⟨m, hm, hmr⟩ := EnvRead.split hrQ
    have he := EnvRead.det hm hr
    subst he
    exact Or.inr ⟨a', e, S, _, hT, hmr, Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩
  · cases c' with
    | nil =>
        simp only [List.append_nil, List.nil_append] at hπ hc
        subst hπ
        have he := EnvRead.det hrQ hr
        subst he
        exact Or.inr ⟨[], e, S, _, hc.symm, .base rfl rfl, Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hη⟩
    | cons c₀ c'' =>
        exact Or.inl ⟨⟨ρp, Q⟩, c₀, c'', Tau, n, αs, τs, υs, ηs, ζ, φ, rfl, hπ, hrQ, hη⟩

/-- Wrapping the anonymous value on top of the stack: the folded ancestors of a path into the
    wrapped value are read below the wrapper's projection. -/
theorem Env.insideFoldedHiding_consAnon_wrap {v u : Value} {Ω : Env} {e₀ : PathElem}
    {P : PathElems} {α₀ : Lifetime}
    (hchild : ∀ {Q : PathElems} {r : Value}, Read v Q r → Read u (e₀ :: Q) r)
    (h : (Env.consAnon v Ω).InsideFoldedHiding ⟨0, P⟩ α₀) :
    (Env.consAnon u Ω).InsideFoldedHiding ⟨0, e₀ :: P⟩ α₀ :=
  Env.InsideFoldedHiding.of_prefixReads (fun Q e S _ _ _ _ _ _ _ _ hP hr =>
    ⟨e₀ :: Q, e, S, by
      change e₀ :: P = e₀ :: Q ++ e :: S
      change P = Q ++ e :: S at hP
      rw [hP]; rfl,
      consAnon_envRead_zero.mpr (hchild (consAnon_envRead_zero.mp hr))⟩) h

/-- `inside_folded_no_hidden` transports along a map of reads that keeps the positions. -/
theorem Env.InsideFoldedNotHiding.of_reads {Ω Ω' : Env} {π : Path} {α₀ : Lifetime}
    (hr : ∀ {ρ : Path} {v : Value}, EnvRead Ω ρ v → EnvRead Ω' ρ v)
    (h : Ω.InsideFoldedNotHiding π α₀) : Ω'.InsideFoldedNotHiding π α₀ := by
  obtain ⟨ρ, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hrQ, hη, hυ, hvυ⟩ := h
  exact ⟨ρ, k, S, T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hr hrQ, hη, hυ, hvυ⟩

end BorrowCheck.LLBCA
