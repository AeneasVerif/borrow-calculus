module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.InsideFolded
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.WriteReadCases
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetReach

/-!
# A mutable borrow across a `⊥`-insertion (moved from `OuterWrap.lean`, round 34)

`EnvWrite.insertBot_back` and the wrap at depth seen from the binding (`EnvWrite.wrapAt_insert`),
moved here so that `OuterFormsTouch.lean` (the outer forms across a wrap at depth) can use them.
Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA.Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

variable {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
  {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {τ_b : BC.Ty}

private theorem Path.ne_append_cons_self (π : Path) (e : PathElem) (S : PathElems) :
    π ≠ π ++ (e :: S) := by
  intro h
  have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs h
  have := congrArg List.length h'
  simp at this

/-- Below a ⊥ inserted at `π`, the folded ancestors hiding a lifetime are the source's. -/
theorem EnvWrite.insideFoldedHiding_insertBot {E E' : Env} {π : Path} {c : Value}
    (hr : EnvRead E π c) (hw : EnvWrite E π (.bot (some c) τ_b) E') {T' : PathElems}
    {a : Lifetime} (hi : E.InsideFoldedHiding (π ++ T') a) :
    E'.InsideFoldedHiding (π ++ (PathElem.bot :: T')) a := by
  rcases hi.append_cases hr with hi | ⟨a', e, S, r, rfl, hra, hf⟩
  · exact ((hw.insideFoldedHiding_iff π (Path.ne_append_cons_self π)).mpr hi).append _
  · have h₀ := Env.InsideFoldedHiding.of_read hw.read_written (a := PathElem.bot :: a') (e := e)
      (S := S) (Read.cons_iff.mpr ⟨c, rfl, hra⟩) hf
    simpa using h₀

/-- Below a ⊥ inserted at `π`, no position is inside a folded value not hiding a lifetime: the
    `⊥` has no child visible up to folded values. -/
theorem EnvWrite.not_insideFoldedNotHiding_insertBot {E E' : Env} {π : Path} {c : Value}
    (hw : EnvWrite E π (.bot (some c) τ_b) E') (T' : PathElems) (a : Lifetime) :
    ¬ E'.InsideFoldedNotHiding (π ++ (PathElem.bot :: T')) a := by
  intro hi
  obtain ⟨x, v, hv, hvis⟩ := hi.visiblePathUpToFolded
  obtain ⟨hl, hrd⟩ := hw.read_written
  change E'.bindings[π.pos]? = _ at hv
  have hl' : E'.lookup π.pos = some v := by simp [Env.lookup, hv]
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  change v.VisibleAlongUpToFolded (π.projs ++ PathElem.bot :: T') at hvis
  have h' := ((Read.visibleAlongUpToFolded_append hrd _).mp hvis).2
  simp [Value.VisibleAlongUpToFolded] at h'

/-- **A mutable borrow across a ⊥-insertion** (environment level): `E'` is `E` with
    `⊥(some c, τ_b)` written over the node `c` at `π`. A mutable borrow of `E'` is either below the
    new `⊥`, and then one of `E` with the same value one `⊥` shallower (its folded ancestors
    hiding a lifetime kept, inside no folded value not hiding a lifetime), or at a position not
    strictly below `π`, where `E` has a mutable borrow with the same lifetimes and promise whose
    content is the same or, for a borrow crossed by `π`, has the `⊥` written below it. -/
theorem EnvWrite.insertBot_back {E E' : Env} {π : Path} {c : Value}
    (hr : EnvRead E π c) (hw : EnvWrite E π (.bot (some c) τ_b) E')
    {q : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hx : EnvRead E' q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    (∃ T', q = π ++ (PathElem.bot :: T') ∧
      EnvRead E (π ++ T') (.mutBorrow ℓ α₀ α τ_p_0 τ_p w') ∧
      (∀ a, E.InsideFoldedHiding (π ++ T') a → E'.InsideFoldedHiding q a) ∧
      (∀ a, ¬ E'.InsideFoldedNotHiding q a)) ∨
    ((∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) ∧ ∃ w, EnvRead E q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      (w' = w ∨ ∃ P₂, π = q ++ (PathElem.deref :: P₂) ∧ Write w P₂ (.bot (some c) τ_b) w')) := by
  rcases EnvWrite.read_cases hw hx with ⟨hd, hrE⟩ | ⟨S, rfl, hS⟩ | ⟨S, hπ, hne, old, hold, hwo⟩
  · refine .inr ⟨fun e S hq => hd.1 ?_, w', hrE, .inl rfl⟩
    subst hq
    exact ⟨rfl, List.prefix_append _ _⟩
  · cases S with
    | nil => cases Read.det hS (.base rfl rfl)
    | cons e S =>
        obtain ⟨c', hc', hc'S⟩ := Read.cons_iff.mp hS
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hc'
            subst hc'
            refine .inl ⟨S, rfl, ?_, fun a hi => EnvWrite.insideFoldedHiding_insertBot hr hw hi,
              fun a => EnvWrite.not_insideFoldedNotHiding_insertBot hw S a⟩
            obtain ⟨p, P⟩ := π
            exact EnvRead.append hr hc'S
        | _ => simp [Value.childAt] at hc'
  · subst hπ
    refine .inr ⟨fun e S' hq => ?_, ?_⟩
    · have := congrArg (fun π : Path => π.projs.length) hq
      change q.projs.length = (q.projs ++ S ++ e :: S').length at this
      simp only [List.length_append, List.length_cons] at this
      omega
    · cases S with
      | nil => exact absurd rfl hne
      | cons e S =>
          cases hwo with
          | derefMutBorrow hv hp hout hw' =>
              cases hv
              cases hout
              simp only [List.cons.injEq] at hp
              obtain ⟨rfl, rfl⟩ := hp
              exact ⟨_, hold, .inr ⟨S, rfl, hw'⟩⟩
          | base hp _ => cases hp
          | var | derefBox | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan
          | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan
          | fieldTuple | fieldAdt | fieldVariants | ifThenElse => simp_all

/-- The wrap at depth, seen from the binding: a `⊥` inserted over `c` at `Q ++ .field k :: P`. -/
theorem EnvWrite.wrapAt_insert {E E' : Env} {p : Nat} {Q P : PathElems} {c f' : Value}
    (hk : k < vs.length) (hr : EnvRead E ⟨p, Q⟩ (.adt T n false h τs vs ηs ζ φ))
    (hw : EnvWrite E ⟨p, Q⟩ (.adt T n false h τs (vs.set k f') ηs ζ φ) E')
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f') :
    EnvRead E ⟨p, Q ++ .field k :: P⟩ c ∧
      EnvWrite E ⟨p, Q ++ .field k :: P⟩ (.bot (some c) τ_b) E' := by
  have hkc : Read (.adt T n false h τs vs ηs ζ φ) (.field k :: P) c :=
    Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrc⟩
  refine ⟨EnvRead.append hr hkc, ?_⟩
  obtain ⟨hl, hwr, hE⟩ := hw
  obtain ⟨hl', hrK⟩ := hr
  obtain rfl := Option.some.inj (hl'.symm.trans hl)
  exact .base hl (Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwr)
    hE

end BorrowCheck.LLBCA.Call

end
