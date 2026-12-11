module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDSame

@[expose] public section

/-! # The path-shifting kit: a shared loan node inserted above a node (proof layer)

Round 38 (`reports/bc3-w1-r38.md`). `big` is `small` with a shared loan node `SL(vis, ℓ, α, m)`
written at `W` above the node `m` read there (the hidden wrap of a shared reborrow inserts one;
the dead-hidden cleanup removes them). Folded spines and both structural walks pass a shared
loan node through `.loan`, and it anchors nothing by itself, so every notion of
`Environment/DeepBot.lean` corresponds along the path map `PathElems.ShiftTuD W` (a path
strictly through `W` gains a `.loan` step after `W`). One edge:

* E1 (deleted in round m237A): the landing walk took a type-level conditional step at the
  inserted node, which a conditional `m` did not allow; since (R-a′) (`Value.StructAtD.tyIte`
  at any value, `reports/bc3-wC-m235.md`) the same step is taken at `m`;
* E2: when the inserted node is the child of an activated reserved loan, the reserved loan's
  anchor moves from the content of `m` to `m` itself; it exists in `small` only when `m` is a
  loan node folded spines pass (`hE2`, only when reading `big` back to `small`).

Round 43 (F6″ walk, `reports/bc3-w1-r43.md`): E1 also asked `m` not a live reservation (the
landing walk's `tyResLoan` at the inserted node; dropped in round m132D, fix T); a landing walk read back must pass the inserted
node through `.loan` (`hE0`: `botBelow` runs along any path; it holds for read paths,
`Read.slStep_tuD`); a crossing walk read forward ending at the inserted node's position takes the
canonical corresponding path (`hcan`: the `∅` type-level loan layers ask for no loan child). -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The path map -/

/-- Proof-only: the path `P'` of `big` corresponds to the path `P` of `small`, where `big` is
    `small` with a node inserted at `W` and passed through `.loan`. A path of `small` through or
    at `W` gains the `.loan` step (`thru`; `W` itself also corresponds to the inserted node,
    `out`); another path is kept (`out`). -/
inductive PathElems.ShiftTuD (W : PathElems) : PathElems → PathElems → Prop
  | out {P : PathElems} : (∀ e Y, P ≠ W ++ e :: Y) → PathElems.ShiftTuD W P P
  | thru (Y : PathElems) : PathElems.ShiftTuD W (W ++ Y) (W ++ .loan :: Y)

/-- A path not having `W` as a prefix does not pass strictly through `W`. -/
theorem PathElems.not_thru_of_not_prefix_tuD {W P : PathElems} (h : ¬ W <+: P) :
    ∀ e Y, P ≠ W ++ e :: Y := fun e Y he => h ⟨e :: Y, he.symm⟩

/-- Every path of `small` has a corresponding path of `big`: the one through the inserted node
    when `W` is a prefix. -/
theorem PathElems.ShiftTuD.exists_tuD (W P : PathElems) :
    ∃ P', PathElems.ShiftTuD W P P' ∧ (W <+: P → ∃ Y, P = W ++ Y ∧ P' = W ++ .loan :: Y) := by
  by_cases h : W <+: P
  · obtain ⟨Y, rfl⟩ := h
    exact ⟨_, .thru Y, fun _ => ⟨Y, rfl, rfl⟩⟩
  · exact ⟨P, .out (PathElems.not_thru_of_not_prefix_tuD h), fun h' => absurd h' h⟩

/-- A path corresponding to a path of `big` at least as long as `W ++ [loan]`, or not through
    `W`. -/
theorem PathElems.ShiftTuD.eq_or_tuD {W P P' : PathElems} (h : PathElems.ShiftTuD W P P') :
    (P = P' ∧ ∀ e Y, P' ≠ W ++ e :: Y) ∨ ∃ Y, P = W ++ Y ∧ P' = W ++ .loan :: Y := by
  cases h with
  | out hn => exact .inl ⟨rfl, hn⟩
  | thru Y => exact .inr ⟨Y, rfl, rfl⟩

/-- The path of `small` corresponding to a path of `big` is unique. -/
theorem PathElems.ShiftTuD.uniq_tuD {W P₁ P₂ P' : PathElems} (h₁ : PathElems.ShiftTuD W P₁ P')
    (h₂ : PathElems.ShiftTuD W P₂ P') : P₁ = P₂ := by
  rcases h₁.eq_or_tuD with ⟨rfl, hn₁⟩ | ⟨Y₁, rfl, hP₁⟩
  · rcases h₂.eq_or_tuD with ⟨rfl, -⟩ | ⟨Y₂, -, hP₂⟩
    · rfl
    · exact absurd hP₂ (hn₁ .loan Y₂)
  · rcases h₂.eq_or_tuD with ⟨rfl, hn₂⟩ | ⟨Y₂, rfl, hP₂⟩
    · exact absurd hP₁ (hn₂ .loan Y₁)
    · rw [hP₁] at hP₂
      simp only [List.append_cancel_left_eq, List.cons.injEq, true_and] at hP₂
      rw [hP₂]

/-- **Prefixes correspond forward.** -/
theorem PathElems.ShiftTuD.prefix_tuD {W F P P' : PathElems} (hF : F <+: P)
    (h : PathElems.ShiftTuD W P P') : ∃ F', PathElems.ShiftTuD W F F' ∧ F' <+: P' := by
  cases h with
  | out hn =>
      refine ⟨F, .out fun e Y he => ?_, hF⟩
      obtain ⟨Z, rfl⟩ := hF
      exact hn e (Y ++ Z) (by rw [he]; simp)
  | thru Y =>
      by_cases hW : W <+: F
      · obtain ⟨Y₁, rfl⟩ := hW
        refine ⟨_, .thru Y₁, ?_⟩
        obtain ⟨Z, hZ⟩ := hF
        rw [List.append_assoc, List.append_cancel_left_eq] at hZ
        exact ⟨Z, by rw [← hZ]; simp⟩
      · refine ⟨F, .out (PathElems.not_thru_of_not_prefix_tuD hW), ?_⟩
        rcases List.prefix_or_prefix_of_prefix hF (List.prefix_append W Y) with h₁ | h₁
        · exact h₁.trans (List.prefix_append W _)
        · exact absurd h₁ hW

/-- **Prefixes correspond back.** -/
theorem PathElems.ShiftTuD.prefix_back_tuD {W F F' P P' : PathElems}
    (hF : PathElems.ShiftTuD W F F') (h : PathElems.ShiftTuD W P P') (hp : F' <+: P') :
    F <+: P := by
  cases hF with
  | out hnF =>
      cases h with
      | out => exact hp
      | thru Y =>
          by_cases hl : F.length ≤ W.length
          · exact (List.prefix_of_prefix_length_le hp (List.prefix_append W _)
              (by simpa using hl)).trans (List.prefix_append W Y)
          · obtain ⟨Z, hZ⟩ := hp
            exfalso
            have hW : W <+: F := List.prefix_of_prefix_length_le (List.prefix_append W _)
              ⟨Z, hZ⟩ (by simp at hl ⊢; omega)
            obtain ⟨T, rfl⟩ := hW
            cases T with
            | nil => simp at hl
            | cons e T => exact hnF e T rfl
  | thru Y₁ =>
      cases h with
      | out hn =>
          obtain ⟨Z, rfl⟩ := hp
          exact absurd (by simp) (hn .loan (Y₁ ++ Z))
      | thru Y₂ =>
          obtain ⟨Z, hZ⟩ := hp
          simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
            List.cons.injEq, true_and] at hZ
          exact ⟨Z, by rw [List.append_assoc, hZ]⟩

/-- A corresponding path relative to a prefix. -/
theorem PathElems.ShiftTuD.append_left_tuD {T P P' : PathElems} (Q : PathElems)
    (h : PathElems.ShiftTuD T P P') : PathElems.ShiftTuD (Q ++ T) (Q ++ P) (Q ++ P') := by
  cases h with
  | out hn =>
      exact .out fun e Y he => hn e Y (by simpa using he)
  | thru Y => simpa using PathElems.ShiftTuD.thru (W := Q ++ T) Y

/-- **A path of `small` ending in a dereference corresponds to one of `big`** ending in the same
    dereference, its prefix corresponding to the prefix. -/
theorem PathElems.ShiftTuD.split_deref_tuD {W S P₂ F' : PathElems}
    (h : PathElems.ShiftTuD W (S ++ .deref :: P₂) F') :
    ∃ S' P₂', F' = S' ++ .deref :: P₂' ∧ PathElems.ShiftTuD W S S' := by
  rcases h.eq_or_tuD with ⟨rfl, hn⟩ | ⟨Y, hY, rfl⟩
  · exact ⟨S, P₂, rfl, .out fun e Y he => hn e (Y ++ .deref :: P₂) (by rw [he]; simp)⟩
  · rcases List.append_eq_append_iff.mp hY with ⟨a', hW, hd⟩ | ⟨c', hS, hY'⟩
    · cases a' with
      | nil =>
          simp only [List.append_nil] at hW
          subst hW
          simp only [List.nil_append] at hd
          subst hd
          exact ⟨W ++ [.loan], P₂, by simp, by simpa using PathElems.ShiftTuD.thru (W := W) []⟩
      | cons a a'' =>
          simp only [List.cons_append, List.cons.injEq] at hd
          obtain ⟨rfl, rfl⟩ := hd
          refine ⟨S, a'' ++ .loan :: Y, by rw [hW]; simp, .out fun e Y' he => ?_⟩
          rw [he] at hW
          simp at hW
    · subst hS
      refine ⟨W ++ .loan :: c', P₂, ?_, .thru c'⟩
      rw [hY']
      simp

/-! ### The structural walk across the inserted node -/

/-- The walk passes an inserted shared loan node through `.loan`. -/
theorem Value.StructAtD.slIns_nil_tuD {lt : Bool} {x m x' : Value} {τ u : BC.Ty}
    {P Y : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (h : Value.StructAtD D lt x τ P u) (hP : P = [] ++ Y) (hr : Read x [] m)
    (hw : Write x [] (.shrLoan vis ℓ α m) x') :
    Value.StructAtD D lt x' τ ([] ++ .loan :: Y) u := by
  obtain rfl := Read.det hr (.base rfl rfl)
  rw [Write.nil_eq_tuD hw]
  simp only [List.nil_append] at hP ⊢
  subst hP
  exact .vLoan rfl (fun _ => by simp [Value.FoldedSpineAlong]) (by exact fun h => h) h

/-- **A walk of `small` through `W` is a walk of `big`** through the inserted node. -/
theorem Value.StructAtD.slIns_tuD {lt : Bool} {x : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D lt x τ P u) :
    ∀ {T Y : PathElems} {m x' : Value} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime},
      P = T ++ Y → Read x T m → Write x T (.shrLoan vis ℓ α m) x' →
      Value.StructAtD D lt x' τ (T ++ .loan :: Y) u := by
  induction h with
  | nil =>
      intro T Y m x' vis ℓ α hP hr hw
      cases T with
      | nil => exact Value.StructAtD.slIns_nil_tuD .nil hP hr hw
      | cons e T => simp at hP
  | @tyIte v s τ₀ τ₁ A₀ A₁ P hlt h₀ h₁ ih₀ ih₁ =>
      intro T Y m x' vis ℓ α hP hr hw
      cases T with
      | nil => exact Value.StructAtD.slIns_nil_tuD (.tyIte hlt h₀ h₁) hP hr hw
      | cons e T => exact .tyIte hlt (ih₀ hP hr hw) (ih₁ hP hr hw)
  | botBelow hlt =>
      intro T Y m x' vis ℓ α hP hr hw
      exact .botBelow hlt
  | tyMutLoan hlt h' ih =>
      intro T Y m x' vis ℓ α hP hr hw
      cases T with
      | nil => exact Value.StructAtD.slIns_nil_tuD (.tyMutLoan hlt h') hP hr hw
      | cons e T => exact .tyMutLoan hlt (ih hP hr hw)
  | tyShrLoan hlt h' ih =>
      intro T Y m x' vis ℓ α hP hr hw
      cases T with
      | nil => exact Value.StructAtD.slIns_nil_tuD (.tyShrLoan hlt h') hP hr hw
      | cons e T => exact .tyShrLoan hlt (ih hP hr hw)
  | tyMutLoanE h' ih =>
      intro T Y m x' vis ℓ α hP hr hw
      cases T with
      | nil => exact Value.StructAtD.slIns_nil_tuD (.tyMutLoanE h') hP hr hw
      | cons e T => exact .tyMutLoanE (ih hP hr hw)
  | tyShrLoanE h' ih =>
      intro T Y m x' vis ℓ α hP hr hw
      cases T with
      | nil => exact Value.StructAtD.slIns_nil_tuD (.tyShrLoanE h') hP hr hw
      | cons e T => exact .tyShrLoanE (ih hP hr hw)
  | tyResLoan hlt hres h' ih =>
      intro T Y m x' vis ℓ α hP hr hw
      cases T with
      | nil => exact Value.StructAtD.slIns_nil_tuD (.tyResLoan hlt hres h') hP hr hw
      | cons e T =>
          exact .tyResLoan hlt
            ((Write.headKept_tuD (lt := lt) hw fun h n hn => by
              obtain rfl := Read.det hr hn
              exact h) hlt hres)
            (ih hP hr hw)
  | @resLoanCur ℓ₁ α₀ α₁ τp w vis₁ β₀ β₁ τf τs₁ α' τ_p τ_c β' τ_f u P hlt h' ih =>
      intro T Y m x' vis ℓ α hP hr hw
      cases T with
      | nil => exact Value.StructAtD.slIns_nil_tuD (.resLoanCur hlt h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          exact .resLoanCur hlt (ih hP hr' hw')
  | @ite s b w τ_i_0 τ' τ₀ τ₁ u P h' ih =>
      intro T Y m x' vis ℓ α hP hr hw
      cases T with
      | nil => exact Value.StructAtD.slIns_nil_tuD (.ite h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          exact .ite (ih hP hr' hw')
  | @vIte s b w τ_i_0 τ' τ u P h' ih =>
      intro T Y m x' vis ℓ α hP hr hw
      cases T with
      | nil => exact Value.StructAtD.slIns_nil_tuD (.vIte h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          exact .vIte (ih hP hr' hw')
  | @vLoan v₀ w τ u P hl hsp hres h' ih =>
      intro T Y m x' vis ℓ α hP hr hw
      cases T with
      | nil => exact Value.StructAtD.slIns_nil_tuD (.vLoan hl hsp hres h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          rw [hl] at hc hc₀
          cases hc
          cases hc₀
          exact .vLoan (Value.childAt_setChildTuD_self hl)
            (fun hlt => Value.foldedSpineAlong_loan_setChildTuD (hsp hlt))
            (fun h₁ => hres (Value.isLiveRes_setChildTuD.mp h₁)) (ih hP hr' hw')
  | @box w τ u P h' ih =>
      intro T Y m x' vis ℓ α hP hr hw
      cases T with
      | nil => exact Value.StructAtD.slIns_nil_tuD (.box h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          exact .box (ih hP hr' hw')
  | @mutBorrow ℓ₁ α₀ α₁ τp0 τp w β τ_p τ_c u P h' ih =>
      intro T Y m x' vis ℓ α hP hr hw
      cases T with
      | nil => exact Value.StructAtD.slIns_nil_tuD (.mutBorrow h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          exact .mutBorrow (ih hP hr' hw')
  | @resBorrow ℓ₁ α₀ α₁ τp0 τp w α' τ_c β τ_f u P hlt h' ih =>
      intro T Y m x' vis ℓ α hP hr hw
      cases T with
      | nil => exact Value.StructAtD.slIns_nil_tuD (.resBorrow hlt h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          exact .resBorrow hlt (ih hP hr' hw')
  | @tuple ws τs i w τ u P hwi hτ h' ih =>
      intro T Y m x' vis ℓ α hP hr hw
      cases T with
      | nil => exact Value.StructAtD.slIns_nil_tuD (.tuple hwi hτ h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc hc₀
          rw [hwi] at hc hc₀
          cases hc
          cases hc₀
          exact .tuple (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwi).1) hτ
            (ih hP hr' hw')
  | @cons T₀ n cn hd τs' vs ηs ζ φ τs υs k w υ u P hwk hυ h' ih =>
      intro T Y m x' vis ℓ α hP hr hw
      cases T with
      | nil => exact Value.StructAtD.slIns_nil_tuD (.cons hwk hυ h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc hc₀
          rw [hwk] at hc hc₀
          cases hc
          cases hc₀
          exact .cons (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ
            (ih hP hr' hw')
  | @variants T₀ n cn hd τs' vs ηs ζ φ τs Vv υs k w υ u P hltV hnV hwk hυ h' ih =>
      intro T Y m x' vis ℓ α hP hr hw
      cases T with
      | nil => exact Value.StructAtD.slIns_nil_tuD (.variants hltV hnV hwk hυ h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc hc₀
          rw [hwk] at hc hc₀
          cases hc
          cases hc₀
          exact .variants hltV hnV (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ
            (ih hP hr' hw')
  | @vField T₀ n τsF vs VF τF k w υ u P hltV hwk hυ h' ih =>
      intro T Y m x' vis ℓ α hP hr hw
      cases T with
      | nil => exact Value.StructAtD.slIns_nil_tuD (.vField hltV hwk hυ h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc hc₀
          rw [hwk] at hc hc₀
          cases hc
          cases hc₀
          exact .vField hltV (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ
            (ih hP hr' hw')
  | @adt T₀ n cn hd τs' vs ηs ζ φ T_d αsT τsT k w τ u P hT hwk hτ h' ih =>
      intro T Y m x' vis ℓ α hP hr hw
      cases T with
      | nil => exact Value.StructAtD.slIns_nil_tuD (.adt hT hwk hτ h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc hc₀
          rw [hwk] at hc hc₀
          cases hc
          cases hc₀
          exact .adt hT (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hτ
            (ih hP hr' hw')

/-- The pieces of an insertion below a node, read from `big`: the child of `big` at the first
    step, `small` with its child replaced, and the insertion in the child. -/
theorem Write.slBack_cons_tuD {x x' m : Value} {e₀ : PathElem} {T : PathElems} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} (hr : Read x (e₀ :: T) m)
    (hw : Write x (e₀ :: T) (.shrLoan vis ℓ α m) x') :
    ∃ c c₀, x'.childAt e₀ = some c ∧ x = x'.setChildTuD e₀ c₀ ∧ Read c₀ T m ∧
      Write c₀ T (.shrLoan vis ℓ α m) c := by
  obtain ⟨c, c₀, hc, hwc, hx⟩ := Write.cons_tuD (Write.reverse_tuD hw hr)
  obtain ⟨c₁, hc₁, hrb⟩ := Read.cons_iff.mp hw.readback
  rw [hc] at hc₁
  cases hc₁
  refine ⟨c, c₀, hc, hx, ?_, Write.reverse_tuD hwc hrb⟩
  rw [hx] at hr
  obtain ⟨c₂, hc₂, hr'⟩ := Read.cons_iff.mp hr
  rw [Value.childAt_setChildTuD_self hc] at hc₂
  cases hc₂
  exact hr'

/-- **A walk of `big` strictly through the inserted node passes it through `.loan`, and is a walk
    of `small`** (a landing walk's type-level steps at the inserted node are steps at `m`: the
    conditional one since (R-a′), round m237A, and (F6″) the reserved-loan one since fix T;
    `hE0`: a landing walk may also run below a `⊥` type (`botBelow`) along any path,
    so the path is required to pass the inserted node through `.loan`). -/
theorem Value.StructAtD.slDel_tuD {lt : Bool} {x' : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D lt x' τ P u) :
    ∀ {T Y : PathElems} {e : PathElem} {m x : Value} {vis : Bool} {ℓ : LoanId}
      {α : Option Lifetime},
      P = T ++ e :: Y → Read x T m → Write x T (.shrLoan vis ℓ α m) x' →
      (lt = true → e = .loan) →
      e = .loan ∧ Value.StructAtD D lt x τ (T ++ Y) u := by
  induction h with
  | nil =>
      intro T Y e m x vis ℓ α hP
      simp at hP
  | tyIte hlt _ _ ih₀ ih₁ =>
      intro T Y e m x vis ℓ α hP hr hw hE0
      obtain ⟨he, hw₀⟩ := ih₀ hP hr hw hE0
      exact ⟨he, .tyIte hlt hw₀ (ih₁ hP hr hw hE0).2⟩
  | botBelow hlt =>
      intro T Y e m x vis ℓ α hP hr hw hE0
      exact ⟨hE0 hlt, .botBelow hlt⟩
  | tyMutLoan hlt h' ih =>
      intro T Y e m x vis ℓ α hP hr hw hE0
      obtain ⟨he, hw₀⟩ := ih hP hr hw hE0
      exact ⟨he, .tyMutLoan hlt hw₀⟩
  | tyShrLoan hlt h' ih =>
      intro T Y e m x vis ℓ α hP hr hw hE0
      obtain ⟨he, hw₀⟩ := ih hP hr hw hE0
      exact ⟨he, .tyShrLoan hlt hw₀⟩
  | tyMutLoanE h' ih =>
      intro T Y e m x vis ℓ α hP hr hw hE0
      obtain ⟨he, hw₀⟩ := ih hP hr hw hE0
      exact ⟨he, .tyMutLoanE hw₀⟩
  | tyShrLoanE h' ih =>
      intro T Y e m x vis ℓ α hP hr hw hE0
      obtain ⟨he, hw₀⟩ := ih hP hr hw hE0
      exact ⟨he, .tyShrLoanE hw₀⟩
  | tyResLoan hlt hres h' ih =>
      intro T Y e m x vis ℓ α hP hr hw hE0
      obtain ⟨he, hw₀⟩ := ih hP hr hw hE0
      refine ⟨he, .tyResLoan hlt ?_ hw₀⟩
      cases T with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          rw [Write.nil_eq_tuD hw] at hres
          exact hres
      | cons e₀ T =>
          exact (Write.headKept_tuD (lt := lt) (Write.reverse_tuD hw hr)
            fun h n hn => by
              obtain rfl := Read.det hw.readback hn
              exact h) hlt hres
  | @resLoanCur ℓ₁ α₀ α₁ τp w vis₁ β₀ β₁ τf τs₁ α' τ_p τ_c β' τ_f u P hlt h' ih =>
      intro T Y e m x vis ℓ α hP hr hw hE0
      cases T with
      | nil => cases Write.nil_eq_tuD hw
      | cons e₀ T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c₀, hc, rfl, hr', hw'⟩ := Write.slBack_cons_tuD hr hw
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨he, hw₀⟩ := ih hP hr' hw' hE0
          exact ⟨he, .resLoanCur hlt hw₀⟩
  | @ite s b w τ_i_0 τ' τ₀ τ₁ u P h' ih =>
      intro T Y e m x vis ℓ α hP hr hw hE0
      cases T with
      | nil => cases Write.nil_eq_tuD hw
      | cons e₀ T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c₀, hc, rfl, hr', hw'⟩ := Write.slBack_cons_tuD hr hw
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨he, hw₀⟩ := ih hP hr' hw' hE0
          exact ⟨he, .ite hw₀⟩
  | @vIte s b w τ_i_0 τ' τ u P h' ih =>
      intro T Y e m x vis ℓ α hP hr hw hE0
      cases T with
      | nil => cases Write.nil_eq_tuD hw
      | cons e₀ T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c₀, hc, rfl, hr', hw'⟩ := Write.slBack_cons_tuD hr hw
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨he, hw₀⟩ := ih hP hr' hw' hE0
          exact ⟨he, .vIte hw₀⟩
  | @box w τ u P h' ih =>
      intro T Y e m x vis ℓ α hP hr hw hE0
      cases T with
      | nil => cases Write.nil_eq_tuD hw
      | cons e₀ T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c₀, hc, rfl, hr', hw'⟩ := Write.slBack_cons_tuD hr hw
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨he, hw₀⟩ := ih hP hr' hw' hE0
          exact ⟨he, .box hw₀⟩
  | @mutBorrow ℓ₁ α₀ α₁ τp0 τp w β τ_p τ_c u P h' ih =>
      intro T Y e m x vis ℓ α hP hr hw hE0
      cases T with
      | nil => cases Write.nil_eq_tuD hw
      | cons e₀ T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c₀, hc, rfl, hr', hw'⟩ := Write.slBack_cons_tuD hr hw
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨he, hw₀⟩ := ih hP hr' hw' hE0
          exact ⟨he, .mutBorrow hw₀⟩
  | @resBorrow ℓ₁ α₀ α₁ τp0 τp w α' τ_c β τ_f u P hlt h' ih =>
      intro T Y e m x vis ℓ α hP hr hw hE0
      cases T with
      | nil => cases Write.nil_eq_tuD hw
      | cons e₀ T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c₀, hc, rfl, hr', hw'⟩ := Write.slBack_cons_tuD hr hw
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨he, hw₀⟩ := ih hP hr' hw' hE0
          exact ⟨he, .resBorrow hlt hw₀⟩
  | @vLoan v₀ w τ u P hl hsp hres h' ih =>
      intro T Y e m x vis ℓ α hP hr hw hE0
      cases T with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          obtain rfl := Write.nil_eq_tuD hw
          simp only [List.nil_append, List.cons.injEq] at hP ⊢
          obtain ⟨rfl, rfl⟩ := hP
          simp only [Value.childAt, Option.some.injEq] at hl
          subst hl
          exact ⟨rfl, h'⟩
      | cons e₀ T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c₀, hc, rfl, hr', hw'⟩ := Write.slBack_cons_tuD hr hw
          rw [hl] at hc
          cases hc
          obtain ⟨he, hw₀⟩ := ih hP hr' hw' hE0
          refine ⟨he, .vLoan (Value.childAt_setChildTuD_self hl)
            (fun hlt => Value.foldedSpineAlong_loan_setChildTuD (hsp hlt))
            (fun h₁ => hres (Value.isLiveRes_setChildTuD.mp h₁)) hw₀⟩
  | @tuple ws τs i w τ u P hwi hτ h' ih =>
      intro T Y e m x vis ℓ α hP hr hw hE0
      cases T with
      | nil => cases Write.nil_eq_tuD hw
      | cons e₀ T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c₀, hc, rfl, hr', hw'⟩ := Write.slBack_cons_tuD hr hw
          simp only [Value.childAt] at hc
          rw [hwi] at hc
          cases hc
          obtain ⟨he, hw₀⟩ := ih hP hr' hw' hE0
          exact ⟨he, .tuple (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwi).1) hτ hw₀⟩
  | @cons T₀ n cn hd τs' vs ηs ζ φ τs υs k w υ u P hwk hυ h' ih =>
      intro T Y e m x vis ℓ α hP hr hw hE0
      cases T with
      | nil => cases Write.nil_eq_tuD hw
      | cons e₀ T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c₀, hc, rfl, hr', hw'⟩ := Write.slBack_cons_tuD hr hw
          simp only [Value.childAt] at hc
          rw [hwk] at hc
          cases hc
          obtain ⟨he, hw₀⟩ := ih hP hr' hw' hE0
          exact ⟨he, .cons (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ hw₀⟩
  | @variants T₀ n cn hd τs' vs ηs ζ φ τs Vv υs k w υ u P hltV hnV hwk hυ h' ih =>
      intro T Y e m x vis ℓ α hP hr hw hE0
      cases T with
      | nil => cases Write.nil_eq_tuD hw
      | cons e₀ T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c₀, hc, rfl, hr', hw'⟩ := Write.slBack_cons_tuD hr hw
          simp only [Value.childAt] at hc
          rw [hwk] at hc
          cases hc
          obtain ⟨he, hw₀⟩ := ih hP hr' hw' hE0
          exact ⟨he, .variants hltV hnV (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ hw₀⟩
  | @vField T₀ n τsF vs VF τF k w υ u P hltV hwk hυ h' ih =>
      intro T Y e m x vis ℓ α hP hr hw hE0
      cases T with
      | nil => cases Write.nil_eq_tuD hw
      | cons e₀ T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c₀, hc, rfl, hr', hw'⟩ := Write.slBack_cons_tuD hr hw
          simp only [Value.childAt] at hc
          rw [hwk] at hc
          cases hc
          obtain ⟨he, hw₀⟩ := ih hP hr' hw' hE0
          exact ⟨he, .vField hltV (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ hw₀⟩
  | @adt T₀ n cn hd τs' vs ηs ζ φ T_d αsT τsT k w τ u P hT hwk hτ h' ih =>
      intro T Y e m x vis ℓ α hP hr hw hE0
      cases T with
      | nil => cases Write.nil_eq_tuD hw
      | cons e₀ T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c₀, hc, rfl, hr', hw'⟩ := Write.slBack_cons_tuD hr hw
          simp only [Value.childAt] at hc
          rw [hwk] at hc
          cases hc
          obtain ⟨he, hw₀⟩ := ih hP hr' hw' hE0
          exact ⟨he, .adt hT (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hτ hw₀⟩

/-- A corresponding path below a common prefix. -/
theorem PathElems.ShiftTuD.drop_left_tuD {Q T P F' : PathElems}
    (h : PathElems.ShiftTuD (Q ++ T) (Q ++ P) F') :
    ∃ P', F' = Q ++ P' ∧ PathElems.ShiftTuD T P P' := by
  rcases h.eq_or_tuD with ⟨rfl, hn⟩ | ⟨Y, hY, rfl⟩
  · exact ⟨P, rfl, .out fun e Y he => hn e Y (by rw [he]; simp)⟩
  · rw [List.append_assoc, List.append_cancel_left_eq] at hY
    subst hY
    exact ⟨T ++ .loan :: Y, by simp, .thru Y⟩

/-- **A path of `big` ending in a dereference corresponds to one of `small`** ending in the same
    dereference, its prefix corresponding to the prefix. -/
theorem PathElems.ShiftTuD.split_deref_back_tuD {W F S' P₂' : PathElems}
    (h : PathElems.ShiftTuD W F (S' ++ .deref :: P₂')) :
    ∃ S P₂, F = S ++ .deref :: P₂ ∧ PathElems.ShiftTuD W S S' := by
  rcases h.eq_or_tuD with ⟨rfl, hn⟩ | ⟨Y, rfl, hY⟩
  · exact ⟨S', P₂', rfl, .out fun e Y he => hn e (Y ++ .deref :: P₂') (by rw [he]; simp)⟩
  · rcases List.append_eq_append_iff.mp hY with ⟨a', hW, hd⟩ | ⟨c', hS, hd⟩
    · cases a' with
      | nil => simp at hd
      | cons a a'' =>
          simp only [List.cons_append, List.cons.injEq] at hd
          obtain ⟨rfl, rfl⟩ := hd
          subst hW
          refine ⟨S', a'' ++ Y, by simp, .out fun e Y' he => ?_⟩
          have := congrArg List.length he
          simp at this
    · cases c' with
      | nil => simp at hd
      | cons c c'' =>
          simp only [List.cons_append, List.cons.injEq] at hd
          obtain ⟨rfl, rfl⟩ := hd
          subst hS
          exact ⟨W ++ c'', P₂', by simp, .thru c''⟩

/-- **A prefix's corresponding path is a prefix of the canonical corresponding path.** -/
theorem PathElems.ShiftTuD.prefix_mono_tuD {W Q Q' S S' : PathElems}
    (hQ : PathElems.ShiftTuD W Q Q') (hp : Q <+: S) (hS : PathElems.ShiftTuD W S S')
    (hc : W <+: S → ∃ Y, S' = W ++ .loan :: Y) : Q' <+: S' := by
  rcases hQ.eq_or_tuD with ⟨rfl, hn⟩ | ⟨YQ, rfl, rfl⟩
  · rcases hS.eq_or_tuD with ⟨rfl, -⟩ | ⟨Y, rfl, rfl⟩
    · exact hp
    · by_cases hl : Q.length ≤ W.length
      · exact (List.prefix_of_prefix_length_le hp (List.prefix_append W Y)
          (by simpa using hl)).trans (List.prefix_append W _)
      · exfalso
        obtain ⟨T, rfl⟩ := List.prefix_of_prefix_length_le (List.prefix_append W Y) hp
          (by simp at hl ⊢; omega)
        cases T with
        | nil => simp at hl
        | cons e T => exact hn e T rfl
  · rcases hS.eq_or_tuD with ⟨hSS, hn⟩ | ⟨Y', hS₁, hS₂⟩
    · obtain ⟨Y, hY⟩ := hc ((List.prefix_append W YQ).trans hp)
      exact absurd (hSS ▸ hY) (hn .loan Y)
    · subst hS₁ hS₂
      obtain ⟨Z, hZ⟩ := hp
      rw [List.append_assoc, List.append_cancel_left_eq] at hZ
      exact ⟨Z, by rw [← hZ]; simp⟩

/-! ### Reads and spines across the inserted node -/

/-- **Reads through `W` correspond.** -/
theorem Read.slStep_tuD {x x' m y : Value} {W Y : PathElems} {e : PathElem} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} (hw : Write x W (.shrLoan vis ℓ α m) x')
    (h : Read x' (W ++ e :: Y) y) : e = .loan := by
  obtain ⟨n, hn, hY⟩ := Read.split h
  obtain rfl := Read.det hn hw.readback
  obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hY
  cases e with
  | loan => rfl
  | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- A read of `big` through the inserted node is a read of `small`. -/
theorem Read.slThru_iff_tuD {x x' m y : Value} {W Y : PathElems} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} (hr : Read x W m) (hw : Write x W (.shrLoan vis ℓ α m) x') :
    Read x (W ++ Y) y ↔ Read x' (W ++ .loan :: Y) y := by
  constructor
  · intro h
    obtain ⟨n, hn, hY⟩ := Read.split h
    obtain rfl := Read.det hn hr
    exact hw.readback.append (Read.cons_iff.mpr ⟨n, rfl, hY⟩)
  · intro h
    obtain ⟨n, hn, hY⟩ := Read.split h
    obtain rfl := Read.det hn hw.readback
    obtain ⟨c, hc, hY'⟩ := Read.cons_iff.mp hY
    simp only [Value.childAt, Option.some.injEq] at hc
    subst hc
    exact hr.append hY'

/-- **A read of `small` is one of `big` at the corresponding path**, the node kept or with the
    insertion strictly below. -/
theorem Read.slFwd_tuD {x x' m y : Value} {W P P' : PathElems} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} (hr : Read x W m) (hw : Write x W (.shrLoan vis ℓ α m) x')
    (h : Read x P y) (hP : PathElems.ShiftTuD W P P') (hW : P = W → P' ≠ W) :
    ∃ y', Read x' P' y' ∧ (y' = y ∨ ∃ Z, Z ≠ [] ∧ Write y Z (.shrLoan vis ℓ α m) y') := by
  rcases hP.eq_or_tuD with ⟨rfl, hn⟩ | ⟨Y, rfl, rfl⟩
  · have hWP : ¬ W <+: P := by
      rintro ⟨T, rfl⟩
      cases T with
      | nil => exact hW (by simp) (by simp)
      | cons e T => exact hn e T rfl
    obtain ⟨n', hn', hc⟩ := Write.read_not_below_tuD hw h hWP
    refine ⟨n', hn', ?_⟩
    rcases hc with rfl | ⟨Z, -, hZ, hwZ⟩
    · exact .inl rfl
    · exact .inr ⟨Z, hZ, hwZ⟩
  · exact ⟨y, (Read.slThru_iff_tuD hr hw).mp h, .inl rfl⟩

/-- **A read of `big` other than of the inserted node is one of `small`** at the corresponding
    path, the node kept or with the insertion strictly below. -/
theorem Read.slBack_tuD {x x' m y' : Value} {W P P' : PathElems} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} (hr : Read x W m) (hw : Write x W (.shrLoan vis ℓ α m) x')
    (h : Read x' P' y') (hP : PathElems.ShiftTuD W P P') (hW : P' ≠ W) :
    ∃ y, Read x P y ∧ (y = y' ∨ ∃ Z, Z ≠ [] ∧ Write y' Z m y) := by
  rcases hP.eq_or_tuD with ⟨rfl, hn⟩ | ⟨Y, rfl, rfl⟩
  · have hWP : ¬ W <+: P := by
      rintro ⟨T, rfl⟩
      cases T with
      | nil => exact hW (by simp)
      | cons e T => exact hn e T rfl
    obtain ⟨n', hn', hc⟩ := Write.read_not_below_tuD (Write.reverse_tuD hw hr) h hWP
    refine ⟨n', hn', ?_⟩
    rcases hc with rfl | ⟨Z, -, hZ, hwZ⟩
    · exact .inl rfl
    · exact .inr ⟨Z, hZ, hwZ⟩
  · exact ⟨y', (Read.slThru_iff_tuD hr hw).mpr h, .inl rfl⟩

/-- A read of `big` other than of the inserted node has a corresponding path of `small`. -/
theorem Read.slExists_tuD {x x' m y' : Value} {W P' : PathElems} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} (hw : Write x W (.shrLoan vis ℓ α m) x') (h : Read x' P' y') :
    ∃ P, PathElems.ShiftTuD W P P' := by
  by_cases hP : ∃ e Y, P' = W ++ e :: Y
  · obtain ⟨e, Y, rfl⟩ := hP
    obtain ⟨n, hn, hY⟩ := Read.split h
    obtain rfl := Read.det hn hw.readback
    obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hY
    cases e with
    | loan => exact ⟨_, .thru Y⟩
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  · push Not at hP
    exact ⟨P', .out hP⟩

/-- **Folded spines correspond forward.** -/
theorem Value.FoldedSpineAlong.slFwd_tuD {x x' m : Value} {W P P' : PathElems} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m)
    (hw : Write x W (.shrLoan vis ℓ α m) x') (h : x.FoldedSpineAlong P)
    (hP : PathElems.ShiftTuD W P P') : x'.FoldedSpineAlong P' := by
  rcases hP.eq_or_tuD with ⟨rfl, hn⟩ | ⟨Y, rfl, rfl⟩
  · exact h.write_tuD hw hn
  · obtain ⟨h₁, h₂⟩ := (Value.FoldedSpineAlong.append_iff_tuD hr).mp h
    refine (Value.FoldedSpineAlong.append_iff_tuD hw.readback).mpr
      ⟨h₁.write_tuD hw fun e Y he => by simp at he, ?_⟩
    simpa [Value.FoldedSpineAlong] using h₂

/-- **Folded spines correspond back.** -/
theorem Value.FoldedSpineAlong.slBack_tuD {x x' m : Value} {W P P' : PathElems} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m)
    (hw : Write x W (.shrLoan vis ℓ α m) x') (h : x'.FoldedSpineAlong P')
    (hP : PathElems.ShiftTuD W P P') : x.FoldedSpineAlong P := by
  rcases hP.eq_or_tuD with ⟨rfl, hn⟩ | ⟨Y, rfl, rfl⟩
  · exact h.write_tuD (Write.reverse_tuD hw hr) hn
  · obtain ⟨h₁, h₂⟩ := (Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp h
    refine (Value.FoldedSpineAlong.append_iff_tuD hr).mpr
      ⟨h₁.write_tuD (Write.reverse_tuD hw hr) fun e Y he => by simp at he, ?_⟩
    simpa [Value.FoldedSpineAlong] using h₂

/-- A landing walk along the empty path only reads whether its node is a live reservation (F6″: an `∅` type-level loan layer is passed by `tyMutLoan` /
    `tyShrLoan` in the landing reading). -/
theorem Value.StructAtD.nil_transfer_tuD {a b : Value} {τ u : BC.Ty}
    {P : PathElems} (h : Value.StructAtD D true a τ P u) (hP : P = [])
    (hres : ¬ a.HoldsLiveRes → ¬ b.HoldsLiveRes) :
    Value.StructAtD D true b τ [] u := by
  induction h with
  | nil => exact .nil
  | tyIte hlt _ _ ih₀ ih₁ => exact .tyIte hlt (ih₀ hP hres) (ih₁ hP hres)
  | botBelow hlt => exact .botBelow hlt
  | tyMutLoan hlt _ ih => exact .tyMutLoan hlt (ih hP hres)
  | tyShrLoan hlt _ ih => exact .tyShrLoan hlt (ih hP hres)
  | tyMutLoanE _ ih => exact .tyMutLoan rfl (ih hP hres)
  | tyShrLoanE _ ih => exact .tyShrLoan rfl (ih hP hres)
  | tyResLoan hlt hr _ ih => exact .tyResLoan hlt (hres hr) (ih hP hres)
  | resLoanCur => simp at hP
  | resBorrow => simp at hP
  | ite => simp at hP
  | vIte => simp at hP
  | vLoan => simp at hP
  | box => simp at hP
  | mutBorrow => simp at hP
  | tuple => simp at hP
  | cons => simp at hP
  | variants  => simp at hP
  | vField => simp at hP
  | adt => simp at hP

/-- **A landing walk whose last step enters the loan child of a node not a live reservation stops
    at that node.** -/
theorem Value.StructAtD.trunc_loan_tuD {x : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D true x τ P u) :
    ∀ {S : PathElems} {n : Value}, P = S ++ [.loan] → Read x S n →
      ¬ n.IsLiveRes → Value.StructAtD D true x τ S u := by
  induction h with
  | nil =>
      intro S n hP
      simp at hP
  | tyIte hlt _ _ ih₀ ih₁ =>
      intro S n hP hr hnl
      exact .tyIte hlt (ih₀ hP hr hnl) (ih₁ hP hr hnl)
  | botBelow hlt =>
      intro S n hP hr hnl
      exact .botBelow hlt
  | tyMutLoan hlt _ ih =>
      intro S n hP hr hnl
      exact .tyMutLoan hlt (ih hP hr hnl)
  | tyShrLoan hlt _ ih =>
      intro S n hP hr hnl
      exact .tyShrLoan hlt (ih hP hr hnl)
  | tyMutLoanE _ ih =>
      intro S n hP hr hnl
      exact .tyMutLoanE (ih hP hr hnl)
  | tyShrLoanE _ ih =>
      intro S n hP hr hnl
      exact .tyShrLoanE (ih hP hr hnl)
  | tyResLoan hlt hres _ ih =>
      intro S n hP hr hnl
      exact .tyResLoan hlt hres (ih hP hr hnl)
  | resLoanCur hlt h' ih =>
      intro S n hP hr hnl
      cases S with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          exact absurd trivial hnl
      | cons e S =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .resLoanCur hlt (ih hP hr' hnl)
  | resBorrow hlt h' ih =>
      intro S n hP hr hnl
      cases S with
      | nil => simp at hP
      | cons e S =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .resBorrow hlt (ih hP hr' hnl)
  | ite h' ih =>
      intro S n hP hr hnl
      cases S with
      | nil => simp at hP
      | cons e S =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .ite (ih hP hr' hnl)
  | vIte h' ih =>
      intro S n hP hr hnl
      cases S with
      | nil => simp at hP
      | cons e S =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .vIte (ih hP hr' hnl)
  | vLoan hl hsp hres h' ih =>
      intro S n hP hr hnl
      cases S with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at hP
          obtain ⟨-, rfl⟩ := hP
          obtain rfl := Read.det hr (.base rfl rfl)
          exact h'.nil_transfer_tuD rfl fun h₁ h₂ =>
            h₁ (Value.holdsLiveRes_of_loanChild hl hnl h₂)
      | cons e S =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          rw [hl] at hc
          cases hc
          exact .vLoan hl hsp hres (ih hP hr' hnl)
  | box h' ih =>
      intro S n hP hr hnl
      cases S with
      | nil => simp at hP
      | cons e S =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .box (ih hP hr' hnl)
  | mutBorrow h' ih =>
      intro S n hP hr hnl
      cases S with
      | nil => simp at hP
      | cons e S =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .mutBorrow (ih hP hr' hnl)
  | tuple hwi hτ h' ih =>
      intro S n hP hr hnl
      cases S with
      | nil => simp at hP
      | cons e S =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc
          rw [hwi] at hc
          cases hc
          exact .tuple hwi hτ (ih hP hr' hnl)
  | cons hwk hυ h' ih =>
      intro S n hP hr hnl
      cases S with
      | nil => simp at hP
      | cons e S =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc
          rw [hwk] at hc
          cases hc
          exact .cons hwk hυ (ih hP hr' hnl)
  | variants hltV hnV hwk hυ h' ih =>
      intro S n hP hr hnl
      cases S with
      | nil => simp at hP
      | cons e S =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc
          rw [hwk] at hc
          cases hc
          exact .variants hltV hnV hwk hυ (ih hP hr' hnl)
  | vField hltV hwk hυ h' ih =>
      intro S n hP hr hnl
      cases S with
      | nil => simp at hP
      | cons e S =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc
          rw [hwk] at hc
          cases hc
          exact .vField hltV hwk hυ (ih hP hr' hnl)
  | adt hT hwk hτ h' ih =>
      intro S n hP hr hnl
      cases S with
      | nil => simp at hP
      | cons e S =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc
          rw [hwk] at hc
          cases hc
          exact .adt hT hwk hτ (ih hP hr' hnl)

/-- **Walks correspond forward** (`hcan`: a crossing walk ending at the inserted node's position
    corresponds to the canonical path, through the inserted node; F6″, it may end there through an
    `∅` type-level loan layer, which the inserted node, having a loan child, does not pass; a
    landing walk ending there is truncated, `Value.StructAtD.trunc_loan_tuD`). -/
theorem Value.StructAtD.slFwd_tuD {lt : Bool} {x x' m : Value} {τ u : BC.Ty}
    {T P P' : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} (hr : Read x T m)
    (hw : Write x T (.shrLoan vis ℓ α m) x') (h : Value.StructAtD D lt x τ P u)
    (hP : PathElems.ShiftTuD T P P') (hcan : P = T → P' ≠ T ∨ lt = true) :
    Value.StructAtD D lt x' τ P' u := by
  rcases hP.eq_or_tuD with ⟨rfl, hn⟩ | ⟨Y, rfl, rfl⟩
  · by_cases hPT : P = T
    · subst hPT
      rcases hcan rfl with hne | rfl
      · exact absurd rfl hne
      · exact (h.slIns_tuD (T := P) (Y := []) (by simp) hr hw).trunc_loan_tuD rfl hw.readback
          (by exact fun h => h)
    · exact h.write_tuD hw hn (fun hT _ _ => absurd hT.symm hPT) fun _ hx n hn' => by
        obtain rfl := Read.det hr hn'
        exact hx
  · exact h.slIns_tuD rfl hr hw

/-- **Walks correspond back** (`hE0`: a landing walk's path passes the inserted node through
    `.loan`). -/
theorem Value.StructAtD.slBack_tuD {lt : Bool} {x x' m : Value} {τ u : BC.Ty}
    {T P' : PathElems} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} (hr : Read x T m)
    (hw : Write x T (.shrLoan vis ℓ α m) x') (h : Value.StructAtD D lt x' τ P' u)
    (hE0 : lt = true → ∀ e Y, P' = T ++ e :: Y → e = .loan) :
    ∃ P, PathElems.ShiftTuD T P P' ∧ Value.StructAtD D lt x τ P u := by
  by_cases hP : ∃ e Y, P' = T ++ e :: Y
  · obtain ⟨e, Y, rfl⟩ := hP
    obtain ⟨rfl, h'⟩ := h.slDel_tuD rfl hr hw fun hlt => hE0 hlt e Y rfl
    exact ⟨_, .thru Y, h'⟩
  · push Not at hP
    refine ⟨P', .out hP, h.write_tuD (Write.reverse_tuD hw hr) hP (fun _ n hn => ?_)
      fun _ hx n hn => by
        obtain rfl := Read.det hw.readback hn
        exact hx⟩
    obtain rfl := Read.det hn hw.readback
    exact fun _ h => h

/-- A crossing walk along a nonempty path leaves its node through a child. -/
theorem Value.StructAtD.child_of_ne_nil_tuD {n : Value} {τ u : BC.Ty}
    {P : PathElems} (h : Value.StructAtD D false n τ P u) (hP : P ≠ []) :
    ∃ e c, n.childAt e = some c := by
  induction h with
  | nil => exact absurd rfl hP
  | tyIte hlt => cases hlt
  | botBelow hlt => cases hlt
  | tyMutLoan hlt => cases hlt
  | tyShrLoan hlt => cases hlt
  | tyMutLoanE _ ih => exact ih hP
  | tyShrLoanE _ ih => exact ih hP
  | tyResLoan hlt => cases hlt
  | resLoanCur hlt => cases hlt
  | resBorrow hlt => cases hlt
  | ite => exact ⟨.ifThenElse, _, rfl⟩
  | vIte => exact ⟨.ifThenElse, _, rfl⟩
  | vLoan hl => exact ⟨.loan, _, hl⟩
  | box => exact ⟨.deref, _, rfl⟩
  | mutBorrow => exact ⟨.deref, _, rfl⟩
  | tuple hwi => exact ⟨.field _, _, hwi⟩
  | cons hwk => exact ⟨.field _, _, hwk⟩
  | variants hltV hnV hwk => exact ⟨.field _, _, hwk⟩
  | vField hltV hwk => exact ⟨.field _, _, hwk⟩
  | adt _ hwk => exact ⟨.field _, _, hwk⟩

/-- **A crossing walk leaves a loan node folded spines pass through its loan child.** -/
theorem Value.StructAtD.spineLoan_inv_tuD {n : Value} {τ u : BC.Ty} {a : PathElem}
    {P : PathElems} (h : Value.StructAtD D false n τ (a :: P) u)
    (hs : n.FoldedSpineAlong [.loan]) :
    a = .loan ∧ ¬ n.IsLiveRes ∧
      ∃ d, n.childAt .loan = some d ∧ Value.StructAtD D false d τ P u := by
  generalize hQ : a :: P = Q at h
  induction h with
  | nil => cases hQ
  | tyIte hlt => cases hlt
  | botBelow hlt => cases hlt
  | tyMutLoan hlt => cases hlt
  | tyShrLoan hlt => cases hlt
  | tyMutLoanE _ ih =>
      obtain ⟨h₁, h₂, d, hd, hwd⟩ := ih hs hQ
      exact ⟨h₁, h₂, d, hd, .tyMutLoanE hwd⟩
  | tyShrLoanE _ ih =>
      obtain ⟨h₁, h₂, d, hd, hwd⟩ := ih hs hQ
      exact ⟨h₁, h₂, d, hd, .tyShrLoanE hwd⟩
  | tyResLoan hlt => cases hlt
  | resLoanCur hlt => cases hlt
  | resBorrow hlt => cases hlt
  | ite => simp [Value.FoldedSpineAlong] at hs
  | vIte => simp [Value.FoldedSpineAlong] at hs
  | vLoan hl _ hres h' =>
      cases hQ
      exact ⟨rfl, hres, _, hl, h'⟩
  | box => simp [Value.FoldedSpineAlong] at hs
  | mutBorrow => simp [Value.FoldedSpineAlong] at hs
  | tuple => simp [Value.FoldedSpineAlong] at hs
  | cons => simp [Value.FoldedSpineAlong] at hs
  | variants  => simp [Value.FoldedSpineAlong] at hs
  | vField => simp [Value.FoldedSpineAlong] at hs
  | adt => simp [Value.FoldedSpineAlong] at hs

/-- **A typing anchor is kept by a write not strictly above it** (at it or below it, or elsewhere);
    the node at the anchor is the new one read there. -/
theorem Value.TypeAnchor.write_notThru_tuD {root root' x v v' : Value} {W Q : PathElems}
    {τ : BC.Ty} (h : root.TypeAnchor D Q v τ) (hw : Write root W x root')
    (hQ : ∀ e Y, Q ≠ W ++ e :: Y) (hv' : Read root' Q v')
    (hxH : x.HoldsLiveRes → ∀ n, Read root W n → n.HoldsLiveRes := by
      intro h; simp [Value.HoldsLiveRes] at h) : root'.TypeAnchor D Q v' τ := by
  obtain ⟨Q₀, hsp, -, hcase⟩ := h
  have hW₀ : ¬ W <+: Q₀ := by
    rintro ⟨T, rfl⟩
    rcases hcase with ⟨k, -, -, -, -, -, -, -, -, -, -, rfl, -⟩ | ⟨-, -, -, -, -, rfl, -⟩ |
        ⟨-, -, -, -, -, -, rfl, -⟩
    · cases T with
      | nil => exact hQ (.field k) [] (by simp)
      | cons e T => exact hQ e (T ++ [.field k]) (by simp)
    · cases T with
      | nil => exact hQ .loan [] (by simp)
      | cons e T => exact hQ e (T ++ [.loan]) (by simp)
    · cases T with
      | nil => exact hQ .loan [.loan] (by simp)
      | cons e T => exact hQ e (T ++ [.loan, .loan]) (by simp)
  have hsp' : root'.FoldedSpineAlong Q₀ :=
    Value.FoldedSpineAlong.write_tuD hsp hw fun e Y he => hW₀ ⟨e :: Y, he.symm⟩
  refine ⟨Q₀, hsp', hv', ?_⟩
  rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrK, hT, hτ⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hrB, hτe⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hrL, hcs, hτe⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hw hrK hW₀
    obtain ⟨vs', rfl⟩ : ∃ vs', n' = .adt T n false (some (αs, θ₀)) τs vs' ηs ζ φ := by
      rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
      · exact ⟨vs, rfl⟩
      · exact Write.adt_fwd_tuD hwZ hZ
    exact .inl ⟨k, T, n, αs, θ₀, τs, vs', ηs, ζ, φ, T_d, rfl, hrn', hT, hτ⟩
  · obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hw hrB hW₀
    obtain ⟨c', rfl⟩ : ∃ c', n' = .activatedResBorrow α τ_p β τ_f c' := by
      rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
      · exact ⟨c, rfl⟩
      · exact Write.arb_fwd_tuD hwZ hZ
    exact .inr (.inl ⟨α, τ_p, β, τ_f, c', rfl, hrn', hτe⟩)
  · obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hw hrL hW₀
    obtain ⟨c₁, rfl, hc₁, hl₁⟩ : ∃ c₁, n' = .activatedResLoan α τ_p τ_c β τ_f c₁ ∧
        c₁.FoldedSpineAlong [.loan] ∧ ¬ c₁.HoldsLiveRes := by
      rcases hn' with rfl | ⟨Z, hWZ, hZ, hwZ⟩
      · exact ⟨c, rfl, hcs, hτe.1⟩
      · cases Z with
        | nil => exact absurd rfl hZ
        | cons e Z =>
            obtain ⟨c₀, c', hc, hwc, rfl⟩ := Write.cons_tuD hwZ
            cases e with
            | loan =>
                simp only [Value.childAt, Option.some.injEq] at hc
                subst hc
                refine ⟨c', rfl, ?_⟩
                cases Z with
                | nil => exact absurd (by rw [hWZ]; simp) (hQ .loan [])
                | cons e₁ Z =>
                    refine ⟨(Write.foldedSpineAlong_single hwc .loan).mpr hcs,
                      fun h => hτe.1 (Write.holdsLiveRes_back hwc (fun hx n hn => ?_) h)⟩
                    refine hxH hx n ?_
                    rw [hWZ]
                    exact hrL.append (Read.cons_iff.mpr ⟨_, rfl, hn⟩)
            | var | deref | field | cycle | bot | ifThenElse => simp [Value.childAt] at hc
    exact .inr (.inr ⟨α, τ_p, τ_c, β, τ_f, c₁, rfl, hrn', hc₁, hl₁, hτe.2⟩)

/-! ### Anchored walks across the inserted node -/

/-- Proof-only: a typing anchor of `root` at `Q` and a walk from its node along `P` to `u`. -/
def Value.AnchoredWalkTuD (D : BC.DeclCtx) (lt : Bool) (root : Value) (Q P : PathElems)
    (u : BC.Ty) : Prop :=
  ∃ x τ, root.TypeAnchor D Q x τ ∧ Value.StructAtD D lt x τ P u

/-- Proof-only: anchor positions `Q` of `small` and `Q'` of `big` (walk `P'` of `big`)
    correspond: along the path map, or (E2, the inserted node the child of an activated reserved
    loan) at the same position `W ++ [loan]`, the walk of `big` passing the node `m` first. -/
def PathElems.SlQRelTuD (W Q Q' P' : PathElems) : Prop :=
  PathElems.ShiftTuD W Q Q' ∨
    (Q' = Q ∧ Q = W ++ [.loan] ∧ (∃ Z, W = Z ++ [.loan]) ∧ ∃ P'', P' = .loan :: P'')

/-- A write's node at an anchor: the anchor of an activated reserved loan two loan steps below
    `Z`, when the write's position `W` is strictly between. -/
theorem PathElems.anchorIrregular_tuD {root : Value} {τ : BC.Ty} {Q₀ Q W : PathElems}
    {e : PathElem} {Y : PathElems}
    (hcase : (∃ (k : Nat) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
        (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime)
        (φ : Bool) (T_d : BC.TypeDecl),
        Q = Q₀ ++ [.field k] ∧ Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
        D.HasTypeDecl T T_d ∧ (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some τ) ∨
     (∃ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
        (c : Value),
        Q = Q₀ ++ [.loan] ∧ Read root Q₀ (.activatedResBorrow α τ_p β τ_f c) ∧
        τ = .mutBorrow β τ_f τ_p) ∨
     (∃ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
        (c : Value),
        Q = Q₀ ++ [.loan, .loan] ∧ Read root Q₀ (.activatedResLoan α τ_p τ_c β τ_f c) ∧
        c.FoldedSpineAlong [.loan] ∧ ¬ c.HoldsLiveRes ∧ τ = τ_f))
    (hQ : Q = W ++ e :: Y) (hZW : Q₀ <+: W) (hne : Q₀ ≠ W) :
    W = Q₀ ++ [.loan] ∧ Q = W ++ [.loan] ∧ ∃ (α : Option Lifetime) (τ_p τ_c : BC.Ty)
      (β : Option Lifetime) (c : Value), Read root Q₀ (.activatedResLoan α τ_p τ_c β τ c) ∧
      c.FoldedSpineAlong [.loan] ∧ ¬ c.HoldsLiveRes := by
  obtain ⟨T, rfl⟩ := hZW
  have hT : T ≠ [] := by
    rintro rfl
    exact hne (by simp)
  rcases hcase with ⟨k, -, -, -, -, -, -, -, -, -, -, rfl, -⟩ | ⟨-, -, -, -, -, rfl, -⟩ |
      ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hrL, hcs, hcl, rfl⟩
  · simp only [List.append_assoc, List.append_cancel_left_eq] at hQ
    have := congrArg List.length hQ
    simp at this
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hT
  · simp only [List.append_assoc, List.append_cancel_left_eq] at hQ
    have := congrArg List.length hQ
    simp at this
    exact absurd (List.eq_nil_of_length_eq_zero (by omega)) hT
  · simp only [List.append_assoc, List.append_cancel_left_eq] at hQ
    have hl := congrArg List.length hQ
    simp at hl
    cases T with
    | nil => exact absurd rfl hT
    | cons t T =>
        cases T with
        | cons t' T => simp at hl; omega
        | nil =>
            cases Y with
            | cons y Y =>
                simp at hl
                omega
            | nil =>
                simp only [List.cons_append, List.nil_append, List.cons.injEq,
                  and_true] at hQ
                obtain ⟨rfl, rfl⟩ := hQ
                exact ⟨rfl, by simp, α, τ_p, τ_c, β, c, hrL, hcs, hcl⟩

/-- **An anchored walk of `small` is one of `big`** ending at a given corresponding path. -/
theorem Value.AnchoredWalkTuD.slFwd_tuD {lt : Bool} {x x' m : Value} {W Q P F' : PathElems}
    {u : BC.Ty} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m)
    (hw : Write x W (.shrLoan vis ℓ α m) x') (h : x.AnchoredWalkTuD D lt Q P u)
    (hF : PathElems.ShiftTuD W (Q ++ P) F') (hcan : Q ++ P = W → F' ≠ W ∨ lt = true) :
    ∃ Q' P', F' = Q' ++ P' ∧ x'.AnchoredWalkTuD D lt Q' P' u ∧ PathElems.SlQRelTuD W Q Q' P' := by
  obtain ⟨n, τ, hanc, hwk⟩ := h
  by_cases hQ : ∃ e Y, Q = W ++ e :: Y
  · obtain ⟨e, Y, hQe⟩ := hQ
    obtain ⟨Q₀, hsp, hrQ, hcase⟩ := hanc
    have hQ₀Q : Q₀ <+: Q := by
      rcases hcase with ⟨k, -, -, -, -, -, -, -, -, -, -, rfl, -⟩ | ⟨-, -, -, -, -, rfl, -⟩ |
          ⟨-, -, -, -, -, -, rfl, -⟩
      · exact List.prefix_append _ _
      · exact List.prefix_append _ _
      · exact List.prefix_append _ _
    have hFe : F' = W ++ .loan :: (e :: Y ++ P) := by
      rcases hF.eq_or_tuD with ⟨hEq, hn⟩ | ⟨Y', hY', rfl⟩
      · exact absurd (by rw [← hEq, hQe]; simp) (hn e (Y ++ P))
      · rw [hQe, List.append_assoc, List.append_cancel_left_eq] at hY'
        rw [← hY']
    by_cases hZ : W <+: Q₀
    · obtain ⟨YZ, rfl⟩ := hZ
      refine ⟨W ++ .loan :: e :: Y, P, by rw [hFe]; simp, ⟨n, τ, ⟨W ++ .loan :: YZ,
        Value.FoldedSpineAlong.slFwd_tuD hr hw hsp (.thru YZ),
        (Read.slThru_iff_tuD hr hw).mp (hQe ▸ hrQ), ?_⟩, hwk⟩, .inl (hQe ▸ .thru (e :: Y))⟩
      rcases hcase with ⟨k, T, n₀, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, hk, hrK, hT, hτ⟩ |
          ⟨α₁, τ_p, β, τ_f, c, hk, hrB, hτe⟩ | ⟨α₁, τ_p, τ_c, β, τ_f, c, hk, hrL, hcs, hτe⟩
      · refine .inl ⟨k, T, n₀, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, ?_,
          (Read.slThru_iff_tuD hr hw).mp hrK, hT, hτ⟩
        rw [hQe] at hk
        simp only [List.append_assoc, List.append_cancel_left_eq] at hk
        simp [hk]
      · refine .inr (.inl ⟨α₁, τ_p, β, τ_f, c, ?_, (Read.slThru_iff_tuD hr hw).mp hrB, hτe⟩)
        rw [hQe] at hk
        simp only [List.append_assoc, List.append_cancel_left_eq] at hk
        simp [hk]
      · refine .inr (.inr ⟨α₁, τ_p, τ_c, β, τ_f, c, ?_, (Read.slThru_iff_tuD hr hw).mp hrL, hcs,
          hτe⟩)
        rw [hQe] at hk
        simp only [List.append_assoc, List.append_cancel_left_eq] at hk
        simp [hk]
    · -- the irregular edge: `Q₀ < W < Q`, an activated reserved loan holding `m`
      have hZW : Q₀ <+: W := by
        rcases List.prefix_or_prefix_of_prefix hQ₀Q (hQe ▸ List.prefix_append W _) with h' | h'
        · exact h'
        · exact absurd h' hZ
      have hne : Q₀ ≠ W := fun he => hZ (he ▸ List.prefix_refl _)
      obtain ⟨hWZ, hQW, α₁, τ_p, τ_c, β, c, hrL, hcs, hcl⟩ :=
        PathElems.anchorIrregular_tuD hcase hQe hZW hne
      subst hQW
      have hcm : c = m := by
        rw [hWZ] at hr
        obtain ⟨n₁, hn₁, hm⟩ := Read.split hr
        obtain rfl := Read.det hn₁ hrL
        obtain ⟨c₁, hc₁, hm'⟩ := Read.cons_iff.mp hm
        simp only [Value.childAt, Option.some.injEq] at hc₁
        subst hc₁
        exact (Read.det hm' (.base rfl rfl)).symm
      rw [hcm] at hrL hcs hcl
      obtain ⟨d, hd⟩ : ∃ d, m.childAt .loan = some d := by
        obtain ⟨-, d, hd, -⟩ := Value.foldedSpineAlong_cons_iff.mp hcs
        exact ⟨d, hd⟩
      have hnd : m.childAt .loan = some n := by
        obtain ⟨n₁, hn₁, hm⟩ := Read.split hrQ
        obtain rfl := Read.det hn₁ hr
        obtain ⟨c₁, hc₁, hm'⟩ := Read.cons_iff.mp hm
        rw [hc₁, Read.det hm' (.base rfl rfl)]
      obtain ⟨rfl, rfl⟩ : e = .loan ∧ Y = [] := by
        simpa using hQe.symm
      have hARL : Read x' Q₀ (.activatedResLoan α₁ τ_p τ_c β τ (.shrLoan vis ℓ α m)) := by
        rw [hWZ] at hw hr
        obtain ⟨n₁, n₁', hn₁, hw₁, hw₂⟩ := Write.split hw
        obtain rfl := Read.det hn₁ hrL
        obtain ⟨c₀, c', hc₀, hwc, rfl⟩ := Write.cons_tuD hw₁
        rw [Write.nil_eq_tuD hwc] at hw₂
        exact hw₂.readback
      refine ⟨W ++ [.loan], .loan :: P, by rw [hFe]; simp, ⟨m, τ, ⟨Q₀,
        hsp.write_tuD hw fun e' Y' he => ?_, (Read.slThru_iff_tuD (Y := []) hr hw).mp
          (by simpa using hr), .inr (.inr ⟨α₁, τ_p, τ_c, β, τ, .shrLoan vis ℓ α m, by simp [hWZ],
          hARL, by simp [Value.FoldedSpineAlong], hcl, rfl⟩)⟩,
          .vLoan hnd (fun _ => hcs) (fun h => hcl h.holds) hwk⟩,
        .inr ⟨rfl, rfl, ⟨Q₀, hWZ⟩, P, rfl⟩⟩
      have := congrArg List.length he
      rw [hWZ] at this
      simp at this
  · push Not at hQ
    have hrQ : Read x Q n := by
      obtain ⟨_, _, h, _⟩ := hanc
      exact h
    by_cases hQW : Q <+: W
    · obtain ⟨T, rfl⟩ := hQW
      obtain ⟨n₁, n₁', hn₁, hw₁, hw₂⟩ := Write.split hw
      obtain rfl := Read.det hn₁ hrQ
      obtain ⟨n₂, hn₂, hrT⟩ := Read.split hr
      obtain rfl := Read.det hn₂ hrQ
      obtain ⟨P'', rfl, hP''⟩ := hF.drop_left_tuD
      exact ⟨Q, P'', rfl, ⟨n₁', τ, hanc.write_notThru_tuD hw hQ hw₂.readback
          fun h n hn => Read.det hr hn ▸ h,
        Value.StructAtD.slFwd_tuD hrT hw₁ hwk hP''
          fun hPT => (hcan (by rw [hPT])).imp (fun h hP'' => h (by rw [hP''])) id⟩,
        .inl (.out hQ)⟩
    · have hWQ : ¬ W <+: Q := by
        rintro ⟨T, rfl⟩
        cases T with
        | nil => exact hQW (by simp)
        | cons e T => exact hQ e T rfl
      have hWF : ¬ W <+: Q ++ P := by
        intro h'
        rcases List.prefix_or_prefix_of_prefix h' (List.prefix_append Q P) with h₁ | h₁
        · exact hWQ h₁
        · exact hQW h₁
      rcases hF.eq_or_tuD with ⟨rfl, -⟩ | ⟨Y, hY, -⟩
      · obtain ⟨n', hn', hc⟩ := Write.read_not_below_tuD hw hrQ hWQ
        rcases hc with rfl | ⟨Z, hWZ, -, -⟩
        · exact ⟨Q, P, rfl, ⟨n', τ, hanc.write_notThru_tuD hw hQ hn'
            fun h n hn => Read.det hr hn ▸ h, hwk⟩, .inl (.out hQ)⟩
        · exact absurd ⟨Z, hWZ.symm⟩ hQW
      · exact absurd ⟨Y, hY.symm⟩ hWF

/-- **An anchored walk of `big` is one of `small`** at the corresponding path (E2 at the edge below an activated reserved loan: only a crossing walk, `m` a loan node
    folded spines pass or without a child). -/
theorem Value.AnchoredWalkTuD.slBack_tuD {lt : Bool} {x x' m : Value} {W Q' P' : PathElems}
    {u : BC.Ty} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m)
    (hw : Write x W (.shrLoan vis ℓ α m) x') (h : x'.AnchoredWalkTuD D lt Q' P' u)
    (hE0 : lt = true → ∀ e Y, Q' ++ P' = W ++ e :: Y → e = .loan)
    (hE2 : ∀ Z, W = Z ++ [.loan] → (∃ (α₁ : Option Lifetime) (τ_p τ_c : BC.Ty)
        (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
        Read x Z (.activatedResLoan α₁ τ_p τ_c β τ_f c)) →
      lt = false ∧ (m.FoldedSpineAlong [.loan] ∨ ∀ e, m.childAt e = none) ∧ P' ≠ []) :
    ∃ Q P, x.AnchoredWalkTuD D lt Q P u ∧ PathElems.ShiftTuD W (Q ++ P) (Q' ++ P') ∧
      PathElems.SlQRelTuD W Q Q' P' := by
  obtain ⟨n', τ, hanc, hwk⟩ := h
  have hrQ' : Read x' Q' n' := by
    obtain ⟨_, _, h, _⟩ := hanc
    exact h
  have hwr := Write.reverse_tuD hw hr
  by_cases hQ : ∃ e Y, Q' = W ++ e :: Y
  · obtain ⟨e, Y, hQe⟩ := hQ
    obtain ⟨Z', hsp', -, hcase⟩ := hanc
    have hZ'Q : Z' <+: Q' := by
      rcases hcase with ⟨k, -, -, -, -, -, -, -, -, -, -, rfl, -⟩ | ⟨-, -, -, -, -, rfl, -⟩ |
          ⟨-, -, -, -, -, -, rfl, -⟩
      · exact List.prefix_append _ _
      · exact List.prefix_append _ _
      · exact List.prefix_append _ _
    obtain ⟨kZ, hrZ'⟩ : ∃ k, Read x' Z' k := by
      rcases hcase with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h₁, _⟩ | ⟨_, _, _, _, _, _, h₁, _⟩ |
          ⟨_, _, _, _, _, _, _, h₁, _⟩
      · exact ⟨_, h₁⟩
      · exact ⟨_, h₁⟩
      · exact ⟨_, h₁⟩
    by_cases hZ : ∃ e Y, Z' = W ++ e :: Y
    · obtain ⟨Q, hQs⟩ := Read.slExists_tuD hw hrQ'
      obtain ⟨Z, hZs⟩ := Read.slExists_tuD hw hrZ'
      rcases hQs.eq_or_tuD with ⟨-, hn⟩ | ⟨YQ, rfl, hYQ⟩
      · exact absurd hQe (hn e Y)
      rcases hZs.eq_or_tuD with ⟨-, hn⟩ | ⟨YZ, rfl, hYZ⟩
      · obtain ⟨e', Y', he'⟩ := hZ
        exact absurd he' (hn e' Y')
      subst hYQ hYZ
      have hsuf : ∀ s, W ++ PathElem.loan :: YQ = W ++ PathElem.loan :: YZ ++ s →
          W ++ YQ = W ++ YZ ++ s := fun s hs => by
        simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
          List.cons.injEq, true_and] at hs ⊢
        exact hs
      refine ⟨W ++ YQ, P', ⟨n', τ, ⟨W ++ YZ, Value.FoldedSpineAlong.slBack_tuD hr hw hsp'
        (.thru YZ), (Read.slThru_iff_tuD hr hw).mpr hrQ', ?_⟩, hwk⟩, by
          simpa using PathElems.ShiftTuD.thru (W := W) (YQ ++ P'), .inl (.thru YQ)⟩
      rcases hcase with ⟨k, T, n₀, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, hk, hrK, hT, hτ⟩ |
          ⟨α₁, τ_p, β, τ_f, c, hk, hrB, hτe⟩ | ⟨α₁, τ_p, τ_c, β, τ_f, c, hk, hrL, hcs, hτe⟩
      · exact .inl ⟨k, T, n₀, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, hsuf _ hk,
          (Read.slThru_iff_tuD hr hw).mpr hrK, hT, hτ⟩
      · exact .inr (.inl ⟨α₁, τ_p, β, τ_f, c, hsuf _ hk, (Read.slThru_iff_tuD hr hw).mpr hrB,
          hτe⟩)
      · exact .inr (.inr ⟨α₁, τ_p, τ_c, β, τ_f, c, hsuf _ hk, (Read.slThru_iff_tuD hr hw).mpr hrL,
          hcs, hτe⟩)
    · push Not at hZ
      have hZW : Z' <+: W := by
        rcases List.prefix_or_prefix_of_prefix hZ'Q (hQe ▸ List.prefix_append W _) with h' | h'
        · exact h'
        · obtain ⟨T, rfl⟩ := h'
          cases T with
          | nil => simp
          | cons e' T => exact absurd rfl (hZ e' T)
      have hne : Z' ≠ W := by
        rintro rfl
        obtain rfl := Read.det hrZ' hw.readback
        rcases hcase with ⟨_, _, _, _, _, _, _, _, _, _, _, _, h₁, _⟩ |
            ⟨_, _, _, _, _, _, h₁, _⟩ | ⟨_, _, _, _, _, _, _, h₁, _⟩
        · cases Read.det hrZ' h₁
        · cases Read.det hrZ' h₁
        · cases Read.det hrZ' h₁
      obtain ⟨hWZ, hQW, α₁, τ_p, τ_c, β, c, hrL, hcs⟩ :=
        PathElems.anchorIrregular_tuD hcase hQe hZW hne
      subst hQW
      have hnm : n' = m := by
        have h₁ := (Read.slThru_iff_tuD (Y := []) hr hw).mpr hrQ'
        rw [List.append_nil] at h₁
        exact Read.det h₁ hr
      subst hnm
      have hWZ' : ¬ W <+: Z' := by
        rintro ⟨T, hT⟩
        rw [hWZ] at hT
        have := congrArg List.length hT
        simp at this
      obtain ⟨k₀, hk₀, hk₀'⟩ := Write.read_not_below_tuD hwr hrL hWZ'
      have hARL : ∃ (c₀ : Value), Read x Z' (.activatedResLoan α₁ τ_p τ_c β τ c₀) := by
        rcases hk₀' with rfl | ⟨Z, -, hZ, hwZ⟩
        · exact ⟨c, hk₀⟩
        · obtain ⟨c₀, rfl⟩ := Write.arl_fwd_tuD hwZ hZ
          exact ⟨c₀, hk₀⟩
      obtain ⟨c₀, hrL₀⟩ := hARL
      have hc₀ : c₀ = n' := by
        rw [hWZ] at hr
        obtain ⟨n₁, hn₁, hm⟩ := Read.split hr
        obtain rfl := Read.det hn₁ hrL₀
        obtain ⟨c₁, hc₁, hm'⟩ := Read.cons_iff.mp hm
        simp only [Value.childAt, Option.some.injEq] at hc₁
        subst hc₁
        exact (Read.det hm' (.base rfl rfl)).symm
      subst hc₀
      obtain ⟨rfl, hsp | hnc, hP'⟩ := hE2 Z' hWZ ⟨_, _, _, _, _, _, hrL₀⟩
      · cases P' with
        | nil => exact absurd rfl hP'
        | cons a P'' =>
            obtain ⟨rfl, -, d, hd, hwd⟩ := hwk.spineLoan_inv_tuD hsp
            have hcW : Read x' W c := by
              rw [hWZ]
              exact hrL.append (Read.cons_iff.mpr ⟨c, rfl, .base rfl rfl⟩)
            refine ⟨W ++ [.loan], P'', ⟨d, τ, ⟨Z', hsp'.write_tuD hwr ?_,
              hr.append (Read.cons_iff.mpr ⟨d, hd, .base rfl rfl⟩),
              .inr (.inr ⟨α₁, τ_p, τ_c, β, τ, c₀, by simp [hWZ], hrL₀, hsp, fun h => hcs.2 (by
                rw [Read.det hcW hw.readback]
                exact h), rfl⟩)⟩, hwd⟩,
              by simpa using PathElems.ShiftTuD.thru (W := W) (.loan :: P''),
              .inr ⟨rfl, rfl, ⟨Z', hWZ⟩, P'', rfl⟩⟩
            intro e' Y' he'
            exact hWZ' ⟨e' :: Y', he'.symm⟩
      · obtain ⟨e', c', hc'⟩ := hwk.child_of_ne_nil_tuD hP'
        rw [hnc e'] at hc'
        cases hc'
  · push Not at hQ
    by_cases hQW : Q' <+: W
    · obtain ⟨T, rfl⟩ := hQW
      obtain ⟨n₁, n₁', hn₁, hw₁, hw₂⟩ := Write.split hw
      obtain rfl := Read.det hw₂.readback hrQ'
      obtain ⟨n₂, hn₂, hrT⟩ := Read.split hr
      obtain rfl := Read.det hn₂ hn₁
      obtain ⟨P, hP, hwP⟩ := Value.StructAtD.slBack_tuD hrT hw₁ hwk
        fun hlt e Y hP => hE0 hlt e Y (by rw [hP]; simp)
      exact ⟨Q', P, ⟨n₂, τ, hanc.write_notThru_tuD hwr hQ hn₁
        (fun h n hn => by rw [← Read.det hw.readback hn]; exact h), hwP⟩, hP.append_left_tuD Q',
        .inl (.out hQ)⟩
    · have hWQ : ¬ W <+: Q' := by
        rintro ⟨T, rfl⟩
        cases T with
        | nil => exact hQW (by simp)
        | cons e T => exact hQ e T rfl
      have hWF : ¬ W <+: Q' ++ P' := by
        intro h'
        rcases List.prefix_or_prefix_of_prefix h' (List.prefix_append Q' P') with h₁ | h₁
        · exact hWQ h₁
        · exact hQW h₁
      obtain ⟨n₀, hn₀, hc⟩ := Write.read_not_below_tuD hwr hrQ' hWQ
      rcases hc with rfl | ⟨Z, hWZ, -, -⟩
      · exact ⟨Q', P', ⟨n₀, τ, hanc.write_notThru_tuD hwr hQ hn₀
          (fun h n hn => by rw [← Read.det hw.readback hn]; exact h), hwk⟩,
          .out (PathElems.not_thru_of_not_prefix_tuD hWF), .inl (.out hQ)⟩
      · exact absurd ⟨Z, hWZ.symm⟩ hQW

/-! ### Deep below ⊥ across the inserted node -/

/-- **Deep below ⊥ corresponds forward.** -/
theorem Value.BelowBotD.slFwd_tuD {x x' m : Value} {W P P' : PathElems} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m) (hw : Write x W (.shrLoan vis ℓ α m) x')
    (h : x.BelowBotD D P) (hP : PathElems.ShiftTuD W P P') : x'.BelowBotD D P' := by
  obtain ⟨Q, n, τ, S₁, S₂, A, rfl, hanc, hwk⟩ := h
  obtain ⟨F', hF, hFP⟩ := hP.prefix_tuD (F := Q ++ S₁) (by simp)
  obtain ⟨Q', P₁, rfl, ⟨n', τ', hanc', hwk'⟩, -⟩ :=
    Value.AnchoredWalkTuD.slFwd_tuD hr hw ⟨n, τ, hanc, hwk⟩ hF fun _ => .inr rfl
  obtain ⟨S₂', rfl⟩ := hFP
  exact ⟨Q', n', τ', P₁, S₂', A, rfl, hanc', hwk'⟩

/-- **Deep below ⊥ corresponds back** (E2 excluded: the inserted node is not the child of an
    activated reserved loan). -/
theorem Value.BelowBotD.slBack_tuD {x x' m : Value} {W P P' : PathElems} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m) (hw : Write x W (.shrLoan vis ℓ α m) x')
    (h : x'.BelowBotD D P') (hP : PathElems.ShiftTuD W P P')
    (hE0 : ∀ e Y, P' = W ++ e :: Y → e = .loan)
    (hE2 : ∀ Z, W = Z ++ [.loan] → ¬ ∃ (α₁ : Option Lifetime) (τ_p τ_c : BC.Ty)
        (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
        Read x Z (.activatedResLoan α₁ τ_p τ_c β τ_f c)) :
    x.BelowBotD D P := by
  obtain ⟨Q', n', τ', S₁', S₂', A, rfl, hanc', hwk'⟩ := h
  obtain ⟨Q, P₁, ⟨n, τ, hanc, hwk⟩, hF, -⟩ :=
    Value.AnchoredWalkTuD.slBack_tuD hr hw ⟨n', τ', hanc', hwk'⟩
      (fun _ e Y he => hE0 e (Y ++ S₂') (by rw [he]; simp))
      (fun Z hZ hA => absurd hA (hE2 Z hZ))
  obtain ⟨S₂, hS₂⟩ := hF.prefix_back_tuD hP (by simp)
  exact ⟨Q, n, τ, P₁, S₂, A, hS₂.symm, hanc, hwk⟩

/-- No walk along the empty path reaches `⊥` from a mutable-borrow type. -/
theorem Value.StructAtD.not_nil_mutBorrow_tuD {lt : Bool} {v : Value} {τ u : BC.Ty}
    {P : PathElems} (h : Value.StructAtD D lt v τ P u) (hP : P = [])
    {β : Option BC.LftVar} {a b A : BC.Ty} (hτ : τ = .mutBorrow β a b) (hu : u = .bot A) :
    False := by
  cases h with
  | nil => subst hu; cases hτ
  | tyIte => cases hτ
  | botBelow => cases hτ
  | tyMutLoan => cases hτ
  | tyShrLoan => cases hτ
  | tyMutLoanE => cases hτ
  | tyShrLoanE => cases hτ
  | tyResLoan => cases hτ
  | resLoanCur => simp at hP
  | resBorrow => simp at hP
  | ite => simp at hP
  | vIte => simp at hP
  | vLoan => simp at hP
  | box => simp at hP
  | mutBorrow => simp at hP
  | tuple => simp at hP
  | cons => simp at hP
  | variants  => simp at hP
  | vField => simp at hP
  | adt => simp at hP

/-- **Deep below ⊥ below the loan child of a loan node not a live reservation**, whose parent is
    not an activated reserved loan, holds at the node. -/
theorem Value.BelowBotD.trunc_loan_tuD {root n : Value} {P : PathElems}
    (h : root.BelowBotD D (P ++ [.loan])) (hn : Read root P n)
    (hlive : ¬ n.IsLiveRes)
    (hpar : ∀ Z, P = Z ++ [.loan] → ¬ ∃ (α₁ : Option Lifetime) (τ_p τ_c : BC.Ty)
        (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
        Read root Z (.activatedResLoan α₁ τ_p τ_c β τ_f c)) :
    root.BelowBotD D P := by
  obtain ⟨Q, x, τ, S₁, S₂, A, hP, hanc, hwk⟩ := h
  cases S₂ using List.reverseRecOn with
  | nil =>
      rw [List.append_nil] at hP
      cases S₁ using List.reverseRecOn with
      | nil =>
          exfalso
          rw [List.append_nil] at hP
          obtain ⟨Z, -, -, hcase⟩ := hanc
          rcases hcase with ⟨k, -, -, -, -, -, -, -, -, -, -, hk, -⟩ |
              ⟨α₁, τ_p, β, τ_f, c, hk, hrB, hτe⟩ | ⟨α₁, τ_p, τ_c, β, τ_f, c, hk, hrL, -, -⟩
          · rw [← hP] at hk
            simp at hk
          · rw [← hP] at hk
            simp only [List.append_cancel_right_eq] at hk
            subst hk
            exact hwk.not_nil_mutBorrow_tuD rfl hτe rfl
          · rw [← hP, show Z ++ [PathElem.loan, PathElem.loan] = (Z ++ [.loan]) ++ [.loan] by
              simp] at hk
            exact hpar Z (List.append_cancel_right hk) ⟨_, _, _, _, _, _, hrL⟩
      | append_singleton S₁ a _ =>
          rw [← List.append_assoc] at hP
          obtain ⟨rfl, ha⟩ := List.append_inj' hP rfl
          simp only [List.cons.injEq, and_true] at ha
          subst ha
          obtain ⟨n₁, hn₁, hrS⟩ := Read.split hn
          have hrx : Read root Q x := by
            obtain ⟨_, _, h', _⟩ := hanc
            exact h'
          obtain rfl := Read.det hrx hn₁
          exact ⟨Q, x, τ, S₁, [], A, by simp, hanc, hwk.trunc_loan_tuD rfl hrS hlive⟩
  | append_singleton S₂ a _ =>
      rw [← List.append_assoc] at hP
      obtain ⟨rfl, -⟩ := List.append_inj' hP rfl
      exact ⟨Q, x, τ, S₁, S₂, A, by simp, hanc, hwk⟩

/-- Deep below ⊥ extends to longer paths. -/
theorem Value.BelowBotD.append_tuD {root : Value} {S : PathElems} (h : root.BelowBotD D S)
    (X : PathElems) : root.BelowBotD D (S ++ X) := by
  obtain ⟨Q, x, τ, S₁, S₂, A, rfl, hanc, hwk⟩ := h
  exact ⟨Q, x, τ, S₁, S₂ ++ X, A, by simp, hanc, hwk⟩

/-! ### Activated contents, hiding folds and loans across the inserted node -/

/-- A prefix of `Z ++ a :: R` that is not a prefix of `Z` continues `Z` with `a`. -/
theorem List.prefix_cons_split_tuD {W Z R : PathElems} {a : PathElem} (h : W <+: Z ++ a :: R)
    (hW : ¬ W <+: Z) : ∃ T, W = Z ++ a :: T ∧ T <+: R := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append Z (a :: R)) with h₁ | h₁
  · exact absurd h₁ hW
  · obtain ⟨T', rfl⟩ := h₁
    cases T' with
    | nil => exact absurd (by simp) hW
    | cons b T =>
        have h' := (List.prefix_append_right_inj Z).mp h
        obtain ⟨rfl, hT⟩ := List.cons_prefix_cons.mp h'
        exact ⟨T, rfl, hT⟩

/-- **Activated contents correspond forward.** -/
theorem Value.InArlArbContent.slFwd_tuD {x x' m : Value} {W P P' : PathElems} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m) (hw : Write x W (.shrLoan vis ℓ α m) x')
    (h : x.InArlArbContent P) (hP : PathElems.ShiftTuD W P P') : x'.InArlArbContent P' := by
  obtain ⟨Z, R, u, rfl, hru, hu⟩ := h
  by_cases hZ : W <+: Z
  · obtain ⟨YZ, rfl⟩ := hZ
    rcases hP.eq_or_tuD with ⟨hEq, hn⟩ | ⟨Y, hY, rfl⟩
    · cases YZ with
      | nil => exact absurd (by rw [← hEq]; simp) (hn .loan R)
      | cons e YZ => exact absurd (by rw [← hEq]; simp) (hn e (YZ ++ .loan :: R))
    · rw [List.append_assoc, List.append_cancel_left_eq] at hY
      subst hY
      exact ⟨W ++ .loan :: YZ, R, u, by simp, (Read.slThru_iff_tuD hr hw).mp hru, hu⟩
  · obtain ⟨u', hru', hu'⟩ := Write.read_not_below_tuD hw hru hZ
    have hk : (∃ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
        (c : Value), u' = .activatedResBorrow α τ_p β τ_f c) ∨
        (∃ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
        (c : Value), u' = .activatedResLoan α τ_p τ_c β τ_f c) := by
      rcases hu' with rfl | ⟨Z', -, hZ', hwZ⟩
      · exact hu
      · rcases hu with ⟨α₁, τ_p, β, τ_f, c, rfl⟩ | ⟨α₁, τ_p, τ_c, β, τ_f, c, rfl⟩
        · obtain ⟨c', rfl⟩ := Write.arb_fwd_tuD hwZ hZ'
          exact .inl ⟨_, _, _, _, _, rfl⟩
        · obtain ⟨c', rfl⟩ := Write.arl_fwd_tuD hwZ hZ'
          exact .inr ⟨_, _, _, _, _, _, rfl⟩
    rcases hP.eq_or_tuD with ⟨rfl, -⟩ | ⟨Y, hY, rfl⟩
    · exact ⟨Z, R, u', rfl, hru', hk⟩
    · obtain ⟨T, rfl, hT⟩ := List.prefix_cons_split_tuD (⟨Y, hY.symm⟩ : W <+: Z ++ .loan :: R) hZ
      simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
        List.cons.injEq, true_and] at hY
      exact ⟨Z, T ++ .loan :: Y, u', by simp, hru', hk⟩

/-- **Activated contents correspond back.** -/
theorem Value.InArlArbContent.slBack_tuD {x x' m : Value} {W P P' : PathElems} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m) (hw : Write x W (.shrLoan vis ℓ α m) x')
    (h : x'.InArlArbContent P') (hP : PathElems.ShiftTuD W P P') : x.InArlArbContent P := by
  obtain ⟨Z', R, u', rfl, hru', hu'⟩ := h
  have hne : Z' ≠ W := by
    rintro rfl
    obtain rfl := Read.det hru' hw.readback
    rcases hu' with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, _, _, he⟩
    · cases he
    · cases he
  by_cases hZ : ∃ e Y, Z' = W ++ e :: Y
  · obtain ⟨Z, hZs⟩ := Read.slExists_tuD hw hru'
    rcases hZs.eq_or_tuD with ⟨-, hn⟩ | ⟨YZ, rfl, rfl⟩
    · obtain ⟨e, Y, he⟩ := hZ
      exact absurd he (hn e Y)
    rcases hP.eq_or_tuD with ⟨-, hn⟩ | ⟨Y, rfl, hY⟩
    · exact absurd (by simp) (hn .loan (YZ ++ .loan :: R))
    · simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
        List.cons.injEq, true_and] at hY
      subst hY
      exact ⟨W ++ YZ, R, u', by simp, (Read.slThru_iff_tuD hr hw).mpr hru', hu'⟩
  · push Not at hZ
    have hWZ : ¬ W <+: Z' := by
      rintro ⟨T, rfl⟩
      cases T with
      | nil => exact hne (by simp)
      | cons e T => exact hZ e T rfl
    obtain ⟨u, hru, hu⟩ := Write.read_not_below_tuD (Write.reverse_tuD hw hr) hru' hWZ
    have hk : (∃ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
        (c : Value), u = .activatedResBorrow α τ_p β τ_f c) ∨
        (∃ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
        (c : Value), u = .activatedResLoan α τ_p τ_c β τ_f c) := by
      rcases hu with rfl | ⟨Z₁, -, hZ₁, hwZ⟩
      · exact hu'
      · rcases hu' with ⟨α₁, τ_p, β, τ_f, c, rfl⟩ | ⟨α₁, τ_p, τ_c, β, τ_f, c, rfl⟩
        · obtain ⟨c', rfl⟩ := Write.arb_fwd_tuD hwZ hZ₁
          exact .inl ⟨_, _, _, _, _, rfl⟩
        · obtain ⟨c', rfl⟩ := Write.arl_fwd_tuD hwZ hZ₁
          exact .inr ⟨_, _, _, _, _, _, rfl⟩
    rcases hP.eq_or_tuD with ⟨rfl, -⟩ | ⟨Y, rfl, hY⟩
    · exact ⟨Z', R, u, rfl, hru, hk⟩
    · obtain ⟨T, rfl, hT⟩ :=
        List.prefix_cons_split_tuD (⟨.loan :: Y, hY.symm⟩ : W <+: Z' ++ .loan :: R) hWZ
      simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
        List.cons.injEq, true_and] at hY
      subst hY
      exact ⟨Z', T ++ Y, u, by simp, hru, hk⟩

/-- **Hiding folds correspond forward.** -/
theorem Value.InsideFoldedHidingChainAlong.slFwd_tuD {E : Env} {x x' m : Value}
    {W P P' : PathElems} {α₀ : Lifetime} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (hr : Read x W m) (hw : Write x W (.shrLoan vis ℓ α m) x')
    (h : x.InsideFoldedHidingChainAlong E P α₀) (hP : PathElems.ShiftTuD W P P') :
    x'.InsideFoldedHidingChainAlong E P' α₀ := by
  obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hrQ, hη⟩ := h
  by_cases hQ : W <+: Q
  · obtain ⟨YQ, rfl⟩ := hQ
    rcases hP.eq_or_tuD with ⟨hEq, hn⟩ | ⟨Y, hY, rfl⟩
    · cases YQ with
      | nil => exact absurd (by rw [← hEq]; simp) (hn e S)
      | cons e' YQ => exact absurd (by rw [← hEq]; simp) (hn e' (YQ ++ e :: S))
    · rw [List.append_assoc, List.append_cancel_left_eq] at hY
      subst hY
      exact ⟨W ++ .loan :: YQ, e, S, T, n, αs, τs, υs, ηs, ζ, φ, by simp,
        (Read.slThru_iff_tuD hr hw).mp hrQ, hη⟩
  · obtain ⟨u', hru', hu'⟩ := Write.read_not_below_tuD hw hrQ hQ
    obtain ⟨υs', rfl⟩ : ∃ υs', u' = .adt T n false αs τs υs' ηs ζ φ := by
      rcases hu' with rfl | ⟨Z', -, hZ', hwZ⟩
      · exact ⟨υs, rfl⟩
      · exact Write.adt_fwd_tuD hwZ hZ'
    rcases hP.eq_or_tuD with ⟨rfl, -⟩ | ⟨Y, hY, rfl⟩
    · exact ⟨Q, e, S, T, n, αs, τs, υs', ηs, ζ, φ, rfl, hru', hη⟩
    · obtain ⟨T', rfl, hT⟩ := List.prefix_cons_split_tuD (⟨Y, hY.symm⟩ : W <+: Q ++ e :: S) hQ
      simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
        List.cons.injEq, true_and] at hY
      exact ⟨Q, e, T' ++ .loan :: Y, T, n, αs, τs, υs', ηs, ζ, φ, by simp, hru', hη⟩

/-- **Hiding folds correspond back.** -/
theorem Value.InsideFoldedHidingChainAlong.slBack_tuD {E : Env} {x x' m : Value}
    {W P P' : PathElems} {α₀ : Lifetime} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    (hr : Read x W m) (hw : Write x W (.shrLoan vis ℓ α m) x')
    (h : x'.InsideFoldedHidingChainAlong E P' α₀) (hP : PathElems.ShiftTuD W P P') :
    x.InsideFoldedHidingChainAlong E P α₀ := by
  obtain ⟨Q', e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hrQ', hη⟩ := h
  have hne : Q' ≠ W := by
    rintro rfl
    cases Read.det hrQ' hw.readback
  by_cases hQ : ∃ e Y, Q' = W ++ e :: Y
  · obtain ⟨Q, hQs⟩ := Read.slExists_tuD hw hrQ'
    rcases hQs.eq_or_tuD with ⟨-, hn⟩ | ⟨YQ, rfl, rfl⟩
    · obtain ⟨e', Y, he⟩ := hQ
      exact absurd he (hn e' Y)
    rcases hP.eq_or_tuD with ⟨-, hn⟩ | ⟨Y, rfl, hY⟩
    · exact absurd (by simp) (hn .loan (YQ ++ e :: S))
    · simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
        List.cons.injEq, true_and] at hY
      subst hY
      exact ⟨W ++ YQ, e, S, T, n, αs, τs, υs, ηs, ζ, φ, by simp,
        (Read.slThru_iff_tuD hr hw).mpr hrQ', hη⟩
  · push Not at hQ
    have hWQ : ¬ W <+: Q' := by
      rintro ⟨T, rfl⟩
      cases T with
      | nil => exact hne (by simp)
      | cons e T => exact hQ e T rfl
    obtain ⟨u, hru, hu⟩ := Write.read_not_below_tuD (Write.reverse_tuD hw hr) hrQ' hWQ
    obtain ⟨υs', rfl⟩ : ∃ υs', u = .adt T n false αs τs υs' ηs ζ φ := by
      rcases hu with rfl | ⟨Z', -, hZ', hwZ⟩
      · exact ⟨υs, rfl⟩
      · exact Write.adt_fwd_tuD hwZ hZ'
    rcases hP.eq_or_tuD with ⟨rfl, -⟩ | ⟨Y, rfl, hY⟩
    · exact ⟨Q', e, S, T, n, αs, τs, υs', ηs, ζ, φ, rfl, hru, hη⟩
    · obtain ⟨T', rfl, hT⟩ :=
        List.prefix_cons_split_tuD (⟨.loan :: Y, hY.symm⟩ : W <+: Q' ++ e :: S) hWQ
      simp only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
        List.cons.injEq, true_and] at hY
      subst hY
      exact ⟨Q', e, T' ++ Y, T, n, αs, τs, υs', ηs, ζ, φ, by simp, hru, hη⟩

/-- **A hard loan of `small` is one of `big`**, at the canonical corresponding path. -/
theorem Value.HardLoanAt.slFwd_tuD {x x' m : Value} {W P : PathElems} {α₀ : Lifetime} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m) (hw : Write x W (.shrLoan vis ℓ α m) x')
    (h : x.HardLoanAt P α₀) : ∃ P', PathElems.ShiftTuD W P P' ∧ x'.HardLoanAt P' α₀ := by
  obtain ⟨P', hP, hc⟩ := PathElems.ShiftTuD.exists_tuD W P
  obtain ⟨n, hn, hl⟩ := h.split_tuD
  obtain ⟨n', hn', hk⟩ := Read.slFwd_tuD hr hw hn hP fun he he' => by
    obtain ⟨Y, hY, rfl⟩ := hc (he ▸ List.prefix_refl W)
    simp at he'
  refine ⟨P', hP, ?_⟩
  rcases hk with rfl | ⟨Z, hZ, hwZ⟩
  · exact Value.HardLoanAt.of_read_tuD hn' hl
  · exact Value.HardLoanAt.of_read_tuD hn' (hl.fwd_tuD hwZ hZ)

/-- **A hard loan of `big` is one of `small`** at the corresponding path. -/
theorem Value.HardLoanAt.slBack_tuD {x x' m : Value} {W P' : PathElems} {α₀ : Lifetime}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m)
    (hw : Write x W (.shrLoan vis ℓ α m) x') (h : x'.HardLoanAt P' α₀) :
    ∃ P, PathElems.ShiftTuD W P P' ∧ x.HardLoanAt P α₀ := by
  obtain ⟨n', hn', hl⟩ := h.split_tuD
  have hne : P' ≠ W := by
    rintro rfl
    obtain rfl := Read.det hn' hw.readback
    rcases hl with (⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, he⟩) | ⟨_, _, _, _, _, _, _, _, _, _, he, -⟩
    · cases Read.det he (.base rfl rfl)
    · cases Read.det he (.base rfl rfl)
    · cases Read.det he (.base rfl rfl)
  obtain ⟨P, hP⟩ := Read.slExists_tuD hw hn'
  obtain ⟨n, hn, hk⟩ := Read.slBack_tuD hr hw hn' hP hne
  refine ⟨P, hP, ?_⟩
  rcases hk with rfl | ⟨Z, hZ, hwZ⟩
  · exact Value.HardLoanAt.of_read_tuD hn hl
  · exact Value.HardLoanAt.of_read_tuD hn (hl.fwd_tuD hwZ hZ)

/-! ### Crossability and landing across the inserted node -/

/-- A crossing walk entering a loan child enters one folded spines pass, not a live
    reservation. -/
theorem Value.StructAtD.loan_spine_tuD {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D false v τ (.loan :: P) u) :
    v.FoldedSpineAlong [.loan] ∧ ¬ v.IsLiveRes := by
  generalize hQ : PathElem.loan :: P = Q at h
  induction h with
  | nil => cases hQ
  | tyIte hlt => cases hlt
  | botBelow hlt => cases hlt
  | tyMutLoan hlt => cases hlt
  | tyShrLoan hlt => cases hlt
  | tyMutLoanE _ ih => exact ih hQ
  | tyShrLoanE _ ih => exact ih hQ
  | tyResLoan hlt => cases hlt
  | resLoanCur hlt => cases hlt
  | resBorrow hlt => cases hlt
  | ite => cases hQ
  | vIte => cases hQ
  | vLoan _ hsp hres => exact ⟨hsp rfl, hres⟩
  | box => cases hQ
  | mutBorrow => cases hQ
  | tuple => cases hQ
  | cons => cases hQ
  | variants  => cases hQ
  | vField => cases hQ
  | adt => cases hQ

/-- **A crossable borrow of `big` is a crossable borrow of `small`** (E2 at the edge below an
    activated reserved loan: `m` a loan node folded spines pass, or without a child). -/
theorem Value.CrossableD.slBack_tuD {x x' m : Value} {W S' : PathElems} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} {ℓ' : LoanId} {α₀ : Lifetime} {α' : Option Lifetime}
    {τ₁ τ₂ : BC.Ty} {w' : Value} (hr : Read x W m)
    (hw : Write x W (.shrLoan vis ℓ α m) x') (hm : Read x' S' (.mutBorrow ℓ' α₀ α' τ₁ τ₂ w'))
    (hcr : x'.CrossableD D S')
    (hE2 : ∀ Z, W = Z ++ [.loan] → (∃ (α₁ : Option Lifetime) (τ_p τ_c : BC.Ty)
        (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
        Read x Z (.activatedResLoan α₁ τ_p τ_c β τ_f c)) →
      m.FoldedSpineAlong [.loan] ∨ ∀ e, m.childAt e = none) :
    ∃ S w, Read x S (.mutBorrow ℓ' α₀ α' τ₁ τ₂ w) ∧ x.CrossableD D S ∧
      PathElems.ShiftTuD W S S' := by
  obtain ⟨Q', n', τ, R', P₂, A, rfl, hanc', hnb', hwk'⟩ := hcr
  obtain ⟨Q, P, ⟨n, τs, hanc, hwk⟩, hF, hQR⟩ :=
    Value.AnchoredWalkTuD.slBack_tuD hr hw ⟨n', τ, hanc', hwk'⟩ (fun h => by cases h)
      (fun Z hZ hA => ⟨rfl, hE2 Z hZ hA, by simp⟩)
  rw [← List.append_assoc] at hF
  obtain ⟨S, P₂s, hQP, hS⟩ := hF.split_deref_back_tuD
  have hQS : Q <+: S := by
    rcases hQR with hQ | ⟨rfl, rfl, -, P'', hP''⟩
    · exact hQ.prefix_back_tuD hS (List.prefix_append _ _)
    · cases R' with
      | nil => simp at hP''
      | cons a R'' =>
          simp only [List.cons_append, List.cons.injEq] at hP''
          obtain ⟨rfl, -⟩ := hP''
          have hS' : PathElems.ShiftTuD W (W ++ .loan :: R'') (W ++ [.loan] ++ .loan :: R'') := by
            simpa using PathElems.ShiftTuD.thru (W := W) (.loan :: R'')
          obtain rfl := hS.uniq_tuD hS'
          exact ⟨R'', by simp⟩
  obtain ⟨R, rfl⟩ := hQS
  rw [List.append_assoc, List.append_cancel_left_eq] at hQP
  subst hQP
  have hne : Q' ++ R' ≠ W := by
    rintro he
    rw [he] at hm
    cases Read.det hm hw.readback
  obtain ⟨y, hy, hk⟩ := Read.slBack_tuD hr hw hm hS hne
  obtain ⟨w, rfl⟩ : ∃ w, y = .mutBorrow ℓ' α₀ α' τ₁ τ₂ w := by
    rcases hk with rfl | ⟨Z, hZ, hwZ⟩
    · exact ⟨w', rfl⟩
    · exact Write.mutBorrow_fwd_tuD hwZ hZ
  refine ⟨Q ++ R, w, hy, ⟨Q, n, τs, R, P₂s, A, rfl, hanc, fun hb => ?_, hwk⟩, hS⟩
  rcases hQR with hQ | ⟨rfl, hQW, -, P'', hP''⟩
  · exact hnb' (hb.slFwd_tuD hr hw hQ)
  · subst hQW
    have hsp : ¬ m.IsLiveRes := by
      have hn' : n' = m := by
        have h₁ : Read x' (W ++ [.loan]) n' := by
          obtain ⟨_, _, h', _⟩ := hanc'
          exact h'
        exact Read.det ((Read.slThru_iff_tuD (Y := []) hr hw).mpr h₁) (by simpa using hr)
      subst hn'
      rw [hP''] at hwk'
      exact hwk'.loan_spine_tuD.2
    have hb' := hb.slFwd_tuD hr hw (PathElems.ShiftTuD.thru (W := W) [.loan])
    refine hnb' (Value.BelowBotD.trunc_loan_tuD (by simpa using hb')
      ((Read.slThru_iff_tuD (Y := []) hr hw).mp (by simpa using hr)) hsp ?_)
    intro Z hZ hA
    obtain ⟨_, _, _, _, _, _, hA⟩ := hA
    rw [List.append_cancel_right hZ] at hw
    cases Read.det hA hw.readback

/-- **A crossable borrow of `small` is a crossable borrow of `big`** (E2 excluded). -/
theorem Value.CrossableD.slFwd_tuD {x x' m : Value} {W S : PathElems} {vis : Bool}
    {ℓ : LoanId} {α : Option Lifetime} {ℓ' : LoanId} {α₀ : Lifetime} {α' : Option Lifetime}
    {τ₁ τ₂ : BC.Ty} {w : Value} (hr : Read x W m)
    (hw : Write x W (.shrLoan vis ℓ α m) x') (hm : Read x S (.mutBorrow ℓ' α₀ α' τ₁ τ₂ w))
    (hcr : x.CrossableD D S)
    (hE2 : ∀ Z, W = Z ++ [.loan] → ¬ ∃ (α₁ : Option Lifetime) (τ_p τ_c : BC.Ty)
        (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
        Read x Z (.activatedResLoan α₁ τ_p τ_c β τ_f c)) :
    ∃ S' w', Read x' S' (.mutBorrow ℓ' α₀ α' τ₁ τ₂ w') ∧ x'.CrossableD D S' := by
  obtain ⟨Q, n, τ, R, P₂, A, rfl, hanc, hnb, hwk⟩ := hcr
  obtain ⟨F', hF, hc⟩ := PathElems.ShiftTuD.exists_tuD W (Q ++ R ++ .deref :: P₂)
  obtain ⟨Q', P', rfl, ⟨n', τ', hanc', hwk'⟩, hQR⟩ :=
    Value.AnchoredWalkTuD.slFwd_tuD hr hw ⟨n, τ, hanc, hwk⟩ (by simpa using hF)
      fun hQP => .inl fun hF'W => by
        obtain ⟨Y, -, hY⟩ := hc ⟨[], by simp [← hQP]⟩
        rw [hF'W] at hY
        simpa using congrArg List.length hY
  obtain ⟨S', P₂', hF', hS⟩ := hF.split_deref_tuD
  have hcS : W <+: Q ++ R → ∃ Y, S' = W ++ .loan :: Y := by
    intro hW
    obtain ⟨YF, -, hYF⟩ := hc (hW.trans (List.prefix_append _ _))
    rcases hS.eq_or_tuD with ⟨rfl, hn⟩ | ⟨Y, -, rfl⟩
    · obtain ⟨T, hT⟩ := hW
      cases T with
      | nil =>
          rw [List.append_nil] at hT
          rw [hYF, ← hT] at hF'
          simp at hF'
      | cons e T => exact absurd hT.symm (hn e T)
    · exact ⟨Y, rfl⟩
  have hQS : Q' <+: S' := by
    rcases hQR with hQ | ⟨rfl, rfl, -, -⟩
    · exact hQ.prefix_mono_tuD (List.prefix_append _ _) hS hcS
    · obtain ⟨Y, rfl⟩ := hcS (by simp [List.append_assoc])
      rcases hS.eq_or_tuD with ⟨hEq, hn⟩ | ⟨Y', hY', hY''⟩
      · exact absurd (by rw [← hEq]; simp) (hn .loan (R))
      · simp only [List.append_assoc, List.cons_append, List.nil_append,
          List.append_cancel_left_eq] at hY' hY''
        simp only [List.cons.injEq, true_and] at hY''
        subst hY'' hY'
        exact ⟨.loan :: R, by simp⟩
  obtain ⟨R', rfl⟩ := hQS
  rw [List.append_assoc, List.append_cancel_left_eq] at hF'
  subst hF'
  obtain ⟨y, hy, hk⟩ := Read.slFwd_tuD hr hw hm hS fun he he' => by
    obtain ⟨Y, hY⟩ := hcS (he ▸ List.prefix_refl W)
    rw [hY] at he'
    simp at he'
  obtain ⟨w', rfl⟩ : ∃ w', y = .mutBorrow ℓ' α₀ α' τ₁ τ₂ w' := by
    rcases hk with rfl | ⟨Z, hZ, hwZ⟩
    · exact ⟨w, rfl⟩
    · exact Write.mutBorrow_fwd_tuD hwZ hZ
  refine ⟨Q' ++ R', w', hy, Q', n', τ', R', P₂', A, rfl, hanc', fun hb => ?_, hwk'⟩
  rcases hQR with hQ | ⟨rfl, hQW, -, -⟩
  · have hrQ' : ∃ y, Read x' Q' y := by
      obtain ⟨_, _, h', _⟩ := hanc'
      exact ⟨_, h'⟩
    obtain ⟨y, hy⟩ := hrQ'
    exact hnb (hb.slBack_tuD hr hw hQ (fun e Y he => Read.slStep_tuD hw (he ▸ hy)) hE2)
  · subst hQW
    exact hnb ((hb.slBack_tuD hr hw (by simpa using PathElems.ShiftTuD.thru (W := W) [])
      (fun e Y he => by simpa using (List.cons.inj (List.append_cancel_left he).symm).1)
      hE2).append_tuD [.loan])

/-- **Landing corresponds forward.** -/
theorem Value.LandedAt.slFwd_tuD {E : Env} {x x' m : Value} {W P P' : PathElems}
    {α₀ : Lifetime} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m)
    (hw : Write x W (.shrLoan vis ℓ α m) x') (h : x.LandedAt D E P α₀)
    (hP : PathElems.ShiftTuD W P P') : x'.LandedAt D E P' α₀ := by
  rcases h with hns | hbb | harl | hfc
  · exact .inl fun hs => hns (hs.slBack_tuD hr hw hP)
  · exact .inr (.inl (hbb.slFwd_tuD hr hw hP))
  · exact .inr (.inr (.inl (harl.slFwd_tuD hr hw hP)))
  · exact .inr (.inr (.inr (hfc.slFwd_tuD hr hw hP)))

/-- **Landing corresponds back** (E2 excluded; `hE0`: the path is read in `big`). -/
theorem Value.LandedAt.slBack_tuD {E : Env} {x x' m : Value} {W P P' : PathElems}
    {α₀ : Lifetime} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} (hr : Read x W m)
    (hw : Write x W (.shrLoan vis ℓ α m) x') (h : x'.LandedAt D E P' α₀)
    (hP : PathElems.ShiftTuD W P P')
    (hE0 : ∀ e Y, P' = W ++ e :: Y → e = .loan)
    (hE2 : ∀ Z, W = Z ++ [.loan] → ¬ ∃ (α₁ : Option Lifetime) (τ_p τ_c : BC.Ty)
        (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
        Read x Z (.activatedResLoan α₁ τ_p τ_c β τ_f c)) :
    x.LandedAt D E P α₀ := by
  rcases h with hns | hbb | harl | hfc
  · exact .inl fun hs => hns (hs.slFwd_tuD hr hw hP)
  · exact .inr (.inl (hbb.slBack_tuD hr hw hP hE0 hE2))
  · exact .inr (.inr (.inl (harl.slBack_tuD hr hw hP)))
  · exact .inr (.inr (.inr (hfc.slBack_tuD hr hw hP)))

end BorrowCheck.LLBCA

end
