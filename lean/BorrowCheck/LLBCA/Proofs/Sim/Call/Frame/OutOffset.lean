module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.KillStepsOuter
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitValue
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.FrzMono
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.HiddenWrapEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitHiddenWrap

@[expose] public section

/-! # Frame offsets, anchor chains and loan identifiers across steps (proof layer)

Generic helpers of the caller carries (`Call.Env.KillCarry`): the offset `Call.Env.outOffset` of
the frames below depth `k`, the anchor chains kept without chain monotonicity
(`Env.mem_chain_of_anchors`, `Env.ifhc_keep_of_anchors`), and the loan identifiers across a write
(`EnvWrite.loans_eq`). They were introduced with the outer `bad_header_frozen` carry
(R27.17 §1), deleted with that conjunct (R27.27 §1a). -/

namespace BorrowCheck.LLBCA.Call

/- Round m352A: the definition `Call.Env.outOffset` moved verbatim to
   `Environment/OpenRowDefs352.lean` (below `Invariant.lean`, where the rows of
   `Env.P3DTransportOpen` that read it lived; deleted in round m430A). -/

/-- A write keeps the frame offsets. -/
theorem EnvWrite.outOffset_eq {Ω Ω' : Env} {π : Path} {new : Value} (hw : EnvWrite Ω π new Ω')
    (k : Nat) : Env.outOffset k Ω' = Env.outOffset k Ω := by
  induction k generalizing Ω Ω' π with
  | zero => rfl
  | succ k ih =>
      have hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
        cases hw with
        | base _ _ hΩ =>
            subst hΩ
            exact Env.curFrame_bindings_length_update _ _ _
      simp only [Env.outOffset, hlen]
      by_cases hc : π.pos < Ω.curFrame.bindings.length
      · cases hw with
        | base _ _ hΩ =>
            subst hΩ
            rw [Env.outFrames_update_of_lt Ω _ _ hc]
      · exact congrArg _ (ih (hw.outFrames_of_ge (by omega)))

/-- `EnvWrite.iterate_outFrames`, with the position of the write there. -/
theorem EnvWrite.iterate_outFrames_offset {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (k : Nat) :
    Env.outFrames^[k] Ω' = Env.outFrames^[k] Ω ∨
      ∃ π', π'.pos + Env.outOffset k Ω = π.pos ∧ π'.projs = π.projs ∧
        EnvRead (Env.outFrames^[k] Ω) π' old ∧
        EnvWrite (Env.outFrames^[k] Ω) π' new (Env.outFrames^[k] Ω') := by
  induction k generalizing Ω Ω' π with
  | zero => exact .inr ⟨π, rfl, rfl, hr, hw⟩
  | succ k ih =>
      simp only [Function.iterate_succ_apply]
      by_cases hc : π.pos < Ω.curFrame.bindings.length
      · left
        cases hw with
        | base _ _ hΩ =>
            subst hΩ
            rw [Env.outFrames_update_of_lt Ω _ _ hc]
      · have hle : Ω.curFrame.bindings.length ≤ π.pos := by omega
        rcases ih (hr.outFrames_of_ge hle) (hw.outFrames_of_ge hle) with h | ⟨π', hp, hq, h₁, h₂⟩
        · exact .inl h
        · refine .inr ⟨π', ?_, hq, h₁, h₂⟩
          simp only [Env.outOffset] at hp ⊢
          omega

end BorrowCheck.LLBCA.Call

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- The bindings of the frames below `Env.outFrames^[k] Ω` are those of `Ω` from the offset
    `Call.Env.outOffset k Ω` on. -/
theorem Env.iterate_outFrames_getElem? : ∀ (k : Nat) (Ω : Env) (j : Nat),
    (Env.outFrames^[k] Ω).bindings[j]? = Ω.bindings[Call.Env.outOffset k Ω + j]?
  | 0, Ω, j => by simp [Call.Env.outOffset]
  | k + 1, Ω, j => by
      rw [Function.iterate_succ_apply, Env.iterate_outFrames_getElem? k Ω.outFrames j,
        Env.outFrames_bindings]
      have h : Call.Env.outOffset (k + 1) Ω =
          Ω.curFrame.bindings.length + Call.Env.outOffset k Ω.outFrames := rfl
      rw [h, Ω.bindings_eq_curFrame_append, Nat.add_assoc,
        List.getElem?_append_right (Nat.le_add_right _ _)]
      simp

/-! ### Chains without monotonicity -/

/-- A chain step of `Ω` from a lifetime hidden in `Ω'` stays a chain path of `Ω'` when the
    anchor pairs are kept: every later node is hidden in `Ω'` by its anchor pair. -/
theorem Env.transGen_chainStep_of_anchors {Ω Ω' : Env} (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors)
    {a b : Lifetime} (h : Relation.TransGen (Env.ChainStep Ω) a b) (hah : a ∈ Ω'.hidden) :
    Relation.TransGen (Env.ChainStep Ω') a b := by
  induction h using Relation.TransGen.head_induction_on with
  | single hs => exact .single ⟨ha _ hs.1, hah⟩
  | @head x c hxc _ ih =>
      have hc : c ∈ Ω'.hidden := Env.mem_hidden_of_mem_anchors (ha _ hxc.1)
      exact .head ⟨ha _ hxc.1, hah⟩ (ih hc)

/-- **`chain_Ω(α₀)` at a lifetime still hidden**, the anchor pairs kept (no chain monotonicity:
    the hidden set may shrink). -/
theorem Env.mem_chain_of_anchors {Ω Ω' : Env} (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors)
    {α₀ η : Lifetime} (h : η ∈ Env.chain Ω α₀) (hη : η ∈ Ω'.hidden) : η ∈ Env.chain Ω' α₀ := by
  classical
  simp only [Env.chain, Finset.mem_filter, List.mem_toFinset] at h ⊢
  exact ⟨hη, Env.transGen_chainStep_of_anchors ha h.2 hη⟩

/-- **(ii) kept**: a subject inside a folded value hiding its chain stays so when the folded value
    is kept at its position (with the same hidden list) and the anchor pairs are kept. -/
theorem Env.ifhc_keep_of_anchors {Ω Ω' : Env} {π π' : Path} {α₀ : Lifetime}
    (ha : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors) (hprojs : π'.projs = π.projs)
    (hkeep : ∀ (P_f : PathElems) (T : String) (n : Nat) (αs : Option AdtHeader)
      (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      EnvRead Ω ⟨π.pos, P_f⟩ (.adt T n false αs τs υs ηs ζ φ) → P_f <+: π.projs →
      ∃ (T' : String) (n' : Nat) (αs' : Option AdtHeader) (τs' : List BC.Ty)
        (υs' : List Value) (ζ' : Option Lifetime) (φ' : Bool),
        EnvRead Ω' ⟨π'.pos, P_f⟩ (.adt T' n' false αs' τs' υs' ηs ζ' φ'))
    (h : Ω.InsideFoldedHidingChain π α₀) : Ω'.InsideFoldedHidingChain π' α₀ := by
  obtain ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs', hr, hη⟩ := h
  obtain ⟨π_fp, π_fs⟩ := π_f
  change π_fp = π.pos at hpos
  subst hpos
  obtain ⟨T', n', αs', τs', υs', ζ', φ', hr'⟩ :=
    hkeep π_fs T n αs τs υs ηs ζ φ hr ⟨e :: S, hprojs'.symm⟩
  refine ⟨⟨π'.pos, π_fs⟩, e, S, T', n', αs', τs', υs', ηs, ζ', φ', rfl, by rw [hprojs, hprojs'], hr',
    hη.imp_right fun ⟨η, hηs, hc⟩ => ⟨η, hηs, Env.mem_chain_of_anchors ha hc ?_⟩⟩
  exact EnvRead.hidden_subset hr' η (by simp only [Value.hidden]; exact List.mem_append_left _ hηs)

/-! ### Loan identifiers across a write -/

theorem Values.loans_set_eq {x : Value} :
    ∀ {vs : List Value} {k : Nat} {y : Value}, vs[k]? = some y → x.loans = y.loans →
      Values.loans (vs.set k x) = Values.loans vs
  | [], _, _, h, _ => by simp at h
  | v :: vs, 0, y, h, he => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, Values.loans, he]
  | v :: vs, k + 1, y, h, he => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, Values.loans, Values.loans_set_eq h he]

/-- A write of a value with the loan identifiers of the overwritten one keeps the loan
    identifiers of the root. -/
theorem Write.loans_eq {w w' nt : Value} {P : PathElems} (h : Write w P nt w')
    (hold : ∀ r, Read w P r → nt.loans = r.loans) : w'.loans = w.loans := by
  induction h with
  | base hP hout =>
      subst hout
      exact hold _ (.base hP rfl)
  | fieldTuple hv hl hP hout _ ih =>
      subst hv hout
      simp only [Value.loans]
      exact Values.loans_set_eq hl (ih fun r hr => hold r (.fieldTuple rfl hl hP hr))
  | fieldAdt hv hl hP hout _ ih =>
      subst hv hout
      simp only [Value.loans]
      rw [Values.loans_set_eq hl (ih fun r hr => hold r (.fieldAdt rfl hl hP hr))]
  | fieldVariants hv hl hP hout _ ih =>
      subst hv hout
      simp only [Value.loans]
      rw [Values.loans_set_eq hl (ih fun r hr => hold r (.fieldVariants rfl hl hP hr))]
  | var hv hP hout _ ih =>
      subst hv hout
      simp only [Value.loans]
      rw [ih fun r hr => hold r (.var rfl hP hr)]
  | derefBox hv hP hout _ ih =>
      subst hv hout
      simp only [Value.loans]
      rw [ih fun r hr => hold r (.derefBox rfl hP hr)]
  | derefMutBorrow hv hP hout _ ih =>
      subst hv hout
      simp only [Value.loans]
      rw [ih fun r hr => hold r (.derefMutBorrow rfl hP hr)]
  | pinnedMutBorrow hv hP hout _ ih =>
      subst hv hout
      simp only [Value.loans]
      rw [ih fun r hr => hold r (.pinnedMutBorrow rfl hP hr)]
  | cyclicMutBorrow hv hP hout _ ih =>
      subst hv hout
      simp only [Value.loans]
      rw [ih fun r hr => hold r (.cyclicMutBorrow rfl hP hr)]
  | virtualMutLoan hv hP hout _ ih =>
      subst hv hout
      simp only [Value.loans]
      rw [ih fun r hr => hold r (.virtualMutLoan rfl hP hr)]
  | fakeMutLoan hv hP hout _ ih =>
      subst hv hout
      simp only [Value.loans]
      rw [ih fun r hr => hold r (.fakeMutLoan rfl hP hr)]
  | bot hv hP hout _ ih =>
      subst hv hout
      simp only [Value.loans]
      rw [ih fun r hr => hold r (.bot rfl hP hr)]
  | deadMutBorrow hv hP hout _ ih =>
      subst hv hout
      simp only [Value.loans]
      rw [ih fun r hr => hold r (.deadMutBorrow rfl hP hr)]
  | deadShrBorrow hv hP hout _ ih =>
      subst hv hout
      simp only [Value.loans]
      rw [ih fun r hr => hold r (.deadShrBorrow rfl hP hr)]
  | shrLoan hv hP hout _ ih =>
      subst hv hout
      simp only [Value.loans]
      rw [ih fun r hr => hold r (.shrLoan rfl hP hr)]
  | activatedResBorrow hv hP hout _ ih =>
      subst hv hout
      simp only [Value.loans]
      rw [ih fun r hr => hold r (.activatedResBorrow rfl hP hr)]
  | resLoan hv hP hout _ ih =>
      subst hv hout
      simp only [Value.loans]
      rw [ih fun r hr => hold r (.resLoan rfl hP hr)]
  | activatedResLoan hv hP hout _ ih =>
      subst hv hout
      simp only [Value.loans]
      rw [ih fun r hr => hold r (.activatedResLoan rfl hP hr)]
  | cyclicResLoan hv hP hout _ ih =>
      subst hv hout
      simp only [Value.loans]
      rw [ih fun r hr => hold r (.cyclicResLoan rfl hP hr)]
  | ifThenElse hv hP hout _ ih =>
      subst hv hout
      simp only [Value.loans]
      rw [ih fun r hr => hold r (.ifThenElse rfl hP hr)]

private theorem List.flatMap_set_eq' {α β : Type} (f : α → List β) :
    ∀ {l : List α} {i : Nat} {x y : α}, l[i]? = some y → f x = f y →
      (l.set i x).flatMap f = l.flatMap f
  | [], _, _, _, h, _ => by simp at h
  | a :: l, 0, x, y, h, he => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp [he]
  | a :: l, i + 1, x, y, h, he => by
      simp only [List.getElem?_cons_succ] at h
      simp [List.flatMap_set_eq' f h he]

/-- An environment write of a value with the loan identifiers of the overwritten one keeps the
    loan identifiers of the environment. -/
theorem EnvWrite.loans_eq {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) (hnt : new.loans = old.loans) :
    Ω'.loans = Ω.loans := by
  cases hw with
  | @base root root' hl hw hΩ =>
      subst hΩ
      have hroot : root'.loans = root.loans := by
        refine hw.loans_eq fun r hr' => ?_
        cases hr with
        | base hl' hinner =>
            have he := Option.some.inj (hl'.symm.trans hl)
            subst he
            rw [Read.det hr' hinner, hnt]
      obtain ⟨q, hq, hqv⟩ := Option.map_eq_some_iff.mp hl
      obtain ⟨b, w⟩ := q
      change w = root at hqv
      subst hqv
      rw [Env.loans, Env.loans, Env.bindings_update Ω π.pos root' (b := b) (w := w)
        (by simpa using hq)]
      exact List.flatMap_set_eq' _ (by simpa using hq) hroot

end BorrowCheck.LLBCA

end
