module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.EnvLemmas
public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.BC.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PairingTransport

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLive LftDead)

private theorem Read.lit_eq {q : Option (SymbolId × Bool)} {lv : Literal}
    {projs : PathElems} {r : Value}
    (h : Read (.lit q lv) projs r) : projs = [] ∧ r = .lit q lv := by
  cases h with
  | base hp he => exact ⟨hp, he⟩
  | var he0 _ _ => simp at he0
  | derefBox he0 _ _ => simp at he0
  | derefMutBorrow he0 _ _ => simp at he0
  | deadMutBorrow he0 _ _ => simp at he0
  | deadShrBorrow he0 _ _ => simp at he0
  | cyclicMutBorrow he0 _ _ => simp at he0
  | virtualMutLoan he0 _ _ => simp at he0
  | fakeMutLoan he0 _ _ => simp at he0
  | bot he0 _ _ => simp at he0
  | shrLoan he0 _ _ => simp at he0
  | fieldTuple he0 _ _ _ => simp at he0
  | fieldAdt he0 _ _ _ => simp at he0
  | resLoan he0 | activatedResLoan he0 | activatedResBorrow he0 | cyclicResLoan he0 => cases he0
  | ifThenElse he0 => cases he0

private theorem Read.loanFree_ne_mutLoan {v : Value} {projs : PathElems}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hv : v.loans = [])
    (h : Read v projs (.mutLoan vis ℓ α₀ α τ_f τs)) : False := by
  have hmem := h.loans_subset ℓ (by simp [Value.loans])
  rw [hv] at hmem
  simp at hmem

private theorem Read.loanFree_ne_mutBorrow {v : Value} {projs : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v_c : Value}
    (hv : v.loans = [])
    (h : Read v projs (.mutBorrow ℓ α₀ α τ_p v_c)) : False := by
  have hmem := h.loans_subset ℓ (by simp [Value.loans])
  rw [hv] at hmem
  simp at hmem

private theorem Read.loanFree_ne_shrLoan {v : Value} {projs : PathElems}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {v_inner : Value}
    (hv : v.loans = [])
    (h : Read v projs (.shrLoan vis ℓ α v_inner)) : False := by
  have hmem := h.loans_subset ℓ (by simp [Value.loans])
  rw [hv] at hmem
  simp at hmem

private theorem Read.loanFree_ne_shrBorrow {v : Value} {projs : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ₀ : BC.Value}
    {α : Option Lifetime} {τ : BC.Value}
    (hv : v.loans = [])
    (h : Read v projs (.shrBorrow ℓ α₀ τ₀ α τ)) : False := by
  have hmem := h.loans_subset ℓ (by simp [Value.loans])
  rw [hv] at hmem
  simp at hmem

/-- A value that *is* a loan owns that loan, so its loan list is nonempty.
    Used to feed the merged UNICITY fields into path-transport lemmas that are
    stated for values carrying at least one loan. -/
private theorem Value.loans_ne_nil_of_loanId {v : Value} {ℓ : LoanId}
    (h : v.loanId = some ℓ) : v.loans ≠ [] := by
  rcases Value.loanId_eq_some_iff.mp h with
    ⟨vis, α₀, α, τ_f, τs, rfl⟩ | ⟨vis, Α_c, α, τ_f, τs, rfl⟩ | ⟨vis, α, w, rfl⟩ |
    ⟨res, α₀, α, p, c, vis, β₀, β, f, ts, rfl⟩ | ⟨vis, Α_c, β₀, β, f, ts, c, rfl⟩
  · simp [Value.loans]
  · simp [Value.loans]
  · simp [Value.loans]
  · simp [Value.loans]
  · simp [Value.loans]

/-- A value that *is* a mutable borrow owns its loan identifier, so its loan
    list is nonempty. -/
private theorem Value.loans_ne_nil_of_mutBorrowId {v : Value} {ℓ : LoanId}
    (h : v.mutBorrowId = some ℓ) : v.loans ≠ [] := by
  rcases Value.mutBorrowId_eq_some_iff.mp h with
    ⟨α₀, α, τ_p, w, rfl⟩ | ⟨Α_c, β, τ_p, τ_c, w, rfl⟩ |
    ⟨res_b, α₀, α, p, ts, β₀, β, f, rfl⟩ | ⟨Α_c, β₀, β, f, p, ts, rfl⟩
  · simp [Value.loans]
  · simp [Value.loans]
  · simp [Value.loans]
  · simp [Value.loans]

private theorem Value.loans_ne_nil_of_owner {v : Value}
    (h : v.loanId ≠ none ∨ v.mutBorrowId ≠ none) : v.loans ≠ [] := by
  rcases h with hl | hb
  · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.mp hl
    exact Value.loans_ne_nil_of_loanId hℓ
  · obtain ⟨ℓ, hℓ⟩ := Option.ne_none_iff_exists'.mp hb
    exact Value.loans_ne_nil_of_mutBorrowId hℓ
private theorem Path.disjoint_succ {i j : Nat} {pi pj : PathElems} :
    Path.Disjoint ⟨i + 1, pi⟩ ⟨j + 1, pj⟩ ↔
      Path.Disjoint ⟨i, pi⟩ ⟨j, pj⟩ := by
  unfold Path.Disjoint Path.IsPrefix
  simp

theorem shiftPath_injective : Function.Injective shiftPath := by
  rintro ⟨i, P⟩ ⟨j, Q⟩ h
  simp only [shiftPath, Path.mk.injEq] at h ⊢
  exact ⟨Nat.add_right_cancel h.1, h.2⟩

theorem consAnon_loanFree_read_succ {v0 : Value} {Ω : Env}
    {pos : Nat} {pj : PathElems} {r : Value}
    (hlf : v0.loans = []) (hnl : r.loans ≠ [])
    (h : EnvRead (Env.consAnon v0 Ω) ⟨pos, pj⟩ r) :
    ∃ i, pos = i + 1 ∧ EnvRead Ω ⟨i, pj⟩ r := by
  cases pos with
  | zero =>
      rw [consAnon_envRead_zero] at h
      exfalso
      obtain ⟨ℓ, hℓ⟩ : ∃ ℓ, ℓ ∈ r.loans := by
        cases hr : r.loans with
        | nil => exact absurd hr hnl
        | cons ℓ ls => exact ⟨ℓ, by simp⟩
      have hmem := h.loans_subset ℓ hℓ
      rw [hlf] at hmem
      simp at hmem
  | succ i =>
      rw [consAnon_envRead_succ] at h
      exact ⟨i, rfl, h⟩

/-- Pushing a loan-free value preserves `Env.CyclicSetJustified`: the anchors
    all live in the tail. -/
theorem cyclicSetJustified_consAnon_loanFree {Γ : LftCtx} {v0 : Value} {Ω : Env}
    (hlf : v0.loans = []) (h : Env.CyclicSetJustified Γ Ω) :
    Env.CyclicSetJustified Γ (Env.consAnon v0 Ω) :=
  h.mapEnv shiftPath shiftPath_append
    (fun hr => consAnon_envRead_succ.mpr hr)
    (fun hr => consAnon_envRead_succ.mpr hr)
    (fun hr => consAnon_envRead_succ.mpr hr)
    (fun {π _ _ _ _ _ _} hr => by
      obtain ⟨i, P⟩ := π
      obtain ⟨j, rfl, hr'⟩ := consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hr
      exact ⟨⟨j, P⟩, rfl, hr'⟩)
    (fun {π _ _ _ _ _ _ _} hr => by
      obtain ⟨i, P⟩ := π
      obtain ⟨j, rfl, hr'⟩ := consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hr
      exact ⟨⟨j, P⟩, rfl, hr'⟩)

/-- Pushing a loan-free value preserves `Env.CyclicSetComplete`: every jump
    target, shared loan and anchor lives in the tail. -/
theorem cyclicSetComplete_consAnon_loanFree {Γ : LftCtx} {v0 : Value} {Ω : Env}
    (hlf : v0.loans = []) (h : Env.CyclicSetComplete Γ Ω) :
    Env.CyclicSetComplete Γ (Env.consAnon v0 Ω) :=
  h.mapEnvBack shiftPath shiftPath_injective shiftPath_append
    (fun {π _ _ _ _} hr => by
      obtain ⟨i, P⟩ := π
      obtain ⟨j, rfl, hr'⟩ := consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hr
      exact ⟨⟨j, P⟩, rfl, hr'⟩)
    (fun {π _ _ _ _ _ _} hr => by
      obtain ⟨i, P⟩ := π
      obtain ⟨j, rfl, hr'⟩ := consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hr
      exact ⟨⟨j, P⟩, rfl, hr'⟩)
    (fun {π _ _ _ _ _ _ _ _} hr => by
      obtain ⟨i, P⟩ := π
      obtain ⟨j, rfl, hr'⟩ := consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hr
      exact ⟨⟨j, P⟩, rfl, hr'⟩)
    (fun {π _ _ _ _ _ _} hr => by
      obtain ⟨i, P⟩ := π
      obtain ⟨j, rfl, hr'⟩ := consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hr
      exact ⟨⟨j, P⟩, rfl, hr'⟩)
    (fun {π _ _ _ _ _ _ _} hr => by
      obtain ⟨i, P⟩ := π
      obtain ⟨j, rfl, hr'⟩ := consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hr
      exact ⟨⟨j, P⟩, rfl, hr'⟩)

/-- Insert a locally well-formed, live, loan-free value whose physical symbolic
    reads originate in the source environment with the same identifier and
    literal value, and whose physical conditional reads originate there with the same
    guard and Boolean bit (not necessarily the same payload or alternative).
    Loan-freedom transports ownership through the tail; the two provenance
    premises separately preserve internal and cross-environment agreement. -/
theorem wf_consAnon_loanFree_literalValues {Δ : TyVarCtx} {Γ : LftCtx} {v0 : Value} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hlf : v0.loans = [])
    (hwt : Value.WellFormed D Δ Γ ∅ v0)
    (hal : Value.AllValidLifetimes Γ v0)
    (hsymbols : ∀ {P s vis lv}, Read v0 P (.lit (some (s, vis)) lv) →
      ∃ π vis' lv', lv.lit = lv'.lit ∧ EnvRead Ω π (.lit (some (s, vis')) lv'))
    (hconditionals : ∀ {P s b v τ}, Read v0 P (.ifThenElse s b v τ) →
      ∃ π v' τ', EnvRead Ω π (.ifThenElse s b v' τ')) :
    Env.WellFormedAndLive D Δ Γ (Env.consAnon v0 Ω) := by
  have symbols : ∀ {π s vis lv}, EnvRead (Env.consAnon v0 Ω) π (.lit (some (s, vis)) lv) →
      ∃ ρ vis' lv', lv.lit = lv'.lit ∧ EnvRead Ω ρ (.lit (some (s, vis')) lv') := by
    rintro ⟨i, P⟩ s vis lv hr
    cases i with
    | zero => exact hsymbols (consAnon_envRead_zero.mp hr)
    | succ i => exact ⟨⟨i, P⟩, vis, lv, rfl, consAnon_envRead_succ.mp hr⟩
  have conditionals : ∀ {π s b v τ},
      EnvRead (Env.consAnon v0 Ω) π (.ifThenElse s b v τ) →
      ∃ ρ v' τ', EnvRead Ω ρ (.ifThenElse s b v' τ') := by
    rintro ⟨i, P⟩ s b v τ hr
    cases i with
    | zero => exact hconditionals (consAnon_envRead_zero.mp hr)
    | succ i => exact ⟨⟨i, P⟩, v, τ, consAnon_envRead_succ.mp hr⟩
  have hpairs : (Env.consAnon v0 Ω).ReservedPairs D Δ Γ := by
    apply hwf.toWellFormed.reservedPairs.relocate
    · intro π v ho hr
      obtain ⟨i, he, hi⟩ := consAnon_loanFree_read_succ hlf (Value.loans_ne_nil_of_owner ho) hr
      exact ⟨⟨i, π.projs⟩, hi⟩
    · intro π v ho hr
      exact ⟨shiftPath π, consAnon_envRead_succ.mpr hr⟩
  refine
    { declsWf := hwf.declsWf
      tyVarsWf := hwf.tyVarsWf
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := hpairs.rlToRb
      rbToRl := hpairs.rbToRl
      crlToCrb := hpairs.crlToCrb
      crbToCrl := hpairs.crbToCrl
      cyclicSetJustified :=
        cyclicSetJustified_consAnon_loanFree hlf hwf.cyclicSetJustified'
      cyclicSetComplete :=
        cyclicSetComplete_consAnon_loanFree hlf hwf.cyclicSetComplete'
      loanUnique := ?_
      borrowUnique := ?_
      sbToSl := ?_
      allLive := ?_
      symbolicAgreement := fun hr hr' => by
        obtain ⟨ρ, vis, lv, he, hs⟩ := symbols hr
        obtain ⟨ρ', vis', lv', he', hs'⟩ := symbols hr'
        exact he.trans ((hwf.symbolicAgreement hs hs').trans he'.symm)
      symbolicConditionalAgreement := fun hr hr' => by
        obtain ⟨ρ, vis, lv, he, hs⟩ := symbols hr
        obtain ⟨ρ', v', τ', hs'⟩ := conditionals hr'
        exact he.trans (hwf.symbolicConditionalAgreement hs hs')
      conditionalAgreement := fun hr hr' => by
        obtain ⟨ρ, v, τ, hs⟩ := conditionals hr
        obtain ⟨ρ', v', τ', hs'⟩ := conditionals hr'
        exact hwf.conditionalAgreement hs hs' }
  · intro p hp
    simp only [Env.bindings_consAnon, List.mem_cons] at hp
    rcases hp with hp | hp
    · subst hp
      exact hwt
    · exact hwf.bindingsWf p hp
  · rintro ⟨il, ppl⟩ vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨i, rfl, hread'⟩ :=
      consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hread
    obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur, hEb, hrel⟩ :=
      hwf.mlToMb hread'
    obtain ⟨ib, ppb⟩ := π_b
    exact ⟨⟨ib + 1, ppb⟩, α_b₀, α_b, τ_p, v_cur,
      (consAnon_envRead_succ (v := v0)).mpr hEb, hrel⟩
  · rintro ⟨ib, ppb⟩ ℓ α_b₀ α_b τ_p v_cur hread
    obtain ⟨i, rfl, hread'⟩ :=
      consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hread
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hEl, hrel⟩ :=
      hwf.mbToMl hread'
    obtain ⟨il, ppl⟩ := π_l
    exact ⟨⟨il + 1, ppl⟩, vis, α_l₀, α_l, τ_f, τs,
      (consAnon_envRead_succ (v := v0)).mpr hEl, hrel⟩
  · rintro ⟨il, ppl⟩ vis ℓ Α_c α τ_f τs hread
    obtain ⟨i, rfl, hread'⟩ :=
      consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hread
    obtain ⟨π_b, β, τ_p, τ_c, v_c, hEb, htype⟩ := hwf.cmlToCmb hread'
    obtain ⟨ib, ppb⟩ := π_b
    exact ⟨⟨ib + 1, ppb⟩, β, τ_p, τ_c, v_c,
      (consAnon_envRead_succ (v := v0)).mpr hEb, htype⟩
  · rintro ⟨ib, ppb⟩ ℓ Α_c β τ_p τ_c v_c hread
    obtain ⟨i, rfl, hread'⟩ :=
      consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hread
    obtain ⟨π_l, vis, α, τ_f, τs, hEl, htype⟩ := hwf.cmbToCml hread'
    obtain ⟨il, ppl⟩ := π_l
    exact ⟨⟨il + 1, ppl⟩, vis, α, τ_f, τs,
      (consAnon_envRead_succ (v := v0)).mpr hEl, htype⟩
  · rintro ⟨i, pi⟩ ⟨i', pi'⟩ ℓ v v' hr hr' hid hid'
    obtain ⟨j, rfl, hj⟩ :=
      consAnon_loanFree_read_succ hlf (Value.loans_ne_nil_of_loanId hid) hr
    obtain ⟨j', rfl, hj'⟩ :=
      consAnon_loanFree_read_succ hlf (Value.loans_ne_nil_of_loanId hid') hr'
    cases hwf.loanUnique hj hj' hid hid'
    rfl
  · rintro ⟨i, pi⟩ ⟨i', pi'⟩ ℓ v v' hr hr' hid hid'
    obtain ⟨j, rfl, hj⟩ :=
      consAnon_loanFree_read_succ hlf (Value.loans_ne_nil_of_mutBorrowId hid) hr
    obtain ⟨j', rfl, hj'⟩ :=
      consAnon_loanFree_read_succ hlf
        (Value.loans_ne_nil_of_mutBorrowId hid') hr'
    cases hwf.borrowUnique hj hj' hid hid'
    rfl
  · rintro ⟨ib, ppb⟩ ℓ α₀ τ₀ α τ hread
    obtain ⟨i, rfl, hread'⟩ :=
      consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hread
    obtain ⟨π_l, vis, β, v_l, hEl, hle, hsub⟩ :=
      hwf.sbToSl hread'
    obtain ⟨il, ppl⟩ := π_l
    exact ⟨⟨il + 1, ppl⟩, vis, β, v_l,
      (consAnon_envRead_succ (v := v0)).mpr hEl, hle, hsub⟩
  · intro p hp
    simp only [Env.bindings_consAnon, List.mem_cons] at hp
    rcases hp with hp | hp
    · subst hp
      exact hal
    · exact hwf.allLive p hp

theorem wf_consAnon_loanFree {Δ : TyVarCtx} {Γ : LftCtx} {v0 : Value} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hlf : v0.loans = [])
    (hwt : Value.WellFormed D Δ Γ ∅ v0)
    (hal : Value.AllValidLifetimes Γ v0)
    (hsymbols : ∀ {P s vis lv}, Read v0 P (.lit (some (s, vis)) lv) →
      ∃ π, EnvRead Ω π (.lit (some (s, vis)) lv))
    (hconditionals : ∀ {P s b v τ}, Read v0 P (.ifThenElse s b v τ) →
      ∃ π v' τ', EnvRead Ω π (.ifThenElse s b v' τ')) :
    Env.WellFormedAndLive D Δ Γ (Env.consAnon v0 Ω) := by
  apply wf_consAnon_loanFree_literalValues hwf hlf hwt hal
  · intro P s vis lv hr
    obtain ⟨π, hπ⟩ := hsymbols hr
    exact ⟨π, vis, lv, rfl, hπ⟩
  · exact hconditionals

def tailPath : Path → Path
  | ⟨0, P⟩ => ⟨0, P⟩
  | ⟨i + 1, P⟩ => ⟨i, P⟩

@[simp]
theorem tailPath_append (π : Path) (e : PathElem) :
    tailPath (π ++ [e]) = tailPath π ++ [e] := by
  obtain ⟨i, P⟩ := π
  cases i with
  | zero => rfl
  | succ i => rfl

private theorem tail_read_loanFree {v0 : Value} {Ω : Env} {π : Path} {r : Value}
    (hlf : v0.loans = []) (hnl : r.loans ≠ [])
    (h : EnvRead (Env.consAnon v0 Ω) π r) : EnvRead Ω (tailPath π) r := by
  obtain ⟨pos, projs⟩ := π
  obtain ⟨i, rfl, h'⟩ := consAnon_loanFree_read_succ hlf hnl h
  exact h'

/-- Dropping a loan-free head preserves `Env.CyclicSetJustified`. -/
private theorem cyclicSetJustified_tail_loanFree {Γ : LftCtx} {v0 : Value} {Ω : Env}
    (hlf : v0.loans = []) (h : Env.CyclicSetJustified Γ (Env.consAnon v0 Ω)) :
    Env.CyclicSetJustified Γ Ω :=
  h.mapEnv tailPath tailPath_append
    (fun hr => tail_read_loanFree hlf (by simp [Value.loans]) hr)
    (fun hr => tail_read_loanFree hlf (by simp [Value.loans]) hr)
    (fun hr => tail_read_loanFree hlf (by simp [Value.loans]) hr)
    (fun {π _ _ _ _ _ _} hr => ⟨shiftPath π, by obtain ⟨i, P⟩ := π; rfl, consAnon_envRead_succ.mpr hr⟩)
    (fun {π _ _ _ _ _ _ _} hr => ⟨shiftPath π, by obtain ⟨i, P⟩ := π; rfl, consAnon_envRead_succ.mpr hr⟩)

/-- Dropping a loan-free head preserves `Env.CyclicSetComplete`. -/
private theorem cyclicSetComplete_tail_loanFree {Γ : LftCtx} {v0 : Value} {Ω : Env}
    (h : Env.CyclicSetComplete Γ (Env.consAnon v0 Ω)) :
    Env.CyclicSetComplete Γ Ω :=
  h.mapEnv shiftPath shiftPath_append
    (fun hr => consAnon_envRead_succ.mpr hr) (fun hr => consAnon_envRead_succ.mpr hr)
    (fun hr => consAnon_envRead_succ.mpr hr) (fun hr => consAnon_envRead_succ.mpr hr)
    (fun hr => consAnon_envRead_succ.mpr hr)

private theorem PlaceEval.tail_consAnon_loanFree {Γ : LftCtx} {v0 : Value}
    {Ω : Env} {π π' : Path} {v v' : Value} {P : Projs} {k : Capa}
    (hlf : v0.loans = [])
    (h : PlaceEval Γ (Env.consAnon v0 Ω) π v P k v' π') :
    PlaceEval Γ Ω (tailPath π) v P k v' (tailPath π') :=
  h.mapEnv tailPath tailPath_append
    (fun {π} {vis} {ℓ} {α} {v} hread => by
      obtain ⟨pos, projs⟩ := π
      obtain ⟨i, hpos, hread'⟩ :=
        consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hread
      cases pos with
      | zero => omega
      | succ j =>
          injection hpos with hji
          subst i
          exact hread')
    (fun {π} {ℓ} {Α_c} {β} {τ_p τ_c} {v} hread => by
      obtain ⟨pos, projs⟩ := π
      obtain ⟨i, hpos, hread'⟩ :=
        consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hread
      cases pos with
      | zero => omega
      | succ j =>
          injection hpos with hji
          subst i
          exact hread')
    (fun {π} {vis} {ℓ} {Α_c} {β₀ β} {τ_f} {τs} {v} hread => by
      obtain ⟨pos, projs⟩ := π
      obtain ⟨i, hpos, hread'⟩ :=
        consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hread
      cases pos with
      | zero => omega
      | succ j =>
          injection hpos with hji
          subst i
          exact hread')

theorem wf_tail_loanFree {Δ : TyVarCtx} {Γ : LftCtx} {v0 : Value} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ (Env.consAnon v0 Ω))
    (hlf : v0.loans = []) :
    Env.WellFormedAndLive D Δ Γ Ω := by
  have hpairs : Ω.ReservedPairs D Δ Γ := by
    apply hwf.toWellFormed.reservedPairs.relocate
    · intro π v ho hr
      exact ⟨shiftPath π, consAnon_envRead_succ.mpr hr⟩
    · intro π v ho hr
      obtain ⟨i, he, hi⟩ := consAnon_loanFree_read_succ hlf (Value.loans_ne_nil_of_owner ho) hr
      exact ⟨⟨i, π.projs⟩, hi⟩
  refine
    { declsWf := hwf.declsWf
      tyVarsWf := hwf.tyVarsWf
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := hpairs.rlToRb
      rbToRl := hpairs.rbToRl
      crlToCrb := hpairs.crlToCrb
      crbToCrl := hpairs.crbToCrl
      cyclicSetJustified :=
        cyclicSetJustified_tail_loanFree hlf hwf.cyclicSetJustified'
      cyclicSetComplete := cyclicSetComplete_tail_loanFree hwf.cyclicSetComplete'
      loanUnique := ?_
      borrowUnique := ?_
      sbToSl := ?_
      allLive := ?_
      symbolicAgreement := fun hr hr' =>
        hwf.symbolicAgreement (consAnon_envRead_succ.mpr hr) (consAnon_envRead_succ.mpr hr')
      symbolicConditionalAgreement := fun hr hr' =>
        hwf.symbolicConditionalAgreement (consAnon_envRead_succ.mpr hr) (consAnon_envRead_succ.mpr hr')
      conditionalAgreement := fun hr hr' =>
        hwf.conditionalAgreement (consAnon_envRead_succ.mpr hr) (consAnon_envRead_succ.mpr hr') }
  · intro p hp
    exact hwf.bindingsWf p (by
      simp only [Env.bindings_consAnon, List.mem_cons]
      exact Or.inr hp)
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur, hEb, hrel⟩ :=
      hwf.mlToMb ((consAnon_envRead_succ (v := v0)).mpr hread)
    obtain ⟨ib, ppb⟩ := π_b
    obtain ⟨j, rfl, hEb'⟩ :=
      consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hEb
    exact ⟨⟨j, ppb⟩, α_b₀, α_b, τ_p, v_cur, hEb', hrel⟩
  · intro π_b ℓ α_b₀ α_b τ_p v_cur hread
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hEl, hrel⟩ :=
      hwf.mbToMl ((consAnon_envRead_succ (v := v0)).mpr hread)
    obtain ⟨il, ppl⟩ := π_l
    obtain ⟨j, rfl, hEl'⟩ :=
      consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hEl
    exact ⟨⟨j, ppl⟩, vis, α_l₀, α_l, τ_f, τs, hEl', hrel⟩
  · intro π_l vis ℓ Α_c α τ_f τs hread
    obtain ⟨π_b, β, τ_p, τ_c, v_c, hEb, htype⟩ :=
      hwf.cmlToCmb ((consAnon_envRead_succ (v := v0)).mpr hread)
    obtain ⟨ib, ppb⟩ := π_b
    obtain ⟨j, rfl, hEb'⟩ :=
      consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hEb
    exact ⟨⟨j, ppb⟩, β, τ_p, τ_c, v_c, hEb', htype⟩
  · intro π_b ℓ Α_c β τ_p τ_c v_c hread
    obtain ⟨π_l, vis, α, τ_f, τs, hEl, htype⟩ :=
      hwf.cmbToCml ((consAnon_envRead_succ (v := v0)).mpr hread)
    obtain ⟨il, ppl⟩ := π_l
    obtain ⟨j, rfl, hEl'⟩ :=
      consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hEl
    exact ⟨⟨j, ppl⟩, vis, α, τ_f, τs, hEl', htype⟩
  · intro π π' ℓ v v' hr hr' hid hid'
    have heq := hwf.loanUnique
      ((consAnon_envRead_succ (v := v0)).mpr hr)
      ((consAnon_envRead_succ (v := v0)).mpr hr') hid hid'
    exact shiftPath_injective heq
  · intro π π' ℓ v v' hr hr' hid hid'
    have heq := hwf.borrowUnique
      ((consAnon_envRead_succ (v := v0)).mpr hr)
      ((consAnon_envRead_succ (v := v0)).mpr hr') hid hid'
    exact shiftPath_injective heq
  · intro π_b ℓ α₀ τ₀ α τ hread
    obtain ⟨π_l, vis, β, v_l, hEl, hle, hsub⟩ :=
      hwf.sbToSl ((consAnon_envRead_succ (v := v0)).mpr hread)
    obtain ⟨il, ppl⟩ := π_l
    obtain ⟨j, rfl, hEl'⟩ :=
      consAnon_loanFree_read_succ hlf (by simp [Value.loans]) hEl
    exact ⟨⟨j, ppl⟩, vis, β, v_l, hEl', hle, hsub⟩
  · intro p hp
    exact hwf.allLive p (by
      simp only [Env.bindings_consAnon, List.mem_cons]
      exact Or.inr hp)

def boxShift : Path → Path
  | ⟨0, P⟩ => ⟨0, PathElem.deref :: P⟩
  | ⟨i + 1, P⟩ => ⟨i + 1, P⟩

private theorem boxShift_injective : Function.Injective boxShift := by
  intro π π' h
  obtain ⟨i, P⟩ := π
  obtain ⟨i', P'⟩ := π'
  cases i with
  | zero =>
      cases i' with
      | zero =>
          simp only [boxShift, Path.mk.injEq] at h ⊢
          exact ⟨trivial, (List.cons.inj h.2).2⟩
      | succ i' => simp [boxShift] at h
  | succ i =>
      cases i' with
      | zero => simp [boxShift] at h
      | succ i' =>
          simp only [boxShift, Path.mk.injEq] at h ⊢
          exact h

private theorem boxShift_disjoint {π₁ π₂ : Path} :
    Path.Disjoint (boxShift π₁) (boxShift π₂) ↔
      Path.Disjoint π₁ π₂ := by
  obtain ⟨p1, pj1⟩ := π₁
  obtain ⟨p2, pj2⟩ := π₂
  cases p1 with
  | zero =>
      cases p2 with
      | zero =>
          simp [boxShift, Path.Disjoint, Path.IsPrefix,
            List.cons_prefix_cons]
      | succ j =>
          simp [boxShift, Path.Disjoint, Path.IsPrefix]
  | succ i =>
      cases p2 with
      | zero =>
          simp [boxShift, Path.Disjoint, Path.IsPrefix]
      | succ j =>
          simp [boxShift, Path.Disjoint, Path.IsPrefix]

private theorem boxShift_read_input {v : Value} {Ω : Env} {π : Path} {r : Value}
    (h : EnvRead (Env.consAnon (.box v) Ω) π r)
    (hne : ∀ w, r ≠ .box w) :
    ∃ π', π = boxShift π' ∧ EnvRead (Env.consAnon v Ω) π' r := by
  obtain ⟨p, pj⟩ := π
  cases p with
  | zero =>
      rw [consAnon_envRead_zero] at h
      cases h with
      | base _ he => exact absurd he (hne v)
      | var he0 _ _ => simp at he0
      | derefBox he0 hp hr =>
          injection he0 with hv0
          subst hv0
          subst hp
          exact ⟨⟨0, _⟩, rfl, (consAnon_envRead_zero).mpr hr⟩
      | ifThenElse he0 => cases he0
      | derefMutBorrow he0 _ _ => simp at he0
      | deadMutBorrow he0 _ _ => simp at he0
      | deadShrBorrow he0 _ _ => simp at he0
      | cyclicMutBorrow he0 _ _ => simp at he0
      | virtualMutLoan he0 _ _ => simp at he0
      | fakeMutLoan he0 _ _ => simp at he0
      | bot he0 _ _ => simp at he0
      | shrLoan he0 _ _ => simp at he0
      | fieldTuple he0 _ _ _ => simp at he0
      | fieldAdt he0 _ _ _ => simp at he0
      | resLoan he0 | activatedResLoan he0 | activatedResBorrow he0 | cyclicResLoan he0 => cases he0
  | succ i =>
      rw [consAnon_envRead_succ] at h
      exact ⟨⟨i + 1, pj⟩, rfl,
        (consAnon_envRead_succ (v := v)).mpr h⟩

private theorem boxShift_read_output {v : Value} {Ω : Env} {π' : Path} {r : Value}
    (h : EnvRead (Env.consAnon v Ω) π' r) :
    EnvRead (Env.consAnon (.box v) Ω) (boxShift π') r := by
  obtain ⟨p, pj⟩ := π'
  cases p with
  | zero =>
      rw [consAnon_envRead_zero] at h
      exact EnvRead.base (consAnon_lookup_zero _ _)
        (Read.derefBox rfl rfl h)
  | succ i =>
      rw [consAnon_envRead_succ] at h
      exact (consAnon_envRead_succ (v := .box v)).mpr h

@[simp]
theorem boxShift_append (π : Path) (e : PathElem) :
    boxShift (π ++ [e]) = boxShift π ++ [e] := by
  obtain ⟨i, P⟩ := π
  cases i with
  | zero => rfl
  | succ i => rfl

private theorem PlaceEval.boxShift {Γ : LftCtx} {v : Value} {Ω : Env}
    {π π' : Path} {w w' : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ (Env.consAnon v Ω) π w P k w' π') :
    PlaceEval Γ (Env.consAnon (.box v) Ω) (boxShift π) w P k w'
      (boxShift π') :=
  h.mapEnv _root_.BorrowCheck.LLBCA.boxShift boxShift_append
    boxShift_read_output boxShift_read_output boxShift_read_output

private theorem cyclicSetJustified_box {Γ : LftCtx} {v : Value} {Ω : Env}
    (h : Env.CyclicSetJustified Γ (Env.consAnon v Ω)) :
    Env.CyclicSetJustified Γ (Env.consAnon (.box v) Ω) :=
  h.mapEnv boxShift boxShift_append boxShift_read_output boxShift_read_output
    boxShift_read_output
    (fun hr => by
      obtain ⟨π', he, hr'⟩ := boxShift_read_input hr (by intro w hw; cases hw)
      exact ⟨π', he.symm, hr'⟩)
    (fun hr => by
      obtain ⟨π', he, hr'⟩ := boxShift_read_input hr (by intro w hw; cases hw)
      exact ⟨π', he.symm, hr'⟩)

private theorem cyclicSetComplete_box {Γ : LftCtx} {v : Value} {Ω : Env}
    (h : Env.CyclicSetComplete Γ (Env.consAnon v Ω)) :
    Env.CyclicSetComplete Γ (Env.consAnon (.box v) Ω) :=
  h.mapEnvBack boxShift boxShift_injective boxShift_append
    (fun hr => by
      obtain ⟨π', he, hr'⟩ := boxShift_read_input hr (by intro w hw; cases hw)
      exact ⟨π', he.symm, hr'⟩)
    (fun hr => by
      obtain ⟨π', he, hr'⟩ := boxShift_read_input hr (by intro w hw; cases hw)
      exact ⟨π', he.symm, hr'⟩)
    (fun hr => by
      obtain ⟨π', he, hr'⟩ := boxShift_read_input hr (by intro w hw; cases hw)
      exact ⟨π', he.symm, hr'⟩)
    (fun hr => by
      obtain ⟨π', he, hr'⟩ := boxShift_read_input hr (by intro w hw; cases hw)
      exact ⟨π', he.symm, hr'⟩)
    (fun hr => by
      obtain ⟨π', he, hr'⟩ := boxShift_read_input hr (by intro w hw; cases hw)
      exact ⟨π', he.symm, hr'⟩)

theorem wf_consAnon_box {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ (Env.consAnon v Ω)) :
    Env.WellFormedAndLive D Δ Γ (Env.consAnon (.box v) Ω) := by
  have hpairs : (Env.consAnon (.box v) Ω).ReservedPairs D Δ Γ := by
    apply hwf.toWellFormed.reservedPairs.relocate
    · intro π w ho hr
      obtain ⟨π', he, hr'⟩ := boxShift_read_input hr (by
        intro c he
        subst w
        simp [Value.loanId, Value.mutBorrowId] at ho)
      exact ⟨π', hr'⟩
    · intro π w ho hr
      exact ⟨boxShift π, boxShift_read_output hr⟩
  have hhead : (.anon, v) ∈
      (Env.consAnon v Ω).bindings := by
    simp [Env.consAnon]
  refine
    { declsWf := hwf.declsWf
      tyVarsWf := hwf.tyVarsWf
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := hpairs.rlToRb
      rbToRl := hpairs.rbToRl
      crlToCrb := hpairs.crlToCrb
      crbToCrl := hpairs.crbToCrl
      cyclicSetJustified := cyclicSetJustified_box hwf.cyclicSetJustified'
      cyclicSetComplete := cyclicSetComplete_box hwf.cyclicSetComplete'
      loanUnique := ?_
      borrowUnique := ?_
      sbToSl := ?_
      allLive := ?_
      symbolicAgreement := fun hr hr' => by
        obtain ⟨π, hπ, hr₀⟩ := boxShift_read_input hr (by intro w he; cases he)
        obtain ⟨π', hπ', hr₁⟩ := boxShift_read_input hr' (by intro w he; cases he)
        exact hwf.symbolicAgreement hr₀ hr₁
      symbolicConditionalAgreement := fun hr hr' => by
        obtain ⟨π, hπ, hr₀⟩ := boxShift_read_input hr (by intro w he; cases he)
        obtain ⟨π', hπ', hr₁⟩ := boxShift_read_input hr' (by intro w he; cases he)
        exact hwf.symbolicConditionalAgreement hr₀ hr₁
      conditionalAgreement := fun hr hr' => by
        obtain ⟨π, hπ, hr₀⟩ := boxShift_read_input hr (by intro w he; cases he)
        obtain ⟨π', hπ', hr₁⟩ := boxShift_read_input hr' (by intro w he; cases he)
        exact hwf.conditionalAgreement hr₀ hr₁ }
  · intro p hp
    simp only [Env.bindings_consAnon, List.mem_cons] at hp
    rcases hp with hp | hp
    · subst hp
      change Value.WellFormed D Δ Γ ∅ v
      exact hwf.bindingsWf _ hhead
    · exact hwf.bindingsWf p (by
        simp only [Env.bindings_consAnon, List.mem_cons]
        exact Or.inr hp)
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨π_l', hπl, hread'⟩ :=
      boxShift_read_input hread (by intro w hw; simp at hw)
    obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur, hEb, hrel⟩ :=
      hwf.mlToMb hread'
    exact ⟨boxShift π_b, α_b₀, α_b, τ_p, v_cur,
      boxShift_read_output hEb, hrel⟩
  · intro π_b ℓ α_b₀ α_b τ_p v_cur hread
    obtain ⟨π_b', hπb, hread'⟩ :=
      boxShift_read_input hread (by intro w hw; simp at hw)
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hEl, hrel⟩ :=
      hwf.mbToMl hread'
    exact ⟨boxShift π_l, vis, α_l₀, α_l, τ_f, τs,
      boxShift_read_output hEl, hrel⟩
  · intro π_l vis ℓ Α_c α τ_f τs hread
    obtain ⟨π_l', hπl, hread'⟩ :=
      boxShift_read_input hread (by intro w hw; simp at hw)
    obtain ⟨π_b, β, τ_p, τ_c, v_c, hEb, htype⟩ := hwf.cmlToCmb hread'
    exact ⟨boxShift π_b, β, τ_p, τ_c, v_c,
      boxShift_read_output hEb, htype⟩
  · intro π_b ℓ Α_c β τ_p τ_c v_c hread
    obtain ⟨π_b', hπb, hread'⟩ :=
      boxShift_read_input hread (by intro w hw; simp at hw)
    obtain ⟨π_l, vis, α, τ_f, τs, hEl, htype⟩ := hwf.cmbToCml hread'
    exact ⟨boxShift π_l, vis, α, τ_f, τs,
      boxShift_read_output hEl, htype⟩
  · intro π π' ℓ w w' hr hr' hid hid'
    obtain ⟨π₁, hπ₁, hr₁⟩ :=
      boxShift_read_input hr (by rintro x rfl; simp [Value.loanId] at hid)
    obtain ⟨π₂, hπ₂, hr₂⟩ :=
      boxShift_read_input hr' (by rintro x rfl; simp [Value.loanId] at hid')
    rw [hπ₁, hπ₂]
    exact congrArg boxShift (hwf.loanUnique hr₁ hr₂ hid hid')
  · intro π π' ℓ w w' hr hr' hid hid'
    obtain ⟨π₁, hπ₁, hr₁⟩ :=
      boxShift_read_input hr (by rintro x rfl; simp [Value.mutBorrowId] at hid)
    obtain ⟨π₂, hπ₂, hr₂⟩ :=
      boxShift_read_input hr' (by rintro x rfl; simp [Value.mutBorrowId] at hid')
    rw [hπ₁, hπ₂]
    exact congrArg boxShift (hwf.borrowUnique hr₁ hr₂ hid hid')
  · intro π_b ℓ α₀ τ₀ α τ hread
    obtain ⟨π_b', hπb, hread'⟩ :=
      boxShift_read_input hread (by intro w hw; simp at hw)
    obtain ⟨π_l, vis, β, v_l, hEl, hle, hsub⟩ :=
      hwf.sbToSl hread'
    exact ⟨boxShift π_l, vis, β, v_l, boxShift_read_output hEl, hle, hsub⟩
  · intro p hp
    simp only [Env.bindings_consAnon, List.mem_cons] at hp
    rcases hp with hp | hp
    · subst hp
      change Value.AllValidLifetimes Γ v
      exact hwf.allLive _ hhead
    · exact hwf.allLive p (by
        simp only [Env.bindings_consAnon, List.mem_cons]
        exact Or.inr hp)

/-- **Place evaluation pulls back along `boxShift`.**

    The two environments differ only in the `□` wrapper of the binding at
    position `0`, so their reads correspond along `boxShift`. The only
    environment lookups place evaluation performs read a shared *loan*
    (`PlaceProj-Deref-SharedBorrow`) and a cyclic mutable *borrow*
    (`PlaceProj-CyclicMutableLoan`), and neither is a box, so
    `boxShift_read_input` pulls both of them back. -/
private theorem placeEval_unboxShift {Γ : LftCtx} {v : Value} {Ω : Env}
    {π π' : Path} {w w' : Value} {P : Projs} {k : Capa}
    (h : PlaceEval Γ (Env.consAnon (.box v) Ω) π w P k w' π') :
    ∀ ρ : Path, π = boxShift ρ →
      ∃ ρ' : Path, π' = boxShift ρ' ∧
        PlaceEval Γ (Env.consAnon v Ω) ρ w P k w' ρ' := by
  induction h with
  | base hP hv =>
      intro ρ hρ
      exact ⟨ρ, hρ, PlaceEval.base hP hv⟩
  | ifThenElse hv hi ih =>
      intro ρ hρ
      obtain ⟨ρ', hρ', hpe⟩ :=
        ih (ρ ++ [PathElem.ifThenElse]) (by rw [boxShift_append, hρ])
      exact ⟨ρ', hρ', PlaceEval.ifThenElse hv hpe⟩
  | derefBox hv hP _ ih =>
      intro ρ hρ
      obtain ⟨ρ', hρ', hpe⟩ :=
        ih (ρ ++ [PathElem.deref]) (by rw [boxShift_append, hρ])
      exact ⟨ρ', hρ', PlaceEval.derefBox hv hP hpe⟩
  | derefMutBorrow hv hP hk _ ih =>
      intro ρ hρ
      obtain ⟨ρ', hρ', hpe⟩ :=
        ih (ρ ++ [PathElem.deref]) (by rw [boxShift_append, hρ])
      exact ⟨ρ', hρ', PlaceEval.derefMutBorrow hv hP hk hpe⟩
  | derefMutBorrowDerefCapa hv hP hk hle _ ih =>
      intro ρ hρ
      obtain ⟨ρ', hρ', hpe⟩ :=
        ih (ρ ++ [PathElem.deref]) (by rw [boxShift_append, hρ])
      exact ⟨ρ', hρ', PlaceEval.derefMutBorrowDerefCapa hv hP hk hle hpe⟩
  | derefShrBorrow hv hread hk _ ih =>
      intro ρ hρ
      obtain ⟨ρ_l, hρ_l, hread'⟩ :=
        boxShift_read_input hread (by intro w hw; simp at hw)
      subst hρ_l
      obtain ⟨ρ', hρ', hpe⟩ :=
        ih (ρ_l ++ [PathElem.loan]) (by rw [boxShift_append])
      exact ⟨ρ', hρ', PlaceEval.derefShrBorrow hv hread' hk hpe⟩
  | cyclicMutLoan hv hread _ ih =>
      intro ρ hρ
      obtain ⟨ρ_b, hρ_b, hread'⟩ :=
        boxShift_read_input hread (by intro w hw; simp at hw)
      subst hρ_b
      obtain ⟨ρ', hρ', hpe⟩ :=
        ih (ρ_b ++ [PathElem.cycle]) (by rw [boxShift_append])
      exact ⟨ρ', hρ', PlaceEval.cyclicMutLoan hv hread' hpe⟩
  | enterDeadMutBorrow hv hk _ ih =>
      intro ρ hρ
      obtain ⟨ρ', hρ', hpe⟩ :=
        ih (ρ ++ [PathElem.bot]) (by rw [boxShift_append, hρ])
      exact ⟨ρ', hρ', PlaceEval.enterDeadMutBorrow hv hk hpe⟩
  | enterDeadShrBorrow hv hk _ ih =>
      intro ρ hρ
      obtain ⟨ρ', hρ', hpe⟩ :=
        ih (ρ ++ [PathElem.bot]) (by rw [boxShift_append, hρ])
      exact ⟨ρ', hρ', PlaceEval.enterDeadShrBorrow hv hk hpe⟩
  | enterSharedLoan hv hk _ ih =>
      intro ρ hρ
      obtain ⟨ρ', hρ', hpe⟩ :=
        ih (ρ ++ [PathElem.loan]) (by rw [boxShift_append, hρ])
      exact ⟨ρ', hρ', PlaceEval.enterSharedLoan hv hk hpe⟩
  | enterVirtualMutLoan hv hk _ ih =>
      intro ρ hρ
      obtain ⟨ρ', hρ', hpe⟩ :=
        ih (ρ ++ [PathElem.loan]) (by rw [boxShift_append, hρ])
      exact ⟨ρ', hρ', PlaceEval.enterVirtualMutLoan hv hk hpe⟩
  | enterFakeMutLoan hv _ ih =>
      intro ρ hρ
      obtain ⟨ρ', hρ', hpe⟩ :=
        ih (ρ ++ [PathElem.loan]) (by rw [boxShift_append, hρ])
      exact ⟨ρ', hρ', PlaceEval.enterFakeMutLoan hv hpe⟩
  | enterReservedLoan hv hk hi ih =>
      intro ρ hρ
      obtain ⟨ρ', hρ', hpe⟩ :=
        ih (ρ ++ [PathElem.loan]) (by rw [boxShift_append, hρ])
      exact ⟨ρ', hρ', .enterReservedLoan hv hk hpe⟩
  | enterActivatedResLoan hv hi ih =>
      intro ρ hρ
      obtain ⟨ρ', hρ', hpe⟩ :=
        ih (ρ ++ [PathElem.loan]) (by rw [boxShift_append, hρ])
      exact ⟨ρ', hρ', .enterActivatedResLoan hv hpe⟩
  | enterActivatedResBorrow hv hi ih =>
      intro ρ hρ
      obtain ⟨ρ', hρ', hpe⟩ :=
        ih (ρ ++ [PathElem.loan]) (by rw [boxShift_append, hρ])
      exact ⟨ρ', hρ', .enterActivatedResBorrow hv hpe⟩
  | cyclicResBorrow hv hP hk hr hi ih =>
      intro ρ hρ
      obtain ⟨ρ_l, hρ_l, hr'⟩ :=
        boxShift_read_input hr (by intro w hw; cases hw)
      subst hρ_l
      obtain ⟨ρ', hρ', hpe⟩ := ih (ρ_l ++ [PathElem.loan]) (by rw [boxShift_append])
      exact ⟨ρ', hρ', .cyclicResBorrow hv hP hk hr' hpe⟩
  | enterVirtualBottom hv _ ih =>
      intro ρ hρ
      obtain ⟨ρ', hρ', hpe⟩ :=
        ih (ρ ++ [PathElem.bot]) (by rw [boxShift_append, hρ])
      exact ⟨ρ', hρ', PlaceEval.enterVirtualBottom hv hpe⟩
  | fieldTuple hv hlookup hP _ ih =>
      intro ρ hρ
      obtain ⟨ρ', hρ', hpe⟩ :=
        ih (ρ ++ [PathElem.field _]) (by rw [boxShift_append, hρ])
      exact ⟨ρ', hρ', PlaceEval.fieldTuple hv hlookup hP hpe⟩
  | fieldAdt hv hlookup hP _ ih =>
      intro ρ hρ
      obtain ⟨ρ', hρ', hpe⟩ :=
        ih (ρ ++ [PathElem.field _]) (by rw [boxShift_append, hρ])
      exact ⟨ρ', hρ', PlaceEval.fieldAdt hv hlookup hP hpe⟩

private theorem cyclicSetJustified_unbox {Γ : LftCtx} {v : Value} {Ω : Env}
    (h : Env.CyclicSetJustified Γ (Env.consAnon (.box v) Ω)) :
    Env.CyclicSetJustified Γ (Env.consAnon v Ω) := by
  constructor
  · intro π vis ℓ Α_c α τ_f τs g hr hg hlive
    obtain ⟨π', ℓ', g', v', P, w, hl, hle, hlive', hp⟩ :=
      h.1 (boxShift_read_output hr) hg hlive
    obtain ⟨ρ, rfl, hl'⟩ := boxShift_read_input hl (by intro w hw; cases hw)
    obtain ⟨ρ', he, hp'⟩ := placeEval_unboxShift hp (ρ ++ [PathElem.loan])
      (boxShift_append ρ PathElem.loan).symm
    cases boxShift_injective he
    exact ⟨ρ, ℓ', g', v', P, w, hl', hle, hlive', hp'⟩
  · intro π ℓ Α_c β₀ β τ_f τ_p τs g hr hg hlive
    obtain ⟨π', ℓ', g', v', P, w, hl, hle, hlive', hp⟩ :=
      h.2 (boxShift_read_output hr) hg hlive
    obtain ⟨ρ, rfl, hl'⟩ := boxShift_read_input hl (by intro w hw; cases hw)
    obtain ⟨ρ', he, hp'⟩ := placeEval_unboxShift hp (ρ ++ [PathElem.loan])
      (boxShift_append ρ PathElem.loan).symm
    cases boxShift_injective he
    exact ⟨ρ, ℓ', g', v', P, w, hl', hle, hlive', hp'⟩

/-- **The converse of `wf_consAnon_box`: unboxing the pushed anonymous binding
    preserves environment well-formedness.**

    `Eval-Free` keeps the *content* of the freed box in the pushed anonymous
    binding, so this is the direction it needs. A box carries no lifetime and no
    loan or borrow of its own, and `Value.WellFormed` and
    `Value.AllValidLifetimes` are both transparent through `□`; every
    cross-value obligation transports by `boxShift`, whose read pullback is
    `boxShift_read_input` and whose place-evaluation pullback is
    `placeEval_unboxShift`. -/
private theorem cyclicSetComplete_unbox {Γ : LftCtx} {v : Value} {Ω : Env}
    (h : Env.CyclicSetComplete Γ (Env.consAnon (.box v) Ω)) :
    Env.CyclicSetComplete Γ (Env.consAnon v Ω) :=
  h.mapEnv boxShift boxShift_append boxShift_read_output boxShift_read_output
    boxShift_read_output boxShift_read_output boxShift_read_output

theorem wf_consAnon_unbox {Δ : TyVarCtx} {Γ : LftCtx} {v : Value} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ (Env.consAnon (.box v) Ω)) :
    Env.WellFormedAndLive D Δ Γ (Env.consAnon v Ω) := by
  have hpairs : (Env.consAnon v Ω).ReservedPairs D Δ Γ := by
    apply hwf.toWellFormed.reservedPairs.relocate
    · intro π w ho hr
      exact ⟨boxShift π, boxShift_read_output hr⟩
    · intro π w ho hr
      obtain ⟨π', he, hr'⟩ := boxShift_read_input hr (by
        intro c he
        subst w
        simp [Value.loanId, Value.mutBorrowId] at ho)
      exact ⟨π', hr'⟩
  have hhead : (.anon, Value.box v) ∈
      (Env.consAnon (.box v) Ω).bindings := by
    simp [Env.consAnon]
  refine
    { declsWf := hwf.declsWf
      tyVarsWf := hwf.tyVarsWf
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := hpairs.rlToRb
      rbToRl := hpairs.rbToRl
      crlToCrb := hpairs.crlToCrb
      crbToCrl := hpairs.crbToCrl
      cyclicSetJustified := cyclicSetJustified_unbox hwf.cyclicSetJustified'
      cyclicSetComplete := cyclicSetComplete_unbox hwf.cyclicSetComplete'
      loanUnique := ?_
      borrowUnique := ?_
      sbToSl := ?_
      allLive := ?_
      symbolicAgreement := fun hr hr' =>
        hwf.symbolicAgreement (boxShift_read_output hr) (boxShift_read_output hr')
      symbolicConditionalAgreement := fun hr hr' =>
        hwf.symbolicConditionalAgreement (boxShift_read_output hr) (boxShift_read_output hr')
      conditionalAgreement := fun hr hr' =>
        hwf.conditionalAgreement (boxShift_read_output hr) (boxShift_read_output hr') }
  · intro p hp
    simp only [Env.bindings_consAnon, List.mem_cons] at hp
    rcases hp with hp | hp
    · subst hp
      change Value.WellFormed D Δ Γ ∅ (.box v)
      exact hwf.bindingsWf _ hhead
    · exact hwf.bindingsWf p (by
        simp only [Env.bindings_consAnon, List.mem_cons]
        exact Or.inr hp)
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur, hEb, hrel⟩ :=
      hwf.mlToMb (boxShift_read_output hread)
    obtain ⟨π_b', hπb, hEb'⟩ :=
      boxShift_read_input hEb (by intro w hw; simp at hw)
    exact ⟨π_b', α_b₀, α_b, τ_p, v_cur, hEb', hrel⟩
  · intro π_b ℓ α_b₀ α_b τ_p v_cur hread
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hEl, hrel⟩ :=
      hwf.mbToMl (boxShift_read_output hread)
    obtain ⟨π_l', hπl, hEl'⟩ :=
      boxShift_read_input hEl (by intro w hw; simp at hw)
    exact ⟨π_l', vis, α_l₀, α_l, τ_f, τs, hEl', hrel⟩
  · intro π_l vis ℓ Α_c α τ_f τs hread
    obtain ⟨π_b, β, τ_p, τ_c, v_c, hEb, htype⟩ :=
      hwf.cmlToCmb (boxShift_read_output hread)
    obtain ⟨π_b', hπb, hEb'⟩ :=
      boxShift_read_input hEb (by intro w hw; simp at hw)
    exact ⟨π_b', β, τ_p, τ_c, v_c, hEb', htype⟩
  · intro π_b ℓ Α_c β τ_p τ_c v_c hread
    obtain ⟨π_l, vis, α, τ_f, τs, hEl, htype⟩ :=
      hwf.cmbToCml (boxShift_read_output hread)
    obtain ⟨π_l', hπl, hEl'⟩ :=
      boxShift_read_input hEl (by intro w hw; simp at hw)
    exact ⟨π_l', vis, α, τ_f, τs, hEl', htype⟩
  · intro π π' ℓ w w' hr hr' hid hid'
    exact boxShift_injective
      (hwf.loanUnique (boxShift_read_output hr)
        (boxShift_read_output hr') hid hid')
  · intro π π' ℓ w w' hr hr' hid hid'
    exact boxShift_injective
      (hwf.borrowUnique (boxShift_read_output hr)
        (boxShift_read_output hr') hid hid')
  · intro π_b ℓ α₀ τ₀ α τ hread
    obtain ⟨π_l, vis, β, v_l, hEl, hle, hsub⟩ :=
      hwf.sbToSl (boxShift_read_output hread)
    obtain ⟨π_l', -, hEl'⟩ :=
      boxShift_read_input hEl (by intro w hw; simp at hw)
    exact ⟨π_l', vis, β, v_l, hEl', hle, hsub⟩
  · intro p hp
    simp only [Env.bindings_consAnon, List.mem_cons] at hp
    rcases hp with hp | hp
    · subst hp
      change Value.AllValidLifetimes Γ (.box v)
      exact hwf.allLive _ hhead
    · exact hwf.allLive p (by
        simp only [Env.bindings_consAnon, List.mem_cons]
        exact Or.inr hp)

def varShift : Path → Path
  | ⟨0, P⟩ => ⟨0, PathElem.var :: P⟩
  | ⟨i + 1, P⟩ => ⟨i + 1, P⟩

private theorem varShift_injective : Function.Injective varShift := by
  intro π π' h
  obtain ⟨i, P⟩ := π
  obtain ⟨i', P'⟩ := π'
  cases i with
  | zero =>
      cases i' with
      | zero =>
          simp only [varShift, Path.mk.injEq] at h ⊢
          exact ⟨trivial, (List.cons.inj h.2).2⟩
      | succ i' => simp [varShift] at h
  | succ i =>
      cases i' with
      | zero => simp [varShift] at h
      | succ i' =>
          simp only [varShift, Path.mk.injEq] at h ⊢
          exact h

private theorem varShift_disjoint {π₁ π₂ : Path} :
    Path.Disjoint (varShift π₁) (varShift π₂) ↔
      Path.Disjoint π₁ π₂ := by
  obtain ⟨p1, pj1⟩ := π₁
  obtain ⟨p2, pj2⟩ := π₂
  cases p1 with
  | zero =>
      cases p2 with
      | zero =>
          simp [varShift, Path.Disjoint, Path.IsPrefix,
            List.cons_prefix_cons]
      | succ j =>
          simp [varShift, Path.Disjoint, Path.IsPrefix]
  | succ i =>
      cases p2 with
      | zero =>
          simp [varShift, Path.Disjoint, Path.IsPrefix]
      | succ j =>
          simp [varShift, Path.Disjoint, Path.IsPrefix]

private theorem varShift_read_input {name : String} {v : Value} {Ω : Env}
    {π : Path} {r : Value}
    (h : EnvRead (Env.consAnon (.var name v) Ω) π r)
    (hne : ∀ name inner, r ≠ .var name inner) :
    ∃ π', π = varShift π' ∧ EnvRead (Env.consAnon v Ω) π' r := by
  obtain ⟨p, pj⟩ := π
  cases p with
  | zero =>
      rw [consAnon_envRead_zero] at h
      cases h with
      | base _ he => exact absurd he (hne name v)
      | ifThenElse he0 => cases he0
      | var he0 hp hr =>
          injection he0 with hname hv
          subst_vars
          exact ⟨⟨0, _⟩, rfl, (consAnon_envRead_zero).mpr hr⟩
      | derefBox he0 _ _ => simp at he0
      | derefMutBorrow he0 _ _ => simp at he0
      | deadMutBorrow he0 _ _ => simp at he0
      | deadShrBorrow he0 _ _ => simp at he0
      | cyclicMutBorrow he0 _ _ => simp at he0
      | virtualMutLoan he0 _ _ => simp at he0
      | fakeMutLoan he0 _ _ => simp at he0
      | bot he0 _ _ => simp at he0
      | shrLoan he0 _ _ => simp at he0
      | fieldTuple he0 _ _ _ => simp at he0
      | fieldAdt he0 _ _ _ => simp at he0
      | resLoan he0 | activatedResLoan he0 | activatedResBorrow he0 | cyclicResLoan he0 => cases he0
  | succ i =>
      rw [consAnon_envRead_succ] at h
      exact ⟨⟨i + 1, pj⟩, rfl,
        (consAnon_envRead_succ (v := v)).mpr h⟩

private theorem varShift_read_output {name : String} {v : Value} {Ω : Env}
    {π' : Path} {r : Value}
    (h : EnvRead (Env.consAnon v Ω) π' r) :
    EnvRead (Env.consAnon (.var name v) Ω) (varShift π') r := by
  obtain ⟨p, pj⟩ := π'
  cases p with
  | zero =>
      rw [consAnon_envRead_zero] at h
      exact EnvRead.base (consAnon_lookup_zero _ _)
        (Read.var rfl rfl h)
  | succ i =>
      rw [consAnon_envRead_succ] at h
      exact (consAnon_envRead_succ (v := .var name v)).mpr h

@[simp]
theorem varShift_append (π : Path) (e : PathElem) :
    varShift (π ++ [e]) = varShift π ++ [e] := by
  obtain ⟨i, P⟩ := π
  cases i with
  | zero => rfl
  | succ i => rfl

private theorem PlaceEval.varShift {Γ : LftCtx} {name : String}
    {v : Value} {Ω : Env} {π π' : Path} {w w' : Value}
    {P : Projs} {k : Capa}
    (h : PlaceEval Γ (Env.consAnon v Ω) π w P k w' π') :
    PlaceEval Γ (Env.consAnon (.var name v) Ω) (varShift π)
      w P k w' (varShift π') :=
  h.mapEnv _root_.BorrowCheck.LLBCA.varShift varShift_append
    varShift_read_output varShift_read_output varShift_read_output

private theorem cyclicSetJustified_var {Γ : LftCtx} {name : String} {v : Value} {Ω : Env}
    (h : Env.CyclicSetJustified Γ (Env.consAnon v Ω)) :
    Env.CyclicSetJustified Γ (Env.consAnon (.var name v) Ω) :=
  h.mapEnv varShift varShift_append varShift_read_output varShift_read_output
    varShift_read_output
    (fun hr => by
      obtain ⟨π', he, hr'⟩ := varShift_read_input hr (by intro n w hw; cases hw)
      exact ⟨π', he.symm, hr'⟩)
    (fun hr => by
      obtain ⟨π', he, hr'⟩ := varShift_read_input hr (by intro n w hw; cases hw)
      exact ⟨π', he.symm, hr'⟩)

private theorem cyclicSetComplete_var {Γ : LftCtx} {name : String} {v : Value}
    {Ω : Env} (h : Env.CyclicSetComplete Γ (Env.consAnon v Ω)) :
    Env.CyclicSetComplete Γ (Env.consAnon (.var name v) Ω) :=
  h.mapEnvBack varShift varShift_injective varShift_append
    (fun hr => by
      obtain ⟨π', he, hr'⟩ := varShift_read_input hr (by intro n w hw; cases hw)
      exact ⟨π', he.symm, hr'⟩)
    (fun hr => by
      obtain ⟨π', he, hr'⟩ := varShift_read_input hr (by intro n w hw; cases hw)
      exact ⟨π', he.symm, hr'⟩)
    (fun hr => by
      obtain ⟨π', he, hr'⟩ := varShift_read_input hr (by intro n w hw; cases hw)
      exact ⟨π', he.symm, hr'⟩)
    (fun hr => by
      obtain ⟨π', he, hr'⟩ := varShift_read_input hr (by intro n w hw; cases hw)
      exact ⟨π', he.symm, hr'⟩)
    (fun hr => by
      obtain ⟨π', he, hr'⟩ := varShift_read_input hr (by intro n w hw; cases hw)
      exact ⟨π', he.symm, hr'⟩)

theorem wf_consAnon_var {Δ : TyVarCtx} {Γ : LftCtx} {name : String}
    {v : Value} {Ω : Env}
    (hwrapWf : (Value.var name v).WellFormed D Δ Γ ∅)
    (hwf : Env.WellFormedAndLive D Δ Γ (Env.consAnon v Ω)) :
    Env.WellFormedAndLive D Δ Γ (Env.consAnon (.var name v) Ω) := by
  have hpairs : (Env.consAnon (.var name v) Ω).ReservedPairs D Δ Γ := by
    apply hwf.toWellFormed.reservedPairs.relocate
    · intro π w ho hr
      obtain ⟨π', he, hr'⟩ := varShift_read_input hr (by
        intro name c he
        subst w
        simp [Value.loanId, Value.mutBorrowId] at ho)
      exact ⟨π', hr'⟩
    · intro π w ho hr
      exact ⟨varShift π, varShift_read_output hr⟩
  have hhead : (.anon, v) ∈
      (Env.consAnon v Ω).bindings := by
    simp [Env.consAnon]
  refine
    { declsWf := hwf.declsWf
      tyVarsWf := hwf.tyVarsWf
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := hpairs.rlToRb
      rbToRl := hpairs.rbToRl
      crlToCrb := hpairs.crlToCrb
      crbToCrl := hpairs.crbToCrl
      cyclicSetJustified := cyclicSetJustified_var hwf.cyclicSetJustified'
      cyclicSetComplete := cyclicSetComplete_var hwf.cyclicSetComplete'
      loanUnique := ?_
      borrowUnique := ?_
      sbToSl := ?_
      allLive := ?_
      symbolicAgreement := fun hr hr' => by
        obtain ⟨π, hπ, hr₀⟩ := varShift_read_input hr (by intro name inner he; cases he)
        obtain ⟨π', hπ', hr₁⟩ := varShift_read_input hr' (by intro name inner he; cases he)
        exact hwf.symbolicAgreement hr₀ hr₁
      symbolicConditionalAgreement := fun hr hr' => by
        obtain ⟨π, hπ, hr₀⟩ := varShift_read_input hr (by intro name inner he; cases he)
        obtain ⟨π', hπ', hr₁⟩ := varShift_read_input hr' (by intro name inner he; cases he)
        exact hwf.symbolicConditionalAgreement hr₀ hr₁
      conditionalAgreement := fun hr hr' => by
        obtain ⟨π, hπ, hr₀⟩ := varShift_read_input hr (by intro name inner he; cases he)
        obtain ⟨π', hπ', hr₁⟩ := varShift_read_input hr' (by intro name inner he; cases he)
        exact hwf.conditionalAgreement hr₀ hr₁ }
  · intro p hp
    simp only [Env.bindings_consAnon, List.mem_cons] at hp
    rcases hp with hp | hp
    · subst hp
      exact hwrapWf
    · exact hwf.bindingsWf p (by
        simp only [Env.bindings_consAnon, List.mem_cons]
        exact Or.inr hp)
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨π_l', hπl, hread'⟩ :=
      varShift_read_input hread (by intro name inner hw; simp at hw)
    obtain ⟨π_b, α_b₀, α_b, τ_p, v_cur, hEb, hrel⟩ :=
      hwf.mlToMb hread'
    exact ⟨varShift π_b, α_b₀, α_b, τ_p, v_cur,
      varShift_read_output hEb, hrel⟩
  · intro π_b ℓ α_b₀ α_b τ_p v_cur hread
    obtain ⟨π_b', hπb, hread'⟩ :=
      varShift_read_input hread (by intro name inner hw; simp at hw)
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hEl, hrel⟩ :=
      hwf.mbToMl hread'
    exact ⟨varShift π_l, vis, α_l₀, α_l, τ_f, τs,
      varShift_read_output hEl, hrel⟩
  · intro π_l vis ℓ Α_c α τ_f τs hread
    obtain ⟨π_l', hπl, hread'⟩ :=
      varShift_read_input hread (by intro name inner hw; simp at hw)
    obtain ⟨π_b, β, τ_p, τ_c, v_c, hEb, htype⟩ := hwf.cmlToCmb hread'
    exact ⟨varShift π_b, β, τ_p, τ_c, v_c,
      varShift_read_output hEb, htype⟩
  · intro π_b ℓ Α_c β τ_p τ_c v_c hread
    obtain ⟨π_b', hπb, hread'⟩ :=
      varShift_read_input hread (by intro name inner hw; simp at hw)
    obtain ⟨π_l, vis, α, τ_f, τs, hEl, htype⟩ := hwf.cmbToCml hread'
    exact ⟨varShift π_l, vis, α, τ_f, τs,
      varShift_read_output hEl, htype⟩
  · intro π π' ℓ w w' hr hr' hid hid'
    obtain ⟨π₁, hπ₁, hr₁⟩ :=
      varShift_read_input hr
        (by rintro name inner rfl; simp [Value.loanId] at hid)
    obtain ⟨π₂, hπ₂, hr₂⟩ :=
      varShift_read_input hr'
        (by rintro name inner rfl; simp [Value.loanId] at hid')
    rw [hπ₁, hπ₂]
    exact congrArg varShift (hwf.loanUnique hr₁ hr₂ hid hid')
  · intro π π' ℓ w w' hr hr' hid hid'
    obtain ⟨π₁, hπ₁, hr₁⟩ :=
      varShift_read_input hr
        (by rintro name inner rfl; simp [Value.mutBorrowId] at hid)
    obtain ⟨π₂, hπ₂, hr₂⟩ :=
      varShift_read_input hr'
        (by rintro name inner rfl; simp [Value.mutBorrowId] at hid')
    rw [hπ₁, hπ₂]
    exact congrArg varShift (hwf.borrowUnique hr₁ hr₂ hid hid')
  · intro π_b ℓ α₀ τ₀ α τ hread
    obtain ⟨π_b', hπb, hread'⟩ :=
      varShift_read_input hread (by intro name inner hw; simp at hw)
    obtain ⟨π_l, vis, β, v_l, hEl, hle, hsub⟩ :=
      hwf.sbToSl hread'
    exact ⟨varShift π_l, vis, β, v_l, varShift_read_output hEl, hle, hsub⟩
  · intro p hp
    simp only [Env.bindings_consAnon, List.mem_cons] at hp
    rcases hp with hp | hp
    · subst hp
      change Value.AllValidLifetimes Γ v
      exact hwf.allLive _ hhead
    · exact hwf.allLive p (by
        simp only [Env.bindings_consAnon, List.mem_cons]
        exact Or.inr hp)

theorem lftDead_not_live {Γ : LftCtx}
    {α : Lifetime} (hdead : LftDead Γ α) : ¬ LftLive Γ α := by
  exact hdead.not_live

end BorrowCheck.LLBCA

end
