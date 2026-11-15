/-
  BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndDeadResLoanSim — the simulation invariant across
  Reorg-EndDeadReservedLoan

  Reorg-EndDeadReservedLoan (`doc/Proofs/llbca.typ`, § Reorganizations) writes a dead mutable
  borrow (a leaf) in place of the reserved borrow at `π_b`, and gives the loan's own current
  value back through both sequences, in place, at the reserved loan's position `π_l`. The pair
  `rl ℓ`/`rb ℓ` disappears; every other loan and borrow either stays outside both written
  positions or moves with the current value from below `π_l ++ [loan]` to below the written
  value.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndDeadBorrowSim
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndDeadResLoan
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedReturn
public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.Acyclic

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Read.deadMutBorrow_leaf {α : Option Lifetime} {p₀ p c₀ c : BC.Value}
    {v : Value} {P : PathElems} (hr : Read (.deadMutBorrow α p₀ p c₀ c) P v) :
    P = [] ∧ v = .deadMutBorrow α p₀ p c₀ c := by
  cases P with
  | nil => exact ⟨rfl, hr.det (.base rfl rfl)⟩
  | cons e P =>
      obtain ⟨child, hc, _⟩ := Read.cons_iff.mp hr
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => cases hc

/-- A read into the value written at the loan is a read into the given-back value, unless it
    reads the fake loan itself. -/
private theorem Read.endDeadResLoan_payload {vis : Bool} {v_f v : Value} {Q : PathElems}
    (hr : Read (if vis then .fakeMutLoan none v_f else v_f) Q v)
    (hn : ∀ α w, v ≠ .fakeMutLoan α w) :
    ∃ R, Q = (if vis then PathElem.loan :: R else R) ∧ Read v_f R v := by
  cases vis with
  | false => exact ⟨Q, rfl, hr⟩
  | true =>
      rcases hr.single_child (Value.single_child_of_equations (e := .loan) (inner := v_f)
          (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
        ⟨hQ, he⟩ | ⟨R, hQ, hi⟩
      · exact (hn _ _ he.symm).elim
      · exact ⟨R, hQ, hi⟩

private theorem Read.endDeadResLoan_payload_trace {vis : Bool} {v_f v : Value} {Q : PathElems}
    (hr : Read (if vis then .fakeMutLoan none v_f else v_f) Q v)
    (hn : ∀ α w, v ≠ .fakeMutLoan α w) :
    ∃ R, Read v_f R v ∧ R.borrowTrace = Q.borrowTrace ∧
      R.branches = Q.branches := by
  obtain ⟨R, hQ, hi⟩ := hr.endDeadResLoan_payload hn
  subst hQ
  cases vis with
  | false => exact ⟨R, hi, rfl, rfl⟩
  | true => exact ⟨R, hi, rfl, by rw [if_pos rfl, PathElems.branches_loan]⟩

section Return

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
  {Ω Ω₁ Ω' : Env} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
  {α₀ α_b β₀ : Lifetime} {α : Option Lifetime}
  {τ_p_l τ_f τ_p τ_b_0 τ_b : BC.Value} {τs τs' : List BC.Value} {v_c v_f : Value}
  (hl : EnvRead Ω π_l (.resLoan false ℓ α₀ α τ_p_l v_c vis β₀ none τ_f τs))
  (hb : EnvRead Ω π_b (.resBorrow false ℓ α₀ α_b τ_p τs' β₀ none τ_b_0 τ_b))
  (hd : Path.Disjoint π_l π_b)
  (hw₁ : EnvWrite Ω π_b (.deadMutBorrow none τ_b_0 τ_b τ_p (latestFuture τ_p τs')) Ω₁)
  (hw₂ : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan none v_f else v_f) Ω')
  (hlinks : SequenceLinks D Δ Γ Ω.loanSet v_c v_f)

include hl in
private theorem EnvRead.endDeadResLoan_below {π : Path} {v : Value}
    (hr : EnvRead Ω π v) (hp : Path.IsPrefix π_l π)
    (hne : v ≠ .resLoan false ℓ α₀ α τ_p_l v_c vis β₀ none τ_f τs) :
    ∃ Q, π = π_l ++ (.loan :: Q) ∧ Read v_c Q v :=
  EnvRead.single_child_prefix hl hr hp
    (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hne

include hb in
private theorem EnvRead.endDeadResLoan_not_below_borrow {π : Path} {v : Value}
    (hr : EnvRead Ω π v) (hne : v ≠ .resBorrow false ℓ α₀ α_b τ_p τs' β₀ none τ_b_0 τ_b) :
    ¬ Path.IsPrefix π_b π := fun hp =>
  hne (hb.leaf_prefix_eq hr hp
    (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2

include hw₂ in
private theorem EnvWrite.endDeadResLoan_written {R : PathElems} {v : Value}
    (hr : Read v_f R v) :
    EnvRead Ω' (π_l ++ (if vis then PathElem.loan :: R else R)) v :=
  hw₂.read_written.append (Read.givenBack_inner_intro hr)

include hw₁ in
private theorem EnvWrite.endDeadResLoan_mutLoan_mid {π : Path} {vis' : Bool} {k : LoanId}
    {a₀ a : Lifetime} {f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω₁ π (.mutLoan vis' k a₀ a f ts)) : EnvRead Ω π (.mutLoan vis' k a₀ a f ts) := by
  rcases hw₁.read_cases hr with ⟨_, hs⟩ | ⟨Q, _, hnew⟩ | ⟨Q, _, hn, _, _, hw⟩
  · exact hs
  · cases (Read.deadMutBorrow_leaf hnew).2
  · exact (hw.mutLoan_not_ancestor hn).elim

include hw₁ in
private theorem EnvWrite.endDeadResLoan_mutBorrow_mid {π : Path} {k : LoanId} {a₀ : Lifetime}
    {a : Option Lifetime} {p₀ p : BC.Value} {c : Value}
    (hr : EnvRead Ω₁ π (.mutBorrow k a₀ a p₀ p c)) :
    ∃ c₀, EnvRead Ω π (.mutBorrow k a₀ a p₀ p c₀) := by
  rcases hw₁.read_cases hr with ⟨_, hs⟩ | ⟨Q, _, hnew⟩ | ⟨Q, _, hn, _, hs, hw⟩
  · exact ⟨c, hs⟩
  · cases (Read.deadMutBorrow_leaf hnew).2
  · obtain ⟨c₀, rfl⟩ := hw.mutBorrow_ancestor hn
    exact ⟨c₀, hs⟩

include hl hw₁ hw₂ hlinks in
theorem Env.endDeadResLoan_mutLoan_origin {π : Path} {vis' : Bool} {k : LoanId}
    {a₀ a : Lifetime} {f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω' π (.mutLoan vis' k a₀ a f ts)) :
    ∃ π₀ vis₀ a₁ ts₀, EnvRead Ω π₀ (.mutLoan vis₀ k a₀ a₁ f ts₀) := by
  rcases hw₂.read_cases hr with ⟨_, hs⟩ | ⟨Q, _, hnew⟩ | ⟨Q, _, hn, _, _, hw⟩
  · exact ⟨π, vis', a, ts, EnvWrite.endDeadResLoan_mutLoan_mid hw₁ hs⟩
  · obtain ⟨R, -, hi⟩ := hnew.endDeadResLoan_payload (by intro _ _ he; cases he)
    obtain ⟨Q₀, vis₀, a₁, ts₀, hroot, -⟩ := hlinks.mutLoanOrigins.read hi
    exact ⟨π_l ++ (.loan :: Q₀), vis₀, a₁, ts₀, hl.append (.resLoan rfl rfl hroot)⟩
  · exact (hw.mutLoan_not_ancestor hn).elim

include hl hb hw₁ hw₂ hlinks in
theorem Env.endDeadResLoan_mutBorrow_target {π : Path} {k : LoanId} {a₀ : Lifetime}
    {a : Option Lifetime} {p₀ p : BC.Value} {c : Value}
    (hr : EnvRead Ω π (.mutBorrow k a₀ a p₀ p c)) :
    ∃ π' b p' c', EnvRead Ω' π' (.mutBorrow k a₀ b p₀ p' c') ∧
      BC.Subtype D Δ.toBC Γ ∅ p' p := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, -, hi⟩ := EnvRead.endDeadResLoan_below hl hr hp (by intro he; cases he)
    obtain ⟨R, b, p', c', ht, -, -, htype, -⟩ := hlinks.mutBorrowTargets.read hi
    exact ⟨_, b, p', c', EnvWrite.endDeadResLoan_written hw₂ ht, htype⟩
  · have hnb := EnvRead.endDeadResLoan_not_below_borrow hb hr (by intro he; cases he)
    obtain ⟨c₁, hm⟩ := hw₁.mutBorrowTarget_outside hr hnb
    obtain ⟨c₂, ht⟩ := hw₂.mutBorrowTarget_outside hm hp
    exact ⟨π, a, p, c₂, ht, .refl rfl⟩

include hl hb hw₁ hw₂ hlinks in
theorem Env.endDeadResLoan_mlToMb (hwf : Env.WellFormed D Δ Γ Ω true) :
    ∀ {π : Path} {vis' : Bool} {k : LoanId} {a₀ a : Lifetime}
      {f : BC.Value} {ts : List BC.Value},
      EnvRead Ω' π (.mutLoan vis' k a₀ a f ts) →
      ∃ π_b b₀ b p₀ p c,
        EnvRead Ω' π_b (.mutBorrow k b₀ b p₀ p c) ∧ relatedMutb D Δ Γ a₀ b₀ f p := by
  intro π vis' k a₀ a f ts hr
  obtain ⟨π₀, vis₀, a₁, ts₀, hs⟩ := Env.endDeadResLoan_mutLoan_origin hl hw₁ hw₂ hlinks hr
  obtain ⟨π_b', b₀, b, p₀, p, c, hb', hfix, htype⟩ := hwf.mlToMb hs
  obtain ⟨π', b', p', c', ht, hbelow⟩ :=
    Env.endDeadResLoan_mutBorrow_target hl hb hw₁ hw₂ hlinks hb'
  exact ⟨π', b₀, b', p₀, p', c', ht, hfix, .transRule hbelow htype⟩

include hl hw₁ hw₂ hlinks in
theorem Env.endDeadResLoan_mutBorrow_origin {π : Path} {k : LoanId} {a₀ : Lifetime}
    {a : Option Lifetime} {p₀ p : BC.Value} {c : Value}
    (hr : EnvRead Ω' π (.mutBorrow k a₀ a p₀ p c)) :
    ∃ π₀ b p' c₀, EnvRead Ω π₀ (.mutBorrow k a₀ b p₀ p' c₀) ∧
      BC.Subtype D Δ.toBC Γ ∅ p p' := by
  rcases hw₂.read_cases hr with ⟨_, hs⟩ | ⟨Q, _, hnew⟩ | ⟨Q, _, hn, _, hs, hw⟩
  · obtain ⟨c₀, h₀⟩ := EnvWrite.endDeadResLoan_mutBorrow_mid hw₁ hs
    exact ⟨π, a, p, c₀, h₀, .refl rfl⟩
  · obtain ⟨R, -, hi⟩ := hnew.endDeadResLoan_payload (by intro _ _ he; cases he)
    obtain ⟨Q₀, b, p', c₀, hroot, htype⟩ := hlinks.mutBorrow_origin_typed hi
    exact ⟨π_l ++ (.loan :: Q₀), b, p', c₀, hl.append (.resLoan rfl rfl hroot), htype⟩
  · obtain ⟨c₁, rfl⟩ := hw.mutBorrow_ancestor hn
    obtain ⟨c₀, h₀⟩ := EnvWrite.endDeadResLoan_mutBorrow_mid hw₁ hs
    exact ⟨π, a, p, c₀, h₀, .refl rfl⟩

include hl hb hd hw₁ hw₂ hlinks in
theorem Env.endDeadResLoan_mutLoan_target {π : Path} {vis' : Bool} {k : LoanId}
    {a₀ a : Lifetime} {f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω π (.mutLoan vis' k a₀ a f ts)) :
    ∃ π' vis'' b ts', EnvRead Ω' π' (.mutLoan vis'' k a₀ b f ts') := by
  have hleaf : ∀ e, (Value.mutLoan vis' k a₀ a f ts).childAt e = none := by
    intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, -, hi⟩ := EnvRead.endDeadResLoan_below hl hr hp (by intro he; cases he)
    obtain ⟨R, vis'', b, ts', ht, -⟩ := hlinks.mutLoanTargets.read hi
    exact ⟨_, vis'', b, ts', EnvWrite.endDeadResLoan_written hw₂ ht⟩
  · have hnb := EnvRead.endDeadResLoan_not_below_borrow hb hr (by intro he; cases he)
    have hnb' : ¬ Path.IsPrefix π π_b := fun hpre => by
      cases (hr.leaf_prefix_eq hb hpre hleaf).2
    have hm := (hw₁.read_disjoint ⟨hnb, hnb'⟩).mpr hr
    have hl₁ := (hw₁.read_disjoint ⟨hd.2, hd.1⟩).mpr hl
    have hnl' : ¬ Path.IsPrefix π π_l := fun hpre => by
      cases (hm.leaf_prefix_eq hl₁ hpre hleaf).2
    exact ⟨π, vis', a, ts, (hw₂.read_disjoint ⟨hp, hnl'⟩).mpr hm⟩

include hl hb hd hw₁ hw₂ hlinks in
theorem Env.endDeadResLoan_mbToMl (hwf : Env.WellFormed D Δ Γ Ω true) :
    ∀ {π : Path} {k : LoanId} {b₀ : Lifetime} {b : Option Lifetime} {p₀ p : BC.Value}
      {c : Value},
      EnvRead Ω' π (.mutBorrow k b₀ b p₀ p c) →
      ∃ π' vis' a₀ a f ts, EnvRead Ω' π' (.mutLoan vis' k a₀ a f ts) ∧
        relatedMutb D Δ Γ a₀ b₀ f p := by
  intro π k b₀ b p₀ p c hr
  obtain ⟨π₀, b', p', c₀, hs, htype⟩ := Env.endDeadResLoan_mutBorrow_origin hl hw₁ hw₂ hlinks hr
  obtain ⟨π_l₀, vis₀, a₀, a, f, ts, hl₀, hfix, hbelow⟩ := hwf.mbToMl hs
  obtain ⟨π', vis', a', ts', ht⟩ := Env.endDeadResLoan_mutLoan_target hl hb hd hw₁ hw₂ hlinks hl₀
  exact ⟨π', vis', a₀, a', f, ts', ht, hfix, .transRule htype hbelow⟩

include hw₁ in
private theorem EnvWrite.endDeadResLoan_cml_mid {π : Path} {vis' : Bool} {k : LoanId}
    {Α_m : BC.LftSet} {a : Option Lifetime} {f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω₁ π (.cyclicMutLoan vis' k Α_m a f ts)) :
    EnvRead Ω π (.cyclicMutLoan vis' k Α_m a f ts) := by
  rcases hw₁.read_cases hr with ⟨_, hs⟩ | ⟨Q, _, hnew⟩ | ⟨Q, _, hn, _, _, hw⟩
  · exact hs
  · cases (Read.deadMutBorrow_leaf hnew).2
  · exact (hw.cyclicMutLoan_not_ancestor hn).elim

include hl hw₁ hw₂ hlinks in
theorem Env.endDeadResLoan_cml_origin {π : Path} {vis' : Bool} {k : LoanId}
    {Α_m : BC.LftSet} {a : Option Lifetime} {f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω' π (.cyclicMutLoan vis' k Α_m a f ts)) :
    ∃ π₀ vis₀ a₀ ts₀, EnvRead Ω π₀ (.cyclicMutLoan vis₀ k Α_m a₀ f ts₀) := by
  rcases hw₂.read_cases hr with ⟨_, hs⟩ | ⟨Q, _, hnew⟩ | ⟨Q, _, hn, _, _, hw⟩
  · exact ⟨π, vis', a, ts, EnvWrite.endDeadResLoan_cml_mid hw₁ hs⟩
  · obtain ⟨R, -, hi⟩ := hnew.endDeadResLoan_payload (by intro _ _ he; cases he)
    obtain ⟨Q₀, vis₀, a₀, ts₀, hroot, -⟩ := hlinks.cyclicLinks.loanOrigin hi
    exact ⟨π_l ++ (.loan :: Q₀), vis₀, a₀, ts₀, hl.append (.resLoan rfl rfl hroot)⟩
  · exact (hw.cyclicMutLoan_not_ancestor hn).elim

include hl hb hd hw₁ hw₂ hlinks in
theorem Env.endDeadResLoan_cml_target {π : Path} {vis' : Bool} {k : LoanId}
    {Α_m : BC.LftSet} {a : Option Lifetime} {f : BC.Value} {ts : List BC.Value}
    (hr : EnvRead Ω π (.cyclicMutLoan vis' k Α_m a f ts)) :
    ∃ π' vis'' b ts', EnvRead Ω' π' (.cyclicMutLoan vis'' k Α_m b f ts') := by
  have hleaf : ∀ e, (Value.cyclicMutLoan vis' k Α_m a f ts).childAt e = none := by
    intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, -, hi⟩ := EnvRead.endDeadResLoan_below hl hr hp (by intro he; cases he)
    obtain ⟨R, vis'', b, ts', ht, -⟩ := hlinks.cyclicLinks.loanTarget hi
    exact ⟨_, vis'', b, ts', EnvWrite.endDeadResLoan_written hw₂ ht⟩
  · have hnb := EnvRead.endDeadResLoan_not_below_borrow hb hr (by intro he; cases he)
    have hnb' : ¬ Path.IsPrefix π π_b := fun hpre => by
      cases (hr.leaf_prefix_eq hb hpre hleaf).2
    have hm := (hw₁.read_disjoint ⟨hnb, hnb'⟩).mpr hr
    have hl₁ := (hw₁.read_disjoint ⟨hd.2, hd.1⟩).mpr hl
    have hnl' : ¬ Path.IsPrefix π π_l := fun hpre => by
      cases (hm.leaf_prefix_eq hl₁ hpre hleaf).2
    exact ⟨π, vis', a, ts, (hw₂.read_disjoint ⟨hp, hnl'⟩).mpr hm⟩

/-- The BC view of the dead borrow written at `π_b` is that of the reserved borrow. -/
private theorem endDeadResLoan_borrowBack {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ℓ : LoanId} {α₀ α_b β₀ : Lifetime} {τ_p τ_b_0 τ_b : BC.Value} {τs' : List BC.Value} :
    BC.Subtype D Δ.toBC Γ ∅
      (Value.deadMutBorrow none τ_b_0 τ_b τ_p (latestFuture τ_p τs')).toBC
      (Value.resBorrow false ℓ α₀ α_b τ_p τs' β₀ none τ_b_0 τ_b).toBC := by
  rw [Value.toBC_endDeadResLoan_borrow]
  exact .refl rfl

/-- The BC view of the value written at `π_l` is that of the reserved loan. -/
private theorem endDeadResLoan_loanBack {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α : Option Lifetime}
    {τ_p_l τ_f : BC.Value} {τs : List BC.Value} {v_c v_f : Value}
    (hto : v_f.toBC = latestFuture τ_f τs) :
    BC.Subtype D Δ.toBC Γ ∅
      (if vis then Value.fakeMutLoan none v_f else v_f).toBC
      (Value.resLoan false ℓ α₀ α τ_p_l v_c vis β₀ none τ_f τs).toBC := by
  rw [Value.toBC_endDeadResLoan_loan vis ℓ α₀ β₀ α τ_p_l τ_f τs v_c v_f hto]
  exact .refl rfl

include hb hw₁ in
private theorem EnvWrite.endDeadResLoan_cmb_mid {π : Path} {k : LoanId} {Α_m : BC.LftSet}
    {a : Option Lifetime} {p₀ p c₀ c : BC.Value} {value : Value}
    (hr : EnvRead Ω₁ π (.cyclicMutBorrow k Α_m a p₀ p c₀ c value))
    (hΩa : Ω.AnnotationsWf D Δ.toBC) :
    ∃ value₀, EnvRead Ω π (.cyclicMutBorrow k Α_m a p₀ p c₀ c value₀) ∧
      Value.HasTypeTransport D Δ Γ value₀ value := by
  rcases hw₁.read_cases hr with ⟨_, hs⟩ | ⟨Q, _, hnew⟩ | ⟨Q, hπ, hn, _, hs, hw⟩
  · exact ⟨value, hs, Value.HasTypeTransport.refl value⟩
  · cases (Read.deadMutBorrow_leaf hnew).2
  · have hlocal := EnvRead.inside_from_prefix hs hb hπ
    obtain ⟨value₀, rfl, hsub⟩ := hw.cmb_source_typed hn hlocal
      (endDeadResLoan_borrowBack (D := D) (Δ := Δ) (Γ := Γ)) (hΩa hs)
    exact ⟨value₀, hs, fun ht => .transRule hsub ht⟩

include hl hb hd hw₁ hw₂ hlinks in
theorem Env.endDeadResLoan_cmb_origin {π : Path} {k : LoanId} {Α_m : BC.LftSet}
    {a : Option Lifetime} {p₀ p c₀ c : BC.Value} {value : Value}
    (hto : v_f.toBC = latestFuture τ_f τs)
    (hr : EnvRead Ω' π (.cyclicMutBorrow k Α_m a p₀ p c₀ c value))
    (hΩa : Ω.AnnotationsWf D Δ.toBC) (hΩ₁a : Ω₁.AnnotationsWf D Δ.toBC) :
    ∃ π₀ b p'₀ p' c'₀ c' value₀,
      EnvRead Ω π₀ (.cyclicMutBorrow k Α_m b p'₀ p' c'₀ c' value₀) ∧
      Value.HasTypeTransport D Δ Γ value₀ value := by
  rcases hw₂.read_cases hr with ⟨_, hs⟩ | ⟨Q, _, hnew⟩ | ⟨Q, hπ, hn, _, hs, hw⟩
  · obtain ⟨value₀, h₀, ht⟩ := EnvWrite.endDeadResLoan_cmb_mid hb hw₁ hs hΩa
    exact ⟨π, a, p₀, p, c₀, c, value₀, h₀, ht⟩
  · obtain ⟨R, -, hi⟩ := hnew.endDeadResLoan_payload (by intro _ _ he; cases he)
    obtain ⟨Q₀, b, p'₀, p', c'₀, c', hroot, -⟩ := hlinks.cyclicLinks.borrowOrigin hi
    exact ⟨π_l ++ (.loan :: Q₀), b, p'₀, p', c'₀, c', value, hl.append (.resLoan rfl rfl hroot),
      Value.HasTypeTransport.refl value⟩
  · have hl₁ := (hw₁.read_disjoint ⟨hd.2, hd.1⟩).mpr hl
    have hlocal := EnvRead.inside_from_prefix hs hl₁ hπ
    obtain ⟨value₁, rfl, hsub⟩ := hw.cmb_source_typed hn hlocal
      (endDeadResLoan_loanBack (D := D) (Δ := Δ) (Γ := Γ) hto) (hΩ₁a hs)
    obtain ⟨value₀, h₀, ht⟩ := EnvWrite.endDeadResLoan_cmb_mid hb hw₁ hs hΩa
    exact ⟨π, a, p₀, p, c₀, c, value₀, h₀, fun h => .transRule hsub (ht h)⟩

include hl hb hd hw₁ hw₂ hlinks in
theorem Env.endDeadResLoan_cmb_target {π : Path} {k : LoanId} {Α_m : BC.LftSet}
    {a : Option Lifetime} {p₀ p c₀ c : BC.Value} {value : Value}
    (hto : v_f.toBC = latestFuture τ_f τs)
    (hr : EnvRead Ω π (.cyclicMutBorrow k Α_m a p₀ p c₀ c value))
    (hΩa : Ω.AnnotationsWf D Δ.toBC) (hΩ₁a : Ω₁.AnnotationsWf D Δ.toBC) :
    ∃ π' b p'₀ p' c'₀ c' value',
      EnvRead Ω' π' (.cyclicMutBorrow k Α_m b p'₀ p' c'₀ c' value') ∧
      Value.HasTypeTransport D Δ Γ value value' := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, -, hi⟩ := EnvRead.endDeadResLoan_below hl hr hp (by intro he; cases he)
    obtain ⟨R, b, p'₀, p', c'₀, c', ht, -⟩ := hlinks.cyclicLinks.borrowTarget hi
    exact ⟨_, b, p'₀, p', c'₀, c', value, EnvWrite.endDeadResLoan_written hw₂ ht,
      Value.HasTypeTransport.refl value⟩
  · have hnb := EnvRead.endDeadResLoan_not_below_borrow hb hr (by intro he; cases he)
    obtain ⟨value₁, hm, hsub₁⟩ := hw₁.cmb_target_outside
      (endDeadResLoan_borrowBack (D := D) (Δ := Δ) (Γ := Γ)) hb hr hnb hΩa
    have hl₁ := (hw₁.read_disjoint ⟨hd.2, hd.1⟩).mpr hl
    obtain ⟨value₂, ht, hsub₂⟩ := hw₂.cmb_target_outside
      (endDeadResLoan_loanBack (D := D) (Δ := Δ) (Γ := Γ) hto) hl₁ hm hp hΩ₁a
    exact ⟨π, a, p₀, p, c₀, c, value₂, ht, fun h => .transRule hsub₂ (.transRule hsub₁ h)⟩

include hl hb hd hw₁ hw₂ hlinks in
theorem Env.endDeadResLoan_cmlToCmb (hwf : Env.WellFormed D Δ Γ Ω true)
    (hto : v_f.toBC = latestFuture τ_f τs) (hΩ₁a : Ω₁.AnnotationsWf D Δ.toBC) :
    ∀ {π : Path} {vis' : Bool} {k : LoanId} {Α_m : BC.LftSet} {a : Option Lifetime}
      {f : BC.Value} {ts : List BC.Value},
      EnvRead Ω' π (.cyclicMutLoan vis' k Α_m a f ts) →
      ∃ π' b p₀ p c₀ c value,
        EnvRead Ω' π' (.cyclicMutBorrow k Α_m b p₀ p c₀ c value) ∧ HasType D Δ Γ ∅ value f := by
  intro π vis' k Α_m a f ts hr
  have hΩa : Ω.AnnotationsWf D Δ.toBC := Env.AnnotationsWf.of_wellFormed hwf.bindingsWf
  obtain ⟨π₀, vis₀, a₀, ts₀, hs⟩ := Env.endDeadResLoan_cml_origin hl hw₁ hw₂ hlinks hr
  obtain ⟨π_b', b, p₀, p, c₀, c, value, hb', htype⟩ := hwf.cmlToCmb hs
  obtain ⟨π', b', p'₀, p', c'₀, c', value', ht, htr⟩ :=
    Env.endDeadResLoan_cmb_target hl hb hd hw₁ hw₂ hlinks hto hb' hΩa hΩ₁a
  exact ⟨π', b', p'₀, p', c'₀, c', value', ht, htr htype⟩

include hl hb hd hw₁ hw₂ hlinks in
theorem Env.endDeadResLoan_cmbToCml (hwf : Env.WellFormed D Δ Γ Ω true)
    (hto : v_f.toBC = latestFuture τ_f τs) (hΩ₁a : Ω₁.AnnotationsWf D Δ.toBC) :
    ∀ {π : Path} {k : LoanId} {Α_m : BC.LftSet} {a : Option Lifetime}
      {p₀ p c₀ c : BC.Value} {value : Value},
      EnvRead Ω' π (.cyclicMutBorrow k Α_m a p₀ p c₀ c value) →
      ∃ π' vis' b f ts,
        EnvRead Ω' π' (.cyclicMutLoan vis' k Α_m b f ts) ∧ HasType D Δ Γ ∅ value f := by
  intro π k Α_m a p₀ p c₀ c value hr
  have hΩa : Ω.AnnotationsWf D Δ.toBC := Env.AnnotationsWf.of_wellFormed hwf.bindingsWf
  obtain ⟨π₀, b, p'₀, p', c'₀, c', value₀, hs, htr⟩ :=
    Env.endDeadResLoan_cmb_origin hl hb hd hw₁ hw₂ hlinks hto hr hΩa hΩ₁a
  obtain ⟨π_l₀, vis₀, b₀, f, ts, hl₀, htype⟩ := hwf.cmbToCml hs
  obtain ⟨π', vis', b', ts', ht⟩ := Env.endDeadResLoan_cml_target hl hb hd hw₁ hw₂ hlinks hl₀
  exact ⟨π', vis', b', f, ts', ht, htr htype⟩

private theorem endDeadResLoan_descriptor_refl {D Δ Γ} (d : ReservedDescriptor) :
    ReservedDescriptor.RelR (Value.HasTypeTransport D Δ Γ) D Δ Γ d d :=
  ReservedDescriptor.RelR.of_rel Value.HasTypeTransport.refl (.refl d)

include hl hb hd hw₁ hw₂ hlinks in
theorem Env.endDeadResLoan_reserved_origin {π : Path} {v : Value} {d : ReservedDescriptor}
    (hto : v_f.toBC = latestFuture τ_f τs)
    (hr : EnvRead Ω' π v) (hv : v.reservedDescriptor = some d)
    (hΩa : Ω.AnnotationsWf D Δ.toBC) (hΩ₁a : Ω₁.AnnotationsWf D Δ.toBC) :
    ∃ π₀ v₀ d₀, EnvRead Ω π₀ v₀ ∧ v₀.reservedDescriptor = some d₀ ∧
      ReservedDescriptor.RelR (Value.HasTypeTransport D Δ Γ) D Δ Γ d₀ d ∧
      π₀ ≠ π_l ∧ π₀ ≠ π_b := by
  have hleaf : ∀ e, (Value.deadMutBorrow none τ_b_0 τ_b τ_p (latestFuture τ_p τs')).childAt e =
      none := by
    intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  have hmid : ∀ {π v d}, EnvRead Ω₁ π v → v.reservedDescriptor = some d →
      ∃ v₀ d₀, EnvRead Ω π v₀ ∧ v₀.reservedDescriptor = some d₀ ∧
        ReservedDescriptor.RelR (Value.HasTypeTransport D Δ Γ) D Δ Γ d₀ d ∧ π ≠ π_b := by
    intro π v d hr hv
    obtain ⟨v₀, d₀, h₀, hd₀, hrel⟩ := hw₁.reserved_leaf_origin
      (endDeadResLoan_borrowBack (D := D) (Δ := Δ) (Γ := Γ)) hb rfl hleaf hr hv hΩa
    refine ⟨v₀, d₀, h₀, hd₀, hrel, ?_⟩
    rintro rfl
    have he := hr.det hw₁.read_written
    subst v
    cases hv
  rcases hw₂.read_cases hr with ⟨hdisj, hs⟩ | ⟨Q, hπ, hnew⟩ | ⟨Q, hπ, hn, old, hs, hw⟩
  · obtain ⟨v₀, d₀, h₀, hd₀, hrel, hnb⟩ := hmid hs hv
    refine ⟨π, v₀, d₀, h₀, hd₀, hrel, ?_, hnb⟩
    rintro rfl
    exact hdisj.1 ⟨rfl, List.prefix_rfl⟩
  · obtain ⟨Q₀, v₀, d₀, hroot, hd₀, hrel, -⟩ :=
      Value.reservedRecords_origin (hlinks.returned_reservedRecords vis none) hnew hv
    refine ⟨π_l ++ (.loan :: Q₀), v₀, d₀, hl.append (.resLoan rfl rfl hroot), hd₀,
      ReservedDescriptor.RelR.of_rel Value.HasTypeTransport.refl hrel, ?_, ?_⟩
    · intro he
      have hlen := congrArg (fun q : Path => q.projs.length) he
      change (π_l.projs ++ (.loan :: Q₀)).length = π_l.projs.length at hlen
      simp only [List.length_append, List.length_cons] at hlen
      omega
    · intro he
      exact hd.1 (he ▸ ⟨rfl, ⟨_, rfl⟩⟩)
  · have hl₁ := (hw₁.read_disjoint ⟨hd.2, hd.1⟩).mpr hl
    have hlocal := EnvRead.inside_from_prefix hs hl₁ hπ
    have hrel := hw.reserved_types_transport
      (endDeadResLoan_loanBack (D := D) (Δ := Δ) (Γ := Γ) hto) hlocal hn (hΩ₁a hs)
    rw [hv] at hrel
    obtain ⟨d₁, hd₁, hrel₁⟩ : ∃ d₁, old.reservedDescriptor = some d₁ ∧
        ReservedDescriptor.RelR (Value.HasTypeTransport D Δ Γ) D Δ Γ d₁ d := by
      generalize old.reservedDescriptor = o at hrel
      cases hrel with
      | some h => exact ⟨_, rfl, h⟩
    obtain ⟨v₀, d₀, h₀, hd₀, hrel₀, hnb⟩ := hmid hs hd₁
    refine ⟨π, v₀, d₀, h₀, hd₀, hrel₀.trans_types hrel₁, ?_, hnb⟩
    intro he
    rw [he] at hπ
    have hlen := congrArg (fun q : Path => q.projs.length) hπ
    change π_l.projs.length = (π_l.projs ++ Q).length at hlen
    simp only [List.length_append] at hlen
    exact hn (List.length_eq_zero_iff.mp (by omega))

include hl hb hd hw₁ hw₂ hlinks in
theorem Env.endDeadResLoan_reserved_target {π : Path} {v : Value} {d : ReservedDescriptor}
    (hto : v_f.toBC = latestFuture τ_f τs)
    (hr : EnvRead Ω π v) (hv : v.reservedDescriptor = some d) (hk : d.loan ≠ ℓ)
    (hΩa : Ω.AnnotationsWf D Δ.toBC) (hΩ₁a : Ω₁.AnnotationsWf D Δ.toBC) :
    ∃ π' v' d', EnvRead Ω' π' v' ∧ v'.reservedDescriptor = some d' ∧
      ReservedDescriptor.RelR (Value.HasTypeTransport D Δ Γ) D Δ Γ d d' := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, -, hi⟩ := EnvRead.endDeadResLoan_below hl hr hp (by
      rintro rfl
      cases hv
      exact hk rfl)
    obtain ⟨R, v', d', ht, hd', hrel, -⟩ :=
      Value.reservedRecords_target (hlinks.returned_reservedRecords vis none) hi hv
    exact ⟨π_l ++ R, v', d', hw₂.read_written.append ht, hd',
      ReservedDescriptor.RelR.of_rel Value.HasTypeTransport.refl hrel⟩
  · have hnb := EnvRead.endDeadResLoan_not_below_borrow hb hr (by
      rintro rfl
      cases hv
      exact hk rfl)
    obtain ⟨v₁, d₁, h₁, hd₁, hrel₁⟩ := hw₁.reserved_target_outside
      (endDeadResLoan_borrowBack (D := D) (Δ := Δ) (Γ := Γ)) hb hr hv hnb hΩa
    have hl₁ := (hw₁.read_disjoint ⟨hd.2, hd.1⟩).mpr hl
    obtain ⟨v₂, d₂, h₂, hd₂, hrel₂⟩ := hw₂.reserved_target_outside
      (endDeadResLoan_loanBack (D := D) (Δ := Δ) (Γ := Γ) hto) hl₁ h₁ hd₁ hp hΩ₁a
    exact ⟨π, v₂, d₂, h₂, hd₂, hrel₁.trans_types hrel₂⟩

include hl hb hd hw₁ hw₂ hlinks in
theorem Env.endDeadResLoan_reservedPairs (hwf : Env.WellFormed D Δ Γ Ω true)
    (hto : v_f.toBC = latestFuture τ_f τs) (hΩ₁a : Ω₁.AnnotationsWf D Δ.toBC) :
    Env.ReservedPairs D Δ Γ Ω' := by
  have hΩa : Ω.AnnotationsWf D Δ.toBC := Env.AnnotationsWf.of_wellFormed hwf.bindingsWf
  apply hwf.reservedPairs.transport_except (consumed := ℓ)
  · intro π v d hr hv
    obtain ⟨π₀, v₀, d₀, h₀, hd₀, hrel, -, -⟩ :=
      Env.endDeadResLoan_reserved_origin hl hb hd hw₁ hw₂ hlinks hto hr hv hΩa hΩ₁a
    exact ⟨π₀, v₀, d₀, h₀, hd₀, hrel⟩
  · intro π v d hr hv hk
    exact Env.endDeadResLoan_reserved_target hl hb hd hw₁ hw₂ hlinks hto hr hv hk hΩa hΩ₁a
  · intro π v d hr hv he
    obtain ⟨π₀, v₀, d₀, h₀, hd₀, hrel, hnl, hnb⟩ :=
      Env.endDeadResLoan_reserved_origin hl hb hd hw₁ hw₂ hlinks hto hr hv hΩa hΩ₁a
    have hkey : d₀.loan = ℓ := hrel.loan.trans he
    rcases Value.reservedDescriptor_owner hd₀ with howner | howner
    · rw [hkey] at howner
      exact hnl (hwf.loanUnique hl h₀ rfl howner)
    · rw [hkey] at howner
      exact hnb (hwf.borrowUnique hb h₀ rfl howner)

include hw₁ in
private theorem EnvWrite.endDeadResLoan_ownedBorrow_mid {π : Path} {v : Value} {k : LoanId}
    (hr : EnvRead Ω₁ π v) (hid : v.mutBorrowId = some k) :
    ∃ v₀, EnvRead Ω π v₀ ∧ v₀.mutBorrowId = some k := by
  rcases hw₁.read_cases hr with ⟨_, hs⟩ | ⟨Q, _, hnew⟩ | ⟨Q, _, hn, old, hs, hw⟩
  · exact ⟨v, hs, hid⟩
  · rw [(Read.deadMutBorrow_leaf hnew).2] at hid
    cases hid
  · exact ⟨old, hs, (hw.ownedBorrowId_eq_of_nonempty hn).trans hid⟩

include hl hw₁ hw₂ hlinks in
private theorem Env.endDeadResLoan_ownedBorrow_origin {π : Path} {v : Value} {k : LoanId}
    (hr : EnvRead Ω' π v) (hid : v.mutBorrowId = some k) :
    ∃ π₀ v₀, EnvRead Ω π₀ v₀ ∧ v₀.mutBorrowId = some k ∧
      π₀.pos = π.pos ∧ π₀.projs.borrowTrace = π.projs.borrowTrace := by
  rcases hw₂.read_cases hr with ⟨_, hs⟩ | ⟨Q, hπ, hnew⟩ | ⟨Q, _, hn, old, hs, hw⟩
  · obtain ⟨v₀, h₀, hid₀⟩ := EnvWrite.endDeadResLoan_ownedBorrow_mid hw₁ hs hid
    exact ⟨π, v₀, h₀, hid₀, rfl, rfl⟩
  · obtain ⟨R, hi, htrace, -⟩ := hnew.endDeadResLoan_payload_trace (by
      rintro _ _ rfl
      cases hid)
    obtain ⟨Q₀, w, hroot, hid₀, htrace₀⟩ := hlinks.ownedBorrow_origin hi hid
    refine ⟨π_l ++ (.loan :: Q₀), w, hl.append (.resLoan rfl rfl hroot), hid₀, ?_, ?_⟩
    · rw [hπ]
      rfl
    · rw [hπ]
      change (π_l.projs ++ (.loan :: Q₀)).borrowTrace = (π_l.projs ++ Q).borrowTrace
      rw [PathElems.borrowTrace_append, PathElems.borrowTrace_append, PathElems.borrowTrace_loan,
        htrace₀, htrace]
  · obtain ⟨v₀, h₀, hid₀⟩ := EnvWrite.endDeadResLoan_ownedBorrow_mid hw₁ hs
      ((hw.ownedBorrowId_eq_of_nonempty hn).trans hid)
    exact ⟨π, v₀, h₀, hid₀, rfl, rfl⟩

include hl hw₁ hw₂ hlinks in
theorem Env.endDeadResLoan_borrowUnique (hwf : Env.WellFormed D Δ Γ Ω true) :
    ∀ {π π' k v w}, EnvRead Ω' π v → EnvRead Ω' π' w →
      v.mutBorrowId = some k → w.mutBorrowId = some k → π' = π := by
  intro π π' k v w hr hr' hid hid'
  obtain ⟨π₀, v₀, hs, hi, hpos, htrace⟩ :=
    Env.endDeadResLoan_ownedBorrow_origin hl hw₁ hw₂ hlinks hr hid
  obtain ⟨π₀', v₀', hs', hi', hpos', htrace'⟩ :=
    Env.endDeadResLoan_ownedBorrow_origin hl hw₁ hw₂ hlinks hr' hid'
  have he := hwf.borrowUnique hs hs' hi hi'
  subst π₀'
  exact EnvRead.ownedBorrow_paths_eq_of_trace hr hr' hid hid'
    (hpos.symm.trans hpos') (htrace'.symm.trans htrace)

include hw₁ in
private theorem EnvWrite.endDeadResLoan_ownedLoan_mid {π : Path} {v : Value} {k : LoanId}
    (hr : EnvRead Ω₁ π v) (hid : v.loanId = some k) :
    ∃ v₀, EnvRead Ω π v₀ ∧ v₀.loanId = some k := by
  rcases hw₁.read_cases hr with ⟨_, hs⟩ | ⟨Q, _, hnew⟩ | ⟨Q, _, hn, old, hs, hw⟩
  · exact ⟨v, hs, hid⟩
  · rw [(Read.deadMutBorrow_leaf hnew).2] at hid
    cases hid
  · exact ⟨old, hs, (hw.ownedLoanId_eq_of_nonempty hn).trans hid⟩

include hw₁ hw₂ in
private theorem Env.endDeadResLoan_loan_cases {π : Path} {v : Value} {k : LoanId}
    (hr : EnvRead Ω' π v) (hid : v.loanId = some k) :
    (∃ old, EnvRead Ω π old ∧ old.loanId = some k ∧ ¬ Path.IsPrefix π_l π) ∨
      ∃ Q, π = π_l ++ (if vis then PathElem.loan :: Q else Q) ∧ Read v_f Q v := by
  rcases hw₂.read_cases hr with ⟨hdisj, hs⟩ | ⟨Q, hπ, hnew⟩ | ⟨Q, hπ, hn, old, hs, hw⟩
  · obtain ⟨v₀, h₀, hid₀⟩ := EnvWrite.endDeadResLoan_ownedLoan_mid hw₁ hs hid
    exact .inl ⟨v₀, h₀, hid₀, hdisj.1⟩
  · obtain ⟨R, hQ, hi⟩ := hnew.endDeadResLoan_payload (by
      rintro _ _ rfl
      cases hid)
    exact .inr ⟨R, hπ.trans (congrArg (fun S => π_l ++ S) hQ), hi⟩
  · obtain ⟨v₀, h₀, hid₀⟩ := EnvWrite.endDeadResLoan_ownedLoan_mid hw₁ hs
      ((hw.ownedLoanId_eq_of_nonempty hn).trans hid)
    refine .inl ⟨v₀, h₀, hid₀, ?_⟩
    intro hpre
    obtain ⟨R, hR⟩ := hpre.2
    have hlenQ := congrArg (fun q : Path => q.projs.length) hπ
    have hlenR := congrArg List.length hR
    change π_l.projs.length = (π.projs ++ Q).length at hlenQ
    simp only [List.length_append] at hlenQ hlenR
    exact hn (List.length_eq_zero_iff.mp (by omega))

include hl hw₁ hw₂ hlinks in
theorem Env.endDeadResLoan_loanUnique (hwf : Env.WellFormed D Δ Γ Ω true)
    (hshared : v_f.SharedLoanUnique) :
    ∀ {π π' k v w}, EnvRead Ω' π v → EnvRead Ω' π' w →
      v.loanId = some k → w.loanId = some k → π' = π := by
  have hsourceUnique : ∀ {Q R v w k}, Read v_c Q v → Read v_c R w →
      v.loanId = some k → w.loanId = some k → R = Q := by
    intro Q R v w k hq hr hid hid'
    have he := hwf.loanUnique (hl.append (.resLoan rfl rfl hq))
      (hl.append (.resLoan rfl rfl hr)) hid hid'
    exact (List.cons.inj (List.append_cancel_left (congrArg Path.projs he))).2
  have hsourceMem : ∀ {Q v k}, Read v_c Q v → v.loanId = some k → k ∈ Ω.loanSet := by
    intro Q v k hr hid
    exact (hl.append (.resLoan rfl rfl hr)).loanSet_subset (Value.loanId_mem_loanSet hid)
  have hinside : ∀ {π v k R w}, EnvRead Ω π v → v.loanId = some k → ¬ Path.IsPrefix π_l π →
      Read v_f R w → w.loanId = some k → False := by
    intro π v k R w hs hi hn hR hid
    rcases hlinks.ownedLoan_origin hR hid with ⟨R₀, v₀, hr₀, hi₀⟩ | hfresh
    · have he := hwf.loanUnique hs (hl.append (.resLoan rfl rfl hr₀)) hi hi₀
      change π_l ++ (.loan :: R₀) = π at he
      have hp : Path.IsPrefix π_l (π_l ++ (.loan :: R₀)) := ⟨rfl, ⟨_, rfl⟩⟩
      rw [he] at hp
      exact hn hp
    · exact hfresh (hs.loanSet_subset (Value.loanId_mem_loanSet hi))
  intro π π' k v w hr hr' hid hid'
  rcases Env.endDeadResLoan_loan_cases hw₁ hw₂ hr hid with ⟨old, hs, hi, hn⟩ | ⟨Q, rfl, hq⟩
  · rcases Env.endDeadResLoan_loan_cases hw₁ hw₂ hr' hid' with
      ⟨old', hs', hi', -⟩ | ⟨R, rfl, hR⟩
    · exact hwf.loanUnique hs hs' hi hi'
    · exact (hinside hs hi hn hR hid').elim
  · rcases Env.endDeadResLoan_loan_cases hw₁ hw₂ hr' hid' with
      ⟨old', hs', hi', hn'⟩ | ⟨R, rfl, hR⟩
    · exact (hinside hs' hi' hn' hq hid).elim
    · have he := hlinks.ownedLoan_unique @hsourceUnique @hsourceMem hshared hq hR hid hid'
      subst R
      rfl

include hl hb hd hw₁ hw₂ hlinks in
/-- `Env.SharedTransform` across Reorg-EndDeadReservedLoan, when neither written position lies
    below a usable shared loan, a cyclic mutable borrow or a cyclic reserved loan: the values of
    these entries are then untouched, except those moved with the loan's current value. -/
theorem Env.SharedTransform.endDeadResLoan {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead)
    (hnoSL : ∀ {q : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {inner : Value},
      EnvRead Ω q (.shrLoan vis ℓ α inner) → (Path.IsPrefix q π_b ∨ Path.IsPrefix q π_l) →
      ¬ UsableSharedLifetime Γ α)
    (hnoCMB : ∀ {q : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {σ_p_0 σ_p σ_c_0 σ_c : BC.Value} {v_c : Value},
      EnvRead Ω q (.cyclicMutBorrow ℓ Α_c α σ_p_0 σ_p σ_c_0 σ_c v_c) →
      ¬ Path.IsPrefix q π_b ∧ ¬ Path.IsPrefix q π_l)
    (hnoCRL : ∀ {q : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
      {f : BC.Value} {ts : List BC.Value} {current : Value},
      EnvRead Ω q (.cyclicResLoan vis ℓ Α_c β₀ β f ts current) →
      ¬ Path.IsPrefix q π_b ∧ ¬ Path.IsPrefix q π_l) :
    Env.SharedTransform D Δ Γ Ω Ω' := by
  have hl₁ := (hw₁.read_disjoint ⟨hd.2, hd.1⟩).mpr hl
  have houtside : ∀ {π : Path} {v : Value}, EnvRead Ω π v → ¬ Path.IsPrefix π_l π →
      ¬ Path.IsPrefix π_b π → ¬ Path.IsPrefix π π_b → ¬ Path.IsPrefix π π_l →
      EnvRead Ω' π v := by
    intro π v hr hnl hnb hnb' hnl'
    exact (hw₂.read_disjoint ⟨hnl, hnl'⟩).mpr ((hw₁.read_disjoint ⟨hnb, hnb'⟩).mpr hr)
  exact {
    sharedLoanTarget := by
      intro π vis' k a inner hr hu
      obtain ⟨Α, hwi⟩ := hwf.wellFormed_read (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
      by_cases hp : Path.IsPrefix π_l π
      · obtain ⟨Q, -, hi⟩ := EnvRead.endDeadResLoan_below hl hr hp (by intro he; cases he)
        obtain ⟨R, vis'', b, inner', ht, -, hle, hsteps⟩ := hlinks.sharedLoanTargets.read hi hu
        exact ⟨_, vis'', b, inner', EnvWrite.endDeadResLoan_written hw₂ ht, hle,
          hsteps.toSharedTransform hwf.declsWf hwi⟩
      · have hnb := EnvRead.endDeadResLoan_not_below_borrow hb hr (by intro he; cases he)
        exact ⟨π, vis', a, inner,
          houtside hr hp hnb (fun h => hnoSL hr (.inl h) hu) (fun h => hnoSL hr (.inr h) hu),
          .refl rfl, .refl (hwi.to_allowDead hwf.declsWf)⟩
    sharedBorrowOrigin := by
      intro π k a₀ τ₀ β τ' hr
      rcases hw₂.read_cases hr with ⟨_, hs⟩ | ⟨Q, -, hnew⟩ | ⟨Q, -, hn, _, _, hw⟩
      · exact ⟨π, β, τ', hw₁.returnBorrow_shrBorrowOrigin hs, .refl rfl, .refl rfl⟩
      · obtain ⟨R, -, hi⟩ := hnew.endDeadResLoan_payload (by intro _ _ he; cases he)
        obtain ⟨R₀, δ, σ, hsource, -, hle, hsub⟩ := hlinks.sharedBorrowOrigins.read hi
        exact ⟨π_l ++ (.loan :: R₀), δ, σ, hl.append (.resLoan rfl rfl hsource), hle, hsub⟩
      · exact (hw.shrBorrow_not_ancestor hn).elim
    cyclicMutBorrowTarget := by
      intro π k Α_c a p₀ p c₀ c value hr
      obtain ⟨Α, hwi⟩ := hwf.wellFormed_read
        (hr.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
      by_cases hp : Path.IsPrefix π_l π
      · obtain ⟨Q, -, hi⟩ := EnvRead.endDeadResLoan_below hl hr hp (by intro he; cases he)
        obtain ⟨R, b, p'₀, p', c'₀, c', ht, -⟩ := hlinks.cyclicLinks.borrowTarget hi
        exact ⟨_, b, p'₀, p', c'₀, c', value, EnvWrite.endDeadResLoan_written hw₂ ht,
          .refl (hwi.to_allowDead hwf.declsWf)⟩
      · have hnb := EnvRead.endDeadResLoan_not_below_borrow hb hr (by intro he; cases he)
        exact ⟨π, a, p₀, p, c₀, c, value,
          houtside hr hp hnb (hnoCMB hr).1 (hnoCMB hr).2, .refl (hwi.to_allowDead hwf.declsWf)⟩
    cyclicResLoanTarget := by
      intro π vis' k Α_c b₀ b f ts current hr
      obtain ⟨Α, hwi⟩ := hwf.wellFormed_read
        (hr.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
      by_cases hp : Path.IsPrefix π_l π
      · obtain ⟨Q, -, hi⟩ := EnvRead.endDeadResLoan_below hl hr hp (by intro he; cases he)
        obtain ⟨R, vis'', b', ts', ht⟩ := hlinks.cyclicResLoanTarget hi
        exact ⟨_, vis'', b', ts', current, EnvWrite.endDeadResLoan_written hw₂ ht,
          .refl (hwi.to_allowDead hwf.declsWf)⟩
      · have hnb := EnvRead.endDeadResLoan_not_below_borrow hb hr (by intro he; cases he)
        exact ⟨π, vis', b, ts, current,
          houtside hr hp hnb (hnoCRL hr).1 (hnoCRL hr).2, .refl (hwi.to_allowDead hwf.declsWf)⟩ }

end Return

/-- A write keeping the BC view of the written position keeps the bindings well formed, endable
    or without hard obligations, and droppable, given the replacement's well-formedness at the
    written index and its hard obligations. -/
private theorem EnvWrite.sameView_local {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hD : D.WellFormed)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hbindings : ∀ b ∈ Ω.bindings, b.2.WellFormed D Δ (Γ.killSet Alpha) ∅ true)
    (hendable : Env.EndableOrNoHard D Δ (Γ.killSet Alpha) Ω)
    (hdrop : Env.AnonDroppable D Δ (Γ.killSet Alpha) Ω)
    (hr : EnvRead Ω π old)
    (hn : new.WellFormed D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) true)
    (hto : new.toBC = old.toBC)
    (hnotFrozen : ¬ old.Frozen (Γ.killSet Alpha))
    (hnewNoHard : new.NoHardPendingIn (Γ.killSet Alpha))
    (hnewFree : new.ListsFree (Γ.killSet Alpha).toLftCtx)
    (hfree : ∀ p ∈ Ω.bindings, p.2.ListsFree (Γ.killSet Alpha).toLftCtx)
    {Γv : BC.LftCtx} (hval : Env.AllValidLifetimes Γv Ω) (hnewVal : new.AllValidLifetimes Γv) :
    Env.EndWritePreserves D Δ Γ Alpha Ω' true := by
  classical
  have ho := Env.wellFormed_read_at hbindings hr
  have hforget : ∀ {Α' : BC.LftSet} {inside : Bool},
      ForgetSide Γ Alpha (Ω.alphaAt (Γ.killSet Alpha) π) Α' inside old →
      Forgettable D Δ (Γ.killSet Alpha) Α' inside old →
      Forgettable D Δ (Γ.killSet Alpha) Α' inside new := by
    intro Α' inside hside hf
    rcases hside with hins | hfrozen | hretarget
    · subst hins
      have hfo : Forgettable D Δ (Γ.killSet Alpha) (Ω.alphaAt (Γ.killSet Alpha) π) true old :=
        hf.change_alpha_inside
      have hfn := transportForgettableBackward_of_listsFree hD hn hnewVal hnewFree hto
        (hfo.toBC ho)
      exact hfn.change_alpha_inside
    · exact (hnotFrozen hfrozen).elim
    · have ho' := ho.change_alpha (fun a ha => hretarget a ha)
      have hn' := hn.change_alpha (fun a ha => hretarget a ha)
      exact transportForgettableBackward_of_listsFree hD hn' hnewVal hnewFree hto (hf.toBC ho')
  have he : old.Endable D Δ (Γ.killSet Alpha) → new.Endable D Δ (Γ.killSet Alpha) := by
    intro he
    exact Value.Endable.of_toBC hD hto (fun a ha => (Finset.mem_filter.mp ha).1)
      hn hgroup (he.toBC ho)
  exact hw.endWrite_preserves_transport_side hD hbindings hendable hdrop hr
    (fun {mode} hm _ => by
      have he : mode = true := hm rfl
      subst mode
      exact hn)
    hforget he (fun _ => hnewNoHard) (fun _ _ => hnewNoHard.hardCovered)
    (fun hf => (hnotFrozen hf).elim) (.refl hto)
    hval hnewVal hfree hnewFree

/-- **The local preservation of Reorg-EndDeadReservedLoan**, in `kill(Γ, ∅)`: the bindings stay
    well formed, endable or without hard obligations, and droppable across its two writes, and
    the lifetimes stay valid. Both writes keep the BC view of the written position. -/
theorem Env.endDeadResLoan_local {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω' : Env} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_b β₀ : Lifetime} {α : Option Lifetime}
    {τ_p_l τ_f τ_p τ_b_0 τ_b : BC.Value} {τs τs' : List BC.Value} {v_c v_f : Value}
    (hD : D.WellFormed)
    (hbindingsWf : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Γ.killSet ∅) ∅ true)
    (hall : Env.EndableOrNoHard D Δ (Γ.killSet ∅) Ω)
    (hdrop : Env.AnonDroppable D Δ (Γ.killSet ∅) Ω)
    (hval : Env.AllValidLifetimes Γ Ω)
    (hgroup : BC.NoOutliveFrozen Γ ∅)
    (hl : EnvRead Ω π_l (.resLoan false ℓ α₀ α τ_p_l v_c vis β₀ none τ_f τs))
    (hb : EnvRead Ω π_b (.resBorrow false ℓ α₀ α_b τ_p τs' β₀ none τ_b_0 τ_b))
    (hd : Path.Disjoint π_l π_b)
    (hw₁ : EnvWrite Ω π_b (.deadMutBorrow none τ_b_0 τ_b τ_p (latestFuture τ_p τs')) Ω₁)
    (hto : v_f.toBC = latestFuture τ_f τs)
    (hvfWf : v_f.WellFormed D Δ (Γ.killSet ∅) ∅ true)
    (hvfVal : v_f.AllValidLifetimes Γ)
    (hvfNoHard : v_f.NoHardPendingIn (Γ.killSet ∅))
    (hvfFree : v_f.ListsFree (Γ.killSet ∅).toLftCtx)
    (hfree : ∀ p ∈ Ω.bindings, p.2.ListsFree (Γ.killSet ∅).toLftCtx)
    (hw₂ : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan none v_f else v_f) Ω') :
    (∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ (Γ.killSet ∅) ∅ true) ∧
    Env.EndWritePreserves D Δ Γ ∅ Ω' true ∧
    Env.AllValidLifetimes Γ Ω' := by
  have hrb := Env.wellFormed_read_at hbindingsWf hb
  obtain ⟨-, -, -, -, hseq, hc, hpin, hwp, hwf, hwts⟩ := hrb
  have hbv := hval.read hb
  have hdeadWf :
      (Value.deadMutBorrow none τ_b_0 τ_b τ_p (latestFuture τ_p τs')).WellFormed
        D Δ (Γ.killSet ∅) (Ω.alphaAt (Γ.killSet ∅) π_b) true :=
    ⟨hc.symm, .empty, hwf, BC.Value.WellFormed.latestFuture hwp hwts, hpin,
      hseq.baseToLatest.toSharedRec, hwp⟩
  have hdeadVal :
      (Value.deadMutBorrow none τ_b_0 τ_b τ_p (latestFuture τ_p τs')).AllValidLifetimes Γ :=
    ⟨trivial, hbv.2.2.2.2.2.1, hbv.2.2.2.2.2.2.1, hbv.2.2.2.2.1,
      BC.Value.AllValidLifetimes.latestFuture hbv.2.2.2.2.1 hbv.2.2.2.2.2.2.2⟩
  have hdeadFree : (Value.deadMutBorrow none τ_b_0 τ_b τ_p (latestFuture τ_p τs')).ListsFree
      (Γ.killSet ∅).toLftCtx :=
    Value.ListsFree.of_hiddenLists_empty
      (Value.hiddenLists_leaf (Or.inr (Or.inl ⟨_, _, _, _, _, rfl⟩)))
  have hlocal₁ := hw₁.sameView_local hD hgroup hbindingsWf hall hdrop hb hdeadWf
    (Value.toBC_endDeadResLoan_borrow ℓ α₀ α_b β₀ τ_p τ_b_0 τ_b τs')
    (by
      intro hf
      exact hf.2.2.2.1)
    trivial hdeadFree hfree hval hdeadVal
  have hl₁ := (hw₁.read_disjoint ⟨hd.2, hd.1⟩).mpr hl
  have hvalid₁ : Env.AllValidLifetimes Γ Ω₁ := EnvWrite.allValid hval hb hdeadVal hw₁
  have hnewWf : (if vis then Value.fakeMutLoan none v_f else v_f).WellFormed
      D Δ (Γ.killSet ∅) (Ω₁.alphaAt (Γ.killSet ∅) π_l) true := by
    have h := hvfWf.change_alpha (Α' := Ω₁.alphaAt (Γ.killSet ∅) π_l)
      (fun β hβ => absurd hβ (Finset.notMem_empty β))
    cases vis with
    | false => exact h
    | true => exact h
  have hnewVal : (if vis then Value.fakeMutLoan none v_f else v_f).AllValidLifetimes Γ := by
    cases vis with
    | false => exact hvfVal
    | true => exact ⟨trivial, hvfVal⟩
  have hnewNoHard :
      (if vis then Value.fakeMutLoan none v_f else v_f).NoHardPendingIn (Γ.killSet ∅) := by
    cases vis with
    | false => exact hvfNoHard
    | true =>
        simp only [↓reduceIte, Value.NoHardPendingIn]
        exact hvfNoHard
  have hnewFree : (if vis then Value.fakeMutLoan none v_f else v_f).ListsFree
      (Γ.killSet ∅).toLftCtx := by
    cases vis with
    | false => exact hvfFree
    | true => exact hvfFree.of_subset Value.hiddenLists_fakeMutLoan.le
  have hlocal₂ := hw₂.sameView_local hD hgroup hlocal₁.bindingsWf hlocal₁.endable
    hlocal₁.anonDroppable hl₁ hnewWf
    (Value.toBC_endDeadResLoan_loan vis ℓ α₀ β₀ α τ_p_l τ_f τs v_c v_f hto)
    (by
      intro hf
      exact hf.2.2.2.1)
    hnewNoHard hnewFree (hw₁.bindings_listsFree hfree hdeadFree) hvalid₁ hnewVal
  exact ⟨hlocal₁.bindingsWf, hlocal₂, EnvWrite.allValid hvalid₁ hl₁ hnewVal hw₂⟩

/-- **The simulation of Reorg-EndDeadReservedLoan.** From the simulation invariant,
    Reorg-EndDeadReservedLoan followed by one Reorg-Subtype step (`Env.dropDeadHidden_sim`, back
    to the strict mode) reaches an environment with the simulation invariant and the same BC
    view. Besides the rule's premises, with both sequences built sealed at index `∅`, the lemma
    needs: both written positions are framing-rule write positions; neither lies below a usable
    shared loan, a cyclic mutable borrow or a cyclic reserved loan
    (`Env.SharedTransform.endDeadResLoan`); and the loan's current value and the intermediate
    value are well formed at index `∅`. -/
theorem reorganization_endDeadResLoan_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω' : Env} {π_l π_b π_src π'_src : Path} {vis : Bool} {ℓ : LoanId}
    {α₀ α_b β₀ : Lifetime} {α : Option Lifetime}
    {τ_p_l τ_f τ_p τ_b_0 τ_b : BC.Value} {τs τs' : List BC.Value}
    {v_c v_p v_f v_src v'_src : Value} {P_src P'_src : Projs} {Α_b Α_l : BC.LftSet}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hseal : Γ.sealed = false)
    (hl : EnvRead Ω π_l (.resLoan false ℓ α₀ α τ_p_l v_c vis β₀ none τ_f τs))
    (hb : EnvRead Ω π_b (.resBorrow false ℓ α₀ α_b τ_p τs' β₀ none τ_b_0 τ_b))
    (hd : Path.Disjoint π_l π_b)
    (hw₁ : EnvWrite Ω π_b (.deadMutBorrow none τ_b_0 τ_b τ_p (latestFuture τ_p τs')) Ω₁)
    (hsrc : EnvRead Ω π_src v_src)
    (houter : OuterSharedLoans Γ Ω ∅ π_src v_src P_src Α_b π_b)
    (hseqP : subtypedValSequence D Δ Γ.seal ∅ Ω.loanSet v_c (τ_p :: τs') v_p)
    (hsrc' : EnvRead Ω π'_src v'_src)
    (houter' : OuterSharedLoans Γ Ω ∅ π'_src v'_src P'_src Α_l π_l)
    (hseqF : subtypedValSequence D Δ Γ.seal ∅ Ω.loanSet v_p (τ_f :: τs) v_f)
    (hto : v_f.toBC = latestFuture τ_f τs)
    (hvcWf : v_c.WellFormed D Δ Γ ∅ true) (hvpWf : v_p.WellFormed D Δ Γ ∅ true)
    (hvfWf : v_f.WellFormed D Δ Γ ∅ true) (hvfVal : v_f.AllValidLifetimes Γ)
    (hw₂ : EnvWrite Ω₁ π_l (if vis then .fakeMutLoan none v_f else v_f) Ω')
    (hclosed : Ω'.ClosedCycles)
    (hposB : Env.FramingWritePos Ω π_b) (hposL : Env.FramingWritePos Ω₁ π_l)
    (hnoSL : ∀ {q : Path} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {inner : Value},
      EnvRead Ω q (.shrLoan vis ℓ α inner) → (Path.IsPrefix q π_b ∨ Path.IsPrefix q π_l) →
      ¬ UsableSharedLifetime Γ α)
    (hnoCMB : ∀ {q : Path} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
      {σ_p_0 σ_p σ_c_0 σ_c : BC.Value} {v_c : Value},
      EnvRead Ω q (.cyclicMutBorrow ℓ Α_c α σ_p_0 σ_p σ_c_0 σ_c v_c) →
      ¬ Path.IsPrefix q π_b ∧ ¬ Path.IsPrefix q π_l)
    (hnoCRL : ∀ {q : Path} {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime}
      {f : BC.Value} {ts : List BC.Value} {current : Value},
      EnvRead Ω q (.cyclicResLoan vis ℓ Α_c β₀ β f ts current) →
      ¬ Path.IsPrefix q π_b ∧ ¬ Path.IsPrefix q π_l) :
    ∃ Ω'', Reorg D Δ Γ Ω Γ Ω'' ∧ Env.SimInvariant D Δ Γ [] Ω'' ∧ Ω''.toBC = Ω.toBC := by
  have hwfS : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfS.declsWf
  have hhid : Env.HiddenWf Γ Ω := hinv.core.hiddenWf
  have hk : Γ.killSet ∅ = Γ := Call.LftCtx.killSet_empty_eq hhid.1.1 hseal
  have hwfP : Env.WellFormed D Δ Γ Ω true := hwfS.toWellFormed.mono_allowDead
  have hval : Env.AllValidLifetimes Γ Ω := hwfS.allLive
  have hbindingsK : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Γ.killSet ∅) ∅ true := by
    rw [hk]
    exact hwfP.bindingsWf
  have hall : Env.EndableOrNoHard D Δ (Γ.killSet ∅) Ω := by
    rw [hk]
    intro x v hmem
    exact Or.inr (Or.inl (hval _ (Env.mem_bindings_of_mem_curFrame hmem)).noHardPendingIn)
  have hdropK : Env.AnonDroppable D Δ (Γ.killSet ∅) Ω := by
    rw [hk]
    exact hinv.core.anonDroppable
  have hvfWfK : v_f.WellFormed D Δ (Γ.killSet ∅) ∅ true := by
    rw [hk]
    exact hvfWf
  have hvfNoHard : v_f.NoHardPendingIn (Γ.killSet ∅) := by
    rw [hk]
    exact hvfVal.noHardPendingIn
  obtain ⟨hbindings₁K, hlocal₂, hval'⟩ :=
    Env.endDeadResLoan_local hD hbindingsK hall hdropK hval
      (Call.noOutliveFrozen_empty Γ.toLftCtx) hl hb hd hw₁ hto hvfWfK hvfVal hvfNoHard
      (hhid.listsWf.listsFree_killSet_of_kept ∅ (hl.append (.resLoan rfl rfl (.base rfl rfl)))
        ((hseqP.listsKept rfl).trans (hseqF.listsKept rfl)))
      (fun _ hp => (hhid.listsWf.listsFree_of_mem hp).killSet ∅) hw₂
  have hbindings₁ : ∀ p ∈ Ω₁.bindings, p.2.WellFormed D Δ Γ ∅ true := by
    rw [← hk]
    exact hbindings₁K
  have hbindings' : ∀ p ∈ Ω'.bindings, p.2.WellFormed D Δ Γ ∅ true := by
    rw [← hk]
    exact hlocal₂.bindingsWf
  have hdrop' : Env.AnonDroppable D Δ Γ Ω' := by
    rw [← hk]
    exact hlocal₂.anonDroppable
  have hΩ₁a : Ω₁.AnnotationsWf D Δ.toBC := Env.AnnotationsWf.of_wellFormed hbindings₁
  have hseqP' : subtypedValSequence D Δ Γ ∅ Ω.loanSet v_c (τ_p :: τs') v_p := hseqP.of_seal
  have hseqF' : subtypedValSequence D Δ Γ ∅ Ω.loanSet v_p (τ_f :: τs) v_f := hseqF.of_seal
  have hlinks : SequenceLinks D Δ Γ Ω.loanSet v_c v_f :=
    (hseqP'.links hD hvcWf).compose (hseqF'.links hD hvpWf)
  have hsourceShared : v_c.SharedLoanUnique := by
    intro Q Q' visQ visQ' k γ γ' inner inner' hread hread'
    have hpath := hwfP.loanUnique (hl.append (.resLoan rfl rfl hread))
      (hl.append (.resLoan rfl rfl hread')) rfl rfl
    exact (List.cons.inj (List.append_cancel_left (congrArg Path.projs hpath))).2
  have hshared : v_f.SharedLoanUnique :=
    hseqF'.sharedLoanUnique (hseqP'.sharedLoanUnique hsourceShared)
  obtain ⟨symbolOrigin, conditionalOrigin⟩ :=
    hw₁.returnedSymbolicOrigins hw₂ (hl.append (.resLoan rfl rfl (.base rfl rfl)))
      (hseqP'.subtypeSteps.trans hseqF'.subtypeSteps)
  have hsharedTransform := Env.SharedTransform.endDeadResLoan hl hb hd hw₁ hw₂ hlinks hwfP
    hnoSL hnoCMB hnoCRL
  have hreserved := Env.endDeadResLoan_reservedPairs hl hb hd hw₁ hw₂ hlinks hwfP hto hΩ₁a
  have hwf' : Env.WellFormed D Δ Γ Ω' true := {
    declsWf := hD
    tyVarsWf := hwfP.tyVarsWf
    bindingsWf := hbindings'
    symbolicAgreement := fun hr hr' => by
      obtain ⟨ρ, vis₀, lv₀, hs, he⟩ := symbolOrigin hr
      obtain ⟨ρ', vis₁, lv₁, hs', he'⟩ := symbolOrigin hr'
      exact he.trans ((hwfP.symbolicAgreement hs hs').trans he'.symm)
    symbolicConditionalAgreement := fun hr hr' => by
      obtain ⟨ρ, vis₀, lv₀, hs, he⟩ := symbolOrigin hr
      obtain ⟨ρ', child₀, pin₀, other₀, hs'⟩ := conditionalOrigin hr'
      exact he.trans (hwfP.symbolicConditionalAgreement hs hs')
    conditionalAgreement := fun hr hr' => by
      obtain ⟨ρ, child₀, pin₀, other₀, hs⟩ := conditionalOrigin hr
      obtain ⟨ρ', child₁, pin₁, other₁, hs'⟩ := conditionalOrigin hr'
      exact hwfP.conditionalAgreement hs hs'
    rlToRb := hreserved.rlToRb
    rbToRl := hreserved.rbToRl
    crlToCrb := hreserved.crlToCrb
    crbToCrl := hreserved.crbToCrl
    mlToMb := Env.endDeadResLoan_mlToMb hl hb hw₁ hw₂ hlinks hwfP
    mbToMl := Env.endDeadResLoan_mbToMl hl hb hd hw₁ hw₂ hlinks hwfP
    cmlToCmb := Env.endDeadResLoan_cmlToCmb hl hb hd hw₁ hw₂ hlinks hwfP hto hΩ₁a
    cmbToCml := Env.endDeadResLoan_cmbToCml hl hb hd hw₁ hw₂ hlinks hwfP hto hΩ₁a
    loanUnique := Env.endDeadResLoan_loanUnique hl hw₁ hw₂ hlinks hwfP hshared
    borrowUnique := Env.endDeadResLoan_borrowUnique hl hw₁ hw₂ hlinks hwfP
    sbToSl := hsharedTransform.sbToSl hwfP (fun hread _ => (hval.read hread).1)
  }
  have hkeptL : Value.ListsKept v_c v_f := (hseqP.listsKept rfl).trans (hseqF.listsKept rfl)
  have hhid' : Env.HiddenWf Γ Ω' := hhid.endDeadResLoan hl hb hd hw₁ hto hw₂ hkeptL
  obtain ⟨hview', hkept'⟩ := Env.framing_endDeadResLoan hinv.core.outerView
    hinv.core.outerKept hhid.listsWf.2 hl hw₁ hw₂ hkeptL hposB hposL
  have hstep : Reorg D Δ Γ Ω Γ Ω' :=
    Reorg.single (.endDeadResLoan hl hb hd hw₁ hsrc houter
      (hseqP.mono_alpha (Finset.empty_subset _)) hsrc' houter'
      (hseqF'.mono_alpha (Finset.empty_subset _)) rfl hw₂ hclosed rfl)
  have hacyc' : Ω'.BorrowDepAcyclic := Reorg.borrowDepAcyclic hinv.borrowDepAcyclic hstep
  obtain ⟨Ω'', hstep', hsim, hto''⟩ :=
    Env.dropDeadHidden_sim hD ⟨hwf', hval'⟩ hdrop' hclosed hacyc' hview' hkept' hhid'
  refine ⟨Ω'', hstep.trans hstep', hsim, ?_⟩
  rw [hto'', Env.toBC_endDeadResLoan hl hb hd hw₁ hto hw₂]

end BorrowCheck.LLBCA

end
