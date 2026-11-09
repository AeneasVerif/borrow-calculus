module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.ReservedReturn
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedResolve
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.ReturnReservedPairs
public import BorrowCheck.LLBCA.Proofs.WfCtxP3

@[expose] public section

namespace BorrowCheck.LLBCA

private def returnPath (vis : Bool) (Q : PathElems) : PathElems :=
  if vis then .loan :: Q else Q

private theorem returnPath_trace (vis : Bool) (Q : PathElems) :
    (returnPath vis Q).borrowTrace = Q.borrowTrace := by
  cases vis with
  | false => rfl
  | true => rfl

private theorem Read.returnPayload_path {vis : Bool} {β : Option Lifetime}
    {returned v : Value} {Q : PathElems}
    (hr : Read (if vis then .fakeMutLoan β returned else returned) Q v)
    (hn : ∀ α w, v ≠ .fakeMutLoan α w) :
    ∃ R, Q = returnPath vis R ∧ Read returned R v := by
  cases vis with
  | false => exact ⟨Q, rfl, hr⟩
  | true =>
      rcases hr.single_child (Value.single_child_of_equations (e := .loan) (inner := returned)
          (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
        ⟨hQ, he⟩ | ⟨R, hQ, hi⟩
      · exact (hn _ _ he.symm).elim
      · exact ⟨R, hQ, hi⟩

private theorem Read.returnPayload {vis : Bool} {β : Option Lifetime}
    {returned v : Value} {Q : PathElems}
    (hr : Read (if vis then .fakeMutLoan β returned else returned) Q v)
    (hn : ∀ α w, v ≠ .fakeMutLoan α w) :
    ∃ R, Read returned R v ∧ R.borrowTrace = Q.borrowTrace := by
  obtain ⟨R, hQ, hi⟩ := hr.returnPayload_path hn
  exact ⟨R, hi, by rw [hQ, returnPath_trace]⟩

private theorem Read.returnWrap {vis : Bool} {β : Option Lifetime} {returned v : Value}
    {Q : PathElems} (hr : Read returned Q v) :
    Read (if vis then .fakeMutLoan β returned else returned) (returnPath vis Q) v := by
  cases vis with
  | false => exact hr
  | true => exact .fakeMutLoan rfl rfl hr

private theorem Read.leaf_exact {leaf out : Value} {P : PathElems}
    (hleaf : ∀ e, leaf.childAt e = none) (hr : Read leaf P out) : P = [] ∧ out = leaf := by
  cases P with
  | nil => exact ⟨rfl, hr.det (.base rfl rfl)⟩
  | cons e P =>
      obtain ⟨child, hc, hi⟩ := Read.cons_iff.mp hr
      rw [hleaf e] at hc
      cases hc

private theorem Read.leaf_not_prefix {source leaf out : Value} {P Q : PathElems}
    (hleaf : ∀ e, leaf.childAt e = none) (hp : Read source P leaf) (hq : Read source Q out)
    (hne : out ≠ leaf) : ¬ P <+: Q := by
  rintro ⟨S, rfl⟩
  obtain ⟨v, hv, hi⟩ := hq.split
  have he := hv.det hp
  subst v
  exact hne (hi.leaf_exact hleaf).2

private theorem Write.clear_mutLoan_origin {source cut : Value} {P Q : PathElems} {p₀ p c₀ c : BC.Value}
    {vis : Bool} {k : LoanId} {a₀ a : Lifetime} {f : BC.Value} {ts : List BC.Value}
    (hw : Write source P (.deadMutBorrow none p₀ p c₀ c) cut)
    (hr : Read cut Q (.mutLoan vis k a₀ a f ts)) : Read source Q (.mutLoan vis k a₀ a f ts) := by
  rcases hw.read_cases hr with ⟨hd, hs⟩ | ⟨S, hQ, hs⟩ | ⟨S, hP, hn, old, hs, hw⟩
  · exact hs
  · have he := (hs.leaf_exact (by
        intro e
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
    cases he
  · exact (hw.mutLoan_not_ancestor hn).elim

private theorem Write.clear_mutBorrow_origin {source cut : Value} {P Q : PathElems} {p₀ p c₀ c : BC.Value}
    {k : LoanId} {a₀ : Lifetime} {a : Option Lifetime} {promise₀ promise : BC.Value} {current : Value}
    (hw : Write source P (.deadMutBorrow none p₀ p c₀ c) cut)
    (hr : Read cut Q (.mutBorrow k a₀ a promise₀ promise current)) :
    ∃ old, Read source Q (.mutBorrow k a₀ a promise₀ promise old) := by
  rcases hw.read_cases hr with ⟨hd, hs⟩ | ⟨S, hQ, hs⟩ | ⟨S, hP, hn, old, hs, hw⟩
  · exact ⟨current, hs⟩
  · have he := (hs.leaf_exact (by
        intro e
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
    cases he
  · obtain ⟨oldCurrent, he⟩ := hw.mutBorrow_ancestor hn
    subst old
    exact ⟨oldCurrent, hs⟩

private theorem Write.clear_pinnedMutBorrow_origin {source cut : Value} {P Q : PathElems}
    {p₀ p c₀ c : BC.Value}
    {k : LoanId} {a₀ : Lifetime} {β_c : Option Lifetime} {promise₀ promise view : BC.Value} {current : Value}
    (hw : Write source P (.deadMutBorrow none p₀ p c₀ c) cut)
    (hr : Read cut Q (.pinnedMutBorrow k a₀ β_c promise₀ promise view current)) :
    ∃ old, Read source Q (.pinnedMutBorrow k a₀ β_c promise₀ promise view old) := by
  rcases hw.read_cases hr with ⟨hd, hs⟩ | ⟨S, hQ, hs⟩ | ⟨S, hP, hn, old, hs, hw⟩
  · exact ⟨current, hs⟩
  · have he := (hs.leaf_exact (by
        intro e
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
    cases he
  · obtain ⟨oldCurrent, he⟩ := hw.pinnedMutBorrow_ancestor hn
    subst old
    exact ⟨oldCurrent, hs⟩

private theorem Write.mutBorrow_target_outside {source target new : Value} {P Q : PathElems}
    {k : LoanId} {a₀ : Lifetime} {a : Option Lifetime} {promise₀ promise : BC.Value} {current : Value}
    (hw : Write source P new target) (hr : Read source Q (.mutBorrow k a₀ a promise₀ promise current))
    (hn : ¬ P <+: Q) :
    ∃ next, Read target Q (.mutBorrow k a₀ a promise₀ promise next) := by
  by_cases hpre : Q <+: P
  · obtain ⟨S, hS⟩ := hpre
    have hne : S ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hS
      subst P
      exact hn List.prefix_rfl
    subst P
    obtain ⟨old, next, hread, hwrite, houter⟩ := hw.split
    have he := hread.det hr
    subst old
    obtain ⟨nextCurrent, he⟩ := hwrite.mutBorrow_target hne
    subst next
    exact ⟨nextCurrent, houter.readback⟩
  · exact ⟨current, (hw.read_disjoint_value ⟨hn, hpre⟩).mpr hr⟩

private theorem Write.clear_mutBorrow_target {source cut : Value} {P Q : PathElems}
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value}
    {k : LoanId} {a₀ : Lifetime} {a : Option Lifetime} {promise₀ promise : BC.Value} {current : Value}
    (hb : Read source P (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts))
    (hw : Write source P (.deadMutBorrow none f₀ f p (latestFuture p ts)) cut)
    (hr : Read source Q (.mutBorrow k a₀ a promise₀ promise current)) :
    ∃ next, Read cut Q (.mutBorrow k a₀ a promise₀ promise next) := by
  apply hw.mutBorrow_target_outside hr
  exact hb.leaf_not_prefix (by
    intro e
    cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hr (by intro he; cases he)

private theorem Write.pinnedMutBorrow_target_outside {source target new : Value}
    {P Q : PathElems} {k : LoanId} {a₀ : Lifetime} {β_c : Option Lifetime} {promise₀ promise τ_c : BC.Value}
    {current : Value}
    (hw : Write source P new target)
    (hr : Read source Q (.pinnedMutBorrow k a₀ β_c promise₀ promise τ_c current))
    (hn : ¬ P <+: Q) :
    ∃ next, Read target Q (.pinnedMutBorrow k a₀ β_c promise₀ promise τ_c next) := by
  by_cases hpre : Q <+: P
  · obtain ⟨S, hS⟩ := hpre
    have hne : S ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hS
      subst P
      exact hn List.prefix_rfl
    subst P
    obtain ⟨old, next, hread, hwrite, houter⟩ := hw.split
    have he := hread.det hr
    subst old
    obtain ⟨nextCurrent, he⟩ := hwrite.pinnedMutBorrow_target hne
    subst next
    exact ⟨nextCurrent, houter.readback⟩
  · exact ⟨current, (hw.read_disjoint_value ⟨hn, hpre⟩).mpr hr⟩

private theorem Write.clear_pinnedMutBorrow_target {source cut : Value} {P Q : PathElems}
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value}
    {k : LoanId} {a₀ : Lifetime} {β_c : Option Lifetime} {promise₀ promise τ_c : BC.Value} {current : Value}
    (hb : Read source P (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts))
    (hw : Write source P (.deadMutBorrow none f₀ f p (latestFuture p ts)) cut)
    (hr : Read source Q (.pinnedMutBorrow k a₀ β_c promise₀ promise τ_c current)) :
    ∃ next, Read cut Q (.pinnedMutBorrow k a₀ β_c promise₀ promise τ_c next) := by
  apply hw.pinnedMutBorrow_target_outside hr
  exact hb.leaf_not_prefix (by
    intro e
    cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hr (by intro he; cases he)

private theorem Write.clear_mutLoan_target {source cut : Value} {P Q : PathElems}
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value}
    {vis : Bool} {k : LoanId} {a₀ a : Lifetime} {future : BC.Value} {suffix : List BC.Value}
    (hb : Read source P (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts))
    (hw : Write source P (.deadMutBorrow none f₀ f p (latestFuture p ts)) cut)
    (hr : Read source Q (.mutLoan vis k a₀ a future suffix)) :
    Read cut Q (.mutLoan vis k a₀ a future suffix) := by
  have hnp := hb.leaf_not_prefix (by
    intro e
    cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hr (by intro he; cases he)
  have hnq := hr.leaf_not_prefix (by
    intro e
    cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hb (by intro he; cases he)
  exact (hw.read_disjoint_value ⟨hnp, hnq⟩).mpr hr

private theorem EnvRead.below_cyclicResLoan {Ω : Env} {π_l π : Path}
    {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime} {f : BC.Value}
    {ts : List BC.Value} {current v : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f ts current))
    (hr : EnvRead Ω π v) (hp : Path.IsPrefix π_l π)
    (hne : v ≠ .cyclicResLoan vis ℓ Α_c β₀ β_l f ts current) :
    ∃ Q, π = π_l ++ (.loan :: Q) ∧ Read current Q v := by
  obtain ⟨S, hS⟩ := hp.2
  have hpath : π = ⟨π_l.pos, π_l.projs ++ S⟩ := by
    cases π with
    | mk pos projs =>
        have he : pos = π_l.pos := hp.1.symm
        subst pos
        exact congrArg (fun Q => (⟨π_l.pos, Q⟩ : Path)) hS.symm
  subst π
  obtain ⟨root, hroot, hi⟩ := hr.split
  have he := hroot.det hl
  subst root
  cases S with
  | nil => exact (hne (hi.det (.base rfl rfl))).elim
  | cons e Q =>
      obtain ⟨child, hc, hr⟩ := Read.cons_iff.mp hi
      cases e with
      | loan =>
          have he : child = current := (Option.some.inj hc).symm
          subst child
          exact ⟨Q, rfl, hr⟩
      | var | deref | cycle | bot | field | ifThenElse => cases hc

private theorem Write.clear_cml_origin {source cut : Value} {P Q : PathElems} {p₀ p c₀ c : BC.Value}
    {vis : Bool} {k : LoanId} {a : Option Lifetime} {f : BC.Value} {ts : List BC.Value}
    (hw : Write source P (.deadMutBorrow none p₀ p c₀ c) cut)
    (hr : Read cut Q (.cyclicMutLoan vis k Α_m a f ts)) : Read source Q (.cyclicMutLoan vis k Α_m a f ts) := by
  rcases hw.read_cases hr with ⟨hd, hs⟩ | ⟨S, hQ, hs⟩ | ⟨S, hP, hn, old, hs, hw⟩
  · exact hs
  · have he := (hs.leaf_exact (by
        intro e
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
    cases he
  · exact (hw.cyclicMutLoan_not_ancestor hn).elim

private theorem Write.clear_cml_target {source cut : Value} {P Q : PathElems}
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value}
    {vis : Bool} {k : LoanId} {a : Option Lifetime} {future : BC.Value} {suffix : List BC.Value}
    (hb : Read source P (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts))
    (hw : Write source P (.deadMutBorrow none f₀ f p (latestFuture p ts)) cut)
    (hr : Read source Q (.cyclicMutLoan vis k Α_m a future suffix)) :
    Read cut Q (.cyclicMutLoan vis k Α_m a future suffix) := by
  have hnp := hb.leaf_not_prefix (by
    intro e
    cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hr (by intro he; cases he)
  have hnq := hr.leaf_not_prefix (by
    intro e
    cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hb (by intro he; cases he)
  exact (hw.read_disjoint_value ⟨hnp, hnq⟩).mpr hr

private theorem Write.clear_cmb_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {source cut old : Value} {P Q : PathElems} {p₀ p c₀ c : BC.Value}
    {k : LoanId} {a : Option Lifetime} {promise₀ promise currentType₀ currentType : BC.Value} {current : Value}
    (hback : BC.Subtype D Δ.toBC Γ ∅ (.deadMutBorrow none p₀ p c₀ c : Value).toBC old.toBC)
    (hold : Read source P old) (hw : Write source P (.deadMutBorrow none p₀ p c₀ c) cut)
    (hr : Read cut Q (.cyclicMutBorrow k Α_m a promise₀ promise currentType₀ currentType current))
    (hsw : source.AnnotationsWf D Δ.toBC) :
    ∃ before, Read source Q (.cyclicMutBorrow k Α_m a promise₀ promise currentType₀ currentType before) ∧
      Value.HasTypeTransport D Δ Γ before current := by
  rcases hw.read_cases hr with ⟨hd, hs⟩ | ⟨S, hQ, hs⟩ | ⟨S, hP, hn, root, hs, hw⟩
  · exact ⟨current, hs, fun ht => ht⟩
  · have he := (hs.leaf_exact (by
        intro e
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
    cases he
  · obtain ⟨R, before, rfl, rfl, hinner⟩ := hw.cyclicMutBorrow_ancestor hn
    have hrOld : Read before R old := by
      rw [hP] at hold
      obtain ⟨mid, hm, hi⟩ := hold.split
      have he := hm.det hs
      subst mid
      exact hi.after_child rfl
    have hsub := Value.write_subtype_back (Α := ∅) hrOld hinner hback (hsw.read hs).cyclicMutBorrow_child
    exact ⟨before, hs, fun ht => .transRule hsub ht⟩

private theorem Write.cmb_target_outside {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {source target old new : Value} {P Q : PathElems}
    {k : LoanId} {a : Option Lifetime} {promise₀ promise currentType₀ currentType : BC.Value} {current : Value}
    (hback : BC.Subtype D Δ.toBC Γ ∅ new.toBC old.toBC)
    (hold : Read source P old) (hw : Write source P new target)
    (hr : Read source Q (.cyclicMutBorrow k Α_m a promise₀ promise currentType₀ currentType current)) (hn : ¬ P <+: Q)
    (hcw : current.AnnotationsWf D Δ.toBC) :
    ∃ next, Read target Q (.cyclicMutBorrow k Α_m a promise₀ promise currentType₀ currentType next) ∧
      Value.HasTypeTransport D Δ Γ current next := by
  by_cases hpre : Q <+: P
  · obtain ⟨S, hS⟩ := hpre
    have hne : S ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hS
      subst P
      exact hn List.prefix_rfl
    subst P
    obtain ⟨root, next, hread, hwrite, houter⟩ := hw.split
    have he := hread.det hr
    subst root
    obtain ⟨R, nextCurrent, rfl, rfl, hinner⟩ := hwrite.cyclicMutBorrow_target hne
    have hrOld : Read current R old := by
      obtain ⟨mid, hm, hi⟩ := hold.split
      have he := hm.det hr
      subst mid
      exact hi.after_child rfl
    have hsub := Value.write_subtype_back (Α := ∅) hrOld hinner hback hcw
    exact ⟨nextCurrent, houter.readback, fun ht => .transRule hsub ht⟩
  · exact ⟨current, (hw.read_disjoint_value ⟨hn, hpre⟩).mpr hr, fun ht => ht⟩

/-- The pinned analogue of `Write.cmb_target_outside`. -/
private theorem Write.pmb_target_outside {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {source target old new : Value} {P Q : PathElems}
    {k : LoanId} {a₀ : Lifetime} {β_c : Option Lifetime} {promise₀ promise currentType : BC.Value} {current : Value}
    (hback : BC.Subtype D Δ.toBC Γ ∅ new.toBC old.toBC)
    (hold : Read source P old) (hw : Write source P new target)
    (hr : Read source Q (.pinnedMutBorrow k a₀ β_c promise₀ promise currentType current)) (hn : ¬ P <+: Q)
    (hcw : current.AnnotationsWf D Δ.toBC) :
    ∃ next, Read target Q (.pinnedMutBorrow k a₀ β_c promise₀ promise currentType next) ∧
      BC.Subtype D Δ.toBC Γ ∅ next.toBC current.toBC := by
  by_cases hpre : Q <+: P
  · obtain ⟨S, hS⟩ := hpre
    have hne : S ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hS
      subst P
      exact hn List.prefix_rfl
    subst P
    obtain ⟨root, next, hread, hwrite, houter⟩ := hw.split
    have he := hread.det hr
    subst root
    obtain ⟨R, nextCurrent, rfl, rfl, hinner⟩ := hwrite.pinnedMutBorrow_target_inner hne
    have hrOld : Read current R old := by
      obtain ⟨mid, hm, hi⟩ := hold.split
      have he := hm.det hr
      subst mid
      exact hi.after_child rfl
    have hsub := Value.write_subtype_back (Α := ∅) hrOld hinner hback hcw
    exact ⟨nextCurrent, houter.readback, hsub⟩
  · exact ⟨current, (hw.read_disjoint_value ⟨hn, hpre⟩).mpr hr, .refl rfl⟩

private theorem EnvWrite.cmb_target_typed_outside {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {p q : Path} {old new : Value}
    {k : LoanId} {a : Option Lifetime} {promise₀ promise currentType₀ currentType : BC.Value} {current : Value}
    (hback : BC.Subtype D Δ.toBC Γ ∅ new.toBC old.toBC)
    (hold : EnvRead Ω p old) (hw : EnvWrite Ω p new Ω')
    (hr : EnvRead Ω q (.cyclicMutBorrow k Α_m a promise₀ promise currentType₀ currentType current))
    (hn : ¬ Path.IsPrefix p q) (hcw : current.AnnotationsWf D Δ.toBC) :
    ∃ next, EnvRead Ω' q (.cyclicMutBorrow k Α_m a promise₀ promise currentType₀ currentType next) ∧
      Value.HasTypeTransport D Δ Γ current next := by
  by_cases hpre : Path.IsPrefix q p
  · obtain ⟨S, hS⟩ := hpre.2
    have hne : S ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hS
      exact hn ⟨hpre.1.symm, hS ▸ List.prefix_rfl⟩
    have he : p = ⟨q.pos, q.projs ++ S⟩ := by
      have hpos := hpre.1.symm
      cases p
      simp_all
    subst p
    obtain ⟨root, next, hread, hwrite, houter⟩ := hw.split
    have he := hread.det hr
    subst root
    obtain ⟨R, nextCurrent, rfl, rfl, hinner⟩ := hwrite.cyclicMutBorrow_target hne
    have hrOld : Read current R old := by
      obtain ⟨mid, hm, hi⟩ := hold.split
      have he := hm.det hr
      subst mid
      exact hi.after_child rfl
    have hsub := Value.write_subtype_back (Α := ∅) hrOld hinner hback hcw
    exact ⟨nextCurrent, houter.read_written, fun ht => .transRule hsub ht⟩
  · exact ⟨current, (hw.read_disjoint ⟨hn, hpre⟩).mpr hr, fun ht => ht⟩

private theorem EnvRead.return_leaf_not_prefix {Ω : Env} {p q : Path} {leaf out : Value}
    (hp : EnvRead Ω p leaf) (hq : EnvRead Ω q out)
    (hleaf : ∀ e, leaf.childAt e = none) (hne : out ≠ leaf) : ¬ Path.IsPrefix p q := by
  intro hpre
  cases hp with
  | @base source hl hs =>
      cases hq with
      | @base source' hl' hs' =>
          rw [hpre.1] at hl
          have he := Option.some.inj (hl.symm.trans hl')
          subst source'
          exact hs.leaf_not_prefix hleaf hs' hne hpre.2

private theorem return_descriptor_refl {D Δ Γ} (d : ReservedDescriptor) :
    ReservedDescriptor.RelR (Value.HasTypeTransport D Δ Γ) D Δ Γ d d :=
  ReservedDescriptor.RelR.of_rel Value.HasTypeTransport.refl (.refl d)

private theorem return_types_origin {D Δ Γ} {a : Option ReservedDescriptor} {b : ReservedDescriptor}
    (h : Option.Rel (ReservedDescriptor.RelR (Value.HasTypeTransport D Δ Γ) D Δ Γ) a (some b)) :
    ∃ d, a = some d ∧ ReservedDescriptor.RelR (Value.HasTypeTransport D Δ Γ) D Δ Γ d b := by
  cases h with
  | some h => exact ⟨_, rfl, h⟩

private theorem return_types_target {D Δ Γ} {a : ReservedDescriptor} {b : Option ReservedDescriptor}
    (h : Option.Rel (ReservedDescriptor.RelR (Value.HasTypeTransport D Δ Γ) D Δ Γ) (some a) b) :
    ∃ d, b = some d ∧ ReservedDescriptor.RelR (Value.HasTypeTransport D Δ Γ) D Δ Γ a d := by
  cases h with
  | some h => exact ⟨_, rfl, h⟩

private theorem Write.clear_reserved_origin {D Δ Γ source cut old P Q p c v}
    {d : ReservedDescriptor}
    (hback : BC.Subtype D Δ.toBC Γ ∅ (.deadMutBorrow none p₀ p c₀ c : Value).toBC old.toBC)
    (hold : Read source P old) (hw : Write source P (.deadMutBorrow none p₀ p c₀ c) cut)
    (hr : Read cut Q v) (hv : v.reservedDescriptor = some d)
    (hsa : source.AnnotationsWf D Δ.toBC) :
    ∃ v₀ d₀, Read source Q v₀ ∧ v₀.reservedDescriptor = some d₀ ∧
      ReservedDescriptor.RelR (Value.HasTypeTransport D Δ Γ) D Δ Γ d₀ d := by
  rcases hw.read_cases hr with ⟨hd, hs⟩ | ⟨S, hQ, hs⟩ | ⟨S, hP, hn, root, hs, hw⟩
  · exact ⟨v, d, hs, hv, return_descriptor_refl d⟩
  · have he := (hs.leaf_exact (by
        intro e
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
    subst v
    cases hv
  · have hrOld : Read root S old := by
      rw [hP] at hold
      obtain ⟨mid, hm, hi⟩ := hold.split
      have he := hm.det hs
      subst mid
      exact hi
    have hrel := hw.reserved_types_transport hback hrOld hn (hsa.read hs)
    rw [hv] at hrel
    obtain ⟨d₀, hd₀, hrel⟩ := return_types_origin hrel
    exact ⟨root, d₀, hs, hd₀, hrel⟩

private theorem Write.reserved_target_outside {D Δ Γ source target old new P Q v}
    {d : ReservedDescriptor}
    (hback : BC.Subtype D Δ.toBC Γ ∅ new.toBC old.toBC)
    (hold : Read source P old) (hw : Write source P new target)
    (hr : Read source Q v) (hv : v.reservedDescriptor = some d) (hn : ¬ P <+: Q)
    (hsa : source.AnnotationsWf D Δ.toBC) :
    ∃ v' d', Read target Q v' ∧ v'.reservedDescriptor = some d' ∧
      ReservedDescriptor.RelR (Value.HasTypeTransport D Δ Γ) D Δ Γ d d' := by
  by_cases hpre : Q <+: P
  · obtain ⟨S, hS⟩ := hpre
    have hne : S ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hS
      subst P
      exact hn List.prefix_rfl
    subst P
    obtain ⟨root, next, hread, hwrite, houter⟩ := hw.split
    have he := hread.det hr
    subst root
    have hrOld : Read v S old := by
      obtain ⟨mid, hm, hi⟩ := hold.split
      have he := hm.det hr
      subst mid
      exact hi
    have hrel := hwrite.reserved_types_transport hback hrOld hne (hsa.read hr)
    rw [hv] at hrel
    obtain ⟨d', hd', hrel⟩ := return_types_target hrel
    exact ⟨next, d', houter.readback, hd', hrel⟩
  · exact ⟨v, d, (hw.read_disjoint_value ⟨hn, hpre⟩).mpr hr, hv, return_descriptor_refl d⟩

private theorem Write.clear_ownedBorrow_origin {source cut : Value} {P Q : PathElems}
    {p₀ p c₀ c : BC.Value} {v : Value} {k : LoanId}
    (hw : Write source P (.deadMutBorrow none p₀ p c₀ c) cut) (hr : Read cut Q v)
    (hid : v.mutBorrowId = some k) :
    ∃ w, Read source Q w ∧ w.mutBorrowId = some k := by
  rcases hw.read_cases hr with ⟨hd, hs⟩ | ⟨S, hQ, hs⟩ | ⟨S, hP, hn, root, hs, hw⟩
  · exact ⟨v, hs, hid⟩
  · have he := (hs.leaf_exact (by
        intro e
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
    subst v
    cases hid
  · exact ⟨root, hs, (hw.ownedBorrowId_eq_of_nonempty hn).trans hid⟩

private theorem Write.clear_ownedLoan_origin {source cut : Value} {P Q : PathElems}
    {p₀ p c₀ c : BC.Value} {v : Value} {k : LoanId}
    (hw : Write source P (.deadMutBorrow none p₀ p c₀ c) cut) (hr : Read cut Q v)
    (hid : v.loanId = some k) :
    ∃ w, Read source Q w ∧ w.loanId = some k := by
  rcases hw.read_cases hr with ⟨hd, hs⟩ | ⟨S, hQ, hs⟩ | ⟨S, hP, hn, root, hs, hw⟩
  · exact ⟨v, hs, hid⟩
  · have he := (hs.leaf_exact (by
        intro e
        cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).2
    subst v
    cases hid
  · exact ⟨root, hs, (hw.ownedLoanId_eq_of_nonempty hn).trans hid⟩

section Return

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
  {Ω Ω' : Env} {π_l : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
  {β_b β'_l : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value}
  {current cut returned : Value} {P : PathElems}
  (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
  (hborrow : Read current P (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
  (hcut : Write current P (.deadMutBorrow none f_b_0 f_b p (latestFuture p ts_b)) cut)
  (hlinks : SequenceLinks D Δ Γ Ω.loanSet cut returned)
  (hwrite : EnvWrite Ω π_l (if vis then .fakeMutLoan β'_l returned else returned) Ω')

include hloan hcut hlinks hwrite in
theorem Env.returnReserved_mutLoan_origin
    {π : Path} {visible : Bool} {k : LoanId} {a₀ a : Lifetime} {future : BC.Value} {suffix : List BC.Value}
    (hr : EnvRead Ω' π (.mutLoan visible k a₀ a future suffix)) :
    ∃ π₀ visible₀ a₁ suffix₀,
      EnvRead Ω π₀ (.mutLoan visible₀ k a₀ a₁ future suffix₀) ∧
      π₀.pos = π.pos ∧ π₀.projs.branches = π.projs.branches := by
  rcases hwrite.read_cases hr with ⟨hd, hs⟩ | ⟨Q, hπ, hs⟩ | ⟨Q, hπ, hn, old, hs, hw⟩
  · exact ⟨π, visible, a, suffix, hs, rfl, rfl⟩
  · obtain ⟨R, hr, htrace⟩ := hs.returnPayload (by intro α w he; cases he)
    obtain ⟨Q₀, visible₀, a₁, suffix₀, hroot, hbranch, hle, hfuture⟩ := hlinks.mutLoanOrigins.read hr
    have hs := hcut.clear_mutLoan_origin hroot
    refine ⟨π_l ++ (.loan :: Q₀), visible₀, a₁, suffix₀, hloan.append (.cyclicResLoan rfl rfl hs), ?_, ?_⟩
    · rw [hπ]
      rfl
    · rw [hπ]
      change (π_l.projs ++ (.loan :: Q₀)).branches = (π_l.projs ++ Q).branches
      rw [PathElems.branches_append, PathElems.branches_append, PathElems.branches_loan,
        hbranch, PathElems.branches_eq_of_borrowTrace_eq htrace]
  · exact (hw.mutLoan_not_ancestor hn).elim

include hloan hcut hlinks hwrite in
theorem Env.returnReserved_mutBorrow_origin
    {π : Path} {k : LoanId} {a₀ : Lifetime} {a : Option Lifetime}
    {promise₀ promise : BC.Value} {value : Value}
    (hr : EnvRead Ω' π (.mutBorrow k a₀ a promise₀ promise value)) :
    ∃ π₀ a₁ b promise' value₀,
      EnvRead Ω π₀ (.mutBorrow k a₁ b promise₀ promise' value₀) ∧
      π₀.pos = π.pos ∧ π₀.projs.borrowTrace = π.projs.borrowTrace := by
  rcases hwrite.read_cases hr with ⟨hd, hs⟩ | ⟨Q, hπ, hs⟩ | ⟨Q, hπ, hn, old, hs, hw⟩
  · exact ⟨π, a₀, a, promise, value, hs, rfl, rfl⟩
  · obtain ⟨R, hr, htrace⟩ := hs.returnPayload (by intro α w he; cases he)
    obtain ⟨Q₀, a₁, b, promise', value₀, hroot, htrace₀⟩ := hlinks.mutBorrowOrigins.read hr
    obtain ⟨oldCurrent, hs⟩ := hcut.clear_mutBorrow_origin hroot
    refine ⟨π_l ++ (.loan :: Q₀), a₁, b, promise', oldCurrent,
      hloan.append (.cyclicResLoan rfl rfl hs), ?_, ?_⟩
    · rw [hπ]
      rfl
    · rw [hπ]
      change (π_l.projs ++ (.loan :: Q₀)).borrowTrace = (π_l.projs ++ Q).borrowTrace
      rw [PathElems.borrowTrace_append, PathElems.borrowTrace_append, PathElems.borrowTrace_loan,
        htrace₀, htrace]
  · obtain ⟨oldCurrent, he⟩ := hw.mutBorrow_ancestor hn
    subst old
    exact ⟨π, a₀, a, promise, oldCurrent, hs, rfl, rfl⟩

include hloan hborrow hcut hlinks hwrite in
theorem Env.returnReserved_mutBorrow_target
    {π : Path} {k : LoanId} {a₀ : Lifetime} {a : Option Lifetime}
    {promise₀ promise : BC.Value} {value : Value}
    (hr : EnvRead Ω π (.mutBorrow k a₀ a promise₀ promise value)) :
    ∃ π' b promise' value',
      EnvRead Ω' π' (.mutBorrow k a₀ b promise₀ promise' value') ∧
      π'.pos = π.pos ∧ π'.projs.borrowTrace = π.projs.borrowTrace ∧
      BC.Subtype D Δ.toBC Γ ∅ promise' promise := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := hloan.below_cyclicResLoan hr hp (by intro he; cases he)
    obtain ⟨cutCurrent, hcutRead⟩ := hcut.clear_mutBorrow_target hborrow hi
    obtain ⟨R, b, promise', value', htarget, htrace, hge, htype, hsteps⟩ :=
      hlinks.mutBorrowTargets.read hcutRead
    refine ⟨π_l ++ returnPath vis R, b, promise', value',
      hwrite.read_written.append htarget.returnWrap, ?_, ?_, htype⟩
    · rw [hπ]
      rfl
    · rw [hπ]
      change (π_l.projs ++ returnPath vis R).borrowTrace = (π_l.projs ++ (.loan :: Q)).borrowTrace
      rw [PathElems.borrowTrace_append, PathElems.borrowTrace_append, returnPath_trace,
        PathElems.borrowTrace_loan, htrace]
  · obtain ⟨next, ht⟩ := hwrite.mutBorrowTarget_outside hr hp
    exact ⟨π, a, promise, next, ht, rfl, rfl, .refl rfl⟩

include hloan hborrow hcut hlinks hwrite in
theorem Env.returnReserved_pinnedMutBorrow_target
    {π : Path} {k : LoanId} {a₀ : Lifetime} {β_c : Option Lifetime}
    {promise₀ promise τ_c : BC.Value} {value : Value}
    (hr : EnvRead Ω π (.pinnedMutBorrow k a₀ β_c promise₀ promise τ_c value)) :
    ∃ π' β'_c promise' τ'_c value',
      EnvRead Ω' π' (.pinnedMutBorrow k a₀ β'_c promise₀ promise' τ'_c value') ∧
      BC.Subtype D Δ.toBC Γ ∅ promise' promise := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := hloan.below_cyclicResLoan hr hp (by intro he; cases he)
    obtain ⟨cutCurrent, hcutRead⟩ := hcut.clear_pinnedMutBorrow_target hborrow hi
    obtain ⟨R, β'_c, promise', τ'_c, value', htarget, _, htype⟩ :=
      hlinks.pinnedMutBorrowTargets.read hcutRead
    exact ⟨π_l ++ returnPath vis R, β'_c, promise', τ'_c, value',
      hwrite.read_written.append htarget.returnWrap, htype⟩
  · obtain ⟨next, ht⟩ := hwrite.pinnedMutBorrowTarget_outside hr hp
    exact ⟨π, β_c, promise, τ_c, next, ht, .refl rfl⟩

include hloan hborrow hcut hlinks hwrite in
theorem Env.returnReserved_mutLoan_target
    {π : Path} {visible : Bool} {k : LoanId} {a₀ a : Lifetime}
    {future : BC.Value} {suffix : List BC.Value}
    (hr : EnvRead Ω π (.mutLoan visible k a₀ a future suffix)) :
    ∃ π' visible' b suffix',
      EnvRead Ω' π' (.mutLoan visible' k a₀ b future suffix') := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := hloan.below_cyclicResLoan hr hp (by intro he; cases he)
    have hcutRead := hcut.clear_mutLoan_target hborrow hi
    obtain ⟨R, visible', b, suffix', ht, hbranch, hle, hsub⟩ := hlinks.mutLoanTargets.read hcutRead
    exact ⟨π_l ++ returnPath vis R, visible', b, suffix', hwrite.read_written.append ht.returnWrap⟩
  · have hn : ¬ Path.IsPrefix π π_l := by
      intro hpre
      have he := (hr.mutLoan_prefix_eq hloan hpre).2
      cases he
    exact ⟨π, visible, a, suffix, (hwrite.read_disjoint ⟨hp, hn⟩).mpr hr⟩

include hloan hborrow hcut hlinks hwrite in
theorem Env.returnReserved_mlToMb (hwf : Env.WellFormed D Δ Γ Ω true)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ) :
    ∀ {π : Path} {visible : Bool} {k : LoanId} {a₀ a : Lifetime}
      {future : BC.Value} {suffix : List BC.Value},
      EnvRead Ω' π (.mutLoan visible k a₀ a future suffix) →
      ∃ π_b b₀ b promise₀ promise value,
        (EnvRead Ω' π_b (.mutBorrow k b₀ b promise₀ promise value) ∨
          ∃ τ_c, EnvRead Ω' π_b (.pinnedMutBorrow k b₀ b promise₀ promise τ_c value)) ∧
        relatedMutb D Δ Γ a₀ b₀ future promise := by
  intro π visible k a₀ a future suffix hr
  obtain ⟨π₀, visible₀, a₁, suffix₀, hs, hpos, hbranch⟩ :=
    Env.returnReserved_mutLoan_origin hloan hcut hlinks hwrite hr
  obtain ⟨π_b, b₀, b, promise₀, promise, value, hb, hfix, htype⟩ := hwf.mlToMb_le hcl hs
  rcases hb with hb | ⟨τ_c, hb⟩
  · obtain ⟨π_b', b', promise', value', hb', hpos', htrace, hbelow⟩ :=
      Env.returnReserved_mutBorrow_target hloan hborrow hcut hlinks hwrite hb
    exact ⟨π_b', b₀, b', promise₀, promise', value', Or.inl hb', hfix, .transRule hbelow htype⟩
  · obtain ⟨π_b', b', promise', τ'_c, value', hb', hbelow⟩ :=
      Env.returnReserved_pinnedMutBorrow_target hloan hborrow hcut hlinks hwrite hb
    exact ⟨π_b', b₀, b', promise₀, promise', value', Or.inr ⟨τ'_c, hb'⟩, hfix,
      .transRule hbelow htype⟩

include hloan hborrow hcut hlinks hwrite in
theorem Env.returnReserved_mbToMl (hwf : Env.WellFormed D Δ Γ Ω true)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ) :
    ∀ {π : Path} {k : LoanId} {a₀ : Lifetime} {a : Option Lifetime}
      {promise₀ promise : BC.Value} {value : Value},
      EnvRead Ω' π (.mutBorrow k a₀ a promise₀ promise value) →
      ∃ π_l visible b₀ b future suffix,
        EnvRead Ω' π_l (.mutLoan visible k b₀ b future suffix) ∧
        relatedMutb D Δ Γ b₀ a₀ future promise := by
  intro π k a₀ a promise₀ promise value hr
  obtain ⟨π₀, a₁, b, promise', value₀, hs, hpos, htrace⟩ :=
    Env.returnReserved_mutBorrow_origin hloan hcut hlinks hwrite hr
  obtain ⟨π₁, b₁, promise₁, value₁, ht, hpos₁, htrace₁, hbelow⟩ :=
    Env.returnReserved_mutBorrow_target hloan hborrow hcut hlinks hwrite hs
  have hpath := EnvRead.mutBorrow_paths_eq_of_trace hr ht
    (hpos.symm.trans hpos₁.symm) (htrace₁.trans htrace)
  subst π₁
  cases hr.det ht
  obtain ⟨π_l₀, visible, b₀, b_l, future, suffix, hl, hfix, htype⟩ := hwf.mbToMl_le hcl hs
  obtain ⟨π_l₁, visible₁, b_l₁, suffix₁, hl₁⟩ :=
    Env.returnReserved_mutLoan_target hloan hborrow hcut hlinks hwrite hl
  exact ⟨π_l₁, visible₁, b₀, b_l₁, future, suffix₁, hl₁, hfix, .transRule hbelow htype⟩

include hloan hcut hlinks hwrite in
/-- A pinned mutable borrow after the return comes from one before it. -/
theorem Env.returnReserved_pinnedMutBorrow_origin
    {π : Path} {k : LoanId} {a₀ : Lifetime} {β_c : Option Lifetime}
    {promise₀ promise view : BC.Value} {value : Value}
    (hr : EnvRead Ω' π (.pinnedMutBorrow k a₀ β_c promise₀ promise view value)) :
    ∃ π₀ a₁ β'_c promise' view' value₀,
      EnvRead Ω π₀ (.pinnedMutBorrow k a₁ β'_c promise₀ promise' view' value₀) := by
  rcases hwrite.read_cases hr with ⟨hd, hs⟩ | ⟨Q, hπ, hs⟩ | ⟨Q, hπ, hn, old, hs, hw⟩
  · exact ⟨π, a₀, β_c, promise, view, value, hs⟩
  · obtain ⟨R, hr, -⟩ := hs.returnPayload (by intro α w he; cases he)
    obtain ⟨Q₀, a₁, β'_c, promise', view', value₀, hroot, -⟩ :=
      hlinks.pinnedMutBorrowOrigins.read hr
    obtain ⟨oldCurrent, hs⟩ := hcut.clear_pinnedMutBorrow_origin hroot
    exact ⟨π_l ++ (.loan :: Q₀), a₁, β'_c, promise', view', oldCurrent,
      hloan.append (.cyclicResLoan rfl rfl hs)⟩
  · obtain ⟨oldCurrent, he⟩ := hw.pinnedMutBorrow_ancestor hn
    subst old
    exact ⟨π, a₀, β_c, promise, view, oldCurrent, hs⟩

include hloan hborrow hcut hlinks hwrite in
/-- The return keeps the loan of every pinned mutable borrow. -/
theorem Env.returnReserved_pinnedLoans (hpin : Env.PinnedLoans Ω) : Env.PinnedLoans Ω' := by
  intro π k a₀ β_c promise₀ promise view value hr
  obtain ⟨π₀, a₁, _, promise', view', value₀, hs⟩ :=
    Env.returnReserved_pinnedMutBorrow_origin hloan hcut hlinks hwrite hr
  obtain ⟨π_m, visible, b₀, b, future, suffix, hml⟩ := hpin hs
  obtain ⟨π', visible', b', suffix', ht⟩ :=
    Env.returnReserved_mutLoan_target hloan hborrow hcut hlinks hwrite hml
  exact ⟨π', visible', b₀, b', future, suffix', ht⟩

include hloan hcut hlinks hwrite in
theorem Env.returnReserved_cml_origin
    {π : Path} {Α_m : BC.LftSet} {visible : Bool} {k : LoanId} {a : Option Lifetime}
    {future : BC.Value} {suffix : List BC.Value}
    (hr : EnvRead Ω' π (.cyclicMutLoan visible k Α_m a future suffix)) :
    ∃ π₀ visible₀ a₁ suffix₀,
      EnvRead Ω π₀ (.cyclicMutLoan visible₀ k Α_m a₁ future suffix₀) ∧
      π₀.pos = π.pos ∧ π₀.projs.branches = π.projs.branches := by
  rcases hwrite.read_cases hr with ⟨hd, hs⟩ | ⟨Q, hπ, hs⟩ | ⟨Q, hπ, hn, old, hs, hw⟩
  · exact ⟨π, visible, a, suffix, hs, rfl, rfl⟩
  · obtain ⟨R, hr, htrace⟩ := hs.returnPayload (by intro α w he; cases he)
    obtain ⟨Q₀, visible₀, a₁, suffix₀, hroot, hbranch⟩ := hlinks.cyclicLinks.loanOrigin hr
    have hs := hcut.clear_cml_origin hroot
    refine ⟨π_l ++ (.loan :: Q₀), visible₀, a₁, suffix₀, hloan.append (.cyclicResLoan rfl rfl hs), ?_, ?_⟩
    · rw [hπ]
      rfl
    · rw [hπ]
      change (π_l.projs ++ (.loan :: Q₀)).branches = (π_l.projs ++ Q).branches
      rw [PathElems.branches_append, PathElems.branches_append, PathElems.branches_loan,
        hbranch, PathElems.branches_eq_of_borrowTrace_eq htrace]
  · exact (hw.cyclicMutLoan_not_ancestor hn).elim

include hloan hborrow hcut hlinks hwrite in
theorem Env.returnReserved_cml_target
    {π : Path} {Α_m : BC.LftSet} {visible : Bool} {k : LoanId} {a : Option Lifetime}
    {future : BC.Value} {suffix : List BC.Value}
    (hr : EnvRead Ω π (.cyclicMutLoan visible k Α_m a future suffix)) :
    ∃ π' visible' b suffix', EnvRead Ω' π' (.cyclicMutLoan visible' k Α_m b future suffix') := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := hloan.below_cyclicResLoan hr hp (by intro he; cases he)
    have hcutRead := hcut.clear_cml_target hborrow hi
    obtain ⟨R, visible', b, suffix', ht, hbranch⟩ := hlinks.cyclicLinks.loanTarget hcutRead
    exact ⟨π_l ++ returnPath vis R, visible', b, suffix', hwrite.read_written.append ht.returnWrap⟩
  · have hn := hr.return_leaf_not_prefix hloan
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      (by intro he; cases he)
    exact ⟨π, visible, a, suffix, (hwrite.read_disjoint ⟨hp, hn⟩).mpr hr⟩

variable
  (hbackCut : BC.Subtype D Δ.toBC Γ ∅
    (Value.deadMutBorrow none f_b_0 f_b p (latestFuture p ts_b)).toBC
    (Value.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b).toBC)
  (hbackRoot : BC.Subtype D Δ.toBC Γ ∅
    (if vis then Value.fakeMutLoan β'_l returned else returned).toBC
    (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).toBC)

include hloan hborrow hcut hlinks hwrite hbackCut hbackRoot in
theorem Env.returnReserved_cmb_origin
    {π : Path} {Α_m : BC.LftSet} {k : LoanId} {a : Option Lifetime}
    {promise₀ promise currentType₀ currentType : BC.Value} {value : Value}
    (hr : EnvRead Ω' π (.cyclicMutBorrow k Α_m a promise₀ promise currentType₀ currentType value))
    (hΩa : Ω.AnnotationsWf D Δ.toBC) :
    ∃ π₀ b promise'₀ promise' currentType'₀ currentType' value₀,
      EnvRead Ω π₀ (.cyclicMutBorrow k Α_m b promise'₀ promise' currentType'₀ currentType' value₀) ∧
      π₀.pos = π.pos ∧ π₀.projs.borrowTrace = π.projs.borrowTrace ∧
      Value.HasTypeTransport D Δ Γ value₀ value := by
  rcases hwrite.read_cases hr with ⟨hd, hs⟩ | ⟨Q, hπ, hs⟩ | ⟨Q, hπ, hn, old, hs, hw⟩
  · exact ⟨π, a, promise₀, promise, currentType₀, currentType, value, hs, rfl, rfl, fun ht => ht⟩
  · obtain ⟨R, hr, htrace⟩ := hs.returnPayload (by intro α w he; cases he)
    obtain ⟨Q₀, b, promise'₀, promise', currentType'₀, currentType', hroot, htrace₀⟩ :=
      hlinks.cyclicLinks.borrowOrigin hr
    obtain ⟨before, hs, htypes⟩ :=
      hcut.clear_cmb_origin hbackCut hborrow hroot (hΩa hloan).cyclicResLoan_child
    refine ⟨π_l ++ (.loan :: Q₀), b, promise'₀, promise', currentType'₀, currentType', before,
      hloan.append (.cyclicResLoan rfl rfl hs), ?_, ?_, htypes⟩
    · rw [hπ]
      rfl
    · rw [hπ]
      change (π_l.projs ++ (.loan :: Q₀)).borrowTrace = (π_l.projs ++ Q).borrowTrace
      rw [PathElems.borrowTrace_append, PathElems.borrowTrace_append, PathElems.borrowTrace_loan,
        htrace₀, htrace]
  · obtain ⟨R, before, rfl, rfl, hinner⟩ := hw.cyclicMutBorrow_ancestor hn
    have hrOld : Read before R (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current) := by
      rw [hπ] at hloan
      obtain ⟨mid, hm, hi⟩ := hloan.split
      have he := hm.det hs
      subst mid
      exact hi.after_child rfl
    have hsub := Value.write_subtype_back (Α := ∅) hrOld hinner hbackRoot
      (hΩa hs).cyclicMutBorrow_child
    exact ⟨π, a, promise₀, promise, currentType₀, currentType, before, hs, rfl, rfl,
      fun ht => .transRule hsub ht⟩

include hloan hborrow hcut hlinks hwrite hbackCut hbackRoot in
theorem Env.returnReserved_cmb_target
    {π : Path} {Α_m : BC.LftSet} {k : LoanId} {a : Option Lifetime}
    {promise₀ promise currentType₀ currentType : BC.Value} {value : Value}
    (hr : EnvRead Ω π (.cyclicMutBorrow k Α_m a promise₀ promise currentType₀ currentType value))
    (hΩa : Ω.AnnotationsWf D Δ.toBC) :
    ∃ π' b promise'₀ promise' currentType'₀ currentType' value',
      EnvRead Ω' π' (.cyclicMutBorrow k Α_m b promise'₀ promise' currentType'₀ currentType' value') ∧
      π'.pos = π.pos ∧ π'.projs.borrowTrace = π.projs.borrowTrace ∧
      Value.HasTypeTransport D Δ Γ value value' := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := hloan.below_cyclicResLoan hr hp (by intro he; cases he)
    have hn := hborrow.leaf_not_prefix
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      hi (by intro he; cases he)
    obtain ⟨cutCurrent, hcutRead, htypes⟩ := hcut.cmb_target_outside hbackCut hborrow hi hn
      ((hΩa hloan).cyclicResLoan_child.read hi).cyclicMutBorrow_child
    obtain ⟨R, b, promise'₀, promise', currentType'₀, currentType', htarget, htrace⟩ :=
      hlinks.cyclicLinks.borrowTarget hcutRead
    refine ⟨π_l ++ returnPath vis R, b, promise'₀, promise', currentType'₀, currentType', cutCurrent,
      hwrite.read_written.append htarget.returnWrap, ?_, ?_, htypes⟩
    · rw [hπ]
      rfl
    · rw [hπ]
      change (π_l.projs ++ returnPath vis R).borrowTrace = (π_l.projs ++ (.loan :: Q)).borrowTrace
      rw [PathElems.borrowTrace_append, PathElems.borrowTrace_append, returnPath_trace,
        PathElems.borrowTrace_loan, htrace]
  · obtain ⟨next, ht, htypes⟩ := hwrite.cmb_target_typed_outside hbackRoot hloan hr hp
      (hΩa hr).cyclicMutBorrow_child
    exact ⟨π, a, promise₀, promise, currentType₀, currentType, next, ht, rfl, rfl, htypes⟩

include hloan hborrow hcut hlinks hwrite hbackCut hbackRoot in
theorem Env.returnReserved_cmlToCmb (hwf : Env.WellFormed D Δ Γ Ω true)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ) :
    ∀ {π : Path} {Α_c : BC.LftSet} {visible : Bool} {k : LoanId} {a : Option Lifetime}
      {future : BC.Value} {suffix : List BC.Value},
      EnvRead Ω' π (.cyclicMutLoan visible k Α_c a future suffix) →
      ∃ π_b b promise₀ promise currentType₀ currentType value,
        EnvRead Ω' π_b (.cyclicMutBorrow k Α_c b promise₀ promise currentType₀ currentType value) ∧
          HasType D Δ Γ ∅ value future := by
  intro π A visible k a future suffix hr
  obtain ⟨π₀, visible₀, a₁, suffix₀, hs, -, -⟩ :=
    Env.returnReserved_cml_origin hloan hcut hlinks hwrite hr
  obtain ⟨π_b, b, promise₀, promise, currentType₀, currentType, value, hb, htype⟩ := hwf.cmlToCmb_le hcl hs
  obtain ⟨π_b', b', promise'₀, promise', currentType'₀, currentType', value', hb', -, -, htypes⟩ :=
    Env.returnReserved_cmb_target hloan hborrow hcut hlinks hwrite hbackCut hbackRoot hb
      (Env.AnnotationsWf.of_wellFormed hwf.bindingsWf)
  exact ⟨π_b', b', promise'₀, promise', currentType'₀, currentType', value', hb', htypes htype⟩

include hloan hborrow hcut hlinks hwrite hbackCut hbackRoot in
theorem Env.returnReserved_cmbToCml (hwf : Env.WellFormed D Δ Γ Ω true)
    (hcl : BC.Ctx.Le (Env.hctx Γ Ω) Γ) :
    ∀ {π : Path} {Α_c : BC.LftSet} {k : LoanId} {a : Option Lifetime}
      {promise₀ promise currentType₀ currentType : BC.Value} {value : Value},
      EnvRead Ω' π (.cyclicMutBorrow k Α_c a promise₀ promise currentType₀ currentType value) →
      ∃ π_l visible b future suffix,
        EnvRead Ω' π_l (.cyclicMutLoan visible k Α_c b future suffix) ∧ HasType D Δ Γ ∅ value future := by
  intro π A k a promise₀ promise currentType₀ currentType value hr
  obtain ⟨π₀, b, promise'₀, promise', currentType'₀, currentType', value₀, hs, -, -, htypes⟩ :=
    Env.returnReserved_cmb_origin hloan hborrow hcut hlinks hwrite hbackCut hbackRoot hr
      (Env.AnnotationsWf.of_wellFormed hwf.bindingsWf)
  obtain ⟨π_l₀, visible, b_l, future, suffix, hl, htype⟩ := hwf.cmbToCml_le hcl hs
  obtain ⟨π_l₁, visible₁, b_l₁, suffix₁, hl₁⟩ :=
    Env.returnReserved_cml_target hloan hborrow hcut hlinks hwrite hl
  exact ⟨π_l₁, visible₁, b_l₁, future, suffix₁, hl₁, htypes htype⟩

include hloan hborrow hcut hlinks hwrite hbackCut hbackRoot in
theorem Env.returnReserved_reserved_origin {π : Path} {v : Value} {d : ReservedDescriptor}
    (hr : EnvRead Ω' π v) (hv : v.reservedDescriptor = some d)
    (hΩa : Ω.AnnotationsWf D Δ.toBC) :
    ∃ π₀ v₀ d₀, EnvRead Ω π₀ v₀ ∧ v₀.reservedDescriptor = some d₀ ∧
      ReservedDescriptor.RelR (Value.HasTypeTransport D Δ Γ) D Δ Γ d₀ d ∧
      π₀ ≠ π_l ∧ π₀ ≠ π_l ++ (.loan :: P) := by
  rcases hwrite.read_cases hr with ⟨hd, hs⟩ | ⟨Q, hπ, hs⟩ | ⟨Q, hπ, hn, old, hs, hw⟩
  · refine ⟨π, v, d, hs, hv, return_descriptor_refl d, ?_, ?_⟩
    · intro he
      subst π
      exact hd.1 ⟨rfl, List.prefix_rfl⟩
    · intro he
      subst π
      exact hd.1 ⟨rfl, ⟨.loan :: P, rfl⟩⟩
  · obtain ⟨R, hr, htrace⟩ := hs.returnPayload (by intro a w he; subst v; cases hv)
    obtain ⟨Q₀, v₁, d₁, hroot, hd₁, hrel, htrace₀⟩ :=
      Value.reservedRecords_origin hlinks.reservedRecords hr hv
    obtain ⟨v₀, d₀, hs, hd₀, hcutRel⟩ := hcut.clear_reserved_origin hbackCut hborrow hroot hd₁
      (hΩa hloan).cyclicResLoan_child
    have hseqRel : ReservedDescriptor.RelR (Value.HasTypeTransport D Δ Γ) D Δ Γ d₁ d :=
      ReservedDescriptor.RelR.of_rel Value.HasTypeTransport.refl hrel
    refine ⟨π_l ++ (.loan :: Q₀), v₀, d₀, hloan.append (.cyclicResLoan rfl rfl hs), hd₀,
      hcutRel.trans_types hseqRel, ?_, ?_⟩
    · intro he
      have hlen := congrArg (fun q : Path => q.projs.length) he
      change (π_l.projs ++ (.loan :: Q₀)).length = π_l.projs.length at hlen
      simp only [List.length_append, List.length_cons] at hlen
      omega
    · intro he
      have hp := congrArg Path.projs he
      change π_l.projs ++ (.loan :: Q₀) = π_l.projs ++ (.loan :: P) at hp
      have hQ := (List.cons.inj (List.append_cancel_left hp)).2
      subst Q₀
      have he := hroot.det hcut.readback
      rw [he] at hd₁
      cases hd₁
  · have hrOld : Read old Q (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current) := by
      rw [hπ] at hloan
      obtain ⟨mid, hm, hi⟩ := hloan.split
      have he := hm.det hs
      subst mid
      exact hi
    have hrel := hw.reserved_types_transport hbackRoot hrOld hn (hΩa hs)
    rw [hv] at hrel
    obtain ⟨d₀, hd₀, hrel⟩ := return_types_origin hrel
    refine ⟨π, old, d₀, hs, hd₀, hrel, ?_, ?_⟩
    · intro he
      rw [he] at hπ
      have hlen := congrArg (fun q : Path => q.projs.length) hπ
      change π_l.projs.length = (π_l.projs ++ Q).length at hlen
      simp only [List.length_append] at hlen
      cases Q with
      | nil => exact hn rfl
      | cons e Q =>
          simp only [List.length_cons] at hlen
          omega
    · intro he
      rw [he] at hπ
      have hlen := congrArg (fun q : Path => q.projs.length) hπ
      change π_l.projs.length = ((π_l.projs ++ (.loan :: P)) ++ Q).length at hlen
      simp only [List.length_append, List.length_cons] at hlen
      omega

include hloan hborrow hcut hlinks hwrite hbackCut hbackRoot in
theorem Env.returnReserved_reserved_target {π : Path} {v : Value} {d : ReservedDescriptor}
    (hr : EnvRead Ω π v) (hv : v.reservedDescriptor = some d) (hk : d.loan ≠ ℓ)
    (hΩa : Ω.AnnotationsWf D Δ.toBC) :
    ∃ π' v' d', EnvRead Ω' π' v' ∧ v'.reservedDescriptor = some d' ∧
      ReservedDescriptor.RelR (Value.HasTypeTransport D Δ Γ) D Δ Γ d d' := by
  by_cases hp : Path.IsPrefix π_l π
  · have hne : v ≠ .cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current := by
      intro he
      subst v
      cases hv
      exact hk rfl
    obtain ⟨Q, hπ, hi⟩ := hloan.below_cyclicResLoan hr hp hne
    have hn := hborrow.leaf_not_prefix
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      hi (by intro he; subst v; cases hv; exact hk rfl)
    obtain ⟨v₁, d₁, hcutRead, hd₁, hcutRel⟩ := hcut.reserved_target_outside hbackCut hborrow hi hv hn
      (hΩa hloan).cyclicResLoan_child
    obtain ⟨R, v', d', ht, hd', hrel, htrace⟩ :=
      Value.reservedRecords_target hlinks.reservedRecords hcutRead hd₁
    exact ⟨π_l ++ returnPath vis R, v', d', hwrite.read_written.append ht.returnWrap, hd',
      hcutRel.trans_types (ReservedDescriptor.RelR.of_rel Value.HasTypeTransport.refl hrel)⟩
  · obtain ⟨v', d', ht, hd', hrel⟩ := hwrite.reserved_target_outside hbackRoot hloan hr hv hp hΩa
    exact ⟨π, v', d', ht, hd', hrel⟩

include hloan hborrow hcut hlinks hwrite hbackCut hbackRoot in
theorem Env.returnReserved_reserved_absent (hwf : Env.WellFormed D Δ Γ Ω true)
    {π : Path} {v : Value} {d : ReservedDescriptor}
    (hr : EnvRead Ω' π v) (hv : v.reservedDescriptor = some d) : d.loan ≠ ℓ := by
  intro he
  obtain ⟨π₀, v₀, d₀, hr₀, hd₀, hrel, hnl, hnb⟩ :=
    Env.returnReserved_reserved_origin hloan hborrow hcut hlinks hwrite hbackCut hbackRoot hr hv
      (Env.AnnotationsWf.of_wellFormed hwf.bindingsWf)
  have hkey : d₀.loan = ℓ := hrel.loan.trans he
  rcases Value.reservedDescriptor_owner hd₀ with hl | hb
  · rw [hkey] at hl
    exact hnl (hwf.loanUnique hloan hr₀ rfl hl)
  · rw [hkey] at hb
    exact hnb (hwf.borrowUnique (hloan.append (.cyclicResLoan rfl rfl hborrow)) hr₀ rfl hb)

include hloan hborrow hcut hlinks hwrite hbackCut hbackRoot in
theorem Env.returnReserved_reservedPairs (hwf : Env.WellFormed D Δ Γ Ω true)
    (hcl : Env.hctx Γ Ω = Γ) :
    Env.ReservedPairs D Δ Γ Ω' := by
  have hpairs := hwf.reservedPairs_hctx
  simp only [hcl] at hpairs
  apply hpairs.transport_except (consumed := ℓ)
  · intro π v d hr hd
    obtain ⟨π₀, v₀, d₀, hs, hd₀, hrel, hnl, hnb⟩ :=
      Env.returnReserved_reserved_origin hloan hborrow hcut hlinks hwrite hbackCut hbackRoot hr hd
      (Env.AnnotationsWf.of_wellFormed hwf.bindingsWf)
    exact ⟨π₀, v₀, d₀, hs, hd₀, hrel⟩
  · intro π v d hr hd hn
    exact Env.returnReserved_reserved_target hloan hborrow hcut hlinks hwrite hbackCut hbackRoot hr hd hn
      (Env.AnnotationsWf.of_wellFormed hwf.bindingsWf)
  · intro π v d hr hd
    exact Env.returnReserved_reserved_absent hloan hborrow hcut hlinks hwrite hbackCut hbackRoot hwf hr hd

include hloan hcut hlinks hwrite in
private theorem Env.returnReserved_ownedBorrow_origin {π : Path} {v : Value} {k : LoanId}
    (hr : EnvRead Ω' π v) (hid : v.mutBorrowId = some k) :
    ∃ π₀ v₀, EnvRead Ω π₀ v₀ ∧ v₀.mutBorrowId = some k ∧
      π₀.pos = π.pos ∧ π₀.projs.borrowTrace = π.projs.borrowTrace := by
  rcases hwrite.read_cases hr with ⟨hd, hs⟩ | ⟨Q, hπ, hs⟩ | ⟨Q, hπ, hn, old, hs, hw⟩
  · exact ⟨π, v, hs, hid, rfl, rfl⟩
  · obtain ⟨R, hr, htrace⟩ := hs.returnPayload (by intro a w he; subst v; cases hid)
    obtain ⟨Q₀, v₁, hroot, hid₁, htrace₀⟩ := hlinks.ownedBorrow_origin hr hid
    obtain ⟨v₀, hs, hid₀⟩ := hcut.clear_ownedBorrow_origin hroot hid₁
    refine ⟨π_l ++ (.loan :: Q₀), v₀, hloan.append (.cyclicResLoan rfl rfl hs), hid₀, ?_, ?_⟩
    · rw [hπ]
      rfl
    · rw [hπ]
      change (π_l.projs ++ (.loan :: Q₀)).borrowTrace = (π_l.projs ++ Q).borrowTrace
      rw [PathElems.borrowTrace_append, PathElems.borrowTrace_append, PathElems.borrowTrace_loan,
        htrace₀, htrace]
  · exact ⟨π, old, hs, (hw.ownedBorrowId_eq_of_nonempty hn).trans hid, rfl, rfl⟩

include hloan hcut hlinks hwrite in
theorem Env.returnReserved_borrowUnique (hwf : Env.WellFormed D Δ Γ Ω true) :
    ∀ {π π' k v w}, EnvRead Ω' π v → EnvRead Ω' π' w →
      v.mutBorrowId = some k → w.mutBorrowId = some k → π' = π := by
  intro π π' k v w hr hr' hid hid'
  obtain ⟨π₀, v₀, hs, hi, hpos, htrace⟩ :=
    Env.returnReserved_ownedBorrow_origin hloan hcut hlinks hwrite hr hid
  obtain ⟨π₀', v₀', hs', hi', hpos', htrace'⟩ :=
    Env.returnReserved_ownedBorrow_origin hloan hcut hlinks hwrite hr' hid'
  have he := hwf.borrowUnique hs hs' hi hi'
  subst π₀'
  exact EnvRead.ownedBorrow_paths_eq_of_trace hr hr' hid hid'
    (hpos.symm.trans hpos') (htrace'.symm.trans htrace)

include hloan hcut in
private theorem Env.returnReserved_cut_loanUnique (hwf : Env.WellFormed D Δ Γ Ω true) :
    ∀ {Q R v w k}, Read cut Q v → Read cut R w →
      v.loanId = some k → w.loanId = some k → R = Q := by
  intro Q R v w k hq hr hid hid'
  obtain ⟨v₀, hq₀, hi⟩ := hcut.clear_ownedLoan_origin hq hid
  obtain ⟨w₀, hr₀, hi'⟩ := hcut.clear_ownedLoan_origin hr hid'
  have he := hwf.loanUnique (hloan.append (.cyclicResLoan rfl rfl hq₀))
    (hloan.append (.cyclicResLoan rfl rfl hr₀)) hi hi'
  exact (List.cons.inj (List.append_cancel_left (congrArg Path.projs he))).2

include hloan hcut in
theorem Env.returnReserved_cut_sharedLoanUnique (hwf : Env.WellFormed D Δ Γ Ω true) :
    cut.SharedLoanUnique := by
  intro Q R vis₀ vis₁ k a b v w hq hr
  exact Env.returnReserved_cut_loanUnique hloan hcut hwf hq hr rfl rfl

include hwrite in
private theorem Env.returnReserved_loan_cases {π : Path} {v : Value} {k : LoanId}
    (hr : EnvRead Ω' π v) (hid : v.loanId = some k) :
    (∃ old, EnvRead Ω π old ∧ old.loanId = some k ∧ ¬ Path.IsPrefix π_l π) ∨
      ∃ Q, π = π_l ++ returnPath vis Q ∧ Read returned Q v := by
  rcases hwrite.read_cases hr with ⟨hd, hs⟩ | ⟨Q, hπ, hs⟩ | ⟨Q, hπ, hn, old, hs, hw⟩
  · exact .inl ⟨v, hs, hid, hd.1⟩
  · obtain ⟨R, hQ, hr⟩ := hs.returnPayload_path (by intro a w he; subst v; cases hid)
    exact .inr ⟨R, hπ.trans (congrArg (fun S => π_l ++ S) hQ), hr⟩
  · refine .inl ⟨old, hs, (hw.ownedLoanId_eq_of_nonempty hn).trans hid, ?_⟩
    intro hpre
    obtain ⟨R, hR⟩ := hpre.2
    have hlenQ := congrArg (fun q : Path => q.projs.length) hπ
    have hlenR := congrArg List.length hR
    change π_l.projs.length = (π.projs ++ Q).length at hlenQ
    simp only [List.length_append] at hlenQ hlenR
    exact hn (List.length_eq_zero_iff.mp (by omega))

include hloan hcut hlinks hwrite in
theorem Env.returnReserved_loanUnique (hwf : Env.WellFormed D Δ Γ Ω true)
    (hshared : returned.SharedLoanUnique) :
    ∀ {π π' k v w}, EnvRead Ω' π v → EnvRead Ω' π' w →
      v.loanId = some k → w.loanId = some k → π' = π := by
  have hsourceUnique : ∀ {Q R v w k}, Read cut Q v → Read cut R w →
      v.loanId = some k → w.loanId = some k → R = Q :=
    Env.returnReserved_cut_loanUnique hloan hcut hwf
  have hsourceMem : ∀ {Q v k}, Read cut Q v → v.loanId = some k → k ∈ Ω.loanSet := by
    intro Q v k hr hid
    obtain ⟨old, hs, hi⟩ := hcut.clear_ownedLoan_origin hr hid
    exact (hloan.append (.cyclicResLoan rfl rfl hs)).loanSet_subset (Value.loanId_mem_loanSet hi)
  intro π π' k v w hr hr' hid hid'
  rcases Env.returnReserved_loan_cases hwrite hr hid with ⟨old, hs, hi, hn⟩ | ⟨Q, rfl, hq⟩
  · rcases Env.returnReserved_loan_cases hwrite hr' hid' with ⟨old', hs', hi', hn'⟩ | ⟨R, rfl, hR⟩
    · exact hwf.loanUnique hs hs' hi hi'
    · rcases hlinks.ownedLoan_origin hR hid' with ⟨R₀, v₀, hr₀, hi₀⟩ | hfresh
      · obtain ⟨before, hb, hbId⟩ := hcut.clear_ownedLoan_origin hr₀ hi₀
        have he := hwf.loanUnique hs (hloan.append (.cyclicResLoan rfl rfl hb)) hi hbId
        change π_l ++ (.loan :: R₀) = π at he
        have hp : Path.IsPrefix π_l (π_l ++ (.loan :: R₀)) := ⟨rfl, ⟨_, rfl⟩⟩
        rw [he] at hp
        exact (hn hp).elim
      · exact (hfresh (hs.loanSet_subset (Value.loanId_mem_loanSet hi))).elim
  · rcases Env.returnReserved_loan_cases hwrite hr' hid' with ⟨old', hs', hi', hn'⟩ | ⟨R, rfl, hR⟩
    · rcases hlinks.ownedLoan_origin hq hid with ⟨Q₀, v₀, hq₀, hi₀⟩ | hfresh
      · obtain ⟨before, hb, hbId⟩ := hcut.clear_ownedLoan_origin hq₀ hi₀
        have he := hwf.loanUnique hs' (hloan.append (.cyclicResLoan rfl rfl hb)) hi' hbId
        change π_l ++ (.loan :: Q₀) = π' at he
        have hp : Path.IsPrefix π_l (π_l ++ (.loan :: Q₀)) := ⟨rfl, ⟨_, rfl⟩⟩
        rw [he] at hp
        exact (hn' hp).elim
      · exact (hfresh (hs'.loanSet_subset (Value.loanId_mem_loanSet hi'))).elim
    · have he := hlinks.ownedLoan_unique @hsourceUnique @hsourceMem hshared hq hR hid hid'
      subst R
      rfl

include hloan hborrow hcut hlinks hwrite hbackCut hbackRoot in
/-- The pinned analogue of `Env.returnReserved_cmb_target`, with the promised view. -/
theorem Env.returnReserved_pmb_target
    {π : Path} {k : LoanId} {a₀ : Lifetime} {β_c : Option Lifetime}
    {promise₀ promise τ_c : BC.Value} {value : Value}
    (hr : EnvRead Ω π (.pinnedMutBorrow k a₀ β_c promise₀ promise τ_c value))
    (hΩa : Ω.AnnotationsWf D Δ.toBC) :
    ∃ π' β'_c promise' τ'_c value',
      EnvRead Ω' π' (.pinnedMutBorrow k a₀ β'_c promise₀ promise' τ'_c value') ∧
      BC.Subtype D Δ.toBC Γ ∅ promise' promise ∧
      BC.Subtype D Δ.toBC Γ ∅ value'.toBC value.toBC := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := hloan.below_cyclicResLoan hr hp (by intro he; cases he)
    have hn := hborrow.leaf_not_prefix
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      hi (by intro he; cases he)
    have hcw : value.AnnotationsWf D Δ.toBC := by
      have h := (hΩa hloan).cyclicResLoan_child.read hi
      simp only [Value.AnnotationsWf] at h
      exact h.2.2
    obtain ⟨cutCurrent, hcutRead, hsub₀⟩ := hcut.pmb_target_outside hbackCut hborrow hi hn hcw
    obtain ⟨R, β'_c, promise', τ'_c, value', htarget, -, hpp, hc⟩ :=
      hlinks.pinnedMutBorrowTargets.readC hcutRead
    exact ⟨π_l ++ returnPath vis R, β'_c, promise', τ'_c, value',
      hwrite.read_written.append htarget.returnWrap, hpp, .transRule hc hsub₀⟩
  · obtain ⟨next, ht, hs⟩ := hwrite.pmb_target_outside hbackRoot hloan hr hp hΩa
    exact ⟨π, β_c, promise, τ_c, next, ht, .refl rfl, hs⟩

include hloan hborrow hcut hlinks hwrite hbackCut hbackRoot in
/-- Returning a reserved borrow keeps `pinned_links`, given the unicity of borrows afterwards. -/
theorem Env.returnReserved_pinnedLinksAt (hwf : Env.WellFormed D Δ Γ Ω true)
    (huniq : ∀ {π π' : Path} {ℓ : LoanId} {v v' : Value},
      EnvRead Ω' π v → EnvRead Ω' π' v' →
      v.mutBorrowId = some ℓ → v'.mutBorrowId = some ℓ → π' = π)
    (hpin : Env.PinnedLinksAt D Δ Γ Ω) : Env.PinnedLinksAt D Δ Γ Ω' := by
  have hback : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Value}
      {v_c : Value},
      EnvRead Ω' π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) →
      ∃ (π₀ : Path) (β₀ : Lifetime) (β'_c : Option Lifetime) (σ_p σ_c : BC.Value) (w_c : Value),
        EnvRead Ω π₀ (.pinnedMutBorrow ℓ β₀ β'_c τ_p_0 σ_p σ_c w_c) :=
    fun hr => Env.returnReserved_pinnedMutBorrow_origin hloan hcut hlinks hwrite hr
  have hloanT : ∀ {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {τ_p_0 τ_p τ_c : BC.Value}
      {v_c : Value} {π_m : Path} {vis : Bool} {α_m : Lifetime} {τ_f : BC.Value}
      {τs : List BC.Value},
      EnvRead Ω' π (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c v_c) →
      EnvRead Ω π_m (.mutLoan vis ℓ α₀ α_m τ_f τs) →
      ∃ (π'' : Path) (vis' : Bool) (α_l' : Lifetime) (τs' : List BC.Value),
        EnvRead Ω' π'' (.mutLoan vis' ℓ α₀ α_l' τ_f τs') :=
    fun _ hml => Env.returnReserved_mutLoan_target hloan hborrow hcut hlinks hwrite hml
  exact hpin.transport
    (Env.pinnedOrigin_of_target hback
      (fun hr => Env.returnReserved_pmb_target hloan hborrow hcut hlinks hwrite hbackCut hbackRoot
        hr (Env.AnnotationsWf.of_wellFormed hwf.bindingsWf)) huniq)
    hloanT

end Return

end BorrowCheck.LLBCA

end
