module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cyclic.ReservedReturn
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedResolve
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.ReturnReservedPairs
public import BorrowCheck.LLBCA.Proofs.WriteWeakWellFormed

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
    (hw : Write source P (.deadMutBorrow none p₀ p c₀ c ηr₁) cut)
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
    (hw : Write source P (.deadMutBorrow none p₀ p c₀ c ηr₂) cut)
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
    (hw : Write source P (.deadMutBorrow none f₀ f p (latestFuture p ts) ηr₃) cut)
    (hr : Read source Q (.mutBorrow k a₀ a promise₀ promise current)) :
    ∃ next, Read cut Q (.mutBorrow k a₀ a promise₀ promise next) := by
  apply hw.mutBorrow_target_outside hr
  exact hb.leaf_not_prefix (by
    intro e
    cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hr (by intro he; cases he)

private theorem Write.clear_mutLoan_target {source cut : Value} {P Q : PathElems}
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f p : BC.Value} {ts : List BC.Value}
    {vis : Bool} {k : LoanId} {a₀ a : Lifetime} {future : BC.Value} {suffix : List BC.Value}
    (hb : Read source P (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts))
    (hw : Write source P (.deadMutBorrow none f₀ f p (latestFuture p ts) ηr₄) cut)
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
    (hw : Write source P (.deadMutBorrow none p₀ p c₀ c ηr₅) cut)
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
    (hw : Write source P (.deadMutBorrow none f₀ f p (latestFuture p ts) ηr₆) cut)
    (hr : Read source Q (.cyclicMutLoan vis k Α_m a future suffix)) :
    Read cut Q (.cyclicMutLoan vis k Α_m a future suffix) := by
  have hnp := hb.leaf_not_prefix (by
    intro e
    cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hr (by intro he; cases he)
  have hnq := hr.leaf_not_prefix (by
    intro e
    cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hb (by intro he; cases he)
  exact (hw.read_disjoint_value ⟨hnp, hnq⟩).mpr hr

private theorem Write.clear_cmb_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source cut old : Value} {P Q : PathElems} {p₀ p c₀ c : BC.Value}
    {k : LoanId} {a : Option Lifetime} {promise₀ promise currentType₀ currentType : BC.Value} {current : Value}
    (hback : BC.Subtype D Δ.toBC Γ ∅ (.deadMutBorrow none p₀ p c₀ c ηr₇ : Value).toBC old.toBC)
    (hold : Read source P old) (hw : Write source P (.deadMutBorrow none p₀ p c₀ c ηr₇) cut)
    (hr : Read cut Q (.cyclicMutBorrow k Α_m a promise₀ promise currentType₀ currentType current))
    (hsw : source.AnnotationsWf D Δ.toBC)
    (hgrow : Value.HiddenGrows old (.deadMutBorrow none p₀ p c₀ c ηr₇)) :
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
    exact ⟨before, hs, fun ht => HasType.ofSubtypeBack_at hsub
      (Value.HiddenGrows.le (Write.hiddenGrows hinner hrOld hgrow)) ht⟩

private theorem Write.cmb_target_outside {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source target old new : Value} {P Q : PathElems}
    {k : LoanId} {a : Option Lifetime} {promise₀ promise currentType₀ currentType : BC.Value} {current : Value}
    (hback : BC.Subtype D Δ.toBC Γ ∅ new.toBC old.toBC)
    (hold : Read source P old) (hw : Write source P new target)
    (hr : Read source Q (.cyclicMutBorrow k Α_m a promise₀ promise currentType₀ currentType current)) (hn : ¬ P <+: Q)
    (hcw : current.AnnotationsWf D Δ.toBC) (hgrow : Value.HiddenGrows old new) :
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
    exact ⟨nextCurrent, houter.readback, fun ht => HasType.ofSubtypeBack_at hsub
      (Value.HiddenGrows.le (Write.hiddenGrows hinner hrOld hgrow)) ht⟩
  · exact ⟨current, (hw.read_disjoint_value ⟨hn, hpre⟩).mpr hr, fun ht => ht⟩

private theorem EnvWrite.cmb_target_typed_outside {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {p q : Path} {old new : Value}
    {k : LoanId} {a : Option Lifetime} {promise₀ promise currentType₀ currentType : BC.Value} {current : Value}
    (hback : BC.Subtype D Δ.toBC Γ ∅ new.toBC old.toBC)
    (hold : EnvRead Ω p old) (hw : EnvWrite Ω p new Ω')
    (hr : EnvRead Ω q (.cyclicMutBorrow k Α_m a promise₀ promise currentType₀ currentType current))
    (hn : ¬ Path.IsPrefix p q) (hcw : current.AnnotationsWf D Δ.toBC)
    (hgrow : Value.HiddenGrows old new) :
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
    exact ⟨nextCurrent, houter.read_written, fun ht => HasType.ofSubtypeBack_at hsub
      (Value.HiddenGrows.le (Write.hiddenGrows hinner hrOld hgrow)) ht⟩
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
    ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d d :=
  ReservedDescriptor.RelR.refl Value.CompatTransport.refl d

private theorem return_types_origin {D Δ Γ} {a : Option ReservedDescriptor} {b : ReservedDescriptor}
    (h : Option.Rel (ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ) a (some b)) :
    ∃ d, a = some d ∧ ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d b := by
  cases h with
  | some h => exact ⟨_, rfl, h⟩

private theorem return_types_target {D Δ Γ} {a : ReservedDescriptor} {b : Option ReservedDescriptor}
    (h : Option.Rel (ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ) (some a) b) :
    ∃ d, b = some d ∧ ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ a d := by
  cases h with
  | some h => exact ⟨_, rfl, h⟩

private theorem Write.clear_reserved_origin {D Δ source cut old P Q p c v} {Γ : LftCtx}
    {d : ReservedDescriptor}
    (hback : BC.Subtype D Δ.toBC Γ ∅ (.deadMutBorrow none p₀ p c₀ c ηr₉ : Value).toBC old.toBC)
    (hold : Read source P old) (hw : Write source P (.deadMutBorrow none p₀ p c₀ c ηr₉) cut)
    (hr : Read cut Q v) (hv : v.reservedDescriptor = some d)
    (hsa : source.AnnotationsWf D Δ.toBC) (hD : D.WellFormed)
    (hsw : source.WeakWellFormed D Δ) :
    ∃ v₀ d₀, Read source Q v₀ ∧ v₀.reservedDescriptor = some d₀ ∧
      ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d₀ d := by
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
    have hrel := hw.reserved_types_transport hback hrOld hn (hsa.read hs) hD (hsw.read hs)
    rw [hv] at hrel
    obtain ⟨d₀, hd₀, hrel⟩ := return_types_origin hrel
    exact ⟨root, d₀, hs, hd₀, hrel⟩

private theorem Write.reserved_target_outside {D Δ source target old new P Q v} {Γ : LftCtx}
    {d : ReservedDescriptor}
    (hback : BC.Subtype D Δ.toBC Γ ∅ new.toBC old.toBC)
    (hold : Read source P old) (hw : Write source P new target)
    (hr : Read source Q v) (hv : v.reservedDescriptor = some d) (hn : ¬ P <+: Q)
    (hsa : source.AnnotationsWf D Δ.toBC) (hD : D.WellFormed)
    (hsw : source.WeakWellFormed D Δ) :
    ∃ v' d', Read target Q v' ∧ v'.reservedDescriptor = some d' ∧
      ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d d' := by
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
    have hrel := hwrite.reserved_types_transport hback hrOld hne (hsa.read hr) hD (hsw.read hr)
    rw [hv] at hrel
    obtain ⟨d', hd', hrel⟩ := return_types_target hrel
    exact ⟨next, d', houter.readback, hd', hrel⟩
  · exact ⟨v, d, (hw.read_disjoint_value ⟨hn, hpre⟩).mpr hr, hv, return_descriptor_refl d⟩

private theorem Write.clear_ownedBorrow_origin {source cut : Value} {P Q : PathElems}
    {p₀ p c₀ c : BC.Value} {v : Value} {k : LoanId}
    (hw : Write source P (.deadMutBorrow none p₀ p c₀ c ηr₁₁) cut) (hr : Read cut Q v)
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
    (hw : Write source P (.deadMutBorrow none p₀ p c₀ c ηr₁₂) cut) (hr : Read cut Q v)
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

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
  {Ω Ω' : Env} {π_l : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
  {β_b β'_l : Option Lifetime} {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value}
  {current cut returned : Value} {P : PathElems}
  (hloan : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
  (hborrow : Read current P (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
  (hcut : Write current P (.deadMutBorrow none f_b_0 f_b p (latestFuture p ts_b) []) cut)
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
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular promise' promise := by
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
    exact ⟨π, a, promise, next, ht, rfl, rfl, BC.ExtSubtype.refl_ext _⟩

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
theorem Env.returnReserved_mlToMb (hwf : Env.WellFormed D Δ Γ Ω true) :
    ∀ {π : Path} {visible : Bool} {k : LoanId} {a₀ a : Lifetime}
      {future : BC.Value} {suffix : List BC.Value},
      EnvRead Ω' π (.mutLoan visible k a₀ a future suffix) →
      ∃ π_b b₀ b promise₀ promise value,
        EnvRead Ω' π_b (.mutBorrow k b₀ b promise₀ promise value) ∧
        relatedMutb D Δ Γ a₀ b₀ future promise := by
  intro π visible k a₀ a future suffix hr
  obtain ⟨π₀, visible₀, a₁, suffix₀, hs, hpos, hbranch⟩ :=
    Env.returnReserved_mutLoan_origin hloan hcut hlinks hwrite hr
  obtain ⟨π_b, b₀, b, promise₀, promise, value, hb, hfix, htype⟩ := hwf.mlToMb hs
  obtain ⟨π_b', b', promise', value', hb', hpos', htrace, hbelow⟩ :=
    Env.returnReserved_mutBorrow_target hloan hborrow hcut hlinks hwrite hb
  exact ⟨π_b', b₀, b', promise₀, promise', value', hb', hfix, BC.ExtSubtype.trans_ext hbelow htype⟩

include hloan hborrow hcut hlinks hwrite in
theorem Env.returnReserved_mbToMl (hwf : Env.WellFormed D Δ Γ Ω true) :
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
  obtain ⟨π_l₀, visible, b₀, b_l, future, suffix, hl, hfix, htype⟩ := hwf.mbToMl hs
  obtain ⟨π_l₁, visible₁, b_l₁, suffix₁, hl₁⟩ :=
    Env.returnReserved_mutLoan_target hloan hborrow hcut hlinks hwrite hl
  exact ⟨π_l₁, visible₁, b₀, b_l₁, future, suffix₁, hl₁, hfix, BC.ExtSubtype.trans_ext hbelow htype⟩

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
    (Value.deadMutBorrow none f_b_0 f_b p (latestFuture p ts_b) []).toBC
    (Value.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b).toBC)
  (hbackRoot : BC.Subtype D Δ.toBC Γ ∅
    (if vis then Value.fakeMutLoan β'_l returned else returned).toBC
    (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).toBC)
  (hgrowRoot : Value.HiddenGrows current returned)

/-- The write at the loan keeps the hidden lifetimes when the returned value keeps those of the
    loan's retained current. -/
private theorem return_root_hiddenGrows {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β_l : Lifetime} {β'_l : Option Lifetime} {f_l : BC.Value} {ts_l : List BC.Value}
    {current returned : Value} (h : Value.HiddenGrows current returned) :
    Value.HiddenGrows (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current)
      (if vis then .fakeMutLoan β'_l returned else returned) := by
  cases vis with
  | false =>
      exact Value.HiddenGrows.wrap (by simp only [Value.hiddenAdt])
        (by simp only [Bool.false_eq_true, if_false]) (by simp only [Value.retained])
        (by simp only [Bool.false_eq_true, if_false]) h
  | true =>
      exact Value.HiddenGrows.wrap (by simp only [Value.hiddenAdt])
        (by simp only [if_true, Value.hiddenAdt]) (by simp only [Value.retained])
        (by simp only [if_true, Value.retained]) h

include hloan hborrow hcut hbackCut in
/-- The cut of a reserved return (the loan's retained value with the returned borrow replaced
    by a dead mutable borrow) is weakly well formed. -/
private theorem returnReserved_cut_weak (hwf : Env.WellFormed D Δ Γ Ω true) :
    cut.WeakWellFormed D Δ := by
  have hD := hwf.declsWf
  have hcurW : current.WeakWellFormed D Δ :=
    (Env.wellFormed_read_at hwf.bindingsWf hloan hD).2.2.2.1.weak hD
  have hbW := hcurW.read hborrow
  simp only [Value.WeakWellFormed] at hbW
  obtain ⟨hfp, hwf_f, hff₀, hwf_f₀, hwf_p, hts⟩ := hbW
  have hlat : BC.Compat D p (latestFuture p ts_b) ∧ (latestFuture p ts_b).WellFormed D Δ.toBC := by
    rcases List.mem_cons.mp (latestFuture_mem p ts_b) with heq | hmem
    · rw [heq]
      exact ⟨.refl rfl, hwf_p⟩
    · exact ⟨(hts _ hmem).2, (hts _ hmem).1⟩
  have hnW : (Value.deadMutBorrow none f_b_0 f_b p (latestFuture p ts_b) []).WeakWellFormed D Δ :=
    ⟨hfp.trans hlat.1, hwf_f, hlat.2, hff₀, hwf_f₀, hlat.1, hwf_p⟩
  have holdW := (hcurW.read hborrow).toBCWF
  have hc : BC.Compat D (Value.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b).toBC
      (Value.deadMutBorrow none f_b_0 f_b p (latestFuture p ts_b) []).toBC :=
    (BC.Subtype.toCompat_target hD hbackCut holdW).symm
  exact hcut.weakWellFormed hD hcurW hnW hborrow hc

include hloan hborrow hcut hlinks hwrite hbackCut hbackRoot hgrowRoot in
theorem Env.returnReserved_cmb_origin
    {π : Path} {Α_m : BC.LftSet} {k : LoanId} {a : Option Lifetime}
    {promise₀ promise currentType₀ currentType : BC.Value} {value : Value}
    (hr : EnvRead Ω' π (.cyclicMutBorrow k Α_m a promise₀ promise currentType₀ currentType value))
    (hΩa : Ω.AnnotationsWf D Δ.toBC) (hcutW : cut.WeakWellFormed D Δ) :
    ∃ π₀ b promise'₀ promise' currentType'₀ currentType' value₀,
      EnvRead Ω π₀ (.cyclicMutBorrow k Α_m b promise'₀ promise' currentType'₀ currentType' value₀) ∧
      π₀.pos = π.pos ∧ π₀.projs.borrowTrace = π.projs.borrowTrace ∧
      (Value.HasTypeTransport D Δ Γ value₀ value ∨
        ∃ mid, mid.WeakWellFormed D Δ ∧ Value.HasTypeTransport D Δ Γ value₀ mid ∧
          Value.ContentRel D Δ mid value) := by
  rcases hwrite.read_cases hr with ⟨hd, hs⟩ | ⟨Q, hπ, hs⟩ | ⟨Q, hπ, hn, old, hs, hw⟩
  · exact ⟨π, a, promise₀, promise, currentType₀, currentType, value, hs, rfl, rfl,
      .inl fun ht => ht⟩
  · obtain ⟨R, hr, htrace⟩ := hs.returnPayload (by intro α w he; cases he)
    obtain ⟨Q₀, b, promise'₀, promise', currentType'₀, currentType', value₁, hroot, hrel, htrace₀⟩ :=
      hlinks.cyclicLinks.borrowOrigin hr
    obtain ⟨before, hs, htypes⟩ :=
      hcut.clear_cmb_origin hbackCut hborrow hroot (hΩa hloan).cyclicResLoan_child
        (.of_noHidden (by simp only [Value.hiddenAdt]) (by simp only [Value.retained]))
    refine ⟨π_l ++ (.loan :: Q₀), b, promise'₀, promise', currentType'₀, currentType', before,
      hloan.append (.cyclicResLoan rfl rfl hs), ?_, ?_, ?_⟩
    · rw [hπ]
      rfl
    · rw [hπ]
      change (π_l.projs ++ (.loan :: Q₀)).borrowTrace = (π_l.projs ++ Q).borrowTrace
      rw [PathElems.borrowTrace_append, PathElems.borrowTrace_append, PathElems.borrowTrace_loan,
        htrace₀, htrace]
    · have hmW := hcutW.read hroot
      simp only [Value.WeakWellFormed] at hmW
      exact .inr ⟨value₁, hmW.2.2.1, htypes, hrel⟩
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
      .inl fun ht => HasType.ofSubtypeBack_at hsub
        (Value.HiddenGrows.le (Write.hiddenGrows hinner hrOld
          (return_root_hiddenGrows hgrowRoot))) ht⟩

include hloan hborrow hcut hlinks hwrite hbackCut hbackRoot hgrowRoot in
theorem Env.returnReserved_cmb_target
    {π : Path} {Α_m : BC.LftSet} {k : LoanId} {a : Option Lifetime}
    {promise₀ promise currentType₀ currentType : BC.Value} {value : Value}
    (hr : EnvRead Ω π (.cyclicMutBorrow k Α_m a promise₀ promise currentType₀ currentType value))
    (hΩa : Ω.AnnotationsWf D Δ.toBC) (hcutW : cut.WeakWellFormed D Δ) :
    ∃ π' b promise'₀ promise' currentType'₀ currentType' value',
      EnvRead Ω' π' (.cyclicMutBorrow k Α_m b promise'₀ promise' currentType'₀ currentType' value') ∧
      π'.pos = π.pos ∧ π'.projs.borrowTrace = π.projs.borrowTrace ∧
      (Value.HasTypeTransport D Δ Γ value value' ∨
        ∃ mid, mid.WeakWellFormed D Δ ∧ Value.HasTypeTransport D Δ Γ value mid ∧
          Value.ContentRel D Δ mid value') := by
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hi⟩ := hloan.below_cyclicResLoan hr hp (by intro he; cases he)
    have hn := hborrow.leaf_not_prefix
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      hi (by intro he; cases he)
    obtain ⟨cutCurrent, hcutRead, htypes⟩ := hcut.cmb_target_outside hbackCut hborrow hi hn
      ((hΩa hloan).cyclicResLoan_child.read hi).cyclicMutBorrow_child
      (.of_noHidden (by simp only [Value.hiddenAdt]) (by simp only [Value.retained]))
    obtain ⟨R, b, promise'₀, promise', currentType'₀, currentType', value₁, htarget, hrel, htrace⟩ :=
      hlinks.cyclicLinks.borrowTarget hcutRead
    refine ⟨π_l ++ returnPath vis R, b, promise'₀, promise', currentType'₀, currentType', value₁,
      hwrite.read_written.append htarget.returnWrap, ?_, ?_, ?_⟩
    · rw [hπ]
      rfl
    · rw [hπ]
      change (π_l.projs ++ returnPath vis R).borrowTrace = (π_l.projs ++ (.loan :: Q)).borrowTrace
      rw [PathElems.borrowTrace_append, PathElems.borrowTrace_append, returnPath_trace,
        PathElems.borrowTrace_loan, htrace]
    · have hmW := hcutW.read hcutRead
      simp only [Value.WeakWellFormed] at hmW
      exact .inr ⟨cutCurrent, hmW.2.2.1, htypes, hrel⟩
  · obtain ⟨next, ht, htypes⟩ := hwrite.cmb_target_typed_outside hbackRoot hloan hr hp
      (hΩa hr).cyclicMutBorrow_child (return_root_hiddenGrows hgrowRoot)
    exact ⟨π, a, promise₀, promise, currentType₀, currentType, next, ht, rfl, rfl, .inl htypes⟩

/-- The current types of a cyclic mutable borrow before and after a reserved return are
    compatible: its retained value is either transported by typing, or transported by typing to
    an intermediate value (the retained value of the cut) and then subtyped (content subtyping
    steps of the returned sequence, Subtype-CyclicMutableBorrow). -/
private theorem returnReserved_cmb_compat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α Α' : BC.LftSet} {ℓ ℓ' : LoanId} {Α_c Α'_c : BC.LftSet} {β β' : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c τ'_p_0 τ'_p τ'_c_0 τ'_c : BC.Value} {value value' : Value}
    (hD : D.WellFormed)
    (hwb : (Value.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c value).WellFormed D Δ Γ Α true)
    (hwb' : (Value.cyclicMutBorrow ℓ' Α'_c β' τ'_p_0 τ'_p τ'_c_0 τ'_c value').WellFormed
      D Δ Γ Α' true)
    (htypes : Value.HasTypeTransport D Δ Γ value value' ∨
      ∃ mid, mid.WeakWellFormed D Δ ∧ Value.HasTypeTransport D Δ Γ value mid ∧
        Value.ContentRel D Δ mid value') :
    BC.Compat D τ_c τ'_c := by
  rcases htypes with htypes | ⟨mid, hmW, htypes, hrel⟩
  · exact Value.cyclicMutBorrow_compat_of_hasType hD hwb' (htypes hwb.2.2.1)
  · have hmτ : BC.Compat D mid.toBC τ_c := (htypes hwb.2.2.1).wf_compat hD hmW.toBCWF
    have hcc : BC.Compat D mid.toBC value'.toBC := (hrel.weak_compat hD hmW).2
    have h' : BC.Compat D value'.toBC τ'_c :=
      Value.cyclicMutBorrow_compat_of_hasType hD hwb' (HasType.refl (Γ := Γ) (Α := ∅) value')
    exact hmτ.symm.trans (hcc.trans h')

include hloan hborrow hcut hlinks hwrite hbackCut hbackRoot hgrowRoot in
theorem Env.returnReserved_cmlToCmb (hwf : Env.WellFormed D Δ Γ Ω true)
    (hbindings' : ∀ q ∈ Ω'.bindings, q.2.WellFormed D Δ Γ ∅ true) :
    ∀ {π : Path} {Α_c : BC.LftSet} {visible : Bool} {k : LoanId} {a : Option Lifetime}
      {future : BC.Value} {suffix : List BC.Value},
      EnvRead Ω' π (.cyclicMutLoan visible k Α_c a future suffix) →
      ∃ π_b b promise₀ promise currentType₀ currentType value,
        EnvRead Ω' π_b (.cyclicMutBorrow k Α_c b promise₀ promise currentType₀ currentType value) ∧
          BC.Compat D currentType future := by
  intro π A visible k a future suffix hr
  have hD := hwf.declsWf
  obtain ⟨π₀, visible₀, a₁, suffix₀, hs, -, -⟩ :=
    Env.returnReserved_cml_origin hloan hcut hlinks hwrite hr
  obtain ⟨π_b, b, promise₀, promise, currentType₀, currentType, value, hb, htype⟩ := hwf.cmlToCmb hs
  obtain ⟨π_b', b', promise'₀, promise', currentType'₀, currentType', value', hb', -, -, htypes⟩ :=
    Env.returnReserved_cmb_target hloan hborrow hcut hlinks hwrite hbackCut hbackRoot hgrowRoot hb
      (Env.AnnotationsWf.of_wellFormed hwf.bindingsWf)
      (returnReserved_cut_weak hloan hborrow hcut hbackCut hwf)
  have hcur := returnReserved_cmb_compat hD (Env.wellFormed_read_at hwf.bindingsWf hb)
    (Env.wellFormed_read_at hbindings' hb') htypes
  exact ⟨π_b', b', promise'₀, promise', currentType'₀, currentType', value', hb',
    hcur.symm.trans htype⟩

include hloan hborrow hcut hlinks hwrite hbackCut hbackRoot hgrowRoot in
theorem Env.returnReserved_cmbToCml (hwf : Env.WellFormed D Δ Γ Ω true)
    (hbindings' : ∀ q ∈ Ω'.bindings, q.2.WellFormed D Δ Γ ∅ true) :
    ∀ {π : Path} {Α_c : BC.LftSet} {k : LoanId} {a : Option Lifetime}
      {promise₀ promise currentType₀ currentType : BC.Value} {value : Value},
      EnvRead Ω' π (.cyclicMutBorrow k Α_c a promise₀ promise currentType₀ currentType value) →
      ∃ π_l visible b future suffix,
        EnvRead Ω' π_l (.cyclicMutLoan visible k Α_c b future suffix) ∧
          BC.Compat D currentType future := by
  intro π A k a promise₀ promise currentType₀ currentType value hr
  have hD := hwf.declsWf
  obtain ⟨π₀, b, promise'₀, promise', currentType'₀, currentType', value₀, hs, -, -, htypes⟩ :=
    Env.returnReserved_cmb_origin hloan hborrow hcut hlinks hwrite hbackCut hbackRoot hgrowRoot hr
      (Env.AnnotationsWf.of_wellFormed hwf.bindingsWf)
      (returnReserved_cut_weak hloan hborrow hcut hbackCut hwf)
  obtain ⟨π_l₀, visible, b_l, future, suffix, hl, htype⟩ := hwf.cmbToCml hs
  obtain ⟨π_l₁, visible₁, b_l₁, suffix₁, hl₁⟩ :=
    Env.returnReserved_cml_target hloan hborrow hcut hlinks hwrite hl
  have hcur := returnReserved_cmb_compat hD (Env.wellFormed_read_at hwf.bindingsWf hs)
    (Env.wellFormed_read_at hbindings' hr) htypes
  exact ⟨π_l₁, visible₁, b_l₁, future, suffix₁, hl₁, hcur.symm.trans htype⟩

include hloan hborrow hcut hlinks hwrite hbackCut hbackRoot in
theorem Env.returnReserved_reserved_origin {π : Path} {v : Value} {d : ReservedDescriptor}
    (hr : EnvRead Ω' π v) (hv : v.reservedDescriptor = some d)
    (hΩa : Ω.AnnotationsWf D Δ.toBC) (hcutW : cut.WeakWellFormed D Δ) (hD : D.WellFormed)
    (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) :
    ∃ π₀ v₀ d₀, EnvRead Ω π₀ v₀ ∧ v₀.reservedDescriptor = some d₀ ∧
      ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d₀ d ∧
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
      (hΩa hloan).cyclicResLoan_child hD (EnvRead.weakWellFormed_of_bindings hΩw hloan).1
    have hseqRel : ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d₁ d :=
      ReservedDescriptor.RelR.of_steps_weak hD
        (fun hc => (hcutW.read hroot).reservedCurrent hd₁ hc) hrel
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
    have hrel := hw.reserved_types_transport hbackRoot hrOld hn
      (hΩa hs) hD (EnvRead.weakWellFormed_of_bindings hΩw hs)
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
    (hΩa : Ω.AnnotationsWf D Δ.toBC) (hcutW : cut.WeakWellFormed D Δ) (hD : D.WellFormed)
    (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) :
    ∃ π' v' d', EnvRead Ω' π' v' ∧ v'.reservedDescriptor = some d' ∧
      ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d d' := by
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
      (hΩa hloan).cyclicResLoan_child hD (EnvRead.weakWellFormed_of_bindings hΩw hloan).1
    obtain ⟨R, v', d', ht, hd', hrel, htrace⟩ :=
      Value.reservedRecords_target hlinks.reservedRecords hcutRead hd₁
    exact ⟨π_l ++ returnPath vis R, v', d', hwrite.read_written.append ht.returnWrap, hd',
      hcutRel.trans_types (ReservedDescriptor.RelR.of_steps_weak hD
        (fun hc => (hcutW.read hcutRead).reservedCurrent hd₁ hc) hrel)⟩
  · obtain ⟨v', d', ht, hd', hrel⟩ := hwrite.reserved_target_outside hbackRoot hloan hr hv hp hΩa hD hΩw
    exact ⟨π, v', d', ht, hd', hrel⟩

include hloan hborrow hcut hlinks hwrite hbackCut hbackRoot in
theorem Env.returnReserved_reserved_absent (hwf : Env.WellFormed D Δ Γ Ω true)
    {π : Path} {v : Value} {d : ReservedDescriptor}
    (hr : EnvRead Ω' π v) (hv : v.reservedDescriptor = some d) : d.loan ≠ ℓ := by
  intro he
  obtain ⟨π₀, v₀, d₀, hr₀, hd₀, hrel, hnl, hnb⟩ :=
    Env.returnReserved_reserved_origin hloan hborrow hcut hlinks hwrite hbackCut hbackRoot hr hv
      (Env.AnnotationsWf.of_wellFormed hwf.bindingsWf)
      (returnReserved_cut_weak hloan hborrow hcut hbackCut hwf) hwf.declsWf
      (fun q hq => (hwf.bindingsWf q hq).weak hwf.declsWf)
  have hkey : d₀.loan = ℓ := hrel.loan.trans he
  rcases Value.reservedDescriptor_owner hd₀ with hl | hb
  · rw [hkey] at hl
    exact hnl (hwf.loanUnique hloan hr₀ rfl hl)
  · rw [hkey] at hb
    exact hnb (hwf.borrowUnique (hloan.append (.cyclicResLoan rfl rfl hborrow)) hr₀ rfl hb)

include hloan hborrow hcut hlinks hwrite hbackCut hbackRoot in
theorem Env.returnReserved_reservedPairs (hwf : Env.WellFormed D Δ Γ Ω true)
    (hcontents : Ω'.CyclicContents D Δ Γ) :
    Env.ReservedPairs D Δ Γ Ω' := by
  apply hwf.reservedPairs.transport_except (consumed := ℓ) (hcontent := hcontents.2)
  · intro π v d hr hd
    obtain ⟨π₀, v₀, d₀, hs, hd₀, hrel, hnl, hnb⟩ :=
      Env.returnReserved_reserved_origin hloan hborrow hcut hlinks hwrite hbackCut hbackRoot hr hd
      (Env.AnnotationsWf.of_wellFormed hwf.bindingsWf)
      (returnReserved_cut_weak hloan hborrow hcut hbackCut hwf) hwf.declsWf
      (fun q hq => (hwf.bindingsWf q hq).weak hwf.declsWf)
    exact ⟨π₀, v₀, d₀, hs, hd₀, hrel⟩
  · intro π v d hr hd hn
    exact Env.returnReserved_reserved_target hloan hborrow hcut hlinks hwrite hbackCut hbackRoot hr hd hn
      (Env.AnnotationsWf.of_wellFormed hwf.bindingsWf)
      (returnReserved_cut_weak hloan hborrow hcut hbackCut hwf) hwf.declsWf
      (fun q hq => (hwf.bindingsWf q hq).weak hwf.declsWf)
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

end Return

end BorrowCheck.LLBCA

end
