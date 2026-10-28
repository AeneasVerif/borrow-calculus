module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformDissolve
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.ReturnReservedPairs
public import BorrowCheck.LLBCA.Proofs.Typing.LoanWrapper

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem Read.leaf_value {leaf v : Value} {P : PathElems}
    (hleaf : ∀ e, leaf.childAt e = none) (hr : Read leaf P v) :
    P = [] ∧ v = leaf := by
  cases P with
  | nil => exact ⟨rfl, hr.det (.base rfl rfl)⟩
  | cons e P =>
      obtain ⟨child, hc, _⟩ := Read.cons_iff.mp hr
      rw [hleaf e] at hc
      cases hc

/-- Reads in a ghost holder of a leaf: the holder itself, or the leaf under `loan`. -/
private theorem Read.ghostLeaf_value {leaf v : Value} {ηs : List Lifetime} {P : PathElems}
    (hleaf : ∀ e, leaf.childAt e = none) (hr : Read (.ghost leaf ηs) P v) :
    (P = [] ∧ v = .ghost leaf ηs) ∨ (P = [.loan] ∧ v = leaf) := by
  cases P with
  | nil => exact .inl ⟨rfl, hr.det (.base rfl rfl)⟩
  | cons e P =>
      obtain ⟨child, hc, hi⟩ := Read.cons_iff.mp hr
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst child
          obtain ⟨rfl, he⟩ := Read.leaf_value hleaf hi
          exact .inr ⟨rfl, he⟩
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc

theorem EnvRead.leaf_prefix_eq {Ω : Env} {p q : Path} {leaf v : Value}
    (hl : EnvRead Ω p leaf) (hr : EnvRead Ω q v)
    (hp : Path.IsPrefix p q) (hleaf : ∀ e, leaf.childAt e = none) :
    q = p ∧ v = leaf := by
  obtain ⟨S, hS⟩ := hp.2
  have he : q = ⟨p.pos, p.projs ++ S⟩ := by
    have hpos := hp.1.symm
    cases q
    simp_all
  subst q
  obtain ⟨root, hroot, hinner⟩ := hr.split
  have he := hroot.det hl
  subst root
  obtain ⟨rfl, hv⟩ := hinner.leaf_value hleaf
  exact ⟨by simp only [List.append_nil], hv⟩

private theorem EnvRead.leaf_not_prefix {Ω : Env} {p q : Path} {leaf v : Value}
    (hl : EnvRead Ω p leaf) (hr : EnvRead Ω q v)
    (hleaf : ∀ e, leaf.childAt e = none) (hne : v ≠ leaf) : ¬ Path.IsPrefix p q :=
  fun hp => hne (hl.leaf_prefix_eq hr hp hleaf).2

theorem EnvRead.single_child_prefix {Ω : Env} {p q : Path}
    {parent child v : Value} {edge : PathElem}
    (hp : EnvRead Ω p parent) (hq : EnvRead Ω q v) (hpre : Path.IsPrefix p q)
    (hchild : ∀ e, parent.childAt e = if e = edge then some child else none)
    (hne : v ≠ parent) :
    ∃ Q, q = p ++ (edge :: Q) ∧ Read child Q v := by
  obtain ⟨S, hS⟩ := hpre.2
  have he : q = ⟨p.pos, p.projs ++ S⟩ := by
    have hpos := hpre.1.symm
    cases q
    simp_all
  subst q
  obtain ⟨root, hroot, hinner⟩ := hq.split
  have he := hroot.det hp
  subst root
  rcases hinner.single_child (Value.single_child_of_equations hchild) with
    ⟨hS, he⟩ | ⟨Q, rfl, hr⟩
  · exact (hne he.symm).elim
  · exact ⟨Q, rfl, hr⟩

theorem Env.resolveReserved_mutLoan_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} {ηs : List Lifetime} {π_l π_b π : Path} {vis vis' : Bool} {ℓ k : LoanId}
    {β₀ β_l α₀ α : Lifetime} {β_b : Option Lifetime}
    {f_l f_b₀ f_b f : BC.Value} {ts_l ts : List BC.Value} {current out : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current out)
    (hr : EnvRead Ω₂ π (.mutLoan vis' k α₀ α f ts)) :
    (π = π_l ++ [PathElem.loan] ∧
        Value.mutLoan vis' k α₀ α f ts = .mutLoan vis ℓ β₀ β_l f_l ts_l) ∨
      ∃ π₀ vis₀ α₁ ts₀, EnvRead Ω π₀ (.mutLoan vis₀ k α₀ α₁ f ts₀) := by
  rcases hwb.read_cases hr with ⟨_, hmid⟩ | ⟨Q, rfl, hnew⟩ | ⟨Q, hπ, hn, v₀, hmid, hw⟩
  · rcases hwl.read_cases hmid with ⟨_, hsource⟩ | ⟨Q, rfl, hnew⟩ |
      ⟨Q, hπ, hn, v₀, hsource, hw⟩
    · exact .inr ⟨π, vis', α, ts, hsource⟩
    · rcases hnew.ghostLeaf_value (by
        intro e
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl) with ⟨_, he⟩ | ⟨rfl, he⟩
      · cases he
      · exact .inl ⟨rfl, he⟩
    · exact (hw.mutLoan_not_ancestor hn).elim
  · rcases hnew.single_child (Value.single_child_of_equations (e := .deref) (inner := out)
        (by
          intro e
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with ⟨hQ, he⟩ | ⟨Q, rfl, hread⟩
    · cases he
    · obtain ⟨Q₀, vis₀, α₁, ts₀, hsource, _, _, _⟩ := hlinks.mutLoanOrigins.read hread
      exact .inr ⟨π_l ++ (.loan :: Q₀), vis₀, α₁, ts₀,
        hl.append (.cyclicResLoan rfl rfl hsource)⟩
  · exact (hw.mutLoan_not_ancestor hn).elim

theorem Env.resolveReserved_mutBorrow_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} {ηs : List Lifetime} {π_l π_b π : Path} {vis : Bool} {ℓ k : LoanId}
    {β₀ β_l α₀ : Lifetime} {β_b α : Option Lifetime}
    {f_l f_b₀ f_b p promise₀ promise : BC.Value} {ts_l ts_b : List BC.Value}
    {current out child : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current out)
    (hr : EnvRead Ω π (.mutBorrow k α₀ α promise₀ promise child)) :
    ∃ π' α' promise' child', EnvRead Ω₂ π' (.mutBorrow k α₀ α' promise₀ promise' child') ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular promise' promise := by
  classical
  by_cases hpre : Path.IsPrefix π_l π
  · obtain ⟨Q, rfl, hread⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hl hr hpre
      (by
        intro e
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (by intro he; cases he)
    obtain ⟨Q', α', promise', child', htarget, _, _, hpromise, _⟩ := hlinks.mutBorrowTargets.read hread
    exact ⟨π_b ++ (.deref :: Q'), α', promise', child',
      hwb.read_written.append (.derefMutBorrow rfl rfl htarget), hpromise⟩
  · obtain ⟨mid, hmid⟩ := hwl.mutBorrowTarget_outside hr hpre
    have hb₁ := (hwl.read_disjoint hdisj).mpr hb
    have hn := EnvRead.leaf_not_prefix hb₁ hmid
      (by
        intro e
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (by intro he; cases he)
    obtain ⟨child', hout⟩ := hwb.mutBorrowTarget_outside hmid hn
    exact ⟨π, α, promise, child', hout, BC.ExtSubtype.refl_ext _⟩

theorem Env.resolveReserved_mlToMb {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} {ηs : List Lifetime} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {β₀ β_l : Lifetime} {β_b : Option Lifetime}
    {f_l f_b₀ f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current out : Value}
    (hwf : Env.WellFormed D Δ Γ Ω true)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hfuture : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular f_b f_l)
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current out) :
    ∀ {π vis k a₀ a f ts}, EnvRead Ω₂ π (.mutLoan vis k a₀ a f ts) →
      ∃ π' b₀ b promise₀ promise child,
        EnvRead Ω₂ π' (.mutBorrow k b₀ b promise₀ promise child) ∧
        relatedMutb D Δ Γ a₀ b₀ f promise := by
  intro π vis' k a₀ a f ts hr
  rcases Env.resolveReserved_mutLoan_origin hl hwl hwb hlinks hr with
    ⟨hπ, he⟩ | ⟨π₀, vis₀, a₁, ts₀, hsource⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := Value.mutLoan.inj he
    exact ⟨π_b, a₀, β_b, f_b₀, f_b, out, hwb.read_written, rfl, hfuture⟩
  · obtain ⟨π₀b, b₀, b, promise₀, promise, child, hborrow, hrelated⟩ := hwf.mlToMb hsource
    obtain ⟨π', b', promise', child', htarget, hpromise⟩ :=
      Env.resolveReserved_mutBorrow_target hl hb hdisj hwl hwb hlinks hborrow
    exact ⟨π', b₀, b', promise₀, promise', child', htarget, hrelated.1,
      BC.ExtSubtype.trans_ext hpromise hrelated.2⟩

theorem SequenceLinks.mutBorrow_origin_typed {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {source target : Value}
    (h : SequenceLinks D Δ Γ Λ source target)
    {Q : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {q p : BC.Value} {c : Value} (hr : Read target Q (.mutBorrow ℓ α₀ α q p c)) :
    ∃ Q₀ β p₀ c₀, Read source Q₀ (.mutBorrow ℓ α₀ β q p₀ c₀) ∧
      BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular p p₀ := by
  obtain ⟨Q₀, β₀, β, p₀, c₀, hsource, htrace₀⟩ := h.mutBorrowOrigins.read hr
  obtain ⟨Q', α', p', c', htarget, htrace', _, hpromise, _⟩ :=
    h.mutBorrowTargets.read hsource
  have htrace := htrace'.trans htrace₀
  have hbranches := PathElems.branches_eq_of_borrowTrace_eq htrace
  have hcomp := Read.comparable_of_branches_comparable hr htarget
    (Or.inl (by rw [hbranches]))
  have hpath := Read.mutBorrow_paths_eq_of_comparable_trace hr htarget hcomp htrace
  subst Q'
  have he := hr.det htarget
  obtain ⟨_, rfl, rfl, -, rfl, rfl⟩ := Value.mutBorrow.inj he
  exact ⟨Q₀, β, p₀, c₀, hsource, hpromise⟩

private theorem EnvWrite.clearLoan_mutBorrow_origin
    {Ω Ω' : Env} {π_l π : Path} {vis : Bool} {ℓ k : LoanId}
    {β₀ β_l α₀ : Lifetime} {α : Option Lifetime} {f q p : BC.Value} {ts : List BC.Value}
    {child : Value} {ηs : List Lifetime} (hw : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f ts) ηs) Ω')
    (hr : EnvRead Ω' π (.mutBorrow k α₀ α q p child)) :
    ∃ current, EnvRead Ω π (.mutBorrow k α₀ α q p current) := by
  rcases hw.read_cases hr with ⟨_, hsource⟩ | ⟨Q, hπ, hnew⟩ | ⟨Q, hπ, hn, old, hsource, hw⟩
  · exact ⟨child, hsource⟩
  · rcases hnew.ghostLeaf_value (by
      intro e
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl) with ⟨hQ, he⟩ | ⟨hQ, he⟩
    · cases he
    · cases he
  · obtain ⟨current, rfl⟩ := hw.mutBorrow_ancestor hn
    exact ⟨current, hsource⟩

theorem Env.resolveReserved_mutBorrow_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} {ηs : List Lifetime} {π_l π_b π : Path} {vis : Bool} {ℓ k : LoanId}
    {β₀ β_l α₀ : Lifetime} {β_b α : Option Lifetime}
    {f_l f_b₀ f_b promise₀ promise : BC.Value} {ts_l : List BC.Value}
    {current out child : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current out)
    (hr : EnvRead Ω₂ π (.mutBorrow k α₀ α promise₀ promise child)) :
    (π = π_b ∧ Value.mutBorrow k α₀ α promise₀ promise child = .mutBorrow ℓ β₀ β_b f_b₀ f_b out) ∨
      ∃ π₀ α' promise' child', EnvRead Ω π₀ (.mutBorrow k α₀ α' promise₀ promise' child') ∧
        BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular promise promise' := by
  rcases hwb.read_cases hr with ⟨_, hmid⟩ | ⟨Q, rfl, hnew⟩ | ⟨Q, hπ, hn, old, hmid, hw⟩
  · obtain ⟨child₀, hsource⟩ := hwl.clearLoan_mutBorrow_origin hmid
    exact .inr ⟨π, α, promise, child₀, hsource, BC.ExtSubtype.refl_ext _⟩
  · rcases hnew.single_child (Value.single_child_of_equations (e := .deref) (inner := out)
        (by
          intro e
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with ⟨rfl, he⟩ | ⟨Q, rfl, hread⟩
    · exact .inl ⟨by
        change (⟨π_b.pos, π_b.projs ++ []⟩ : Path) = π_b
        rw [List.append_nil], he.symm⟩
    · obtain ⟨Q₀, α', promise', child', hsource, hpromise⟩ := hlinks.mutBorrow_origin_typed hread
      exact .inr ⟨π_l ++ (.loan :: Q₀), α', promise', child',
        hl.append (.cyclicResLoan rfl rfl hsource), hpromise⟩
  · obtain ⟨child₁, rfl⟩ := hw.mutBorrow_ancestor hn
    obtain ⟨child₀, hsource⟩ := hwl.clearLoan_mutBorrow_origin hmid
    exact .inr ⟨π, α, promise, child₀, hsource, BC.ExtSubtype.refl_ext _⟩

theorem Env.resolveReserved_mutLoan_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} {ηs : List Lifetime} {π_l π_b π : Path} {vis vis₀ : Bool} {ℓ k : LoanId}
    {β₀ β_l α₀ α : Lifetime} {β_b : Option Lifetime}
    {f_l f_b₀ f_b p f : BC.Value} {ts_l ts_b ts : List BC.Value} {current out : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current out)
    (hr : EnvRead Ω π (.mutLoan vis₀ k α₀ α f ts)) :
    ∃ π' vis' α' ts', EnvRead Ω₂ π' (.mutLoan vis' k α₀ α' f ts') := by
  classical
  by_cases hpre : Path.IsPrefix π_l π
  · obtain ⟨Q, rfl, hread⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hl hr hpre
      (by
        intro e
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (by intro he; cases he)
    obtain ⟨Q', vis', α', ts', htarget, _, _, _⟩ := hlinks.mutLoanTargets.read hread
    exact ⟨π_b ++ (.deref :: Q'), vis', α', ts',
      hwb.read_written.append (.derefMutBorrow rfl rfl htarget)⟩
  · have hback := EnvRead.leaf_not_prefix hr hl
      (by
        intro e
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (by intro he; cases he)
    have hmid := (hwl.read_disjoint ⟨hpre, hback⟩).mpr hr
    have hb₁ := (hwl.read_disjoint hdisj).mpr hb
    have hnot₁ := EnvRead.leaf_not_prefix hb₁ hmid
      (by
        intro e
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (by intro he; cases he)
    have hnot₂ := EnvRead.leaf_not_prefix hmid hb₁
      (by
        intro e
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (by intro he; cases he)
    exact ⟨π, vis₀, α, ts, (hwb.read_disjoint ⟨hnot₁, hnot₂⟩).mpr hmid⟩

theorem Env.resolveReserved_mbToMl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} {ηs : List Lifetime} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {β₀ β_l : Lifetime} {β_b : Option Lifetime}
    {f_l f_b₀ f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current out : Value}
    (hwf : Env.WellFormed D Δ Γ Ω true)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hfuture : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ .regular f_b f_l)
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current out) :
    ∀ {π k b₀ b promise₀ promise child}, EnvRead Ω₂ π (.mutBorrow k b₀ b promise₀ promise child) →
      ∃ π' vis' a₀ a f ts, EnvRead Ω₂ π' (.mutLoan vis' k a₀ a f ts) ∧
        relatedMutb D Δ Γ a₀ b₀ f promise := by
  intro π k b₀ b promise₀ promise child hr
  rcases Env.resolveReserved_mutBorrow_origin hl hwl hwb hlinks hr with
    ⟨hπ, he⟩ | ⟨π₀, b', promise', child', hsource, hpromise⟩
  · obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := Value.mutBorrow.inj he
    exact ⟨π_l ++ [PathElem.loan], vis, b₀, β_l, f_l, ts_l,
      ((hwb.read_disjoint hdisj.symm).mpr hwl.read_written).append (.ghost rfl rfl (.base rfl rfl)),
      rfl, hfuture⟩
  · obtain ⟨π₀l, vis₀, a₀, a, f, ts, hloan, hrelated⟩ := hwf.mbToMl hsource
    obtain ⟨π', vis', a', ts', htarget⟩ :=
      Env.resolveReserved_mutLoan_target hl hb hdisj hwl hwb hlinks hloan
    exact ⟨π', vis', a₀, a', f, ts', htarget, hrelated.1, BC.ExtSubtype.trans_ext hpromise hrelated.2⟩

theorem Env.resolveReserved_cml_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} {ηs : List Lifetime} {π_l π_b π : Path} {vis vis' : Bool} {ℓ k : LoanId}
    {β₀ β_l : Lifetime} {β_b α : Option Lifetime}
    {f_l f_b₀ f_b f : BC.Value} {ts_l ts : List BC.Value} {current out : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current out)
    (hr : EnvRead Ω₂ π (.cyclicMutLoan vis' k Α' α f ts)) :
    ∃ π₀ vis₀ α₁ ts₀, EnvRead Ω π₀ (.cyclicMutLoan vis₀ k Α' α₁ f ts₀) := by
  rcases hwb.read_cases hr with ⟨_, hmid⟩ | ⟨Q, rfl, hnew⟩ | ⟨Q, hπ, hn, v₀, hmid, hw⟩
  · rcases hwl.read_cases hmid with ⟨_, hsource⟩ | ⟨Q, hπ, hnew⟩ |
      ⟨Q, hπ, hn, v₀, hsource, hw⟩
    · exact ⟨π, vis', α, ts, hsource⟩
    · rcases hnew.ghostLeaf_value (by
        intro e
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl) with ⟨hQ, he⟩ | ⟨hQ, he⟩
      · cases he
      · cases he
    · exact (hw.cyclicMutLoan_not_ancestor hn).elim
  · rcases hnew.single_child (Value.single_child_of_equations (e := .deref) (inner := out)
        (by
          intro e
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with ⟨hQ, he⟩ | ⟨Q, rfl, hread⟩
    · cases he
    · obtain ⟨Q₀, vis₀, α₁, ts₀, hsource, _⟩ := hlinks.cyclicLinks.loanOrigin hread
      exact ⟨π_l ++ (.loan :: Q₀), vis₀, α₁, ts₀,
        hl.append (.cyclicResLoan rfl rfl hsource)⟩
  · exact (hw.cyclicMutLoan_not_ancestor hn).elim

theorem Env.resolveReserved_cml_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} {ηs : List Lifetime} {π_l π_b π : Path} {vis vis₀ : Bool} {ℓ k : LoanId}
    {β₀ β_l : Lifetime} {β_b α : Option Lifetime}
    {f_l f_b₀ f_b p f : BC.Value} {ts_l ts_b ts : List BC.Value} {current out : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current out)
    (hr : EnvRead Ω π (.cyclicMutLoan vis₀ k Α' α f ts)) :
    ∃ π' vis' α' ts', EnvRead Ω₂ π' (.cyclicMutLoan vis' k Α' α' f ts') := by
  classical
  by_cases hpre : Path.IsPrefix π_l π
  · obtain ⟨Q, rfl, hread⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hl hr hpre
      (by
        intro e
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (by intro he; cases he)
    obtain ⟨Q', vis', α', ts', htarget, _⟩ := hlinks.cyclicLinks.loanTarget hread
    exact ⟨π_b ++ (.deref :: Q'), vis', α', ts',
      hwb.read_written.append (.derefMutBorrow rfl rfl htarget)⟩
  · have hback := EnvRead.leaf_not_prefix hr hl
      (by
        intro e
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (by intro he; cases he)
    have hmid := (hwl.read_disjoint ⟨hpre, hback⟩).mpr hr
    have hb₁ := (hwl.read_disjoint hdisj).mpr hb
    have hnot₁ := EnvRead.leaf_not_prefix hb₁ hmid
      (by
        intro e
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (by intro he; cases he)
    have hnot₂ := EnvRead.leaf_not_prefix hmid hb₁
      (by
        intro e
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (by intro he; cases he)
    exact ⟨π, vis₀, α, ts, (hwb.read_disjoint ⟨hnot₁, hnot₂⟩).mpr hmid⟩

theorem EnvRead.inside_from_prefix {Ω : Env} {p q : Path} {root old : Value} {Q : PathElems}
    (hroot : EnvRead Ω q root) (hr : EnvRead Ω p old) (he : p = q ++ Q) :
    Read root Q old := by
  rw [he] at hr
  obtain ⟨mid, hmid, hi⟩ := hr.split
  have hm := hmid.det hroot
  subst mid
  exact hi

theorem Write.cmb_source_typed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {root old new : Value} {Q : PathElems} {ℓ : LoanId} {β : Option Lifetime}
    {p₀ p c₀ c : BC.Value} {current : Value}
    (hw : Write root Q new (.cyclicMutBorrow ℓ Α_c β p₀ p c₀ c current)) (hn : Q ≠ [])
    (hr : Read root Q old) (hback : BC.Subtype D Δ.toBC Γ ∅ new.toBC old.toBC)
    (hra : root.AnnotationsWf D Δ.toBC) :
    ∃ previous, root = .cyclicMutBorrow ℓ Α_c β p₀ p c₀ c previous ∧
      BC.Subtype D Δ.toBC Γ ∅ current.toBC previous.toBC := by
  obtain ⟨R, previous, rfl, rfl, hinner⟩ := hw.cyclicMutBorrow_ancestor hn
  exact ⟨previous, rfl, Value.write_subtype_back (hr.after_child rfl) hinner hback hra.cyclicMutBorrow_child⟩

/-- `Write.cmb_source_typed` keeping the hidden lifetimes. -/
theorem Write.cmb_source_hiddenGrows
    {root old new : Value} {Q : PathElems} {ℓ : LoanId} {β : Option Lifetime}
    {p₀ p c₀ c : BC.Value} {current : Value}
    (hw : Write root Q new (.cyclicMutBorrow ℓ Α_c β p₀ p c₀ c current)) (hn : Q ≠ [])
    (hr : Read root Q old) (hgrow : Value.HiddenGrows old new) :
    ∃ previous, root = .cyclicMutBorrow ℓ Α_c β p₀ p c₀ c previous ∧
      Value.HiddenGrows previous current := by
  obtain ⟨R, previous, rfl, rfl, hinner⟩ := hw.cyclicMutBorrow_ancestor hn
  exact ⟨previous, rfl, Write.hiddenGrows hinner (hr.after_child rfl) hgrow⟩

theorem EnvWrite.cmb_target_outside {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {p q : Path} {old new : Value} {ℓ : LoanId} {β : Option Lifetime}
    {promise₀ promise stored₀ stored : BC.Value} {current : Value}
    (hback : BC.Subtype D Δ.toBC Γ ∅ new.toBC old.toBC)
    (hr : EnvRead Ω p old) (hw : EnvWrite Ω p new Ω')
    (hcmb : EnvRead Ω q (.cyclicMutBorrow ℓ Α_c β promise₀ promise stored₀ stored current))
    (hn : ¬ Path.IsPrefix p q) (hΩa : Ω.AnnotationsWf D Δ.toBC) :
    ∃ next, EnvRead Ω' q (.cyclicMutBorrow ℓ Α_c β promise₀ promise stored₀ stored next) ∧
      BC.Subtype D Δ.toBC Γ ∅ next.toBC current.toBC := by
  classical
  by_cases hp : Path.IsPrefix q p
  · obtain ⟨S, hS⟩ := hp.2
    have hne : S ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hS
      exact hn ⟨hp.1.symm, hS ▸ List.prefix_rfl⟩
    have he : p = ⟨q.pos, q.projs ++ S⟩ := by
      have hpos := hp.1.symm
      cases p
      simp_all
    subst p
    have hq : (⟨q.pos, q.projs⟩ : Path) = q := by cases q; rfl
    obtain ⟨root, target, hroot, hwrite, hout⟩ := EnvWrite.split hw
    rw [hq] at hroot hout
    have he := hroot.det hcmb
    subst root
    obtain ⟨R, next, hS', rfl, hi⟩ := hwrite.cyclicMutBorrow_target hne
    have hlocal : Read (.cyclicMutBorrow ℓ Α_c β promise₀ promise stored₀ stored current) S old :=
      EnvRead.inside_from_prefix hcmb hr rfl
    rw [hS'] at hlocal
    exact ⟨next, hout.read_written, Value.write_subtype_back (hlocal.after_child rfl) hi hback (hΩa hcmb).cyclicMutBorrow_child⟩
  · exact ⟨current, (hw.read_disjoint ⟨hn, hp⟩).mpr hcmb, .refl rfl⟩

private theorem EnvWrite.clearLoan_cmb_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} {π_l π : Path} {vis : Bool} {ℓ k : LoanId} {β₀ β_l : Lifetime}
    {β : Option Lifetime} {f p₀ p c₀ c : BC.Value} {ts : List BC.Value} {child old : Value}
    {ηs : List Lifetime} (hread : EnvRead Ω π_l old)
    (hback : BC.Subtype D Δ.toBC Γ ∅ (Value.ghost (.mutLoan vis ℓ β₀ β_l f ts) ηs).toBC old.toBC)
    (hw : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f ts) ηs) Ω')
    (hr : EnvRead Ω' π (.cyclicMutBorrow k Α' β p₀ p c₀ c child))
    (hΩa : Ω.AnnotationsWf D Δ.toBC) :
    ∃ previous, EnvRead Ω π (.cyclicMutBorrow k Α' β p₀ p c₀ c previous) ∧
      BC.Subtype D Δ.toBC Γ ∅ child.toBC previous.toBC ∧
      (Value.HiddenGrows old (.ghost (.mutLoan vis ℓ β₀ β_l f ts) ηs) →
        Value.HiddenGrows previous child) := by
  rcases hw.read_cases hr with ⟨_, hsource⟩ | ⟨Q, hπ, hnew⟩ | ⟨Q, hπ, hn, root, hsource, hw⟩
  · exact ⟨child, hsource, .refl rfl, fun _ => .refl child⟩
  · rcases hnew.ghostLeaf_value (by
      intro e
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => rfl) with ⟨hQ, he⟩ | ⟨hQ, he⟩
    · cases he
    · cases he
  · have hlocal := EnvRead.inside_from_prefix hsource hread hπ
    obtain ⟨previous, rfl, hsub⟩ := hw.cmb_source_typed hn hlocal hback (hΩa hsource)
    refine ⟨previous, hsource, hsub, fun hgrow => ?_⟩
    obtain ⟨previous', heq, hgrow'⟩ := hw.cmb_source_hiddenGrows hn hlocal hgrow
    injection heq with _ _ _ _ _ _ _ hprev
    subst hprev
    exact hgrow'

theorem Env.resolveReserved_cmb_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} {ηs : List Lifetime} {π_l π_b π : Path} {vis : Bool} {ℓ k : LoanId}
    {β₀ β_l : Lifetime} {β_b β : Option Lifetime}
    {f_l f_b₀ f_b p promise₀ promise stored₀ stored : BC.Value} {ts_l ts_b : List BC.Value}
    {current out child : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) Ω₂)
    (hto : out.toBC = latestFuture p ts_b)
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current out)
    (hr : EnvRead Ω₂ π (.cyclicMutBorrow k Α' β promise₀ promise stored₀ stored child))
    (hΩa : Ω.AnnotationsWf D Δ.toBC) :
    ∃ π₀ β' p'₀ p' c'₀ c' child', EnvRead Ω π₀ (.cyclicMutBorrow k Α' β' p'₀ p' c'₀ c' child') ∧
      (BC.Subtype D Δ.toBC Γ ∅ child.toBC child'.toBC ∨ Value.ContentRel D Δ child' child) ∧
      (Value.HiddenGrows (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current)
        (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) → Value.HiddenGrows child' child) := by
  have hbackL : BC.Subtype D Δ.toBC Γ ∅
      (Value.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs).toBC
      (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).toBC := by
    cases vis with
    | false => exact .refl (by simp only [Value.toBC])
    | true => exact .refl (by simp only [Value.toBC, BC.LftVar.ofOpt_some])
  have hbackB : BC.Subtype D Δ.toBC Γ ∅
      (Value.mutBorrow ℓ β₀ β_b f_b₀ f_b out).toBC
      (Value.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b).toBC :=
    .refl (by simp only [Value.toBC, hto])
  have hb₁ := (hwl.read_disjoint hdisj).mpr hb
  have hΩ₁a : Ω₁.AnnotationsWf D Δ.toBC := hΩa.envWrite (v_n := .ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs)
      (by simpa only [Value.AnnotationsWf] using
        (show Value.AnnotationsWf D Δ.toBC (.mutLoan vis ℓ β₀ β_l f_l ts_l) from
          (hΩa hl).cyclicResLoan_mutLoan)) hwl
  rcases hwb.read_cases hr with ⟨_, hmid⟩ | ⟨Q, rfl, hnew⟩ | ⟨Q, hπ, hn, root, hmid, hw⟩
  · obtain ⟨previous, hsource, hsub, hgrow⟩ := hwl.clearLoan_cmb_origin hl hbackL hmid hΩa
    exact ⟨π, β, promise₀, promise, stored₀, stored, previous, hsource, .inl hsub, hgrow⟩
  · rcases hnew.single_child (Value.single_child_of_equations (e := .deref) (inner := out)
        (by
          intro e
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with ⟨hQ, he⟩ | ⟨Q, rfl, hread⟩
    · cases he
    · obtain ⟨Q₀, β', p'₀, p', c'₀, c', child₀, hsource, hrel, _⟩ :=
        hlinks.cyclicLinks.borrowOrigin hread
      exact ⟨π_l ++ (.loan :: Q₀), β', p'₀, p', c'₀, c', child₀,
        hl.append (.cyclicResLoan rfl rfl hsource), .inr hrel, fun _ => hrel.hiddenGrows⟩
  · have hlocal := EnvRead.inside_from_prefix hmid hb₁ hπ
    have hgrowB : Value.HiddenGrows (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b)
        (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) :=
      .of_noHidden (by simp only [Value.hiddenAdt]) (by simp only [Value.retained])
    obtain ⟨previous₁, rfl, hgrow₁⟩ := hw.cmb_source_hiddenGrows hn hlocal hgrowB
    obtain ⟨previous₁', heq, hsub₁⟩ := hw.cmb_source_typed hn hlocal hbackB (hΩ₁a hmid)
    injection heq with _ _ _ _ _ _ _ hprev
    subst hprev
    obtain ⟨previous, hsource, hsub, hgrow⟩ := hwl.clearLoan_cmb_origin hl hbackL hmid hΩa
    exact ⟨π, β, promise₀, promise, stored₀, stored, previous, hsource, .inl (.transRule hsub₁ hsub),
      fun hgrowLoan => (hgrow hgrowLoan).trans hgrow₁⟩

theorem Env.resolveReserved_cmb_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} {ηs : List Lifetime} {π_l π_b π : Path} {vis : Bool} {ℓ k : LoanId}
    {β₀ β_l : Lifetime} {β_b β : Option Lifetime}
    {f_l f_b₀ f_b p promise₀ promise stored₀ stored : BC.Value} {ts_l ts_b : List BC.Value}
    {current out child : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) Ω₂)
    (hto : out.toBC = latestFuture p ts_b)
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current out)
    (hr : EnvRead Ω π (.cyclicMutBorrow k Α' β promise₀ promise stored₀ stored child))
    (hΩa : Ω.AnnotationsWf D Δ.toBC) :
    ∃ π' β' p'₀ p' c'₀ c' child', EnvRead Ω₂ π' (.cyclicMutBorrow k Α' β' p'₀ p' c'₀ c' child') ∧
      (BC.Subtype D Δ.toBC Γ ∅ child'.toBC child.toBC ∨ Value.ContentRel D Δ child child') ∧
      (Value.HiddenGrows (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current)
        (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) → Value.HiddenGrows child child') := by
  classical
  have hbackL : BC.Subtype D Δ.toBC Γ ∅
      (Value.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs).toBC
      (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).toBC := by
    cases vis with
    | false => exact .refl (by simp only [Value.toBC])
    | true => exact .refl (by simp only [Value.toBC, BC.LftVar.ofOpt_some])
  have hbackB : BC.Subtype D Δ.toBC Γ ∅
      (Value.mutBorrow ℓ β₀ β_b f_b₀ f_b out).toBC
      (Value.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b).toBC :=
    .refl (by simp only [Value.toBC, hto])
  by_cases hpre : Path.IsPrefix π_l π
  · obtain ⟨Q, rfl, hread⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hl hr hpre
      (by
        intro e
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (by intro he; cases he)
    obtain ⟨Q', β', p'₀, p', c'₀, c', child', htarget, hrel, _⟩ :=
      hlinks.cyclicLinks.borrowTarget hread
    exact ⟨π_b ++ (.deref :: Q'), β', p'₀, p', c'₀, c', child',
      hwb.read_written.append (.derefMutBorrow rfl rfl htarget), .inr hrel,
      fun _ => hrel.hiddenGrows⟩
  · obtain ⟨mid, hmid, hs₁⟩ := hwl.cmb_target_outside hbackL hl hr hpre hΩa
    have hb₁ := (hwl.read_disjoint hdisj).mpr hb
    have hΩ₁a : Ω₁.AnnotationsWf D Δ.toBC := hΩa.envWrite (v_n := .ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs)
      (by simpa only [Value.AnnotationsWf] using
        (show Value.AnnotationsWf D Δ.toBC (.mutLoan vis ℓ β₀ β_l f_l ts_l) from
          (hΩa hl).cyclicResLoan_mutLoan)) hwl
    have hn := EnvRead.leaf_not_prefix hb₁ hmid
      (by
        intro e
        cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (by intro he; cases he)
    obtain ⟨next, hout, hs₂⟩ := hwb.cmb_target_outside hbackB hb₁ hmid hn hΩ₁a
    refine ⟨π, β, promise₀, promise, stored₀, stored, next, hout, .inl (.transRule hs₂ hs₁),
      fun hgrowLoan => ?_⟩
    obtain ⟨u₁, hu₁, hgrow₁⟩ := hwl.read_hiddenGrows hl hgrowLoan hr hpre
    have hu₁eq := EnvRead.det hu₁ hmid
    subst hu₁eq
    have hgrowB : Value.HiddenGrows (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b)
        (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) :=
      .of_noHidden (by simp only [Value.hiddenAdt]) (by simp only [Value.retained])
    obtain ⟨u₂, hu₂, hgrow₂⟩ := hwb.read_hiddenGrows hb₁ hgrowB hmid hn
    have hu₂eq := EnvRead.det hu₂ hout
    subst hu₂eq
    exact Value.HiddenGrows.cyclicMutBorrow_inv (hgrow₁.trans hgrow₂)

theorem Env.resolveReserved_cmlToCmb {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} {ηs : List Lifetime} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {β₀ β_l : Lifetime} {β_b : Option Lifetime}
    {f_l f_b₀ f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current out : Value}
    (hwf : Env.WellFormed D Δ Γ Ω true)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) Ω₂)
    (hto : out.toBC = latestFuture p ts_b)
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current out)
    (hgrowLoan : Value.HiddenGrows (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current)
      (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs))
    (hbindings₂ : ∀ p ∈ Ω₂.bindings, p.2.WellFormed D Δ Γ ∅ true) :
    ∀ {π vis' k Α' α f ts}, EnvRead Ω₂ π (.cyclicMutLoan vis' k Α' α f ts) →
      ∃ π' β promise₀ promise stored₀ stored child,
        EnvRead Ω₂ π' (.cyclicMutBorrow k Α' β promise₀ promise stored₀ stored child) ∧
        BC.Compat D stored f := by
  intro π vis' k Α' α f ts hr
  have hD := hwf.declsWf
  obtain ⟨π₀, vis₀, α₀, ts₀, hsource⟩ := Env.resolveReserved_cml_origin hl hwl hwb hlinks hr
  obtain ⟨π₀b, β, promise₀, promise, stored₀, stored, child, hborrow, htype⟩ := hwf.cmlToCmb hsource
  obtain ⟨π', β', promise'₀, promise', stored'₀, stored', child', htarget, hsub, hgrow⟩ :=
    Env.resolveReserved_cmb_target hl hb hdisj hwl hwb hto hlinks hborrow
      (Env.AnnotationsWf.of_wellFormed hwf.bindingsWf)
  refine ⟨π', β', promise'₀, promise', stored'₀, stored', child', htarget, ?_⟩
  have hwb₀ := Env.wellFormed_read_at hwf.bindingsWf hborrow
  have hwb₂ := Env.wellFormed_read_at hbindings₂ htarget
  have hcur : BC.Compat D stored stored' := by
    rcases hsub with hsub | hrel
    · exact Value.cyclicMutBorrow_compat_of_hasType hD hwb₂
        (HasType.ofSubtypeBack_at hsub (hgrow hgrowLoan).le hwb₀.2.2.1)
    · exact hrel.cyclicMutBorrow_compat hD hwb₀ hwb₂
  exact hcur.symm.trans htype

theorem Env.resolveReserved_cmbToCml {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} {ηs : List Lifetime} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {β₀ β_l : Lifetime} {β_b : Option Lifetime}
    {f_l f_b₀ f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current out : Value}
    (hwf : Env.WellFormed D Δ Γ Ω true)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) Ω₂)
    (hto : out.toBC = latestFuture p ts_b)
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current out)
    (hgrowLoan : Value.HiddenGrows (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current)
      (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs))
    (hbindings₂ : ∀ p ∈ Ω₂.bindings, p.2.WellFormed D Δ Γ ∅ true) :
    ∀ {π k Α' β promise₀ promise stored₀ stored child},
      EnvRead Ω₂ π (.cyclicMutBorrow k Α' β promise₀ promise stored₀ stored child) →
      ∃ π' vis' α f ts, EnvRead Ω₂ π' (.cyclicMutLoan vis' k Α' α f ts) ∧
        BC.Compat D stored f := by
  intro π k Α' β promise₀ promise stored₀ stored child hr
  have hD := hwf.declsWf
  obtain ⟨π₀, β₀, p₀₀, p₀, c₀₀, c₀, child₀, hsource, hsub, hgrow⟩ :=
    Env.resolveReserved_cmb_origin hl hb hdisj hwl hwb hto hlinks hr
      (Env.AnnotationsWf.of_wellFormed hwf.bindingsWf)
  obtain ⟨π₀l, vis₀, α, f, ts, hloan, htype⟩ := hwf.cmbToCml hsource
  obtain ⟨π', vis', α', ts', htarget⟩ := Env.resolveReserved_cml_target hl hb hdisj hwl hwb hlinks hloan
  refine ⟨π', vis', α', f, ts', htarget, ?_⟩
  have hwb₀ := Env.wellFormed_read_at hwf.bindingsWf hsource
  have hwb₂ := Env.wellFormed_read_at hbindings₂ hr
  have hcur : BC.Compat D c₀ stored := by
    rcases hsub with hsub | hrel
    · exact Value.cyclicMutBorrow_compat_of_hasType hD hwb₂
        (HasType.ofSubtypeBack_at hsub (hgrow hgrowLoan).le hwb₀.2.2.1)
    · exact hrel.cyclicMutBorrow_compat hD hwb₀ hwb₂
  exact hcur.symm.trans htype

private theorem Value.reservedDescriptor_owned {v : Value} {d : ReservedDescriptor}
    (hd : v.reservedDescriptor = some d) :
    v.loanId = some d.loan ∨ v.mutBorrowId = some d.loan := by
  cases v with
  | ifThenElse => cases hd
  | resLoan | cyclicResLoan => cases hd; exact .inl rfl
  | resBorrow | cyclicResBorrow => cases hd; exact .inr rfl
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | activatedResBorrow | activatedResLoan | box | adt | bot | fnPtr | ghost => cases hd

theorem Value.reservedDescriptor_owner {v : Value} {d : ReservedDescriptor}
    (hd : v.reservedDescriptor = some d) :
    v.loanId = some d.loan ∨ v.mutBorrowId = some d.loan :=
  Value.reservedDescriptor_owned hd

private theorem Env.WellFormed.reserved_ne_consumed
    {Ω : Env} {π_l π_b π : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b₀ f_b p : BC.Value} {ts_l ts_b : List BC.Value}
    {current v : Value} {d : ReservedDescriptor}
    (hloanUnique : ∀ {π π' : Path} {k : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' → v.loanId = some k → v'.loanId = some k → π' = π)
    (hborrowUnique : ∀ {π π' : Path} {k : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' → v.mutBorrowId = some k → v'.mutBorrowId = some k → π' = π)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b))
    (hr : EnvRead Ω π v) (hd : v.reservedDescriptor = some d)
    (hnl : π ≠ π_l) (hnb : π ≠ π_b) : d.loan ≠ ℓ := by
  intro he
  rcases Value.reservedDescriptor_owned hd with howner | howner
  · rw [he] at howner
    exact hnl (hloanUnique hl hr rfl howner)
  · rw [he] at howner
    exact hnb (hborrowUnique hb hr rfl howner)

/-- The bindings stay weakly well formed after the loan write of the resolution (the ghost
    mutable loan has the future types of the cyclic reserved loan and the same image). -/
private theorem Env.resolveReserved_mid_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ : Env} {ηs : List Lifetime} {π_l : Path} {vis : Bool} {ℓ : LoanId}
    {β₀ β_l : Lifetime} {f_l : BC.Value} {ts_l : List BC.Value} {current : Value}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hbackL : BC.Subtype D Δ.toBC Γ ∅
      (Value.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs).toBC
      (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).toBC)
    (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) (hD : D.WellFormed) :
    ∀ q ∈ Ω₁.bindings, q.2.WeakWellFormed D Δ := by
  have hlw := EnvRead.weakWellFormed_of_bindings hΩw hl
  refine EnvWrite.weakWellFormed_bindings hD hΩw hl hwl ?_ hbackL
  simp only [Value.WeakWellFormed] at hlw ⊢
  exact ⟨hlw.2.1, hlw.2.2⟩

theorem Env.resolveReserved_reserved_origin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} {ηs : List Lifetime} {π_l π_b π : Path} {vis : Bool} {ℓ : LoanId}
    {β₀ β_l : Lifetime} {β_b : Option Lifetime}
    {f_l f_b₀ f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current out v : Value} {d : ReservedDescriptor}
    (hloanUnique : ∀ {π π' : Path} {k : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' → v.loanId = some k → v'.loanId = some k → π' = π)
    (hborrowUnique : ∀ {π π' : Path} {k : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' → v.mutBorrowId = some k → v'.mutBorrowId = some k → π' = π)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) Ω₂)
    (hto : out.toBC = latestFuture p ts_b)
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current out)
    (hr : EnvRead Ω₂ π v) (hd : v.reservedDescriptor = some d)
    (hΩa : Ω.AnnotationsWf D Δ.toBC)
    (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) (hD : D.WellFormed) :
    ∃ π₀ v₀ d₀, EnvRead Ω π₀ v₀ ∧ v₀.reservedDescriptor = some d₀ ∧
      ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d₀ d ∧ d₀.loan ≠ ℓ := by
  have hbackL : BC.Subtype D Δ.toBC Γ ∅
      (Value.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs).toBC
      (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).toBC := by
    cases vis with
    | false => exact .refl (by simp only [Value.toBC])
    | true => exact .refl (by simp only [Value.toBC, BC.LftVar.ofOpt_some])
  have hbackB : BC.Subtype D Δ.toBC Γ ∅
      (Value.mutBorrow ℓ β₀ β_b f_b₀ f_b out).toBC
      (Value.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b).toBC :=
    .refl (by simp only [Value.toBC, hto])
  have hl₂ := (hwb.read_disjoint hdisj.symm).mpr hwl.read_written
  have hnl : π ≠ π_l := by
    intro he
    subst π
    have hv := hr.det hl₂
    rw [hv] at hd
    cases hd
  have hnb : π ≠ π_b := by
    intro he
    subst π
    have hv := hr.det hwb.read_written
    rw [hv] at hd
    cases hd
  have hb₁ := (hwl.read_disjoint hdisj).mpr hb
  have hΩ₁a : Ω₁.AnnotationsWf D Δ.toBC := hΩa.envWrite (v_n := .ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs)
      (by simpa only [Value.AnnotationsWf] using
        (show Value.AnnotationsWf D Δ.toBC (.mutLoan vis ℓ β₀ β_l f_l ts_l) from
          (hΩa hl).cyclicResLoan_mutLoan)) hwl
  rcases hwb.read_cases hr with ⟨_, hmid⟩ | ⟨Q, hπ, hnew⟩ | ⟨Q, hπ, hn, mid, hmid, hw⟩
  · obtain ⟨v₀, d₀, hsource, hd₀, hrel⟩ := hwl.reserved_ghostLeaf_origin hbackL hl rfl
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hmid hd hΩa hD hΩw
    exact ⟨π, v₀, d₀, hsource, hd₀, hrel,
      Env.WellFormed.reserved_ne_consumed hloanUnique hborrowUnique hl hb hsource hd₀ hnl hnb⟩
  · rcases hnew.single_child (Value.single_child_of_equations (e := .deref) (inner := out)
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
      ⟨hQ, he⟩ | ⟨Q', hQ, hread⟩
    · rw [← he] at hd
      cases hd
    · obtain ⟨Q₀, v₀, d₀, hsource, hd₀, hrel, _⟩ :=
        Value.reservedRecords_origin hlinks.reservedRecords hread hd
      have hs := hl.append (.cyclicResLoan rfl rfl hsource)
      have hnl₀ : π_l ++ (.loan :: Q₀) ≠ π_l := by
        intro he
        have hlen : (π_l.projs ++ (.loan :: Q₀)).length = π_l.projs.length :=
          congrArg (fun q : Path => q.projs.length) he
        simp only [List.length_append, List.length_cons] at hlen
        omega
      have hnb₀ : π_l ++ (.loan :: Q₀) ≠ π_b := by
        intro he
        have hp : Path.IsPrefix π_l (π_l ++ (.loan :: Q₀)) := ⟨rfl, ⟨_, rfl⟩⟩
        rw [he] at hp
        exact hdisj.1 hp
      exact ⟨_, v₀, d₀, hs, hd₀, ReservedDescriptor.RelR.of_steps_weak hD
        (fun hc => (EnvRead.weakWellFormed_of_bindings hΩw hs).reservedCurrent hd₀ hc) hrel,
        Env.WellFormed.reserved_ne_consumed hloanUnique hborrowUnique hl hb hs hd₀ hnl₀ hnb₀⟩
  · have hlocal := EnvRead.inside_from_prefix hmid hb₁ hπ
    have hrel := hw.reserved_types_transport hbackB hlocal hn (hΩ₁a hmid) hD
      (EnvRead.weakWellFormed_of_bindings (Env.resolveReserved_mid_weak hl hwl hbackL hΩw hD) hmid)
    rw [hd] at hrel
    have hmidDesc : ∃ d₁, mid.reservedDescriptor = some d₁ ∧
        ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d₁ d := by
      generalize he : mid.reservedDescriptor = md at hrel
      cases md with
      | none => cases hrel
      | some d₁ =>
          cases hrel with
          | some hrel => exact ⟨d₁, rfl, hrel⟩
    obtain ⟨d₁, hd₁, hrel₁⟩ := hmidDesc
    obtain ⟨v₀, d₀, hsource, hd₀, hrel₀⟩ := hwl.reserved_ghostLeaf_origin hbackL hl rfl
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hmid hd₁ hΩa hD hΩw
    exact ⟨π, v₀, d₀, hsource, hd₀, hrel₀.trans_types hrel₁,
      Env.WellFormed.reserved_ne_consumed hloanUnique hborrowUnique hl hb hsource hd₀ hnl hnb⟩

/-- `Env.resolveReserved_reserved_origin` for the stable keys and cycle sets only
    (`ReservedDescriptor.RelR (fun _ _ => True)`): no premise on the hidden lifetimes of the
    ghost holder, which only the typing component needs. -/
theorem Env.resolveReserved_reserved_origin_keys {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} {ηs : List Lifetime} {π_l π_b π : Path} {vis : Bool} {ℓ : LoanId}
    {β₀ β_l : Lifetime} {β_b : Option Lifetime}
    {f_l f_b₀ f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current out v : Value}
    {d : ReservedDescriptor}
    (hloanUnique : ∀ {π π' : Path} {k : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' → v.loanId = some k → v'.loanId = some k → π' = π)
    (hborrowUnique : ∀ {π π' : Path} {k : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' → v.mutBorrowId = some k → v'.mutBorrowId = some k → π' = π)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current out)
    (hr : EnvRead Ω₂ π v) (hd : v.reservedDescriptor = some d) :
    ∃ π₀ v₀ d₀, EnvRead Ω π₀ v₀ ∧ v₀.reservedDescriptor = some d₀ ∧
      ReservedDescriptor.RelR (fun _ _ => True) D Δ Γ d₀ d ∧ d₀.loan ≠ ℓ := by
  have hl₂ := (hwb.read_disjoint hdisj.symm).mpr hwl.read_written
  have hnl : π ≠ π_l := by
    intro he
    subst π
    have hv := hr.det hl₂
    rw [hv] at hd
    cases hd
  have hnb : π ≠ π_b := by
    intro he
    subst π
    have hv := hr.det hwb.read_written
    rw [hv] at hd
    cases hd
  rcases hwb.read_cases hr with ⟨_, hmid⟩ | ⟨Q, hπ, hnew⟩ | ⟨Q, hπ, hn, mid, hmid, hw⟩
  · obtain ⟨v₀, d₀, hsource, hd₀, hrel⟩ := hwl.reserved_ghostLeaf_origin_keys rfl
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      hmid hd
    exact ⟨π, v₀, d₀, hsource, hd₀, hrel,
      Env.WellFormed.reserved_ne_consumed hloanUnique hborrowUnique hl hb hsource hd₀ hnl hnb⟩
  · rcases hnew.single_child (Value.single_child_of_equations (e := .deref) (inner := out)
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
      ⟨hQ, he⟩ | ⟨Q', hQ, hread⟩
    · rw [← he] at hd
      cases hd
    · obtain ⟨Q₀, v₀, d₀, hsource, hd₀, hrel, _⟩ :=
        Value.reservedRecords_origin hlinks.reservedRecords hread hd
      have hs := hl.append (.cyclicResLoan rfl rfl hsource)
      have hnl₀ : π_l ++ (.loan :: Q₀) ≠ π_l := by
        intro he
        have hlen : (π_l.projs ++ (.loan :: Q₀)).length = π_l.projs.length :=
          congrArg (fun q : Path => q.projs.length) he
        simp only [List.length_append, List.length_cons] at hlen
        omega
      have hnb₀ : π_l ++ (.loan :: Q₀) ≠ π_b := by
        intro he
        have hp : Path.IsPrefix π_l (π_l ++ (.loan :: Q₀)) := ⟨rfl, ⟨_, rfl⟩⟩
        rw [he] at hp
        exact hdisj.1 hp
      exact ⟨_, v₀, d₀, hs, hd₀, ReservedDescriptor.RelR.of_rel (fun _ => trivial) hrel,
        Env.WellFormed.reserved_ne_consumed hloanUnique hborrowUnique hl hb hs hd₀ hnl₀ hnb₀⟩
  · have hrel := hw.reserved_keys (D := D) (Δ := Δ) (Γ := Γ) hn
    rw [hd] at hrel
    have hmidDesc : ∃ d₁, mid.reservedDescriptor = some d₁ ∧
        ReservedDescriptor.RelR (fun _ _ => True) D Δ Γ d₁ d := by
      generalize he : mid.reservedDescriptor = md at hrel
      cases md with
      | none => cases hrel
      | some d₁ =>
          cases hrel with
          | some hrel => exact ⟨d₁, rfl, hrel⟩
    obtain ⟨d₁, hd₁, hrel₁⟩ := hmidDesc
    obtain ⟨v₀, d₀, hsource, hd₀, hrel₀⟩ := hwl.reserved_ghostLeaf_origin_keys rfl
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
      hmid hd₁
    exact ⟨π, v₀, d₀, hsource, hd₀, hrel₀.trans_keys hrel₁,
      Env.WellFormed.reserved_ne_consumed hloanUnique hborrowUnique hl hb hsource hd₀ hnl hnb⟩

theorem Env.resolveReserved_reserved_origin_location {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω Ω₁ Ω₂ : Env} {ηs : List Lifetime} {π_l π_b π : Path} {vis : Bool} {ℓ : LoanId}
    {β₀ β_l : Lifetime} {β_b : Option Lifetime}
    {f_l f_b₀ f_b p : BC.Value} {ts_l ts_b : List BC.Value}
    {current out v : Value} {d : ReservedDescriptor}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) Ω₂)
    (hto : out.toBC = latestFuture p ts_b)
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current out)
    (hr : EnvRead Ω₂ π v) (hd : v.reservedDescriptor = some d)
    (hΩa : Ω.AnnotationsWf D Δ.toBC)
    (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) (hD : D.WellFormed) :
    ∃ π₀ v₀ d₀, EnvRead Ω π₀ v₀ ∧ v₀.reservedDescriptor = some d₀ ∧
      ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d₀ d ∧
      (π₀ = π ∨ ∃ Q R, π₀ = π_l ++ (.loan :: Q) ∧ π = π_b ++ (.deref :: R) ∧
        Read current Q v₀ ∧ Read out R v) := by
  have hbackL : BC.Subtype D Δ.toBC Γ ∅
      (Value.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs).toBC
      (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).toBC := by
    cases vis with
    | false | true => exact .refl (by simp only [Value.toBC, BC.LftVar.ofOpt_some])
  have hbackB : BC.Subtype D Δ.toBC Γ ∅
      (Value.mutBorrow ℓ β₀ β_b f_b₀ f_b out).toBC
      (Value.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b).toBC :=
    .refl (by simp only [Value.toBC, hto])
  have hb₁ := (hwl.read_disjoint hdisj).mpr hb
  have hΩ₁a : Ω₁.AnnotationsWf D Δ.toBC := hΩa.envWrite (v_n := .ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs)
      (by simpa only [Value.AnnotationsWf] using
        (show Value.AnnotationsWf D Δ.toBC (.mutLoan vis ℓ β₀ β_l f_l ts_l) from
          (hΩa hl).cyclicResLoan_mutLoan)) hwl
  rcases hwb.read_cases hr with ⟨_, hmid⟩ | ⟨Q, hπ, hnew⟩ | ⟨Q, hπ, hn, mid, hmid, hw⟩
  · obtain ⟨v₀, d₀, hsource, hd₀, hrel⟩ := hwl.reserved_ghostLeaf_origin hbackL hl rfl
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hmid hd hΩa hD hΩw
    exact ⟨π, v₀, d₀, hsource, hd₀, hrel, Or.inl rfl⟩
  · rcases hnew.single_child (Value.single_child_of_equations (e := .deref) (inner := out)
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
      ⟨hQ, he⟩ | ⟨R, hQ, hread⟩
    · rw [← he] at hd; cases hd
    · obtain ⟨Q₀, v₀, d₀, hsource, hd₀, hrel, _⟩ :=
        Value.reservedRecords_origin hlinks.reservedRecords hread hd
      have hs := hl.append (.cyclicResLoan rfl rfl hsource)
      exact ⟨π_l ++ (.loan :: Q₀), v₀, d₀, hs,
        hd₀, ReservedDescriptor.RelR.of_steps_weak hD
          (fun hc => (EnvRead.weakWellFormed_of_bindings hΩw hs).reservedCurrent hd₀ hc) hrel,
        Or.inr ⟨Q₀, R, rfl, by rw [hπ, hQ], hsource, hread⟩⟩
  · have hlocal := EnvRead.inside_from_prefix hmid hb₁ hπ
    have hrel := hw.reserved_types_transport hbackB hlocal hn (hΩ₁a hmid) hD
      (EnvRead.weakWellFormed_of_bindings (Env.resolveReserved_mid_weak hl hwl hbackL hΩw hD) hmid)
    rw [hd] at hrel
    have hmidDesc : ∃ d₁, mid.reservedDescriptor = some d₁ ∧
        ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d₁ d := by
      generalize he : mid.reservedDescriptor = md at hrel
      cases md with
      | none => cases hrel
      | some d₁ =>
          cases hrel with
          | some hrel => exact ⟨d₁, rfl, hrel⟩
    obtain ⟨d₁, hd₁, hrel₁⟩ := hmidDesc
    obtain ⟨v₀, d₀, hsource, hd₀, hrel₀⟩ := hwl.reserved_ghostLeaf_origin hbackL hl rfl
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hmid hd₁ hΩa hD hΩw
    exact ⟨π, v₀, d₀, hsource, hd₀, hrel₀.trans_types hrel₁, Or.inl rfl⟩

theorem Env.resolveReserved_reserved_target {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} {ηs : List Lifetime} {π_l π_b π : Path} {vis : Bool} {ℓ : LoanId}
    {β₀ β_l : Lifetime} {β_b : Option Lifetime}
    {f_l f_b₀ f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current out v : Value} {d : ReservedDescriptor}
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) Ω₂)
    (hto : out.toBC = latestFuture p ts_b)
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current out)
    (hr : EnvRead Ω π v) (hd : v.reservedDescriptor = some d) (hne : d.loan ≠ ℓ)
    (hΩa : Ω.AnnotationsWf D Δ.toBC)
    (hΩw : ∀ q ∈ Ω.bindings, q.2.WeakWellFormed D Δ) (hD : D.WellFormed) :
    ∃ π' v' d', EnvRead Ω₂ π' v' ∧ v'.reservedDescriptor = some d' ∧
      ReservedDescriptor.RelR (Value.CompatTransport D Δ Γ) D Δ Γ d d' := by
  classical
  have hbackL : BC.Subtype D Δ.toBC Γ ∅
      (Value.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs).toBC
      (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).toBC := by
    cases vis with
    | false => exact .refl (by simp only [Value.toBC])
    | true => exact .refl (by simp only [Value.toBC, BC.LftVar.ofOpt_some])
  have hbackB : BC.Subtype D Δ.toBC Γ ∅
      (Value.mutBorrow ℓ β₀ β_b f_b₀ f_b out).toBC
      (Value.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b).toBC :=
    .refl (by simp only [Value.toBC, hto])
  by_cases hp : Path.IsPrefix π_l π
  · have hv : v ≠ .cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current := by
      intro he
      subst v
      cases hd
      exact hne rfl
    obtain ⟨Q, hπ, hread⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hl hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hv
    obtain ⟨Q', v', d', htarget, hd', hrel, _⟩ :=
      Value.reservedRecords_target hlinks.reservedRecords hread hd
    exact ⟨π_b ++ (.deref :: Q'), v', d', hwb.read_written.append (.derefMutBorrow rfl rfl htarget),
      hd', ReservedDescriptor.RelR.of_steps_weak hD
        (fun hc => (EnvRead.weakWellFormed_of_bindings hΩw hr).reservedCurrent hd hc) hrel⟩
  · obtain ⟨mid, d₁, hmid, hd₁, hrel₁⟩ := hwl.reserved_target_outside hbackL hl hr hd hp hΩa hD hΩw
    have hid : d.loan = d₁.loan := congrArg (fun key => key.2.1) hrel₁.1
    have hn₁ : d₁.loan ≠ ℓ := fun he => hne (hid.trans he)
    have hb₁ := (hwl.read_disjoint hdisj).mpr hb
    have hΩ₁a : Ω₁.AnnotationsWf D Δ.toBC := hΩa.envWrite (v_n := .ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs)
      (by simpa only [Value.AnnotationsWf] using
        (show Value.AnnotationsWf D Δ.toBC (.mutLoan vis ℓ β₀ β_l f_l ts_l) from
          (hΩa hl).cyclicResLoan_mutLoan)) hwl
    have hv : mid ≠ .cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b := by
      intro he
      subst mid
      cases hd₁
      exact hn₁ rfl
    have hnp := EnvRead.leaf_not_prefix hb₁ hmid
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hv
    obtain ⟨v', d', htarget, hd', hrel₂⟩ := hwb.reserved_target_outside hbackB hb₁ hmid hd₁ hnp hΩ₁a hD
      (Env.resolveReserved_mid_weak hl hwl hbackL hΩw hD)
    exact ⟨π, v', d', htarget, hd', hrel₁.trans_types hrel₂⟩

theorem Env.resolveReserved_reservedPairs {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} {ηs : List Lifetime} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {β₀ β_l : Lifetime} {β_b : Option Lifetime}
    {f_l f_b₀ f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current out : Value}
    (hwf : Env.WellFormed D Δ Γ Ω true)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) Ω₂)
    (hto : out.toBC = latestFuture p ts_b)
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current out)
    (hcontents : Ω₂.CyclicContents D Δ Γ) :
    Ω₂.ReservedPairs D Δ Γ := by
  apply hwf.reservedPairs.transport_except (consumed := ℓ) (hcontent := hcontents.2)
  · intro π v d hr hd
    obtain ⟨π₀, v₀, d₀, hs, hd₀, hrel, _⟩ :=
      Env.resolveReserved_reserved_origin hwf.loanUnique hwf.borrowUnique hl hb hdisj hwl hwb hto hlinks hr hd
        (Env.AnnotationsWf.of_wellFormed hwf.bindingsWf)
        (fun q hq => (hwf.bindingsWf q hq).weak hwf.declsWf) hwf.declsWf
    exact ⟨π₀, v₀, d₀, hs, hd₀, hrel⟩
  · intro π v d hr hd hn
    exact Env.resolveReserved_reserved_target hl hb hdisj hwl hwb hto hlinks hr hd hn
      (Env.AnnotationsWf.of_wellFormed hwf.bindingsWf)
        (fun q hq => (hwf.bindingsWf q hq).weak hwf.declsWf) hwf.declsWf
  · intro π v d hr hd
    obtain ⟨π₀, v₀, d₀, hs, hd₀, hrel, hn⟩ :=
      Env.resolveReserved_reserved_origin hwf.loanUnique hwf.borrowUnique hl hb hdisj hwl hwb hto hlinks hr hd
        (Env.AnnotationsWf.of_wellFormed hwf.bindingsWf)
        (fun q hq => (hwf.bindingsWf q hq).weak hwf.declsWf) hwf.declsWf
    have hid : d₀.loan = d.loan := congrArg (fun key => key.2.1) hrel.1
    exact fun he => hn (hid.trans he)

private theorem Read.ownedBorrow_nonempty_trace {v w : Value} {P : PathElems} {k : LoanId}
    (hr : Read v P w) (hid : v.mutBorrowId = some k) (hn : P ≠ []) :
    0 < P.borrowTrace.length := by
  cases P with
  | nil => exact (hn rfl).elim
  | cons e P =>
      obtain ⟨child, hc, hi⟩ := Read.cons_iff.mp hr
      rcases Value.mutBorrowId_eq_some_iff.mp hid with
        ⟨a₀, a, q, p, current, rfl⟩ | ⟨A, b, _, p, _, c, current, rfl⟩ |
        ⟨_, a₀, a, p, ts, b₀, b, g, f, rfl⟩ | ⟨A, b₀, b, g, f, p, ts, rfl⟩
      · cases e with
        | deref => simp [PathElems.borrowTrace, PathElem.borrowTrace?]
        | var | loan | cycle | bot | field | ifThenElse => simp only [Value.childAt, reduceCtorEq] at hc
      · cases e with
        | cycle => simp [PathElems.borrowTrace, PathElem.borrowTrace?]
        | var | deref | loan | bot | field | ifThenElse => simp only [Value.childAt, reduceCtorEq] at hc
      · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp only [Value.childAt, reduceCtorEq] at hc
      · cases e with
        | var | deref | loan | cycle | bot | field | ifThenElse => simp only [Value.childAt, reduceCtorEq] at hc

private theorem Read.ownedBorrow_prefix_eq {root v w : Value} {P Q : PathElems} {k : LoanId}
    (hp : Read root P v) (hq : Read root Q w) (hid : v.mutBorrowId = some k)
    (hpre : P <+: Q) (htrace : Q.borrowTrace = P.borrowTrace) : Q = P := by
  obtain ⟨R, rfl⟩ := PathElems.isPrefix_exists_append hpre
  obtain ⟨mid, hmid, htail⟩ := hq.split
  have he := hmid.det hp
  subst mid
  by_cases hR : R = []
  · subst R
    simp
  · have hpos := htail.ownedBorrow_nonempty_trace hid hR
    have hlen := congrArg List.length htrace
    simp only [PathElems.borrowTrace_append, List.length_append] at hlen
    omega

private theorem Read.ownedBorrow_paths_eq {root v w : Value} {P Q : PathElems} {k : LoanId}
    (hp : Read root P v) (hq : Read root Q w)
    (hid : v.mutBorrowId = some k) (hid' : w.mutBorrowId = some k)
    (htrace : Q.borrowTrace = P.borrowTrace) : Q = P := by
  have hbranches := PathElems.branches_eq_of_borrowTrace_eq htrace
  rcases Read.comparable_of_branches_comparable hp hq (Or.inl (by rw [hbranches])) with hpre | hpre
  · exact hp.ownedBorrow_prefix_eq hq hid hpre htrace
  · exact (hq.ownedBorrow_prefix_eq hp hid' hpre htrace.symm).symm

private theorem SequenceLinks.reservedBorrow_origin {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {source target : Value}
    (h : SequenceLinks D Δ Γ Λ source target) {P : PathElems} {v : Value} {d : ReservedDescriptor}
    (hr : Read target P v) (hd : v.reservedDescriptor = some d) (hside : d.Side false) :
    ∃ Q w, Read source Q w ∧ w.mutBorrowId = some d.loan ∧ Q.borrowTrace = P.borrowTrace := by
  obtain ⟨Q, w, d₀, hs, hd₀, hrel, ht⟩ := Value.reservedRecords_origin h.reservedRecords hr hd
  have hi := Value.reservedDescriptor_sideId hd₀ (hrel.side hside)
  refine ⟨Q, w, hs, ?_, ht⟩
  simpa only [Value.reservedSideId, Bool.false_eq_true, ↓reduceIte] using
    hi.trans (congrArg some hrel.loan)

private theorem SequenceLinks.borrow_origin {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {source target : Value}
    (h : SequenceLinks D Δ Γ Λ source target) {P : PathElems} {v : Value} {k : LoanId}
    (hr : Read target P v) (hid : v.mutBorrowId = some k) :
    ∃ Q w, Read source Q w ∧ w.mutBorrowId = some k ∧ Q.borrowTrace = P.borrowTrace := by
  rcases Value.mutBorrowId_eq_some_iff.mp hid with
    ⟨a₀, a, q, p, current, rfl⟩ | ⟨A, b, _, p, _, c, current, rfl⟩ |
    ⟨_, a₀, a, p, ts, b₀, b, g, f, rfl⟩ | ⟨A, b₀, b, g, f, p, ts, rfl⟩
  · obtain ⟨Q, b₀, b, p₀, c₀, hs, ht⟩ := h.mutBorrowOrigins.read hr
    exact ⟨Q, _, hs, rfl, ht⟩
  · obtain ⟨Q, b₀, _, p₀, _, c₀, w₀, hs, -, ht⟩ := h.cyclicLinks.borrowOrigin hr
    exact ⟨Q, _, hs, rfl, ht⟩
  · exact h.reservedBorrow_origin hr rfl (by simp [ReservedDescriptor.Side])
  · exact h.reservedBorrow_origin hr rfl (by simp [ReservedDescriptor.Side])

private theorem SequenceLinks.borrow_unique {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {source target : Value}
    (h : SequenceLinks D Δ Γ Λ source target)
    (hu : ∀ {P Q v w k}, Read source P v → Read source Q w →
      v.mutBorrowId = some k → w.mutBorrowId = some k → Q = P)
    {P Q : PathElems} {v w : Value} {k : LoanId}
    (hp : Read target P v) (hq : Read target Q w)
    (hi : v.mutBorrowId = some k) (hi' : w.mutBorrowId = some k) : Q = P := by
  obtain ⟨P₀, v₀, hp₀, hi₀, ht₀⟩ := h.borrow_origin hp hi
  obtain ⟨Q₀, w₀, hq₀, hi₁, ht₁⟩ := h.borrow_origin hq hi'
  have he := hu hp₀ hq₀ hi₀ hi₁
  subst Q₀
  exact hp.ownedBorrow_paths_eq hq hi hi' (ht₁.symm.trans ht₀)

private theorem Write.borrowId_nonempty {source target new : Value} {P : PathElems}
    (hw : Write source P new target) (hn : P ≠ []) :
    source.mutBorrowId = target.mutBorrowId := by
  cases hw with
  | ifThenElse hs hp ht hi => subst source; subst target; rfl
  | base hp ht => exact (hn hp).elim
  | var hs hp ht hi | derefBox hs hp ht hi | derefMutBorrow hs hp ht hi
  | cyclicMutBorrow hs hp ht hi
  | virtualMutLoan hs hp ht hi | fakeMutLoan hs hp ht hi | shrLoan hs hp ht hi
  | resLoan hs hp ht hi | activatedResLoan hs hp ht hi | activatedResBorrow hs hp ht hi
  | cyclicResLoan hs hp ht hi | bot hs hp ht hi | ghost hs hp ht hi
  | fieldTuple hs hg hp ht hi | fieldAdt hs hg hp ht hi =>
      subst source; subst target
      rfl

private theorem EnvWrite.clearLoan_borrow_origin
    {Ω Ω' : Env} {π_l π : Path} {vis : Bool} {ℓ k : LoanId}
    {β₀ β_l : Lifetime} {f : BC.Value} {ts : List BC.Value} {v : Value}
    {ηs : List Lifetime} (hw : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f ts) ηs) Ω')
    (hr : EnvRead Ω' π v) (hid : v.mutBorrowId = some k) :
    ∃ previous, EnvRead Ω π previous ∧ previous.mutBorrowId = some k ∧
      ¬ Path.IsPrefix π_l π := by
  rcases hw.read_cases hr with ⟨hp, hsource⟩ | ⟨Q, hπ, hnew⟩ | ⟨Q, hπ, hn, root, hsource, hw⟩
  · exact ⟨v, hsource, hid, hp.1⟩
  · rcases hnew.ghostLeaf_value
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) with
      ⟨hQ, he⟩ | ⟨hQ, he⟩
    · rw [he] at hid
      cases hid
    · rw [he] at hid
      cases hid
  · refine ⟨root, hsource, (hw.borrowId_nonempty hn).trans hid, ?_⟩
    intro hp
    have hlen := hp.2.length_le
    have he : π_l.projs.length = (π.projs ++ Q).length := congrArg (fun p : Path => p.projs.length) hπ
    simp only [List.length_append] at he
    have hQ : Q.length = 0 := by omega
    exact hn (List.length_eq_zero_iff.mp hQ)

private theorem Env.resolveReserved_borrow_cases
    {Ω Ω₁ Ω₂ : Env} {ηs : List Lifetime} {π_l π_b π : Path} {vis : Bool} {ℓ k : LoanId}
    {β₀ β_l : Lifetime} {β_b : Option Lifetime} {f_l f_b₀ f_b : BC.Value} {ts_l : List BC.Value}
    {out v : Value}
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) Ω₂)
    (hr : EnvRead Ω₂ π v) (hid : v.mutBorrowId = some k) :
    (π = π_b ∧ v = .mutBorrow ℓ β₀ β_b f_b₀ f_b out) ∨
    (∃ previous, EnvRead Ω π previous ∧ previous.mutBorrowId = some k ∧ ¬ Path.IsPrefix π_l π) ∨
    ∃ Q, π = π_b ++ (.deref :: Q) ∧ Read out Q v := by
  rcases hwb.read_cases hr with ⟨_, hmid⟩ | ⟨Q, rfl, hnew⟩ | ⟨Q, hπ, hn, root, hmid, hw⟩
  · exact .inr (.inl (hwl.clearLoan_borrow_origin hmid hid))
  · rcases hnew.single_child (Value.single_child_of_equations (e := .deref) (inner := out)
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
      ⟨rfl, he⟩ | ⟨Q, rfl, hread⟩
    · exact .inl ⟨by
        change (⟨π_b.pos, π_b.projs ++ []⟩ : Path) = π_b
        rw [List.append_nil], he.symm⟩
    · exact .inr (.inr ⟨Q, rfl, hread⟩)
  · exact .inr (.inl (hwl.clearLoan_borrow_origin hmid ((hw.borrowId_nonempty hn).trans hid)))

theorem Env.resolveReserved_borrowUnique {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} {ηs : List Lifetime} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {β₀ β_l : Lifetime} {β_b : Option Lifetime}
    {f_l f_b₀ f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current out : Value}
    (hborrowUnique : ∀ {π π' : Path} {k : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' → v.mutBorrowId = some k → v'.mutBorrowId = some k → π' = π)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b)
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) Ω₂)
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current out) :
    ∀ {π π' k v w}, EnvRead Ω₂ π v → EnvRead Ω₂ π' w →
      v.mutBorrowId = some k → w.mutBorrowId = some k → π' = π := by
  classical
  have hsourceUnique : ∀ {P Q v w k}, Read current P v → Read current Q w →
      v.mutBorrowId = some k → w.mutBorrowId = some k → Q = P := by
    intro P Q v w k hp hq hi hi'
    have he := hborrowUnique
      (hl.append (.cyclicResLoan rfl rfl hp)) (hl.append (.cyclicResLoan rfl rfl hq)) hi hi'
    have ht := congrArg Path.projs he
    exact (List.cons.inj (List.append_cancel_left ht)).2
  have hnoOwn : ∀ {Q v}, Read out Q v → v.mutBorrowId = some ℓ → False := by
    intro Q v hr hi
    obtain ⟨Q₀, previous, hs, hid, _⟩ := hlinks.borrow_origin hr hi
    have he := hborrowUnique hb (hl.append (.cyclicResLoan rfl rfl hs)) rfl hid
    change π_l ++ (.loan :: Q₀) = π_b at he
    have hp : Path.IsPrefix π_l (π_l ++ (.loan :: Q₀)) := ⟨rfl, ⟨_, rfl⟩⟩
    rw [he] at hp
    exact hdisj.1 hp
  have hown : ∀ {π v}, EnvRead Ω₂ π v → v.mutBorrowId = some ℓ → π = π_b := by
    intro π v hr hi
    rcases Env.resolveReserved_borrow_cases hwl hwb hr hi with
      ⟨he, hv⟩ | ⟨previous, hs, hid, hn⟩ | ⟨Q, he, hread⟩
    · exact he
    · exact hborrowUnique hb hs rfl hid
    · exact (hnoOwn hread hi).elim
  intro π π' k v w hr hr' hi hi'
  by_cases hk : k = ℓ
  · subst k
    exact (hown hr' hi').trans (hown hr hi).symm
  have hcases : ∀ {π v}, EnvRead Ω₂ π v → v.mutBorrowId = some k →
      (∃ previous, EnvRead Ω π previous ∧ previous.mutBorrowId = some k ∧ ¬ Path.IsPrefix π_l π) ∨
      ∃ Q, π = π_b ++ (.deref :: Q) ∧ Read out Q v := by
    intro π v hr hi
    rcases Env.resolveReserved_borrow_cases hwl hwb hr hi with ⟨he, hv⟩ | hs | hs
    · subst v
      exact (hk (Option.some.inj hi).symm).elim
    · exact .inl hs
    · exact .inr hs
  rcases hcases hr hi with ⟨old, hs, hid, hn⟩ | ⟨P, rfl, hP⟩
  · rcases hcases hr' hi' with ⟨old', hs', hid', hn'⟩ | ⟨Q, rfl, hQ⟩
    · exact hborrowUnique hs hs' hid hid'
    · obtain ⟨Q₀, previous, hsource, howner, _⟩ := hlinks.borrow_origin hQ hi'
      have he := hborrowUnique hs (hl.append (.cyclicResLoan rfl rfl hsource)) hid howner
      change π_l ++ (.loan :: Q₀) = π at he
      have hp : Path.IsPrefix π_l (π_l ++ (.loan :: Q₀)) := ⟨rfl, ⟨_, rfl⟩⟩
      rw [he] at hp
      exact (hn hp).elim
  · rcases hcases hr' hi' with ⟨old', hs', hid', hn'⟩ | ⟨Q, rfl, hQ⟩
    · obtain ⟨P₀, previous, hsource, howner, _⟩ := hlinks.borrow_origin hP hi
      have he := hborrowUnique hs' (hl.append (.cyclicResLoan rfl rfl hsource)) hid' howner
      change π_l ++ (.loan :: P₀) = π' at he
      have hp : Path.IsPrefix π_l (π_l ++ (.loan :: P₀)) := ⟨rfl, ⟨_, rfl⟩⟩
      rw [he] at hp
      exact (hn' hp).elim
    · have he := hlinks.borrow_unique @hsourceUnique hP hQ hi hi'
      cases he
      rfl

private def loanKind : Value → Nat
  | .mutLoan .. => 1
  | .cyclicMutLoan .. => 2
  | .shrLoan .. => 3
  | .resLoan .. => 4
  | .cyclicResLoan .. => 5
  | _ => 0

private def LoanShape (kind : Nat) (k : LoanId) (v : Value) : Prop :=
  match kind with
  | 1 => ∃ vis a₀ a f ts, v = .mutLoan vis k a₀ a f ts
  | 2 => ∃ vis A a f ts, v = .cyclicMutLoan vis k A a f ts
  | 3 => ∃ vis a child, v = .shrLoan vis k a child
  | 4 => ∃ res a₀ a p child vis b₀ b f ts, v = .resLoan res k a₀ a p child vis b₀ b f ts
  | 5 => ∃ vis A b₀ b f ts child, v = .cyclicResLoan vis k A b₀ b f ts child
  | _ => False

private theorem loanShape_of_id {v : Value} {k : LoanId} (hi : v.loanId = some k) :
    LoanShape (loanKind v) k v := by
  rcases Value.loanId_eq_some_iff.mp hi with
    ⟨vis, a₀, a, f, ts, rfl⟩ | ⟨vis, A, a, f, ts, rfl⟩ | ⟨vis, a, child, rfl⟩ |
    ⟨res, a₀, a, p, child, vis, b₀, b, f, ts, rfl⟩ | ⟨vis, A, b₀, b, f, ts, child, rfl⟩
  · exact ⟨vis, a₀, a, f, ts, rfl⟩
  · exact ⟨vis, A, a, f, ts, rfl⟩
  · exact ⟨vis, a, child, rfl⟩
  · exact ⟨res, a₀, a, p, child, vis, b₀, b, f, ts, rfl⟩
  · exact ⟨vis, A, b₀, b, f, ts, child, rfl⟩

private theorem Value.loanId_mem {v : Value} {k : LoanId} (hi : v.loanId = some k) : k ∈ v.loanSet := by
  rcases Value.loanId_eq_some_iff.mp hi with
    ⟨vis, a₀, a, f, ts, rfl⟩ | ⟨vis, A, a, f, ts, rfl⟩ | ⟨vis, a, child, rfl⟩ |
    ⟨res, a₀, a, p, child, vis, b₀, b, f, ts, rfl⟩ | ⟨vis, A, b₀, b, f, ts, child, rfl⟩
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]
  · simp [Value.loanSet, Value.loans]

private theorem SequenceLinks.loan_origin {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {source target : Value}
    (h : SequenceLinks D Δ Γ Λ source target) {P : PathElems} {v : Value} {k : LoanId}
    (hr : Read target P v) (hi : v.loanId = some k) :
    (∃ Q w, Read source Q w ∧ w.loanId = some k ∧ loanKind w = loanKind v ∧
      Q.branches = P.branches) ∨ (loanKind v = 3 ∧ k ∉ Λ) := by
  rcases Value.loanId_eq_some_iff.mp hi with
    ⟨vis, a₀, a, f, ts, rfl⟩ | ⟨vis, A, a, f, ts, rfl⟩ | ⟨vis, a, child, rfl⟩ |
    ⟨res, a₀, a, p, child, vis, b₀, b, f, ts, rfl⟩ | ⟨vis, A, b₀, b, f, ts, child, rfl⟩
  · obtain ⟨Q, vis₀, a₁, ts₀, hs, ht, _, _⟩ := h.mutLoanOrigins.read hr
    exact .inl ⟨Q, _, hs, rfl, rfl, ht⟩
  · obtain ⟨Q, vis₀, a₁, ts₀, hs, ht⟩ := h.cyclicLinks.loanOrigin hr
    exact .inl ⟨Q, _, hs, rfl, rfl, ht⟩
  · rcases h.sharedLoanOriginsOrFresh.read hr with ⟨Q, vis₀, b, c, hs, ht⟩ | hfresh
    · exact .inl ⟨Q, _, hs, rfl, rfl, ht⟩
    · exact .inr ⟨rfl, hfresh⟩
  · obtain ⟨Q, w, d₀, hs, hd, hrel, ht⟩ := Value.reservedRecords_origin h.reservedRecords hr rfl
    have hk : d₀.key = (0, k, [a₀, b₀], f, ∅) := hrel.1
    rw [d₀.eq_of_key hk (optionRel_eq_none_right hrel.2.2)] at hd
    obtain ⟨res₀, a₁, c₀, vis₀, b₁, ts₀, rfl⟩ := Value.reservedDescriptor_resLoan hd
    exact .inl ⟨Q, _, hs, rfl, rfl, PathElems.branches_eq_of_borrowTrace_eq ht⟩
  · obtain ⟨Q, w, d₀, hs, hd, hrel, ht⟩ := Value.reservedRecords_origin h.reservedRecords hr rfl
    have hk : d₀.key = (2, k, [b₀], f, _) := hrel.1
    obtain ⟨c₀, hc₀, -⟩ := optionRel_exists_right hrel.2.2
    rw [d₀.eq_of_key hk hc₀] at hd
    obtain ⟨vis₀, b₁, ts₀, rfl, _⟩ := Value.reservedDescriptor_cyclicResLoan hd
    exact .inl ⟨Q, _, hs, rfl, rfl, PathElems.branches_eq_of_borrowTrace_eq ht⟩

private theorem SequenceLinks.reserved_loan_unique {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {source target : Value}
    (h : SequenceLinks D Δ Γ Λ source target)
    (hu : ∀ {P Q v w k}, Read source P v → Read source Q w →
      v.loanId = some k → w.loanId = some k → Q = P)
    {P Q : PathElems} {v w : Value} {d e : ReservedDescriptor}
    (hp : Read target P v) (hq : Read target Q w)
    (hd : v.reservedDescriptor = some d) (he : w.reservedDescriptor = some e)
    (hdside : d.Side true) (heside : e.Side true) (hid : d.loan = e.loan) : Q = P := by
  obtain ⟨i, hi, hei⟩ := List.mem_iff_getElem.mp (hp.reservedRecords_mem hd)
  obtain ⟨j, hj, hej⟩ := List.mem_iff_getElem.mp (hq.reservedRecords_mem he)
  have hi₀ : i < source.reservedRecords.length := by rw [h.reservedRecords.length_eq]; exact hi
  have hj₀ : j < source.reservedRecords.length := by rw [h.reservedRecords.length_eq]; exact hj
  have hri := h.reservedRecords.get hi₀ hi
  have hrj := h.reservedRecords.get hj₀ hj
  simp only [List.get_eq_getElem] at hri hrj
  rw [hei] at hri
  rw [hej] at hrj
  obtain ⟨s, hs, hds⟩ := Value.reservedRecords_read (v := source)
    (P := source.reservedRecords[i].1) (d := source.reservedRecords[i].2) (List.getElem_mem hi₀)
  obtain ⟨t, ht, hdt⟩ := Value.reservedRecords_read (v := source)
    (P := source.reservedRecords[j].1) (d := source.reservedRecords[j].2) (List.getElem_mem hj₀)
  have his : s.loanId = some d.loan := by
    simpa only [Value.reservedSideId, ↓reduceIte] using
      (Value.reservedDescriptor_sideId hds (hri.2.side hdside)).trans (congrArg some hri.2.loan)
  have hit : t.loanId = some d.loan := by
    simpa only [Value.reservedSideId, ↓reduceIte] using
      (Value.reservedDescriptor_sideId hdt (hrj.2.side heside)).trans (congrArg some (hrj.2.loan.trans hid.symm))
  have hpaths := hu hs ht his hit
  have hij : j = i := Value.reservedRecords_index_eq hpaths
  subst j
  exact congrArg Prod.fst (hej.symm.trans hei)

private theorem Read.leaf_paths_eq {root v w : Value} {P Q : PathElems}
    (hp : Read root P v) (hq : Read root Q w)
    (hv : ∀ e, v.childAt e = none) (hw : ∀ e, w.childAt e = none)
    (hbranches : Q.branches = P.branches) : Q = P := by
  rcases Read.comparable_of_branches_comparable hp hq (Or.inl (by rw [hbranches])) with hpre | hpre
  · obtain ⟨R, rfl⟩ := PathElems.isPrefix_exists_append hpre
    obtain ⟨mid, hm, ht⟩ := hq.split
    have he := hm.det hp
    subst mid
    obtain ⟨rfl, _⟩ := ht.leaf_value hv
    simp
  · obtain ⟨R, rfl⟩ := PathElems.isPrefix_exists_append hpre
    obtain ⟨mid, hm, ht⟩ := hp.split
    have he := hm.det hq
    subst mid
    obtain ⟨rfl, _⟩ := ht.leaf_value hw
    simp

private theorem SequenceLinks.loan_unique {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {source target : Value}
    (h : SequenceLinks D Δ Γ Λ source target)
    (hu : ∀ {P Q v w k}, Read source P v → Read source Q w →
      v.loanId = some k → w.loanId = some k → Q = P)
    (hm : ∀ {P v k}, Read source P v → v.loanId = some k → k ∈ Λ)
    (hshared : target.SharedLoanUnique)
    {P Q : PathElems} {v w : Value} {k : LoanId}
    (hp : Read target P v) (hq : Read target Q w)
    (hi : v.loanId = some k) (hi' : w.loanId = some k) : Q = P := by
  rcases h.loan_origin hp hi with ⟨P₀, v₀, hp₀, hi₀, hk₀, hb₀⟩ | ⟨hk₀, hf₀⟩
  · rcases h.loan_origin hq hi' with ⟨Q₀, w₀, hq₀, hi₁, hk₁, hb₁⟩ | ⟨hk₁, hf₁⟩
    · have he := hu hp₀ hq₀ hi₀ hi₁
      subst Q₀
      have hvw := hp₀.det hq₀
      subst w₀
      have hk : loanKind v = loanKind w := hk₀.symm.trans hk₁
      have hbranches : Q.branches = P.branches := hb₁.symm.trans hb₀
      have hwshape := loanShape_of_id hi'
      rw [← hk] at hwshape
      rcases Value.loanId_eq_some_iff.mp hi with
        ⟨vis, a₀, a, f, ts, rfl⟩ | ⟨vis, A, a, f, ts, rfl⟩ | ⟨vis, a, child, rfl⟩ |
        ⟨res, a₀, a, p, child, vis, b₀, b, f, ts, rfl⟩ | ⟨vis, A, b₀, b, f, ts, child, rfl⟩
      · obtain ⟨vis', a₀', a', f', ts', rfl⟩ := hwshape
        exact hp.leaf_paths_eq hq
          (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hbranches
      · obtain ⟨vis', A', a', f', ts', rfl⟩ := hwshape
        exact hp.leaf_paths_eq hq
          (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hbranches
      · obtain ⟨vis', a', child', rfl⟩ := hwshape
        exact hshared hp hq
      · obtain ⟨res', a₀', a', p', child', vis', b₀', b', f', ts', rfl⟩ := hwshape
        exact h.reserved_loan_unique @hu hp hq rfl rfl
          (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl
      · obtain ⟨vis', A', b₀', b', f', ts', child', rfl⟩ := hwshape
        exact h.reserved_loan_unique @hu hp hq rfl rfl
          (by simp [ReservedDescriptor.Side]) (by simp [ReservedDescriptor.Side]) rfl
    · exact (hf₁ (hm hp₀ hi₀)).elim
  · rcases h.loan_origin hq hi' with ⟨Q₀, w₀, hq₀, hi₁, hk₁, hb₁⟩ | ⟨hk₁, hf₁⟩
    · exact (hf₀ (hm hq₀ hi₁)).elim
    · have hvshape := loanShape_of_id hi
      have hwshape := loanShape_of_id hi'
      rw [hk₀] at hvshape
      rw [hk₁] at hwshape
      obtain ⟨vis, a, child, rfl⟩ := hvshape
      obtain ⟨vis', a', child', rfl⟩ := hwshape
      exact hshared hp hq

private theorem Write.loanId_nonempty {source target new : Value} {P : PathElems}
    (hw : Write source P new target) (hn : P ≠ []) : source.loanId = target.loanId := by
  cases hw with
  | ifThenElse hs hp ht hi => subst source; subst target; rfl
  | base hp ht => exact (hn hp).elim
  | var hs hp ht hi | derefBox hs hp ht hi | derefMutBorrow hs hp ht hi
  | cyclicMutBorrow hs hp ht hi
  | virtualMutLoan hs hp ht hi | fakeMutLoan hs hp ht hi | shrLoan hs hp ht hi
  | resLoan hs hp ht hi | activatedResLoan hs hp ht hi | activatedResBorrow hs hp ht hi
  | cyclicResLoan hs hp ht hi | bot hs hp ht hi | ghost hs hp ht hi
  | fieldTuple hs hg hp ht hi | fieldAdt hs hg hp ht hi =>
      subst source; subst target
      rfl

theorem EnvWrite.clearLoan_loan_cases
    {Ω Ω' : Env} {π_l π : Path} {vis : Bool} {ℓ k : LoanId}
    {β₀ β_l : Lifetime} {f : BC.Value} {ts : List BC.Value} {v : Value}
    {ηs : List Lifetime} (hw : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f ts) ηs) Ω')
    (hr : EnvRead Ω' π v) (hid : v.loanId = some k) :
    (π = π_l ++ [PathElem.loan] ∧ v = .mutLoan vis ℓ β₀ β_l f ts) ∨
      ∃ previous, EnvRead Ω π previous ∧ previous.loanId = some k ∧ ¬ Path.IsPrefix π_l π := by
  rcases hw.read_cases hr with ⟨hp, hsource⟩ | ⟨Q, rfl, hnew⟩ | ⟨Q, hπ, hn, root, hsource, hw⟩
  · exact .inr ⟨v, hsource, hid, hp.1⟩
  · rcases hnew.ghostLeaf_value
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) with
      ⟨hQ, he⟩ | ⟨rfl, he⟩
    · rw [he] at hid
      cases hid
    · exact .inl ⟨rfl, he⟩
  · refine .inr ⟨root, hsource, (hw.loanId_nonempty hn).trans hid, ?_⟩
    intro hp
    have hlen := hp.2.length_le
    have he : π_l.projs.length = (π.projs ++ Q).length := congrArg (fun p : Path => p.projs.length) hπ
    simp only [List.length_append] at he
    have hQ : Q.length = 0 := by omega
    exact hn (List.length_eq_zero_iff.mp hQ)

private theorem Env.resolveReserved_loan_cases
    {Ω Ω₁ Ω₂ : Env} {ηs : List Lifetime} {π_l π_b π : Path} {vis : Bool} {ℓ k : LoanId}
    {β₀ β_l : Lifetime} {β_b : Option Lifetime} {f_l f_b₀ f_b : BC.Value} {ts_l : List BC.Value}
    {out v : Value} (hdisj : Path.Disjoint π_l π_b)
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) Ω₂)
    (hr : EnvRead Ω₂ π v) (hid : v.loanId = some k) :
    (π = π_l ++ [PathElem.loan] ∧ v = .mutLoan vis ℓ β₀ β_l f_l ts_l) ∨
    (∃ previous, EnvRead Ω π previous ∧ previous.loanId = some k ∧ ¬ Path.IsPrefix π_l π) ∨
    ∃ Q, π = π_b ++ (.deref :: Q) ∧ Read out Q v := by
  rcases hwb.read_cases hr with ⟨_, hmid⟩ | ⟨Q, rfl, hnew⟩ | ⟨Q, hπ, hn, root, hmid, hw⟩
  · rcases hwl.clearLoan_loan_cases hmid hid with hown | hold
    · exact .inl hown
    · exact .inr (.inl hold)
  · rcases hnew.single_child (Value.single_child_of_equations (e := .deref) (inner := out)
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
      ⟨hQ, he⟩ | ⟨Q, rfl, hread⟩
    · rw [← he] at hid
      cases hid
    · exact .inr (.inr ⟨Q, rfl, hread⟩)
  · rcases hwl.clearLoan_loan_cases hmid ((hw.loanId_nonempty hn).trans hid) with
      ⟨he, hv⟩ | hold
    · have hp : Path.IsPrefix π (π ++ Q) := ⟨rfl, ⟨_, rfl⟩⟩
      rw [← hπ, he] at hp
      exact (hdisj.1 ⟨hp.1, (List.prefix_append _ _).trans hp.2⟩).elim
    · exact .inr (.inl hold)

theorem Env.resolveReserved_loanUnique {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω₁ Ω₂ : Env} {ηs : List Lifetime} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {β₀ β_l : Lifetime} {β_b : Option Lifetime}
    {f_l f_b₀ f_b : BC.Value} {ts_l views : List BC.Value} {current out : Value}
    (hloanUnique : ∀ {π π' : Path} {k : LoanId} {v v' : Value},
      EnvRead Ω π v → EnvRead Ω π' v' → v.loanId = some k → v'.loanId = some k → π' = π)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hdisj : Path.Disjoint π_l π_b)
    (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) ηs) Ω₁)
    (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b₀ f_b out) Ω₂)
    {Αs : BC.LftSet} (hsequence : subtypedValSequence D Δ (.ext Γ) Αs Ω.loanSet current views out)
    (hlinks : SequenceLinks D Δ Γ Ω.loanSet current out) :
    ∀ {π π' k v w}, EnvRead Ω₂ π v → EnvRead Ω₂ π' w →
      v.loanId = some k → w.loanId = some k → π' = π := by
  classical
  have hsourceUnique : ∀ {P Q v w k}, Read current P v → Read current Q w →
      v.loanId = some k → w.loanId = some k → Q = P := by
    intro P Q v w k hp hq hi hi'
    have he := hloanUnique
      (hl.append (.cyclicResLoan rfl rfl hp)) (hl.append (.cyclicResLoan rfl rfl hq)) hi hi'
    exact (List.cons.inj (List.append_cancel_left (congrArg Path.projs he))).2
  have hsourceMem : ∀ {P v k}, Read current P v → v.loanId = some k → k ∈ Ω.loanSet := by
    intro P v k hp hi
    exact (hl.append (.cyclicResLoan rfl rfl hp)).loanSet_subset (Value.loanId_mem hi)
  have hsourceShared : current.SharedLoanUnique := by
    intro P Q vis vis' k a a' v v' hp hq
    exact hsourceUnique hp hq rfl rfl
  have htargetShared : out.SharedLoanUnique := hsequence.sharedLoanUnique @hsourceShared
  have hownMem : ℓ ∈ Ω.loanSet :=
    hl.loanSet_subset (Value.loanId_mem (v := .cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current) rfl)
  have hnoOwn : ∀ {Q v}, Read out Q v → v.loanId = some ℓ → False := by
    intro Q v hr hi
    rcases hlinks.loan_origin hr hi with ⟨Q₀, previous, hs, hid, hk, ht⟩ | ⟨hk, hf⟩
    · have he := hloanUnique hl (hl.append (.cyclicResLoan rfl rfl hs)) rfl hid
      have hlen : (π_l.projs ++ (.loan :: Q₀)).length = π_l.projs.length :=
        congrArg (fun p : Path => p.projs.length) he
      simp only [List.length_append, List.length_cons] at hlen
      omega
    · exact hf hownMem
  have hown : ∀ {π v}, EnvRead Ω₂ π v → v.loanId = some ℓ → π = π_l ++ [PathElem.loan] := by
    intro π v hr hi
    rcases Env.resolveReserved_loan_cases hdisj hwl hwb hr hi with
      ⟨he, hv⟩ | ⟨previous, hs, hid, hn⟩ | ⟨Q, he, hread⟩
    · exact he
    · have he := hloanUnique hl hs rfl hid
      subst he
      exact (hn ⟨rfl, List.prefix_rfl⟩).elim
    · exact (hnoOwn hread hi).elim
  intro π π' k v w hr hr' hi hi'
  by_cases hk : k = ℓ
  · subst k
    exact (hown hr' hi').trans (hown hr hi).symm
  have hcases : ∀ {π v}, EnvRead Ω₂ π v → v.loanId = some k →
      (∃ previous, EnvRead Ω π previous ∧ previous.loanId = some k ∧ ¬ Path.IsPrefix π_l π) ∨
      ∃ Q, π = π_b ++ (.deref :: Q) ∧ Read out Q v := by
    intro π v hr hi
    rcases Env.resolveReserved_loan_cases hdisj hwl hwb hr hi with ⟨he, hv⟩ | hs | hs
    · subst v
      exact (hk (Option.some.inj hi).symm).elim
    · exact .inl hs
    · exact .inr hs
  rcases hcases hr hi with ⟨old, hs, hid, hn⟩ | ⟨P, rfl, hP⟩
  · rcases hcases hr' hi' with ⟨old', hs', hid', hn'⟩ | ⟨Q, rfl, hQ⟩
    · exact hloanUnique hs hs' hid hid'
    · rcases hlinks.loan_origin hQ hi' with ⟨Q₀, previous, hsource, howner, hkind, htrace⟩ | ⟨hkind, hfresh⟩
      · have he := hloanUnique hs (hl.append (.cyclicResLoan rfl rfl hsource)) hid howner
        change π_l ++ (.loan :: Q₀) = π at he
        have hp : Path.IsPrefix π_l (π_l ++ (.loan :: Q₀)) := ⟨rfl, ⟨_, rfl⟩⟩
        rw [he] at hp
        exact (hn hp).elim
      · exact (hfresh (hs.loanSet_subset (Value.loanId_mem hid))).elim
  · rcases hcases hr' hi' with ⟨old', hs', hid', hn'⟩ | ⟨Q, rfl, hQ⟩
    · rcases hlinks.loan_origin hP hi with ⟨P₀, previous, hsource, howner, hkind, htrace⟩ | ⟨hkind, hfresh⟩
      · have he := hloanUnique hs' (hl.append (.cyclicResLoan rfl rfl hsource)) hid' howner
        change π_l ++ (.loan :: P₀) = π' at he
        have hp : Path.IsPrefix π_l (π_l ++ (.loan :: P₀)) := ⟨rfl, ⟨_, rfl⟩⟩
        rw [he] at hp
        exact (hn' hp).elim
      · exact (hfresh (hs'.loanSet_subset (Value.loanId_mem hid'))).elim
    · have he := hlinks.loan_unique @hsourceUnique @hsourceMem htargetShared hP hQ hi hi'
      cases he
      rfl

theorem Env.resolveReserved_current_absent {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId} {β₀ β_l : Lifetime}
    {β_b : Option Lifetime} {f_l f_b₀ f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current : Value}
    (hwf : Env.WellFormed D Δ Γ Ω true)
    (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
    (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b₀ f_b p ts_b))
    (hdisj : Path.Disjoint π_l π_b) :
    ∀ {P v d}, Read current P v → v.reservedDescriptor = some d → d.loan ≠ ℓ := by
  intro P v d hr hd
  have hs := hl.append (.cyclicResLoan rfl rfl hr)
  have hnl : π_l ++ (.loan :: P) ≠ π_l := by
    intro he
    have hlen : (π_l.projs ++ (.loan :: P)).length = π_l.projs.length :=
      congrArg (fun p : Path => p.projs.length) he
    simp only [List.length_append, List.length_cons] at hlen
    omega
  have hnb : π_l ++ (.loan :: P) ≠ π_b := by
    intro he
    have hp : Path.IsPrefix π_l (π_l ++ (.loan :: P)) := ⟨rfl, ⟨_, rfl⟩⟩
    rw [he] at hp
    exact hdisj.1 hp
  exact Env.WellFormed.reserved_ne_consumed hwf.loanUnique hwf.borrowUnique hl hb hs hd hnl hnb

theorem Write.ownedBorrowId_eq_of_nonempty {source target new : Value} {P : PathElems}
    (hw : Write source P new target) (hn : P ≠ []) :
    source.mutBorrowId = target.mutBorrowId :=
  hw.borrowId_nonempty hn

theorem Write.ownedLoanId_eq_of_nonempty {source target new : Value} {P : PathElems}
    (hw : Write source P new target) (hn : P ≠ []) : source.loanId = target.loanId :=
  hw.loanId_nonempty hn

theorem Value.loanId_mem_loanSet {v : Value} {k : LoanId}
    (hi : v.loanId = some k) : k ∈ v.loanSet := Value.loanId_mem hi

theorem SequenceLinks.ownedBorrow_origin {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {source target : Value}
    (h : SequenceLinks D Δ Γ Λ source target) {P : PathElems} {v : Value} {k : LoanId}
    (hr : Read target P v) (hid : v.mutBorrowId = some k) :
    ∃ Q w, Read source Q w ∧ w.mutBorrowId = some k ∧ Q.borrowTrace = P.borrowTrace :=
  h.borrow_origin hr hid

theorem EnvRead.ownedBorrow_paths_eq_of_trace {Ω : Env} {π π' : Path}
    {v w : Value} {k : LoanId}
    (hp : EnvRead Ω π v) (hq : EnvRead Ω π' w)
    (hi : v.mutBorrowId = some k) (hi' : w.mutBorrowId = some k)
    (hpos : π.pos = π'.pos) (htrace : π'.projs.borrowTrace = π.projs.borrowTrace) : π' = π := by
  obtain ⟨pos, P⟩ := π
  obtain ⟨pos', Q⟩ := π'
  change pos = pos' at hpos
  subst pos'
  cases hp with
  | @base source hl hp =>
      cases hq with
      | @base source' hl' hq =>
          have he := Option.some.inj (hl.symm.trans hl')
          subst source'
          have he := hp.ownedBorrow_paths_eq hq hi hi' htrace
          change Q = P at he
          subst Q
          rfl

theorem SequenceLinks.ownedLoan_origin {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {source target : Value}
    (h : SequenceLinks D Δ Γ Λ source target) {P : PathElems} {v : Value} {k : LoanId}
    (hr : Read target P v) (hi : v.loanId = some k) :
    (∃ Q w, Read source Q w ∧ w.loanId = some k) ∨ k ∉ Λ := by
  rcases h.loan_origin hr hi with ⟨Q, w, hr, hi, hk, ht⟩ | ⟨hk, hf⟩
  · exact .inl ⟨Q, w, hr, hi⟩
  · exact .inr hf

theorem SequenceLinks.ownedLoan_unique {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Λ : Finset LoanId} {source target : Value}
    (h : SequenceLinks D Δ Γ Λ source target)
    (hu : ∀ {P Q v w k}, Read source P v → Read source Q w →
      v.loanId = some k → w.loanId = some k → Q = P)
    (hm : ∀ {P v k}, Read source P v → v.loanId = some k → k ∈ Λ)
    (hshared : target.SharedLoanUnique)
    {P Q : PathElems} {v w : Value} {k : LoanId}
    (hp : Read target P v) (hq : Read target Q w)
    (hi : v.loanId = some k) (hi' : w.loanId = some k) : Q = P :=
  h.loan_unique hu hm hshared hp hq hi hi'

end BorrowCheck.LLBCA

end
