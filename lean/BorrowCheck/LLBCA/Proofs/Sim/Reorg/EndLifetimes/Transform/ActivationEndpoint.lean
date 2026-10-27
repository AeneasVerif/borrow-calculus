module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedActivateShared

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The part of a loan or borrow an activation must keep: the value with its retained value
    replaced by its BC image, together with the hidden lifetimes of the retained value. -/
def Value.activationEndpoint : Value → Option (Value × Multiset Lifetime)
  | v@(.mutLoan ..) | v@(.cyclicMutLoan ..) | v@(.resBorrow ..) | v@(.cyclicResBorrow ..) =>
      some (v, 0)
  | .mutBorrow k a₀ a p₀ p c => some (.mutBorrow k a₀ a p₀ p (.bot none c.toBC), c.hiddenOf)
  | .cyclicMutBorrow k Α_c a p₀ p t₀ t c =>
      some (.cyclicMutBorrow k Α_c a p₀ p t₀ t (.bot none c.toBC), c.hiddenOf)
  | .shrLoan vis k a c => some (.shrLoan vis k a (.bot none c.toBC), c.hiddenOf)
  | .resLoan res k a₀ a p c vis b₀ b f ts =>
      some (.resLoan res k a₀ a p (.bot none c.toBC) vis b₀ b f ts, c.hiddenOf)
  | .cyclicResLoan vis k Α_c b₀ b f ts c =>
      some (.cyclicResLoan vis k Α_c b₀ b f ts (.bot none c.toBC), c.hiddenOf)
  | _ => none

/-- Lean-only: the activation endpoint without its hidden lifetimes. -/
def Value.activationShape (v : Value) : Option Value := v.activationEndpoint.map Prod.fst

/-- Lean-only: `new` has the activation endpoint of `old` up to a growth of its hidden
    lifetimes (the paired-loan conditions only need the typing of the content, which is
    monotone in the hidden lifetimes, `HasType.map`). -/
def Value.EndpointGrows (old new : Value) : Prop :=
  old.activationShape = new.activationShape ∧
    (old.activationEndpoint ≠ none → old.hiddenOf ≤ new.hiddenOf)

theorem Value.EndpointGrows.refl (v : Value) : Value.EndpointGrows v v :=
  ⟨rfl, fun _ => le_refl _⟩

theorem Write.activationEndpoint_eq {source target old new : Value} {P : PathElems}
    (hw : Write source P new target) (hr : Read source P old)
    (hto : new.toBC = old.toBC) (hhid : new.hiddenAdt = old.hiddenAdt)
    (hret : new.retained = old.retained) (hn : P ≠ []) :
    target.activationEndpoint = source.activationEndpoint := by
  cases hw with
  | ifThenElse hs hp ht hi => subst source; subst target; rfl
  | base hp ht => exact (hn hp).elim
  | derefMutBorrow hs hp ht hi | cyclicMutBorrow hs hp ht hi
  | shrLoan hs hp ht hi | resLoan hs hp ht hi | cyclicResLoan hs hp ht hi =>
      subst_vars
      simp only [Value.activationEndpoint, hi.toBC_congr (hr.after_child rfl) hto,
        hi.hiddenOf_congr (hr.after_child rfl) hhid hret]
  | var hs hp ht hi | derefBox hs hp ht hi
  | virtualMutLoan hs hp ht hi | fakeMutLoan hs hp ht hi
  | activatedResBorrow hs hp ht hi | activatedResLoan hs hp ht hi | bot hs hp ht hi
  | fieldTuple hs hg hp ht hi | fieldAdt hs hg hp ht hi | ghost hs hp ht hi =>
      subst source
      subst target
      rfl

theorem Value.activationEndpoint_loanId {v w : Value}
    (he : v.activationShape = w.activationShape) : v.loanId = w.loanId := by
  have project : ∀ v : Value, (v.activationShape.bind (fun e => e.loanId)) = v.loanId := by
    intro v
    cases v with
    | ifThenElse => rfl
    | lit | var | tuple | box | adt | bot | mutLoan | mutBorrow | deadMutBorrow
    | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
    | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
    | activatedResLoan | cyclicResLoan | fnPtr | ghost => rfl
  rw [← project v, ← project w, he]

theorem Value.activationEndpoint_borrowId {v w : Value}
    (he : v.activationShape = w.activationShape) : v.mutBorrowId = w.mutBorrowId := by
  have project : ∀ v : Value, (v.activationShape.bind (fun e => e.mutBorrowId)) = v.mutBorrowId := by
    intro v
    cases v with
    | ifThenElse => rfl
    | lit | var | tuple | box | adt | bot | mutLoan | mutBorrow | deadMutBorrow
    | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
    | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
    | activatedResLoan | cyclicResLoan | fnPtr | ghost => rfl
  rw [← project v, ← project w, he]

/-- Equal activation endpoints have the same hidden lifetimes. -/
theorem Value.activationEndpoint_hiddenOf {v w : Value}
    (he : v.activationEndpoint = w.activationEndpoint) (hw : w.activationEndpoint ≠ none) :
    v.hiddenOf = w.hiddenOf := by
  have project : ∀ v : Value, v.activationEndpoint ≠ none →
      v.activationEndpoint.map Prod.snd = some v.hiddenOf := by
    intro v hv
    cases v with
    | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow | mutBorrow | cyclicMutBorrow
    | shrLoan | resLoan | cyclicResLoan =>
        simp only [Value.activationEndpoint, Option.map_some, Value.hiddenOf, Value.hiddenAdt,
          Value.retained, Finset.empty_val, add_zero]
    | ifThenElse | lit | var | tuple | box | adt | bot | deadMutBorrow | virtualMutLoan
    | fakeMutLoan | shrBorrow | deadShrBorrow | activatedResBorrow | activatedResLoan | fnPtr | ghost =>
        exact (hv rfl).elim
  have hv : v.activationEndpoint ≠ none := he ▸ hw
  exact Option.some.inj ((project v hv).symm.trans (he ▸ project w hw))

theorem Value.EndpointGrows.of_eq {old new : Value}
    (he : old.activationEndpoint = new.activationEndpoint) : Value.EndpointGrows old new :=
  ⟨by simp only [Value.activationShape, he],
    fun hn => (Value.activationEndpoint_hiddenOf he (he ▸ hn)).le⟩

/-- A write keeping the BC image and the ADT hidden lists of the replaced subvalue, and growing
    its retained lists, grows the activation endpoint of every strict ancestor. -/
theorem Write.activationEndpoint_grows {source target old new : Value} {P : PathElems}
    (hw : Write source P new target) (hr : Read source P old)
    (hto : new.toBC = old.toBC) (hhid : new.hiddenAdt = old.hiddenAdt)
    (hret : old.retained ≤ new.retained) (hn : P ≠ []) :
    Value.EndpointGrows source target := by
  refine ⟨?_, fun _ => hw.hiddenOf_mono hr (by rw [hhid]) hret⟩
  cases hw with
  | ifThenElse hs hp ht hi => subst source; subst target; rfl
  | base hp ht => exact (hn hp).elim
  | derefMutBorrow hs hp ht hi | cyclicMutBorrow hs hp ht hi
  | shrLoan hs hp ht hi | resLoan hs hp ht hi | cyclicResLoan hs hp ht hi =>
      subst_vars
      simp only [Value.activationShape, Value.activationEndpoint, Option.map_some,
        hi.toBC_congr (hr.after_child rfl) hto]
  | var hs hp ht hi | derefBox hs hp ht hi
  | virtualMutLoan hs hp ht hi | fakeMutLoan hs hp ht hi
  | activatedResBorrow hs hp ht hi | activatedResLoan hs hp ht hi | bot hs hp ht hi
  | fieldTuple hs hg hp ht hi | fieldAdt hs hg hp ht hi | ghost hs hp ht hi =>
      subst source
      subst target
      rfl

theorem Value.activationEndpoint_mutLoan {v : Value} {vis : Bool} {k : LoanId}
    {a₀ a : Lifetime} {f : BC.Value} {ts : List BC.Value}
    (he : v.activationShape = (Value.mutLoan vis k a₀ a f ts).activationShape) :
    v = .mutLoan vis k a₀ a f ts := by
  cases v with
  | ifThenElse => cases he
  | mutLoan => exact Option.some.inj he
  | lit | var | tuple | box | adt | bot | mutBorrow | deadMutBorrow
  | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
  | activatedResLoan | cyclicResLoan | fnPtr | ghost => simp only [activationShape, activationEndpoint, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at he

theorem Value.activationEndpoint_mutBorrow {v c : Value} {k : LoanId}
    {a₀ : Lifetime} {a : Option Lifetime} {p₀ p : BC.Value}
    (he : v.activationShape = (Value.mutBorrow k a₀ a p₀ p c).activationShape) :
    ∃ c', v = .mutBorrow k a₀ a p₀ p c' ∧ c'.toBC = c.toBC := by
  cases v with
  | ifThenElse => cases he
  | mutBorrow =>
      simp only [activationShape, activationEndpoint, Option.map_some, Option.some.injEq,
        Value.mutBorrow.injEq, Value.bot.injEq, true_and] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hc⟩ := he
      exact ⟨_, rfl, hc⟩
  | lit | var | tuple | box | adt | bot | mutLoan | deadMutBorrow
  | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
  | activatedResLoan | cyclicResLoan | fnPtr | ghost => simp only [activationShape, activationEndpoint, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at he

theorem Value.activationEndpoint_cyclicMutLoan {v : Value} {vis : Bool} {k : LoanId}
    {a : Option Lifetime} {f : BC.Value} {ts : List BC.Value}
    (he : v.activationShape = (Value.cyclicMutLoan vis k Α_c a f ts).activationShape) :
    v = .cyclicMutLoan vis k Α_c a f ts := by
  cases v with
  | ifThenElse => cases he
  | cyclicMutLoan => exact Option.some.inj he
  | lit | var | tuple | box | adt | bot | mutLoan | mutBorrow | deadMutBorrow
  | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
  | activatedResLoan | cyclicResLoan | fnPtr | ghost => simp only [activationShape, activationEndpoint, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at he

theorem Value.activationEndpoint_cyclicMutBorrow {v c : Value} {k : LoanId}
    {a : Option Lifetime} {p₀ p t₀ t : BC.Value}
    (he : v.activationShape = (Value.cyclicMutBorrow k Α_c a p₀ p t₀ t c).activationShape) :
    ∃ c', v = .cyclicMutBorrow k Α_c a p₀ p t₀ t c' ∧ c'.toBC = c.toBC := by
  cases v with
  | ifThenElse => cases he
  | cyclicMutBorrow =>
      simp only [activationShape, activationEndpoint, Option.map_some, Option.some.injEq,
        Value.cyclicMutBorrow.injEq, Value.bot.injEq, true_and] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc⟩ := he
      exact ⟨_, rfl, hc⟩
  | lit | var | tuple | box | adt | bot | mutLoan | mutBorrow | deadMutBorrow
  | cyclicMutLoan | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
  | activatedResLoan | cyclicResLoan | fnPtr | ghost => simp only [activationShape, activationEndpoint, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at he

theorem Value.activationEndpoint_resLoan {v c : Value} {res vis : Bool} {k : LoanId}
    {a₀ b₀ : Lifetime} {b a : Option Lifetime} {p f : BC.Value} {ts : List BC.Value}
    (he : v.activationShape = (Value.resLoan res k a₀ a p c vis b₀ b f ts).activationShape) :
    ∃ c', v = .resLoan res k a₀ a p c' vis b₀ b f ts ∧ c'.toBC = c.toBC := by
  cases v with
  | ifThenElse => cases he
  | resLoan =>
      simp only [activationShape, activationEndpoint, Option.map_some, Option.some.injEq,
        Value.resLoan.injEq, Value.bot.injEq, true_and] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, hc, rfl, rfl, rfl, rfl, rfl⟩ := he
      exact ⟨_, rfl, hc⟩
  | lit | var | tuple | box | adt | bot | mutLoan | mutBorrow | deadMutBorrow
  | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | activatedResLoan | cyclicResLoan | fnPtr | ghost => simp only [activationShape, activationEndpoint, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at he

theorem Value.activationEndpoint_resBorrow {v : Value} {res_b_i : Bool} {k : LoanId}
    {a₀ a b₀ : Lifetime} {b : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value}
    (he : v.activationShape = (Value.resBorrow res_b_i k a₀ a p ts b₀ b f₀ f).activationShape) :
    v = .resBorrow res_b_i k a₀ a p ts b₀ b f₀ f := by
  cases v with
  | ifThenElse => cases he
  | resBorrow => exact Option.some.inj he
  | lit | var | tuple | box | adt | bot | mutLoan | mutBorrow | deadMutBorrow
  | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | activatedResBorrow | cyclicResBorrow | resLoan
  | activatedResLoan | cyclicResLoan | fnPtr | ghost => simp only [activationShape, activationEndpoint, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at he

theorem Value.activationEndpoint_cyclicResLoan {v c : Value} {vis : Bool} {k : LoanId}
    {b₀ b : Lifetime} {f : BC.Value} {ts : List BC.Value}
    (he : v.activationShape = (Value.cyclicResLoan vis k Α_c b₀ b f ts c).activationShape) :
    ∃ c', v = .cyclicResLoan vis k Α_c b₀ b f ts c' ∧ c'.toBC = c.toBC := by
  cases v with
  | ifThenElse => cases he
  | cyclicResLoan =>
      simp only [activationShape, activationEndpoint, Option.map_some, Option.some.injEq,
        Value.cyclicResLoan.injEq, Value.bot.injEq, true_and] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc⟩ := he
      exact ⟨_, rfl, hc⟩
  | lit | var | tuple | box | adt | bot | mutLoan | mutBorrow | deadMutBorrow
  | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan
  | activatedResLoan | fnPtr | ghost => simp only [activationShape, activationEndpoint, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at he

theorem Value.activationEndpoint_cyclicResBorrow {v : Value} {k : LoanId}
    {b₀ : Lifetime} {b : Option Lifetime} {p f₀ f : BC.Value} {ts : List BC.Value}
    (he : v.activationShape = (Value.cyclicResBorrow k Α_c b₀ b f₀ f p ts).activationShape) :
    v = .cyclicResBorrow k Α_c b₀ b f₀ f p ts := by
  cases v with
  | ifThenElse => cases he
  | cyclicResBorrow => exact Option.some.inj he
  | lit | var | tuple | box | adt | bot | mutLoan | mutBorrow | deadMutBorrow
  | cyclicMutLoan | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | deadShrBorrow | resBorrow | activatedResBorrow | resLoan
  | activatedResLoan | cyclicResLoan | fnPtr | ghost => simp only [activationShape, activationEndpoint, Option.map_some, Option.map_none, Option.some.injEq, reduceCtorEq] at he

theorem EnvWrite.activationEndpoint_outside {Ω Ω' : Env} {p q : Path} {old new v : Value}
    (hw : EnvWrite Ω p new Ω') (hold : EnvRead Ω p old)
    (hto : new.toBC = old.toBC) (hhid : new.hiddenAdt = old.hiddenAdt)
    (hret : old.retained ≤ new.retained) (hr : EnvRead Ω q v)
    (hn : ¬ Path.IsPrefix p q) :
    ∃ w, EnvRead Ω' q w ∧ Value.EndpointGrows v w := by
  by_cases hp : Path.IsPrefix q p
  · obtain ⟨S, hS⟩ := hp.2
    have hne : S ≠ [] := by
      rintro rfl
      simp only [List.append_nil] at hS
      exact hn ⟨hp.1.symm, hS ▸ List.prefix_rfl⟩
    have he : p = ⟨q.pos, q.projs ++ S⟩ := by
      cases p with
      | mk pos projs =>
          have he : pos = q.pos := hp.1.symm
          subst pos
          exact congrArg (fun Q => (⟨q.pos, Q⟩ : Path)) hS.symm
    subst p
    obtain ⟨before, after, hr₀, hw₀, hout⟩ := hw.split
    have he := hr₀.det hr
    subst before
    have hi := EnvRead.inside_from_prefix hr hold rfl
    exact ⟨after, hout.read_written, hw₀.activationEndpoint_grows hi hto hhid hret hne⟩
  · exact ⟨v, (hw.read_disjoint ⟨hn, hp⟩).mpr hr, .refl v⟩

theorem Write.activationEndpoint_outside {source target old new v : Value} {P Q : PathElems}
    (hw : Write source P new target) (hold : Read source P old)
    (hto : new.toBC = old.toBC) (hhid : new.hiddenAdt = old.hiddenAdt)
    (hret : old.retained ≤ new.retained) (hr : Read source Q v)
    (hn : ¬ P <+: Q) :
    ∃ w, Read target Q w ∧ Value.EndpointGrows v w := by
  by_cases hp : Q <+: P
  · obtain ⟨S, rfl⟩ := hp
    have hne : S ≠ [] := by
      rintro rfl
      exact hn (by simp)
    obtain ⟨before, after, hr₀, hw₀, hout⟩ := hw.split
    have he := hr₀.det hr
    subst before
    obtain ⟨root, hroot, hi⟩ := hold.split
    have he := hroot.det hr
    subst root
    exact ⟨after, hout.readback, hw₀.activationEndpoint_grows hi hto hhid hret hne⟩
  · exact ⟨v, (hw.read_disjoint_value ⟨hn, hp⟩).mpr hr, .refl v⟩

end BorrowCheck.LLBCA

end
