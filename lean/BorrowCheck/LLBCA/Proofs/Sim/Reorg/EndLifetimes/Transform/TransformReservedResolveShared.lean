module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.RefinementViews
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformDissolveShared
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Transform.TransformReservedResolve
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA

mutual
private noncomputable def Value.resolveReservedAt (consumed : LoanId) (returned : Value) : Value → Value
  | .cyclicResLoan vis k b₀ b f ts current =>
      if k = consumed then .mutLoan vis k b₀ b f ts
      else .cyclicResLoan vis k b₀ b f ts (Value.resolveReservedAt consumed returned current)
  | .cyclicResBorrow k b₀ b f p ts =>
      if k = consumed then .mutBorrow k b₀ b f returned else .cyclicResBorrow k b₀ b f p ts
  | .ifThenElse s b v τ => .ifThenElse s b (Value.resolveReservedAt consumed returned v) τ
  | .var name v => .var name (Value.resolveReservedAt consumed returned v)
  | .tuple vs => .tuple (Values.resolveReservedAt consumed returned vs)
  | .mutBorrow k a₀ a p v => .mutBorrow k a₀ a p (Value.resolveReservedAt consumed returned v)
  | .deadMutBorrow a p c (some v) => .deadMutBorrow a p c (some (Value.resolveReservedAt consumed returned v))
  | .cyclicMutBorrow k b p c v => .cyclicMutBorrow k b p c (Value.resolveReservedAt consumed returned v)
  | .virtualMutLoan a₀ a v f ts => .virtualMutLoan a₀ a (Value.resolveReservedAt consumed returned v) f ts
  | .fakeMutLoan a v => .fakeMutLoan a (Value.resolveReservedAt consumed returned v)
  | .shrLoan vis k a v => .shrLoan vis k a (Value.resolveReservedAt consumed returned v)
  | .deadShrBorrow a t (some v) => .deadShrBorrow a t (some (Value.resolveReservedAt consumed returned v))
  | .resLoan res k a₀ a p v vis b₀ b f ts =>
      .resLoan res k a₀ a p (Value.resolveReservedAt consumed returned v) vis b₀ b f ts
  | .activatedResLoan a p c b f v => .activatedResLoan a p c b f (Value.resolveReservedAt consumed returned v)
  | .activatedResBorrow a p b f v => .activatedResBorrow a p b f (Value.resolveReservedAt consumed returned v)
  | .box v => .box (Value.resolveReservedAt consumed returned v)
  | .adt T n cons as ts vs => .adt T n cons as ts (Values.resolveReservedAt consumed returned vs)
  | .bot (some v) t => .bot (some (Value.resolveReservedAt consumed returned v)) t
  | v => v

private noncomputable def Values.resolveReservedAt (consumed : LoanId) (returned : Value) :
    List Value → List Value
  | [] => []
  | v :: vs => Value.resolveReservedAt consumed returned v :: Values.resolveReservedAt consumed returned vs
end

private theorem resolve_symbolic (k : LoanId) (r : Value) (s : SymbolId)
    (transparent : Bool) (lv : Literal) :
    Value.resolveReservedAt k r (.lit (some (s, transparent)) lv) =
      .lit (some (s, transparent)) lv := rfl

private theorem resolve_ifThenElse (k : LoanId) (r : Value)
    (s : SymbolId) (b : Bool) (v : Value) (τ : BC.Value) :
    Value.resolveReservedAt k r (.ifThenElse s b v τ) =
      .ifThenElse s b (Value.resolveReservedAt k r v) τ := rfl

private theorem Values.resolveReservedAt_eq_map (consumed : LoanId) (returned : Value) (vs : List Value) :
    Values.resolveReservedAt consumed returned vs = vs.map (Value.resolveReservedAt consumed returned) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Values.resolveReservedAt, List.map_cons, ih]

private theorem resolve_deadMutBorrow (k : LoanId) (r : Value) (a : Option Lifetime)
    (p c : BC.Value) (v : Option Value) :
    Value.resolveReservedAt k r (.deadMutBorrow a p c v) =
      .deadMutBorrow a p c (v.map (Value.resolveReservedAt k r)) := by
  cases v with
  | none | some => rfl

private theorem resolve_deadShrBorrow (k : LoanId) (r : Value) (a : Option Lifetime)
    (t : BC.Value) (v : Option Value) :
    Value.resolveReservedAt k r (.deadShrBorrow a t v) =
      .deadShrBorrow a t (v.map (Value.resolveReservedAt k r)) := by
  cases v with
  | none | some => rfl

private theorem resolve_bot (k : LoanId) (r : Value) (t : BC.Value) (v : Option Value) :
    Value.resolveReservedAt k r (.bot v t) = .bot (v.map (Value.resolveReservedAt k r)) t := by
  cases v with
  | none | some => rfl

local macro "resolve_child_tac" : tactic =>
  `(tactic| (intro e c hc; cases e with
    | var | deref | loan | bot | cycle | field _ | ifThenElse =>
        first
        | (simp [Value.childAt, Value.resolveReservedAt] at hc; done)
        | (simp only [Value.childAt, Value.resolveReservedAt, Option.some.injEq] at hc
           exact .inl ⟨_, rfl, hc.symm⟩)))

/-- Every child of a resolved value is the resolution of the corresponding
    child of the original, or the returned value placed under the resolved
    borrow. -/
private theorem Value.resolveReservedAt_childAt {k : LoanId} {r : Value} :
    ∀ {v : Value} {e : PathElem} {c : Value},
      (Value.resolveReservedAt k r v).childAt e = some c →
      (∃ c₀, v.childAt e = some c₀ ∧ c = Value.resolveReservedAt k r c₀) ∨ c = r := by
  intro v
  cases v with
  | cyclicResLoan vis k' b₀ b f ts cur =>
      intro e c hc
      by_cases hk : k' = k
      · simp [Value.resolveReservedAt, hk, Value.childAt] at hc
      · cases e with
        | loan =>
            simp only [Value.resolveReservedAt, hk, ↓reduceIte, Value.childAt,
              Option.some.injEq] at hc
            exact .inl ⟨_, rfl, hc.symm⟩
        | var | deref | bot | cycle | field _ | ifThenElse =>
            simp [Value.resolveReservedAt, hk, Value.childAt] at hc
  | cyclicResBorrow k' b₀ b f p ts =>
      intro e c hc
      by_cases hk : k' = k
      · cases e with
        | deref =>
            simp only [Value.resolveReservedAt, hk, ↓reduceIte, Value.childAt,
              Option.some.injEq] at hc
            exact .inr hc.symm
        | var | loan | bot | cycle | field _ | ifThenElse =>
            simp [Value.resolveReservedAt, hk, Value.childAt] at hc
      · simp [Value.resolveReservedAt, hk, Value.childAt] at hc
  | tuple vs =>
      intro e c hc
      cases e with
      | field i =>
          simp only [Value.resolveReservedAt, Values.resolveReservedAt_eq_map, Value.childAt,
            List.getElem?_map, Option.map_eq_some_iff] at hc
          obtain ⟨c₀, hc₀, rfl⟩ := hc
          exact .inl ⟨c₀, hc₀, rfl⟩
      | var | deref | loan | bot | cycle | ifThenElse =>
          simp [Value.resolveReservedAt, Value.childAt] at hc
  | adt T n cons as ts vs =>
      intro e c hc
      cases e with
      | field i =>
          simp only [Value.resolveReservedAt, Values.resolveReservedAt_eq_map, Value.childAt,
            List.getElem?_map, Option.map_eq_some_iff] at hc
          obtain ⟨c₀, hc₀, rfl⟩ := hc
          exact .inl ⟨c₀, hc₀, rfl⟩
      | var | deref | loan | bot | cycle | ifThenElse =>
          simp [Value.resolveReservedAt, Value.childAt] at hc
  | deadMutBorrow a p c' o =>
      cases o with
      | none => resolve_child_tac
      | some w => resolve_child_tac
  | deadShrBorrow a t o =>
      cases o with
      | none => resolve_child_tac
      | some w => resolve_child_tac
  | bot o t =>
      cases o with
      | none => resolve_child_tac
      | some w => resolve_child_tac
  | _ => resolve_child_tac

/-- Resolution keeps every physical conditional known: the conditionals of the
    result come from the original value or from the returned value. -/
private theorem Value.GuardsKnown.resolveReservedAt_read {S : SymbolFacts} {k : LoanId}
    {r : Value} (hr : Value.GuardsKnown S r) :
    ∀ {π : PathElems} {v : Value}, Value.GuardsKnown S v →
      ∀ {s : SymbolId} {b : Bool} {u : Value} {τ : BC.Value},
        Read (Value.resolveReservedAt k r v) π (.ifThenElse s b u τ) →
        S.guard s = some b := by
  intro π
  induction π with
  | nil =>
      intro v hv s b u τ hread
      have heq := (hread.det (.base rfl rfl)).symm
      cases v with
      | ifThenElse s' b' w τ' =>
          simp only [Value.resolveReservedAt, Value.ifThenElse.injEq] at heq
          obtain ⟨rfl, rfl, -, -⟩ := heq
          exact hv.head
      | cyclicResLoan vis k' b₀ b' f ts cur =>
          by_cases hk : k' = k
          · simp [Value.resolveReservedAt, hk] at heq
          · simp [Value.resolveReservedAt, hk] at heq
      | cyclicResBorrow k' b₀ b' f p ts =>
          by_cases hk : k' = k
          · simp [Value.resolveReservedAt, hk] at heq
          · simp [Value.resolveReservedAt, hk] at heq
      | deadMutBorrow a p c' o =>
          cases o with
          | none => simp [Value.resolveReservedAt] at heq
          | some w => simp [Value.resolveReservedAt] at heq
      | deadShrBorrow a t o =>
          cases o with
          | none => simp [Value.resolveReservedAt] at heq
          | some w => simp [Value.resolveReservedAt] at heq
      | bot o t =>
          cases o with
          | none => simp [Value.resolveReservedAt] at heq
          | some w => simp [Value.resolveReservedAt] at heq
      | _ => simp [Value.resolveReservedAt] at heq
  | cons e P ih =>
      intro v hv s b u τ hread
      obtain ⟨c, hc, hread'⟩ := Read.cons_iff.mp hread
      rcases Value.resolveReservedAt_childAt hc with ⟨c₀, hc₀, rfl⟩ | rfl
      · exact ih (hv.child hc₀) hread'
      · exact hr hread'

private theorem Value.GuardsKnown.resolveReservedAt {S : SymbolFacts} {k : LoanId}
    {r v : Value} (hr : Value.GuardsKnown S r) (hv : Value.GuardsKnown S v) :
    Value.GuardsKnown S (Value.resolveReservedAt k r v) :=
  fun hread => Value.GuardsKnown.resolveReservedAt_read hr hv hread

private def NoConsumedReserved (consumed : LoanId) (v : Value) : Prop :=
  ∀ {P w d}, Read v P w → w.reservedDescriptor = some d → d.loan ≠ consumed

private theorem NoConsumedReserved.child {consumed : LoanId} {v child : Value} {e : PathElem}
    (hn : NoConsumedReserved consumed v) (hc : v.childAt e = some child) :
    NoConsumedReserved consumed child := by
  intro P w d hr hd
  exact hn (Read.cons_iff.mpr ⟨child, hc, hr⟩) hd

private theorem NoConsumedReserved.read {consumed : LoanId} {v child : Value} {P : PathElems}
    (hn : NoConsumedReserved consumed v) (hr : Read v P child) : NoConsumedReserved consumed child := by
  intro Q w d hi hd
  exact hn (hr.append hi) hd

private theorem Value.resolveReservedAt_id {consumed : LoanId} {returned v : Value}
    (hn : NoConsumedReserved consumed v) : Value.resolveReservedAt consumed returned v = v := by
  revert hn
  apply Value.rec (t := v)
    (motive_1 := fun v => NoConsumedReserved consumed v → Value.resolveReservedAt consumed returned v = v)
    (motive_2 := fun vs => (∀ v ∈ vs, NoConsumedReserved consumed v) →
      Values.resolveReservedAt consumed returned vs = vs)
    (motive_3 := fun ov => (∀ v, ov = some v → NoConsumedReserved consumed v) →
      ov.map (Value.resolveReservedAt consumed returned) = ov)
  case lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow => intros; rfl
  case ifThenElse =>
      intro s b child other ih hn
      have he := ih (hn.child (e := .ifThenElse) rfl)
      simp only [resolve_ifThenElse, he]
  case var =>
      intros; rename_i ih hn
      have he := ih (hn.child (e := .var) rfl)
      simp only [Value.resolveReservedAt, he]
  case mutBorrow | box =>
      intros; rename_i ih hn
      have he := ih (hn.child (e := .deref) rfl)
      simp only [Value.resolveReservedAt, he]
  case cyclicMutBorrow =>
      intros; rename_i ih hn
      have he := ih (hn.child (e := .cycle) rfl)
      simp only [Value.resolveReservedAt, he]
  case virtualMutLoan | fakeMutLoan | shrLoan | resLoan | activatedResLoan | activatedResBorrow =>
      intros; rename_i ih hn
      have he := ih (hn.child (e := .loan) rfl)
      simp only [Value.resolveReservedAt, he]
  case cyclicResLoan =>
      intro vis k b₀ b f ts current ih hn
      have hne : k ≠ consumed := hn (.base rfl rfl) rfl
      have he := ih (fun hr hd => hn (.cyclicResLoan rfl rfl hr) hd)
      simp only [Value.resolveReservedAt, if_neg hne, he]
  case cyclicResBorrow =>
      intro k b₀ b f p ts hn
      have hne : k ≠ consumed := hn (.base rfl rfl) rfl
      simp only [Value.resolveReservedAt, if_neg hne]
  case deadMutBorrow =>
      intro a p c ov ih hn
      cases ov with
      | none => rfl
      | some inner =>
          have he := ih (fun w hw => by
            cases Option.some.inj hw
            exact hn.child (e := .bot) rfl)
          simp only [Option.map_some, Option.some.injEq] at he
          simp only [Value.resolveReservedAt, he]
  case deadShrBorrow =>
      intro a t ov ih hn
      cases ov with
      | none => rfl
      | some inner =>
          have he := ih (fun w hw => by
            cases Option.some.inj hw
            exact hn.child (e := .bot) rfl)
          simp only [Option.map_some, Option.some.injEq] at he
          simp only [Value.resolveReservedAt, he]
  case bot =>
      intro ov t ih hn
      cases ov with
      | none => rfl
      | some inner =>
          have he := ih (fun w hw => by
            cases Option.some.inj hw
            exact hn.child (e := .bot) rfl)
          simp only [Option.map_some, Option.some.injEq] at he
          simp only [Value.resolveReservedAt, he]
  case tuple =>
      intro vs ih hn
      have he := ih (fun w hw => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        intro P v d hr hd
        exact hn (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl hr) hd)
      simp only [Value.resolveReservedAt, he]
  case adt =>
      intro T n cons as ts vs ih hn
      have he := ih (fun w hw => by
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        intro P v d hr hd
        exact hn (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl hr) hd)
      simp only [Value.resolveReservedAt, he]
  case nil => intro hn; rfl
  case cons =>
      intro v vs ihv ihvs hn
      simp only [Values.resolveReservedAt, List.cons.injEq]
      exact ⟨ihv (hn v (List.mem_cons_self ..)),
        ihvs (fun w hw => hn w (List.mem_cons_of_mem _ hw))⟩
  case none => intro hn; rfl
  case some =>
      intro v ih hn
      simp only [Option.map_some, Option.some.injEq]
      exact ih (hn v rfl)

private theorem Value.resolveReservedAt_write_image {consumed : LoanId} {returned source target new : Value}
    {P : PathElems} (hw : Write source P new target)
    (himage : ∀ {old}, Read source P old →
      Value.resolveReservedAt consumed returned new = Value.resolveReservedAt consumed returned old) :
    Value.resolveReservedAt consumed returned target = Value.resolveReservedAt consumed returned source := by
  revert himage
  induction hw with
  | base hp ht =>
      intro himage
      subst_vars
      exact himage (.base rfl rfl)
  | var hs hp ht hi ih | derefBox hs hp ht hi ih | derefMutBorrow hs hp ht hi ih
  | deadMutBorrow hs hp ht hi ih | deadShrBorrow hs hp ht hi ih | cyclicMutBorrow hs hp ht hi ih
  | virtualMutLoan hs hp ht hi ih | fakeMutLoan hs hp ht hi ih | shrLoan hs hp ht hi ih
  | resLoan hs hp ht hi ih | activatedResLoan hs hp ht hi ih | activatedResBorrow hs hp ht hi ih
  | bot hs hp ht hi ih | ifThenElse hs hp ht hi ih =>
      intro himage
      subst_vars
      have he := ih (fun hr => himage (Read.cons_iff.mpr ⟨_, rfl, hr⟩))
      simp only [Value.resolveReservedAt, he]
  | @cyclicResLoan source new target current next vis k b₀ b f ts P Q hs hp ht hi ih =>
      intro himage
      subst_vars
      by_cases hk : k = consumed
      · simp only [Value.resolveReservedAt, if_pos hk]
      · have he := ih (fun hr => himage (.cyclicResLoan rfl rfl hr))
        simp only [Value.resolveReservedAt, if_neg hk, he]
  | @fieldTuple source child new target next vs i P Q hs hg hp ht hi ih =>
      intro himage
      subst_vars
      have he := ih (fun hr => himage (.fieldTuple rfl hg rfl hr))
      obtain ⟨hbound, hget⟩ := List.getElem?_eq_some_iff.mp hg
      have hset := List.set_getElem_self (vs.map (Value.resolveReservedAt consumed returned)) i
        (by simpa using hbound)
      simp only [List.getElem_map, hget] at hset
      simp only [Value.resolveReservedAt, Values.resolveReservedAt_eq_map, List.map_set, he, hset]
  | @fieldAdt source child new target next T n cons as ts vs i P Q hs hg hp ht hi ih =>
      intro himage
      subst_vars
      have he := ih (fun hr => himage (.fieldAdt rfl hg rfl hr))
      obtain ⟨hbound, hget⟩ := List.getElem?_eq_some_iff.mp hg
      have hset := List.set_getElem_self (vs.map (Value.resolveReservedAt consumed returned)) i
        (by simpa using hbound)
      simp only [List.getElem_map, hget] at hset
      simp only [Value.resolveReservedAt, Values.resolveReservedAt_eq_map, List.map_set, he, hset]

private theorem EnvWrite.resolve_image_outside
    {consumed : LoanId} {returned : Value} {Ω Ω' : Env} {p q : Path} {old new v : Value}
    (hw : EnvWrite Ω p new Ω') (hold : EnvRead Ω p old)
    (hr : EnvRead Ω q v) (hn : ¬ Path.IsPrefix p q)
    (himage : Value.resolveReservedAt consumed returned new = Value.resolveReservedAt consumed returned old)
    (hbc : new.toBC = old.toBC) :
    ∃ w, EnvRead Ω' q w ∧
      Value.resolveReservedAt consumed returned w = Value.resolveReservedAt consumed returned v ∧
      w.toBC = v.toBC := by
  classical
  by_cases hp : Path.IsPrefix q p
  · obtain ⟨S, hS⟩ := hp.2
    have he : p = ⟨q.pos, q.projs ++ S⟩ := by
      have hpos := hp.1.symm
      cases p
      simp_all
    subst p
    have hq : (⟨q.pos, q.projs⟩ : Path) = q := by cases q; rfl
    obtain ⟨root, w, hroot, hinner, hout⟩ := EnvWrite.split hw
    rw [hq] at hroot hout
    have he := hroot.det hr
    subst root
    obtain ⟨mid, hmid, hlocal⟩ := hold.split
    rw [hq] at hmid
    have he := hmid.det hr
    subst mid
    refine ⟨w, hout.read_written, Value.resolveReservedAt_write_image hinner ?_,
      hinner.toBC_congr hlocal hbc⟩
    intro previous hread
    rw [hread.det hlocal]
    exact himage
  · exact ⟨v, (hw.read_disjoint ⟨hn, hp⟩).mpr hr, rfl, rfl⟩

section

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
  {Ω Ω₁ Ω₂ : Env} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
  {β₀ β_l : Lifetime} {β_b : Option Lifetime}
  {f_l f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current returned : Value}
  (hwf : Env.WellFormed D Δ Γ S Ω true)
  (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ β₀ β_l f_l ts_l current))
  (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ β₀ β_b f_b p ts_b))
  (hdisj : Path.Disjoint π_l π_b)
  (hwl : EnvWrite Ω π_l (.mutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
  (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b returned) Ω₂)
  (hto : returned.toBC = latestFuture p ts_b)
  (hlinks : SequenceLinks D Δ Γ S Ω.loanSet current returned)

include hwf hl hb hdisj in
private theorem resolve_current_absent : NoConsumedReserved ℓ current :=
  Env.resolveReserved_current_absent hwf hl hb hdisj

include hwf hl hb hdisj hlinks in
private theorem resolve_returned_absent : NoConsumedReserved ℓ returned := by
  intro P v d hr hd
  obtain ⟨Q, w, d₀, hs, hd₀, hrel, _⟩ := Value.reservedRecords_origin hlinks.reservedRecords hr hd
  have hn := resolve_current_absent hwf hl hb hdisj hs hd₀
  exact fun he => hn (hrel.loan.trans he)

include hwf hl hb hdisj hwl hwb hto hlinks in
private theorem resolve_target_absent {π : Path} {v : Value} (hr : EnvRead Ω₂ π v) :
    NoConsumedReserved ℓ v := by
  intro P w d hread hd
  obtain ⟨π₀, v₀, d₀, hs, hd₀, hrel, hn⟩ :=
    Env.resolveReserved_reserved_origin hwf.loanUnique hwf.borrowUnique
      hl hb hdisj hwl hwb hto hlinks (hr.append hread) hd
  have hi : d₀.loan = d.loan := congrArg (fun key => key.2.1) hrel.1
  exact fun he => hn (hi.trans he)

include hwf hl hb hdisj hwl hwb hto hlinks in
private theorem resolve_outside_read {π : Path} {v : Value} (hr : EnvRead Ω π v)
    (houtside : Path.IsPrefix π_l π → π = π_l) :
    EnvRead Ω₂ π (Value.resolveReservedAt ℓ returned v) ∧
      (Value.resolveReservedAt ℓ returned v).toBC = v.toBC := by
  classical
  have hf := Value.resolveReservedAt_id (returned := returned)
    (resolve_returned_absent hwf hl hb hdisj hlinks)
  have himageL : ∀ {old}, EnvRead Ω π_l old →
      Value.resolveReservedAt ℓ returned (.mutLoan vis ℓ β₀ β_l f_l ts_l) =
        Value.resolveReservedAt ℓ returned old := by
    intro old hread
    rw [hread.det hl]
    simp only [Value.resolveReservedAt, ↓reduceIte]
  have hfirst : ∃ mid, EnvRead Ω₁ π mid ∧
      Value.resolveReservedAt ℓ returned mid = Value.resolveReservedAt ℓ returned v ∧ mid.toBC = v.toBC := by
    have hbc : (Value.mutLoan vis ℓ β₀ β_l f_l ts_l).toBC =
        (Value.cyclicResLoan vis ℓ β₀ β_l f_l ts_l current).toBC := by
      cases vis with
      | false => simp only [Value.toBC]
      | true => simp only [Value.toBC]
    by_cases he : π = π_l
    · subst π
      exact ⟨_, hwl.read_written, himageL hr, hbc.trans (congrArg Value.toBC (hr.det hl)).symm⟩
    · exact hwl.resolve_image_outside hl hr (fun hp => he (houtside hp)) (himageL hl) hbc
  obtain ⟨mid, hmid, he₁, hbc₁⟩ := hfirst
  have hb₁ := (hwl.read_disjoint hdisj).mpr hb
  have himageB : ∀ {old}, EnvRead Ω₁ π_b old →
      Value.resolveReservedAt ℓ returned (.mutBorrow ℓ β₀ β_b f_b returned) =
        Value.resolveReservedAt ℓ returned old := by
    intro old hread
    rw [hread.det hb₁]
    simp only [Value.resolveReservedAt, ↓reduceIte, hf]
  have hsecond : ∃ target, EnvRead Ω₂ π target ∧
      Value.resolveReservedAt ℓ returned target = Value.resolveReservedAt ℓ returned mid ∧
      target.toBC = mid.toBC := by
    have hbc : (Value.mutBorrow ℓ β₀ β_b f_b returned).toBC =
        (Value.cyclicResBorrow ℓ β₀ β_b f_b p ts_b).toBC := by
      simp only [Value.toBC, hto]
    by_cases he : π = π_b
    · subst π
      exact ⟨_, hwb.read_written, himageB hmid, hbc.trans (congrArg Value.toBC (hmid.det hb₁)).symm⟩
    · have hn : ¬ Path.IsPrefix π_b π := by
        intro hp
        exact he (hb₁.leaf_prefix_eq hmid hp
          (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).1
      exact hwb.resolve_image_outside hb₁ hmid hn (himageB hb₁) hbc
  obtain ⟨target, htarget, he₂, hbc₂⟩ := hsecond
  have hfixed := Value.resolveReservedAt_id (returned := returned)
    (resolve_target_absent hwf hl hb hdisj hwl hwb hto hlinks htarget)
  have he : target = Value.resolveReservedAt ℓ returned v := hfixed.symm.trans (he₂.trans he₁)
  exact ⟨he ▸ htarget, (congrArg Value.toBC he).symm.trans (hbc₂.trans hbc₁)⟩

include hwf hl hb hdisj hwl hwb hto hlinks in
private theorem resolve_read_image {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    NoConsumedReserved ℓ v ∨
      (EnvRead Ω₂ π (Value.resolveReservedAt ℓ returned v) ∧
        (Value.resolveReservedAt ℓ returned v).toBC = v.toBC) := by
  classical
  by_cases hp : Path.IsPrefix π_l π
  · by_cases he : π = π_l
    · exact .inr (resolve_outside_read hwf hl hb hdisj hwl hwb hto hlinks hr (fun _ => he))
    · have hne : v ≠ .cyclicResLoan vis ℓ β₀ β_l f_l ts_l current := by
        intro hv
        subst v
        exact he (hwf.loanUnique hl hr rfl rfl)
      obtain ⟨Q, hπ, hread⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hl hr hp
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hne
      have hn : NoConsumedReserved ℓ v := by
        intro P w d hi hd
        exact resolve_current_absent hwf hl hb hdisj (hread.append hi) hd
      exact .inl hn
  · exact .inr (resolve_outside_read hwf hl hb hdisj hwl hwb hto hlinks hr (fun h => (hp h).elim))

include hwf hl hb hdisj hwl hwb hto hlinks in
private theorem resolve_read_wellFormed
    (hbindings : ∀ b ∈ Ω₂.bindings, b.2.WellFormed D Δ Γ S ∅ true)
    {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    ∃ Α, (Value.resolveReservedAt ℓ returned v).WellFormed D Δ Γ S Α true := by
  rcases resolve_read_image hwf hl hb hdisj hwl hwb hto hlinks hr with hn | ⟨ht, he⟩
  · rw [Value.resolveReservedAt_id hn]
    exact hwf.wellFormed_read hr
  · exact ⟨_, Env.wellFormed_read_at hbindings ht⟩

include hwf hl hb hdisj hwl hwb hto hlinks in
private theorem resolve_read_toBC {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    (Value.resolveReservedAt ℓ returned v).toBC = v.toBC := by
  rcases resolve_read_image hwf hl hb hdisj hwl hwb hto hlinks hr with hn | ⟨ht, he⟩
  · rw [Value.resolveReservedAt_id hn]
  · exact he

variable (hcurrent : HasType D Δ Γ ∅ current p)
  (hsequence : subtypedValSequence D Δ Γ ∅ Ω.loanSet S current (p :: ts_b) returned)

include hwf hl hb hcurrent hsequence in
private theorem resolve_returned_view {τ : BC.Value} (hτ : τ ∈ p :: ts_b) :
    SharedSubtypeVT D Δ Γ S returned τ := by
  have hwCurrent := (Env.wellFormed_read_at hwf.bindingsWf hl).2.2.2.1
  have hwBorrow := Env.wellFormed_read_at hwf.bindingsWf hb
  have hs : BC.Subtype D Δ.toBC Γ ∅ current.toBC τ :=
    .transRule hcurrent (hwBorrow.2.2.1.mem_subtype hτ)
  have hv := SharedSubtypeVT.trans hwf.declsWf hwCurrent
    (hwCurrent.shared_toBC hwf.declsWf) (hs.toShared hwf.declsWf hwCurrent.toBC)
  exact hsequence.subtypeSteps.sharedSubtype hwf.declsWf ⟨_, hwCurrent⟩
    (Value.GuardsKnown.child (e := .loan) (hwf.guardsKnown hl) rfl) hv

include hwf hl hb hdisj hwl hwb hto hlinks hcurrent hsequence in
private theorem resolve_shared_view {Γ' : BC.LftCtx} {v : Value} {τ : BC.Value}
    (hview : SharedSubtypeVT D Δ Γ' S v τ) :
    BC.Ctx.Le Γ Γ' → ∀ {π}, EnvRead Ω π v →
      SharedSubtypeVT D Δ Γ' S (Value.resolveReservedAt ℓ returned v) τ := by
  induction hview with
  | symbolicElim hv ht hi ih =>
      intro hΓ π hr
      subst hv
      exact .symbolicElim rfl ht hi
  | symbolicSubtype hv ht hs =>
      intro hΓ π hr
      subst hv
      exact .symbolicSubtype rfl ht hs
  | ifThenElseTrue hv ht hi ho hw ih =>
      intro hΓ π hr
      subst hv
      exact .ifThenElseTrue rfl ht
        (ih hwf hlinks hsequence hΓ (hr.append (.ifThenElse rfl rfl (.base rfl rfl)))) ho hw
  | ifThenElseFalse hv ht ho hi hw ih =>
      intro hΓ π hr
      subst hv
      exact .ifThenElseFalse rfl ht ho
        (ih hwf hlinks hsequence hΓ (hr.append (.ifThenElse rfl rfl (.base rfl rfl)))) hw
  | ifThenElseElim hv hi ho ih =>
      intro hΓ π hr
      subst hv
      exact .ifThenElseElim rfl
        (ih hwf hlinks hsequence hΓ (hr.append (.ifThenElse rfl rfl (.base rfl rfl)))) ho
  | ifThenElseKnownElim hv hg hi ih =>
      intro hΓ π hr
      subst hv
      exact .ifThenElseKnownElim rfl hg
        (ih hwf hlinks hsequence hΓ (hr.append (.ifThenElse rfl rfl (.base rfl rfl))))
  | ifThenElseKnownIntroTrue ht hg hi hcmp hw ih =>
      intro hΓ π hr
      exact .ifThenElseKnownIntroTrue ht hg (ih hwf hlinks hsequence hΓ hr) hcmp hw
  | ifThenElseKnownIntroFalse ht hg hi hcmp hw ih =>
      intro hΓ π hr
      exact .ifThenElseKnownIntroFalse ht hg (ih hwf hlinks hsequence hΓ hr) hcmp hw
  | lit hv ht hs =>
      intro hΓ π hr
      subst hv
      exact .lit rfl ht hs
  | var hv ht hx =>
      intro hΓ π hr
      subst hv
      exact .var rfl ht hx
  | tuple hv ht hlen hs ih =>
      intro hΓ π hr
      subst hv
      simp only [Value.resolveReservedAt, Values.resolveReservedAt_eq_map]
      refine .tuple rfl ht (by simpa using hlen) ?_
      intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi hwf hlinks hsequence hΓ (hr.append (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
  | mutBorrow hv ht hge hc hs ih =>
      intro hΓ π hr
      subst hv
      exact .mutBorrow rfl ht hge hc (ih hwf hlinks hsequence hΓ (hr.append (.derefMutBorrow rfl rfl (.base rfl rfl))))
  | cyclicMutBorrow hv ht hge hc hs hw =>
      intro hΓ π hr
      subst hv
      exact .cyclicMutBorrow rfl ht hge hc hs hw
  | deadMutBorrow hv ht hge hc hs hw =>
      intro hΓ π hr
      subst hv
      rw [resolve_deadMutBorrow]
      exact .deadMutBorrow rfl ht hge hc hs hw
  | shrBorrow hv ht hge hs hw =>
      intro hΓ π hr
      subst hv
      exact .shrBorrow rfl ht hge hs hw
  | deadShrBorrow hv ht hge hs hw =>
      intro hΓ π hr
      subst hv
      rw [resolve_deadShrBorrow]
      exact .deadShrBorrow rfl ht hge hs hw
  | mutLoan hv hle hm hs hw =>
      intro hΓ π hr
      subst hv
      exact .mutLoan rfl hle hm hs hw
  | cyclicMutLoan hv hm hs hw =>
      intro hΓ π hr
      subst hv
      exact .cyclicMutLoan rfl hm hs hw
  | virtualMutLoan hv hle hm hs hw =>
      intro hΓ π hr
      subst hv
      exact .virtualMutLoan rfl hle hm hs hw
  | fakeMutLoan hv ht hle hs ih =>
      intro hΓ π hr
      subst hv
      exact .fakeMutLoan rfl ht hle (ih hwf hlinks hsequence hΓ (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl))))
  | shrLoan hv ht hs ih =>
      intro hΓ π hr
      subst hv
      exact .shrLoan rfl ht (ih hwf hlinks hsequence hΓ (hr.append (.shrLoan rfl rfl (.base rfl rfl))))
  | box hv ht hs ih =>
      intro hΓ π hr
      subst hv
      exact .box rfl ht (ih hwf hlinks hsequence hΓ (hr.append (.derefBox rfl rfl (.base rfl rfl))))
  | botBot hv ht hc =>
      intro hΓ π hr
      subst hv
      rw [resolve_bot]
      exact .botBot rfl ht hc
  | deadMutBorrowSkip hv hs ih =>
      intro hΓ π hr
      subst hv
      exact .deadMutBorrowSkip rfl (ih hwf hlinks hsequence hΓ (hr.append (.deadMutBorrow rfl rfl (.base rfl rfl))))
  | deadShrBorrowSkip hv hs ih =>
      intro hΓ π hr
      subst hv
      exact .deadShrBorrowSkip rfl (ih hwf hlinks hsequence hΓ (hr.append (.deadShrBorrow rfl rfl (.base rfl rfl))))
  | virtualMutLoanSkip hv hs ih =>
      intro hΓ π hr
      subst hv
      exact .virtualMutLoanSkip rfl (ih hwf hlinks hsequence hΓ (hr.append (.virtualMutLoan rfl rfl (.base rfl rfl))))
  | fakeMutLoanSkip hv hs ih =>
      intro hΓ π hr
      subst hv
      exact .fakeMutLoanSkip rfl (ih hwf hlinks hsequence hΓ (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl))))
  | botEnter hv hs ih =>
      intro hΓ π hr
      subst hv
      exact .botEnter rfl (ih hwf hlinks hsequence hΓ (hr.append (.bot rfl rfl (.base rfl rfl))))
  | shrLoanLeft hv hs ih =>
      intro hΓ π hr
      subst hv
      exact .shrLoanLeft rfl (ih hwf hlinks hsequence hΓ (hr.append (.shrLoan rfl rfl (.base rfl rfl))))
  | activatedResLoanSkip hv hs ih =>
      intro hΓ π hr
      subst hv
      exact .activatedResLoanSkip rfl (ih hwf hlinks hsequence hΓ (hr.append (.activatedResLoan rfl rfl (.base rfl rfl))))
  | activatedResBorrowSkip hv hs ih =>
      intro hΓ π hr
      subst hv
      exact .activatedResBorrowSkip rfl (ih hwf hlinks hsequence hΓ (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl))))
  | activatedResLoan hv ht hd hp hc hw hs ih =>
      intro hΓ π hr
      subst hv
      exact .activatedResLoan rfl ht hd hp hc hw (ih hwf hlinks hsequence hΓ (hr.append (.activatedResLoan rfl rfl (.base rfl rfl))))
  | activatedResBorrow hv ht hs ih =>
      intro hΓ π hr
      subst hv
      exact .activatedResBorrow rfl ht (ih hwf hlinks hsequence hΓ (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl))))
  | resLoan hv ha hb' hp hc hm hs hw ih =>
      intro hΓ π hr
      subst hv
      exact .resLoan rfl ha hb' hp (ih hwf hlinks hsequence hΓ (hr.append (.resLoan rfl rfl (.base rfl rfl)))) hm hs hw
  | resBorrow hv ha hb' hm hf hs hw =>
      intro hΓ π hr
      subst hv
      exact .resBorrow rfl ha hb' hm hf hs hw
  | cyclicResLoan hv hle hm hs hw =>
      intro hΓ π hr
      subst hv
      simp only [Value.resolveReservedAt]
      split
      · exact .mutLoan rfl hle hm hs hw
      · exact .cyclicResLoan rfl hle hm hs hw
  | cyclicResBorrow hv ht hge hm hc hs hw =>
      intro hΓ π hr
      subst hv
      simp only [Value.resolveReservedAt]
      split
      · subst_vars
        have hpath := hwf.borrowUnique hb hr rfl rfl
        rw [hpath] at hr
        have he := hr.det hb
        obtain ⟨_, rfl, rfl, rfl, rfl, rfl⟩ := Value.cyclicResBorrow.inj he
        have hbase := resolve_returned_view hwf hl hb hcurrent hsequence hm
        have hwCurrent := (Env.wellFormed_read_at hwf.bindingsWf hl).2.2.2.1
        obtain ⟨Α, hwReturned⟩ := hsequence.subtypeSteps.wellFormed hwf.declsWf ⟨_, hwCurrent⟩
        exact .mutBorrow rfl rfl hge hc
          (SharedSubtypeVT.trans_resolved hwf.declsWf hwReturned
            (hsequence.subtypeSteps.guardsKnown (fun hread => by
              simp only [SymbolFacts.guard,
                hwf.guardFacts ((hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))).append hread)]))
            (hbase.mono hΓ) hs
            (BC.Value.WellFormed.mutBorrow_iff.mp hw).2.2)
      · exact .cyclicResBorrow rfl ht hge hm hc hs hw
  | adt hv ht hd hα hlenτ hcompat hn hf hlen hs ih =>
      intro hΓ π hr
      subst hv
      simp only [Value.resolveReservedAt, Values.resolveReservedAt_eq_map]
      refine .adt rfl ht hd hα hlenτ hcompat hn hf (by simpa using hlen) ?_
      intro i hi hi'
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi hi' hwf hlinks hsequence hΓ (hr.append (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
  | cons hv ht hlenτ hcompat hlen hs ih =>
      intro hΓ π hr
      subst hv
      simp only [Value.resolveReservedAt, Values.resolveReservedAt_eq_map]
      refine .cons rfl ht hlenτ hcompat (by simpa using hlen) ?_
      intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi hwf hlinks hsequence hΓ (hr.append (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
  | bot ht hc =>
      intro hΓ π hr
      exact .bot ht (by simpa only [CompatType, resolve_read_toBC hwf hl hb hdisj hwl hwb hto hlinks hr] using hc)
  | mutBorrowDeadRight ht hd hc =>
      intro hΓ π hr
      exact .mutBorrowDeadRight ht hd
        (by simpa only [CompatType, resolve_read_toBC hwf hl hb hdisj hwl hwb hto hlinks hr] using hc)
  | shrBorrowDeadRight ht hd hc =>
      intro hΓ π hr
      exact .shrBorrowDeadRight ht hd
        (by simpa only [CompatType, resolve_read_toBC hwf hl hb hdisj hwl hwb hto hlinks hr] using hc)
  | resLoanDeadRight ht hd hp hc hs ih =>
      intro hΓ π hr
      exact .resLoanDeadRight ht hd hp hc (ih hwf hlinks hsequence hΓ hr)
  | resBorrowDeadRight ht hs ih =>
      intro hΓ π hr
      exact .resBorrowDeadRight ht (ih hwf hlinks hsequence hΓ hr)
  | mutLoanRight ht hs ih =>
      intro hΓ π hr
      exact .mutLoanRight ht (ih hwf hlinks hsequence (hΓ.trans (BC.Ctx.Le.kill_self _ _)) hr)
  | shrLoanRight ht hs ih =>
      intro hΓ π hr
      exact .shrLoanRight ht (ih hwf hlinks hsequence hΓ hr)

include hwf hl hb hdisj hwl hwb hto hlinks in
private theorem resolve_sharedLoan_target
    {π : Path} {vis' : Bool} {k : LoanId} {α : Option Lifetime} {inner : Value}
    (hr : EnvRead Ω π (.shrLoan vis' k α inner)) (hu : UsableSharedLifetime Γ α) :
    ∃ π' vis'' β next, EnvRead Ω₂ π' (.shrLoan vis'' k β next) ∧ BC.LftLe Γ α β ∧
      SubtypeSteps D Δ Γ S (Value.resolveReservedAt ℓ returned inner) next := by
  classical
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hread⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hl hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (by intro he; cases he)
    obtain ⟨Q', vis'', β, next, htarget, ht, hle, hs⟩ := hlinks.sharedLoanTargets.read hread hu
    have hn : NoConsumedReserved ℓ inner := NoConsumedReserved.read (resolve_current_absent hwf hl hb hdisj)
      (hread.append (.shrLoan rfl rfl (.base rfl rfl)))
    refine ⟨π_b ++ (.deref :: Q'), vis'', β, next,
      hwb.read_written.append (.derefMutBorrow rfl rfl htarget), hle, ?_⟩
    simpa only [Value.resolveReservedAt_id hn] using hs
  · have ht := (resolve_outside_read hwf hl hb hdisj hwl hwb hto hlinks hr (fun h => (hp h).elim)).1
    exact ⟨π, vis', α, Value.resolveReservedAt ℓ returned inner,
      by simpa only [Value.resolveReservedAt] using ht, .refl rfl, .refl⟩

include hwf hl hb hdisj hwl hwb hto hlinks in
private theorem resolve_cmb_target
    {π : Path} {k : LoanId} {α : Option Lifetime} {promise stored : BC.Value} {inner : Value}
    (hr : EnvRead Ω π (.cyclicMutBorrow k α promise stored inner)) :
    ∃ π' β promise' stored' next, EnvRead Ω₂ π' (.cyclicMutBorrow k β promise' stored' next) ∧
      SubtypeSteps D Δ Γ S (Value.resolveReservedAt ℓ returned inner) next := by
  classical
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hread⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hl hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (by intro he; cases he)
    obtain ⟨Q', β, promise', stored', htarget, ht⟩ := hlinks.cyclicLinks.borrowTarget hread
    have hn : NoConsumedReserved ℓ inner := NoConsumedReserved.read (resolve_current_absent hwf hl hb hdisj)
      (hread.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
    refine ⟨π_b ++ (.deref :: Q'), β, promise', stored', inner,
      hwb.read_written.append (.derefMutBorrow rfl rfl htarget), ?_⟩
    rw [Value.resolveReservedAt_id hn]
    exact .refl
  · have ht := (resolve_outside_read hwf hl hb hdisj hwl hwb hto hlinks hr (fun h => (hp h).elim)).1
    exact ⟨π, α, promise, stored, Value.resolveReservedAt ℓ returned inner,
      by simpa only [Value.resolveReservedAt] using ht, .refl⟩

include hwf hl hb hdisj hwl hwb hto hlinks in
private theorem resolve_crl_target
    {π : Path} {vis' : Bool} {k : LoanId} {b₀ b : Lifetime}
    {f : BC.Value} {ts : List BC.Value} {inner : Value}
    (hk : k ≠ ℓ) (hr : EnvRead Ω π (.cyclicResLoan vis' k b₀ b f ts inner)) :
    ∃ π' vis'' b' ts' next, EnvRead Ω₂ π' (.cyclicResLoan vis'' k b₀ b' f ts' next) ∧
      SubtypeSteps D Δ Γ S (Value.resolveReservedAt ℓ returned inner) next := by
  classical
  by_cases hp : Path.IsPrefix π_l π
  · have hne : Value.cyclicResLoan vis' k b₀ b f ts inner ≠
        .cyclicResLoan vis ℓ β₀ β_l f_l ts_l current := by
      intro he
      exact hk (Value.cyclicResLoan.inj he).2.1
    obtain ⟨Q, hπ, hread⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hl hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hne
    obtain ⟨Q', vis'', b', ts', htarget⟩ := hlinks.cyclicResLoanTarget hread
    have hn : NoConsumedReserved ℓ inner := NoConsumedReserved.read (resolve_current_absent hwf hl hb hdisj)
      (hread.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
    refine ⟨π_b ++ (.deref :: Q'), vis'', b', ts', inner,
      hwb.read_written.append (.derefMutBorrow rfl rfl htarget), ?_⟩
    rw [Value.resolveReservedAt_id hn]
    exact .refl
  · have ht := (resolve_outside_read hwf hl hb hdisj hwl hwb hto hlinks hr (fun h => (hp h).elim)).1
    exact ⟨π, vis', b, ts, Value.resolveReservedAt ℓ returned inner,
      by simpa only [Value.resolveReservedAt, if_neg hk] using ht, .refl⟩

include hl hwl hwb hlinks in
private theorem resolve_sharedBorrow_origin
    {π : Path} {k : LoanId} {P : Projs} {a₀ : Lifetime} {initial : BC.Value}
    {α : Option Lifetime} {t : BC.Value} (hr : EnvRead Ω₂ π (.shrBorrow k P a₀ initial α t)) :
    ∃ π₀ β t₀, EnvRead Ω π₀ (.shrBorrow k P a₀ initial β t₀) := by
  rcases hwb.read_cases hr with ⟨_, hmid⟩ | ⟨Q, hπ, hnew⟩ | ⟨Q, hπ, hn, root, hmid, hw⟩
  · rcases hwl.read_cases hmid with ⟨_, hs⟩ | ⟨Q, hπ, hnew⟩ | ⟨Q, hπ, hn, root, hs, hw⟩
    · exact ⟨π, α, t, hs⟩
    · cases Q with
      | nil => cases hnew.det (.base rfl rfl)
      | cons e Q =>
          obtain ⟨child, hc, hi⟩ := Read.cons_iff.mp hnew
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => simp only [Value.childAt, reduceCtorEq] at hc
    · exact (hw.shrBorrow_not_ancestor hn).elim
  · rcases hnew.single_child (Value.single_child_of_equations (e := .deref) (inner := returned)
        (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)) with
      ⟨hQ, he⟩ | ⟨Q', hQ, hread⟩
    · cases he
    · obtain ⟨Q₀, β, t₀, hs, ht, hle, hsub⟩ := hlinks.sharedBorrowOrigins.read hread
      exact ⟨π_l ++ (.loan :: Q₀), β, t₀, hl.append (.cyclicResLoan rfl rfl hs)⟩
  · exact (hw.shrBorrow_not_ancestor hn).elim

include hl hwl hwb hlinks in
theorem Env.resolveReserved_noHardShrBorrow (hnosb : Ω.NoHardShrBorrow Γ) :
    Ω₂.NoHardShrBorrow Γ := by
  intro π k P a₀ initial α t hr
  obtain ⟨π₀, β, t₀, hs⟩ := resolve_sharedBorrow_origin hl hwl hwb hlinks hr
  exact hnosb hs

private theorem resolve_lift {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {targetEnv : Env}
    {middle target originalOut : Value} {pre : Path} {P : Projs} {capa : Capa}
    (hD : D.WellFormed) (hsteps : SubtypeSteps D Δ Γ S middle target)
    (hguard : Value.GuardsKnown S middle)
    (hcap : capa = .immut ∨ ∃ a, capa = .deref a)
    (houter : ∃ out π, PlaceEval Γ targetEnv pre middle P capa out π ∧
      (∃ Α, out.WellFormed D Δ Γ S Α true) ∧
      ∀ {τ}, SharedSubtypeVT D Δ Γ S originalOut τ → SharedSubtypeVT D Δ Γ S out τ) :
    ∃ out π, PlaceEval Γ targetEnv pre target P capa out π ∧
      (∃ Α, out.WellFormed D Δ Γ S Α true) ∧
      ∀ {τ}, SharedSubtypeVT D Δ Γ S originalOut τ → SharedSubtypeVT D Δ Γ S out τ := by
  obtain ⟨midOut, midPath, hp, hw, hv⟩ := houter
  obtain ⟨out, π, hp', hs, horigin⟩ := hsteps.placeEval_sameEnv_guarded hp hcap pre
  exact ⟨out, π, hp', hs.wellFormed hD hw,
    fun h => hs.sharedSubtype_of_origin hD hw hguard horigin (hv h)⟩

include hwf hl hb hdisj hwl hwb hto hlinks hcurrent hsequence in
private theorem resolve_replay
    (hbindings : ∀ b ∈ Ω₂.bindings, b.2.WellFormed D Δ Γ S ∅ true)
    {pre π_out ρ : Path} {v v' originalOut : Value} {P : Projs} {δ : Lifetime}
    (hp : PlaceEval Γ Ω pre v P (.deref δ) originalOut π_out)
    (hroot : EnvRead Ω ρ v) (hδ : BC.LftLive Γ δ)
    (hrel : SubtypeSteps D Δ Γ S (Value.resolveReservedAt ℓ returned v) v') (pre' : Path) :
    ∃ out π, PlaceEval Γ Ω₂ pre' v' P (.deref δ) out π ∧
      (∃ Α, out.WellFormed D Δ Γ S Α true) ∧
      ∀ {τ}, SharedSubtypeVT D Δ Γ S originalOut τ → SharedSubtypeVT D Δ Γ S out τ := by
  have hgReturned : Value.GuardsKnown S returned :=
    hsequence.subtypeSteps.guardsKnown (Value.GuardsKnown.child (e := .loan) (hwf.guardsKnown hl) rfl)
  generalize hcapa : Capa.deref δ = capa at hp
  induction hp generalizing ρ v' pre' with
  | ifThenElse hv hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel
        (Value.GuardsKnown.resolveReservedAt hgReturned (hwf.guardsKnown hroot)) (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.ifThenElse rfl rfl (.base rfl rfl)))
        .refl (pre' ++ [PathElem.ifThenElse]) hcapa
      exact ⟨out, π, .ifThenElse rfl hp, hrest⟩
  | base hP hout =>
      subst_vars
      refine resolve_lift hwf.declsWf hrel
        (Value.GuardsKnown.resolveReservedAt hgReturned (hwf.guardsKnown hroot)) (Or.inr ⟨δ, rfl⟩) ?_
      exact ⟨_, pre', .base rfl rfl,
        resolve_read_wellFormed hwf hl hb hdisj hwl hwb hto hlinks hbindings hroot,
        fun hview => resolve_shared_view hwf hl hb hdisj hwl hwb hto hlinks hcurrent hsequence
          hview (BC.Ctx.Le.refl Γ) hroot⟩
  | derefBox hv hP hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel
        (Value.GuardsKnown.resolveReservedAt hgReturned (hwf.guardsKnown hroot)) (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.derefBox rfl rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.deref]) hcapa
      exact ⟨out, π, .derefBox rfl hP hp, hrest⟩
  | derefMutBorrow hv hP hallow hi ih =>
      rcases hallow with hmut | himmut | hno
      · rw [hmut] at hcapa
        cases hcapa
      · rw [himmut] at hcapa
        cases hcapa
      · rw [hno] at hcapa
        cases hcapa
  | derefMutBorrowDerefCapa hv hP hk hle hi ih =>
      subst hv
      subst hk
      have he : Capa.deref δ = Capa.deref _ := hcapa
      cases Capa.deref.inj he
      refine resolve_lift hwf.declsWf hrel
        (Value.GuardsKnown.resolveReservedAt hgReturned (hwf.guardsKnown hroot)) (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.derefMutBorrow rfl rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.deref]) hcapa
      exact ⟨out, π, .derefMutBorrowDerefCapa rfl hP rfl hle hp, hrest⟩
  | @derefShrBorrow pre0 path0 path1 source inner result
      k projections a₀ initial a b currentType vis0 tail allProjs cap
      hv hloan hP hallow hi ih =>
      subst hv
      obtain ⟨πl, πa, vis1, b1, old, value, hloan₀, hle, hplace₀, hview₀⟩ := hwf.sbToSl hroot
      have hpath : path0 = πl := hwf.slUnique hloan₀ hloan
      subst path0
      have he := hloan₀.det hloan
      injection he with _ _ _ hinner
      subst hinner
      have hα : BC.LftLive Γ a₀ := by
        rcases hallow with hmut | ⟨γ, hk, hle⟩
        · rw [hmut] at hcapa
          cases hcapa
        · have he : Capa.deref δ = Capa.deref γ := hcapa.trans hk
          cases Capa.deref.inj he
          exact hle.live hδ
      obtain ⟨πl', vis', β', next, hloan', hle', hs⟩ :=
        resolve_sharedLoan_target hwf hl hb hdisj hwl hwb hto hlinks hloan₀ ⟨a₀, hα, hle⟩
      refine resolve_lift hwf.declsWf hrel
        (Value.GuardsKnown.resolveReservedAt hgReturned (hwf.guardsKnown hroot)) (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hloan₀.append (.shrLoan rfl rfl (.base rfl rfl))) hs (πl' ++ [PathElem.loan]) hcapa
      exact ⟨out, π, .derefShrBorrow rfl hloan' hP hallow hp, hrest⟩
  | enterDeadMutBorrow hv hallow hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel
        (Value.GuardsKnown.resolveReservedAt hgReturned (hwf.guardsKnown hroot)) (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.deadMutBorrow rfl rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.bot]) hcapa
      exact ⟨out, π, .enterDeadMutBorrow rfl hallow hp, hrest⟩
  | enterDeadShrBorrow hv hallow hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel
        (Value.GuardsKnown.resolveReservedAt hgReturned (hwf.guardsKnown hroot)) (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.deadShrBorrow rfl rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.bot]) hcapa
      exact ⟨out, π, .enterDeadShrBorrow rfl hallow hp, hrest⟩
  | enterSharedLoan hv hallow hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel
        (Value.GuardsKnown.resolveReservedAt hgReturned (hwf.guardsKnown hroot)) (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.shrLoan rfl rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.loan]) hcapa
      exact ⟨out, π, .enterSharedLoan rfl hallow hp, hrest⟩
  | enterVirtualMutLoan hv hallow hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel
        (Value.GuardsKnown.resolveReservedAt hgReturned (hwf.guardsKnown hroot)) (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.virtualMutLoan rfl rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.loan]) hcapa
      exact ⟨out, π, .enterVirtualMutLoan rfl hallow hp, hrest⟩
  | enterFakeMutLoan hv hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel
        (Value.GuardsKnown.resolveReservedAt hgReturned (hwf.guardsKnown hroot)) (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.fakeMutLoan rfl rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.loan]) hcapa
      exact ⟨out, π, .enterFakeMutLoan rfl hp, hrest⟩
  | enterActivatedResLoan hv hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel
        (Value.GuardsKnown.resolveReservedAt hgReturned (hwf.guardsKnown hroot)) (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.activatedResLoan rfl rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.loan]) hcapa
      exact ⟨out, π, .enterActivatedResLoan rfl hp, hrest⟩
  | enterActivatedResBorrow hv hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel
        (Value.GuardsKnown.resolveReservedAt hgReturned (hwf.guardsKnown hroot)) (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.activatedResBorrow rfl rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.loan]) hcapa
      exact ⟨out, π, .enterActivatedResBorrow rfl hp, hrest⟩
  | enterReservedLoan hv hk hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel
        (Value.GuardsKnown.resolveReservedAt hgReturned (hwf.guardsKnown hroot)) (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.resLoan rfl rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.loan]) hcapa
      exact ⟨out, π, .enterReservedLoan rfl hk hp, hrest⟩
  | enterVirtualBottom hv hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel
        (Value.GuardsKnown.resolveReservedAt hgReturned (hwf.guardsKnown hroot)) (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.bot rfl rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.bot]) hcapa
      exact ⟨out, π, .enterVirtualBottom rfl hp, hrest⟩
  | cyclicMutLoan hv hborrow hi ih =>
      subst hv
      obtain ⟨πb', β', promise', stored', next, hborrow', hs⟩ :=
        resolve_cmb_target hwf hl hb hdisj hwl hwb hto hlinks hborrow
      refine resolve_lift hwf.declsWf hrel
        (Value.GuardsKnown.resolveReservedAt hgReturned (hwf.guardsKnown hroot)) (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))) hs (πb' ++ [PathElem.cycle]) hcapa
      exact ⟨out, π, .cyclicMutLoan rfl hborrow' hp, hrest⟩
  | @cyclicResBorrow pre0 πl path source inner result vis0 k b₀ b β f fb p0 ts ts0 P Q cap
      hv hP hallow hloan hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel
        (Value.GuardsKnown.resolveReservedAt hgReturned (hwf.guardsKnown hroot)) (Or.inr ⟨_, hcapa.symm⟩) ?_
      by_cases hk : k = ℓ
      · subst k
        have hpath := hwf.loanUnique hl hloan rfl rfl
        subst πl
        have he := hloan.det hl
        obtain ⟨rfl, _, rfl, rfl, rfl, rfl, rfl⟩ := Value.cyclicResLoan.inj he
        have hs : SubtypeSteps D Δ Γ S (Value.resolveReservedAt ℓ returned inner) returned := by
          rw [Value.resolveReservedAt_id (resolve_current_absent hwf hl hb hdisj)]
          exact hsequence.subtypeSteps
        have hle : BC.LftLe Γ (some δ) (some b₀) := by
          rcases hallow with hmut | himmut | hno | ⟨γ, he, hle⟩
          · rw [hmut] at hcapa
            cases hcapa
          · rw [himmut] at hcapa
            cases hcapa
          · rw [hno] at hcapa
            cases hcapa
          · have hh : Capa.deref δ = Capa.deref γ := hcapa.trans he
            cases Capa.deref.inj hh
            exact hle
        obtain ⟨out, π, hp, hrest⟩ := ih
          (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl))) hs (pre' ++ [PathElem.deref]) hcapa
        refine ⟨out, π, ?_, hrest⟩
        simp only [Value.resolveReservedAt, ↓reduceIte]
        exact .derefMutBorrowDerefCapa rfl hP hcapa.symm hle hp
      · obtain ⟨πl', vis', b', ts', next, hloan', hs⟩ :=
          resolve_crl_target hwf hl hb hdisj hwl hwb hto hlinks hk hloan
        obtain ⟨out, π, hp, hrest⟩ := ih
          (hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl))) hs (πl' ++ [PathElem.loan]) hcapa
        refine ⟨out, π, ?_, hrest⟩
        simp only [Value.resolveReservedAt, if_neg hk]
        exact .cyclicResBorrow rfl hP hallow hloan' hp
  | fieldTuple hv hg hP hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel
        (Value.GuardsKnown.resolveReservedAt hgReturned (hwf.guardsKnown hroot)) (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.fieldTuple rfl hg rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.field _]) hcapa
      refine ⟨out, π, .fieldTuple rfl ?_ hP hp, hrest⟩
      simp only [Values.resolveReservedAt_eq_map, List.getElem?_map, hg, Option.map_some]
  | fieldAdt hv hg hP hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel
        (Value.GuardsKnown.resolveReservedAt hgReturned (hwf.guardsKnown hroot)) (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.fieldAdt rfl hg rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.field _]) hcapa
      refine ⟨out, π, .fieldAdt rfl ?_ hP hp, hrest⟩
      simp only [Values.resolveReservedAt_eq_map, List.getElem?_map, hg, Option.map_some]

include hwf hl hb hdisj hwl hwb hto hlinks hcurrent hsequence in
/-- Replay every shared lookup through the actual reserved resolution. The
    target binding-WF premise is supplied by the local preservation proof. -/
theorem Env.resolveReserved_sbToSl
    (hbindings : ∀ b ∈ Ω₂.bindings, b.2.WellFormed D Δ Γ S ∅ true)
    (hnosb : Ω.NoHardShrBorrow Γ) :
    ∀ {π_b k P a₀ initial β currentType},
      EnvRead Ω₂ π_b (.shrBorrow k P a₀ initial β currentType) →
      ∃ π_l π' vis α value result,
        EnvRead Ω₂ π_l (.shrLoan vis k α value) ∧ BC.LftLe Γ (some a₀) α ∧
        PlaceEval Γ Ω₂ (π_l ++ [PathElem.loan]) value P (.deref a₀) result π' ∧
        SharedSubtypeVT D Δ Γ S result initial := by
  intro πb k P a₀ initial β currentType hr
  obtain ⟨π₀, a, t, hsource⟩ := resolve_sharedBorrow_origin hl hwl hwb hlinks hr
  obtain ⟨πl₀, πa₀, vis₀, a₁, value₀, result₀, hloan, hle, hplace, hview⟩ := hwf.sbToSl hsource
  have halive := hnosb hsource
  obtain ⟨πl, vis', a', value', hloan', hle', hrel⟩ :=
    resolve_sharedLoan_target hwf hl hb hdisj hwl hwb hto hlinks hloan ⟨a₀, halive, hle⟩
  obtain ⟨result', π', hplace', hresultWf, hviews⟩ :=
    resolve_replay hwf hl hb hdisj hwl hwb hto hlinks hcurrent hsequence hbindings
      hplace (hloan.append (.shrLoan rfl rfl (.base rfl rfl))) halive hrel
      (πl ++ [PathElem.loan])
  exact ⟨πl, π', vis', a', value', result', hloan', .trans hle hle', hplace', hviews hview⟩

end

end BorrowCheck.LLBCA

end
