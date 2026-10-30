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
  | .cyclicResLoan vis k Α_c b₀ b f ts current =>
      if k = consumed then .ghost (.mutLoan vis k b₀ b f ts) current.hiddenOf.toList
      else .cyclicResLoan vis k Α_c b₀ b f ts (Value.resolveReservedAt consumed returned current)
  | .cyclicResBorrow k Α_c b₀ b f₀ f p ts =>
      if k = consumed then .mutBorrow k b₀ b f₀ f returned
      else .cyclicResBorrow k Α_c b₀ b f₀ f p ts
  | .ifThenElse s b v τ_i_0 τ => .ifThenElse s b (Value.resolveReservedAt consumed returned v) τ_i_0 τ
  | .var name v => .var name (Value.resolveReservedAt consumed returned v)
  | .tuple vs => .tuple (Values.resolveReservedAt consumed returned vs)
  | .mutBorrow k a₀ a p₀ p v => .mutBorrow k a₀ a p₀ p (Value.resolveReservedAt consumed returned v)
  | .cyclicMutBorrow k Α_c b p₀ p c₀ c v =>
      .cyclicMutBorrow k Α_c b p₀ p c₀ c (Value.resolveReservedAt consumed returned v)
  | .virtualMutLoan a₀ a v f ts => .virtualMutLoan a₀ a (Value.resolveReservedAt consumed returned v) f ts
  | .fakeMutLoan a v => .fakeMutLoan a (Value.resolveReservedAt consumed returned v)
  | .shrLoan vis k a v => .shrLoan vis k a (Value.resolveReservedAt consumed returned v)
  | .resLoan res k a₀ a p v vis b₀ b f ts =>
      .resLoan res k a₀ a p (Value.resolveReservedAt consumed returned v) vis b₀ b f ts
  | .activatedResLoan a p c b f v ηs => .activatedResLoan a p c b f (Value.resolveReservedAt consumed returned v) ηs
  | .activatedResBorrow a p b f v => .activatedResBorrow a p b f (Value.resolveReservedAt consumed returned v)
  | .ghost v ηs => .ghost (Value.resolveReservedAt consumed returned v) ηs
  | .box v => .box (Value.resolveReservedAt consumed returned v)
  | .adt T n cons as ts vs ηs => .adt T n cons as ts (Values.resolveReservedAt consumed returned vs) ηs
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
    (s : SymbolId) (b : Bool) (v : Value) (τ_i_0 τ : BC.Value) :
    Value.resolveReservedAt k r (.ifThenElse s b v τ_i_0 τ) =
      .ifThenElse s b (Value.resolveReservedAt k r v) τ_i_0 τ := rfl

private theorem Values.resolveReservedAt_eq_map (consumed : LoanId) (returned : Value) (vs : List Value) :
    Values.resolveReservedAt consumed returned vs = vs.map (Value.resolveReservedAt consumed returned) := by
  induction vs with
  | nil => rfl
  | cons v vs ih => simp only [Values.resolveReservedAt, List.map_cons, ih]

private theorem resolve_deadMutBorrow (k : LoanId) (r : Value) (a : Option Lifetime)
    (p₀ p c₀ c : BC.Value) :
    Value.resolveReservedAt k r (.deadMutBorrow a p₀ p c₀ c ηr₃) =
      .deadMutBorrow a p₀ p c₀ c ηr₃ := rfl

private theorem resolve_deadShrBorrow (k : LoanId) (r : Value) (a : Option Lifetime)
    (t₀ t : BC.Value) :
    Value.resolveReservedAt k r (.deadShrBorrow a t₀ t) =
      .deadShrBorrow a t₀ t := rfl

private theorem resolve_bot (k : LoanId) (r : Value) (t : BC.Value) (v : Option Value) :
    Value.resolveReservedAt k r (.bot v t) = .bot (v.map (Value.resolveReservedAt k r)) t := by
  cases v with
  | none | some => rfl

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
  case lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | fnPtr => intros; rfl
  case ifThenElse =>
      intro s b child other₀ other ih hn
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
  case virtualMutLoan | fakeMutLoan | shrLoan | resLoan | activatedResLoan | activatedResBorrow
    | ghost =>
      intros; rename_i ih hn
      have he := ih (hn.child (e := .loan) rfl)
      simp only [Value.resolveReservedAt, he]
  case cyclicResLoan =>
      intro vis k A b₀ b f ts current ih hn
      have hne : k ≠ consumed := hn (.base rfl rfl) rfl
      have he := ih (fun hr hd => hn (.cyclicResLoan rfl rfl hr) hd)
      simp only [Value.resolveReservedAt, if_neg hne, he]
  case cyclicResBorrow =>
      intro k A b₀ b f₀ f p ts hn
      have hne : k ≠ consumed := hn (.base rfl rfl) rfl
      simp only [Value.resolveReservedAt, if_neg hne]
  case deadMutBorrow =>
      intro a p₀ p c₀ c _ hn
      rfl
  case deadShrBorrow =>
      intro a t₀ t hn
      rfl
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
      intro T n cons as ts vs ηs ih hn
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
      Value.resolveReservedAt consumed returned new = Value.resolveReservedAt consumed returned old)
    (hnc : ∀ {Q R vis A b₀ b f ts c}, P = Q ++ PathElem.loan :: R →
      ¬ Read source Q (.cyclicResLoan vis consumed A b₀ b f ts c)) :
    Value.resolveReservedAt consumed returned target = Value.resolveReservedAt consumed returned source := by
  revert himage hnc
  induction hw with
  | base hp ht =>
      intro himage hnc
      subst_vars
      exact himage (.base rfl rfl)
  | var hs hp ht hi ih | derefBox hs hp ht hi ih | derefMutBorrow hs hp ht hi ih
  | cyclicMutBorrow hs hp ht hi ih
  | virtualMutLoan hs hp ht hi ih | fakeMutLoan hs hp ht hi ih | shrLoan hs hp ht hi ih
  | resLoan hs hp ht hi ih | activatedResLoan hs hp ht hi ih | activatedResBorrow hs hp ht hi ih
  | bot hs hp ht hi ih | ifThenElse hs hp ht hi ih | ghost hs hp ht hi ih =>
      intro himage hnc
      subst_vars
      have he := ih (fun hr => himage (Read.cons_iff.mpr ⟨_, rfl, hr⟩))
        (fun hQ hr => hnc (by rw [hQ, List.cons_append]) (Read.cons_iff.mpr ⟨_, rfl, hr⟩))
      simp only [Value.resolveReservedAt, he]
  | @cyclicResLoan source new target current next vis k A b₀ b f ts P Q hs hp ht hi ih =>
      intro himage hnc
      subst_vars
      by_cases hk : k = consumed
      · subst hk
        exact (hnc (Q := []) rfl (.base rfl rfl)).elim
      · have he := ih (fun hr => himage (.cyclicResLoan rfl rfl hr))
          (fun hQ hr => hnc (by rw [hQ, List.cons_append]) (.cyclicResLoan rfl rfl hr))
        simp only [Value.resolveReservedAt, if_neg hk, he]
  | @fieldTuple source child new target next vs i P Q hs hg hp ht hi ih =>
      intro himage hnc
      subst_vars
      have he := ih (fun hr => himage (.fieldTuple rfl hg rfl hr))
        (fun hQ hr => hnc (by rw [hQ, List.cons_append]) (.fieldTuple rfl hg rfl hr))
      obtain ⟨hbound, hget⟩ := List.getElem?_eq_some_iff.mp hg
      have hset := List.set_getElem_self (vs.map (Value.resolveReservedAt consumed returned)) i
        (by simpa using hbound)
      simp only [List.getElem_map, hget] at hset
      simp only [Value.resolveReservedAt, Values.resolveReservedAt_eq_map, List.map_set, he, hset]
  | @fieldAdt source child new target next T n cons as ts vs ηs i P Q hs hg hp ht hi ih =>
      intro himage hnc
      subst_vars
      have he := ih (fun hr => himage (.fieldAdt rfl hg rfl hr))
        (fun hQ hr => hnc (by rw [hQ, List.cons_append]) (.fieldAdt rfl hg rfl hr))
      obtain ⟨hbound, hget⟩ := List.getElem?_eq_some_iff.mp hg
      have hset := List.set_getElem_self (vs.map (Value.resolveReservedAt consumed returned)) i
        (by simpa using hbound)
      simp only [List.getElem_map, hget] at hset
      simp only [Value.resolveReservedAt, Values.resolveReservedAt_eq_map, List.map_set, he, hset]

/-- Off the `loan` entry of a cyclic reserved loan, the children of `resolveReservedAt v` are the
    resolved children of `v`. -/
private theorem Value.childAt_resolveReservedAt {consumed : LoanId} {returned v c : Value}
    {e : PathElem} (hc : v.childAt e = some c)
    (hcrl : ∀ vis' ℓ' Α_c β₀ β τ_f τs v_c, e = .loan →
      v ≠ .cyclicResLoan vis' ℓ' Α_c β₀ β τ_f τs v_c) :
    (Value.resolveReservedAt consumed returned v).childAt e =
      some (Value.resolveReservedAt consumed returned c) := by
  cases v with
  | cyclicResLoan vis' ℓ' Α_c β₀ β τ_f τs v_c =>
      cases e with
      | loan => exact (hcrl vis' ℓ' Α_c β₀ β τ_f τs v_c rfl rfl).elim
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          simp only [Value.resolveReservedAt, Value.childAt, Values.resolveReservedAt_eq_map,
            List.getElem?_map, hc, Option.map_some]
      | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hc
  | adt T n cons αs τs vs ηs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          simp only [Value.resolveReservedAt, Value.childAt, Values.resolveReservedAt_eq_map,
            List.getElem?_map, hc, Option.map_some]
      | var | deref | loan | bot | cycle | ifThenElse => simp [Value.childAt] at hc
  | bot o τ =>
      cases o with
      | none => cases e with
        | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | some u =>
          cases e with
          | bot =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp [Value.resolveReservedAt, Value.childAt]
          | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | lit | fnPtr | resBorrow | cyclicResBorrow | mutLoan | deadMutBorrow | shrBorrow
  | deadShrBorrow | cyclicMutLoan =>
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | resLoan | activatedResLoan | activatedResBorrow | ghost | var | mutBorrow | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | box | ifThenElse =>
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse =>
          revert hc
          simp only [Value.childAt, Value.resolveReservedAt, Option.some.injEq, reduceCtorEq,
            IsEmpty.forall_iff]
          first
          | done
          | (intro heq; rw [heq])

/-- The head condition of a path entering a child of `x` holds at `resolveReservedAt x`. -/
private theorem HiddenHeadCond.resolveReservedAt {Γ : BC.LftCtx} {«λ» : Lifetime}
    {consumed : LoanId} {returned x c : Value} {e : PathElem} (h : HiddenHeadCond Γ «λ» x e)
    (hc : x.childAt e = some c) :
    HiddenHeadCond Γ «λ» (Value.resolveReservedAt consumed returned x) e := by
  cases x with
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
      simp only [Value.resolveReservedAt]
      exact h.mutBorrow
  | resLoan res ℓ a₀ α p v vis b₀ β f ts =>
      simp only [Value.resolveReservedAt]
      exact h.resLoan
  | cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v =>
      cases e with
      | cycle => exact (h.1 ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v rfl rfl).elim
      | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicResLoan vis ℓ Α_c b₀ β f ts v =>
      cases e with
      | loan => exact (h.2.1 vis ℓ Α_c b₀ β f ts v rfl rfl).elim
      | var | deref | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicResBorrow =>
      cases e with
      | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | bot o τ =>
      cases o with
      | none =>
          cases e with
          | var | deref | loan | bot | cycle | field | ifThenElse => simp [Value.childAt] at hc
      | some u =>
          exact HiddenHeadCond.of_ne
            (fun _ _ _ _ _ _ _ _ h => by simp [Value.resolveReservedAt] at h)
            (fun _ _ _ _ _ _ _ _ h => by simp [Value.resolveReservedAt] at h)
            (fun _ _ _ _ _ _ h => by simp [Value.resolveReservedAt] at h)
            (fun _ _ _ _ _ _ _ _ _ _ _ h => by simp [Value.resolveReservedAt] at h)
  | lit | fnPtr | resBorrow | mutLoan | deadMutBorrow | shrBorrow | deadShrBorrow
  | cyclicMutLoan | activatedResLoan | activatedResBorrow | ghost | var | tuple
  | virtualMutLoan | fakeMutLoan | shrLoan | box | adt | ifThenElse =>
      exact HiddenHeadCond.of_ne
        (fun _ _ _ _ _ _ _ _ h => by simp [Value.resolveReservedAt] at h)
        (fun _ _ _ _ _ _ _ _ h => by simp [Value.resolveReservedAt] at h)
        (fun _ _ _ _ _ _ h => by simp [Value.resolveReservedAt] at h)
        (fun _ _ _ _ _ _ _ _ _ _ _ h => by simp [Value.resolveReservedAt] at h)

/-- A read below `v` along a path whose segment conditions hold is a read below
    `resolveReservedAt v` (of the resolved value), along which the conditions still hold. -/
private theorem HiddenPathConds.resolveReservedAt {Γ : BC.LftCtx} {«λ» : Lifetime}
    {consumed : LoanId} {returned : Value} : ∀ {P : PathElems} {v w : Value}, Read v P w →
      HiddenPathConds Γ «λ» v P →
      HiddenPathConds Γ «λ» (Value.resolveReservedAt consumed returned v) P ∧
        Read (Value.resolveReservedAt consumed returned v) P
          (Value.resolveReservedAt consumed returned w) := by
  intro P
  induction P with
  | nil =>
      intro v w hr _
      have hw := Read.det hr (.base rfl rfl)
      subst hw
      exact ⟨ShcPath.nil, .base rfl rfl⟩
  | cons e Q ih =>
      intro v w hr h
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hh := ShcPath.head h
      have hc' := Value.childAt_resolveReservedAt (consumed := consumed) (returned := returned)
        hc hh.2.1
      obtain ⟨hcond, hread⟩ := ih hrc (ShcPath.tail hc h)
      have hh' := hh.resolveReservedAt (consumed := consumed) (returned := returned) hc
      exact ⟨ShcPath.step hc' hh'.1 hh'.2.1 hh'.2.2.1 hh'.2.2.2 hcond,
        Read.cons_iff.mpr ⟨_, hc', hread⟩⟩

private theorem EnvWrite.resolve_image_outside
    {consumed : LoanId} {returned : Value} {Ω Ω' : Env} {p q : Path} {old new v : Value}
    (hw : EnvWrite Ω p new Ω') (hold : EnvRead Ω p old)
    (hr : EnvRead Ω q v) (hn : ¬ Path.IsPrefix p q)
    (himage : Value.resolveReservedAt consumed returned new = Value.resolveReservedAt consumed returned old)
    (hbc : new.toBC = old.toBC)
    (hnc : ∀ {π' vis A b₀ b f ts c}, EnvRead Ω π' (.cyclicResLoan vis consumed A b₀ b f ts c) →
      ¬ Path.IsPrefix (π' ++ [PathElem.loan]) p) :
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
    refine ⟨w, hout.read_written, Value.resolveReservedAt_write_image hinner ?_ ?_,
      hinner.toBC_congr hlocal hbc⟩
    · intro previous hread
      rw [hread.det hlocal]
      exact himage
    · intro Q R vis A b₀ b f ts c hS hread
      refine hnc (hr.append hread) ⟨rfl, R, ?_⟩
      subst hS
      simp [List.append_assoc]
  · exact ⟨v, (hw.read_disjoint ⟨hn, hp⟩).mpr hr, rfl, rfl⟩

section

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
  {Ω Ω₁ Ω₂ : Env} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
  {β₀ β_l : Lifetime} {β_b : Option Lifetime}
  {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current returned : Value}
  (hwf : Env.WellFormed D Δ Γ Ω true)
  (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
  (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
  (hdisj : Path.Disjoint π_l π_b)
  (hwl : EnvWrite Ω π_l (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList) Ω₁)
  (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂)
  (hto : returned.toBC = latestFuture p ts_b)
  (hlinks : SequenceLinks D Δ Γ Ω.loanSet current returned)
  (hcyc : returned.cyclicSet ⊆ current.cyclicSet)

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
      (Env.AnnotationsWf.of_wellFormed hwf.bindingsWf)
          (fun q hq => (hwf.bindingsWf q hq).weak hwf.declsWf) hwf.declsWf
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
      Value.resolveReservedAt ℓ returned
          (.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList) =
        Value.resolveReservedAt ℓ returned old := by
    intro old hread
    rw [hread.det hl]
    simp only [Value.resolveReservedAt, ↓reduceIte]
  have hfirst : ∃ mid, EnvRead Ω₁ π mid ∧
      Value.resolveReservedAt ℓ returned mid = Value.resolveReservedAt ℓ returned v ∧ mid.toBC = v.toBC := by
    have hbc : (Value.ghost (.mutLoan vis ℓ β₀ β_l f_l ts_l) current.hiddenOf.toList).toBC =
        (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).toBC := by
      cases vis with
      | false => simp only [Value.toBC]
      | true => simp only [Value.toBC, BC.LftVar.ofOpt_some]
    by_cases he : π = π_l
    · subst π
      exact ⟨_, hwl.read_written, himageL hr, hbc.trans (congrArg Value.toBC (hr.det hl)).symm⟩
    · refine hwl.resolve_image_outside hl hr (fun hp => he (houtside hp)) (himageL hl) hbc ?_
      intro π' _ _ _ _ _ _ _ hr' hpre
      have he' := hwf.loanUnique hl hr' rfl rfl
      subst he'
      have h2 : π'.projs ++ [PathElem.loan] <+: π'.projs := hpre.2
      have hlen := h2.length_le
      simp only [List.length_append, List.length_singleton] at hlen
      omega
  obtain ⟨mid, hmid, he₁, hbc₁⟩ := hfirst
  have hb₁ := (hwl.read_disjoint hdisj).mpr hb
  have himageB : ∀ {old}, EnvRead Ω₁ π_b old →
      Value.resolveReservedAt ℓ returned (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned) =
        Value.resolveReservedAt ℓ returned old := by
    intro old hread
    rw [hread.det hb₁]
    simp only [Value.resolveReservedAt, ↓reduceIte, hf]
  have hsecond : ∃ target, EnvRead Ω₂ π target ∧
      Value.resolveReservedAt ℓ returned target = Value.resolveReservedAt ℓ returned mid ∧
      target.toBC = mid.toBC := by
    have hbc : (Value.mutBorrow ℓ β₀ β_b f_b_0 f_b returned).toBC =
        (Value.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b).toBC := by
      simp only [Value.toBC, hto]
    by_cases he : π = π_b
    · subst π
      exact ⟨_, hwb.read_written, himageB hmid, hbc.trans (congrArg Value.toBC (hmid.det hb₁)).symm⟩
    · have hn : ¬ Path.IsPrefix π_b π := by
        intro hp
        exact he (hb₁.leaf_prefix_eq hmid hp
          (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)).1
      refine hwb.resolve_image_outside hb₁ hmid hn (himageB hb₁) hbc ?_
      intro π' _ _ _ _ _ _ _ hr' hpre
      rcases hwl.clearLoan_loan_cases hr' rfl with ⟨_, hv⟩ | ⟨previous, hs, hid, hnp⟩
      · cases hv
      · have he' := hwf.loanUnique hl hs rfl hid
        subst he'
        exact hnp ⟨rfl, List.prefix_rfl⟩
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
    · have hne : v ≠ .cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current := by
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
    (hbindings : ∀ b ∈ Ω₂.bindings, b.2.WellFormed D Δ Γ ∅ true)
    {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    ∃ Α, (Value.resolveReservedAt ℓ returned v).WellFormed D Δ Γ Α true := by
  rcases resolve_read_image hwf hl hb hdisj hwl hwb hto hlinks hr with hn | ⟨ht, he⟩
  · rw [Value.resolveReservedAt_id hn]
    exact hwf.wellFormed_read hr
  · exact ⟨_, Env.wellFormed_read_at hbindings ht hwf.declsWf⟩

include hwf hl hb hdisj hwl hwb hto hlinks in
private theorem resolve_read_toBC {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    (Value.resolveReservedAt ℓ returned v).toBC = v.toBC := by
  rcases resolve_read_image hwf hl hb hdisj hwl hwb hto hlinks hr with hn | ⟨ht, he⟩
  · rw [Value.resolveReservedAt_id hn]
  · exact he

variable {Αs : BC.LftSet} (hcurrent : HasType D Δ Γ ∅ current p)
  (hsequence : subtypedValSequence D Δ (.ext Γ) Αs Ω.loanSet current (p :: ts_b) returned)

include hwf hl hb hcurrent hsequence in
private theorem resolve_returned_view {m : BC.ExtSubtypeMode} (hm : m.IsShared)
    {τ : BC.Value} (hτ : τ ∈ p :: ts_b) :
    SharedSubtypeVT D Δ Γ m returned τ := by
  have hwCurrent := (Env.wellFormed_read_at hwf.bindingsWf hl hwf.declsWf).2.2.2.1
  have hwBorrow := Env.wellFormed_read_at hwf.bindingsWf hb hwf.declsWf
  have hs₂ : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m p τ :=
    BC.ExtSubtype.shared_change_alpha hm
      (BC.ExtSubtype.regular_to_shared hm (hwBorrow.2.2.2.2.1.mem_subtype hτ)) ∅
  have hshc : Value.SatBelowMode Γ ∅ m current :=
    by
      /- TODO(exadt-w3): S-ADT. The returned value's shared view in the mode
         `m = shared-exists(ρ)` needs `Γ ⊢ η ≥ ρ` for its folded ADT values
         (`shared_hidden_constraints(Γ, m, current)`), which the resolution does not carry. -/
      sorry
  have hnone := List.mem_singleton_self (none : Option Lifetime)
  have hv₁ := SharedSubtypeVTB.trans_hasType hnone hm hwf.declsWf hwCurrent hshc
    (hwCurrent.shared_toBCB hnone hm hwf.declsWf hshc) hcurrent
  have hv := SharedSubtypeVTB.trans_none hnone hm hwf.declsWf hwCurrent hshc hv₁ hs₂
  exact (hsequence.subtypeSteps.sharedSubtypeB_none hnone hwf.declsWf hm
    ⟨_, hwCurrent.to_allowDead hwf.declsWf⟩ hshc hv).toVT

/-- `strict(m)` is never a `shared-exists` mode. -/
private theorem strict_not_exists (m : BC.ExtSubtypeMode) :
    ¬ ∃ ρ, m.strict = .sharedExists ρ := by
  rintro ⟨ρ, h⟩
  cases m with
  | sharedExists _ => cases h
  | regular => cases h
  | fnptr => cases h
  | sharedStrict => cases h

/-- Crossing a mutable borrow or a reserved loan only reaches a `shared-exists` mode from a
    `shared-exists` mode. -/
private theorem cross_exists_of {Γ : BC.LftCtx} {m : BC.ExtSubtypeMode} {β : Option Lifetime}
    (h : ∃ ρ, BC.ExtSubtypeMode.cross Γ m β = .sharedExists ρ) :
    ∃ ρ, m = .sharedExists ρ := by
  obtain ⟨ρ, h⟩ := h
  cases m with
  | sharedExists ρ' => exact ⟨ρ', rfl⟩
  | regular => cases h
  | fnptr => cases h
  | sharedStrict => cases h

include hwf hl hb hdisj hwl hwb hto hlinks hcurrent hsequence in
private theorem resolve_shared_view {Γ' : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
    {τ : BC.Value} (hview : SharedSubtypeVT D Δ Γ' m v τ) :
    m.IsShared → BC.Ctx.Le Γ Γ' → ((∃ ρ, m = .sharedExists ρ) → Γ' = Γ) →
      ∀ {π}, EnvRead Ω π v →
      SharedSubtypeVT D Δ Γ' m (Value.resolveReservedAt ℓ returned v) τ := by
  induction hview with
  | symbolicElim hv ht hi ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .symbolicElim rfl ht hi
  | symbolicSubtype hv ht hs =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .symbolicSubtype rfl ht hs
  | ifThenElseTrue hv ht hi hpin ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .ifThenElseTrue rfl ht
        (ih hm hΓ hΓeq (hr.append (.ifThenElse rfl rfl (.base rfl rfl)))) hpin
  | ifThenElseFalse hv ht hpin hi ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .ifThenElseFalse rfl ht hpin
        (ih hm hΓ hΓeq (hr.append (.ifThenElse rfl rfl (.base rfl rfl))))
  | lit hv ht hs =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .lit rfl ht hs
  | fnPtr hv hτ hs =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .fnPtr rfl hτ hs
  | var hv ht hx =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .var rfl ht hx
  | tuple hv ht hlen hs ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      simp only [Value.resolveReservedAt, Values.resolveReservedAt_eq_map]
      refine .tuple rfl ht (by simpa using hlen) ?_
      intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi hm hΓ hΓeq
        (hr.append (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
  | mutBorrow hv ht hge hc hs ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .mutBorrow rfl ht hge hc
        (ih hm.strict_isShared hΓ (strict_not_exists _).elim (hr.append (.derefMutBorrow rfl rfl (.base rfl rfl))))
  | mutBorrowExists hv ht hmρ hγ hβ hc hs hsub ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .mutBorrowExists rfl ht hmρ hγ hβ hc
        (ih (hm.cross_isShared _ _) hΓ (fun h => hΓeq (cross_exists_of h)) (hr.append (.derefMutBorrow rfl rfl (.base rfl rfl)))) hsub
  | cyclicMutBorrow hv ht hge hc hs =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .cyclicMutBorrow rfl ht hge hc hs
  | cyclicMutBorrowExists hv ht hmρ hge hc hs =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .cyclicMutBorrowExists rfl ht hmρ hge hc hs
  | deadMutBorrow hv ht hge hc hs =>
      intro hm hΓ hΓeq π hr
      subst hv
      rw [resolve_deadMutBorrow]
      exact .deadMutBorrow rfl ht hge hc hs
  | deadMutBorrowExists hv ht hmρ hge hc hs =>
      intro hm hΓ hΓeq π hr
      subst hv
      rw [resolve_deadMutBorrow]
      exact .deadMutBorrowExists rfl ht hmρ hge hc hs
  | shrBorrow hv ht hge hs =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .shrBorrow rfl ht hge hs
  | deadShrBorrow hv ht hge hs =>
      intro hm hΓ hΓeq π hr
      subst hv
      rw [resolve_deadShrBorrow]
      exact .deadShrBorrow rfl ht hge hs
  | mutLoan hv hle hmem hs =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .mutLoan rfl hle hmem hs
  | mutLoanExists hv hmρ hle hmem hs =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .mutLoanExists rfl hmρ hle hmem hs
  | cyclicMutLoan hv hmem hs =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .cyclicMutLoan rfl hmem hs
  | virtualMutLoan hv hle hmem hs =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .virtualMutLoan rfl hle hmem hs
  | virtualMutLoanExists hv hmρ hle hmem hs =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .virtualMutLoanExists rfl hmρ hle hmem hs
  | fakeMutLoan hv ht hle hs ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .fakeMutLoan rfl ht hle
        (ih hm.strict_isShared hΓ (strict_not_exists _).elim (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl))))
  | fakeMutLoanExists hv ht hmρ hle hs ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .fakeMutLoanExists rfl ht hmρ hle
        (ih BC.ExtSubtypeMode.isShared_sharedStrict hΓ (fun ⟨_, h⟩ => by cases h)
          (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl))))
  | shrLoan hv ht hs ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .shrLoan rfl ht (ih hm hΓ hΓeq (hr.append (.shrLoan rfl rfl (.base rfl rfl))))
  | box hv ht hs ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .box rfl ht (ih hm hΓ hΓeq (hr.append (.derefBox rfl rfl (.base rfl rfl))))
  | botBot hv ht hc =>
      intro hm hΓ hΓeq π hr
      subst hv
      rw [resolve_bot]
      exact .botBot rfl ht hc
  | virtualMutLoanSkip hv hs ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .virtualMutLoanSkip rfl
        (ih hm hΓ hΓeq (hr.append (.virtualMutLoan rfl rfl (.base rfl rfl))))
  | fakeMutLoanSkip hv hs ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .fakeMutLoanSkip rfl (ih hm hΓ hΓeq (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl))))
  | ghost hv hs ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .ghost rfl (ih hm hΓ hΓeq (hr.append (.ghost rfl rfl (.base rfl rfl))))
  | botEnter hv hs ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .botEnter rfl (ih hm hΓ hΓeq (hr.append (.bot rfl rfl (.base rfl rfl))))
  | shrLoanLeft hv hs ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .shrLoanLeft rfl (ih hm hΓ hΓeq (hr.append (.shrLoan rfl rfl (.base rfl rfl))))
  | activatedResLoanSkip hv hs ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .activatedResLoanSkip rfl
        (ih hm hΓ hΓeq (hr.append (.activatedResLoan rfl rfl (.base rfl rfl))))
  | activatedResBorrowSkip hv hs ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .activatedResBorrowSkip rfl
        (ih hm hΓ hΓeq (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl))))
  | activatedResLoan hv ht hd hp hc hs ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .activatedResLoan rfl ht hd hp hc
        (ih hm hΓ hΓeq (hr.append (.activatedResLoan rfl rfl (.base rfl rfl))))
  | activatedResBorrow hv ht hs ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .activatedResBorrow rfl ht
        (ih hm hΓ hΓeq (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl))))
  | resLoan hv ha hb' hp hc hmem hs ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .resLoan rfl ha hb' hp
        (ih hm.strict_isShared hΓ (strict_not_exists _).elim (hr.append (.resLoan rfl rfl (.base rfl rfl)))) hmem hs
  | resLoanExists hv hmρ hμ ha hb' hp hc hmem hs ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .resLoanExists rfl hmρ hμ ha hb' hp
        (ih ((BC.ExtSubtypeMode.isShared_sharedExists _).cross_isShared _ _) hΓ
          (fun _ => hΓeq ⟨_, hmρ⟩) (hr.append (.resLoan rfl rfl (.base rfl rfl)))) hmem hs
  | resBorrow hv ha hb' hmem hf hs =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .resBorrow rfl ha hb' hmem hf hs
  | resBorrowExists hv hmρ ha hb' hmem hc hs =>
      intro hm hΓ hΓeq π hr
      subst hv
      exact .resBorrowExists rfl hmρ ha hb' hmem hc hs
  | cyclicResLoan hv hle hmem hs =>
      intro hm hΓ hΓeq π hr
      subst hv
      simp only [Value.resolveReservedAt]
      split
      · exact .ghost rfl (.mutLoan rfl hle hmem hs)
      · exact .cyclicResLoan rfl hle hmem hs
  | cyclicResLoanExists hv hmρ hle hmem hs =>
      intro hm hΓ hΓeq π hr
      subst hv
      simp only [Value.resolveReservedAt]
      split
      · exact .ghost rfl (.mutLoanExists rfl hmρ hle hmem hs)
      · exact .cyclicResLoanExists rfl hmρ hle hmem hs
  | cyclicResBorrow hv ht hge hmem hc hs =>
      intro hm hΓ hΓeq π hr
      subst hv
      simp only [Value.resolveReservedAt]
      split
      · subst_vars
        have hpath := hwf.borrowUnique hb hr rfl rfl
        rw [hpath] at hr
        have he := hr.det hb
        obtain ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Value.cyclicResBorrow.inj he
        have hbase := resolve_returned_view hwf hl hb hcurrent hsequence hm.strict_isShared hmem
        have hwCurrent := (Env.wellFormed_read_at hwf.bindingsWf hl hwf.declsWf).2.2.2.1
        obtain ⟨Α, hwReturned⟩ := hsequence.subtypeSteps.wellFormed hwf.declsWf ⟨_, hwCurrent⟩
        exact .mutBorrow rfl rfl hge hc
          (by
            rw [hm.strict_eq] at hbase hs ⊢
            exact SharedSubtypeVT.trans_strict hwf.declsWf hwReturned
              (hbase.mono_of_wf hwf.declsWf hwReturned hΓ) hs)
      · exact .cyclicResBorrow rfl ht hge hmem hc hs
  | cyclicResBorrowExists hv ht hmρ hge hmem hc hs =>
      intro hm hΓ hΓeq π hr
      subst hv
      simp only [Value.resolveReservedAt]
      split
      · subst_vars
        have hpath := hwf.borrowUnique hb hr rfl rfl
        rw [hpath] at hr
        have he := hr.det hb
        obtain ⟨_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Value.cyclicResBorrow.inj he
        have hwCurrent := (Env.wellFormed_read_at hwf.bindingsWf hl hwf.declsWf).2.2.2.1
        obtain ⟨Α, hwReturned⟩ := hsequence.subtypeSteps.wellFormed hwf.declsWf ⟨_, hwCurrent⟩
        obtain rfl := hΓeq ⟨_, rfl⟩
        refine .mutBorrowExists rfl rfl rfl (.refl rfl) hge (BC.Compat.refl rfl)
          (resolve_returned_view hwf hl hb hcurrent hsequence (hm.cross_isShared _ _) hmem) ?_
        -- TODO(exadt-w1): SharedSubtype-CyclicReservedBorrow-Exists now relates
        -- `&β₀ mut (τ_f,0 | τ_view)` to `τ` by a pinned relation `hs` in `m`, while
        -- SharedSubtype-MutableBorrow-Exists (the resolved live borrow) takes a single extended
        -- step in `ext(Γ)`. Missing: absorbing the leading pinned steps into the content view
        -- (`SharedSubtypeVT.trans` for a pinned step, as for `SharedSubtypeVT.coreChild_skip`),
        -- or a pinned premise in SharedSubtype-MutableBorrow-Exists.
        sorry
      · exact .cyclicResBorrowExists rfl ht hmρ hge hmem hc hs
  | adt hv ht hd hα hlenτ hcompat hn hη hηρ hf hlen hs ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      simp only [Value.resolveReservedAt, Values.resolveReservedAt_eq_map]
      refine .adt rfl ht hd hα hlenτ hcompat hn hη hηρ hf (by simpa using hlen) ?_
      intro i hi hi'
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi hi' hm hΓ hΓeq
        (hr.append (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
  | adtView hv ht hmρ hd hα hlenτ hcompat hn hf hlen hs ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      simp only [Value.resolveReservedAt, Values.resolveReservedAt_eq_map]
      refine .adtView rfl ht hmρ hd hα hlenτ hcompat hn hf (by simpa using hlen) ?_
      intro i hi hi'
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi hi' hm hΓ hΓeq
        (hr.append (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
  | cons hv ht hlenτ hcompat hlen hs ih =>
      intro hm hΓ hΓeq π hr
      subst hv
      simp only [Value.resolveReservedAt, Values.resolveReservedAt_eq_map]
      refine .cons rfl ht hlenτ hcompat (by simpa using hlen) ?_
      intro i hi
      simp only [List.length_map] at hi
      simp only [List.getElem_map]
      exact ih i hi hm hΓ hΓeq
        (hr.append (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)))
  | bot ht hc =>
      intro hm hΓ hΓeq π hr
      exact .bot ht
        (by simpa only [CompatType, resolve_read_toBC hwf hl hb hdisj hwl hwb hto hlinks hr]
          using hc)
  | resLoanDeadRight ht hd hp hc hs ih =>
      intro hm hΓ hΓeq π hr
      exact .resLoanDeadRight ht hd hp hc (ih hm hΓ hΓeq hr)
  | resBorrowRight ht hs ih =>
      intro hm hΓ hΓeq π hr
      exact .resBorrowRight ht (ih hm hΓ hΓeq hr)
  | mutLoanRight ht hs ih =>
      intro hm hΓ hΓeq π hr
      exact .mutLoanRight ht (ih BC.ExtSubtypeMode.isShared_sharedStrict
        (by rw [LftCtx.kill_toLftCtx]; exact hΓ.trans (BC.Ctx.Le.kill_self _ _))
        (fun ⟨_, h⟩ => by cases h) hr)
  | shrLoanRight ht hs ih =>
      intro hm hΓ hΓeq π hr
      exact .shrLoanRight ht (ih hm hΓ hΓeq hr)
  | mutLoanRightExists ht hmρ hs hsub ih =>
      intro hm hΓ hΓeq π hr
      exact .mutLoanRightExists ht hmρ (ih hm hΓ hΓeq hr) hsub
  | resBorrowRightExists ht hmρ hs hsub ih =>
      intro hm hΓ hΓeq π hr
      exact .resBorrowRightExists ht hmρ (ih hm hΓ hΓeq hr) hsub
  | lower hmρ hle hs ih =>
      intro hm hΓ hΓeq π hr
      exact .lower hmρ hle
        (ih (BC.ExtSubtypeMode.isShared_sharedExists _) hΓ (fun _ => hΓeq ⟨_, hmρ⟩) hr)

/-- The relation between a content of `Ω` and the content of its image after the resolution:
    the positional resolution, or subtyping steps when the content holds no part of the
    resolved pair. -/
private def ResolveRel (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (consumed : LoanId)
    (returned inner next : Value) : Prop :=
  next = Value.resolveReservedAt consumed returned inner ∨
    (NoConsumedReserved consumed inner ∧ SubtypeSteps D Δ Γ inner next)

private theorem ResolveRel.steps {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {consumed : LoanId}
    {returned inner next : Value} (h : ResolveRel D Δ Γ consumed returned inner next) :
    SubtypeSteps D Δ Γ (Value.resolveReservedAt consumed returned inner) next := by
  rcases h with heq | ⟨hn, hs⟩
  · subst heq
    exact .refl
  · rw [Value.resolveReservedAt_id hn]
    exact hs

include hwf hl hb hdisj hwl hwb hto hlinks in
private theorem resolve_sharedLoan_target
    {π : Path} {vis' : Bool} {k : LoanId} {α : Option Lifetime} {inner : Value}
    (hr : EnvRead Ω π (.shrLoan vis' k α inner)) (hu : UsableSharedLifetime Γ α) :
    ∃ π' vis'' β next, EnvRead Ω₂ π' (.shrLoan vis'' k β next) ∧ BC.LftLe Γ α β ∧
      ResolveRel D Δ Γ ℓ returned inner next := by
  classical
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hread⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hl hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (by intro he; cases he)
    obtain ⟨Q', vis'', β, next, htarget, ht, hle, hs⟩ := hlinks.sharedLoanTargets.read hread hu
    have hn : NoConsumedReserved ℓ inner := NoConsumedReserved.read (resolve_current_absent hwf hl hb hdisj)
      (hread.append (.shrLoan rfl rfl (.base rfl rfl)))
    refine ⟨π_b ++ (.deref :: Q'), vis'', β, next,
      hwb.read_written.append (.derefMutBorrow rfl rfl htarget), hle, .inr ⟨hn, hs⟩⟩
  · have ht := (resolve_outside_read hwf hl hb hdisj hwl hwb hto hlinks hr (fun h => (hp h).elim)).1
    exact ⟨π, vis', α, Value.resolveReservedAt ℓ returned inner,
      by simpa only [Value.resolveReservedAt] using ht, .refl rfl, .inl rfl⟩

include hwf hl hb hdisj hwl hwb hto hlinks hcyc in
private theorem resolve_cmb_target
    {π : Path} {k : LoanId} {α : Option Lifetime} {promise₀ promise stored₀ stored : BC.Value} {inner : Value}
    (hr : EnvRead Ω π (.cyclicMutBorrow k Α' α promise₀ promise stored₀ stored inner)) :
    ∃ π' β promise'₀ promise' stored'₀ stored' next,
      EnvRead Ω₂ π' (.cyclicMutBorrow k Α' β promise'₀ promise' stored'₀ stored' next) ∧
      ResolveRel D Δ Γ ℓ returned inner next := by
  classical
  by_cases hp : Path.IsPrefix π_l π
  · obtain ⟨Q, hπ, hread⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hl hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (by intro he; cases he)
    obtain ⟨Q', β, p'₀, promise', s'₀, stored', inner', htarget, -, -⟩ :=
      hlinks.cyclicLinks.borrowTarget hread
    have hn : NoConsumedReserved ℓ inner := NoConsumedReserved.read (resolve_current_absent hwf hl hb hdisj)
      (hread.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
    refine ⟨π_b ++ (.deref :: Q'), β, p'₀, promise', s'₀, stored', inner',
      hwb.read_written.append (.derefMutBorrow rfl rfl htarget), .inr ⟨hn, ?_⟩⟩
    -- the restored current keeps the cyclic nodes of `current`, read once each in it
    have huniq := EnvRead.cyclicUnique hwf (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
    obtain ⟨P, γ, a, b, c, d, hP⟩ :=
      (Value.read_of_mem_cyclicSet current (hcyc htarget.cmb_mem_cyclicSet)).1 _ _ _ rfl
    have hPQ : P = Q := huniq.1 hread hP
    subst hPQ
    have heq := Read.det hread hP
    injection heq with _ _ _ _ _ _ _ hc
    subst hc
    exact .refl
  · have ht := (resolve_outside_read hwf hl hb hdisj hwl hwb hto hlinks hr (fun h => (hp h).elim)).1
    exact ⟨π, α, promise₀, promise, stored₀, stored, Value.resolveReservedAt ℓ returned inner,
      by simpa only [Value.resolveReservedAt] using ht, .inl rfl⟩

include hwf hl hb hdisj hwl hwb hto hlinks hcyc in
private theorem resolve_crl_target
    {π : Path} {vis' : Bool} {k : LoanId} {b₀ b : Lifetime}
    {f : BC.Value} {ts : List BC.Value} {inner : Value}
    (hk : k ≠ ℓ) (hr : EnvRead Ω π (.cyclicResLoan vis' k Α' b₀ b f ts inner)) :
    ∃ π' vis'' b' ts' next, EnvRead Ω₂ π' (.cyclicResLoan vis'' k Α' b₀ b' f ts' next) ∧
      ResolveRel D Δ Γ ℓ returned inner next := by
  classical
  by_cases hp : Path.IsPrefix π_l π
  · have hne : Value.cyclicResLoan vis' k Α' b₀ b f ts inner ≠
        .cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current := by
      intro he
      exact hk (Value.cyclicResLoan.inj he).2.1
    obtain ⟨Q, hπ, hread⟩ := EnvRead.single_child_prefix (edge := .loan) (child := current) hl hr hp
      (by intro e; cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) hne
    obtain ⟨Q', vis'', b', ts', inner', htarget, -⟩ := hlinks.cyclicResLoanTarget hread
    have hn : NoConsumedReserved ℓ inner := NoConsumedReserved.read (resolve_current_absent hwf hl hb hdisj)
      (hread.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
    refine ⟨π_b ++ (.deref :: Q'), vis'', b', ts', inner',
      hwb.read_written.append (.derefMutBorrow rfl rfl htarget), .inr ⟨hn, ?_⟩⟩
    -- the restored current keeps the cyclic nodes of `current`, read once each in it
    have huniq := EnvRead.cyclicUnique hwf (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
    obtain ⟨P, vis₀, b₁, f₁, ts₁, hP⟩ :=
      (Value.read_of_mem_cyclicSet current (hcyc htarget.crl_mem_cyclicSet)).2 _ _ _ _ rfl
    have hPQ : P = Q := huniq.2 hread hP
    subst hPQ
    have heq := Read.det hread hP
    injection heq with _ _ _ _ _ _ _ hc
    subst hc
    exact .refl
  · have ht := (resolve_outside_read hwf hl hb hdisj hwl hwb hto hlinks hr (fun h => (hp h).elim)).1
    exact ⟨π, vis', b, ts, Value.resolveReservedAt ℓ returned inner,
      by simpa only [Value.resolveReservedAt, if_neg hk] using ht, .inl rfl⟩

include hl hwl hwb hlinks in
private theorem resolve_sharedBorrow_origin
    {π : Path} {k : LoanId} {a₀ : Lifetime} {initial : BC.Value}
    {α : Option Lifetime} {t : BC.Value} (hr : EnvRead Ω₂ π (.shrBorrow k a₀ initial α t)) :
    ∃ π₀ β t₀, EnvRead Ω π₀ (.shrBorrow k a₀ initial β t₀) := by
  rcases hwb.read_cases hr with ⟨_, hmid⟩ | ⟨Q, hπ, hnew⟩ | ⟨Q, hπ, hn, root, hmid, hw⟩
  · rcases hwl.read_cases hmid with ⟨_, hs⟩ | ⟨Q, hπ, hnew⟩ | ⟨Q, hπ, hn, root, hs, hw⟩
    · exact ⟨π, α, t, hs⟩
    · cases Q with
      | nil => cases hnew.det (.base rfl rfl)
      | cons e Q =>
          obtain ⟨child, hc, hi⟩ := Read.cons_iff.mp hnew
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst child
              cases Q with
              | nil => cases hi.det (.base rfl rfl)
              | cons e' Q =>
                  obtain ⟨child', hc', _⟩ := Read.cons_iff.mp hi
                  cases e' with
                  | var | deref | loan | cycle | bot | field | ifThenElse =>
                      simp only [Value.childAt, reduceCtorEq] at hc'
          | var | deref | cycle | bot | field | ifThenElse =>
              simp only [Value.childAt, reduceCtorEq] at hc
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
  intro π k a₀ initial α t hr
  obtain ⟨π₀, β, t₀, hs⟩ := resolve_sharedBorrow_origin hl hwl hwb hlinks hr
  exact hnosb hs

private theorem resolve_lift {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {targetEnv : Env}
    {middle target originalOut : Value} {pre : Path} {P : Projs} {capa : Capa}
    (hD : D.WellFormed) (hsteps : SubtypeSteps D Δ Γ middle target)
    (hcap : capa = .immut ∨ ∃ a, capa = .deref a)
    (houter : ∃ out π, PlaceEval Γ targetEnv pre middle P capa out π ∧
      (∃ Α, out.WellFormed D Δ Γ Α true) ∧
      ∀ {m τ}, m.IsShared → SharedSubtypeVT D Δ Γ m originalOut τ → SharedSubtypeVT D Δ Γ m out τ) :
    ∃ out π, PlaceEval Γ targetEnv pre target P capa out π ∧
      (∃ Α, out.WellFormed D Δ Γ Α true) ∧
      ∀ {m τ}, m.IsShared → SharedSubtypeVT D Δ Γ m originalOut τ → SharedSubtypeVT D Δ Γ m out τ := by
  obtain ⟨midOut, midPath, hp, hw, hv⟩ := houter
  obtain ⟨out, π, hp', hs⟩ := hsteps.placeEval_sameEnv hp hcap pre
  exact ⟨out, π, hp', hs.wellFormed hD hw, fun hm h => hs.sharedSubtype hD hm hw (hv hm h)⟩

include hwf hl hb hdisj hwl hwb hto hlinks hcyc hcurrent hsequence in
private theorem resolve_replay
    (hbindings : ∀ b ∈ Ω₂.bindings, b.2.WellFormed D Δ Γ ∅ true)
    {pre π_out ρ : Path} {v v' originalOut : Value} {P : Projs} {δ : Lifetime}
    (hp : PlaceEval Γ Ω pre v P (.deref δ) originalOut π_out)
    (hroot : EnvRead Ω ρ v) (hδ : BC.LftLive Γ δ)
    (hrel : SubtypeSteps D Δ Γ (Value.resolveReservedAt ℓ returned v) v') (pre' : Path) :
    ∃ out π, PlaceEval Γ Ω₂ pre' v' P (.deref δ) out π ∧
      (∃ Α, out.WellFormed D Δ Γ Α true) ∧
      ∀ {m τ}, m.IsShared → SharedSubtypeVT D Δ Γ m originalOut τ → SharedSubtypeVT D Δ Γ m out τ := by
  generalize hcapa : Capa.deref δ = capa at hp
  induction hp generalizing ρ v' pre' with
  | ifThenElse hv hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.ifThenElse rfl rfl (.base rfl rfl)))
        .refl (pre' ++ [PathElem.ifThenElse]) hcapa
      exact ⟨out, π, .ifThenElse rfl hp, hrest⟩
  | base hP hout =>
      subst_vars
      refine resolve_lift hwf.declsWf hrel (Or.inr ⟨δ, rfl⟩) ?_
      exact ⟨_, pre', .base rfl rfl,
        resolve_read_wellFormed hwf hl hb hdisj hwl hwb hto hlinks hbindings hroot,
        fun hm hview => resolve_shared_view hwf hl hb hdisj hwl hwb hto hlinks hcurrent hsequence
          hview hm (BC.Ctx.Le.refl Γ) (fun _ => rfl) hroot⟩
  | derefBox hv hP hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel (Or.inr ⟨_, hcapa.symm⟩) ?_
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
      refine resolve_lift hwf.declsWf hrel (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.derefMutBorrow rfl rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.deref]) hcapa
      exact ⟨out, π, .derefMutBorrowDerefCapa rfl hP rfl hle hp, hrest⟩
  | @derefShrBorrow pre0 path0 path1 source inner result
      k a₀ initial a b currentType vis0 tail cap
      hv hloan hallow hi ih =>
      subst hv
      obtain ⟨πl, vis1, b1, old, hloan₀, hle, -⟩ := hwf.sbToSl hroot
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
      refine resolve_lift hwf.declsWf hrel (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hloan₀.append (.shrLoan rfl rfl (.base rfl rfl))) hs.steps (πl' ++ [PathElem.loan]) hcapa
      exact ⟨out, π, .derefShrBorrow rfl hloan' hallow hp, hrest⟩
  | enterSharedLoan hv hallow hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.shrLoan rfl rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.loan]) hcapa
      exact ⟨out, π, .enterSharedLoan rfl hallow hp, hrest⟩
  | enterVirtualMutLoan hv hallow hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.virtualMutLoan rfl rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.loan]) hcapa
      exact ⟨out, π, .enterVirtualMutLoan rfl hallow hp, hrest⟩
  | enterFakeMutLoan hv hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.fakeMutLoan rfl rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.loan]) hcapa
      exact ⟨out, π, .enterFakeMutLoan rfl hp, hrest⟩
  | enterActivatedResLoan hv hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.activatedResLoan rfl rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.loan]) hcapa
      exact ⟨out, π, .enterActivatedResLoan rfl hp, hrest⟩
  | enterGhost hv hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.ghost rfl rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.loan]) hcapa
      exact ⟨out, π, .enterGhost rfl hp, hrest⟩
  | enterActivatedResBorrow hv hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.activatedResBorrow rfl rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.loan]) hcapa
      exact ⟨out, π, .enterActivatedResBorrow rfl hp, hrest⟩
  | enterReservedLoan hv hk hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.resLoan rfl rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.loan]) hcapa
      exact ⟨out, π, .enterReservedLoan rfl hk hp, hrest⟩
  | enterVirtualBottom hv hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.bot rfl rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.bot]) hcapa
      exact ⟨out, π, .enterVirtualBottom rfl hp, hrest⟩
  | cyclicMutLoan hv hborrow hi ih =>
      subst hv
      obtain ⟨πb', β', p'₀, promise', s'₀, stored', next, hborrow', hs⟩ :=
        resolve_cmb_target hwf hl hb hdisj hwl hwb hto hlinks hcyc hborrow
      refine resolve_lift hwf.declsWf hrel (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))) hs.steps (πb' ++ [PathElem.cycle])
          hcapa
      exact ⟨out, π, .cyclicMutLoan rfl hborrow' hp, hrest⟩
  | @cyclicResBorrow pre0 πl path source inner result vis0 k A b₀ b β f fb₀ fb p0 ts ts0 P Q cap
      hv hP hallow hloan hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel (Or.inr ⟨_, hcapa.symm⟩) ?_
      by_cases hk : k = ℓ
      · subst k
        have hpath := hwf.loanUnique hl hloan rfl rfl
        subst πl
        have he := hloan.det hl
        obtain ⟨rfl, _, rfl, rfl, rfl, rfl, rfl, rfl⟩ := Value.cyclicResLoan.inj he
        have hs : SubtypeSteps D Δ Γ (Value.resolveReservedAt ℓ returned inner) returned := by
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
          resolve_crl_target hwf hl hb hdisj hwl hwb hto hlinks hcyc hk hloan
        obtain ⟨out, π, hp, hrest⟩ := ih
          (hloan.append (.cyclicResLoan rfl rfl (.base rfl rfl))) hs.steps (πl' ++ [PathElem.loan])
          hcapa
        refine ⟨out, π, ?_, hrest⟩
        simp only [Value.resolveReservedAt, if_neg hk]
        exact .cyclicResBorrow rfl hP hallow hloan' hp
  | fieldTuple hv hg hP hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.fieldTuple rfl hg rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.field _]) hcapa
      refine ⟨out, π, .fieldTuple rfl ?_ hP hp, hrest⟩
      simp only [Values.resolveReservedAt_eq_map, List.getElem?_map, hg, Option.map_some]
  | fieldAdt hv hg hP hi ih =>
      subst hv
      refine resolve_lift hwf.declsWf hrel (Or.inr ⟨_, hcapa.symm⟩) ?_
      obtain ⟨out, π, hp, hrest⟩ := ih
        (hroot.append (.fieldAdt rfl hg rfl (.base rfl rfl))) .refl (pre' ++ [PathElem.field _]) hcapa
      refine ⟨out, π, .fieldAdt rfl ?_ hP hp, hrest⟩
      simp only [Values.resolveReservedAt_eq_map, List.getElem?_map, hg, Option.map_some]

include hwf hl hb hdisj hwl hwb hto hlinks hcyc hcurrent hsequence in

/-- Replay every shared lookup through the actual reserved resolution. The
    target binding-WF premise is supplied by the local preservation proof. -/
theorem Env.resolveReserved_sbToSl
    (hbindings : ∀ b ∈ Ω₂.bindings, b.2.WellFormed D Δ Γ ∅ true)
    (hnosb : Ω.NoHardShrBorrow Γ) :
    ∀ {π_b k a₀ initial β currentType},
      EnvRead Ω₂ π_b (.shrBorrow k a₀ initial β currentType) →
      ∃ π_l vis α value,
        EnvRead Ω₂ π_l (.shrLoan vis k α value) ∧ BC.LftLe Γ (some a₀) α ∧
        ∃ U : List (Option Lifetime), (∀ u ∈ U, BC.LftLe Γ (some a₀) u) ∧
          Value.BoundAtLoan Ω₂ U (.shrLoan vis k α value) ∧
          SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some a₀)) value initial := by
  intro πb k a₀ initial β currentType hr
  obtain ⟨π₀, a, t, hsource⟩ := resolve_sharedBorrow_origin hl hwl hwb hlinks hr
  obtain ⟨πl₀, vis₀, a₁, value₀, hloan, hle, U, hαU, hU₀, -⟩ := hwf.sbToSl hsource
  have halive := hnosb hsource
  obtain ⟨πl, vis', a', value', hloan', hle', hrel⟩ :=
    resolve_sharedLoan_target hwf hl hb hdisj hwl hwb hto hlinks hloan ⟨a₀, halive, hle⟩
  have hroot := hloan.append (.shrLoan rfl rfl (.base rfl rfl))
  refine ⟨πl, vis', a', value', hloan', .trans hle hle', ?_⟩
  have hm := BC.ExtSubtypeMode.isShared_sharedExists (some a₀)
  have hresolved : SharedSubtypeVTB.UpToSat U D Δ Γ (.sharedExists (some a₀))
      (Value.resolveReservedAt ℓ returned value₀) initial := by
    /- TODO(exadt-w3): the views up to saturation through the reserved-loan resolution, in each
       extension `Γ'` of `Γ`: `resolve_shared_view` is restricted to `Γ' = Γ` in the
       `shared-exists` modes (the view of the returned value, `resolve_returned_view`, is
       established at `Γ`), and the reverse transport of the hidden constraints justified inside
       the resolved content is missing. -/
    exact sorry
  obtain ⟨x, u₀, hu₀, hx, hU'⟩ : ∃ x u₀, u₀ ∈ U ∧ BC.LftLe Γ u₀ x ∧
      Value.BoundAtLoan Ω₂ (x :: U) (.shrLoan vis' k a' value') := by
    -- the contents are related positionally (`resolveReservedAt`), or by live segments when they
    -- hold no part of the resolved pair; the jump through the resolved cyclic reserved borrow
    -- becomes the read through the mutable borrow of the returned value at its place
    let R : Value → Value → Prop := fun v v' => (∃ π, EnvRead Ω π v) ∧
      (v' = Value.resolveReservedAt ℓ returned v ∨
        (Value.SegLive Γ v v' ∧ NoConsumedReserved ℓ v))
    have hrelR : ∀ {π : Path} {v v' : Value}, EnvRead Ω π v →
        ResolveRel D Δ Γ ℓ returned v v' → R v v' := by
      intro π v v' hv hc
      rcases hc with heq | ⟨hn, hs⟩
      · exact ⟨⟨π, hv⟩, Or.inl heq⟩
      · exact ⟨⟨π, hv⟩, Or.inr ⟨hs.segLive, hn⟩⟩
    have hβ : ¬ BC.LftDead Γ a₁ := by
      intro hd
      obtain ⟨b, rfl, hb'⟩ := BC.LftLe.live_of_live halive hle
      cases hd with
      | mem hn => exact hn hb'
    have hloanUnique₂ : ∀ {π π' : Path} {k : LoanId} {v v' : Value},
        EnvRead Ω₂ π v → EnvRead Ω₂ π' v' → v.loanId = some k → v'.loanId = some k → π' = π :=
      Env.resolveReserved_loanUnique hwf.loanUnique hl hdisj hwl hwb hsequence hlinks
    refine Value.BoundAtLoan.relocateLive halive hαU R ?_ ?_
      (fun h₁ h₂ => hloanUnique₂ h₁ h₂ rfl rfl) hβ hloan' hU₀
    · intro π_o vis_o ℓ_o ρ_o w hro hρo
      obtain ⟨π_o', vis_o', x, w', hro', hρx, hc⟩ :=
        resolve_sharedLoan_target hwf hl hb hdisj hwl hwb hto hlinks hro ⟨a₀, halive, hαU ρ_o hρo⟩
      exact ⟨π_o', vis_o', x, w', hro', hρx,
        hrelR (hro.append (.shrLoan rfl rfl (.base rfl rfl))) hc⟩
    · intro Γ' Γs ρ ρs π w w' vis₁ α₁ c₁ hconds _ hR hnd hlog
      have hc₁ : ∀ y ∈ Ω.lifetimesNL, BC.LftLe Γs (some ρs) (some y) →
          BC.LftLe Γ' (some ρ) (some y) := fun y hy hle => (hconds y hy hle).1
      have hc₂ : ∀ y ∈ Ω.lifetimesNL, BC.LftLe Γs (some ρs) (some y) →
          BC.LftLe Γ (some a₀) (some y) := fun y hy hle => (hconds y hy hle).2
      refine (fun htk => ?_) (hlog.transportK (Γ' := Γ') (Ω' := Ω₂) (μ := ρ) R
        (fun _ b => ∃ vis₂ α₂ c₂, b = .shrLoan vis₂ k α₂ c₂)
        (fun a => a = .shrLoan vis₁ k α₁ c₁) ?fin ?cml ?crb rfl hR)
      · obtain ⟨w₂, hw₂, vis₂, α₂, c₂, rfl⟩ := htk
        exact ⟨vis₂, α₂, c₂, hw₂⟩
      case fin =>
        intro v v' a P hRv hr hP ha
        subst ha
        obtain ⟨⟨πv, hv⟩, hout | ⟨hseg, -⟩⟩ := hRv
        · subst hout
          obtain ⟨hP', hr'⟩ := HiddenPathConds.resolveReservedAt (consumed := ℓ)
            (returned := returned) hr (hP.restrict hv hc₁)
          exact ⟨_, .read hr' hP', vis₁, α₁, Value.resolveReservedAt ℓ returned c₁, by
            simp only [Value.resolveReservedAt]⟩
        · obtain ⟨P', a', hr', hk', hcP⟩ := hseg.read (ℓk := k) halive (hP.restrict hv hc₂) hr
            ⟨rfl, hnd, vis₁, α₁, c₁, rfl, .refl rfl⟩ (fun _ _ _ _ _ _ _ _ heq => by cases heq)
          obtain ⟨-, -, vis₂, α₂, c₂, rfl, -⟩ := hk'
          exact ⟨_, .read hr' (hcP Γ' ρ (hP.restrict hv hc₁)), vis₂, α₂, c₂, rfl⟩
      case cml =>
        intro v v' P vis₃ ℓ' Α Α' α b₁ f₁ p₀₁ p₁ c₀₁ cc₁ ts₁ π_c v_c' hRv hr hP hc
        obtain ⟨⟨πv, hv⟩, hout | ⟨hseg, -⟩⟩ := hRv
        · subst hout
          obtain ⟨hP', hr'⟩ := HiddenPathConds.resolveReservedAt (consumed := ℓ)
            (returned := returned) hr (hP.restrict hv hc₁)
          obtain ⟨π', b₂, σ_p_0, σ_p, σ_c_0, σ_c, v'_c, hc', hcc⟩ :=
            resolve_cmb_target hwf hl hb hdisj hwl hwb hto hlinks hcyc hc
          refine ⟨v'_c, hrelR (hc.append (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))) hcc,
            fun x hx => ?_⟩
          simp only [Value.resolveReservedAt] at hr'
          exact .cml hr' hP' hc' hx
        · obtain ⟨P', a', hr', hk', hcP⟩ := hseg.read (ℓk := k) halive (hP.restrict hv hc₂) hr
            ⟨vis₃, Α, α, f₁, ts₁, rfl⟩ (fun _ _ _ _ _ _ _ _ heq => by cases heq)
          obtain ⟨vis₄, Α₄, α₄, f₄, ts₄, rfl⟩ := hk'
          obtain ⟨π', b₂, σ_p_0, σ_p, σ_c_0, σ_c, v'_c, hc', hcc⟩ :=
            resolve_cmb_target hwf hl hb hdisj hwl hwb hto hlinks hcyc hc
          exact ⟨v'_c, hrelR (hc.append (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))) hcc,
            fun x hx => .cml hr' (hcP Γ' ρ (hP.restrict hv hc₁)) hc' hx⟩
      case crb =>
        intro v v' P vis₃ ℓ' Α Α' b₀ b₁ b₂ f₀ f₁ p₁ f₂ ts₁ ts₂ π_r v_c' hRv hr hP hlr hβ₀
        have hβmem := hlr.cyclicResLoan_mem_lifetimesNL
        obtain ⟨⟨πv, hv⟩, hout | ⟨hseg, hn⟩⟩ := hRv
        · subst hout
          obtain ⟨hP', hr'⟩ := HiddenPathConds.resolveReservedAt (consumed := ℓ)
            (returned := returned) hr (hP.restrict hv hc₁)
          by_cases hk : ℓ' = ℓ
          · subst hk
            -- the resolved pair: the jump reads the returned value through the mutable borrow
            have hπ : π_r = π_l := hwf.loanUnique hl hlr rfl rfl
            subst hπ
            have hvc := EnvRead.det hlr hl
            obtain ⟨-, -, -, -, -, -, -, rfl⟩ := Value.cyclicResLoan.inj hvc
            have hseq : SubtypeSteps D Δ Γ v_c' returned := hsequence.subtypeSteps
            refine ⟨returned, ⟨⟨π_r ++ [PathElem.loan],
                hl.append (Read.cyclicResLoan rfl rfl (Read.base rfl rfl))⟩,
              Or.inr ⟨hseq.segLive, resolve_current_absent hwf hl hb hdisj⟩⟩, fun x hx => ?_⟩
            simp only [Value.resolveReservedAt, ↓reduceIte] at hr'
            refine HiddenLogicalRead.prepend hr' hP' ?_
            exact HiddenLogicalRead.prepend (Q := [.deref])
              (Read.cons_iff.mpr ⟨returned, rfl, .base rfl rfl⟩)
              (ShcPath.step rfl (fun _ _ _ _ _ _ _ _ _ h => by cases h)
                (fun _ _ _ _ _ _ _ _ h => by cases h)
                (fun _ _ _ _ _ _ _ h => by
                  simp only [Value.mutBorrow.injEq] at h
                  obtain ⟨-, rfl, -⟩ := h
                  exact hc₁ _ hβmem hβ₀)
                (fun _ _ _ _ _ _ _ _ _ _ _ _ h => by cases h) ShcPath.nil) hx
          · obtain ⟨π', vis₄, b₄, ts₄, current', hlr', hcc⟩ :=
              resolve_crl_target hwf hl hb hdisj hwl hwb hto hlinks hcyc hk hlr
            refine ⟨current', hrelR (hlr.append (Read.cyclicResLoan rfl rfl (Read.base rfl rfl)))
              hcc, fun x hx => ?_⟩
            simp only [Value.resolveReservedAt, if_neg hk] at hr'
            exact .crb hr' hP' hlr' (hc₁ _ hβmem hβ₀) hx
        · have hk : ℓ' ≠ ℓ := hn hr rfl
          obtain ⟨b, hbe, hblive⟩ := BC.LftLe.live_of_live halive (hc₂ _ hβmem hβ₀)
          cases hbe
          obtain ⟨P', a', hr', hk', hcP⟩ := hseg.read (ℓk := k) halive (hP.restrict hv hc₂) hr
            ⟨Α, b₂, f₀, f₁, p₁, ts₁, rfl⟩
            (fun _ _ _ _ _ _ _ _ heq => by cases heq; exact hblive)
          obtain ⟨Α₃, b₃, f₀₃, f₃, p₃, ts₃, rfl⟩ := hk'
          obtain ⟨π', vis₄, b₄, ts₄, current', hlr', hcc⟩ :=
            resolve_crl_target hwf hl hb hdisj hwl hwb hto hlinks hcyc hk hlr
          exact ⟨current', hrelR (hlr.append (Read.cyclicResLoan rfl rfl (Read.base rfl rfl)))
            hcc, fun x hx => .crb hr' (hcP Γ' ρ (hP.restrict hv hc₁)) hlr' (hc₁ _ hβmem hβ₀) hx⟩
  exact ⟨x :: U, lftLe_bounds_cons hαU hu₀ hx, hU',
    (hresolved.subtypeSteps hrel.steps hwf.declsWf
      (resolve_read_wellFormed hwf hl hb hdisj hwl hwb hto hlinks hbindings hroot) hαU
      hU₀.toBoundAt.boundsVisible).addBound hu₀ hx⟩

end

end BorrowCheck.LLBCA

end
