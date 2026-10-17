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
      if k = consumed then .mutLoan vis k b₀ b f ts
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
    Value.resolveReservedAt k r (.deadMutBorrow a p₀ p c₀ c) =
      .deadMutBorrow a p₀ p c₀ c := rfl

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
  case virtualMutLoan | fakeMutLoan | shrLoan | resLoan | activatedResLoan | activatedResBorrow =>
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
      intro a p₀ p c₀ c hn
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
  | cyclicMutBorrow hs hp ht hi ih
  | virtualMutLoan hs hp ht hi ih | fakeMutLoan hs hp ht hi ih | shrLoan hs hp ht hi ih
  | resLoan hs hp ht hi ih | activatedResLoan hs hp ht hi ih | activatedResBorrow hs hp ht hi ih
  | bot hs hp ht hi ih | ifThenElse hs hp ht hi ih =>
      intro himage
      subst_vars
      have he := ih (fun hr => himage (Read.cons_iff.mpr ⟨_, rfl, hr⟩))
      simp only [Value.resolveReservedAt, he]
  | @cyclicResLoan source new target current next vis k A b₀ b f ts P Q hs hp ht hi ih =>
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
  {f_l f_b_0 f_b p : BC.Value} {ts_l ts_b : List BC.Value} {current returned : Value}
  (hwf : Env.WellFormed D Δ Γ Ω true)
  (hl : EnvRead Ω π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current))
  (hb : EnvRead Ω π_b (.cyclicResBorrow ℓ Α_c β₀ β_b f_b_0 f_b p ts_b))
  (hdisj : Path.Disjoint π_l π_b)
  (hwl : EnvWrite Ω π_l (.mutLoan vis ℓ β₀ β_l f_l ts_l) Ω₁)
  (hwb : EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b f_b_0 f_b returned) Ω₂)
  (hto : returned.toBC = latestFuture p ts_b)
  (hlinks : SequenceLinks D Δ Γ Ω.loanSet current returned)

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
        (Value.cyclicResLoan vis ℓ Α_c β₀ β_l f_l ts_l current).toBC := by
      cases vis with
      | false => simp only [Value.toBC]
      | true => simp only [Value.toBC, BC.LftVar.ofOpt_some]
    by_cases he : π = π_l
    · subst π
      exact ⟨_, hwl.read_written, himageL hr, hbc.trans (congrArg Value.toBC (hr.det hl)).symm⟩
    · exact hwl.resolve_image_outside hl hr (fun hp => he (houtside hp)) (himageL hl) hbc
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
  · exact ⟨_, Env.wellFormed_read_at hbindings ht⟩

include hwf hl hb hdisj hwl hwb hto hlinks in
private theorem resolve_read_toBC {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    (Value.resolveReservedAt ℓ returned v).toBC = v.toBC := by
  rcases resolve_read_image hwf hl hb hdisj hwl hwb hto hlinks hr with hn | ⟨ht, he⟩
  · rw [Value.resolveReservedAt_id hn]
  · exact he

variable {Αs : BC.LftSet} (hcurrent : HasType D Δ Γ ∅ current p)
  (hsequence : subtypedValSequence D Δ Γ Αs Ω.loanSet current (p :: ts_b) returned)

include hwf hl hb hcurrent hsequence in
private theorem resolve_returned_view {τ : BC.Value} (hτ : τ ∈ p :: ts_b) :
    SharedSubtypeVT D Δ Γ returned τ := by
  have hwCurrent := (Env.wellFormed_read_at hwf.bindingsWf hl).2.2.2.1
  have hwBorrow := Env.wellFormed_read_at hwf.bindingsWf hb
  have hs : BC.Subtype D Δ.toBC Γ (BC.LftSet.filterLe Γ (some β₀) (Ω.alphaAt Γ π_b))
      current.toBC τ :=
    .transRule (BC.Subtype.of_empty_alpha hcurrent) (hwBorrow.2.2.2.2.1.mem_subtype hτ)
  have hv := SharedSubtypeVT.trans hwf.declsWf hwCurrent
    (hwCurrent.shared_toBC hwf.declsWf) (hs.toSharedRec hwf.declsWf hwCurrent.toBC)
  exact hsequence.subtypeSteps.sharedSubtype hwf.declsWf ⟨_, hwCurrent⟩ hv

private theorem resolve_shared_view {Γ' : BC.LftCtx} {v : Value} {τ : BC.Value}
    (hview : SharedSubtypeVT D Δ Γ' v τ) :
    BC.Ctx.Le Γ Γ' → ∀ {π}, EnvRead Ω π v →
      SharedSubtypeVT D Δ Γ' (Value.resolveReservedAt ℓ returned v) τ := by
  /- TODO(closed-world, Addendum 4 A): proof quarantined in session 5 — it relied on
     lemmas that are false for non-closed values (`Subtype/Compat.wellFormedL_iff`,
     `WellFormedL.fnPtr_open`, `openLft_congr`, `LayoutEquivalent.subtypeRecV` over
     `LCv`, …), now restated over closed values. Thread `Closed` (instead of `LCv []`
     or nothing) into this statement's callers and restore the proof (git history:
     commit ee33eda2). -/
  sorry

private theorem resolve_sharedLoan_target
    {π : Path} {vis' : Bool} {k : LoanId} {α : Option Lifetime} {inner : Value}
    (hr : EnvRead Ω π (.shrLoan vis' k α inner)) (hu : UsableSharedLifetime Γ α) :
    ∃ π' vis'' β next, EnvRead Ω₂ π' (.shrLoan vis'' k β next) ∧ BC.LftLe Γ α β ∧
      SubtypeSteps D Δ Γ (Value.resolveReservedAt ℓ returned inner) next := by
  /- TODO(closed-world, Addendum 4 A): proof quarantined in session 5 — it relied on
     lemmas that are false for non-closed values (`Subtype/Compat.wellFormedL_iff`,
     `WellFormedL.fnPtr_open`, `openLft_congr`, `LayoutEquivalent.subtypeRecV` over
     `LCv`, …), now restated over closed values. Thread `Closed` (instead of `LCv []`
     or nothing) into this statement's callers and restore the proof (git history:
     commit ee33eda2). -/
  sorry

private theorem resolve_cmb_target
    {π : Path} {k : LoanId} {α : Option Lifetime} {promise₀ promise stored₀ stored : BC.Value} {inner : Value}
    (hr : EnvRead Ω π (.cyclicMutBorrow k Α' α promise₀ promise stored₀ stored inner)) :
    ∃ π' β promise'₀ promise' stored'₀ stored' next,
      EnvRead Ω₂ π' (.cyclicMutBorrow k Α' β promise'₀ promise' stored'₀ stored' next) ∧
      SubtypeSteps D Δ Γ (Value.resolveReservedAt ℓ returned inner) next := by
  /- TODO(closed-world, Addendum 4 A): proof quarantined in session 5 — it relied on
     lemmas that are false for non-closed values (`Subtype/Compat.wellFormedL_iff`,
     `WellFormedL.fnPtr_open`, `openLft_congr`, `LayoutEquivalent.subtypeRecV` over
     `LCv`, …), now restated over closed values. Thread `Closed` (instead of `LCv []`
     or nothing) into this statement's callers and restore the proof (git history:
     commit ee33eda2). -/
  sorry

private theorem resolve_crl_target
    {π : Path} {vis' : Bool} {k : LoanId} {b₀ b : Lifetime}
    {f : BC.Value} {ts : List BC.Value} {inner : Value}
    (hk : k ≠ ℓ) (hr : EnvRead Ω π (.cyclicResLoan vis' k Α' b₀ b f ts inner)) :
    ∃ π' vis'' b' ts' next, EnvRead Ω₂ π' (.cyclicResLoan vis'' k Α' b₀ b' f ts' next) ∧
      SubtypeSteps D Δ Γ (Value.resolveReservedAt ℓ returned inner) next := by
  /- TODO(closed-world, Addendum 4 A): proof quarantined in session 5 — it relied on
     lemmas that are false for non-closed values (`Subtype/Compat.wellFormedL_iff`,
     `WellFormedL.fnPtr_open`, `openLft_congr`, `LayoutEquivalent.subtypeRecV` over
     `LCv`, …), now restated over closed values. Thread `Closed` (instead of `LCv []`
     or nothing) into this statement's callers and restore the proof (git history:
     commit ee33eda2). -/
  sorry

include hl hwl hwb hlinks in
private theorem resolve_sharedBorrow_origin
    {π : Path} {k : LoanId} {a₀ : Lifetime} {initial : BC.Value}
    {α : Option Lifetime} {t : BC.Value} (hr : EnvRead Ω₂ π (.shrBorrow k a₀ initial α t)) :
    ∃ π₀ β t₀, EnvRead Ω π₀ (.shrBorrow k a₀ initial β t₀) := by
  /- TODO(closed-world, Addendum 4 A): proof quarantined in session 5 — it relied on
     lemmas that are false for non-closed values (`Subtype/Compat.wellFormedL_iff`,
     `WellFormedL.fnPtr_open`, `openLft_congr`, `LayoutEquivalent.subtypeRecV` over
     `LCv`, …), now restated over closed values. Thread `Closed` (instead of `LCv []`
     or nothing) into this statement's callers and restore the proof (git history:
     commit ee33eda2). -/
  sorry

include hl hwl hwb hlinks in
theorem Env.resolveReserved_noHardShrBorrow (hnosb : Ω.NoHardShrBorrow Γ) :
    Ω₂.NoHardShrBorrow Γ := by
  /- TODO(closed-world, Addendum 4 A): proof quarantined in session 5 — it relied on
     lemmas that are false for non-closed values (`Subtype/Compat.wellFormedL_iff`,
     `WellFormedL.fnPtr_open`, `openLft_congr`, `LayoutEquivalent.subtypeRecV` over
     `LCv`, …), now restated over closed values. Thread `Closed` (instead of `LCv []`
     or nothing) into this statement's callers and restore the proof (git history:
     commit ee33eda2). -/
  sorry

private theorem resolve_lift {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {targetEnv : Env}
    {middle target originalOut : Value} {pre : Path} {P : Projs} {capa : Capa}
    (hD : D.WellFormed) (hsteps : SubtypeSteps D Δ Γ middle target)
    (hcap : capa = .immut ∨ ∃ a, capa = .deref a)
    (houter : ∃ out π, PlaceEval Γ targetEnv pre middle P capa out π ∧
      (∃ Α, out.WellFormed D Δ Γ Α true) ∧
      ∀ {τ}, SharedSubtypeVT D Δ Γ originalOut τ → SharedSubtypeVT D Δ Γ out τ) :
    ∃ out π, PlaceEval Γ targetEnv pre target P capa out π ∧
      (∃ Α, out.WellFormed D Δ Γ Α true) ∧
      ∀ {τ}, SharedSubtypeVT D Δ Γ originalOut τ → SharedSubtypeVT D Δ Γ out τ := by
  obtain ⟨midOut, midPath, hp, hw, hv⟩ := houter
  obtain ⟨out, π, hp', hs⟩ := hsteps.placeEval_sameEnv hp hcap pre
  exact ⟨out, π, hp', hs.wellFormed hD hw, fun h => hs.sharedSubtype hD hw (hv h)⟩

include hwf hl hb hdisj hwl hwb hto hlinks hcurrent hsequence in
private theorem resolve_replay
    (hbindings : ∀ b ∈ Ω₂.bindings, b.2.WellFormed D Δ Γ ∅ true)
    {pre π_out ρ : Path} {v v' originalOut : Value} {P : Projs} {δ : Lifetime}
    (hp : PlaceEval Γ Ω pre v P (.deref δ) originalOut π_out)
    (hroot : EnvRead Ω ρ v) (hδ : BC.LftLive Γ δ)
    (hrel : SubtypeSteps D Δ Γ (Value.resolveReservedAt ℓ returned v) v') (pre' : Path) :
    ∃ out π, PlaceEval Γ Ω₂ pre' v' P (.deref δ) out π ∧
      (∃ Α, out.WellFormed D Δ Γ Α true) ∧
      ∀ {τ}, SharedSubtypeVT D Δ Γ originalOut τ → SharedSubtypeVT D Δ Γ out τ := by
  /- TODO(closed-world, Addendum 4 A): proof quarantined in session 5 — it relied on
     lemmas that are false for non-closed values (`Subtype/Compat.wellFormedL_iff`,
     `WellFormedL.fnPtr_open`, `openLft_congr`, `LayoutEquivalent.subtypeRecV` over
     `LCv`, …), now restated over closed values. Thread `Closed` (instead of `LCv []`
     or nothing) into this statement's callers and restore the proof (git history:
     commit ee33eda2). -/
  sorry

/-- Replay every shared lookup through the actual reserved resolution. The
    target binding-WF premise is supplied by the local preservation proof. -/
theorem Env.resolveReserved_sbToSl
    (hbindings : ∀ b ∈ Ω₂.bindings, b.2.WellFormed D Δ Γ ∅ true)
    (hnosb : Ω.NoHardShrBorrow Γ) :
    ∀ {π_b k a₀ initial β currentType},
      EnvRead Ω₂ π_b (.shrBorrow k a₀ initial β currentType) →
      ∃ π_l vis α value,
        EnvRead Ω₂ π_l (.shrLoan vis k α value) ∧ BC.LftLe Γ (some a₀) α ∧
        SharedSubtypeVT D Δ Γ value initial := by
  /- TODO(closed-world, Addendum 4 A): proof quarantined in session 5 — it relied on
     lemmas that are false for non-closed values (`Subtype/Compat.wellFormedL_iff`,
     `WellFormedL.fnPtr_open`, `openLft_congr`, `LayoutEquivalent.subtypeRecV` over
     `LCv`, …), now restated over closed values. Thread `Closed` (instead of `LCv []`
     or nothing) into this statement's callers and restore the proof (git history:
     commit ee33eda2). -/
  sorry

end

end BorrowCheck.LLBCA

end
