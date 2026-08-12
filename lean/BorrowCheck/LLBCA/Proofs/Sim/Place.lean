import BorrowCheck.LLBCA.Proofs.Sim.TypeInversion
import BorrowCheck.BC.Proofs.Subtyping

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx Path PathElem PathElems)

theorem read_write_exists {v r : Value} {P : PathElems}
    (h : Read v P r) : ∀ nv, ∃ out, Write v P nv out := by
  induction h with
  | base hp hv =>
      intro nv
      exact ⟨nv, .base hp rfl⟩
  | var hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .var hv hp rfl hw⟩
  | derefBox hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .derefBox hv hp rfl hw⟩
  | derefMutBorrow hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .derefMutBorrow hv hp rfl hw⟩
  | deadMutBorrow hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .deadMutBorrow hv hp rfl hw⟩
  | deadShrBorrow hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .deadShrBorrow hv hp rfl hw⟩
  | virtualMutLoan hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .virtualMutLoan hv hp rfl hw⟩
  | fakeMutLoan hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .fakeMutLoan hv hp rfl hw⟩
  | bot hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .bot hv hp rfl hw⟩
  | shrLoan hv hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .shrLoan hv hp rfl hw⟩
  | fieldTuple hv hlookup hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .fieldTuple hv hlookup hp rfl hw⟩
  | fieldAdt hv hlookup hp _ ih =>
      intro nv
      obtain ⟨out', hw⟩ := ih nv
      exact ⟨_, .fieldAdt hv hlookup hp rfl hw⟩

theorem EnvWrite.read_written
    {Ω Ω' : Env} {π : Path} {v : Value}
    (hwrite : EnvWrite Ω π v Ω') :
    EnvRead Ω' π v := by
  cases hwrite with
  | base hlook hwriteValue hΩ =>
      subst hΩ
      exact EnvRead.base
        (Env.lookup_update_self hlook)
        (Write.readback hwriteValue)

theorem Value.AllLive.read {Γ : LftCtx} {w r : Value}
    {P : PathElems} (hal : Value.AllLive Γ w)
    (hr : Read w P r) : Value.AllLive Γ r :=
  Value.AllValidLifetimes.read hal hr

inductive WriteRead : Value → PathElems → Value → Prop where
  | base : ∀ {v out : Value} {Pi : PathElems},
      Pi = [] → out = v → WriteRead v Pi out
  | derefBox : ∀ {v inner out : Value} {Pi Q : PathElems},
      v = .box inner → Pi = .deref :: Q →
      WriteRead inner Q out → WriteRead v Pi out
  | derefMutBorrow : ∀ {v current out : Value}
      {Pi Q : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
      {α : Option Lifetime} {τ_p : BC.Value},
      v = .mutBorrow ℓ α₀ α τ_p current →
      Pi = .deref :: Q →
      WriteRead current Q out → WriteRead v Pi out
  | shrLoan : ∀ {v inner out : Value} {Pi Q : PathElems}
      {ℓ : LoanId} {α : Option Lifetime},
      v = .shrLoan ℓ α inner → Pi = .loan :: Q →
      WriteRead inner Q out → WriteRead v Pi out
  | fakeMutLoan : ∀ {v inner out : Value} {Pi Q : PathElems}
      {α : Option Lifetime},
      v = .fakeMutLoan α inner → Pi = .loan :: Q →
      WriteRead inner Q out → WriteRead v Pi out
  | virtualBottom : ∀ {v inner out : Value}
      {Pi Q : PathElems} {τ : BC.Value},
      v = .bot (some inner) τ → Pi = .bot :: Q →
      WriteRead inner Q out → WriteRead v Pi out
  | fieldTuple : ∀ {v v_i out : Value} {vs : List Value}
      {i : Nat} {Pi Q : PathElems},
      v = .tuple vs → vs[i]? = some v_i →
      Pi = .field i :: Q →
      WriteRead v_i Q out → WriteRead v Pi out
  | fieldAdt : ∀ {v v_i out : Value} {T : String} {n? : Option Nat}
      {cons : Bool} {αs βs : List (Option Lifetime)}
      {τs τs' : List BC.Value} {vs : List Value}
      {i : Nat} {Pi Q : PathElems},
      v = .adt T n? cons αs τs βs τs' vs → vs[i]? = some v_i →
      Pi = .field i :: Q →
      WriteRead v_i Q out → WriteRead v Pi out

theorem WriteRead.toRead {v out : Value} {Pi : PathElems}
    (hread : WriteRead v Pi out) : Read v Pi out := by
  induction hread with
  | base hPi hout => exact .base hPi hout
  | derefBox hv hPi hinner ih => exact .derefBox hv hPi ih
  | derefMutBorrow hv hPi hinner ih =>
      exact .derefMutBorrow hv hPi ih
  | shrLoan hv hPi hinner ih => exact .shrLoan hv hPi ih
  | fakeMutLoan hv hPi hinner ih => exact .fakeMutLoan hv hPi ih
  | virtualBottom hv hPi hinner ih => exact .bot hv hPi ih
  | fieldTuple hv hlookup hPi hinner ih =>
      exact .fieldTuple hv hlookup hPi ih
  | fieldAdt hv hlookup hPi hinner ih =>
      exact .fieldAdt hv hlookup hPi ih

theorem WriteRead.split {v₀ v₂ : Value} {P₀ P₁ : PathElems}
    (hread : WriteRead v₀ (P₀ ++ P₁) v₂) :
    ∃ v₁, WriteRead v₀ P₀ v₁ ∧ WriteRead v₁ P₁ v₂ := by
  induction P₀ generalizing v₀ with
  | nil => exact ⟨v₀, .base rfl rfl, hread⟩
  | cons e P ih =>
      cases hread with
      | base hP hv => simp at hP
      | derefBox hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .derefBox hv rfl hleft, hright⟩
      | derefMutBorrow hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .derefMutBorrow hv rfl hleft, hright⟩
      | shrLoan hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .shrLoan hv rfl hleft, hright⟩
      | fakeMutLoan hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .fakeMutLoan hv rfl hleft, hright⟩
      | virtualBottom hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .virtualBottom hv rfl hleft, hright⟩
      | fieldTuple hv hlookup hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .fieldTuple hv hlookup rfl hleft, hright⟩
      | fieldAdt hv hlookup hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .fieldAdt hv hlookup rfl hleft, hright⟩

theorem placeEval_writeRead {Γ : LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : BC.Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') :
    k = .mut ∨ k = .noShrDeref →
      ∃ Pi : PathElems,
        π' = ⟨π.pos, π.projs ++ Pi⟩ ∧ WriteRead v Pi v' := by
  induction h with
  | base hP hv =>
      intro _
      subst hv
      exact ⟨[], by simp, .base rfl rfl⟩
  | @derefBox π π' v v₀ v' P Q k hv hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨.deref :: Pi, by
        rw [hπ]
        simp [List.append_assoc],
        .derefBox hv rfl hread⟩
  | @derefMutBorrow π π' v v_c v' ℓ α₀ α τ_p P Q k
      hv hP _ _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨.deref :: Pi, by
        rw [hπ]
        simp [List.append_assoc],
        .derefMutBorrow hv rfl hread⟩
  | derefMutBorrowDerefCapa _ _ hkcap _ _ _ =>
      intro hk
      rcases hk with rfl | rfl
      · simp at hkcap
      · simp at hkcap
  | derefShrBorrow _ _ _ hallow _ _ =>
      intro hk
      rcases hk with rfl | rfl
      · simp at hallow
      · simp at hallow
  | enterDeadMutBorrow _ hallow _ _ =>
      intro hk
      rcases hk with rfl | rfl
      · simp at hallow
      · simp at hallow
  | enterDeadShrBorrow _ hallow _ _ =>
      intro hk
      rcases hk with rfl | rfl
      · simp at hallow
      · simp at hallow
  | @enterSharedLoan π π' v v₀ v' ℓ α P k hv hkne _ ih =>
      intro hk
      rcases hk with rfl | rfl
      · exact (hkne rfl).elim
      · obtain ⟨Pi, hπ, hread⟩ := ih (Or.inr rfl)
        exact ⟨.loan :: Pi, by
          rw [hπ]
          simp [List.append_assoc],
          .shrLoan hv rfl hread⟩
  | enterVirtualMutLoan _ hallow _ _ =>
      intro hk
      rcases hk with rfl | rfl
      · simp at hallow
      · simp at hallow
  | @enterFakeMutLoan π π' v v₀ v' α P k hv _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨.loan :: Pi, by
        rw [hπ]
        simp [List.append_assoc],
        .fakeMutLoan hv rfl hread⟩
  | @enterVirtualBottom π π' v v₀ v' τ P k hv _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨.bot :: Pi, by
        rw [hπ]
        simp [List.append_assoc],
        .virtualBottom hv rfl hread⟩
  | @fieldTuple π π' v v_i v' vs i P Q k
      hv hlookup hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨.field i :: Pi, by
        rw [hπ]
        simp [List.append_assoc],
        .fieldTuple hv hlookup rfl hread⟩
  | @fieldAdt π π' v v_i v' T n? cons αs βs τs τs' vs i P Q k
      hv hlookup hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      exact ⟨.field i :: Pi, by
        rw [hπ]
        simp [List.append_assoc],
        .fieldAdt hv hlookup rfl hread⟩

theorem placeEval_mut_read {Γ : LftCtx} {Ω : Env} {π π' : Path}
    {v v' : Value} {P : BC.Projs} {k : Capa}
    (h : PlaceEval Γ Ω π v P k v' π') :
    k = .mut →
      ∃ Pi : PathElems,
        π' = ⟨π.pos, π.projs ++ Pi⟩ ∧ Read v Pi v' := by
  induction h with
  | base hP hv =>
      intro _
      refine ⟨[], ?_, ?_⟩
      · subst hv
        simp
      · subst hv
        exact .base rfl rfl
  | @derefBox π π' v v₀ v' P Q k hv hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      refine ⟨PathElem.deref :: Pi, ?_, .derefBox hv rfl hread⟩
      rw [hπ]
      simp [List.append_assoc]
  | @derefMutBorrow π π' v v_c v' ℓ α₀ α τ_p P Q k
      hv hP _ _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      refine ⟨PathElem.deref :: Pi, ?_, .derefMutBorrow hv rfl hread⟩
      rw [hπ]
      simp [List.append_assoc]
  | derefMutBorrowDerefCapa _ _ hkcap _ _ _ =>
      intro hk
      rw [hk] at hkcap
      cases hkcap
  | derefShrBorrow _ _ _ hk _ _ =>
      intro hmut
      subst hmut
      rcases hk with hk | ⟨β, hk, _⟩
      · cases hk
      · cases hk
  | enterDeadMutBorrow _ hk _ _ =>
      intro hmut
      subst hmut
      rcases hk with hk | ⟨β, hk⟩
      · cases hk
      · cases hk
  | enterDeadShrBorrow _ hk _ _ =>
      intro hmut
      subst hmut
      rcases hk with hk | ⟨β, hk⟩
      · cases hk
      · cases hk
  | enterSharedLoan _ hk _ _ =>
      intro hmut
      exact absurd hmut hk
  | enterVirtualMutLoan _ hk _ _ =>
      intro hmut
      subst hmut
      rcases hk with hk | ⟨β, hk⟩
      · cases hk
      · cases hk
  | @enterFakeMutLoan π π' v v₀ v' α P k hv _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      refine ⟨PathElem.loan :: Pi, ?_, .fakeMutLoan hv rfl hread⟩
      rw [hπ]
      simp [List.append_assoc]
  | @enterVirtualBottom π π' v v₀ v' τ P k hv _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      refine ⟨PathElem.bot :: Pi, ?_, .bot hv rfl hread⟩
      rw [hπ]
      simp [List.append_assoc]
  | @fieldTuple π π' v v_i v' vs i P Q k
      hv hlookup hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      refine ⟨PathElem.field i :: Pi, ?_,
        .fieldTuple hv hlookup rfl hread⟩
      rw [hπ]
      simp [List.append_assoc]
  | @fieldAdt π π' v v_i v' T n? cons αs βs τs τs' vs i P Q k
      hv hlookup hP _ ih =>
      intro hk
      obtain ⟨Pi, hπ, hread⟩ := ih hk
      refine ⟨PathElem.field i :: Pi, ?_,
        .fieldAdt hv hlookup rfl hread⟩
      rw [hπ]
      simp [List.append_assoc]

theorem writeExists_of_place {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {i : Nat} {Pi : PathElems}
    (h : Place Γ Ω p .mut v ⟨i, Pi⟩) :
    ∀ nv, ∃ Ω', EnvWrite Ω ⟨i, Pi⟩ nv Ω' := by
  intro nv
  cases h with
  | base hfind hlook hpe =>
      obtain ⟨Pi', hπ, hread⟩ := placeEval_mut_read hpe rfl
      simp only [Path.mk.injEq, List.nil_append] at hπ
      obtain ⟨hpos, hPi⟩ := hπ
      subst hpos
      subst hPi
      obtain ⟨out, hw⟩ := read_write_exists hread nv
      exact ⟨_, .base hlook hw rfl⟩

private theorem valuesMoveable_eq (Δ : TyVarCtx) :
    ∀ {vs : List Value} {τs : List BC.Value},
    ∀ (hlen : vs.length = τs.length),
    (∀ i (hi : i < vs.length),
      vs[i].isMoveable Δ = τs[i].isMoveable D Δ.toBC) →
    valuesMoveable Δ vs = BC.Values.isMoveable D Δ.toBC τs := by
  intro vs
  induction vs with
  | nil =>
      intro τs hlen _
      cases τs with
      | nil => simp [valuesMoveable, BC.Values.isMoveable]
      | cons τ τs => simp at hlen
  | cons v vs ih =>
      intro τs hlen h
      cases τs with
      | nil => simp at hlen
      | cons τ τs =>
          have hlenTail : vs.length = τs.length := by simpa using hlen
          have hhead : v.isMoveable Δ = τ.isMoveable D Δ.toBC := by
            have h0 := h 0 (by simp)
            simpa only [List.getElem_cons_zero] using h0
          have htail := ih hlenTail (fun i hi => by
            have hs := h (i + 1) (by simpa using Nat.succ_lt_succ hi)
            simpa only [List.getElem_cons_succ] using hs)
          simp only [valuesMoveable, BC.Values.isMoveable] at htail ⊢
          apply propext
          constructor
          · intro hall
            refine ⟨hhead ▸ hall v (by simp), ?_⟩
            rw [← htail]
            exact fun w hw => hall w (by simp [hw])
          · intro hall w hw
            rcases List.mem_cons.mp hw with rfl | hw
            · exact hhead ▸ hall.1
            · have := htail ▸ hall.2
              exact this w hw

theorem toBC_isMoveable (Δ : TyVarCtx) {v : Value} {τ_v : BC.Value}
    (h : ToBC v τ_v) :
    v.isMoveable Δ = τ_v.isMoveable D Δ.toBC := by
  induction h with
  | lit hv hτ =>
      subst hv
      subst hτ
      simp [Value.isMoveable, BC.Value.isMoveable,
        BC.Literal.Val.toType, BC.Literal.Val.ty]
  | var hv hτ =>
      subst hv
      subst hτ
      simp only [Value.isMoveable, BC.Value.isMoveable,
        TyVarMove, BC.TyVarMove]
  | tuple hv hτ hlen htos ih =>
      subst hv
      subst hτ
      simp only [Value.isMoveable, BC.Value.isMoveable]
      exact valuesMoveable_eq Δ hlen ih
  | adt hv hτ =>
      subst hv
      subst hτ
      -- BLOCKER: `BC.Value.isMoveable` on a *folded* ADT consults the declared
      -- move clause of `T` (`ᴰ.lookup T` and `T_d.move`), while the LLBCα side
      -- only records that every field value is moveable.  Relating the two needs
      -- `ᴰ.WellFormed` (`TypeDecl.WfMoveable`) plus a substitution lemma for
      -- `TypeDecl.fieldTypes`, neither of which is available here.
      sorry
  | cons hv hlen htos hτ ih =>
      subst hv
      subst hτ
      simp only [Value.isMoveable, BC.Value.isMoveable]
      exact valuesMoveable_eq Δ hlen (fun i hi => ih i hi)
  | mutLoan hv hτ =>
      subst hv
      subst hτ
      simp only [Value.isMoveable, BC.Value.isMoveable]
  | mutBorrow hv _ hτ _ =>
      subst hv
      subst hτ
      simp only [Value.isMoveable, BC.Value.isMoveable]
  | deadMutBorrow hv hτ =>
      subst hv
      subst hτ
      simp only [Value.isMoveable, BC.Value.isMoveable]
  | virtualMutLoan hv hτ =>
      subst hv
      subst hτ
      simp only [Value.isMoveable, BC.Value.isMoveable]
  | fakeMutLoan hv _ hτ _ =>
      subst hv
      subst hτ
      simp only [Value.isMoveable, BC.Value.isMoveable]
  | shrLoan hv _ hτ _ =>
      subst hv
      subst hτ
      simp only [Value.isMoveable, BC.Value.isMoveable]
  | shrBorrow hv hτ =>
      subst hv
      subst hτ
      simp only [Value.isMoveable, BC.Value.isMoveable]
  | deadShrBorrow hv hτ =>
      subst hv
      subst hτ
      simp only [Value.isMoveable, BC.Value.isMoveable]
  | box hv _ hτ _ =>
      subst hv
      subst hτ
      simp only [Value.isMoveable, BC.Value.isMoveable]
  | bot hv hτ =>
      subst hv
      subst hτ
      simp only [Value.isMoveable, BC.Value.isMoveable]

theorem latestFuture_allLive {Γ : LftCtx} {τ_f : BC.Value}
    {τs : List BC.Value}
    (hbase : BC.Value.AllLive Γ τ_f)
    (hseq : ∀ τ ∈ τs, BC.Value.AllLive Γ τ) :
    BC.Value.AllLive Γ (latestFuture τ_f τs) := by
  induction τs generalizing τ_f with
  | nil =>
      exact hbase
  | cons τ τs ih =>
      apply ih (hseq τ (by simp))
      intro τ' hτ'
      exact hseq τ' (by simp [hτ'])

private theorem BC.Values.AllLive.of_get {Γ : LftCtx}
    {τs : List BC.Value}
    (h : ∀ i (hi : i < τs.length), τs[i].AllLive Γ) :
    BC.Values.AllLive Γ τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨by
          convert h 0 (by simp) using 1
          simp only [List.getElem_cons_zero],
        ih (fun i hi => by
          convert h (i + 1)
            (by simpa using Nat.succ_lt_succ hi) using 1
          simp only [List.getElem_cons_succ])⟩

theorem toBC_allLive {Γ : LftCtx} {v : Value} {τ_v : BC.Value}
    (hal : Value.AllLive Γ v) (h : ToBC v τ_v) :
    BCValueAllLive Γ τ_v := by
  induction h with
  | lit _ hτ =>
      subst hτ
      trivial
  | var _ hτ =>
      subst hτ
      trivial
  | tuple hv hτ hlen htos ih =>
      subst hv
      subst hτ
      exact BC.Values.AllLive.of_get (fun i hi =>
        ih i (by grind)
          (Values.AllValidLifetimes.get hal i (by grind)))
  | adt hv hτ =>
      subst hv
      subst hτ
      exact ⟨hal.2.2.1, BC.Values.AllLive.of_get (fun i hi =>
        hal.2.2.2.1 _ (List.getElem_mem hi))⟩
  | cons hv hlen htos hτ ih =>
      subst hv
      subst hτ
      exact ⟨hal.2.2.1,
        BC.Values.AllLive.of_get (fun i hi =>
          hal.2.2.2.1 _ (List.getElem_mem hi)),
        BC.Values.AllLive.of_get (fun i hi =>
          ih i (by grind)
            (Values.AllValidLifetimes.get hal.2.2.2.2 i (by grind)))⟩
  | mutLoan hv hτ =>
      subst hv
      subst hτ
      exact ⟨hal.2.1, latestFuture_allLive hal.2.2.1 hal.2.2.2⟩
  | mutBorrow hv _ hτ ih =>
      subst hv
      subst hτ
      exact ⟨hal.2.1, hal.2.2.1, ih hal.2.2.2⟩
  | deadMutBorrow hv hτ =>
      rename_i α τ_p τ_c v_inner
      subst hv
      subst hτ
      cases v_inner with
      | none => exact ⟨hal.1, hal.2.1, hal.2.2⟩
      | some v_inner => exact ⟨hal.1, hal.2.1, hal.2.2.1⟩
  | virtualMutLoan hv hτ =>
      subst hv
      subst hτ
      exact ⟨hal.2.1,
        latestFuture_allLive hal.2.2.2.1 hal.2.2.2.2⟩
  | fakeMutLoan hv _ hτ ih =>
      subst hv
      subst hτ
      exact ⟨hal.1, ih hal.2⟩
  | shrLoan hv _ hτ ih =>
      subst hv
      subst hτ
      exact ⟨hal.1, ih hal.2⟩
  | shrBorrow hv hτ =>
      subst hv
      subst hτ
      exact ⟨hal.2.2.1, hal.2.2.2⟩
  | deadShrBorrow hv hτ =>
      rename_i α τ_b v_inner
      subst hv
      subst hτ
      cases v_inner with
      | none => exact ⟨hal.1, hal.2⟩
      | some v_inner => exact ⟨hal.1, hal.2.1⟩
  | box hv _ hτ ih =>
      subst hv
      subst hτ
      exact ih hal
  | bot hv hτ =>
      subst hv
      subst hτ
      trivial

theorem hasType_bot_bot {Δ : TyVarCtx} {Γ : LftCtx}
    {τ_v τ : BC.Value}
    (hsub : BC.Subtype D Δ.toBC Γ τ_v τ) :
    HasType D Δ Γ (.bot none τ_v) (.bot τ) := by
  refine ⟨.bot τ_v, ToBC.bot rfl rfl, ?_⟩
  exact BC.Subtype.bot rfl rfl (.bot rfl)
    (BC.Compat.symm (BC.Compat.bot rfl hsub.toCompat))

end BorrowCheck.LLBCA
