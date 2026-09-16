module

public import BorrowCheck.LLBC.Proofs.Sim.State

@[expose] public section

namespace BorrowCheck.LLBC

/-- Ordinary-to-cyclic conversion and every borrower-ending step decrease this rank. -/
def Value.borrowWeight : Value → Nat
  | .mutBorrow _ v => v.borrowWeight + 2
  | .cyclicMutBorrow _ _ v => v.borrowWeight + 1
  | .shrBorrow .. => 1
  | .shrLoan _ v | .box v => v.borrowWeight
  | .tuple vs | .adt _ _ _ vs => (vs.map Value.borrowWeight).sum
  | .lit _ | .bot _ | .mutLoan .. | .cyclicMutLoan .. => 0

def EnvElem.borrowWeight : EnvElem → Nat
  | .binding _ v => v.borrowWeight
  | .frame => 0

def Env.borrowWeight (Ω : Env) : Nat := (Ω.elems.map EnvElem.borrowWeight).sum

def Value.readPath : Value → PathElems → Option Value
  | v, [] => some v
  | .box v, .deref :: P | .mutBorrow _ v, .deref :: P
  | .shrLoan _ v, .loan :: P | .cyclicMutBorrow _ _ v, .cycle :: P =>
      v.readPath P
  | .tuple vs, .field i :: P | .adt _ _ _ vs, .field i :: P =>
      vs[i]?.bind (fun v => v.readPath P)
  | _, _ => none

theorem Read.readPath {v w : Value} {P : PathElems} (h : Read v P w) :
    v.readPath P = some w := by
  induction h with
  | base hp he => subst hp; subst he; rfl
  | derefBox he hp h ih | mutBorrow he hp h ih | shrLoan he hp h ih
  | cyclicMutBorrow he hp h ih =>
      subst he; subst hp
      exact ih
  | fieldTuple he hg hp h ih | fieldAdt he hg hp h ih =>
      subst he; subst hp
      simp only [Value.readPath, hg, Option.bind_some, ih]

theorem Read.deterministic {v w w' : Value} {P : PathElems}
    (h : Read v P w) (h' : Read v P w') : w = w' :=
  Option.some.inj (h.readPath.symm.trans h'.readPath)

private theorem sum_map_set_add {α : Type} (f : α → Nat) {xs : List α}
    {i : Nat} {old : α} (hg : xs[i]? = some old) (new : α) :
    ((xs.set i new).map f).sum + f old = (xs.map f).sum + f new := by
  induction xs generalizing i with
  | nil => simp at hg
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
          subst old
          simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
          omega
      | succ i =>
          have hh := ih (by simpa using hg)
          simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
          omega

theorem Write.borrowWeight {v out new : Value} {P : PathElems}
    (h : Write v P new out) :
    ∃ old, Read v P old ∧ out.borrowWeight + old.borrowWeight =
      v.borrowWeight + new.borrowWeight := by
  induction h with
  | base hp he =>
      subst he
      exact ⟨_, .base hp rfl, Nat.add_comm _ _⟩
  | derefBox he hp ho h ih =>
      subst he; subst ho
      obtain ⟨old, hr, heq⟩ := ih
      refine ⟨old, .derefBox rfl hp hr, ?_⟩
      simpa only [Value.borrowWeight] using heq
  | mutBorrow he hp ho h ih =>
      subst he; subst ho
      obtain ⟨old, hr, heq⟩ := ih
      refine ⟨old, .mutBorrow rfl hp hr, ?_⟩
      simp only [Value.borrowWeight]
      omega
  | shrLoan he hp ho h ih =>
      subst he; subst ho
      obtain ⟨old, hr, heq⟩ := ih
      refine ⟨old, .shrLoan rfl hp hr, ?_⟩
      simpa only [Value.borrowWeight] using heq
  | cyclicMutBorrow he hp ho h ih =>
      subst he; subst ho
      obtain ⟨old, hr, heq⟩ := ih
      refine ⟨old, .cyclicMutBorrow rfl hp hr, ?_⟩
      simp only [Value.borrowWeight]
      omega
  | fieldTuple he hg hp ho h ih =>
      rename_i replacement oldField newField fields index whole rest
      subst he; subst ho
      obtain ⟨old, hr, heq⟩ := ih
      have hsum := sum_map_set_add Value.borrowWeight hg newField
      refine ⟨old, .fieldTuple rfl hg hp hr, ?_⟩
      simp only [Value.borrowWeight]
      omega
  | fieldAdt he hg hp ho h ih =>
      rename_i replacement oldField newField typeName tag types fields index whole rest
      subst he; subst ho
      obtain ⟨old, hr, heq⟩ := ih
      have hsum := sum_map_set_add Value.borrowWeight hg newField
      refine ⟨old, .fieldAdt rfl hg hp hr, ?_⟩
      simp only [Value.borrowWeight]
      omega

theorem Write.borrowWeight_eq {v out new old : Value} {P : PathElems}
    (h : Write v P new out) (hr : Read v P old) :
    out.borrowWeight + old.borrowWeight = v.borrowWeight + new.borrowWeight := by
  obtain ⟨old', hr', he⟩ := h.borrowWeight
  rw [hr'.deterministic hr] at he
  exact he

theorem EnvWrite.borrowWeight {Ω Ω' : Env} {π : Path} {new : Value}
    (h : EnvWrite Ω π new Ω') :
    ∃ old, EnvRead Ω π old ∧ Ω'.borrowWeight + old.borrowWeight =
      Ω.borrowWeight + new.borrowWeight := by
  cases h with
  | @base v out hl hw he =>
      obtain ⟨old, hr, hweight⟩ := hw.borrowWeight
      refine ⟨old, .base hl hr, ?_⟩
      subst Ω'
      cases hg : Ω.elems[π.pos]? with
      | none => simp [Env.lookup, hg] at hl
      | some e =>
          cases e with
          | frame => simp [Env.lookup, hg] at hl
          | binding b w =>
              simp only [Env.lookup, hg, Option.bind_some, Option.some.injEq] at hl
              subst w
              have hs := sum_map_set_add EnvElem.borrowWeight hg (.binding b out)
              simp only [EnvElem.borrowWeight] at hs
              simp only [Env.update, hg, Env.borrowWeight]
              omega

theorem EnvRead.deterministic {Ω : Env} {π : Path} {v w : Value}
    (h : EnvRead Ω π v) (h' : EnvRead Ω π w) : v = w := by
  cases h with
  | base hl hr =>
      cases h' with
      | base hl' hr' =>
          have he := Option.some.inj (hl.symm.trans hl')
          subst he
          exact hr.deterministic hr'

theorem EnvWrite.borrowWeight_eq {Ω Ω' : Env} {π : Path} {new old : Value}
    (h : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) :
    Ω'.borrowWeight + old.borrowWeight = Ω.borrowWeight + new.borrowWeight := by
  obtain ⟨old', hr', he⟩ := h.borrowWeight
  rw [hr'.deterministic hr] at he
  exact he

theorem Reorg.borrowWeight_le {D : BC.DeclCtx} {Ω Ω' : Env}
    (h : Reorg D Ω Ω') : Ω'.borrowWeight ≤ Ω.borrowWeight := by
  induction h with
  | refl he => subst he; exact Nat.le_refl _
  | trans h₁ h₂ ih₁ ih₂ => exact ih₂.trans ih₁
  | shrBorrow hr hw =>
      have he := hw.borrowWeight_eq hr
      simp only [Value.borrowWeight] at he
      omega
  | shrLoan hr hw | shrLoanFresh hr hf hw =>
      have he := hw.borrowWeight_eq hr
      simp only [Value.borrowWeight] at he
      omega
  | mutBorrow hr hl hd ht hw hw' | cyclicMutBorrow hr hl hd hw hw' =>
      have he := hw.borrowWeight_eq hr
      obtain ⟨old, hr', he'⟩ := hw'.borrowWeight
      simp only [Value.borrowWeight] at he
      omega
  | mutBorrowCyclic hr hl hw ht he =>
      have hv := hw.borrowWeight_eq hl
      have heq := he.borrowWeight_eq hr
      simp only [Value.borrowWeight] at hv heq
      omega

/-- A target-only observation used to distinguish value movement from loan wrappers. -/
def Value.stripSharedLoans : Value → Value
  | .shrLoan _ v => v.stripSharedLoans
  | .box v => .box v.stripSharedLoans
  | .mutBorrow ℓ v => .mutBorrow ℓ v.stripSharedLoans
  | .cyclicMutBorrow ℓ τ v => .cyclicMutBorrow ℓ τ v.stripSharedLoans
  | .tuple vs => .tuple (vs.map Value.stripSharedLoans)
  | .adt T n ts vs => .adt T n ts (vs.map Value.stripSharedLoans)
  | v => v

def EnvElem.stripSharedLoans : EnvElem → EnvElem
  | .binding b v => .binding b v.stripSharedLoans
  | .frame => .frame

def Env.stripSharedLoans (Ω : Env) : Env := ⟨Ω.elems.map EnvElem.stripSharedLoans⟩

private theorem map_set_same {α β : Type} (f : α → β) {xs : List α}
    {i : Nat} {old new : α} (hg : xs[i]? = some old) (he : f new = f old) :
    (xs.set i new).map f = xs.map f := by
  induction xs generalizing i with
  | nil => simp at hg
  | cons x xs ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hg
          subst old
          simp only [List.set_cons_zero, List.map_cons, he]
      | succ i =>
          simpa only [List.set_cons_succ, List.map_cons, List.cons.injEq, true_and] using
            ih (by simpa using hg)

theorem Write.stripSharedLoans_of_readPath {v out new old : Value} {P : PathElems}
    (h : Write v P new out) (hr : v.readPath P = some old)
    (he : new.stripSharedLoans = old.stripSharedLoans) :
    out.stripSharedLoans = v.stripSharedLoans := by
  induction h generalizing old with
  | base hp ho =>
      subst hp; subst ho
      simp only [Value.readPath, Option.some.injEq] at hr
      subst old
      exact he
  | derefBox hv hp ho h ih | mutBorrow hv hp ho h ih
  | shrLoan hv hp ho h ih | cyclicMutBorrow hv hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [Value.readPath] at hr
      simp only [Value.stripSharedLoans, ih hr he]
  | fieldTuple hv hg hp ho h ih | fieldAdt hv hg hp ho h ih =>
      subst hv; subst hp; subst ho
      simp only [Value.readPath, hg, Option.bind_some] at hr
      have hc := map_set_same Value.stripSharedLoans hg (ih hr he)
      simp only [Value.stripSharedLoans, hc]

theorem EnvWrite.stripSharedLoans {Ω Ω' : Env} {π : Path} {new old : Value}
    (h : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old)
    (he : new.stripSharedLoans = old.stripSharedLoans) :
    Ω'.stripSharedLoans = Ω.stripSharedLoans := by
  cases h with
  | @base v out hl hw hout =>
      cases hr with
      | base hl' hr =>
          have hv := Option.some.inj (hl.symm.trans hl')
          subst hv
          have heq := hw.stripSharedLoans_of_readPath hr.readPath he
          subst Ω'
          cases hg : Ω.elems[π.pos]? with
          | none => simp [Env.lookup, hg] at hl
          | some e =>
              cases e with
              | frame => simp [Env.lookup, hg] at hl
              | binding b w =>
                  simp only [Env.lookup, hg, Option.bind_some, Option.some.injEq] at hl
                  subst w
                  have hb : (EnvElem.binding b out).stripSharedLoans =
                      (EnvElem.binding b v).stripSharedLoans := by
                    simpa only [EnvElem.stripSharedLoans] using
                      congrArg (fun v => EnvElem.binding b v) heq
                  have hs := map_set_same EnvElem.stripSharedLoans hg hb
                  simpa only [Env.update, hg, Env.stripSharedLoans, Env.mk.injEq] using hs

theorem Reorg.stripSharedLoans_of_weight_eq {D : BC.DeclCtx} {Ω Ω' : Env}
    (h : Reorg D Ω Ω') (hw : Ω'.borrowWeight = Ω.borrowWeight) :
    Ω'.stripSharedLoans = Ω.stripSharedLoans := by
  revert hw
  induction h with
  | refl he => intro hw; subst he; rfl
  | trans h₁ h₂ ih₁ ih₂ =>
      intro hw
      have hl₁ := h₁.borrowWeight_le
      have hl₂ := h₂.borrowWeight_le
      exact (ih₂ (by omega)).trans (ih₁ (by omega))
  | shrLoan hr he | shrLoanFresh hr hf he =>
      intro hw
      exact he.stripSharedLoans hr (by simp only [Value.stripSharedLoans])
  | shrBorrow hr he =>
      intro hw
      have hv := he.borrowWeight_eq hr
      simp only [Value.borrowWeight] at hv
      omega
  | mutBorrow hr hl hd ht he he' | cyclicMutBorrow hr hl hd he he' =>
      intro hw
      have hv := he.borrowWeight_eq hr
      obtain ⟨old, hr', hv'⟩ := he'.borrowWeight
      simp only [Value.borrowWeight] at hv
      omega
  | mutBorrowCyclic hr hl he ht he' =>
      intro hw
      have hv := he.borrowWeight_eq hl
      have hv' := he'.borrowWeight_eq hr
      simp only [Value.borrowWeight] at hv hv'
      omega

theorem Read.stripSharedLoans {v w : Value} {P : PathElems} (h : Read v P w) :
    Read v.stripSharedLoans (P.filter (· != .loan)) w.stripSharedLoans := by
  induction h with
  | base hp he => subst he; subst hp; exact .base rfl rfl
  | derefBox he hp h ih =>
      subst he; subst hp
      simp only [Value.stripSharedLoans]
      exact .derefBox rfl (by simp) ih
  | mutBorrow he hp h ih =>
      subst he; subst hp
      simp only [Value.stripSharedLoans]
      exact .mutBorrow rfl (by simp) ih
  | shrLoan he hp h ih =>
      subst he; subst hp
      simpa [Value.stripSharedLoans] using ih
  | cyclicMutBorrow he hp h ih =>
      subst he; subst hp
      simp only [Value.stripSharedLoans]
      exact .cyclicMutBorrow rfl (by simp) ih
  | fieldTuple he hg hp h ih =>
      subst he; subst hp
      rename_i result field fields index rest
      simp only [Value.stripSharedLoans]
      exact .fieldTuple (f := index) rfl (by simp [List.getElem?_map, hg]) (by simp) ih
  | fieldAdt he hg hp h ih =>
      subst he; subst hp
      rename_i result field typeName tag types fields index rest
      simp only [Value.stripSharedLoans]
      exact .fieldAdt (f := index) rfl (by simp [List.getElem?_map, hg]) (by simp) ih

theorem Write.stripSharedLoans {v w out : Value} {P : PathElems}
    (h : Write v P w out) :
    Write v.stripSharedLoans (P.filter (· != .loan))
      w.stripSharedLoans out.stripSharedLoans := by
  induction h with
  | base hp he => subst he; subst hp; exact .base rfl rfl
  | derefBox he hp ho h ih =>
      subst he; subst hp; subst ho
      simp only [Value.stripSharedLoans]
      exact .derefBox rfl (by simp) rfl ih
  | mutBorrow he hp ho h ih =>
      subst he; subst hp; subst ho
      simp only [Value.stripSharedLoans]
      exact .mutBorrow rfl (by simp) rfl ih
  | shrLoan he hp ho h ih =>
      subst he; subst hp; subst ho
      simpa [Value.stripSharedLoans] using ih
  | cyclicMutBorrow he hp ho h ih =>
      subst he; subst hp; subst ho
      simp only [Value.stripSharedLoans]
      exact .cyclicMutBorrow rfl (by simp) rfl ih
  | fieldTuple he hg hp ho h ih =>
      subst he; subst hp; subst ho
      simp only [Value.stripSharedLoans, List.map_set]
      exact .fieldTuple rfl (by simp [List.getElem?_map, hg]) (by simp)
        rfl ih
  | fieldAdt he hg hp ho h ih =>
      subst he; subst hp; subst ho
      simp only [Value.stripSharedLoans, List.map_set]
      exact .fieldAdt rfl (by simp [List.getElem?_map, hg]) (by simp)
        rfl ih

theorem Env.lookup_stripSharedLoans (Ω : Env) (i : Nat) :
    Ω.stripSharedLoans.lookup i = (Ω.lookup i).map Value.stripSharedLoans := by
  cases hg : Ω.elems[i]? with
  | none => simp [Env.stripSharedLoans, Env.lookup, List.getElem?_map, hg]
  | some e =>
      cases e with
      | frame => simp [Env.stripSharedLoans, Env.lookup, List.getElem?_map, hg, EnvElem.stripSharedLoans]
      | binding b v =>
          simp [Env.stripSharedLoans, Env.lookup, List.getElem?_map, hg, EnvElem.stripSharedLoans]

theorem Env.update_stripSharedLoans (Ω : Env) (i : Nat) (v : Value) :
    (Ω.update i v).stripSharedLoans =
      Ω.stripSharedLoans.update i v.stripSharedLoans := by
  cases hg : Ω.elems[i]? with
  | none => simp [Env.update, Env.stripSharedLoans, List.getElem?_map, hg]
  | some e =>
      cases e with
      | frame =>
          simp [Env.update, Env.stripSharedLoans, List.getElem?_map, hg, EnvElem.stripSharedLoans]
      | binding b w =>
          simp [Env.update, Env.stripSharedLoans, List.getElem?_map, hg,
            EnvElem.stripSharedLoans, List.map_set]

theorem EnvRead.stripSharedLoans {Ω : Env} {π : Path} {v : Value}
    (h : EnvRead Ω π v) :
    EnvRead Ω.stripSharedLoans ⟨π.pos, π.projs.filter (· != .loan)⟩ v.stripSharedLoans := by
  cases h with
  | base hl hr =>
      exact .base (by simp [Env.lookup_stripSharedLoans, hl]) hr.stripSharedLoans

theorem EnvWrite.stripSharedLoans_write {Ω Ω' : Env} {π : Path} {v : Value}
    (h : EnvWrite Ω π v Ω') :
    EnvWrite Ω.stripSharedLoans ⟨π.pos, π.projs.filter (· != .loan)⟩
      v.stripSharedLoans Ω'.stripSharedLoans := by
  cases h with
  | base hl hw he =>
      subst Ω'
      exact .base (by simp [Env.lookup_stripSharedLoans, hl]) hw.stripSharedLoans
        (Env.update_stripSharedLoans _ _ _)

theorem Moveable.stripSharedLoans {Ω : Env} {v : Value} (h : Moveable Ω v) :
    Moveable Ω.stripSharedLoans v.stripSharedLoans := by
  induction h with
  | lit he => subst he; simp only [Value.stripSharedLoans]; exact .lit rfl
  | tuple he hm ih =>
      subst he
      simp only [Value.stripSharedLoans]
      refine .tuple rfl ?_
      intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      exact ih v hv
  | adt he hm ih =>
      subst he
      simp only [Value.stripSharedLoans]
      refine .adt rfl ?_
      intro w hw
      obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
      exact ih v hv
  | mutBorrow he => subst he; simp only [Value.stripSharedLoans]; exact .mutBorrow rfl
  | cyclicMutBorrow he => subst he; simp only [Value.stripSharedLoans]; exact .cyclicMutBorrow rfl
  | shrBorrow he => subst he; simp only [Value.stripSharedLoans]; exact .shrBorrow rfl
  | box he => subst he; simp only [Value.stripSharedLoans]; exact .box rfl
  | bot he => subst he; simp only [Value.stripSharedLoans]; exact .bot rfl
  | shrLoan he hn hm ih =>
      subst he
      simpa only [Value.stripSharedLoans] using ih
  | cyclicMutLoan he hl hw hb hm ih =>
      subst he
      have hl' := hl.stripSharedLoans
      have hw' := hw.stripSharedLoans_write
      have hb' := hb.stripSharedLoans
      simp only [Value.stripSharedLoans] at hl' hw' hb' ⊢
      exact .cyclicMutLoan rfl hl' hw' hb' ih

theorem Read.append {v u w : Value} {P Q : PathElems}
    (h : Read v P u) (h' : Read u Q w) : Read v (P ++ Q) w := by
  induction h with
  | base hp he => subst he; subst hp; exact h'
  | derefBox he hp h ih => exact .derefBox he (by rw [hp]; rfl) (ih h')
  | mutBorrow he hp h ih => exact .mutBorrow he (by rw [hp]; rfl) (ih h')
  | shrLoan he hp h ih => exact .shrLoan he (by rw [hp]; rfl) (ih h')
  | cyclicMutBorrow he hp h ih => exact .cyclicMutBorrow he (by rw [hp]; rfl) (ih h')
  | fieldTuple he hg hp h ih => exact .fieldTuple he hg (by rw [hp]; rfl) (ih h')
  | fieldAdt he hg hp h ih => exact .fieldAdt he hg (by rw [hp]; rfl) (ih h')

theorem EnvRead.append {Ω : Env} {π : Path} {v w : Value} {Q : PathElems}
    (h : EnvRead Ω π v) (h' : Read v Q w) : EnvRead Ω (π ++ Q) w := by
  cases h with
  | base hl hr => exact .base hl (hr.append h')

theorem PlaceEval.read_at_output {Ω : Env} {π π' : Path} {v w : Value}
    {P : Projs} {k : Capa} (h : PlaceEval Ω π v P k w π')
    (hr : EnvRead Ω π v) : EnvRead Ω π' w := by
  induction h with
  | base hp he hπ => subst he; subst hπ; exact hr
  | derefBox he hp h ih =>
      subst he
      exact ih (hr.append (.derefBox rfl rfl (.base rfl rfl)))
  | derefMutBorrow he hp h ih =>
      subst he
      exact ih (hr.append (.mutBorrow rfl rfl (.base rfl rfl)))
  | derefShrBorrow he hp hk hl h ih =>
      exact ih (hl.append (.shrLoan rfl rfl (.base rfl rfl)))
  | enterSharedLoan he hk h ih =>
      subst he
      exact ih (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
  | cyclicMutLoan he hb h ih =>
      exact ih (hb.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
  | fieldTuple he hg hp h ih =>
      subst he
      exact ih (hr.append (.fieldTuple rfl hg rfl (.base rfl rfl)))
  | fieldAdt he hg hp h ih =>
      subst he
      exact ih (hr.append (.fieldAdt rfl hg rfl (.base rfl rfl)))

theorem Place.read_at_output {Ω : Env} {p : BC.Place} {k : Capa}
    {v : Value} {π : Path} (h : Place Ω p k v π) : EnvRead Ω π v := by
  cases h with
  | base hf hl hp => exact hp.read_at_output (.base hl (.base rfl rfl))

theorem Env.borrowWeight_pushAnon (Ω : Env) (v : Value) :
    (Ω.pushAnon v).borrowWeight = Ω.borrowWeight + v.borrowWeight := by
  simp [Env.pushAnon, Env.cons, Env.borrowWeight, EnvElem.borrowWeight,
    Nat.add_comm]

theorem EvalStmt.free_borrowWeight {D : BC.DeclCtx} {Ω Ω' : Env} {n : Nat}
    {p : BC.Place} {r : BC.Result}
    (h : EvalStmt D Ω n (.free p) (.state r Ω')) :
    r = .unit ∧ Ω'.borrowWeight = Ω.borrowWeight := by
  cases h with
  | free hs hp hm hc hw he ho =>
      cases ho
      have hv := hw.borrowWeight_eq hp.read_at_output
      simp only [Value.borrowWeight] at hv
      subst he
      rw [Env.borrowWeight_pushAnon]
      exact ⟨rfl, by omega⟩
  | abort hs | nop hs | «return» hs | «break» hs | «continue» hs | assign hs
  | switchBranch hs | switchFallback hs | «match» hs | loopOutOfFuel hs
  | loopContinue hs | loopExit hs | callOutOfFuel hs | callBodyReturn hs
  | callBodyStop hs => cases hs

end BorrowCheck.LLBC

end
