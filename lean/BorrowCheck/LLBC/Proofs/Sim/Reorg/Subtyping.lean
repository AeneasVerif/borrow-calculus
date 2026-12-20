module

public import BorrowCheck.LLBC.Proofs.Sim.Reorg.Preservation
public import BorrowCheck.LLBC.Proofs.Sim.Translation.Erasure
public import BorrowCheck.LLBCA.Proofs.Typing.SubtypeWeak

@[expose] public section

namespace BorrowCheck.LLBCA.SubtypingSimulation

/-- `subtypeSequence.wellFormedL`, closedness included. -/
private theorem subtypeSequence.wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} (hD : D.WellFormed) {τ_f : BC.Ty} {τs : List BC.Ty}
    (hseq : subtypeSequence D Δ Γ Α τ_f τs)
    (hwf : BC.Ty.WellFormed D Δ.toBC τ_f) :
    ∀ τ ∈ τs, BC.Ty.WellFormed D Δ.toBC τ := by
  induction τs generalizing τ_f with
  | nil => intro τ hτ; simp at hτ
  | cons τ₀ τs ih =>
      intro τ hτ
      have hwf₀ : BC.Ty.WellFormed D Δ.toBC τ₀ := hseq.1.wf_fwd hD hwf
      rcases List.mem_cons.mp hτ with rfl | hmem
      · exact hwf₀
      · exact ih hseq.2 hwf₀ τ hmem

inductive ValueContext where
  | hole
  | box (id_box : LLBC.BoxId) (inner : ValueContext)
  | mutBorrow (ℓ : LoanId) (inner : ValueContext)
  | shrLoan (ℓ : LoanId) (inner : ValueContext)
  | cyclicMutBorrow (ℓ : LoanId) (τ : BC.Ty) (inner : ValueContext)
  | resLoan (ℓ : LoanId) (τ : BC.Ty) (inner : ValueContext)
  | cyclicResLoan (ℓ : LoanId) (τ : BC.Ty) (inner : ValueContext)
  | tuple (left : List LLBC.Value) (inner : ValueContext) (right : List LLBC.Value)
  | adt (T : String) (tag : Nat) (ts : List BC.Ty)
      (left : List LLBC.Value) (inner : ValueContext) (right : List LLBC.Value)

def ValueContext.plug (C : ValueContext) (v : LLBC.Value) : LLBC.Value :=
  match C with
  | .hole => v
  | .box id_box C => .box id_box (C.plug v)
  | .mutBorrow ℓ C => .mutBorrow ℓ (C.plug v)
  | .shrLoan ℓ C => .shrLoan ℓ (C.plug v)
  | .cyclicMutBorrow ℓ τ C => .cyclicMutBorrow ℓ τ (C.plug v)
  | .resLoan ℓ τ C => .resLoan ℓ (C.plug v) τ
  | .cyclicResLoan ℓ τ C => .cyclicResLoan ℓ τ (C.plug v)
  | .tuple left C right => .tuple (left ++ C.plug v :: right)
  | .adt T tag ts left C right => .adt T tag ts (left ++ C.plug v :: right)

def ValueContext.path : ValueContext → LLBC.PathElems
  | .hole => []
  | .box _ C | .mutBorrow _ C => .deref :: C.path
  | .shrLoan _ C | .resLoan _ _ C | .cyclicResLoan _ _ C => .loan :: C.path
  | .cyclicMutBorrow _ _ C => .cycle :: C.path
  | .tuple left C _ | .adt _ _ _ left C _ => .field left.length :: C.path

def ValueContext.loans : ValueContext → List LoanId
  | .hole => []
  | .box _ C => C.loans
  | .mutBorrow ℓ C | .shrLoan ℓ C | .cyclicMutBorrow ℓ _ C
  | .resLoan ℓ _ C | .cyclicResLoan ℓ _ C => ℓ :: C.loans
  | .tuple left C right | .adt _ _ _ left C right =>
      LLBC.Values.loans left ++ C.loans ++ LLBC.Values.loans right

theorem ValueContext.read (C : ValueContext) (v : LLBC.Value) :
    LLBC.Read (C.plug v) C.path v := by
  induction C with
  | hole => exact .base rfl rfl
  | box id_box C ih => exact .derefBox rfl rfl ih
  | mutBorrow ℓ C ih => exact .mutBorrow rfl rfl ih
  | shrLoan ℓ C ih => exact .shrLoan rfl rfl ih
  | cyclicMutBorrow ℓ τ C ih => exact .cyclicMutBorrow rfl rfl ih
  | resLoan ℓ τ C ih => exact .resLoan rfl rfl ih
  | cyclicResLoan ℓ τ C ih => exact .cyclicResLoan rfl rfl ih
  | tuple left C right ih => exact .fieldTuple rfl (by simp) rfl ih
  | adt T tag ts left C right ih => exact .fieldAdt rfl (by simp) rfl ih

theorem ValueContext.write (C : ValueContext) (v v' : LLBC.Value) :
    LLBC.Write (C.plug v) C.path v' (C.plug v') := by
  induction C with
  | hole => exact .base rfl rfl
  | box id_box C ih => exact .derefBox rfl rfl rfl ih
  | mutBorrow ℓ C ih => exact .mutBorrow rfl rfl rfl ih
  | shrLoan ℓ C ih => exact .shrLoan rfl rfl rfl ih
  | cyclicMutBorrow ℓ τ C ih => exact .cyclicMutBorrow rfl rfl rfl ih
  | resLoan ℓ τ C ih => exact .resLoan rfl rfl rfl ih
  | cyclicResLoan ℓ τ C ih => exact .cyclicResLoan rfl rfl rfl ih
  | tuple left C right ih =>
      exact .fieldTuple rfl (by simp) rfl (by simp [ValueContext.plug]) ih
  | adt T tag ts left C right ih =>
      exact .fieldAdt rfl (by simp) rfl (by simp [ValueContext.plug]) ih

private theorem values_loans_append (xs ys : List LLBC.Value) :
    LLBC.Values.loans (xs ++ ys) = LLBC.Values.loans xs ++ LLBC.Values.loans ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [LLBC.Values.loans, ih]

theorem ValueContext.mem_loans (C : ValueContext) (v : LLBC.Value) (ℓ : LoanId) :
    ℓ ∈ (C.plug v).loans ↔ ℓ ∈ C.loans ∨ ℓ ∈ v.loans := by
  induction C with
  | hole => simp [ValueContext.plug, ValueContext.loans]
  | box id_box C ih => simpa only [ValueContext.plug, ValueContext.loans, LLBC.Value.loans] using ih
  | mutBorrow k C ih =>
      simp [ValueContext.plug, ValueContext.loans, LLBC.Value.loans, ih, or_assoc]
  | shrLoan k C ih =>
      simp [ValueContext.plug, ValueContext.loans, LLBC.Value.loans, ih, or_assoc]
  | cyclicMutBorrow k τ C ih | resLoan k τ C ih | cyclicResLoan k τ C ih =>
      simp [ValueContext.plug, ValueContext.loans, LLBC.Value.loans, ih, or_assoc]
  | tuple left C right ih =>
      simp [ValueContext.plug, ValueContext.loans, LLBC.Value.loans, values_loans_append,
        LLBC.Values.loans, ih, or_left_comm, or_comm]
  | adt T tag ts left C right ih =>
      simp [ValueContext.plug, ValueContext.loans, LLBC.Value.loans, values_loans_append,
        LLBC.Values.loans, ih, or_left_comm, or_comm]

structure EnvContext where
  before : List LLBC.EnvElem
  binder : LLBC.Binder
  value : ValueContext
  after : List LLBC.EnvElem

def EnvContext.plug (C : EnvContext) (v : LLBC.Value) : LLBC.Env :=
  ⟨C.before ++ .binding C.binder (C.value.plug v) :: C.after⟩

def EnvContext.path (C : EnvContext) : LLBC.Path :=
  ⟨C.before.length, C.value.path⟩

def EnvContext.loans (C : EnvContext) : List LoanId :=
  (LLBC.Env.mk C.before).loans ++ C.value.loans ++ (LLBC.Env.mk C.after).loans

theorem EnvContext.read (C : EnvContext) (v : LLBC.Value) :
    LLBC.EnvRead (C.plug v) C.path v := by
  refine .base ?_ (C.value.read v)
  simp [EnvContext.plug, EnvContext.path, LLBC.Env.lookup]

theorem EnvContext.write (C : EnvContext) (v v' : LLBC.Value) :
    LLBC.EnvWrite (C.plug v) C.path v' (C.plug v') := by
  refine .base ?_ (C.value.write v v') ?_
  · simp [EnvContext.plug, EnvContext.path, LLBC.Env.lookup]
  · simp [EnvContext.plug, EnvContext.path, LLBC.Env.update]

private theorem env_loans_append (xs ys : List LLBC.EnvElem) :
    (LLBC.Env.mk (xs ++ ys)).loans = (LLBC.Env.mk xs).loans ++ (LLBC.Env.mk ys).loans := by
  simp [LLBC.Env.loans, LLBC.Env.bindings, List.filterMap_append, List.flatMap_append]

private theorem env_loans_cons (b : LLBC.Binder) (v : LLBC.Value) (es : List LLBC.EnvElem) :
    (LLBC.Env.mk (.binding b v :: es)).loans = v.loans ++ (LLBC.Env.mk es).loans := rfl

theorem EnvContext.mem_loans (C : EnvContext) (v : LLBC.Value) (ℓ : LoanId) :
    ℓ ∈ (C.plug v).loans ↔ ℓ ∈ C.loans ∨ ℓ ∈ v.loans := by
  simp only [EnvContext.plug, EnvContext.loans, env_loans_append, env_loans_cons,
    List.mem_append, C.value.mem_loans]
  tauto

def EnvContext.Allowed (C : EnvContext) (Λ : Finset LoanId) : Prop :=
  ∀ ℓ ∈ C.loans, ℓ ∈ Λ

structure ValueChange (D : BC.DeclCtx) (Λ : Finset LoanId) (v v' : LLBC.Value) : Prop where
  layout : v.layout D = v'.layout D
  contextual : ∀ C : EnvContext, C.Allowed Λ → LLBC.Reorg D (C.plug v) (C.plug v')

theorem ValueChange.refl (D : BC.DeclCtx) (Λ : Finset LoanId) (v : LLBC.Value) :
    ValueChange D Λ v v :=
  ⟨rfl, fun _ _ => .refl rfl⟩

theorem ValueChange.trans {D : BC.DeclCtx} {Λ Λ' : Finset LoanId} {v v' v'' : LLBC.Value}
    (h : ValueChange D Λ v v') (h' : ValueChange D Λ' v' v'') (hle : Λ ⊆ Λ') :
    ValueChange D Λ v v'' := by
  refine ⟨h.layout.trans h'.layout, ?_⟩
  intro C hc
  exact (h.contextual C hc).trans (h'.contextual C (fun ℓ hℓ => hle (hc ℓ hℓ)))

theorem ValueChange.shrLoan_remove (D : BC.DeclCtx) (Λ : Finset LoanId)
    (ℓ : LoanId) (v : LLBC.Value) : ValueChange D Λ (.shrLoan ℓ v) v := by
  refine ⟨by simp [LLBC.Value.layout], ?_⟩
  intro C hc
  exact .shrLoan (C.read _) (C.write _ _)

theorem ValueChange.shrLoan_insert {D : BC.DeclCtx} {Λ : Finset LoanId}
    {ℓ : LoanId} {v : LLBC.Value} (hΛ : ℓ ∉ Λ) (hv : ℓ ∉ v.loans) :
    ValueChange D Λ v (.shrLoan ℓ v) := by
  refine ⟨by simp [LLBC.Value.layout], ?_⟩
  intro C hc
  have hf : (C.plug v).FreshLoan ℓ := by
    intro hmem
    rcases (C.mem_loans v ℓ).mp hmem with hC | hvalue
    · exact hΛ (hc ℓ hC)
    · exact hv hvalue
  exact .shrLoanFresh (C.read _) hf (C.write _ _)

def ValueContext.comp (C C' : ValueContext) : ValueContext :=
  match C with
  | .hole => C'
  | .box id_box C => .box id_box (C.comp C')
  | .mutBorrow ℓ C => .mutBorrow ℓ (C.comp C')
  | .shrLoan ℓ C => .shrLoan ℓ (C.comp C')
  | .cyclicMutBorrow ℓ τ C => .cyclicMutBorrow ℓ τ (C.comp C')
  | .resLoan ℓ τ C => .resLoan ℓ τ (C.comp C')
  | .cyclicResLoan ℓ τ C => .cyclicResLoan ℓ τ (C.comp C')
  | .tuple left C right => .tuple left (C.comp C') right
  | .adt T tag ts left C right => .adt T tag ts left (C.comp C') right

theorem ValueContext.plug_comp (C C' : ValueContext) (v : LLBC.Value) :
    (C.comp C').plug v = C.plug (C'.plug v) := by
  induction C with
  | hole => rfl
  | box id_box C ih => simp [ValueContext.comp, ValueContext.plug, ih]
  | mutBorrow ℓ C ih => simp [ValueContext.comp, ValueContext.plug, ih]
  | shrLoan ℓ C ih => simp [ValueContext.comp, ValueContext.plug, ih]
  | cyclicMutBorrow ℓ τ C ih => simp [ValueContext.comp, ValueContext.plug, ih]
  | resLoan ℓ τ C ih | cyclicResLoan ℓ τ C ih => simp [ValueContext.comp, ValueContext.plug, ih]
  | tuple left C right ih => simp [ValueContext.comp, ValueContext.plug, ih]
  | adt T tag ts left C right ih => simp [ValueContext.comp, ValueContext.plug, ih]

theorem ValueContext.mem_comp_loans (C C' : ValueContext) (ℓ : LoanId) :
    ℓ ∈ (C.comp C').loans ↔ ℓ ∈ C.loans ∨ ℓ ∈ C'.loans := by
  induction C with
  | hole => simp [ValueContext.comp, ValueContext.loans]
  | box id_box C ih => simpa only [ValueContext.comp, ValueContext.loans] using ih
  | mutBorrow k C ih => simp [ValueContext.comp, ValueContext.loans, ih, or_assoc]
  | shrLoan k C ih => simp [ValueContext.comp, ValueContext.loans, ih, or_assoc]
  | cyclicMutBorrow k τ C ih => simp [ValueContext.comp, ValueContext.loans, ih, or_assoc]
  | resLoan k τ C ih | cyclicResLoan k τ C ih =>
      simp [ValueContext.comp, ValueContext.loans, ih, or_assoc]
  | tuple left C right ih =>
      simp only [ValueContext.comp, ValueContext.loans, List.mem_append, ih]
      tauto
  | adt T tag ts left C right ih =>
      simp only [ValueContext.comp, ValueContext.loans, List.mem_append, ih]
      tauto

theorem ValueContext.layout_congr {D : BC.DeclCtx} {v v' : LLBC.Value}
    (h : v.layout D = v'.layout D) (C : ValueContext) :
    (C.plug v).layout D = (C.plug v').layout D := by
  induction C with
  | hole => exact h
  | box id_box C ih => simp [ValueContext.plug, LLBC.Value.layout, ih]
  | mutBorrow ℓ C ih => simp [ValueContext.plug, LLBC.Value.layout, ih]
  | shrLoan ℓ C ih => simpa only [ValueContext.plug, LLBC.Value.layout] using ih
  | cyclicMutBorrow ℓ τ C ih => simp [ValueContext.plug, LLBC.Value.layout]
  | resLoan ℓ τ C ih | cyclicResLoan ℓ τ C ih => simp [ValueContext.plug, LLBC.Value.layout]
  | tuple left C right ih => simp [ValueContext.plug, LLBC.Value.layout, List.mapM_append, ih]
  | adt T tag ts left C right ih => simp [ValueContext.plug, LLBC.Value.layout]

def EnvContext.descend (C : EnvContext) (V : ValueContext) : EnvContext :=
  { C with value := C.value.comp V }

theorem EnvContext.plug_descend (C : EnvContext) (V : ValueContext) (v : LLBC.Value) :
    (C.descend V).plug v = C.plug (V.plug v) := by
  simp [EnvContext.descend, EnvContext.plug, ValueContext.plug_comp]

theorem EnvContext.mem_descend_loans (C : EnvContext) (V : ValueContext) (ℓ : LoanId) :
    ℓ ∈ (C.descend V).loans ↔ ℓ ∈ C.loans ∨ ℓ ∈ V.loans := by
  simp only [EnvContext.descend, EnvContext.loans, List.mem_append, ValueContext.mem_comp_loans]
  tauto

theorem ValueChange.under {D : BC.DeclCtx} {Λ Λ' : Finset LoanId} {v v' : LLBC.Value}
    (h : ValueChange D Λ' v v') (C : ValueContext)
    (hΛ : Λ ∪ C.loans.toFinset ⊆ Λ') : ValueChange D Λ (C.plug v) (C.plug v') := by
  refine ⟨C.layout_congr h.layout, ?_⟩
  intro E he
  have hallowed : (E.descend C).Allowed Λ' := by
    intro ℓ hℓ
    rcases (E.mem_descend_loans C ℓ).mp hℓ with hE | hC
    · exact hΛ (Finset.mem_union_left _ (he ℓ hE))
    · exact hΛ (Finset.mem_union_right _ (List.mem_toFinset.mpr hC))
  simpa only [EnvContext.plug_descend] using h.contextual (E.descend C) hallowed

theorem ValueChange.restrict {D : BC.DeclCtx} {Λ Λ' : Finset LoanId} {v v' : LLBC.Value}
    (h : ValueChange D Λ' v v') (hle : Λ ⊆ Λ') : ValueChange D Λ v v' :=
  ⟨h.layout, fun C hc => h.contextual C (fun ℓ hℓ => hle (hc ℓ hℓ))⟩

theorem ValueChange.box {D : BC.DeclCtx} {Λ : Finset LoanId} {v v' : LLBC.Value}
    {id_box : LLBC.BoxId} (h : ValueChange D Λ v v') :
    ValueChange D Λ (.box id_box v) (.box id_box v') :=
  h.under (.box id_box .hole) (by simp [ValueContext.loans])

theorem ValueChange.mutBorrow {D : BC.DeclCtx} {Λ : Finset LoanId} {ℓ : LoanId}
    {v v' : LLBC.Value} (h : ValueChange D (insert ℓ Λ) v v') :
    ValueChange D Λ (.mutBorrow ℓ v) (.mutBorrow ℓ v') :=
  h.under (.mutBorrow ℓ .hole) (by simp [ValueContext.loans])

theorem ValueChange.shrLoan {D : BC.DeclCtx} {Λ : Finset LoanId} {ℓ : LoanId}
    {v v' : LLBC.Value} (h : ValueChange D (insert ℓ Λ) v v') :
    ValueChange D Λ (.shrLoan ℓ v) (.shrLoan ℓ v') :=
  h.under (.shrLoan ℓ .hole) (by simp [ValueContext.loans])

private theorem list_split_get {α : Type} {xs : List α} {i : Nat} {x : α}
    (h : xs[i]? = some x) : xs = xs.take i ++ x :: xs.drop (i + 1) := by
  induction xs generalizing i with
  | nil => simp at h
  | cons y ys ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at h
          subst x
          rfl
      | succ i =>
          simp only [List.getElem?_cons_succ] at h
          simpa using congrArg (List.cons y) (ih h)

theorem ValueContext.of_read {v w : LLBC.Value} {P : LLBC.PathElems}
    (h : LLBC.Read v P w) : ∃ C : ValueContext, C.plug w = v ∧ C.path = P := by
  induction h with
  | base hp hv => subst hp; subst hv; exact ⟨.hole, rfl, rfl⟩
  | derefBox hv hp h ih =>
      subst hv; subst hp
      obtain ⟨C, hc, hpath⟩ := ih
      refine ⟨.box _ C, congrArg (LLBC.Value.box _) hc, ?_⟩
      simpa only [ValueContext.path] using congrArg (List.cons LLBC.PathElem.deref) hpath
  | mutBorrow hv hp h ih =>
      subst hv; subst hp
      obtain ⟨C, hc, hpath⟩ := ih
      refine ⟨.mutBorrow _ C, congrArg (LLBC.Value.mutBorrow _) hc, ?_⟩
      simpa only [ValueContext.path] using congrArg (List.cons LLBC.PathElem.deref) hpath
  | shrLoan hv hp h ih =>
      subst hv; subst hp
      obtain ⟨C, hc, hpath⟩ := ih
      refine ⟨.shrLoan _ C, congrArg (LLBC.Value.shrLoan _) hc, ?_⟩
      simpa only [ValueContext.path] using congrArg (List.cons LLBC.PathElem.loan) hpath
  | cyclicMutBorrow hv hp h ih =>
      subst hv; subst hp
      obtain ⟨C, hc, hpath⟩ := ih
      refine ⟨.cyclicMutBorrow _ _ C, congrArg (LLBC.Value.cyclicMutBorrow _ _) hc, ?_⟩
      simpa only [ValueContext.path] using congrArg (List.cons LLBC.PathElem.cycle) hpath
  | resLoan hv hp h ih =>
      subst hv; subst hp
      obtain ⟨C, hc, hpath⟩ := ih
      refine ⟨.resLoan _ _ C, congrArg (fun u => LLBC.Value.resLoan _ u _) hc, ?_⟩
      simpa only [ValueContext.path] using congrArg (List.cons LLBC.PathElem.loan) hpath
  | cyclicResLoan hv hp h ih =>
      subst hv; subst hp
      obtain ⟨C, hc, hpath⟩ := ih
      refine ⟨.cyclicResLoan _ _ C, congrArg (LLBC.Value.cyclicResLoan _ _) hc, ?_⟩
      simpa only [ValueContext.path] using congrArg (List.cons LLBC.PathElem.loan) hpath
  | @fieldTuple v w vi vs i P Q hv hg hp hr ih =>
      subst hv; subst hp
      obtain ⟨C, hc, hpath⟩ := ih
      have hi := (List.getElem?_eq_some_iff.mp hg).1
      refine ⟨.tuple (vs.take i) C (vs.drop (i + 1)), ?_, ?_⟩
      · simpa only [ValueContext.plug, hc] using congrArg LLBC.Value.tuple (list_split_get hg).symm
      · simp [ValueContext.path, hpath, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]
  | @fieldAdt v w vi T tag ts vs i P Q hv hg hp hr ih =>
      subst hv; subst hp
      obtain ⟨C, hc, hpath⟩ := ih
      have hi := (List.getElem?_eq_some_iff.mp hg).1
      refine ⟨.adt T tag ts (vs.take i) C (vs.drop (i + 1)), ?_, ?_⟩
      · simpa only [ValueContext.plug, hc] using congrArg (LLBC.Value.adt T tag ts) (list_split_get hg).symm
      · simp [ValueContext.path, hpath, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]

theorem EnvContext.of_read {Ω : LLBC.Env} {π : LLBC.Path} {v : LLBC.Value}
    (h : LLBC.EnvRead Ω π v) : ∃ C : EnvContext, C.plug v = Ω ∧ C.path = π := by
  cases h with
  | @base root hl hr =>
      obtain ⟨V, hv, hpath⟩ := ValueContext.of_read hr
      cases hg : Ω.elems[π.pos]? with
      | none => simp [LLBC.Env.lookup, hg] at hl
      | some e =>
          cases e with
          | frame => simp [LLBC.Env.lookup, hg] at hl
          | binding b w =>
              simp only [LLBC.Env.lookup, hg, Option.bind_some, Option.some.injEq] at hl
              subst w
              have hi := (List.getElem?_eq_some_iff.mp hg).1
              refine ⟨⟨Ω.elems.take π.pos, b, V, Ω.elems.drop (π.pos + 1)⟩, ?_, ?_⟩
              · apply congrArg LLBC.Env.mk
                simpa only [EnvContext.plug, hv] using (list_split_get hg).symm
              · simp [EnvContext.path, hpath, List.length_take, Nat.min_eq_left (Nat.le_of_lt hi)]

def targetUpdate (v : LLBC.Value) (P : LLBC.PathElems) (new : LLBC.Value) : Option LLBC.Value :=
  match P with
  | [] => some new
  | e :: Q =>
      match v, e with
      | .box id_box u, .deref => (targetUpdate u Q new).map (LLBC.Value.box id_box)
      | .mutBorrow ℓ u, .deref => (targetUpdate u Q new).map (LLBC.Value.mutBorrow ℓ)
      | .shrLoan ℓ u, .loan => (targetUpdate u Q new).map (LLBC.Value.shrLoan ℓ)
      | .cyclicMutBorrow ℓ τ u, .cycle => (targetUpdate u Q new).map (LLBC.Value.cyclicMutBorrow ℓ τ)
      | .resLoan ℓ u τ, .loan => (targetUpdate u Q new).map (fun u' => .resLoan ℓ u' τ)
      | .cyclicResLoan ℓ τ u, .loan => (targetUpdate u Q new).map (LLBC.Value.cyclicResLoan ℓ τ)
      | .tuple vs, .field i => do
          let u ← vs[i]?
          let u' ← targetUpdate u Q new
          return .tuple (vs.set i u')
      | .adt T tag ts vs, .field i => do
          let u ← vs[i]?
          let u' ← targetUpdate u Q new
          return .adt T tag ts (vs.set i u')
      | _, _ => none
termination_by P.length

theorem target_write_computed {v new out : LLBC.Value} {P : LLBC.PathElems}
    (h : LLBC.Write v P new out) : targetUpdate v P new = some out := by
  induction h with
  | base hp hout => subst hp; subst hout; simp [targetUpdate]
  | derefBox hv hp hout h ih => subst hv; subst hp; subst hout; simp [targetUpdate, ih]
  | mutBorrow hv hp hout h ih => subst hv; subst hp; subst hout; simp [targetUpdate, ih]
  | shrLoan hv hp hout h ih => subst hv; subst hp; subst hout; simp [targetUpdate, ih]
  | cyclicMutBorrow hv hp hout h ih => subst hv; subst hp; subst hout; simp [targetUpdate, ih]
  | resLoan hv hp hout h ih | cyclicResLoan hv hp hout h ih =>
      subst hv; subst hp; subst hout; simp [targetUpdate, ih]
  | fieldTuple hv hg hp hout h ih => subst hv; subst hp; subst hout; simp [targetUpdate, hg, ih]
  | fieldAdt hv hg hp hout h ih => subst hv; subst hp; subst hout; simp [targetUpdate, hg, ih]

theorem target_write_det {v new out out' : LLBC.Value} {P : LLBC.PathElems}
    (h : LLBC.Write v P new out) (h' : LLBC.Write v P new out') : out = out' :=
  Option.some.inj ((target_write_computed h).symm.trans (target_write_computed h'))

theorem target_env_write_det {Ω Ω' Ω'' : LLBC.Env} {π : LLBC.Path} {new : LLBC.Value}
    (h : LLBC.EnvWrite Ω π new Ω') (h' : LLBC.EnvWrite Ω π new Ω'') : Ω' = Ω'' := by
  cases h with
  | @base v out hl hw he =>
      cases h' with
      | @base v' out' hl' hw' he' =>
          have hv := Option.some.inj (hl'.symm.trans hl)
          subst v'
          have ho := target_write_det hw hw'
          subst out'
          exact he.trans he'.symm

inductive Container where
  | tuple
  | adt (T : String) (tag : Nat) (ts : List BC.Ty)

def Container.build (K : Container) (vs : List LLBC.Value) : LLBC.Value :=
  match K with
  | .tuple => .tuple vs
  | .adt T tag ts => .adt T tag ts vs

def Container.field (K : Container) (left right : List LLBC.Value) : ValueContext :=
  match K with
  | .tuple => .tuple left .hole right
  | .adt T tag ts => .adt T tag ts left .hole right

theorem Container.field_plug (K : Container) (left right : List LLBC.Value) (v : LLBC.Value) :
    (K.field left right).plug v = K.build (left ++ v :: right) := by
  cases K with
  | tuple => rfl
  | adt T tag ts => rfl

theorem Container.field_loans (K : Container) (left right : List LLBC.Value) :
    (K.field left right).loans = LLBC.Values.loans left ++ LLBC.Values.loans right := by
  cases K with
  | tuple => simp [Container.field, ValueContext.loans]
  | adt T tag ts => simp [Container.field, ValueContext.loans]

def fieldBudget (Λ : Finset LoanId) (vs vs' : List Value) (i : Nat) : Finset LoanId :=
  (Λ ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
    (Value.tuple (vs'.take i)).loanSet

private theorem source_values_loans_append (xs ys : List Value) :
    Values.loans (xs ++ ys) = Values.loans xs ++ Values.loans ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Values.loans, ih]

theorem field_allowed {D : BC.DeclCtx} {Δ : TyVarCtx} {Λ : Finset LoanId}
    {vs vs' : List Value} {ws ws' : List LLBC.Value}
    (K : Container) (hr : List.Forall₂ (ToLLBC D Δ) vs ws)
    (hr' : List.Forall₂ (ToLLBC D Δ) vs' ws') (i : Nat) :
    Λ ∪ (K.field (ws'.take i) (ws.drop (i + 1))).loans.toFinset ⊆ fieldBudget Λ vs vs' i := by
  have hleft := ToLLBC.list_loans_eq (List.forall₂_take i hr')
  have hright := ToLLBC.list_loans_eq (List.forall₂_drop (i + 1) hr)
  intro ℓ hℓ
  rcases Finset.mem_union.mp hℓ with hΛ | hC
  · exact Finset.mem_union_left _ (Finset.mem_union_left _ hΛ)
  · have hmem := List.mem_toFinset.mp hC
    rw [Container.field_loans, List.mem_append] at hmem
    rcases hmem with hl | hr
    · apply Finset.mem_union_right
      simpa only [Value.loanSet, Value.loans, List.mem_toFinset, hleft] using hl
    · apply Finset.mem_union_left
      apply Finset.mem_union_right
      simp only [Value.loanSet, Value.loans, List.mem_toFinset, source_values_loans_append, List.mem_append]
      exact Or.inr (hright ▸ hr)

theorem fields_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Λ : Finset LoanId}
    {vs vs' : List Value} {ws : List LLBC.Value} (K : Container)
    (hlen : vs.length = vs'.length) (hr : List.Forall₂ (ToLLBC D Δ) vs ws)
    (hm : ∀ v ∈ vs, v.MemoryWf D Δ)
    (hf : ∀ i (hi : i < vs.length) {w : LLBC.Value},
      vs[i].MemoryWf D Δ → ToLLBC D Δ vs[i] w →
      ∃ w', ToLLBC D Δ vs'[i] w' ∧ ValueChange D (fieldBudget Λ vs vs' i) w w' ∧ vs'[i].MemoryWf D Δ) :
    ∃ ws', List.Forall₂ (ToLLBC D Δ) vs' ws' ∧
      ValueChange D Λ (K.build ws) (K.build ws') ∧ ∀ v ∈ vs', v.MemoryWf D Δ := by
  classical
  have hws := hr.length_eq
  have hall : ∀ i : Fin vs.length, ∃ w',
      ToLLBC D Δ vs'[i.val] w' ∧
      ValueChange D (fieldBudget Λ vs vs' i.val) ws[i.val] w' ∧ vs'[i.val].MemoryWf D Δ := by
    intro i
    simpa only [List.get_eq_getElem] using
      hf i.val i.isLt (hm _ (List.getElem_mem i.isLt)) (hr.get i.isLt (by omega))
  choose next hnext using hall
  let ws' := List.ofFn next
  have hwlen : ws'.length = vs.length := by simp [ws']
  have hproperties : ∀ i (hi : i < vs.length),
      ToLLBC D Δ vs'[i] ws'[i] ∧
      ValueChange D (fieldBudget Λ vs vs' i) ws[i] ws'[i] ∧ vs'[i].MemoryWf D Δ := by
    intro i hi
    simpa only [ws', List.getElem_ofFn] using hnext ⟨i, hi⟩
  have hrel : List.Forall₂ (ToLLBC D Δ) vs' ws' := by
    apply List.forall₂_of_length_eq_of_get (hlen.symm.trans hwlen.symm)
    intro i hi hi'
    simpa only [List.get_eq_getElem] using (hproperties i (by omega)).1
  have hrun : ∀ i (hi : i ≤ vs.length),
      ValueChange D Λ (K.build ws) (K.build (ws'.take i ++ ws.drop i)) := by
    intro i
    induction i with
    | zero =>
        intro hi
        simpa only [List.take_zero, List.drop_zero, List.nil_append] using ValueChange.refl D Λ (K.build ws)
    | succ i ih =>
        intro hi
        have hiv : i < vs.length := by omega
        have hprev := ih (by omega)
        have hone := (hproperties i hiv).2.1.under
          (K.field (ws'.take i) (ws.drop (i + 1))) (field_allowed K hr hrel i)
        have hdrop : ws.drop i = ws[i] :: ws.drop (i + 1) :=
          List.drop_eq_getElem_cons (by omega)
        have htake : ws'.take (i + 1) = ws'.take i ++ [ws'[i]] := by
          rw [List.take_add_one, List.getElem?_eq_getElem (by omega)]
          rfl
        rw [hdrop] at hprev
        rw [Container.field_plug, Container.field_plug] at hone
        have htotal := hprev.trans hone (by intro ℓ hℓ; exact hℓ)
        simpa only [htake, List.append_assoc, List.cons_append, List.nil_append] using htotal
  have hlast := hrun vs.length le_rfl
  have ht : ws'.take vs.length = ws' := by rw [← hwlen, List.take_length]
  have hd : ws.drop vs.length = [] := by rw [hws, List.drop_length]
  refine ⟨ws', hrel, ?_, ?_⟩
  · simpa only [ht, hd, List.append_nil] using hlast
  · intro v hv
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv
    exact (hproperties i (by omega)).2.2

private theorem header_annotations {D : BC.DeclCtx} {Δ : TyVarCtx}
    {T : String} {αs : List (Option BC.LftVar)} {ts ts' ts_l : List BC.Ty}
    (hD : D.WellFormed) (hw : (BC.Ty.adt T αs ts).WellFormedL D Δ.toBC)
    (hargs : List.Forall₂ (BC.Compat D) ts ts')
    (hr : List.Forall₂ (fun τ τ_l => BC.Compat D (τ.subst Δ.layoutSubst) τ_l) ts ts_l)
    (hΔc : Δ.TypesClosed := by types_closed) :
    List.Forall₂ (fun τ τ_l => BC.Compat D (τ.subst Δ.layoutSubst) τ_l) ts' ts_l := by
  apply List.forall₂_of_length_eq_of_get (hargs.length_eq.symm.trans hr.length_eq)
  intro i hi' hil
  have hi : i < ts.length := by simpa only [hargs.length_eq] using hi'
  have hwarg := (BC.Ty.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem hi)
  exact (Call.compat_layout (Δ := Δ) hD hwarg.arityOk (hargs.get hi hi')).symm.trans
    (hr.get hi hil)

private theorem fold_loans_contains (vs : List Value) (Λ : Finset LoanId) :
    Λ ⊆ vs.foldl (fun loans v => loans ∪ v.loanSet) Λ := by
  induction vs generalizing Λ with
  | nil => exact fun _ h => h
  | cons v vs ih =>
      exact Finset.Subset.trans Finset.subset_union_left (ih (Λ ∪ v.loanSet))

theorem chain_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Λ : Finset LoanId}
    {n : Nat} {vs : List Value} {w : LLBC.Value} {budgets : Nat → Finset LoanId}
    (hlen : vs.length = n + 1) (hb : ∀ i, i < n → Λ ⊆ budgets i)
    (hs : ∀ i (hi : i < n) {wi : LLBC.Value},
      vs[i].MemoryWf D Δ → ToLLBC D Δ vs[i] wi →
      ∃ wi', ToLLBC D Δ vs[i + 1] wi' ∧ ValueChange D (budgets i) wi wi' ∧ vs[i + 1].MemoryWf D Δ)
    (hm : vs[0].MemoryWf D Δ) (hr : ToLLBC D Δ vs[0] w) :
    ∃ w', ToLLBC D Δ vs[n] w' ∧ ValueChange D Λ w w' ∧ vs[n].MemoryWf D Δ := by
  have loop : ∀ i (hi : i ≤ n),
      ∃ wi, ToLLBC D Δ vs[i] wi ∧ ValueChange D Λ w wi ∧ vs[i].MemoryWf D Δ := by
    intro i
    induction i with
    | zero => intro hi; exact ⟨w, hr, ValueChange.refl D Λ w, hm⟩
    | succ i ih =>
        intro hi
        have hin : i < n := by omega
        obtain ⟨wi, hr, hc, hm⟩ := ih (by omega)
        obtain ⟨wi', hr', hc', hm'⟩ := hs i hin hm hr
        exact ⟨wi', hr', hc.trans hc' (hb i hin), hm'⟩
  exact loop n le_rfl

private theorem compatType_bc {D : BC.DeclCtx} {v : Value} {τ : BC.Ty}
    (h : CompatType D v τ) : BC.Compat D v.toBC τ := h

private theorem chain_weak {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {vs : List Value} {Λ : Nat → Finset LoanId}
    (hD : D.WellFormed) (hn : 0 < vs.length) (h₀ : vs[0].WeakWellFormed D Δ)
    (hs : ∀ i (hi : i + 1 < vs.length), Subtype D Δ Γ Α (Λ i) vs[i] vs[i + 1]) :
    ∀ i (hi : i < vs.length), vs[i].WeakWellFormed D Δ := by
  intro i
  induction i with
  | zero => intro hi; exact h₀
  | succ i ih =>
      intro hi
      exact ((hs i hi).weak_compat hD (ih (by omega))).1

def SubtypeResult (D : BC.DeclCtx) (Δ : TyVarCtx) (Λ : Finset LoanId)
    (v' : Value) (w : LLBC.Value) : Prop :=
  ∃ w', ToLLBC D Δ v' w' ∧ ValueChange D Λ w w' ∧ v'.MemoryWf D Δ

private theorem subtype_result {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} {w w' : LLBC.Value}
    (hs : Subtype D Δ Γ Α Λ v v') (hD : D.WellFormed) (hw : v.WeakWellFormed D Δ)
    (hm : v.MemoryWf D Δ) (hr : ToLLBC D Δ v w) (hr' : ToLLBC D Δ v' w')
    (hc : ValueChange D Λ w w')
    (hchildren : ∀ {e u}, v'.childAt e = some u → u.MemoryWf D Δ)
    (hfnCtx : ∀ {f τs τ_fn τ_fn_0}, v' = .fnPtr f τs τ_fn τ_fn_0 → ∃ Γ, TyVarCtx.WellFormed D Δ Γ := by
      intro _ _ _ _ h; cases h)
    (hΔc : Δ.TypesClosed := by types_closed) :
    SubtypeResult D Δ Λ v' w := by
  have hw' := (hs.weak_compat hD hw).1
  refine ⟨w', hr', hc, ?_⟩
  apply Value.MemoryWf.of_subtype_layout hD ?_ hs hm hr hr' hc.layout
    hw'.toBCWF hw'.annotationsWf (hw'.ctorWf hD) ?_ hchildren hw ?_ ?_
  · intro T tag cons αs ts vs ηs ζ φ he
    subst v'
    exact (OperandPreservation.Declared.of_weak hw').1 (.base rfl rfl)
  · intro ℓ α₀ τ₀ α τ he
    subst v'
    exact ⟨hw'.2.1, hw'.1⟩
  · intros; rename_i he
    subst v'
    exact hw'.2.1.trans hw'.2.2.1
  · intro f τs τ_fn τ_fn_0 he
    have hΓ := hfnCtx he
    subst v'
    exact ⟨hw', hΓ⟩

private theorem subtype_value_deadMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} (Α : BC.LftSet) {Λ : Finset LoanId} (hD : D.WellFormed)
    (hΔc : Δ.TypesClosed)
    {α β : Option Lifetime} {τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c : BC.Ty} {ov : Option Value}
    (hα : BC.LftGe Γ α β) (hp : BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p)
    (hc : BC.Subtype D Δ.toBC Γ ∅ τ_c τ'_c)
    (hm : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov).MemoryWf D Δ) {w : LLBC.Value}
    (hr : ToLLBC D Δ (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov) w)
    (hweak : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov).WeakWellFormed D Δ) :
    SubtypeResult D Δ Λ (.deadMutBorrow β τ_p_0 τ'_p τ_c_0 τ'_c ov) w := by
  have hparent : Subtype D Δ Γ Α Λ (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c ov)
      (.deadMutBorrow β τ_p_0 τ'_p τ_c_0 τ'_c ov) := .deadMutBorrow rfl rfl hα hp hc
  have hb : BC.Subtype D Δ.toBC Γ ∅ (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) :=
    .mutBorrow rfl rfl hα hp (hc.mono_alpha (Finset.empty_subset _))
  have hw₀ : (BC.Ty.mutBorrow α τ_p τ_c).WellFormed D Δ.toBC := by
    simpa only [Value.toBC] using hm.root.layout.bcWf
  have hw₁ := hb.wf_fwd hD hw₀
  have hparts := BC.Ty.WellFormed.mutBorrow_iff.mp hw₁
  have hσ := Call.compat_layout (Δ := Δ) hD hw₀.toL.arityOk
    (hb.toCompatRec hD hw₀.toL)
  have hr' : ToLLBC D Δ (.deadMutBorrow β τ_p_0 τ'_p τ_c_0 τ'_c ov) w := by
    cases ov with
    | none =>
        rw [ToLLBC.cases_iff] at hr
        obtain ⟨τ_w, rfl, hAnn⟩ := hr
        exact .deadMutBorrowNone rfl (hσ.symm.trans hAnn) rfl
    | some vi =>
        rw [ToLLBC.cases_iff] at hr
        exact .deadMutBorrowSome rfl hr
  have ha := hm.root.annotations
  simp only [Value.AnnotationsWf] at ha
  refine ⟨w, hr', ValueChange.refl D Λ w, ?_⟩
  apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he) hparent hm hr hr' rfl
  · simpa only [Value.toBC] using hw₁
  · simp only [Value.AnnotationsWf]
    exact ⟨hparts.2.1, hparts.2.2.1, ha.2.2⟩
  · intro T tag cons αs ts vs ηs ζ φ he
    cases he
  · intro k α₀ τ₀ α τ he
    cases he
  · intro e u hg
    cases ov with
    | none => simp [Value.childAt] at hg
    | some vi =>
        have he : u = vi := by unfold Value.childAt at hg; grind
        subst u
        exact hm.read (.deadMutBorrow rfl rfl (.base rfl rfl))

private theorem subtype_value_deadMutBorrowValue {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} (Α : BC.LftSet) {Λ : Finset LoanId} (hD : D.WellFormed)
    (hΔc : Δ.TypesClosed)
    {vi vi' : Value} {α β : Option Lifetime} {τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c : BC.Ty}
    (hα : BC.LftGe Γ α β) (hp : BC.Subtype D Δ.toBC Γ ∅ τ'_p τ_p)
    (hc : BC.Subtype D Δ.toBC Γ ∅ τ_c τ'_c) (hsub : Subtype D Δ Γ Α Λ vi vi')
    (hforget : Forgettable D Δ Γ Α false vi') (htype : CompatType D vi' (.mutBorrow β τ'_p τ'_c))
    (ih : vi.MemoryWf D Δ → ∀ {w : LLBC.Value}, ToLLBC D Δ vi w →
      vi.WeakWellFormed D Δ → SubtypeResult D Δ Λ vi' w)
    (hm : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some vi)).MemoryWf D Δ) {w : LLBC.Value}
    (hr : ToLLBC D Δ (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some vi)) w)
    (hweak : (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some vi)).WeakWellFormed D Δ) :
    SubtypeResult D Δ Λ (.deadMutBorrow β τ_p_0 τ'_p τ_c_0 τ'_c (some vi')) w := by
  have hparent : Subtype D Δ Γ Α Λ (.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c (some vi))
      (.deadMutBorrow β τ_p_0 τ'_p τ_c_0 τ'_c (some vi')) :=
    .deadMutBorrowValue rfl rfl hα hp hc hsub hforget htype
  have hb : BC.Subtype D Δ.toBC Γ ∅ (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) :=
    .mutBorrow rfl rfl hα hp (hc.mono_alpha (Finset.empty_subset _))
  have hw₀ : (BC.Ty.mutBorrow α τ_p τ_c).WellFormed D Δ.toBC := by
    simpa only [Value.toBC] using hm.root.layout.bcWf
  have hw₁ := hb.wf_fwd hD hw₀
  have hparts := BC.Ty.WellFormed.mutBorrow_iff.mp hw₁
  have hi := hm.read (.deadMutBorrow rfl rfl (.base rfl rfl))
  rw [ToLLBC.cases_iff] at hr
  obtain ⟨w', hr', hcg, hm'⟩ := ih hi hr hweak.2.2.2.2.2.2.2.2
  have hrel : ToLLBC D Δ (.deadMutBorrow β τ_p_0 τ'_p τ_c_0 τ'_c (some vi')) w' :=
    .deadMutBorrowSome rfl hr'
  refine ⟨w', hrel, hcg, ?_⟩
  apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he)
    hparent hm (.deadMutBorrowSome rfl hr) hrel hcg.layout
  · simpa only [Value.toBC] using hw₁
  · simp only [Value.AnnotationsWf]
    exact ⟨hparts.2.1, hparts.2.2.1, fun u he => Option.some.inj he ▸ hm'.root.annotations⟩
  · intro T tag cons αs ts vs ηs ζ φ he
    cases he
  · intro k α₀ τ₀ α τ he
    cases he
  · intro e u hg
    have he : u = vi' := by unfold Value.childAt at hg; grind
    subst u
    exact hm'

private theorem subtype_value_deadShrBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} (Α : BC.LftSet) {Λ : Finset LoanId} (hD : D.WellFormed)
    (hΔc : Δ.TypesClosed)
    {α β : Option Lifetime} {τ₀ τ τ' : BC.Ty} {ov : Option Value}
    (hα : BC.LftGe Γ α β) (hs : BC.SharedSubtype D Δ.toBC Γ τ τ')
    (hm : (Value.deadShrBorrow α τ₀ τ ov).MemoryWf D Δ) {w : LLBC.Value}
    (hr : ToLLBC D Δ (.deadShrBorrow α τ₀ τ ov) w)
    (hweak : (Value.deadShrBorrow α τ₀ τ ov).WeakWellFormed D Δ) :
    SubtypeResult D Δ Λ (.deadShrBorrow β τ₀ τ' ov) w := by
  have hparent : Subtype D Δ Γ Α Λ (.deadShrBorrow α τ₀ τ ov) (.deadShrBorrow β τ₀ τ' ov) :=
    .deadShrBorrow rfl rfl hα hs
  have ha := hm.root.annotations
  simp only [Value.AnnotationsWf] at ha
  have hc := hs.toCompatRec hD ha.1.toL
  have hw' := hs.wf_fwd hD ha.1
  have hσ := Call.compat_layout (Δ := Δ) hD ha.1.toL.arityOk hc
  have hfull : BC.Compat D ((BC.Ty.shrBorrow α τ).subst Δ.layoutSubst)
      ((BC.Ty.shrBorrow β τ').subst Δ.layoutSubst) := by
    simp only [BC.Ty.subst, layout_rename]
    exact .shrBorrow rfl rfl hσ
  have hr' : ToLLBC D Δ (.deadShrBorrow β τ₀ τ' ov) w := by
    cases ov with
    | none =>
        rw [ToLLBC.cases_iff] at hr
        obtain ⟨τ_w, rfl, hAnn⟩ := hr
        exact .deadShrBorrowNone rfl (hfull.symm.trans hAnn) rfl
    | some vi =>
        rw [ToLLBC.cases_iff] at hr
        exact .deadShrBorrowSome rfl hr
  refine ⟨w, hr', ValueChange.refl D Λ w, ?_⟩
  apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he) hparent hm hr hr' rfl
  · simp only [Value.toBC]
    exact BC.Ty.WellFormed.shrBorrow_iff.mpr ⟨hw', BC.LftVar.closedIn_bind_free _ _⟩
  · simp only [Value.AnnotationsWf]
    exact ⟨hw', ha.2⟩
  · intro T tag cons αs ts vs ηs ζ φ he
    cases he
  · intro k α₀ τ₀ α τ he
    cases he
  · intro e u hg
    cases ov with
    | none => simp [Value.childAt] at hg
    | some vi =>
        have he : u = vi := by unfold Value.childAt at hg; grind
        subst u
        exact hm.read (.deadShrBorrow rfl rfl (.base rfl rfl))

private theorem subtype_value_deadShrBorrowValue {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} (Α : BC.LftSet) {Λ : Finset LoanId} (hD : D.WellFormed)
    (hΔc : Δ.TypesClosed)
    {vi vi' : Value} {α β : Option Lifetime} {τ₀ τ τ' : BC.Ty}
    (hα : BC.LftGe Γ α β) (hs : BC.SharedSubtype D Δ.toBC Γ τ τ')
    (hsub : Subtype D Δ Γ Α Λ vi vi') (hforget : Forgettable D Δ Γ Α false vi')
    (htype : CompatType D vi' (.shrBorrow β τ'))
    (ih : vi.MemoryWf D Δ → ∀ {w : LLBC.Value}, ToLLBC D Δ vi w →
      vi.WeakWellFormed D Δ → SubtypeResult D Δ Λ vi' w)
    (hm : (Value.deadShrBorrow α τ₀ τ (some vi)).MemoryWf D Δ) {w : LLBC.Value}
    (hr : ToLLBC D Δ (.deadShrBorrow α τ₀ τ (some vi)) w)
    (hweak : (Value.deadShrBorrow α τ₀ τ (some vi)).WeakWellFormed D Δ) :
    SubtypeResult D Δ Λ (.deadShrBorrow β τ₀ τ' (some vi')) w := by
  have hparent : Subtype D Δ Γ Α Λ (.deadShrBorrow α τ₀ τ (some vi))
      (.deadShrBorrow β τ₀ τ' (some vi')) :=
    .deadShrBorrowValue rfl rfl hα hs hsub hforget htype
  have ha := hm.root.annotations
  simp only [Value.AnnotationsWf] at ha
  have hw' := hs.wf_fwd hD ha.1
  have hi := hm.read (.deadShrBorrow rfl rfl (.base rfl rfl))
  rw [ToLLBC.cases_iff] at hr
  obtain ⟨w', hr', hcg, hm'⟩ := ih hi hr hweak.2.2.2.2
  have hrel : ToLLBC D Δ (.deadShrBorrow β τ₀ τ' (some vi')) w' := .deadShrBorrowSome rfl hr'
  refine ⟨w', hrel, hcg, ?_⟩
  apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he)
    hparent hm (.deadShrBorrowSome rfl hr) hrel hcg.layout
  · simp only [Value.toBC]
    exact BC.Ty.WellFormed.shrBorrow_iff.mpr ⟨hw', BC.LftVar.closedIn_bind_free _ _⟩
  · simp only [Value.AnnotationsWf]
    exact ⟨hw', fun u he => Option.some.inj he ▸ hm'.root.annotations⟩
  · intro T tag cons αs ts vs ηs ζ φ he
    cases he
  · intro k α₀ τ₀ α τ he
    cases he
  · intro e u hg
    have he : u = vi' := by unfold Value.childAt at hg; grind
    subst u
    exact hm'

private theorem subtype_value_mutBorrowDeadRight {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} (Α : BC.LftSet) {Λ : Finset LoanId} (hD : D.WellFormed)
    (hΔc : Δ.TypesClosed)
    {v vi' : Value} {α : Option Lifetime} {τ_p τ_c : BC.Ty}
    (hdead : BC.LftDead Γ α) (hsub : Subtype D Δ Γ Α Λ v vi')
    (hforget : Forgettable D Δ Γ Α false vi') (hpc : BC.Compat D τ_p τ_c)
    (htype : CompatType D vi' (.mutBorrow α τ_p τ_c))
    (ih : v.MemoryWf D Δ → ∀ {w : LLBC.Value}, ToLLBC D Δ v w →
      v.WeakWellFormed D Δ → SubtypeResult D Δ Λ vi' w)
    (hm : v.MemoryWf D Δ) {w : LLBC.Value} (hr : ToLLBC D Δ v w)
    (hweak : v.WeakWellFormed D Δ) :
    SubtypeResult D Δ Λ (.deadMutBorrow α τ_p τ_p τ_c τ_c (some vi')) w := by
  have hparent : Subtype D Δ Γ Α Λ v (.deadMutBorrow α τ_p τ_p τ_c τ_c (some vi')) :=
    .mutBorrowDeadRight rfl hdead hsub hforget hpc htype
  obtain ⟨w', hr', hcg, hm'⟩ := ih hm hr hweak
  have hfull := BC.Compat.wf_fwd htype hD hm'.root.layout.bcWf
  have hparts := BC.Ty.WellFormed.mutBorrow_iff.mp hfull
  have hrel : ToLLBC D Δ (.deadMutBorrow α τ_p τ_p τ_c τ_c (some vi')) w' :=
    .deadMutBorrowSome rfl hr'
  refine ⟨w', hrel, hcg, ?_⟩
  apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he)
    hparent hm hr hrel hcg.layout
  · simpa only [Value.toBC] using hfull
  · simp only [Value.AnnotationsWf]
    exact ⟨hparts.2.1, hparts.2.2.1, fun u he => Option.some.inj he ▸ hm'.root.annotations⟩
  · intro T tag cons αs ts vs ηs ζ φ he
    cases he
  · intro k α₀ τ₀ α τ he
    cases he
  · intro e u hg
    have he : u = vi' := by unfold Value.childAt at hg; grind
    subst u
    exact hm'

private theorem subtype_value_shrBorrowDeadRight {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} (Α : BC.LftSet) {Λ : Finset LoanId} (hD : D.WellFormed)
    (hΔc : Δ.TypesClosed)
    {v vi' : Value} {α : Option Lifetime} {τ : BC.Ty}
    (hdead : BC.LftDead Γ α) (hsub : Subtype D Δ Γ Α Λ v vi')
    (hforget : Forgettable D Δ Γ Α false vi') (htype : CompatType D vi' (.shrBorrow α τ))
    (ih : v.MemoryWf D Δ → ∀ {w : LLBC.Value}, ToLLBC D Δ v w →
      v.WeakWellFormed D Δ → SubtypeResult D Δ Λ vi' w)
    (hm : v.MemoryWf D Δ) {w : LLBC.Value} (hr : ToLLBC D Δ v w)
    (hweak : v.WeakWellFormed D Δ) :
    SubtypeResult D Δ Λ (.deadShrBorrow α τ τ (some vi')) w := by
  have hparent : Subtype D Δ Γ Α Λ v (.deadShrBorrow α τ τ (some vi')) :=
    .shrBorrowDeadRight rfl hdead hsub hforget htype
  obtain ⟨w', hr', hcg, hm'⟩ := ih hm hr hweak
  have hfull := BC.Compat.wf_fwd htype hD hm'.root.layout.bcWf
  have hτ := (BC.Ty.WellFormed.shrBorrow_iff.mp hfull).1
  have hrel : ToLLBC D Δ (.deadShrBorrow α τ τ (some vi')) w' := .deadShrBorrowSome rfl hr'
  refine ⟨w', hrel, hcg, ?_⟩
  apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he)
    hparent hm hr hrel hcg.layout
  · simpa only [Value.toBC] using hfull
  · simp only [Value.AnnotationsWf]
    exact ⟨hτ, fun u he => Option.some.inj he ▸ hm'.root.annotations⟩
  · intro T tag cons αs ts vs ηs ζ φ he
    cases he
  · intro k α₀ τ₀ α τ he
    cases he
  · intro e u hg
    have he : u = vi' := by unfold Value.childAt at hg; grind
    subst u
    exact hm'

private theorem subtype_value_botBotEmpty {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} (Α : BC.LftSet) {Λ : Finset LoanId} (hD : D.WellFormed)
    (hΔc : Δ.TypesClosed)
    {τ τ' : BC.Ty} (hc : BC.Compat D τ τ')
    (hm : (Value.bot none τ).MemoryWf D Δ) {w : LLBC.Value}
    (hr : ToLLBC D Δ (.bot none τ) w) (hweak : (Value.bot none τ).WeakWellFormed D Δ) :
    SubtypeResult D Δ Λ (.bot none τ') w := by
  have hparent : Subtype D Δ Γ Α Λ (.bot none τ) (.bot none τ') := .botBotEmpty rfl rfl hc
  have ha := hm.root.annotations
  simp only [Value.AnnotationsWf] at ha
  have hw' := hc.wf_fwd hD ha.1
  have hσ := Call.compat_layout (Δ := Δ) hD ha.1.toL.arityOk hc
  have hr' : ToLLBC D Δ (.bot none τ') w := by
    rw [ToLLBC.cases_iff] at hr
    obtain ⟨τ_w, rfl, hAnn⟩ := hr
    exact .botNone rfl (hσ.symm.trans hAnn) rfl
  refine ⟨w, hr', ValueChange.refl D Λ w, ?_⟩
  apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he) hparent hm hr hr' rfl
  · simpa only [Value.toBC, BC.Ty.WellFormed.bot_iff] using hw'
  · simp only [Value.AnnotationsWf]
    exact ⟨hw', fun u he => by cases he⟩
  · intro T tag cons αs ts vs ηs ζ φ he
    cases he
  · intro k α₀ τ₀ α τ he
    cases he
  · intro e u hg
    simp [Value.childAt] at hg

private theorem subtype_value_bot {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} (Α : BC.LftSet) {Λ : Finset LoanId} (hD : D.WellFormed)
    (hΔc : Δ.TypesClosed)
    {vi vi' : Value} {τ : BC.Ty} (hsub : Subtype D Δ Γ Α Λ vi vi')
    (hforget : Forgettable D Δ Γ Α false vi') (htype : CompatType D vi' τ)
    (ih : vi.MemoryWf D Δ → ∀ {w : LLBC.Value}, ToLLBC D Δ vi w →
      vi.WeakWellFormed D Δ → SubtypeResult D Δ Λ vi' w)
    (hm : vi.MemoryWf D Δ) {w : LLBC.Value} (hr : ToLLBC D Δ vi w)
    (hweak : vi.WeakWellFormed D Δ) :
    SubtypeResult D Δ Λ (.bot (some vi') τ) w := by
  have hparent : Subtype D Δ Γ Α Λ vi (.bot (some vi') τ) := .bot rfl rfl hsub hforget htype
  obtain ⟨w', hr', hc, hm'⟩ := ih hm hr hweak
  have hτ := BC.Compat.wf_fwd htype hD hm'.root.layout.bcWf
  have hrel : ToLLBC D Δ (.bot (some vi') τ) w' := .botSome rfl hr'
  refine ⟨w', hrel, hc, ?_⟩
  apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he) hparent hm hr hrel hc.layout
  · simpa only [Value.toBC, BC.Ty.WellFormed.bot_iff] using hτ
  · simp only [Value.AnnotationsWf]
    exact ⟨hτ, fun u he => Option.some.inj he ▸ hm'.root.annotations⟩
  · intro T tag cons αs ts vs ηs ζ φ he
    cases he
  · intro k α₀ τ₀ α τ he
    cases he
  · intro e u hg
    have he : u = vi' := by unfold Value.childAt at hg; grind
    subst u
    exact hm'

private theorem subtype_value_botBotValue {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} (Α : BC.LftSet) {Λ : Finset LoanId} (hD : D.WellFormed)
    (hΔc : Δ.TypesClosed)
    {vi vi' : Value} {τ τ' : BC.Ty} (hcomp : BC.Compat D τ τ')
    (hsub : Subtype D Δ Γ Α Λ vi vi') (hforget : Forgettable D Δ Γ Α false vi')
    (htype : CompatType D vi' τ')
    (ih : vi.MemoryWf D Δ → ∀ {w : LLBC.Value}, ToLLBC D Δ vi w →
      vi.WeakWellFormed D Δ → SubtypeResult D Δ Λ vi' w)
    (hm : (Value.bot (some vi) τ).MemoryWf D Δ) {w : LLBC.Value}
    (hr : ToLLBC D Δ (.bot (some vi) τ) w)
    (hweak : (Value.bot (some vi) τ).WeakWellFormed D Δ) :
    SubtypeResult D Δ Λ (.bot (some vi') τ') w := by
  have hparent : Subtype D Δ Γ Α Λ (.bot (some vi) τ) (.bot (some vi') τ') :=
    .botBotValue rfl rfl hcomp hsub hforget htype
  have hi := hm.read (.bot rfl rfl (.base rfl rfl))
  have ha := hm.root.annotations
  simp only [Value.AnnotationsWf] at ha
  have hτ := hcomp.wf_fwd hD ha.1
  rw [ToLLBC.cases_iff] at hr
  obtain ⟨w', hr', hc, hm'⟩ := ih hi hr hweak.2.1
  have hrel : ToLLBC D Δ (.bot (some vi') τ') w' := .botSome rfl hr'
  refine ⟨w', hrel, hc, ?_⟩
  apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he)
    hparent hm (.botSome rfl hr) hrel hc.layout
  · simpa only [Value.toBC, BC.Ty.WellFormed.bot_iff] using hτ
  · simp only [Value.AnnotationsWf]
    exact ⟨hτ, fun u he => Option.some.inj he ▸ hm'.root.annotations⟩
  · intro T tag cons αs ts vs ηs ζ φ he
    cases he
  · intro k α₀ τ₀ α τ he
    cases he
  · intro e u hg
    have he : u = vi' := by unfold Value.childAt at hg; grind
    subst u
    exact hm'

theorem subtype_value {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value}
    (hs : Subtype D Δ Γ Α Λ v v') (hD : D.WellFormed)
    (hΔc : Δ.TypesClosed) :
    v.MemoryWf D Δ → ∀ {w : LLBC.Value}, ToLLBC D Δ v w →
      v.WeakWellFormed D Δ → SubtypeResult D Δ Λ v' w := by
  apply Subtype.rec (t := hs)
    (motive := fun Α Λ v v' _ =>
      v.MemoryWf D Δ → ∀ {w : LLBC.Value}, ToLLBC D Δ v w →
        v.WeakWellFormed D Δ → SubtypeResult D Δ Λ v' w)
  case refl =>
    intro Α Λ v v' he hm w hr hweak
    subst v'
    exact ⟨w, hr, ValueChange.refl D Λ w, hm⟩
  case literalValue =>
    intro Α Λ v v' lit hv hv' hm w hr hweak
    subst v; subst v'
    have hr' : ToLLBC D Δ (.lit none ⟨false, lit⟩) w :=
      ToLLBC.cases_iff.mpr (ToLLBC.cases_iff.mp hr)
    apply subtype_result (Γ := Γ) (Α := Α) (.literalValue rfl rfl)
      hD hweak hm hr hr' (.refl D Λ w)
    intro e u he
    simp [Value.childAt] at he
  case fnPtr =>
    intro Α Λ v v' f τs τ_fn τ'_fn τ_fn_0 n' C' τs' τ' hv hv' hτ' hsub hm w hr hweak
    subst v; subst v'
    have hr' : ToLLBC D Δ (.fnPtr f τs τ'_fn τ_fn_0) w :=
      ToLLBC.cases_iff.mpr (ToLLBC.cases_iff.mp hr)
    exact subtype_result (Γ := Γ) (Α := Α) (.fnPtr rfl rfl hτ' hsub)
      hD hweak hm hr hr' (.refl D Λ w) (fun he => by simp [Value.childAt] at he)
      (fun _ => (hm.root.layout.fnDeclared rfl).2)
  case symbolicElim =>
    intro Α Λ v v' s lit hv hv' hm w hr hweak
    subst v; subst v'
    have hr' : ToLLBC D Δ (.lit (some (s, false)) lit) w :=
      ToLLBC.cases_iff.mpr (ToLLBC.cases_iff.mp hr)
    apply subtype_result (Γ := Γ) (Α := Α) (.symbolicElim rfl rfl)
      hD hweak hm hr hr' (.refl D Λ w)
    intro e u he
    simp [Value.childAt] at he
  case symbolicSubtype =>
    intro Α Λ v v' s vis lit lit' hv hv' hsub ih hm w hr hweak
    subst v; subst v'
    have hrlit : ToLLBC D Δ (.lit none lit) w :=
      ToLLBC.cases_iff.mpr (ToLLBC.cases_iff.mp hr)
    have hmemlit : (Value.lit none lit).MemoryWf D Δ := by
      constructor
      intro P u hu
      obtain ⟨rfl, rfl⟩ := OperandSafety.read_leaf_self
        (by intro e; simp [Value.childAt]) hu
      refine ⟨OperandPreservation.LayoutTree.root (OperandPreservation.LayoutTree.lit lit),
        by simp only [Value.AnnotationsWf], ?_⟩
      intro T tag cons αs ts vs ηs ζ φ he
      cases he
    obtain ⟨w', hrlit', hc, hmemlit'⟩ := ih hmemlit hrlit trivial
    have hr' : ToLLBC D Δ (.lit (some (s, vis)) lit') w' :=
      ToLLBC.cases_iff.mpr (ToLLBC.cases_iff.mp hrlit')
    apply subtype_result (.symbolicSubtype rfl rfl hsub) hD hweak hm hr hr' hc
    intro e u he
    simp [Value.childAt] at he
  case ifThenElse =>
    intro Α Λ source target v v' s b τ_i_0 τ τ' hv hv' hsub hτ ih hm w hr hweak
    subst source; subst target
    have hi := hm.read (.ifThenElse rfl rfl (.base rfl rfl))
    obtain ⟨w', hr', hc, hm'⟩ := ih hi (ToLLBC.cases_iff.mp hr) hweak.1
    apply subtype_result (.ifThenElse rfl rfl hsub hτ) hD hweak hm hr
      (.ifThenElse rfl hr') hc
    intro e u he
    have hu : u = v' := by unfold Value.childAt at he; grind
    subst u
    exact hm'
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hm w hr hweak
    obtain ⟨w₁, hr₁, hc₁, hm₁⟩ := ih₀ hm hr hweak
    obtain ⟨w₂, hr₂, hc₂, hm₂⟩ := ih₁ hm₁ hr₁ (h₀.weak_compat hD hweak).1
    exact ⟨w₂, hr₂, hc₁.trans hc₂ Finset.subset_union_left, hm₂⟩
  case resBorrow =>
    intro Α Λ v v' res_b res_b' ℓ α₀ α α' β₀ β β' p f₀ f f' ts ts'
      hv hv' hα hβ hprefix hseq hf hres hm w hr hweak
    subst v; subst v'
    have hs' : Subtype D Δ Γ Α Λ (.resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f)
        (.resBorrow res_b' ℓ α₀ α' p ts' β₀ β' f₀ f') :=
      .resBorrow rfl rfl hα hβ hprefix hseq hf hres
    obtain ⟨τ, rfl, hAnn⟩ := ToLLBC.cases_iff.mp hr
    apply subtype_result hs' hD hweak hm (.resBorrow rfl hAnn rfl)
      (.resBorrow rfl hAnn rfl) (.refl D Λ _)
    intro e u he
    simp [Value.childAt] at he
  case cyclicResBorrow =>
    intro Α Λ v v' ℓ Α_c β₀ β β' f₀ f f' p ts ts'
      hv hv' hβ hprefix hf hseq hm w hr hweak
    subst v; subst v'
    have hs' : Subtype D Δ Γ Α Λ (.cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts)
        (.cyclicResBorrow ℓ Α_c β₀ β' f₀ f' p ts') :=
      .cyclicResBorrow rfl rfl hβ hprefix hf hseq
    obtain ⟨τ, rfl, hAnn⟩ := ToLLBC.cases_iff.mp hr
    apply subtype_result hs' hD hweak hm (.cyclicResBorrow rfl hAnn rfl)
      (.cyclicResBorrow rfl hAnn rfl) (.refl D Λ _)
    intro e u he
    simp [Value.childAt] at he
  case activatedResBorrow =>
    intro Α Λ v v' vb vb' α α' β β' p p' f f'
      hv hv' hmeta hsub htarget ih hm w hr hweak
    subst v; subst v'
    have hs' : Subtype D Δ Γ Α Λ (.activatedResBorrow α p β f vb)
        (.activatedResBorrow α' p' β' f' vb') :=
      .activatedResBorrow rfl rfl hmeta hsub htarget
    have hi := hm.read (.activatedResBorrow rfl rfl (.base rfl rfl))
    obtain ⟨w', hr', hc, hm'⟩ := ih hi (ToLLBC.cases_iff.mp hr) hweak.2.1
    apply subtype_result hs' hD hweak hm hr (.activatedResBorrow rfl hr') hc
    intro e u he
    have hu : u = vb' := by unfold Value.childAt at he; grind
    subst u
    exact hm'
  case activatedResBorrowLeft =>
    intro Α Λ v v' vb α β p f hv hd hsub htarget ih hm w hr hweak
    subst v
    exact ih (hm.read (.activatedResBorrow rfl rfl (.base rfl rfl)))
      (ToLLBC.cases_iff.mp hr) hweak.2.1
  case activatedResBorrowRight =>
    intro Α Λ v v' α β p f hv' htype hm w hr hweak
    subst v'
    have hs' : Subtype D Δ Γ Α Λ v (.activatedResBorrow α p β f v) :=
      .activatedResBorrowRight rfl htype
    apply subtype_result hs' hD hweak hm hr (.activatedResBorrow rfl hr) (.refl D Λ _)
    intro e u he
    have hu : u = v := by unfold Value.childAt at he; grind
    subst u
    exact hm
  case resLoan =>
    intro Α Λ v v' vc vc' res res' vis vis' ℓ α₀ β₀ α α' β β' p p' f ts ts'
      hv hv' hα hβ hp hsub hprefix hseq hdead hforget htype hvis ih hm w hr hweak
    subst v; subst v'
    have hs' : Subtype D Δ Γ Α Λ (.resLoan res ℓ α₀ α p vc vis β₀ β f ts)
        (.resLoan res' ℓ α₀ α' p' vc' vis' β₀ β' f ts') :=
      .resLoan rfl rfl hα hβ hp hsub hprefix hseq hdead hforget htype hvis
    have hi := hm.read (.resLoan rfl rfl (.base rfl rfl))
    obtain ⟨τ, wc, rfl, hrc, hAnn⟩ := ToLLBC.cases_iff.mp hr
    obtain ⟨wc', hrc', hc, hm'⟩ := ih hi hrc hweak.1
    have hc' := hc.under (Λ := Λ) (.resLoan ℓ τ .hole) (by simp [ValueContext.loans])
    apply subtype_result hs' hD hweak hm (.resLoan rfl hrc hAnn rfl)
      (.resLoan rfl hrc' hAnn rfl) hc'
    intro e u he
    have hu : u = vc' := by unfold Value.childAt at he; grind
    subst u
    exact hm'
  case cyclicResLoan =>
    intro Α Λ v v' vc vis vis' ℓ Α_c β₀ β β' f ts ts'
      hv hv' hβ hprefix hseq hdead hm w hr hweak
    subst v; subst v'
    have hs' : Subtype D Δ Γ Α Λ (.cyclicResLoan vis ℓ Α_c β₀ β f ts vc)
        (.cyclicResLoan vis' ℓ Α_c β₀ β' f ts' vc) :=
      .cyclicResLoan rfl rfl hβ hprefix hseq hdead
    obtain ⟨τ, wc, rfl, hrc, hAnn⟩ := ToLLBC.cases_iff.mp hr
    apply subtype_result hs' hD hweak hm (.cyclicResLoan rfl hrc hAnn rfl)
      (.cyclicResLoan rfl hrc hAnn rfl) (.refl D Λ _)
    intro e u he
    have hu : u = vc := by unfold Value.childAt at he; grind
    subst u
    exact hm.read (.cyclicResLoan rfl rfl (.base rfl rfl))
  case activatedResLoan =>
    intro Α Λ v v' vl vl' α α' β β' p p' c c' f f'
      hv hv' hmeta hd hsub htarget ih hm w hr hweak
    subst v; subst v'
    have hs' : Subtype D Δ Γ Α Λ (.activatedResLoan α p c β f vl)
        (.activatedResLoan α' p' c' β' f' vl') :=
      .activatedResLoan rfl rfl hmeta hd hsub htarget
    have hi := hm.read (.activatedResLoan rfl rfl (.base rfl rfl))
    obtain ⟨w', hr', hc, hm'⟩ := ih hi (ToLLBC.cases_iff.mp hr) hweak.2.1
    apply subtype_result hs' hD hweak hm hr (.activatedResLoan rfl hr') hc
    intro e u he
    have hu : u = vl' := by unfold Value.childAt at he; grind
    subst u
    exact hm'
  case activatedResLoanLeft =>
    intro Α Λ v v' vl α β p c f hv hf hd hsub htarget ih hm w hr hweak
    subst v
    exact ih (hm.read (.activatedResLoan rfl rfl (.base rfl rfl)))
      (ToLLBC.cases_iff.mp hr) hweak.2.1
  case activatedResLoanRight =>
    intro Α Λ v v' α β p c f hv' hd hpc hcf htype hm w hr hweak
    subst v'
    have hs' : Subtype D Δ Γ Α Λ v (.activatedResLoan α p c β f v) :=
      .activatedResLoanRight rfl hd hpc hcf htype
    apply subtype_result hs' hD hweak hm hr (.activatedResLoan rfl hr) (.refl D Λ _)
    intro e u he
    have hu : u = v := by unfold Value.childAt at he; grind
    subst u
    exact hm
  case mutLoan =>
    intro Α Λ v v' vis vis' ℓ α₀ α β τ_f ts ts'
      hv hv' hα hprefix hseq hdead hm w hr hweak
    subst v; subst v'
    have hparent : Subtype D Δ Γ Α Λ (.mutLoan vis ℓ α₀ α τ_f ts)
        (.mutLoan vis' ℓ α₀ β τ_f ts') := .mutLoan rfl rfl hα hprefix hseq hdead
    have ha := hm.root.annotations
    simp only [Value.AnnotationsWf] at ha
    have hts := subtypeSequence.wellFormed hD hseq ha.1
    have hlast := BC.Ty.WellFormed.latestFuture ha.1 hts
    have hw : (Value.mutLoan vis' ℓ α₀ β τ_f ts').toBC.WellFormed D Δ.toBC := by
      cases vis' with
      | false => simpa only [Value.toBC] using hlast
      | true =>
          simp only [Value.toBC]
          exact BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hlast, trivial⟩
    have hann : (Value.mutLoan vis' ℓ α₀ β τ_f ts').AnnotationsWf D Δ.toBC := by
      simpa only [Value.AnnotationsWf] using And.intro ha.1 hts
    have hr' : ToLLBC D Δ (.mutLoan vis' ℓ α₀ β τ_f ts') w := by
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨τ_w, rfl, hAnn⟩ := hr
      exact .mutLoan rfl hAnn rfl
    refine ⟨w, hr', ValueChange.refl D Λ w, ?_⟩
    apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he) hparent hm hr hr' rfl hw hann
    · intro T tag cons αs ts vs ηs ζ φ he
      cases he
    · intro k α₀ τ₀ α τ he
      cases he
    · intro e u he
      simp [Value.childAt] at he
  case cyclicMutLoan =>
    intro Α Λ v v' vis vis' ℓ Α_c α β τ_f ts ts'
      hv hv' hα hprefix hseq hdead hm w hr hweak
    subst v; subst v'
    have hparent : Subtype D Δ Γ Α Λ (.cyclicMutLoan vis ℓ Α_c α τ_f ts)
        (.cyclicMutLoan vis' ℓ Α_c β τ_f ts') := .cyclicMutLoan rfl rfl hα hprefix hseq hdead
    have ha := hm.root.annotations
    simp only [Value.AnnotationsWf] at ha
    have hts := subtypeSequence.wellFormed hD hseq ha.1
    have hlast := BC.Ty.WellFormed.latestFuture ha.1 hts
    have hw : (Value.cyclicMutLoan vis' ℓ Α_c β τ_f ts').toBC.WellFormed D Δ.toBC := by
      cases vis' with
      | false => simpa only [Value.toBC] using hlast
      | true =>
          simp only [Value.toBC]
          exact BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hlast, BC.LftVar.closedIn_bind_free _ _⟩
    have hann : (Value.cyclicMutLoan vis' ℓ Α_c β τ_f ts').AnnotationsWf D Δ.toBC := by
      simpa only [Value.AnnotationsWf] using And.intro ha.1 hts
    have hr' : ToLLBC D Δ (.cyclicMutLoan vis' ℓ Α_c β τ_f ts') w := by
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨τ_w, rfl, hAnn⟩ := hr
      exact .cyclicMutLoan rfl hAnn rfl
    refine ⟨w, hr', ValueChange.refl D Λ w, ?_⟩
    apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he) hparent hm hr hr' rfl hw hann
    · intro T tag cons αs ts vs ηs ζ φ he
      cases he
    · intro k α₀ τ₀ α τ he
      cases he
    · intro e u he
      simp [Value.childAt] at he
  case shrBorrow =>
    intro Α Λ v v' ℓ α₀ τ₀ α β τ τ' hv hv' hα hshared hm w hr hweak
    subst v; subst v'
    have hparent : Subtype D Δ Γ Α Λ (.shrBorrow ℓ α₀ τ₀ α τ)
        (.shrBorrow ℓ α₀ τ₀ β τ') := .shrBorrow rfl rfl hα hshared
    have ha := hm.root.annotations
    simp only [Value.AnnotationsWf] at ha
    have hc := hshared.toCompatRec hD ha.2.toL
    have hτ' := hshared.wf_fwd hD ha.2
    have hσ := Call.compat_layout (Δ := Δ) hD ha.2.toL.arityOk hc
    have hr' : ToLLBC D Δ (.shrBorrow ℓ α₀ τ₀ β τ') w := by
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨τ_w, rfl, hAnn⟩ := hr
      exact .shrBorrow rfl (hσ.symm.trans hAnn) rfl
    refine ⟨w, hr', ValueChange.refl D Λ w, ?_⟩
    apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he) hparent hm hr hr' rfl
    · simp only [Value.toBC]
      exact BC.Ty.WellFormed.shrBorrow_iff.mpr ⟨hτ', BC.LftVar.closedIn_bind_free _ _⟩
    · simpa only [Value.AnnotationsWf] using And.intro ha.1 hτ'
    · intro T tag cons αs ts vs ηs ζ φ he
      cases he
    · intro k γ₀ υ₀ γ υ he
      cases he
      exact ⟨ha.1, (hm.root.layout.copyView rfl).2.trans hc⟩
    · intro e u he
      simp [Value.childAt] at he
  case box =>
    intro Α Λ v v' vi vi' hv hv' hsub ih hm w hr hweak
    subst v; subst v'
    have hi := hm.read (.derefBox rfl rfl (.base rfl rfl))
    have hparent : Subtype D Δ Γ Α Λ (.box vi) (.box vi') := .box rfl rfl hsub
    rw [ToLLBC.cases_iff] at hr
    obtain ⟨id_box, wi, rfl, hri⟩ := hr
    obtain ⟨wi', hr', hc, hm'⟩ := ih hi hri hweak
    have hrel : ToLLBC D Δ (.box vi') (.box id_box wi') := .box rfl hr' rfl
    refine ⟨.box id_box wi', hrel, hc.box, ?_⟩
    apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he)
      hparent hm (.box rfl hri rfl) hrel hc.box.layout
    · simp only [Value.toBC]
      exact BC.Ty.WellFormed.box_iff.mpr hm'.root.layout.bcWf
    · simpa only [Value.AnnotationsWf] using hm'.root.annotations
    · intro T tag cons αs ts vs ηs ζ φ he
      cases he
    · intro k α₀ τ₀ α τ he
      cases he
    · intro e u hg
      have he : u = vi' := by unfold Value.childAt at hg; grind
      subst u
      exact hm'
  case fakeMutLoan =>
    intro Α Λ v v' vi vi' α β hv hv' hα hsub ih hm w hr hweak
    subst v; subst v'
    have hi := hm.read (.fakeMutLoan rfl rfl (.base rfl rfl))
    have hparent : Subtype D Δ Γ Α Λ (.fakeMutLoan α vi) (.fakeMutLoan β vi') :=
      .fakeMutLoan rfl rfl hα hsub
    rw [ToLLBC.cases_iff] at hr
    obtain ⟨w', hr', hc, hm'⟩ := ih hi hr hweak
    have hrel : ToLLBC D Δ (.fakeMutLoan β vi') w' := .fakeMutLoan rfl hr'
    refine ⟨w', hrel, hc, ?_⟩
    apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he)
      hparent hm (.fakeMutLoan rfl hr) hrel hc.layout
    · simp only [Value.toBC]
      exact BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hm'.root.layout.bcWf, BC.LftVar.closedIn_bind_free _ _⟩
    · simpa only [Value.AnnotationsWf] using hm'.root.annotations
    · intro T tag cons αs ts vs ηs ζ φ he
      cases he
    · intro k α₀ τ₀ α τ he
      cases he
    · intro e u hg
      have he : u = vi' := by unfold Value.childAt at hg; grind
      subst u
      exact hm'
  case fakeMutLoanRight =>
    intro Α Λ v v' vi vi' α hv hv' hsub ih hm w hr hweak
    subst v; subst v'
    have hparent : Subtype D Δ Γ Α Λ vi (.fakeMutLoan α vi') := .fakeMutLoanRight rfl rfl hsub
    obtain ⟨w', hr', hc, hm'⟩ := ih hm hr hweak
    have hrel : ToLLBC D Δ (.fakeMutLoan α vi') w' := .fakeMutLoan rfl hr'
    refine ⟨w', hrel, hc, ?_⟩
    apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he) hparent hm hr hrel hc.layout
    · simp only [Value.toBC]
      exact BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hm'.root.layout.bcWf, BC.LftVar.closedIn_bind_free _ _⟩
    · simpa only [Value.AnnotationsWf] using hm'.root.annotations
    · intro T tag cons αs ts vs ηs ζ φ he
      cases he
    · intro k α₀ τ₀ α τ he
      cases he
    · intro e u hg
      have he : u = vi' := by unfold Value.childAt at hg; grind
      subst u
      exact hm'
  case fakeMutLoanDeadLeft =>
    intro Α Λ v v' vi α hv hdead hsub ih hm w hr hweak
    subst v
    have hi := hm.read (.fakeMutLoan rfl rfl (.base rfl rfl))
    rw [ToLLBC.cases_iff] at hr
    exact ih hi hr hweak
  case shrLoan =>
    intro Α Λ v v' vi vi' vis vis' ℓ α β hv hv' hα hhidden hsub ih hm w hr hweak
    subst v; subst v'
    have hi := hm.read (.shrLoan rfl rfl (.base rfl rfl))
    have hparent : Subtype D Δ Γ Α Λ (.shrLoan vis ℓ α vi) (.shrLoan vis' ℓ β vi') :=
      .shrLoan rfl rfl hα hhidden hsub
    rw [ToLLBC.cases_iff] at hr
    obtain ⟨wi, rfl, hri⟩ := hr
    obtain ⟨wi', hr', hc, hm'⟩ := ih hi hri hweak
    have hrel : ToLLBC D Δ (.shrLoan vis' ℓ β vi') (.shrLoan ℓ wi') := .shrLoan rfl hr' rfl
    refine ⟨.shrLoan ℓ wi', hrel, hc.shrLoan, ?_⟩
    apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he)
      hparent hm (.shrLoan rfl hri rfl) hrel hc.shrLoan.layout
    · cases vis' with
      | false => simpa only [Value.toBC] using hm'.root.layout.bcWf
      | true =>
          simp only [Value.toBC]
          exact BC.Ty.WellFormed.shrLoan_iff.mpr ⟨hm'.root.layout.bcWf, BC.LftVar.closedIn_bind_free _ _⟩
    · simpa only [Value.AnnotationsWf] using hm'.root.annotations
    · intro T tag cons αs ts vs ηs ζ φ he
      cases he
    · intro k α₀ τ₀ α τ he
      cases he
    · intro e u hg
      have he : u = vi' := by unfold Value.childAt at hg; grind
      subst u
      exact hm'
  case shrLoanDeadLeft =>
    intro Α Λ v v' vi vis ℓ α hv hdead hsub ih hm w hr hweak
    subst v
    have hi := hm.read (.shrLoan rfl rfl (.base rfl rfl))
    rw [ToLLBC.cases_iff] at hr
    obtain ⟨wi, rfl, hri⟩ := hr
    obtain ⟨w', hr', hc, hm'⟩ := ih hi hri hweak
    exact ⟨w', hr', hc.shrLoan.trans (ValueChange.shrLoan_remove D Λ ℓ w') (by intro k hk; exact hk), hm'⟩
  case shrLoanRight =>
    intro Α Λ v v' vi vi' vis ℓ α hv hv' hΛ hvfresh hhidden hsub ih hm w hr hweak
    subst v; subst v'
    have hparent : Subtype D Δ Γ Α Λ vi (.shrLoan vis ℓ α vi') :=
      .shrLoanRight rfl rfl hΛ hvfresh hhidden hsub
    have hwfresh : ℓ ∉ w.loans := by
      simpa only [Value.loanSet, List.mem_toFinset, hr.loans_eq] using hvfresh
    obtain ⟨wi', hr', hc, hm'⟩ := ih hm hr hweak
    have hrel : ToLLBC D Δ (.shrLoan vis ℓ α vi') (.shrLoan ℓ wi') := .shrLoan rfl hr' rfl
    have hchange := (ValueChange.shrLoan_insert hΛ hwfresh).trans hc.shrLoan (by intro k hk; exact hk)
    refine ⟨.shrLoan ℓ wi', hrel, hchange, ?_⟩
    apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he)
      hparent hm hr hrel hchange.layout
    · cases vis with
      | false => simpa only [Value.toBC] using hm'.root.layout.bcWf
      | true =>
          simp only [Value.toBC]
          exact BC.Ty.WellFormed.shrLoan_iff.mpr ⟨hm'.root.layout.bcWf, BC.LftVar.closedIn_bind_free _ _⟩
    · simpa only [Value.AnnotationsWf] using hm'.root.annotations
    · intro T tag cons αs ts vs ηs ζ φ he
      cases he
    · intro k α₀ τ₀ α τ he
      cases he
    · intro e u hg
      have he : u = vi' := by unfold Value.childAt at hg; grind
      subst u
      exact hm'
  case virtualMutLoanDeadLeft =>
    intro Α Λ v v' vi α₀ α τ_f ts vl hv hdead hlen hfirst hlast hsubs htos ih hm w hr hweak
    subst v
    have hi := hm.read (.virtualMutLoan rfl rfl (.base rfl rfl))
    rw [ToLLBC.cases_iff] at hr
    have hi₀ : vl[0].MemoryWf D Δ := hfirst ▸ hi
    have hr₀ : ToLLBC D Δ vl[0] w := hfirst ▸ hr
    have hpositive : 0 < vl.length := by simp only [List.length_cons] at hlen; omega
    have hweakNodes := chain_weak hD hpositive (hfirst ▸ hweak.1)
      (fun i hi => hsubs i (by omega))
    obtain ⟨w', hr', hc, hm'⟩ :=
      chain_transfer (D := D) (Δ := Δ) (Λ := Λ) hlen
        (fun i h => fold_loans_contains (vl.take i) Λ)
        (fun i hi {wi} hmi hri => ih i hi hmi hri (hweakNodes i (by omega))) hi₀ hr₀
    rw [hlast] at hr' hm'
    exact ⟨w', hr', hc, hm'⟩
  case mutBorrow =>
    intro Α Λ v v' ℓ α₀ α β τ_p_0 τ_p τ'_p vi vi' hv hv' hα hp hsub ih hm w hr hweak
    subst v; subst v'
    have hparent : Subtype D Δ Γ Α Λ (.mutBorrow ℓ α₀ α τ_p_0 τ_p vi)
        (.mutBorrow ℓ α₀ β τ_p_0 τ'_p vi') :=
      .mutBorrow rfl rfl hα hp hsub
    have hi := hm.read (.derefMutBorrow rfl rfl (.base rfl rfl))
    rw [ToLLBC.cases_iff] at hr
    obtain ⟨wi, rfl, hri⟩ := hr
    obtain ⟨wi', hr', hc, hm'⟩ := ih hi hri hweak.2.1
    have hbc := hm.root.layout.bcWf
    simp only [Value.toBC] at hbc
    have hbc' := BC.Ty.WellFormed.mutBorrow_iff.mp hbc
    have hpwf := hp.wf_bwd hD hbc'.2.1
    have hpc := hp.toCompatRec hD hpwf.toL
    have hcurrent := (hsub.weak_compat hD hweak.2.1).2
    have hrel : ToLLBC D Δ (.mutBorrow ℓ α₀ β τ_p_0 τ'_p vi') (.mutBorrow ℓ wi') := .mutBorrow rfl hr' rfl
    refine ⟨.mutBorrow ℓ wi', hrel, hc.mutBorrow, ?_⟩
    apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he)
      hparent hm (.mutBorrow rfl hri rfl) hrel hc.mutBorrow.layout
    · simp only [Value.toBC]
      exact BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc.trans (hbc'.1.trans hcurrent), hpwf,
        hm'.root.layout.bcWf, BC.LftVar.closedIn_bind_free _ _⟩
    · simp only [Value.AnnotationsWf]
      exact ⟨hpwf, hm'.root.annotations⟩
    · intro T tag cons αs ts vs ηs ζ φ he
      cases he
    · intro k α₀ τ₀ α τ he
      cases he
    · intro e u hg
      have he : u = vi' := by unfold Value.childAt at hg; grind
      subst u
      exact hm'
  case cyclicMutBorrow =>
    intro Α Λ v v' ℓ Α_c α β τ_p_0 τ_p τ_c_0 τ_c τ'_p τ'_c vi hv hv' hα hp hc hm w hr hweak
    subst v; subst v'
    have hparent : Subtype D Δ Γ Α Λ (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c vi)
        (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ'_p τ_c_0 τ'_c vi) := .cyclicMutBorrow rfl rfl hα hp hc
    have hb : BC.Subtype D Δ.toBC Γ ∅ (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c) :=
      .mutBorrow rfl rfl hα hp (hc.mono_alpha (Finset.empty_subset _))
    have hw₀ : (BC.Ty.mutBorrow α τ_p τ_c).WellFormed D Δ.toBC := by
      simpa only [Value.toBC] using hm.root.layout.bcWf
    have hw₁ := hb.wf_fwd hD hw₀
    have hparts := BC.Ty.WellFormed.mutBorrow_iff.mp hw₁
    have hσ := Call.compat_layout (Δ := Δ) hD hw₀.toL.arityOk
      (hb.toCompatRec hD hw₀.toL)
    have hr' : ToLLBC D Δ (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ'_p τ_c_0 τ'_c vi) w := by
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨τ_w, wi, rfl, hAnn, hri⟩ := hr
      exact .cyclicMutBorrow rfl (hσ.symm.trans hAnn) hri rfl
    have ha := hm.root.annotations
    simp only [Value.AnnotationsWf] at ha
    refine ⟨w, hr', ValueChange.refl D Λ w, ?_⟩
    apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he) hparent hm hr hr' rfl
    · simpa only [Value.toBC] using hw₁
    · simp only [Value.AnnotationsWf]
      exact ⟨hparts.2.1, hparts.2.2.1, ha.2.2⟩
    · intro T tag cons αs ts vs ηs ζ φ he
      cases he
    · intro k α₀ τ₀ α τ he
      cases he
    · intro e u hg
      have he : u = vi := by unfold Value.childAt at hg; grind
      subst u
      exact hm.read (.cyclicMutBorrow rfl rfl (.base rfl rfl))
  case pinnedMutBorrow =>
    intro Α Λ v v' ℓ α₀ β_c β'_c τ_p_0 τ_p τ'_p τ_c τ'_c vi hv hv' hβ hp hc hm w hr hweak
    subst v; subst v'
    have hparent : Subtype D Δ Γ Α Λ (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c vi)
        (.pinnedMutBorrow ℓ α₀ β'_c τ_p_0 τ'_p τ'_c vi) := .pinnedMutBorrow rfl rfl hβ hp hc
    have hb : BC.Subtype D Δ.toBC Γ ∅ (.mutBorrow β_c τ_p τ_c) (.mutBorrow β'_c τ'_p τ'_c) :=
      .mutBorrow rfl rfl hβ hp (hc.mono_alpha (Finset.empty_subset _))
    have hw₀ : (BC.Ty.mutBorrow β_c τ_p τ_c).WellFormed D Δ.toBC := by
      simpa only [Value.toBC] using hm.root.layout.bcWf
    have hw₁ := hb.wf_fwd hD hw₀
    have hparts := BC.Ty.WellFormed.mutBorrow_iff.mp hw₁
    have hr' : ToLLBC D Δ (.pinnedMutBorrow ℓ α₀ β'_c τ_p_0 τ'_p τ'_c vi) w := by
      rw [ToLLBC.cases_iff] at hr
      obtain ⟨wi, rfl, hri⟩ := hr
      exact .pinnedMutBorrow rfl hri rfl
    have ha := hm.root.annotations
    simp only [Value.AnnotationsWf] at ha
    refine ⟨w, hr', ValueChange.refl D Λ w, ?_⟩
    apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he) hparent hm hr hr' rfl
    · simpa only [Value.toBC] using hw₁
    · simp only [Value.AnnotationsWf]
      exact ⟨hparts.2.1, hparts.2.2.1, ha.2.2⟩
    · intro T tag cons αs ts vs ηs ζ φ he
      cases he
    · intro k α₀ τ₀ α τ he
      cases he
    · intro e u hg
      have he : u = vi := by unfold Value.childAt at hg; grind
      subst u
      exact hm.read (.pinnedMutBorrow rfl rfl (.base rfl rfl))
  case deadMutBorrow =>
    intro Α Λ v v' α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c ov hv hv' hα hp hc hm w hr hweak
    subst v; subst v'
    exact subtype_value_deadMutBorrow Α hD hΔc hα hp hc hm hr hweak
  case deadMutBorrowValue =>
    intro Α Λ v v' vi vi' α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c hv hv' hα hp hc hsub hforget htype
      ih hm w hr hweak
    subst v; subst v'
    exact subtype_value_deadMutBorrowValue Α hD hΔc hα hp hc hsub hforget htype ih hm hr hweak
  case deadShrBorrow =>
    intro Α Λ v v' α β τ₀ τ τ' ov hv hv' hα hs hm w hr hweak
    subst v; subst v'
    exact subtype_value_deadShrBorrow Α hD hΔc hα hs hm hr hweak
  case deadShrBorrowValue =>
    intro Α Λ v v' vi vi' α β τ₀ τ τ' hv hv' hα hs hsub hforget htype ih hm w hr hweak
    subst v; subst v'
    exact subtype_value_deadShrBorrowValue Α hD hΔc hα hs hsub hforget htype ih hm hr hweak
  case mutBorrowDeadRight =>
    intro Α Λ v v' vi' α τ_p τ_c hv' hdead hsub hforget hpc htype ih hm w hr hweak
    subst v'
    exact subtype_value_mutBorrowDeadRight Α hD hΔc hdead hsub hforget hpc htype ih hm hr hweak
  case shrBorrowDeadRight =>
    intro Α Λ v v' vi' α τ hv' hdead hsub hforget htype ih hm w hr hweak
    subst v'
    exact subtype_value_shrBorrowDeadRight Α hD hΔc hdead hsub hforget htype ih hm hr hweak
  case botBotEmpty =>
    intro Α Λ v v' τ τ' hv hv' hc hm w hr hweak
    subst v; subst v'
    exact subtype_value_botBotEmpty (Γ := Γ) Α hD hΔc hc hm hr hweak
  case bot =>
    intro Α Λ v v' vi vi' τ hv hv' hsub hforget htype ih hm w hr hweak
    subst v; subst v'
    exact subtype_value_bot Α hD hΔc hsub hforget htype ih hm hr hweak
  case botBotValue =>
    intro Α Λ v v' vi vi' τ τ' hv hv' hcomp hsub hforget htype ih hm w hr hweak
    subst v; subst v'
    exact subtype_value_botBotValue Α hD hΔc hcomp hsub hforget htype ih hm hr hweak
  case virtualMutLoan =>
    intro Α Λ v v' vi vi' α₀ α β τ_f ts ts' hv hv' hα hprefix
      hsub hseq hbase hforget ih hm w hr hweak
    subst v; subst v'
    have hparent : Subtype D Δ Γ Α Λ (.virtualMutLoan α₀ α vi τ_f ts)
        (.virtualMutLoan α₀ β vi' τ_f ts') :=
      .virtualMutLoan rfl rfl hα hprefix hsub hseq hbase hforget
    have hi := hm.read (.virtualMutLoan rfl rfl (.base rfl rfl))
    have ha := hm.root.annotations
    simp only [Value.AnnotationsWf] at ha
    rw [ToLLBC.cases_iff] at hr
    obtain ⟨w', hr', hc, hm'⟩ := ih hi hr hweak.1
    have hts := subtypeSequence.wellFormed hD hseq ha.2.1
    have hlast := BC.Ty.WellFormed.latestFuture ha.2.1 hts
    have hrel : ToLLBC D Δ (.virtualMutLoan α₀ β vi' τ_f ts') w' := .virtualMutLoan rfl hr'
    refine ⟨w', hrel, hc, ?_⟩
    apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he)
      hparent hm (.virtualMutLoan rfl hr) hrel hc.layout
    · simp only [Value.toBC]
      exact BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hlast, trivial⟩
    · simp only [Value.AnnotationsWf]
      exact ⟨hm'.root.annotations, ha.2.1, hts⟩
    · intro T tag cons αs ts vs ηs ζ φ he
      cases he
    · intro k α₀ τ₀ α τ he
      cases he
    · intro e u hg
      have he : u = vi' := by unfold Value.childAt at hg; grind
      subst u
      exact hm'
  case virtualMutLoanRight =>
    intro Α Λ v v' vi vi' α τ_f ts hv hv' hlive hsub hforget hbase hseq
      ih hm w hr hweak
    subst v; subst v'
    have hparent : Subtype D Δ Γ Α Λ vi (.virtualMutLoan α α vi' τ_f ts) :=
      .virtualMutLoanRight rfl rfl hlive hsub hforget hbase hseq
    obtain ⟨w', hr', hc, hm'⟩ := ih hm hr hweak
    have hbaseWf := hbase.wf_fwd hD hm'.root.layout.bcWf
    have hts := subtypeSequence.wellFormed hD hseq hbaseWf
    have hlast := BC.Ty.WellFormed.latestFuture hbaseWf hts
    have hrel : ToLLBC D Δ (.virtualMutLoan α α vi' τ_f ts) w' := .virtualMutLoan rfl hr'
    refine ⟨w', hrel, hc, ?_⟩
    apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he) hparent hm hr hrel hc.layout
    · simp only [Value.toBC]
      exact BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hlast, trivial⟩
    · simp only [Value.AnnotationsWf]
      exact ⟨hm'.root.annotations, hbaseWf, hts⟩
    · intro T tag cons αs ts vs ηs ζ φ he
      cases he
    · intro k α₀ τ₀ α τ he
      cases he
    · intro e u hg
      have he : u = vi' := by unfold Value.childAt at hg; grind
      subst u
      exact hm'
  case tuple =>
    intro Α Λ v v' vs vs' hv hv' hlen hsubs ih hm w hr hweak
    subst v; subst v'
    have hwfields : Values.WeakWellFormed D Δ vs := by
      simpa only [Value.WeakWellFormed] using hweak
    have hparent : Subtype D Δ Γ Α Λ (.tuple vs) (.tuple vs') := .tuple rfl rfl hlen hsubs
    have hmems : ∀ u ∈ vs, u.MemoryWf D Δ := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      exact hm.read (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
    have hOld := hr
    rw [ToLLBC.cases_iff] at hr
    obtain ⟨ws, rfl, hr⟩ := hr
    obtain ⟨ws', hr', hc, hmems'⟩ :=
      fields_transfer (Λ := Λ) .tuple hlen hr hmems (fun i hi {wi} hmi hri =>
        ih i hi hmi hri (hwfields.get (List.getElem?_eq_getElem hi)))
    have hrel : ToLLBC D Δ (.tuple vs') (.tuple ws') := by
      rw [ToLLBC.cases_iff]
      exact ⟨ws', rfl, hr'⟩
    have hchange : ValueChange D Λ (.tuple ws) (.tuple ws') := by simpa only [Container.build] using hc
    refine ⟨.tuple ws', hrel, hchange, ?_⟩
    apply Value.MemoryWf.of_subtype_layout hD (by intro T tag cons αs ts vs ηs ζ φ he; cases he)
      hparent hm hOld hrel hchange.layout
    · exact (hparent.weak_compat hD hweak).1.toBCWF
    · simp only [Value.AnnotationsWf]
      exact fun u hu => (hmems' u hu).root.annotations
    · intro T tag cons αs ts vs ηs ζ φ he
      cases he
    · intro k α₀ τ₀ α τ he
      cases he
    · intro e u hg
      have hu : u ∈ vs' := by unfold Value.childAt at hg; grind
      exact hmems' u hu
  case adt =>
    intro Α Λ v v' T tag cons cons' αs αs' ts ts' vs vs' ηs ζ ζ' φ φ'
      hv hv' hshape hshape' hlents hargs hheader hη hφ hζ hex hlen hsubs hfieldTypes ih hm w hr hweak
    subst v; subst v'
    have hparent : Subtype D Δ Γ Α Λ (.adt T tag cons αs ts vs ηs ζ φ) (.adt T tag cons' αs' ts' vs' ηs ζ' φ') :=
      .adt rfl rfl hshape hshape' hlents hargs hheader hη hφ hζ hex hlen hsubs hfieldTypes
    have hctor₀ := hm.root.ctor rfl
    obtain ⟨Td, hd, ht, hn, hfields₀⟩ := (BC.Ty.WellFormedL.cons_iff.mp hctor₀.2).2.1
    have hα' : ∀ as θ, αs' = some (as, θ) → as.length = Td.lifetimes.length := by
      intro as θ he
      have hfalse : cons' = false := by
        cases cons' with
        | false => rfl
        | true => simp [hshape'.mp rfl] at he
      obtain ⟨Td', as', θ', he', -, hd', ha', hrest⟩ := hfieldTypes hfalse
      cases hd.unique hd'
      cases he.symm.trans he'
      exact ha'
    have ha' : ((αs'.map Prod.fst).getD (List.replicate Td.lifetimes.length none)).length = Td.lifetimes.length := by
      cases αs' with
      | none => simp
      | some as => exact hα' as.1 as.2 rfl
    have hhead₀ : (BC.Ty.adt T (List.replicate Td.lifetimes.length none) ts).WellFormedL D Δ.toBC :=
      hctor₀.2.ofCons hd (by simp)
    have hheadComp : BC.Compat D
        (.adt T (List.replicate Td.lifetimes.length none) ts)
        (.adt T (((αs'.map Prod.fst).getD (List.replicate Td.lifetimes.length none)).map BC.LftVar.ofOpt) ts') :=
      .adt (αs := List.replicate Td.lifetimes.length none)
        (by simp only [List.map_replicate, BC.LftVar.ofOpt_none]) rfl
        (by rw [List.length_replicate]; exact ha'.symm) hlents hargs
    have hhead₁ := (hheadComp.wellFormedL_iff hD ⟨fun α hα => by
      rw [List.eq_of_mem_replicate hα]; trivial, hctor₀.1.1⟩).mp hhead₀
    have hargList : List.Forall₂ (BC.Compat D) ts ts' := by
      apply List.forall₂_of_length_eq_of_get hlents
      intro i hi hi'
      exact hargs i hi
    have hdecl : (Value.adt T tag cons' αs' ts' vs' ηs ζ' φ').CtorDeclared D := by
      intro T' tag' cons'' as ts'' vs'' ηs'' ζ'' φ'' he
      cases he
      refine ⟨Td, hd, ?_⟩
      have hlookup : D.types.find? (·.name = T) = some Td := hd
      simpa only [Value.operandLifetimes, hlookup, Option.map_some, Option.getD_some] using ha'
    have hmems : ∀ u ∈ vs, u.MemoryWf D Δ := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      exact hm.read (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
    have hOld := hr
    rw [ToLLBC.cases_iff] at hr
    obtain ⟨ts_l, ws, rfl, hAnn, hvals⟩ := hr
    have hAnn' := header_annotations hD hhead₀ hargList hAnn
    obtain ⟨ws', hr', hc, hmems'⟩ :=
      fields_transfer (Λ := Λ) (.adt T tag ts_l) hlen hvals hmems
        (fun i hi {wi} hmi hri => ih i hi hmi hri (hweak.2.1.get (List.getElem?_eq_getElem hi)))
    have hfields : List.Forall₂ (BC.Compat D) (vs.map Value.toBC) (vs'.map Value.toBC) := by
      apply List.forall₂_of_length_eq_of_get (by simpa only [List.length_map] using hlen)
      intro i hi hi'
      have hiv : i < vs.length := by simpa only [List.length_map] using hi
      have hiv' : i < vs'.length := by simpa only [List.length_map] using hi'
      have hcomp :=
        ((hsubs i hiv).weak_compat hD (hweak.2.1.get (List.getElem?_eq_getElem hiv))).2
      simpa only [List.get_eq_getElem, List.getElem_map] using hcomp
    have hctor₁ := cons_wf_transport hD hctor₀ hargList hfields
    have hrel : ToLLBC D Δ (.adt T tag cons' αs' ts' vs' ηs ζ' φ') (.adt T tag ts_l ws') := by
      rw [ToLLBC.cases_iff]
      exact ⟨ts_l, ws', rfl, hAnn', hr'⟩
    have hchange : ValueChange D Λ (.adt T tag ts_l ws) (.adt T tag ts_l ws') := by
      simpa only [Container.build] using hc
    refine ⟨.adt T tag ts_l ws', hrel, hchange, ?_⟩
    apply Value.MemoryWf.of_subtype_layout hD hdecl hparent hm hOld hrel hchange.layout
    · exact (hparent.weak_compat hD hweak).1.toBCWF
    · simp only [Value.AnnotationsWf]
      exact ⟨(hparent.weak_compat hD hweak).1.2.2, fun u hu => (hmems' u hu).root.annotations⟩
    · intro T' tag' cons'' αs'' ts'' vs'' ηs'' ζ'' φ'' he
      cases he
      exact hctor₁
    · intro k α₀ τ₀ α τ he
      cases he
    · intro e u hg
      have hu : u ∈ vs' := by unfold Value.childAt at hg; grind
      exact hmems' u hu
  case variants =>
    intro Α Λ v v' T T_d₀ n ts ts' vs vs' V V' σ hv hv' hT₀ hlenτ₀ harity₀ hτs₀ hVV₀ hV'₀ hnone
      hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀ hcnew₀ hlen hsubs ih hm w hr hweak
    subst v; subst v'
    have hparent : Subtype D Δ Γ Α Λ (.variants T n ts vs V) (.variants T n ts' vs' V') :=
      .variants rfl rfl hT₀ hlenτ₀ harity₀ hτs₀ hVV₀ hV'₀ hnone hincl₀ hlenμ₀ hμ₀ hσ₀ hlnew₀
        hcnew₀ hlen hsubs
    have hmems : ∀ u ∈ vs, u.MemoryWf D Δ := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      exact hm.read (.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
    have hOld := hr
    rw [ToLLBC.cases_iff] at hr
    obtain ⟨ts_l, ws, rfl, hAnn, hvals⟩ := hr
    have hlenτ := hlenτ₀
    have hargs := hτs₀
    have hargList : List.Forall₂ (BC.Compat D) ts ts' :=
      List.forall₂_of_length_eq_of_get hlenτ fun i hi _ => hargs i hi
    obtain ⟨T_d, hd, -, hVF, -⟩ := hweak.2.1
    have hAnn' := header_annotations hD (hVF.variants_header hd).1 hargList hAnn
    obtain ⟨ws', hr', hc, hmems'⟩ :=
      fields_transfer (Λ := Λ) (.adt T n ts_l) hlen hvals hmems
        (fun i hi {wi} hmi hri => ih i hi hmi hri (hweak.2.2.get (List.getElem?_eq_getElem hi)))
    have hrel : ToLLBC D Δ (.variants T n ts' vs' V') (.adt T n ts_l ws') := by
      rw [ToLLBC.cases_iff]
      exact ⟨ts_l, ws', rfl, hAnn', hr'⟩
    have hchange : ValueChange D Λ (.adt T n ts_l ws) (.adt T n ts_l ws') := by
      simpa only [Container.build] using hc
    exact subtype_result hparent hD hweak hm hOld hrel hchange
      (fun {e u} hg => hmems' u (by unfold Value.childAt at hg; grind))
  case consVariants =>
    intro Α Λ v v' T T_d n ts vs vs' V hv hv' hd hn hV hnone hlen hsubs ih hm w hr hweak
    subst v; subst v'
    have hparent : Subtype D Δ Γ Α Λ (.adt T n true none ts vs [] none false) (.variants T n ts vs' V) :=
      .consVariants rfl rfl hd hn hV hnone hlen hsubs
    have hmems : ∀ u ∈ vs, u.MemoryWf D Δ := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      exact hm.read (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
    have hOld := hr
    rw [ToLLBC.cases_iff] at hr
    obtain ⟨ts_l, ws, rfl, hAnn, hvals⟩ := hr
    obtain ⟨ws', hr', hc, hmems'⟩ :=
      fields_transfer (Λ := Λ) (.adt T n ts_l) hlen hvals hmems
        (fun i hi {wi} hmi hri => ih i hi hmi hri (hweak.2.1.get (List.getElem?_eq_getElem hi)))
    have hrel : ToLLBC D Δ (.variants T n ts vs' V) (.adt T n ts_l ws') := by
      rw [ToLLBC.cases_iff]
      exact ⟨ts_l, ws', rfl, hAnn, hr'⟩
    have hchange : ValueChange D Λ (.adt T n ts_l ws) (.adt T n ts_l ws') := by
      simpa only [Container.build] using hc
    exact subtype_result hparent hD hweak hm hOld hrel hchange
      (fun {e u} hg => hmems' u (by unfold Value.childAt at hg; grind))
  case variantsCons =>
    intro Α Λ v v' T T_d n ts vs vs' V hv hv' hd hn hV hlen hsubs ih hm w hr hweak
    subst v; subst v'
    have hparent : Subtype D Δ Γ Α Λ (.variants T n ts vs V) (.adt T n true none ts vs' [] none false) :=
      .variantsCons rfl rfl hd hn hV hlen hsubs
    have hmems : ∀ u ∈ vs, u.MemoryWf D Δ := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      exact hm.read (.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
    have hOld := hr
    rw [ToLLBC.cases_iff] at hr
    obtain ⟨ts_l, ws, rfl, hAnn, hvals⟩ := hr
    obtain ⟨ws', hr', hc, hmems'⟩ :=
      fields_transfer (Λ := Λ) (.adt T n ts_l) hlen hvals hmems
        (fun i hi {wi} hmi hri => ih i hi hmi hri (hweak.2.2.get (List.getElem?_eq_getElem hi)))
    have hrel : ToLLBC D Δ (.adt T n true none ts vs' [] none false) (.adt T n ts_l ws') := by
      rw [ToLLBC.cases_iff]
      exact ⟨ts_l, ws', rfl, hAnn, hr'⟩
    have hchange : ValueChange D Λ (.adt T n ts_l ws) (.adt T n ts_l ws') := by
      simpa only [Container.build] using hc
    exact subtype_result hparent hD hweak hm hOld hrel hchange
      (fun {e u} hg => hmems' u (by unfold Value.childAt at hg; grind))
  case variantsAdt =>
    intro Α Λ v v' T T_d n ts ts' αs' σ vs vs' V hv hv' hlenτ hcompat hlen hsubs hd hα hn hex
      hσ htyped ih hm w hr hweak
    subst v; subst v'
    have hparent : Subtype D Δ Γ Α Λ (.variants T n ts vs V) (.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) ts')) ts' vs' [] none false) :=
      .variantsAdt rfl rfl hlenτ hcompat hlen hsubs hd hα hn hex hσ htyped
    have hmems : ∀ u ∈ vs, u.MemoryWf D Δ := by
      intro u hu
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hu
      exact hm.read (.fieldVariants rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl))
    have hOld := hr
    rw [ToLLBC.cases_iff] at hr
    obtain ⟨ts_l, ws, rfl, hAnn, hvals⟩ := hr
    have hargList : List.Forall₂ (BC.Compat D) ts ts' :=
      List.forall₂_of_length_eq_of_get hlenτ fun i hi _ => hcompat i hi
    obtain ⟨T_dF, -, -, hVF, -⟩ := hweak.2.1
    have hAnn' := header_annotations hD (hVF.variants_header hd).1 hargList hAnn
    obtain ⟨ws', hr', hc, hmems'⟩ :=
      fields_transfer (Λ := Λ) (.adt T n ts_l) hlen hvals hmems
        (fun i hi {wi} hmi hri => ih i hi hmi hri (hweak.2.2.get (List.getElem?_eq_getElem hi)))
    have hrel : ToLLBC D Δ (.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) ts')) ts' vs' [] none false) (.adt T n ts_l ws') := by
      rw [ToLLBC.cases_iff]
      exact ⟨ts_l, ws', rfl, hAnn', hr'⟩
    have hchange : ValueChange D Λ (.adt T n ts_l ws) (.adt T n ts_l ws') := by
      simpa only [Container.build] using hc
    exact subtype_result hparent hD hweak hm hOld hrel hchange
      (fun {e u} hg => hmems' u (by unfold Value.childAt at hg; grind))

theorem subtyped_sequence_value {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} {ts : List BC.Ty}
    (hD : D.WellFormed) (hs : subtypedValSequence D Δ Γ Α Λ v ts v')
    (hm : v.MemoryWf D Δ) {w : LLBC.Value} (hr : ToLLBC D Δ v w)
    (hweak : v.WeakWellFormed D Δ)
    (hΔc : Δ.TypesClosed := by types_closed) :
    SubtypeResult D Δ Λ v' w := by
  induction ts generalizing Λ v w with
  | nil =>
      change v = v' at hs
      subst v'
      exact ⟨w, hr, ValueChange.refl D Λ w, hm⟩
  | cons τ ts ih =>
      obtain ⟨vi, hsub, hto, -, hrest⟩ := hs
      obtain ⟨wi, hri, hci, hmi⟩ := subtype_value hsub hD (by types_closed) hm hr hweak
      obtain ⟨w', hr', hc', hm'⟩ := ih hrest hmi hri (hsub.weak_compat hD hweak).1
      exact ⟨w', hr', hci.trans hc' Finset.subset_union_left, hm'⟩

def Covers (Λ : Finset LoanId) (Ω : LLBC.Env) : Prop :=
  ∀ ℓ ∈ Ω.loans, ℓ ∈ Λ

theorem EnvContext.allowed_of_cover {C : EnvContext} {Λ : Finset LoanId} {w : LLBC.Value}
    (h : Covers Λ (C.plug w)) : C.Allowed Λ :=
  fun ℓ hℓ => h ℓ ((C.mem_loans w ℓ).mpr (Or.inl hℓ))

theorem EnvContext.cover_after {D : BC.DeclCtx} {Δ : TyVarCtx} {C : EnvContext}
    {Λ : Finset LoanId} {v : Value} {w : LLBC.Value}
    (h : C.Allowed Λ) (hr : ToLLBC D Δ v w) : Covers (Λ ∪ v.loanSet) (C.plug w) := by
  intro ℓ hℓ
  rcases (C.mem_loans w ℓ).mp hℓ with hC | hv
  · exact Finset.mem_union_left _ (h ℓ hC)
  · apply Finset.mem_union_right
    simpa only [Value.loanSet, List.mem_toFinset, hr.loans_eq] using hv

theorem envSubtypeAux_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω_r : Env} {Ω_l : LLBC.Env} (hr : EnvToLLBC D Δ Ω_r Ω_l)
    (hΔc : Δ.TypesClosed) :
    ∀ {Λ : Finset LoanId} {Ω'_r : Env}, ReorgMemory D Δ Ω_r →
      (∀ p ∈ Ω_r.bindings, p.2.WeakWellFormed D Δ) →
      EnvSubtypeAux D Δ Γ Λ Ω_r.elems Ω'_r.elems →
      ∀ before : List LLBC.EnvElem, Covers Λ ⟨before ++ Ω_l.elems⟩ →
      ∃ Ω'_l, EnvToLLBC D Δ Ω'_r Ω'_l ∧
        LLBC.Reorg D ⟨before ++ Ω_l.elems⟩ ⟨before ++ Ω'_l.elems⟩ ∧ ReorgMemory D Δ Ω'_r := by
  induction hr with
  | empty hΩ hΛ =>
      intro Λ Ω'_r hm hweak hs before hc
      subst hΩ; subst hΛ
      obtain ⟨es, U'⟩ := Ω'_r
      cases es with
      | nil => exact ⟨LLBC.Env.empty, .empty rfl rfl, .refl rfl, hm.withUp U'⟩
      | cons e es => simp [EnvSubtypeAux] at hs
  | @frame Ω_r Ω_tail Ω_l Ω_tail_l hΩ hΛ hr ih =>
      intro Λ Ω'_r hm hweak hs before hc
      subst hΩ; subst hΛ
      obtain ⟨es, U'⟩ := Ω'_r
      cases es with
      | nil => simp [EnvSubtypeAux, Env.pushFrame] at hs
      | cons e es =>
          cases e with
          | binding b v => simp [EnvSubtypeAux, Env.pushFrame] at hs
          | frame =>
              simp only [Env.pushFrame, EnvSubtypeAux] at hs
              have hm₀ := hm.of_pushFrame
              have hw₀ : ∀ p ∈ Ω_tail.bindings, p.2.WeakWellFormed D Δ := by
                simpa only [Env.bindings, Env.pushFrame, List.filterMap_cons] using hweak
              have hc₀ : Covers Λ ⟨(before ++ [LLBC.EnvElem.frame]) ++ Ω_tail_l.elems⟩ := by
                simpa only [LLBC.Env.pushFrame, List.append_assoc, List.cons_append, List.nil_append] using hc
              obtain ⟨Ω'_tail_l, hrel, heval, hmem⟩ :=
                ih (Ω'_r := ⟨es, U'⟩) hm₀ hw₀ hs (before ++ [.frame]) hc₀
              refine ⟨Ω'_tail_l.pushFrame, .frame rfl rfl hrel, ?_, hmem.pushFrame⟩
              simpa only [LLBC.Env.pushFrame, List.append_assoc, List.cons_append, List.nil_append] using heval
  | @binding Ω_r Ω_tail Ω_l Ω_tail_l b v w hΩ hΛ hv hr ih =>
      intro Λ Ω'_r hm hweak hs before hc
      subst hΩ; subst hΛ
      obtain ⟨es, U'⟩ := Ω'_r
      cases es with
      | nil => simp [EnvSubtypeAux] at hs
      | cons e es =>
          cases e with
          | frame => simp [EnvSubtypeAux] at hs
          | binding b' v' =>
              simp only [EnvSubtypeAux] at hs
              obtain ⟨hb, hsub, hrest⟩ := hs
              subst b'
              have hmv := hm.binding (b := b) (v := v) (by simp [Env.bindings])
              have hwv := hweak (b, v) (by simp [Env.bindings])
              have hwTail : ∀ p ∈ Ω_tail.bindings, p.2.WeakWellFormed D Δ := by
                intro p hp
                exact hweak p (by simp [Env.bindings] at hp ⊢; exact Or.inr hp)
              obtain ⟨w', hrel, hchange, hmem⟩ := subtype_value hsub hm.declsWf (by types_closed) hmv hv hwv
              let C : EnvContext := ⟨before, b, .hole, Ω_tail_l.elems⟩
              have hallowed : C.Allowed Λ := by
                apply EnvContext.allowed_of_cover (w := w)
                simpa only [C, EnvContext.plug, ValueContext.plug, LLBC.Env.cons] using hc
              have hfirst := hchange.contextual C hallowed
              have hcover : Covers (Λ ∪ v'.loanSet)
                  ⟨(before ++ [LLBC.EnvElem.binding b w']) ++ Ω_tail_l.elems⟩ := by
                simpa only [C, EnvContext.plug, ValueContext.plug, List.append_assoc,
                  List.cons_append, List.nil_append] using C.cover_after hallowed hrel
              obtain ⟨Ω'_tail_l, hrestRel, hrestEval, hrestMem⟩ :=
                ih (Ω'_r := ⟨es, U'⟩) hm.tail hwTail hrest (before ++ [.binding b w']) hcover
              refine ⟨Ω'_tail_l.cons b w', .binding rfl rfl hrel hrestRel, ?_, hrestMem.cons b hmem⟩
              have hfirst' : LLBC.Reorg D ⟨before ++ (Ω_tail_l.cons b w).elems⟩
                  ⟨(before ++ [LLBC.EnvElem.binding b w']) ++ Ω_tail_l.elems⟩ := by
                simpa only [C, EnvContext.plug, ValueContext.plug, LLBC.Env.cons,
                  List.append_assoc, List.cons_append, List.nil_append] using hfirst
              have hrest' : LLBC.Reorg D ⟨(before ++ [LLBC.EnvElem.binding b w']) ++ Ω_tail_l.elems⟩
                  ⟨before ++ (Ω'_tail_l.cons b w').elems⟩ := by
                simpa only [LLBC.Env.cons, List.append_assoc, List.cons_append, List.nil_append] using hrestEval
              exact hfirst'.trans hrest'

theorem envSubtype_transfer {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω_r Ω'_r : Env} {Ω_l : LLBC.Env}
    (hm : ReorgMemory D Δ Ω_r) (hs : EnvSubtype D Δ Γ Ω_r Ω'_r)
    (hr : EnvToLLBC D Δ Ω_r Ω_l)
    (hweak : ∀ p ∈ Ω_r.bindings, p.2.WeakWellFormed D Δ)
    (hΔc : Δ.TypesClosed := by types_closed) :
    ∃ Ω'_l, LLBC.Reorg D Ω_l Ω'_l ∧ EnvToLLBC D Δ Ω'_r Ω'_l ∧ ReorgMemory D Δ Ω'_r := by
  have hc : Covers Ω_r.loanSet Ω_l := by
    intro ℓ hℓ
    simpa only [Env.loanSet, List.mem_toFinset, hr.loans_eq] using hℓ
  obtain ⟨Ω'_l, hrel, heval, hmem⟩ := envSubtypeAux_transfer hr (by types_closed) hm hweak hs.1 [] hc
  exact ⟨Ω'_l, heval, hrel, hmem⟩

end BorrowCheck.LLBCA.SubtypingSimulation

end
