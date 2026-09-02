module

public import BorrowCheck.LLBCA.Proofs.Typing.TransportSubtypeBackward

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem latestFuture_size_le_work
    (τ_f : BC.Value) (τs : List BC.Value) :
    sizeOf (latestFuture τ_f τs) ≤
      bcValueWork τ_f + bcListWork τs := by
  induction τs generalizing τ_f with
  | nil =>
      simp [latestFuture, bcValueWork, bcListWork]
      omega
  | cons τ τs ih =>
      simp only [latestFuture, bcListWork]
      have h := ih τ
      omega

private theorem bcList_size_le_work (τs : List BC.Value) :
    sizeOf τs ≤ bcListWork τs + 1 := by
  induction τs with
  | nil => simp [bcListWork]
  | cons τ τs ih =>
      simp only [List.cons.sizeOf_spec, bcListWork, bcValueWork]
      omega

private theorem tuple_size_le_transportWork
    {vs : List Value} {τs : List BC.Value}
    (hlen : vs.length = τs.length)
    (hcomponents : ∀ i (hi : i < vs.length),
      sizeOf τs[i] ≤ vs[i].transportWork) :
    sizeOf (BC.Value.tuple τs) ≤
      (Value.tuple vs).transportWork := by
  induction vs generalizing τs with
  | nil =>
      cases τs with
      | nil => simp [Value.transportWork, Values.transportWork]
      | cons τ τs => simp at hlen
  | cons v vs ih =>
      cases τs with
      | nil => simp at hlen
      | cons τ τs =>
          have hlenTail : vs.length = τs.length := by
            simpa using hlen
          have hhead : sizeOf τ ≤ v.transportWork := by
            convert hcomponents 0 (by simp) using 1 <;>
              simp only [List.getElem_cons_zero]
          have htail : ∀ i (hi : i < vs.length)
              (hiτ : i < τs.length),
              sizeOf (τs.get ⟨i, hiτ⟩) ≤ vs[i].transportWork := by
            intro i hi hiτ
            convert hcomponents (i + 1)
              (by simpa using Nat.succ_lt_succ hi) using 1 <;>
              simp only [List.get_eq_getElem, List.getElem_cons_succ]
          have hrest := ih hlenTail
            (fun i hi => htail i hi (by omega))
          simp only [Value.transportWork,
            BC.Value.tuple.sizeOf_spec] at hrest
          simp only [Value.transportWork, Values.transportWork,
            BC.Value.tuple.sizeOf_spec, List.cons.sizeOf_spec,
            List.length_cons]
          omega

private theorem ToBC.sizeOf_le_transportWork
    {v : Value} {τ : BC.Value} (h : ToBC v τ) :
    sizeOf τ ≤ v.transportWork := by
  induction h with
  | lit hv hτ =>
      subst hv
      subst hτ
      rename_i lv
      cases lv with
      | bool b =>
          simp [Value.transportWork, BC.Literal.Val.toType,
            BC.Literal.Val.ty]
      | u32 n =>
          simp [Value.transportWork, BC.Literal.Val.toType,
            BC.Literal.Val.ty]
          omega
      | i32 n =>
          simp [Value.transportWork, BC.Literal.Val.toType,
            BC.Literal.Val.ty]
          omega
  | var hv hτ =>
      subst hv
      subst hτ
      simp [Value.transportWork, BC.Value.var.sizeOf_spec]
  | tuple hv hτ hlen htos ih =>
      subst hv
      subst hτ
      exact tuple_size_le_transportWork hlen ih
  | adt hv hτ =>
      subst hv
      subst hτ
      rename_i T n? αs τs vs
      have hτs := bcList_size_le_work τs
      simp only [Value.transportWork, BC.Value.adt.sizeOf_spec]
      omega
  | cons hv hlen htos hτ ih =>
      subst hv
      subst hτ
      rename_i T n αs τs vs μs
      have hτs := bcList_size_le_work τs
      have hfields := tuple_size_le_transportWork hlen ih
      simp only [Value.transportWork,
        BC.Value.tuple.sizeOf_spec] at hfields
      simp only [Value.transportWork, BC.Value.cons.sizeOf_spec,
        Option.some.sizeOf_spec]
      omega
  | mutLoanVisible hv hτ =>
      /- ToBc-MutLoan-Visible: the BC image is the latest future view wrapped in a
         BC mutable loan, so it costs two units more than the view itself. -/
      subst hv
      subst hτ
      rename_i ℓ α₀ α τ_f τs
      have hlatest :=
        latestFuture_size_le_work τ_f τs
      have hα₀pos : 0 < sizeOf α₀ := by
        cases α₀
        simp
        omega
      simp only [bcValueWork] at hlatest
      simp only [Value.transportWork, bcValueWork,
        BC.Value.mutLoan.sizeOf_spec]
      simp
      omega
  | mutLoanHidden hv hτ =>
      /- ToBc-MutLoan-Hidden: the BC image is the latest future view itself, with
         no loan wrapper, so the bound is immediate. -/
      subst hv
      subst hτ
      rename_i ℓ α₀ α τ_f τs
      have hlatest :=
        latestFuture_size_le_work τ_f τs
      simp only [bcValueWork] at hlatest
      simp only [Value.transportWork, bcValueWork]
      omega
  | mutBorrow hv hto hτ ih =>
      subst hv
      subst hτ
      simp only [Value.transportWork,
        BC.Value.mutBorrow.sizeOf_spec]
      omega
  | deadMutBorrow hv hτ =>
      subst hv
      subst hτ
      rename_i α τ_p τ_c inner
      cases inner with
      | none =>
          simp [Value.transportWork,
            BC.Value.mutBorrow.sizeOf_spec]
      | some v =>
          simp [Value.transportWork,
            BC.Value.mutBorrow.sizeOf_spec]
  | cyclicMutLoanVisible hv hτ =>
      /- ToBc-CyclicMutLoan-Visible mirrors the concrete visible case, but a
         cyclic loan's current lifetime is already optional, so no extra unit is
         needed for the `some` wrapper. -/
      subst hv
      subst hτ
      rename_i ℓ α τ_f τs
      have hlatest := latestFuture_size_le_work τ_f τs
      simp only [bcValueWork] at hlatest
      simp only [Value.transportWork, bcValueWork,
        BC.Value.mutLoan.sizeOf_spec]
      omega
  | cyclicMutLoanHidden hv hτ =>
      /- ToBc-CyclicMutLoan-Hidden: the BC image is the latest future view
         itself, so the bound is immediate. -/
      subst hv
      subst hτ
      rename_i ℓ α τ_f τs
      have hlatest := latestFuture_size_le_work τ_f τs
      simp only [bcValueWork] at hlatest
      simp only [Value.transportWork, bcValueWork]
      omega
  | cyclicMutBorrow hv hτ =>
      /- ToBc-CyclicMutBorrow: BC sees the stored lifetime and the two stored
         types, all of which the cyclic borrow charges for directly. -/
      subst hv
      subst hτ
      rename_i ℓ β τ_p τ_c v_c
      simp only [Value.transportWork,
        BC.Value.mutBorrow.sizeOf_spec]
      omega
  | virtualMutLoan hv hτ =>
      subst hv
      subst hτ
      rename_i α₀ α v τ_f τs
      have hlatest :=
        latestFuture_size_le_work τ_f τs
      have hα₀pos : 0 < sizeOf α₀ := by
        cases α₀
        simp
        omega
      simp only [bcValueWork] at hlatest
      simp only [Value.transportWork, bcValueWork,
        BC.Value.mutLoan.sizeOf_spec]
      simp
      omega
  | fakeMutLoan hv hto hτ ih =>
      subst hv
      subst hτ
      simp only [Value.transportWork,
        BC.Value.mutLoan.sizeOf_spec]
      omega
  | shrLoanVisible hv hto hτ ih =>
      subst hv
      subst hτ
      simp only [Value.transportWork,
        BC.Value.shrLoan.sizeOf_spec]
      omega
  | shrLoanHidden hv hto hτ ih =>
      /- ToBc-SharedLoan-Hidden: the BC image is that of the inner value, so it
         costs strictly less than the loan itself. -/
      subst hv
      subst hτ
      simp only [Value.transportWork]
      omega
  | shrBorrow hv hτ =>
      subst hv
      subst hτ
      simp [Value.transportWork,
        BC.Value.shrBorrow.sizeOf_spec]
      omega
  | deadShrBorrow hv hτ =>
      subst hv
      subst hτ
      rename_i α τ_b inner
      cases inner with
      | none =>
          simp [Value.transportWork,
            BC.Value.shrBorrow.sizeOf_spec]
      | some v =>
          simp [Value.transportWork,
            BC.Value.shrBorrow.sizeOf_spec]
  | box hv hto hτ ih =>
      subst hv
      subst hτ
      simp only [Value.transportWork,
        BC.Value.box.sizeOf_spec]
      omega
  | bot hv hτ =>
      subst hv
      subst hτ
      rename_i inner τ
      cases inner with
      | none =>
          simp [Value.transportWork,
            BC.Value.bot.sizeOf_spec]
      | some v =>
          simp [Value.transportWork,
            BC.Value.bot.sizeOf_spec]

noncomputable def Value.endingWork (v : Value) : Nat :=
  v.transportWork + sizeOf v.toBC

noncomputable def Env.transportWork (Ω : Env) : Nat :=
  (Ω.bindings.map fun p => p.2.transportWork).sum

private noncomputable def Value.transportWorkAt
    (v : Value) (P : PathElems) : Option Nat :=
  match P with
  | [] => some v.transportWork
  | e :: P =>
      match v, e with
      | .var _ v, .var => v.transportWorkAt P
      | .box v, .deref => v.transportWorkAt P
      | .mutBorrow _ _ _ _ v, .deref => v.transportWorkAt P
      | .deadMutBorrow _ _ _ (some v), .bot =>
          v.transportWorkAt P
      | .deadShrBorrow _ _ (some v), .bot =>
          v.transportWorkAt P
      | .cyclicMutBorrow _ _ _ _ v, .cycle =>
          v.transportWorkAt P
      | .virtualMutLoan _ _ v _ _, .loan =>
          v.transportWorkAt P
      | .fakeMutLoan _ v, .loan => v.transportWorkAt P
      | .bot (some v) _, .bot => v.transportWorkAt P
      | .shrLoan _ _ _ v, .loan => v.transportWorkAt P
      | .tuple vs, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.transportWorkAt P
      | .adt _ _ _ _ _ vs, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.transportWorkAt P
      | _, _ => none

private theorem Read.transportWorkAt
    {v old : Value} {P : PathElems}
    (h : Read v P old) :
    v.transportWorkAt P = some old.transportWork := by
  induction h with
  | base hP hv =>
      subst hP
      subst hv
      simp [Value.transportWorkAt]
  | var hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | derefBox hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | derefMutBorrow hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | deadMutBorrow hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | deadShrBorrow hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | cyclicMutBorrow hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | virtualMutLoan hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | fakeMutLoan hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | bot hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | shrLoan hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | fieldTuple hv hlookup hP hinner ih =>
      subst hv
      subst hP
      simp only [Value.transportWorkAt, hlookup]
      exact ih
  | fieldAdt hv hlookup hP hinner ih =>
      subst hv
      subst hP
      simp only [Value.transportWorkAt, hlookup]
      exact ih

private theorem Values.transportWork_set_balance :
    ∀ {vs : List Value} {i : Nat} {old new : Value},
      vs[i]? = some old →
      Values.transportWork (vs.set i new) + old.transportWork =
        Values.transportWork vs + new.transportWork := by
  intro vs
  induction vs with
  | nil =>
      intro i
      simp
  | cons v vs ih =>
      intro i old new hget
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst v
          simp only [List.set_cons_zero, Values.transportWork]
          ac_rfl
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ, Values.transportWork]
          have hbalance := ih (new := new) hget
          omega

private theorem Write.transportWork_balance
    {v new out : Value} {P : PathElems}
    (h : Write v P new out) :
    out.transportWork + (v.transportWorkAt P).getD 0 =
      v.transportWork + new.transportWork := by
  induction h with
  | base hP hout =>
      subst hP
      subst hout
      simp [Value.transportWorkAt, Nat.add_comm]
  | var hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.transportWork, Value.transportWorkAt]
      omega
  | derefBox hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.transportWork, Value.transportWorkAt]
      omega
  | derefMutBorrow hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.transportWork, Value.transportWorkAt]
      omega
  | deadMutBorrow hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.transportWork, Value.transportWorkAt]
      omega
  | deadShrBorrow hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.transportWork, Value.transportWorkAt]
      omega
  | cyclicMutBorrow hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.transportWork, Value.transportWorkAt]
      omega
  | virtualMutLoan hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.transportWork, Value.transportWorkAt]
      omega
  | fakeMutLoan hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.transportWork, Value.transportWorkAt]
      omega
  | bot hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.transportWork, Value.transportWorkAt]
      omega
  | shrLoan hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.transportWork, Value.transportWorkAt]
      omega
  | @fieldTuple _ _ _ old replacement vs i projs Pi
      hv hlookup hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.transportWork, Value.transportWorkAt, hlookup]
      have hlist := Values.transportWork_set_balance
        (new := replacement) hlookup
      have hlenSet : (vs.set i replacement).length = vs.length :=
        List.length_set
      omega
  | @fieldAdt _ _ _ old replacement T n? cns αs τs vs i projs Pi
      hv hlookup hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.transportWork, Value.transportWorkAt, hlookup]
      have hlist := Values.transportWork_set_balance
        (new := replacement) hlookup
      have hlenSet : (vs.set i replacement).length = vs.length :=
        List.length_set
      omega

private theorem Value.transportWork_write_balance
    {v old new out : Value} {P : PathElems}
    (hread : Read v P old) (hwrite : Write v P new out) :
    out.transportWork + old.transportWork =
      v.transportWork + new.transportWork := by
  have hbalance := hwrite.transportWork_balance
  rw [hread.transportWorkAt] at hbalance
  exact hbalance

private theorem transportWorkSum_set_balance :
    ∀ {bindings : List (TypedBinder × Value)}
      {i : Nat} {b : TypedBinder} {old new : Value},
      bindings[i]? = some (b, old) →
      ((bindings.set i (b, new)).map
          fun p => p.2.transportWork).sum +
          old.transportWork =
        (bindings.map fun p => p.2.transportWork).sum +
          new.transportWork := by
  intro bindings
  induction bindings with
  | nil =>
      intro i
      simp
  | cons p ps ih =>
      intro i b old new hget
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero,
            Option.some.injEq] at hget
          subst p
          simp
          omega
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          simp only [List.set_cons_succ, List.map_cons,
            List.sum_cons]
          have hbalance := ih (new := new) hget
          omega

private theorem Env.transportWork_update_balance
    {Ω : Env} {i : Nat} {b : TypedBinder} {old new : Value}
    (hget : Ω.bindings[i]? = some (b, old)) :
    (Ω.update i new).transportWork + old.transportWork =
      Ω.transportWork + new.transportWork := by
  cases Ω with
  | mk bindings =>
      unfold Env.update Env.transportWork
      simp only [hget]
      exact transportWorkSum_set_balance hget

private theorem Env.transportWork_write_balance
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (hread : EnvRead Ω π old)
    (hwrite : EnvWrite Ω π new Ω') :
    Ω'.transportWork + old.transportWork =
      Ω.transportWork + new.transportWork := by
  cases hread with
  | base hlook hread =>
      cases hwrite with
      | @base root root' hlook' hwrite hΩ =>
          have hroot := Option.some.inj (hlook.symm.trans hlook')
          subst hroot
          subst Ω'
          obtain ⟨b, hget, hvalue⟩ :=
            Option.map_eq_some_iff.mp hlook
          subst hvalue
          have hupdate := Env.transportWork_update_balance
            (new := root') hget
          have hvalueBalance :=
            Value.transportWork_write_balance hread hwrite
          omega

end BorrowCheck.LLBCA

end
