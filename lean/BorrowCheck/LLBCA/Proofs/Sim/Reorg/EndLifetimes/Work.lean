import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Initialize
import BorrowCheck.LLBCA.Proofs.Typing.TransportSubtypeBackward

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

theorem ToBC.sizeOf_le_transportWork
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
  | pair hv hτ h₀ h₁ ih₀ ih₁ =>
      subst hv
      subst hτ
      simp only [Value.transportWork,
        BC.Value.pair.sizeOf_spec]
      omega
  | mutLoan hv hτ =>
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
  | shrLoan hv hto hτ ih =>
      subst hv
      subst hτ
      simp only [Value.transportWork,
        BC.Value.shrLoan.sizeOf_spec]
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
    (v : Value) (P : BC.PathElems) : Option Nat :=
  match P with
  | [] => some v.transportWork
  | e :: P =>
      match v, e with
      | .box v, .deref => v.transportWorkAt P
      | .mutBorrow _ _ _ _ v, .deref => v.transportWorkAt P
      | .deadMutBorrow _ _ _ (some v), .bot =>
          v.transportWorkAt P
      | .deadShrBorrow _ _ (some v), .bot =>
          v.transportWorkAt P
      | .virtualMutLoan _ _ v _ _, .loan =>
          v.transportWorkAt P
      | .fakeMutLoan _ v, .loan => v.transportWorkAt P
      | .bot (some v) _, .bot => v.transportWorkAt P
      | .shrLoan _ _ v, .loan => v.transportWorkAt P
      | .pair v₀ _, .fst => v₀.transportWorkAt P
      | .pair _ v₁, .snd => v₁.transportWorkAt P
      | _, _ => none

private theorem Read.transportWorkAt
    {v old : Value} {P : BC.PathElems}
    (h : Read v P old) :
    v.transportWorkAt P = some old.transportWork := by
  induction h with
  | base hP hv =>
      subst hP
      subst hv
      simp [Value.transportWorkAt]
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
  | fieldFst hv hP hinner ih =>
      subst hv
      subst hP
      exact ih
  | fieldSnd hv hP hinner ih =>
      subst hv
      subst hP
      exact ih

private theorem Write.transportWork_balance
    {v new out : Value} {P : BC.PathElems}
    (h : Write v P new out) :
    out.transportWork + (v.transportWorkAt P).getD 0 =
      v.transportWork + new.transportWork := by
  induction h with
  | base hP hout =>
      subst hP
      subst hout
      simp [Value.transportWorkAt, Nat.add_comm]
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
  | fieldFst hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.transportWork, Value.transportWorkAt]
      omega
  | fieldSnd hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      simp only [Value.transportWork, Value.transportWorkAt]
      omega

theorem Value.transportWork_write_balance
    {v old new out : Value} {P : BC.PathElems}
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

theorem Env.transportWork_update_balance
    {Ω : Env} {i : Nat} {b : TypedBinder} {old new : Value}
    (hget : Ω.bindings[i]? = some (b, old)) :
    (Ω.update i new).transportWork + old.transportWork =
      Ω.transportWork + new.transportWork := by
  cases Ω with
  | mk bindings =>
      unfold Env.update Env.transportWork
      simp only [hget]
      exact transportWorkSum_set_balance hget

theorem Env.transportWork_write_balance
    {Ω Ω' : Env} {π : BC.Path} {old new : Value}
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
