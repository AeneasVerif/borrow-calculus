module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.TargetSupport

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem latestFuture_size_le_work
    (τ_f : BC.Ty) (τs : List BC.Ty) :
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

private theorem bcList_size_le_work (τs : List BC.Ty) :
    sizeOf τs ≤ bcListWork τs + 1 := by
  induction τs with
  | nil => simp [bcListWork]
  | cons τ τs ih =>
      simp only [List.cons.sizeOf_spec, bcListWork, bcValueWork]
      omega

private theorem tuple_size_le_transportWork
    {vs : List Value} {τs : List BC.Ty}
    (hlen : vs.length = τs.length)
    (hcomponents : ∀ i (hi : i < vs.length),
      sizeOf τs[i] ≤ vs[i].transportWork) :
    sizeOf (BC.Ty.tuple τs) ≤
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
            exact hcomponents 0 (by simp)
          have htail : ∀ i (hi : i < vs.length)
              (hiτ : i < τs.length),
              sizeOf (τs.get ⟨i, hiτ⟩) ≤ vs[i].transportWork := by
            intro i hi hiτ
            exact hcomponents (i + 1) (by simpa using Nat.succ_lt_succ hi)
          have hrest := ih hlenTail
            (fun i hi => htail i hi (by omega))
          simp only [Value.transportWork,
            BC.Ty.tuple.sizeOf_spec] at hrest
          simp only [Value.transportWork, Values.transportWork,
            BC.Ty.tuple.sizeOf_spec, List.cons.sizeOf_spec,
            List.length_cons]
          omega

private theorem sizeOf_coe_opt_le (α : Option Lifetime) :
    sizeOf (α : Option BC.LftVar) ≤ 3 * sizeOf α ∧
      sizeOf (BC.LftVar.ofOpt α) ≤ 3 * sizeOf α := by
  cases α with
  | none => simp [BC.LftVar.ofOpt]
  | some a => simp [BC.LftVar.ofOpt]; omega

private theorem sizeOf_coe_list_le (αs : List (Option Lifetime)) :
    sizeOf (αs : List (Option BC.LftVar)) ≤ 3 * sizeOf αs := by
  induction αs with
  | nil => simp
  | cons α αs ih =>
      have h := (sizeOf_coe_opt_le α).2
      show sizeOf (BC.LftVar.ofOpt α :: (αs : List (Option BC.LftVar))) ≤ 3 * sizeOf (α :: αs)
      simp only [List.cons.sizeOf_spec] at ih ⊢
      omega

private theorem sizeOf_coe_lft_le (α : Lifetime) :
    sizeOf ((some α : Option Lifetime) : Option BC.LftVar) ≤ 3 * sizeOf α ∧
      sizeOf (some (BC.LftVar.free α)) ≤ 3 * sizeOf α ∧
      sizeOf (BC.LftVar.free α) ≤ 3 * sizeOf α ∧
      sizeOf (BC.LftVar.ofOpt (some α)) ≤ 3 * sizeOf α := by
  cases α
  simp [BC.LftVar.ofOpt]
  omega

private theorem literal_toBC_size_le (lv : Literal) : sizeOf lv.toBC ≤ sizeOf lv := by
  cases lv with
  | mk transparent lit =>
      cases transparent with
      | true => simp [Literal.toBC]
      | false =>
          cases lit with
          | bool b => simp [Literal.toBC, BC.Literal.Val.ty]
          | int τ_int n => simp [Literal.toBC, BC.Literal.Val.ty]; omega

private theorem sizeOf_set_le {α : Type} [SizeOf α] :
    ∀ (l : List α) (n : Nat) (x : α), sizeOf (l.set n x) ≤ sizeOf l + sizeOf x
  | [], _, _ => by simp
  | a :: l, 0, x => by simp only [List.set_cons_zero, List.cons.sizeOf_spec]; omega
  | a :: l, n + 1, x => by
      have := sizeOf_set_le l n x
      simp only [List.set_cons_succ, List.cons.sizeOf_spec]
      omega

private theorem ToBC.sizeOf_le_transportWork
    {v : Value} {τ : BC.Ty} (h : v.toBC = τ) :
    sizeOf τ ≤ v.transportWork := by
  subst τ
  induction hsize : sizeOf v using Nat.strong_induction_on generalizing v with
  | h n ih =>
      cases v with
      | fnPtr f τs τ_fn =>
          simp only [Value.toBC, Value.transportWork, bcValueWork]
          omega
      | lit q lv =>
          have hl := literal_toBC_size_le lv
          cases q with
          | none =>
              simpa only [Value.toBC, Value.transportWork, BC.Ty.lit.sizeOf_spec,
                Nat.add_le_add_iff_left] using hl
          | some tag =>
              obtain ⟨s, visible⟩ := tag
              cases visible with
              | false =>
                  simp only [Value.toBC, Value.transportWork, BC.Ty.lit.sizeOf_spec]
                  omega
              | true =>
                  simp only [Value.toBC, Value.transportWork, BC.Ty.symbolic.sizeOf_spec]
                  omega
      | ifThenElse s b inner τ_i_0 τ =>
          have hi := ih (sizeOf inner) (by simp at hsize; omega) rfl
          cases b with
          | true =>
              simp only [Value.toBC, ↓reduceIte, Value.transportWork,
                BC.Ty.ifThenElse.sizeOf_spec]
              omega
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, Value.transportWork,
                BC.Ty.ifThenElse.sizeOf_spec]
              omega
      | var name inner =>
          simp [Value.toBC, Value.transportWork, BC.Ty.var.sizeOf_spec]
      | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
          have hα₀s := sizeOf_coe_lft_le α₀
          have hαs := sizeOf_coe_opt_le α
          have hβ₀s := sizeOf_coe_lft_le β₀
          have hβs := sizeOf_coe_opt_le β
          have hc := ih (sizeOf c) (by simp at hsize; omega) (v := c) rfl
          have hf := latestFuture_size_le_work f ts
          simp only [bcValueWork] at hf
          have hpos : 0 < sizeOf β₀ := by cases β₀; simp; omega
          cases res with
          | false =>
              cases vis with
              | false =>
                  simp only [Value.toBC, Value.transportWork, bcValueWork]
                  omega
              | true =>
                  simp only [Value.toBC, Value.transportWork, BC.Ty.mutLoan.sizeOf_spec,
                    bcValueWork]
                  omega
          | true =>
              simp only [Value.toBC, Value.transportWork, BC.Ty.resLoan.sizeOf_spec,
                bcValueWork]
              omega
      | resBorrow res_b ℓ α₀ α p ts β₀ β f =>
          have hα₀s := sizeOf_coe_lft_le α₀
          have hαs := sizeOf_coe_lft_le α
          have hβ₀s := sizeOf_coe_lft_le β₀
          have hβs := sizeOf_coe_opt_le β
          have hp := latestFuture_size_le_work p ts
          simp only [bcValueWork] at hp
          cases res_b with
          | false =>
              simp only [Value.toBC, Value.transportWork, BC.Ty.mutBorrow.sizeOf_spec,
                bcValueWork]
              omega
          | true =>
              simp only [Value.toBC, Value.transportWork, BC.Ty.resBorrow.sizeOf_spec,
                Option.some.sizeOf_spec, bcValueWork]
              omega
      | activatedResLoan α p c β f inner =>
          have hαs := sizeOf_coe_opt_le α
          have hβs := sizeOf_coe_opt_le β
          simp only [Value.toBC, Value.transportWork, BC.Ty.resLoan.sizeOf_spec]
          omega
      | activatedResBorrow α p β f inner =>
          have hαs := sizeOf_coe_opt_le α
          have hβs := sizeOf_coe_opt_le β
          simp only [Value.toBC, Value.transportWork, BC.Ty.resBorrow.sizeOf_spec]
          omega
      | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
          have hβ₀s := sizeOf_coe_lft_le β₀
          have hβs := sizeOf_coe_lft_le β
          have hf := latestFuture_size_le_work f ts
          have hpos : 0 < sizeOf β₀ := by cases β₀; simp; omega
          cases vis with
          | false => simp only [Value.toBC, Value.transportWork]; omega
          | true =>
              simp only [Value.toBC, Value.transportWork, BC.Ty.mutLoan.sizeOf_spec,
                Option.some.sizeOf_spec]
              omega
      | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
          have hβ₀s := sizeOf_coe_lft_le β₀
          have hβs := sizeOf_coe_opt_le β
          have hp := latestFuture_size_le_work p ts
          simp only [bcValueWork] at hp
          simp only [Value.toBC, Value.transportWork, BC.Ty.mutBorrow.sizeOf_spec, bcValueWork]
          omega
      | tuple vs =>
          simp only [Value.toBC]
          apply tuple_size_le_transportWork (by simp)
          intro i hi
          rw [List.getElem_map]
          exact ih (sizeOf vs[i]) (by
            have hlt := Value.getElem_size_lt vs i hi
            omega) rfl
      | mutLoan vis ℓ α₀ α τ_f τs =>
          have hα₀s := sizeOf_coe_lft_le α₀
          have hαs := sizeOf_coe_lft_le α
          have hf := latestFuture_size_le_work τ_f τs
          have hα₀pos : 0 < sizeOf α₀ := by cases α₀; simp; omega
          cases vis with
          | false =>
              simp only [Value.toBC, Value.transportWork]
              omega
          | true =>
              simp only [Value.toBC, Value.transportWork,
                BC.Ty.mutLoan.sizeOf_spec]
              omega
      | mutBorrow ℓ α₀ α τ_p₀ τ_p inner =>
          have hα₀s := sizeOf_coe_lft_le α₀
          have hαs := sizeOf_coe_opt_le α
          have hi := ih (sizeOf inner) (by
            simp only [Value.mutBorrow.sizeOf_spec] at hsize
            omega) rfl
          simp only [Value.toBC, Value.transportWork, BC.Ty.mutBorrow.sizeOf_spec]
          omega
      | deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c inner =>
          have hαs := sizeOf_coe_opt_le α
          cases inner with
          | none =>
              simp only [Value.toBC, Value.transportWork, BC.Ty.mutBorrow.sizeOf_spec]
              omega
          | some w =>
              simp only [Value.toBC, Value.transportWork, BC.Ty.mutBorrow.sizeOf_spec]
              omega
      | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
          have hαs := sizeOf_coe_opt_le α
          have hf := latestFuture_size_le_work τ_f τs
          cases vis with
          | false =>
              simp only [Value.toBC, Value.transportWork]
              omega
          | true =>
              simp only [Value.toBC, Value.transportWork, BC.Ty.mutLoan.sizeOf_spec]
              omega
      | cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c inner =>
          have hαs := sizeOf_coe_opt_le α
          simp only [Value.toBC, Value.transportWork, BC.Ty.mutBorrow.sizeOf_spec]
          omega
      | pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c inner =>
          have hα₀pos : 0 < sizeOf α₀ := by cases α₀; simp; omega
          have hβs := sizeOf_coe_opt_le β_c
          simp only [Value.toBC, Value.transportWork, BC.Ty.mutBorrow.sizeOf_spec]
          omega
      | virtualMutLoan α₀ α inner τ_f τs =>
          have hα₀s := sizeOf_coe_lft_le α₀
          have hαs := sizeOf_coe_lft_le α
          have hf := latestFuture_size_le_work τ_f τs
          have hα₀pos : 0 < sizeOf α₀ := by cases α₀; simp; omega
          simp only [Value.toBC, Value.transportWork, BC.Ty.mutLoan.sizeOf_spec,
            Option.some.sizeOf_spec]
          omega
      | fakeMutLoan α inner =>
          have hαs := sizeOf_coe_opt_le α
          have hi := ih (sizeOf inner) (by
            simp only [Value.fakeMutLoan.sizeOf_spec] at hsize
            omega) rfl
          simp only [Value.toBC, Value.transportWork, BC.Ty.mutLoan.sizeOf_spec]
          omega
      | shrLoan vis ℓ α inner =>
          have hαs := sizeOf_coe_opt_le α
          have hi := ih (sizeOf inner) (by
            simp only [Value.shrLoan.sizeOf_spec] at hsize
            omega) rfl
          cases vis with
          | false =>
              simp only [Value.toBC, Value.transportWork]
              omega
          | true =>
              simp only [Value.toBC, Value.transportWork, BC.Ty.shrLoan.sizeOf_spec]
              omega
      | shrBorrow ℓ α₀ τ₀ α τ =>
          have hα₀s := sizeOf_coe_lft_le α₀
          have hαs := sizeOf_coe_opt_le α
          simp only [Value.toBC, Value.transportWork, BC.Ty.shrBorrow.sizeOf_spec]
          omega
      | deadShrBorrow α τ₀ τ inner =>
          have hαs := sizeOf_coe_opt_le α
          cases inner with
          | none =>
              simp only [Value.toBC, Value.transportWork, BC.Ty.shrBorrow.sizeOf_spec]
              omega
          | some w =>
              simp only [Value.toBC, Value.transportWork, BC.Ty.shrBorrow.sizeOf_spec]
              omega
      | box inner =>
          have hi := ih (sizeOf inner) (by
            simp only [Value.box.sizeOf_spec] at hsize
            omega) rfl
          simp only [Value.toBC, Value.transportWork, BC.Ty.box.sizeOf_spec]
          omega
      | adt T index flag αs τs vs =>
          have htypes := bcList_size_le_work τs
          cases flag with
          | false =>
              cases αs with
              | none =>
                  simp only [Value.toBC, Value.transportWork, BC.Ty.adt.sizeOf_spec,
                    Option.map_none, Option.none.sizeOf_spec, List.nil.sizeOf_spec]
                  omega
              | some hdr =>
                  obtain ⟨αs, θ₀⟩ := hdr
                  have hαs := sizeOf_coe_list_le αs
                  simp only [Value.toBC, Value.transportWork, BC.Ty.adt.sizeOf_spec,
                    Option.map_some, Option.some.sizeOf_spec]
                  omega
          | true =>
              have hfields : sizeOf (BC.Ty.tuple (vs.map Value.toBC)) ≤
                  (Value.tuple vs).transportWork := by
                apply tuple_size_le_transportWork (by simp)
                intro i hi
                rw [List.getElem_map]
                exact ih (sizeOf vs[i]) (by
                  have hlt := Values.getElem_sizeOf_lt vs i hi
                  simp only [Value.adt.sizeOf_spec] at hsize
                  omega) rfl
              simp only [Value.transportWork, BC.Ty.tuple.sizeOf_spec] at hfields
              simp only [Value.toBC, Value.transportWork, BC.Ty.cons.sizeOf_spec]
              omega
      | variants T index τs vs V =>
          have htypes := bcList_size_le_work τs
          have hfields : sizeOf (BC.Ty.tuple (vs.map Value.toBC)) ≤
              (Value.tuple vs).transportWork := by
            apply tuple_size_le_transportWork (by simp)
            intro i hi
            rw [List.getElem_map]
            exact ih (sizeOf vs[i]) (by
              have hlt := Values.getElem_sizeOf_lt vs i hi
              simp only [Value.variants.sizeOf_spec] at hsize
              omega) rfl
          have hset := sizeOf_set_le V index (some (vs.map Value.toBC))
          have hV₁ : 1 ≤ sizeOf V := by
            cases V with
            | nil => simp
            | cons => simp only [List.cons.sizeOf_spec]; omega
          simp only [Value.transportWork, BC.Ty.tuple.sizeOf_spec] at hfields
          simp only [Option.some.sizeOf_spec] at hset
          simp only [Value.toBC, Value.transportWork, BC.Ty.variants.sizeOf_spec]
          omega
      | bot inner τ =>
          cases inner with
          | none => simp [Value.toBC, Value.transportWork, BC.Ty.bot.sizeOf_spec]
          | some inner => simp [Value.toBC, Value.transportWork, BC.Ty.bot.sizeOf_spec]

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
      | .ifThenElse _ _ v _ _, .ifThenElse => v.transportWorkAt P
      | .var _ v, .var => v.transportWorkAt P
      | .box v, .deref => v.transportWorkAt P
      | .mutBorrow _ _ _ _ _ v, .deref => v.transportWorkAt P
      | .pinnedMutBorrow _ _ _ _ _ _ v, .deref => v.transportWorkAt P
      | .cyclicMutBorrow _ _ _ _ _ _ _ v, .cycle =>
          v.transportWorkAt P
      | .virtualMutLoan _ _ v _ _, .loan =>
          v.transportWorkAt P
      | .fakeMutLoan _ v, .loan => v.transportWorkAt P
      | .resLoan _ _ _ _ _ v _ _ _ _ _, .loan => v.transportWorkAt P
      | .activatedResLoan _ _ _ _ _ v, .loan => v.transportWorkAt P
      | .activatedResBorrow _ _ _ _ v, .loan => v.transportWorkAt P
      | .cyclicResLoan _ _ _ _ _ _ _ v, .loan => v.transportWorkAt P
      | .bot (some v) _, .bot => v.transportWorkAt P
      | .deadMutBorrow _ _ _ _ _ (some v), .bot => v.transportWorkAt P
      | .deadShrBorrow _ _ _ (some v), .bot => v.transportWorkAt P
      | .shrLoan _ _ _ v, .loan => v.transportWorkAt P
      | .tuple vs, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.transportWorkAt P
      | .adt _ _ _ _ _ vs _ _ _, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.transportWorkAt P
      | .variants _ _ _ vs _, .field i =>
          match vs[i]? with
          | none => none
          | some v => v.transportWorkAt P
      | _, _ => none

private theorem Read.transportWorkAt
    {v old : Value} {P : PathElems}
    (h : Read v P old) :
    v.transportWorkAt P = some old.transportWork := by
  induction h with
  | ifThenElse hv hP hi ih =>
      subst hv; subst hP
      exact ih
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
  | pinnedMutBorrow hv hP hinner ih =>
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
  | resLoan hv hP hi ih | activatedResLoan hv hP hi ih
  | activatedResBorrow hv hP hi ih | cyclicResLoan hv hP hi ih =>
      subst hv; subst hP
      exact ih
  | bot hv hP hinner ih | deadMutBorrow hv hP hinner ih | deadShrBorrow hv hP hinner ih =>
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
  | fieldAdt hv hlookup hP hinner ih | fieldVariants hv hlookup hP hinner ih =>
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
  | ifThenElse hv hP ho hi ih =>
      subst hv; subst hP; subst ho
      simp only [Value.transportWork, Value.transportWorkAt]
      omega
  | resLoan hv hP ho hi ih | activatedResLoan hv hP ho hi ih
  | activatedResBorrow hv hP ho hi ih | cyclicResLoan hv hP ho hi ih =>
      subst hv; subst hP; subst ho
      simp only [Value.transportWork, Value.transportWorkAt]
      omega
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
  | pinnedMutBorrow hv hP hout hinner ih =>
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
  | bot hv hP hout hinner ih | deadMutBorrow hv hP hout hinner ih
  | deadShrBorrow hv hP hout hinner ih =>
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
  | @fieldAdt _ _ _ old replacement T n? cns αs τs vs _ _ _ i projs Pi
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
  | @fieldVariants _ _ _ old replacement T n τs vs V i projs Pi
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
    ∀ {bindings : List (Binder × Value)}
      {i : Nat} {b : Binder} {old new : Value},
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
    {Ω : Env} {i : Nat} {b : Binder} {old new : Value}
    (hget : Ω.bindings[i]? = some (b, old)) :
    (Ω.update i new).transportWork + old.transportWork =
      Ω.transportWork + new.transportWork := by
  unfold Env.transportWork
  rw [Env.bindings_update _ _ _ hget]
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
