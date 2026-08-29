module

public import BorrowCheck.LLBCA.Proofs.Sim.Access

@[expose] public section

namespace BorrowCheck.LLBCA

private theorem WriteRead.derefBox_inv {v out : Value} {Pi : PathElems}
    (h : WriteRead (.box v) (.deref :: Pi) out) :
    WriteRead v Pi out := by
  cases h with
  | base hPi hout => simp only [reduceCtorEq] at *
  | derefBox hv hPi hinner => simp_all
  | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
  | fieldTuple hv hlookup hPi hinner => simp only [reduceCtorEq] at *

  | fieldAdt hv hlookup hPi hinner => simp only [reduceCtorEq] at *

private theorem WriteRead.derefMutBorrow_inv
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p : BC.Value} {v out : Value} {Pi : PathElems}
    (h : WriteRead (.mutBorrow ℓ α₀ α τ_p v) (.deref :: Pi) out) :
    WriteRead v Pi out := by
  cases h with
  | base hPi hout => simp only [reduceCtorEq] at *
  | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hPi hinner => simp_all
  | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
  | fieldTuple hv hlookup hPi hinner => simp only [reduceCtorEq] at *

  | fieldAdt hv hlookup hPi hinner => simp only [reduceCtorEq] at *

private theorem WriteRead.shrLoan_inv
    {ℓ : LoanId} {α : Option Lifetime}
    {v out : Value} {Pi : PathElems}
    (h : WriteRead (.shrLoan ℓ α v) (.loan :: Pi) out) :
    WriteRead v Pi out := by
  cases h with
  | base hPi hout => simp only [reduceCtorEq] at *
  | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | shrLoan hv hPi hinner => simp_all
  | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
  | fieldTuple hv hlookup hPi hinner => simp only [reduceCtorEq] at *

  | fieldAdt hv hlookup hPi hinner => simp only [reduceCtorEq] at *

private theorem WriteRead.fakeMutLoan_inv
    {α : Option Lifetime} {v out : Value} {Pi : PathElems}
    (h : WriteRead (.fakeMutLoan α v) (.loan :: Pi) out) :
    WriteRead v Pi out := by
  cases h with
  | base hPi hout => simp only [reduceCtorEq] at *
  | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hPi hinner => simp_all
  | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
  | fieldTuple hv hlookup hPi hinner => simp only [reduceCtorEq] at *

  | fieldAdt hv hlookup hPi hinner => simp only [reduceCtorEq] at *

private theorem WriteRead.fieldTuple_inv
    {vs : List Value} {i : Nat} {v_i out : Value} {Pi : PathElems}
    (hlookup : vs[i]? = some v_i)
    (h : WriteRead (.tuple vs) (.field i :: Pi) out) :
    WriteRead v_i Pi out := by
  cases h with
  | base hPi hout => simp only [reduceCtorEq] at *
  | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
  | fieldTuple hv hlookup' hPi hinner => simp_all

  | fieldAdt hv hlookup' hPi hinner => simp only [reduceCtorEq] at *

private theorem WriteRead.fieldAdt_inv
    {T : String} {n? : Option Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    {vs : List Value} {i : Nat} {v_i out : Value} {Pi : PathElems}
    (hlookup : vs[i]? = some v_i)
    (h : WriteRead (.adt T n? cons αs τs vs) (.field i :: Pi) out) :
    WriteRead v_i Pi out := by
  cases h with
  | base hPi hout => simp only [reduceCtorEq] at *
  | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
  | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
  | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
  | fieldTuple hv hlookup' hPi hinner => simp only [reduceCtorEq] at *
  | fieldAdt hv hlookup' hPi hinner => simp_all

private theorem ToBC.tuple_set {vs : List Value} {τs : List BC.Value}
    {i : Nat} {v : Value} {τ : BC.Value}
    (hlen : vs.length = τs.length)
    (htos : ∀ j (hj : j < vs.length), ToBC vs[j] τs[j])
    (hto : ToBC v τ) :
    ToBC (.tuple (vs.set i v)) (.tuple (τs.set i τ)) := by
  exact ToBC.tuple rfl rfl (by simpa only [List.length_set])
    (fun j hj => by
    by_cases heq : i = j
    · subst j
      simpa [List.getElem_set] using hto
    · rw [List.getElem_set_ne heq, List.getElem_set_ne heq]
      exact htos j (by simpa only [List.length_set] using hj))

private theorem ToBC.cons_set {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    {vs : List Value} {μs : List BC.Value}
    {i : Nat} {v : Value} {μ : BC.Value}
    (hlen : vs.length = μs.length)
    (htos : ∀ j (hj : j < vs.length), ToBC vs[j] μs[j])
    (hto : ToBC v μ) :
    ToBC (.adt T (some n) true αs τs (vs.set i v))
      (.cons T n αs τs (μs.set i μ)) :=
  ToBC.cons rfl (by simpa only [List.length_set] using hlen)
    (fun j hj => by
      by_cases heq : i = j
      · subst j
        simpa [List.getElem_set] using hto
      · rw [List.getElem_set_ne heq, List.getElem_set_ne heq]
        exact htos j (by simpa only [List.length_set] using hj))
    rfl

/-- No `WriteRead` rule has a mutable loan as its source, so a mutable loan can
    never be entered along a non-empty write path.

    `ToBc-MutLoan-Hidden` erases the loan wrapper, so a hidden loan's BC image is
    an arbitrary BC value and each conversion inversion below carries a hidden
    alternative; every such alternative in this file is discharged by this lemma,
    because the path accessed there is always non-empty. -/
private theorem writeRead_hiddenMutLoan_elim {v out : Value} {τ : BC.Value}
    {p : PathElem} {Pi : PathElems}
    (hhidden : v.HiddenMutLoan τ ∨ v.HiddenCyclicMutLoan τ)
    (hread : WriteRead v (p :: Pi) out) :
    False := by
  rcases hhidden with ⟨ℓ, α₀, α, τ_f, τs, rfl, -⟩ | ⟨ℓ, α, τ_f, τs, rfl, -⟩ <;>
    cases hread <;> simp_all

theorem write_toBC_along_access {Γ : BC.LftCtx}
    {nv old_l new_l : Value} {nt old_r new_r new_r' : BC.Value}
    {P : BC.Projs} {Pi : BC.PathElems} {k : BC.Capa} {read_l : Value}
    (hacc : BC.Access Γ old_r P k nt Pi)
    (hk : k = .mut ∨ k = .noShrDeref)
    (hto_old : ToBC old_l old_r) (hto_new : ToBC nv new_r)
    (hread : WriteRead old_l (BC.PathElems.toLLBCA Pi) read_l)
    (hwl : Write old_l (BC.PathElems.toLLBCA Pi) nv new_l)
    (hwr : BC.Write old_r Pi new_r new_r') :
    ToBC new_l new_r' := by
  induction hacc generalizing old_l new_l new_r' read_l with
  | base hP hnt hPi =>
      subst hP
      subst hnt
      subst hPi
      cases hwl with
      | base _ hout =>
          subst hout
          cases hwr with
          | base _ hout =>
              subst hout
              exact hto_new
          | derefBox _ hp _ _ => simp at hp
          | derefMutBorrow _ hp _ _ => simp at hp
          | derefShrBorrow _ hp _ _ => simp at hp
          | mutLoan _ hp _ _ => simp at hp
          | shrLoan _ hp _ _ => simp at hp
          | fieldTuple _ _ hp _ _ => simp at hp
          | fieldCons _ _ hp _ _ => simp at hp
      | var _ hp _ _ => simp at hp
      | derefBox _ hp _ _ => simp at hp
      | derefMutBorrow _ hp _ _ => simp at hp
      | deadMutBorrow _ hp _ _ => simp at hp
      | deadShrBorrow _ hp _ _ => simp at hp
      | cyclicMutBorrow _ hp _ _ => simp at hp
      | virtualMutLoan _ hp _ _ => simp at hp
      | fakeMutLoan _ hp _ _ => simp at hp
      | bot _ hp _ _ => simp at hp
      | shrLoan _ hp _ _ => simp at hp
      | fieldTuple _ _ hp _ _ => simp at hp
      | fieldAdt _ _ hp _ _ => simp at hp
  | derefBox hv hP hPi _ ih =>
      subst hv
      subst hP
      subst hPi
      obtain ⟨v_inner, rfl, hto_inner⟩ :=
        (toBC_box_inv hto_old).resolve_right
          (fun hhidden => writeRead_hiddenMutLoan_elim hhidden hread)
      cases hwl with
      | var h _ _ _ => simp at h
      | derefBox hvl hpL hout hwl' =>
          injection hvl with hv
          subst hv
          injection hpL with _ hPi
          subst hPi
          subst hout
          cases hwr with
          | derefBox hvr hpr hout hwr' =>
              injection hvr with hτ
              subst hτ
              injection hpr with _ hPiR
              subst hPiR
              subst hout
              exact ToBC.box rfl
                (ih hk hto_inner hread.derefBox_inv hwl' hwr') rfl
          | base hp _ => simp at hp
          | derefMutBorrow h _ _ _ => simp at h
          | derefShrBorrow h _ _ _ => simp at h
          | mutLoan h _ _ _ => simp at h
          | shrLoan h _ _ _ => simp at h
          | fieldTuple h _ _ _ _ => simp at h
          | fieldCons h _ _ _ _ => simp at h
      | base hp _ => simp at hp
      | derefMutBorrow h _ _ _ => simp at h
      | deadMutBorrow h _ _ _ => simp at h
      | deadShrBorrow h _ _ _ => simp at h
      | cyclicMutBorrow h _ _ _ => simp at h
      | virtualMutLoan h _ _ _ => simp at h
      | fakeMutLoan h _ _ _ => simp at h
      | bot h _ _ _ => simp at h
      | shrLoan h _ _ _ => simp at h
      | fieldTuple h _ _ _ _ => simp at h
      | fieldAdt h _ _ _ _ => simp at h
  | enterMutableLoan hv hdead hP hPi hinner ih =>
      subst hv
      subst hP
      subst hPi
      rcases toBC_mutLoan_inv hto_old with
        ⟨ℓ, α₀, α, τ_f, τs, rfl, rfl, hlatest⟩ |
        ⟨ℓ, α, τ_f, τs, rfl, rfl, hlatest⟩ |
        ⟨α₀, α, v_inner, τ_f, τs, rfl, rfl, hlatest⟩ |
        ⟨v_inner, rfl, hto_inner⟩ | hhidden
      · cases hread with
        | base hPi hout => simp at *
        | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
        | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
        | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
        | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
        | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
        | fieldTuple hv hlookup hPi hinner => simp only [reduceCtorEq] at *
        | fieldAdt hv hlookup hPi hinner => simp only [reduceCtorEq] at *
      · cases hread with
        | base hPi hout => simp at *
        | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
        | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
        | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
        | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
        | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
        | fieldTuple hv hlookup hPi hinner => simp only [reduceCtorEq] at *
        | fieldAdt hv hlookup hPi hinner => simp only [reduceCtorEq] at *
      · cases hread with
        | base hPi hout => simp at *
        | derefBox hv hPi hinner => simp only [reduceCtorEq] at *
        | derefMutBorrow hv hPi hinner => simp only [reduceCtorEq] at *
        | shrLoan hv hPi hinner => simp only [reduceCtorEq] at *
        | fakeMutLoan hv hPi hinner => simp only [reduceCtorEq] at *
        | virtualBottom hv hPi hinner => simp only [reduceCtorEq] at *
        | fieldTuple hv hlookup hPi hinner => simp only [reduceCtorEq] at *
        | fieldAdt hv hlookup hPi hinner => simp only [reduceCtorEq] at *
      · cases hwl with
        | fakeMutLoan hvl hpL hout hwl' =>
            injection hvl with hα hv
            subst hα
            subst hv
            injection hpL with _ hPi
            subst hPi
            subst hout
            cases hwr with
            | mutLoan hvr hpR hout hwr' =>
                injection hvr with hα hτ
                subst hα
                subst hτ
                injection hpR with _ hPiR
                subst hPiR
                subst hout
                exact ToBC.fakeMutLoan rfl
                  (ih hk hto_inner
                    hread.fakeMutLoan_inv hwl' hwr') rfl
            | _ => simp only [reduceCtorEq] at *
        | _ => simp at *
      · /- ToBc-MutLoan-Hidden: the source is a hidden mutable loan, which no
           `WriteRead` rule can enter. -/
        exact (writeRead_hiddenMutLoan_elim hhidden hread).elim
  | derefMutBorrow hv hP hPi _ _ ih =>
      subst hv
      subst hP
      subst hPi
      rcases toBC_mutBorrow_inv hto_old with
        ⟨ℓ, α₀, v_cur, rfl, hto_cur⟩ | ⟨v_inner, rfl⟩ | ⟨ℓ, v_c, rfl⟩ | hhidden
      · cases hwl with
        | var h _ _ _ => simp at h
        | derefMutBorrow hvl hpL hout hwl' =>
            injection hvl with hℓ hα₀ hα hτ hcur
            subst hℓ
            subst hα₀
            subst hα
            subst hτ
            subst hcur
            injection hpL with _ hPi
            subst hPi
            subst hout
            cases hwr with
            | derefMutBorrow hvr hpr hout hwr' =>
                injection hvr with hαR hpR hcR
                subst hαR
                subst hpR
                subst hcR
                injection hpr with _ hPiR
                subst hPiR
                subst hout
                exact ToBC.mutBorrow rfl
                  (ih hk hto_cur
                    hread.derefMutBorrow_inv hwl' hwr') rfl
            | base hp _ => simp at hp
            | derefBox h _ _ _ => simp at h
            | derefShrBorrow h _ _ _ => simp at h
            | mutLoan h _ _ _ => simp at h
            | shrLoan h _ _ _ => simp at h
            | fieldTuple h _ _ _ _ => simp at h
            | fieldCons h _ _ _ _ => simp at h
        | base hp _ => simp at hp
        | derefBox h _ _ _ => simp at h
        | deadMutBorrow h _ _ _ => simp at h
        | deadShrBorrow h _ _ _ => simp at h
        | cyclicMutBorrow h _ _ _ => simp at h
        | virtualMutLoan h _ _ _ => simp at h
        | fakeMutLoan h _ _ _ => simp at h
        | bot h _ _ _ => simp at h
        | shrLoan h _ _ _ => simp at h
        | fieldTuple h _ _ _ _ => simp at h
        | fieldAdt h _ _ _ _ => simp at h
      · cases hwl with
        | var h _ _ _ => simp at h
        | base hp _ => simp at hp
        | derefBox h _ _ _ => simp at h
        | derefMutBorrow h _ _ _ => simp at h
        | deadMutBorrow _ hp _ _ => simp at hp
        | deadShrBorrow h _ _ _ => simp at h
        | cyclicMutBorrow h _ _ _ => simp at h
        | virtualMutLoan h _ _ _ => simp at h
        | fakeMutLoan h _ _ _ => simp at h
        | bot h _ _ _ => simp at h
        | shrLoan h _ _ _ => simp at h
        | fieldTuple h _ _ _ _ => simp at h
        | fieldAdt h _ _ _ _ => simp at h
      · /- A cyclic mutable borrow has ended, so no `Write` enters it through a
           `deref`; only a `cycle` projection can, and BC has none. -/
        cases hwl <;> simp_all
      · /- ToBc-MutLoan-Hidden: the source is a hidden mutable loan, which no
           `WriteRead` rule can enter. -/
        exact (writeRead_hiddenMutLoan_elim hhidden hread).elim
  | derefSharedBorrow _ _ _ hallow _ _ =>
      rcases hk with hk | hk
      · subst hk
        rcases hallow with h | ⟨β, h, _⟩
        · cases h
        · cases h
      · subst hk
        rcases hallow with h | ⟨β, h, _⟩
        · cases h
        · cases h
  | enterSharedLoan hv hkne hP hPi _ ih =>
      rcases hk with hk | hk
      · exact absurd hk hkne
      · subst hv
        subst hP
        subst hPi
        obtain ⟨ℓ, v_inner, rfl, hto_inner⟩ :=
          (toBC_shrLoan_inv hto_old).resolve_right
            (fun hhidden => writeRead_hiddenMutLoan_elim hhidden hread)
        cases hwl with
        | var h _ _ _ => simp at h
        | shrLoan hvl hpL hout hwl' =>
            injection hvl with hℓ hα hv
            subst hℓ
            subst hα
            subst hv
            injection hpL with _ hPi
            subst hPi
            subst hout
            cases hwr with
            | shrLoan hvr hpR hout hwr' =>
                injection hvr with hα hτ
                subst hα
                subst hτ
                injection hpR with _ hPiR
                subst hPiR
                subst hout
                exact ToBC.shrLoan rfl
                  (ih (Or.inr hk) hto_inner
                    hread.shrLoan_inv hwl' hwr') rfl
            | base hp _ => simp at hp
            | derefBox h _ _ _ => simp at h
            | derefMutBorrow h _ _ _ => simp at h
            | derefShrBorrow h _ _ _ => simp at h
            | mutLoan h _ _ _ => simp at h
            | fieldTuple h _ _ _ _ => simp at h
            | fieldCons h _ _ _ _ => simp at h
        | base hp _ => simp at hp
        | derefBox h _ _ _ => simp at h
        | derefMutBorrow h _ _ _ => simp at h
        | deadMutBorrow h _ _ _ => simp at h
        | deadShrBorrow h _ _ _ => simp at h
        | cyclicMutBorrow h _ _ _ => simp at h
        | virtualMutLoan h _ _ _ => simp at h
        | fakeMutLoan h _ _ _ => simp at h
        | bot h _ _ _ => simp at h
        | fieldTuple h _ _ _ _ => simp at h
        | fieldAdt h _ _ _ _ => simp at h
  | fieldTuple hv hlookup hP hPi _ ih =>
      rename_i component target types index rest pi capa
      subst hv
      subst hP
      subst hPi
      obtain ⟨vs, rfl, hlen, htos⟩ :=
        (toBC_tuple_inv hto_old).resolve_right
          (fun hhidden => writeRead_hiddenMutLoan_elim hhidden hread)
      obtain ⟨hiType, hgetType⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hiValue : component < vs.length := by omega
      have htoComponent := htos component hiValue hiType
      rw [hgetType] at htoComponent
      cases hwl with
      | var h _ _ _ => simp at h
      | fieldAdt h _ _ _ _ => simp at h
      | @fieldTuple _ _ _ vi vi' sourceValues sourceIndex
          _ innerPath hvl hlookupL hpL hout hwl' =>
          injection hvl with hvalues
          subst sourceValues
          injection hpL with hheadL hpathL
          injection hheadL with hiL
          subst innerPath
          subst new_l
          cases hwr with
          | fieldCons h _ _ _ _ => simp at h
          | @fieldTuple _ _ _ targetComponent targetOut
              targetTypes targetIndex _ targetPath
              hvr hlookupR hpr hout hwr' =>
              injection hvr with htypes
              subst targetTypes
              injection hpr with hheadR hpathR
              injection hheadR with hiR
              subst targetPath
              subst new_r'
              rw [← hiL] at hlookupL
              rw [← hiR] at hlookupR
              obtain ⟨_, hgetR⟩ :=
                List.getElem?_eq_some_iff.mp hlookupR
              have hcomponentEq := hgetR.symm.trans hgetType
              subst targetComponent
              rw [hgetType] at hwr'
              obtain ⟨hiValue', hgetValue⟩ :=
                List.getElem?_eq_some_iff.mp hlookupL
              rw [hgetValue] at htoComponent
              have hcomponent :=
                ih hk htoComponent
                  (hread.fieldTuple_inv hlookupL)
                  hwl' hwr'
              simpa [← hiL, ← hiR] using ToBC.tuple_set hlen
                (fun j hj => htos j hj (by omega))
                hcomponent
          | base hp _ => simp at hp
          | derefBox h _ _ _ => simp at h
          | derefMutBorrow h _ _ _ => simp at h
          | derefShrBorrow h _ _ _ => simp at h
          | mutLoan h _ _ _ => simp at h
          | shrLoan h _ _ _ => simp at h
      | base hp _ => simp at hp
      | derefBox h _ _ _ => simp at h
      | derefMutBorrow h _ _ _ => simp at h
      | deadMutBorrow h _ _ _ => simp at h
      | deadShrBorrow h _ _ _ => simp at h
      | cyclicMutBorrow h _ _ _ => simp at h
      | virtualMutLoan h _ _ _ => simp at h
      | fakeMutLoan h _ _ _ => simp at h
      | bot h _ _ _ => simp at h
      | shrLoan h _ _ _ => simp at h

  | @fieldCons _ _ _ _ _ _ _ fieldTypes fieldIndex _ innerP _ innerPi _
      hv hlookup hP hPi _ ih =>
      subst hv
      subst hP
      subst hPi
      obtain ⟨vs, rfl, hlen, htos⟩ :=
        (toBC_cons_inv hto_old).resolve_right
          (fun hhidden => writeRead_hiddenMutLoan_elim hhidden hread)
      obtain ⟨hiType, hgetType⟩ :=
        List.getElem?_eq_some_iff.mp hlookup
      have hiValue : fieldIndex < vs.length := by omega
      have htoComponent := htos fieldIndex hiValue hiType
      rw [hgetType] at htoComponent
      cases hwl with
      | var h _ _ _ => simp at h
      | fieldTuple h _ _ _ _ => simp at h
      | @fieldAdt _ _ _ vi vi' _ _ _ _ _ sourceValues sourceIndex
          _ innerPath hvl hlookupL hpL hout hwl' =>
          injection hvl with hT hn hcons hαs hτs hvalues
          injection hpL with hheadL hpathL
          injection hheadL with hiL
          subst_vars
          cases hwr with
          | fieldTuple h _ _ _ _ => simp at h
          | @fieldCons _ _ _ targetComponent targetOut _ _ _ _
              targetTypes targetIndex _ targetPath
              hvr hlookupR hpr hout hwr' =>
              injection hvr with hTr hnr hαsr hτsr htypes
              injection hpr with hheadR hpathR
              injection hheadR with hiR
              subst_vars
              obtain ⟨_, hgetR⟩ :=
                List.getElem?_eq_some_iff.mp hlookupR
              subst targetComponent
              obtain ⟨hiValue', hgetValue⟩ :=
                List.getElem?_eq_some_iff.mp hlookupL
              rw [hgetValue] at htoComponent
              have hcomponent :=
                ih hk htoComponent
                  (hread.fieldAdt_inv hlookupL)
                  hwl' hwr'
              exact ToBC.cons_set hlen
                (fun j hj => htos j hj (by omega))
                hcomponent
          | base hp _ => simp at hp
          | derefBox h _ _ _ => simp at h
          | derefMutBorrow h _ _ _ => simp at h
          | derefShrBorrow h _ _ _ => simp at h
          | mutLoan h _ _ _ => simp at h
          | shrLoan h _ _ _ => simp at h
      | base hp _ => simp at hp
      | derefBox h _ _ _ => simp at h
      | derefMutBorrow h _ _ _ => simp at h
      | deadMutBorrow h _ _ _ => simp at h
      | deadShrBorrow h _ _ _ => simp at h
      | cyclicMutBorrow h _ _ _ => simp at h
      | virtualMutLoan h _ _ _ => simp at h
      | fakeMutLoan h _ _ _ => simp at h
      | bot h _ _ _ => simp at h
      | shrLoan h _ _ _ => simp at h

theorem envWrite_toBC {Ω Ω_l' : Env} {Ω_r' : BC.Env} {p : BC.Place}
    {i_l i_r : Nat} {Pi : BC.PathElems} {v nv : Value}
    {τ nt : BC.Value}
    (hpl : Place Γ Ω p .mut v ⟨i_l, BC.PathElems.toLLBCA Pi⟩)
    (hacc : BC.EnvAccess Γ Ω.toBC p .mut τ ⟨i_r, Pi⟩)
    (hwl : EnvWrite Ω ⟨i_l, BC.PathElems.toLLBCA Pi⟩ nv Ω_l')
    (hwr : BC.EnvWrite Ω.toBC ⟨i_r, Pi⟩ nt Ω_r')
    (hto_new : ToBC nv nt)
    (hcons : ∀ q ∈ Ω.bindings, q.2.ConsIndexed) :
    Ω_l'.toBC = Ω_r' := by
  cases hacc with
  | @base i_r0 σ Pi0 hfind_r hlook_r hacc_inner hpath =>
      simp only [BC.Path.mk.injEq] at hpath
      obtain ⟨hir, hPi⟩ := hpath
      subst hir
      subst hPi
      obtain ⟨i, w, hfind, hlook, hto_eq⟩ :=
        Ω.toBC_resolve hfind_r hlook_r
      cases hpl with
      | @base i_l source hfind_l hlook_l hpe =>
          rcases placeEval_writeRead_or_cycle hpe (Or.inl rfl) with
            ⟨Pi_l, hpath_l, hread_l⟩ | hcyc
          case inr =>
            exact absurd hcyc (BC.PathElems.cycle_not_mem_toLLBCA Pi)
          simp only [Path.mk.injEq, List.nil_append] at hpath_l
          obtain ⟨hil, hPi_l⟩ := hpath_l
          subst hil
          subst hPi_l
          have hi : i = i_l :=
            Option.some.inj (hfind.symm.trans hfind_l)
          subst i
          have hsource : source = w :=
            Option.some.inj (hlook_l.symm.trans hlook)
          subst source
          cases hwl with
          | @base old_l out_l hlook_wl hwrite_l hΩl =>
              have hold_l : w = old_l :=
                Option.some.inj (hlook.symm.trans hlook_wl)
              subst old_l
              cases hwr with
              | @base old_r out_r hlook_wr hwrite_r hΩr =>
                  subst hΩl
                  subst hΩr
                  have hσ :=
                    Option.some.inj (hlook_r.symm.trans hlook_wr)
                  subst old_r
                  have hto_old : ToBC w σ := by
                    have ht := ToBC.total (v := w) (by
                      obtain ⟨q, hq, hqv⟩ :=
                        Option.map_eq_some_iff.mp hlook
                      have hqcons := hcons q (List.mem_of_getElem? hq)
                      rw [hqv] at hqcons
                      exact hqcons)
                    rw [hto_eq] at ht
                    exact ht
                  have hto_out :=
                    write_toBC_along_access hacc_inner (Or.inl rfl)
                      hto_old hto_new hread_l hwrite_l hwrite_r
                  obtain ⟨b_l, hget_l, hbval⟩ :=
                    Option.map_eq_some_iff.mp hlook_wl
                  obtain ⟨b_r, hget_r, hbrval⟩ :=
                    Option.map_eq_some_iff.mp hlook_wr
                  obtain ⟨x_r, old_r⟩ := b_r
                  subst hbval
                  subst hbrval
                  have hx : x_r = p.var := by
                    rw [BC.Env.findVarPos,
                      List.findIdx?_eq_some_iff_getElem] at hfind_r
                    obtain ⟨hlt, hp, _⟩ := hfind_r
                    have hget :
                        Ω.toBC.bindings[i_r] = (x_r, old_r) :=
                      Option.some.inj
                        ((List.getElem?_eq_getElem hlt).symm.trans hget_r)
                    rw [hget] at hp
                    simpa using hp
                  subst x_r
                  have hupd := bindingsToBC_update hto_out.toBC_eq
                    hfind_l hget_l hfind_r hget_r
                  change Ω.bindings[i_l]? = some b_l at hget_l
                  have hget_r' :
                      (bindingsToBC Ω.bindings)[i_r]? =
                        some (p.var, old_r) := hget_r
                  unfold Env.toBC Env.update BC.Env.update
                  simp only [hget_l, hget_r']
                  exact congrArg BC.Env.mk hupd

end BorrowCheck.LLBCA

end
