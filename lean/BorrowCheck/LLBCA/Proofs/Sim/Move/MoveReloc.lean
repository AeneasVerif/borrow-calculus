module

public import BorrowCheck.LLBCA.Proofs.EraseCyclicSets
public import BorrowCheck.LLBCA.Proofs.EraseHidden
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.Place
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.MutablePaths
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

theorem List.set_getElem_self {α : Type} (xs : List α)
    (i : Nat) (hi : i < xs.length) :
    xs.set i xs[i] = xs := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons head tail ih =>
      cases i with
      | zero => rfl
      | succ i =>
          have hiTail : i < tail.length := by simpa using hi
          exact congrArg (List.cons head) (ih i hiTail)

private theorem Values.AllValidLifetimes.set {Γ : LftCtx}
    {vs : List Value} {i : Nat} {v : Value}
    (hall : Values.AllValidLifetimes Γ vs)
    (hi : i < vs.length)
    (hv : v.AllValidLifetimes Γ) :
    Values.AllValidLifetimes Γ (vs.set i v) := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons head tail ih =>
      cases i with
      | zero => exact ⟨hv, hall.2⟩
      | succ i =>
          exact ⟨hall.1, ih hall.2 (by simpa using hi)⟩

theorem Values.WellFormed.set {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {vs : List Value} {i : Nat} {v : Value}
    (hwf : Values.WellFormed D Δ Γ Α vs allowDead)
    (hi : i < vs.length)
    (hv : v.WellFormed D Δ Γ Α allowDead) :
    Values.WellFormed D Δ Γ Α (vs.set i v) allowDead := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons head tail ih =>
      cases i with
      | zero => exact ⟨hv, hwf.2⟩
      | succ i =>
          exact ⟨hwf.1, ih hwf.2 (by simpa using hi)⟩

theorem Value.AllValidLifetimes.write {Γ : LftCtx} {w w' nt : Value}
    {P : PathElems}
    (hal : Value.AllValidLifetimes Γ w)
    (hw : Write w P nt w')
    (hnt : Value.AllValidLifetimes Γ nt) :
    Value.AllValidLifetimes Γ w' := by
  induction hw with
  | ifThenElse hv hp ho hi ih =>
      subst hv; subst ho
      exact ⟨ih hal.1 hnt, hal.2⟩
  | resLoan hv hP ho hi ih =>
      subst hv; subst ho
      exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1,
        ih hal.2.2.2.2.1 hnt, hal.2.2.2.2.2⟩
  | activatedResLoan hv hP ho hi ih =>
      subst hv; subst ho
      exact ⟨hal.1, hal.2.1, ih hal.2.2.1 hnt, hal.2.2.2⟩
  | activatedResBorrow hv hP ho hi ih =>
      subst hv; subst ho
      exact ⟨hal.1, hal.2.1, ih hal.2.2.1 hnt, hal.2.2.2⟩
  | cyclicResLoan hv hP ho hi ih =>
      subst hv; subst ho
      exact ⟨hal.1, hal.2.1, hal.2.2.1, ih hal.2.2.2.1 hnt, hal.2.2.2.2⟩
  | base hP hout =>
      subst hout
      exact hnt
  | var hv hP hout hinner ih =>
      subst hv
      subst hout
      exact ih hal hnt
  | derefBox hv hP hout hinner ih =>
      subst hv
      subst hout
      exact ih hal hnt
  | @derefMutBorrow _ _ _ ℓ α₀ α τ_p_0 τ_p current current'
      projs Pi hv hP hout hinner ih =>
      subst hv
      subst hout
      exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, ih hal.2.2.2.2 hnt⟩
  | cyclicMutBorrow hv hP hout hinner ih =>
      subst hv
      subst hout
      exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hal.2.2.2.2.1, hal.2.2.2.2.2.1,
        ih hal.2.2.2.2.2.2 hnt⟩
  | pinnedMutBorrow hv hP hout hinner ih =>
      subst hv
      subst hout
      exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hal.2.2.2.2.1, ih hal.2.2.2.2.2 hnt⟩
  | virtualMutLoan hv hP hout hinner ih =>
      subst hv
      subst hout
      exact ⟨hal.1, hal.2.1, ih hal.2.2.1 hnt,
        hal.2.2.2.1, hal.2.2.2.2⟩
  | fakeMutLoan hv hP hout hinner ih =>
      subst hv
      subst hout
      exact ⟨hal.1, ih hal.2 hnt⟩
  | bot hv hP hout hinner ih =>
      subst hv
      subst hout
      exact ih hal hnt
  | deadMutBorrow hv hP hout hinner ih =>
      subst hv
      subst hout
      exact ⟨hal.1, hal.2.1, hal.2.2.1, hal.2.2.2.1, hal.2.2.2.2.1, ih hal.2.2.2.2.2 hnt⟩
  | deadShrBorrow hv hP hout hinner ih =>
      subst hv
      subst hout
      exact ⟨hal.1, hal.2.1, hal.2.2.1, ih hal.2.2.2 hnt⟩
  | shrLoan hv hP hout hinner ih =>
      subst hv
      subst hout
      exact ⟨hal.1, ih hal.2 hnt⟩
  | fieldTuple hv hlookup hP hout hinner ih =>
      subst hv
      subst hout
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hal_i := Values.AllValidLifetimes.get hal _ hi
      rw [hget] at hal_i
      exact Values.AllValidLifetimes.set hal hi
        (ih hal_i hnt)

  | @fieldAdt source new out vi vi' T n cons αs τs vs _ _ _ f P Q hv hlookup hP hout hinner ih =>
      subst hv
      subst hout
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      cases αs with
      | none =>
          obtain ⟨hζ, hvs⟩ := hal
          have hal_i := Values.AllValidLifetimes.get hvs _ hi
          rw [hget] at hal_i
          exact ⟨hζ, Values.AllValidLifetimes.set hvs hi (ih hal_i hnt)⟩
      | some αs =>
          obtain ⟨hα, hτ, hθ, hζ, hvs⟩ := hal
          have hal_i := Values.AllValidLifetimes.get hvs _ hi
          rw [hget] at hal_i
          exact ⟨hα, hτ, hθ, hζ, Values.AllValidLifetimes.set hvs hi (ih hal_i hnt)⟩
  | fieldVariants hv hlookup hP hout hinner ih =>
      subst hv
      subst hout
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      obtain ⟨hvs, hbc⟩ := hal
      have hal_i := Values.AllValidLifetimes.get hvs _ hi
      rw [hget] at hal_i
      exact ⟨Values.AllValidLifetimes.set hvs hi (ih hal_i hnt), hbc⟩

/-- A `MutRead` never enters a shared loan, so it never *grows* the enclosing
    shared-loan set: unlike `Value.WellFormed.read`, which can only claim that
    some index works, it preserves the ambient one. The mutable-borrow step
    resets the index to `∅`, which is below every index. -/
theorem Value.WellFormed.mutRead {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {v r : Value} {P : PathElems}
    (hwf : v.WellFormed D Δ Γ Α) (hread : MutRead v P r) :
    r.WellFormed D Δ Γ Α := by
  induction hread generalizing Α with
  | base _ hv => subst hv; exact hwf
  | derefBox hv _ _ ih =>
      subst hv
      exact ih hwf
  | derefMutBorrow hv _ _ ih =>
      subst hv
      simp only [Value.WellFormed] at hwf
      exact (ih hwf.2.2.2.1).of_filterLe
  | resLoan hv _ _ ih =>
      subst hv
      exact (ih hwf.2.2.2.1).of_filterLe
  | fakeMutLoan hv _ _ ih =>
      subst hv
      exact ih hwf
  | virtualBottom hv _ _ ih =>
      subst hv
      simp only [Value.WellFormed] at hwf
      exact ih hwf.2.2.1
  | fieldTuple hv hlookup _ _ ih =>
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      exact ih (hget ▸ Values.WellFormed.get hwf _ hi)
  | fieldAdt hv hlookup _ _ ih =>
      subst hv
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      exact ih (hget ▸ Values.WellFormed.get hwf.adt_values _ hi)

theorem Env.MutablePath.wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω : Env} {π : Path} {v : Value}
    (h : Env.MutablePath Ω π v)
    (hwf : ∀ q ∈ Ω.bindings, q.2.WellFormed D Δ Γ ∅)
    (hr : EnvRead Ω π v) : v.WellFormed D Δ Γ ∅ := by
  cases hr with
  | base hl hi =>
      obtain ⟨q, hq, hv⟩ := Option.map_eq_some_iff.mp hl
      have hw := hwf q (List.mem_of_getElem? hq)
      rw [hv] at hw
      exact hw.mutRead (h _ hl)

private theorem adt_toBC_shape_set {T : String} {n : Nat}
    {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {i : Nat}
    {tgt : Value} :
    (Value.adt T n cons αs τs (vs.set i tgt) ηs ζ φ).toBC.shape
      = (Value.adt T n cons αs τs vs ηs ζ φ).toBC.shape := by
  -- `BC.Ty.shape` of a constructor application ignores the fields, so setting a
  -- field cannot change it
  cases cons with
  | true => simp only [Value.toBC, BC.Ty.shape]
  | false =>
      cases αs with
      | none => simp only [Value.toBC, BC.Ty.shape]
      | some hdr =>
          obtain ⟨αs, θ₀⟩ := hdr
          simp only [Value.toBC, BC.Ty.shape]

private theorem Write.toBC_shape {w w' nt old : Value} {P : PathElems}
    (hwrite : Write w P nt w')
    (hread : Read w P old)
    (hshape : nt.toBC.shape = old.toBC.shape) :
    w'.toBC.shape = w.toBC.shape := by
  induction hwrite generalizing old with
  | @ifThenElse source new target inner inner' s b τ_i_0 τ P Q hv hp ho hi ih =>
      subst hv; subst hp; subst ho
      have hinner := ih (hread.after_child rfl) hshape
      cases b with
      | false => simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.shape]
      | true => simpa only [Value.toBC, ↓reduceIte, BC.Ty.shape] using hinner
  | @resLoan _ _ _ current current' res vis ℓ α₀ β₀ α β p f ts P Q hv hp ho hi ih =>
      subst hv; subst hp; subst ho
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.toBC]
          | true => simp only [Value.toBC]
      | true =>
          have he := ih (hread.after_child rfl) hshape
          simpa only [Value.toBC, BC.Ty.shape] using he
  | activatedResLoan hv hp ho hi ih | activatedResBorrow hv hp ho hi ih =>
      subst hv; subst ho
      simp only [Value.toBC]
  | @cyclicResLoan _ _ _ current current' vis ℓ Α_c β₀ β f ts P Q hv hp ho hi ih =>
      subst hv; subst ho
      cases vis with
      | false => simp only [Value.toBC]
      | true => simp only [Value.toBC]
  | base hP hout =>
      subst hout
      cases hread with
      | base hP' hv =>
          subst hv
          exact hshape
      | _ => simp_all
  | var hv hP hout hinner ih =>
      subst hv
      subst hout
      simp only [Value.toBC, BC.Ty.shape]
  | derefBox hv hP hout hinner ih =>
      subst hv
      subst hout
      cases hread with
      | derefBox hv' hP' hreadInner =>
          injection hv'
          subst_vars
          injection hP' with _ hrest
          subst hrest
          have hinnerShape := ih hreadInner hshape
          simp [Value.toBC, BC.Ty.shape, hinnerShape]
      | _ => simp_all
  | derefMutBorrow hv hP hout hinner ih =>
      subst hv
      subst hout
      cases hread with
      | derefMutBorrow hv' hP' hreadInner =>
          injection hv'
          subst_vars
          injection hP' with _ hrest
          subst hrest
          have hinnerShape := ih hreadInner hshape
          simp [Value.toBC, BC.Ty.shape, hinnerShape]
      | _ => simp_all
  | pinnedMutBorrow hv hP hout hinner ih =>
      subst hv
      subst hout
      simp [Value.toBC, BC.Ty.shape]
  | cyclicMutBorrow hv hP hout hinner ih =>
      subst hv
      subst hout
      simp [Value.toBC, BC.Ty.shape]
  | virtualMutLoan hv hP hout hinner ih =>
      subst hv
      subst hout
      simp [Value.toBC, BC.Ty.shape]
  | fakeMutLoan hv hP hout hinner ih =>
      subst hv
      subst hout
      cases hread with
      | fakeMutLoan hv' hP' hreadInner =>
          injection hv'
          subst_vars
          injection hP' with _ hrest
          subst hrest
          have hinnerShape := ih hreadInner hshape
          simp [Value.toBC, BC.Ty.shape, hinnerShape]
      | _ => simp_all
  | bot hv hP hout hinner ih =>
      subst hv
      subst hout
      simp [Value.toBC, BC.Ty.shape]
  | deadMutBorrow hv hP hout hinner ih =>
      subst hv
      subst hout
      simp [Value.toBC, BC.Ty.shape]
  | deadShrBorrow hv hP hout hinner ih =>
      subst hv
      subst hout
      simp [Value.toBC, BC.Ty.shape]
  | @shrLoan _ _ _ v_inner out' vis ℓ α _ _ hv hP hout hinner ih =>
      subst hv
      subst hout
      have hkey : out'.toBC.shape = v_inner.toBC.shape := by
        cases hread with
        | shrLoan hv' hP' hreadInner =>
            injection hv'
            subst_vars
            injection hP' with _ hrest
            subst hrest
            exact ih hreadInner hshape
        | _ => simp_all
      cases vis with
      | false => simp [Value.toBC, hkey]
      | true => simp [Value.toBC, BC.Ty.shape, hkey]
  | @fieldTuple source new out component target vs index
      projs Pi hv hlookup hP hout hinner ih =>
      subst hv
      subst hout
      cases hread with
      | @fieldTuple _ _ readComponent readValues readIndex
          _ readPi hv' hlookup' hP' hreadInner =>
          injection hv'
          subst_vars
          injection hP' with hi hrest
          injection hi with hiEq
          subst hiEq
          subst hrest
          have hcomponent :=
            Option.some.inj (hlookup.symm.trans hlookup')
          subst_vars
          have hinnerShape := ih hreadInner hshape
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          simp only [Value.toBC, BC.Ty.shape, List.map_map,
            List.map_set]
          rw [hinnerShape]
          have hiMap :
              index <
                (List.map (BC.Ty.shape ∘ Value.toBC)
                  readValues).length := by
            simpa using hi
          have hshapeAt :
              (List.map (BC.Ty.shape ∘ Value.toBC)
                readValues)[index]'hiMap =
                readComponent.toBC.shape := by
            simp only [List.getElem_map, Function.comp_apply]
            rw [hget]
          rw [← hshapeAt]
          exact congrArg BC.Shape.tuple
            (List.set_getElem_self _ _ hiMap)
      | _ => simp_all

  | fieldAdt hv hlookup hP hout hinner ih =>
      subst hv
      subst hout
      cases hread with
      | fieldAdt hv' hlookup' hP' hreadInner =>
          injection hv' with hT hn hc hα hτ hvs
          subst_vars
          injection hP' with hi hrest
          injection hi with hiEq
          subst hiEq
          subst hrest
          have hcomponent :=
            Option.some.inj (hlookup.symm.trans hlookup')
          subst_vars
          exact adt_toBC_shape_set
      | _ => simp_all
  | fieldVariants hv hlookup hP hout hinner ih =>
      subst hv
      subst hout
      simp only [Value.toBC, BC.Ty.shape]

theorem Value.WellFormed.write_pres {Δ : TyVarCtx} {Γ : LftCtx} {Α : BC.LftSet}
    {w w' nt old : Value} {P : PathElems}
    (hwf : w.WellFormed D Δ Γ Α)
    (hwrite : Write w P nt w')
    (hread : MutRead w P old)
    (hnt : nt.WellFormed D Δ Γ ∅)
    (hshape : nt.toBC.shape = old.toBC.shape)
    (hnoBot : PathElem.bot ∉ P)
    (hpath : w.UnfoldedPath P) (hD : D.WellFormed) :
    w'.WellFormed D Δ Γ Α := by
  induction hwrite generalizing old Α with
  | ifThenElse hv hp ho hi ih =>
      subst hv; subst hp
      cases hread with
      | base hp hv => cases hp
      | derefBox hv | derefMutBorrow hv | fakeMutLoan hv | virtualBottom hv
      | fieldTuple hv | fieldAdt hv | resLoan hv => cases hv
  | activatedResLoan hv hp ho hi ih
  | activatedResBorrow hv hp ho hi ih | cyclicResLoan hv hp ho hi ih =>
      subst hv; subst hp
      cases hread with
      | base hp hv => cases hp
      | derefBox hv | derefMutBorrow hv | fakeMutLoan hv | virtualBottom hv
      | fieldTuple hv | fieldAdt hv | resLoan hv => cases hv
  | resLoan hv hP hout hinner ih =>
      subst hv
      subst hP
      subst hout
      cases hread with
      | resLoan hv' hP' hreadInner =>
          cases hv'
          injection hP' with he hrest
          subst hrest
          have hwfInner := ih hwf.2.2.2.1 hreadInner hnt hshape
            (by simpa using hnoBot) (hpath.tail rfl)
          have hshapeCurrent := hinner.toBC_shape hreadInner.toRead hshape
          exact ⟨hwf.1, hwf.2.1, hwf.2.2.1, hwfInner,
            (BC.Compat.ofShapeRec hwfInner.toBC hwf.2.2.2.1.toBC (hwfInner.weak hD).toBC_closed
              (hwf.2.2.2.1.weak hD).toBC_closed hshapeCurrent).trans hwf.2.2.2.2.1,
            hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1, by simp, hwf.2.2.2.2.2.2.2.2⟩
      | base hp he => cases hp
      | derefBox hv' | derefMutBorrow hv' | fakeMutLoan hv' | virtualBottom hv'
      | fieldTuple hv' | fieldAdt hv' => cases hv'
  | base hP hout =>
      subst hout
      exact hnt.of_empty_alpha
  | var hv hP hout hinner ih =>
      cases hread with
      | base hP' _ => rw [hP] at hP'; simp at hP'
      | derefBox hv' _ _ => rw [hv] at hv'; simp at hv'
      | derefMutBorrow hv' _ _ => rw [hv] at hv'; simp at hv'
      | fakeMutLoan hv' _ _ => rw [hv] at hv'; simp at hv'
      | virtualBottom hv' _ _ => rw [hv] at hv'; simp at hv'
      | fieldTuple hv' _ _ _ => rw [hv] at hv'; simp at hv'
      | fieldAdt hv' _ _ _ => rw [hv] at hv'; simp at hv'
      | resLoan hv' _ _ => rw [hv] at hv'; simp at hv'
  | fieldVariants hv hlookup hP hout hinner ih =>
      cases hread with
      | base hP' _ => rw [hP] at hP'; simp at hP'
      | derefBox hv' _ _ => rw [hv] at hv'; simp at hv'
      | derefMutBorrow hv' _ _ => rw [hv] at hv'; simp at hv'
      | fakeMutLoan hv' _ _ => rw [hv] at hv'; simp at hv'
      | virtualBottom hv' _ _ => rw [hv] at hv'; simp at hv'
      | fieldTuple hv' _ _ _ => rw [hv] at hv'; simp at hv'
      | fieldAdt hv' _ _ _ => rw [hv] at hv'; simp at hv'
      | resLoan hv' _ _ => rw [hv] at hv'; simp at hv'
  | derefBox hv hP hout hinner ih =>
      subst hv
      subst hout
      cases hread with
      | derefBox hv' hP' hreadInner =>
          injection hv'
          subst_vars
          injection hP' with _ hrest
          subst hrest
          exact ih hwf hreadInner hnt hshape
            (by simpa using hnoBot) (hpath.tail rfl)
      | _ => simp_all
  | derefMutBorrow hv hP hout hinner ih =>
      subst hv
      subst hout
      cases hread with
      | derefMutBorrow hv' hP' hreadInner =>
          injection hv'
          subst_vars
          injection hP' with _ hrest
          subst hrest
          have hwfInner := ih hwf.2.2.2.1 hreadInner hnt hshape
            (by simpa using hnoBot) (hpath.tail rfl)
          have hshapeCurrent :=
            hinner.toBC_shape hreadInner.toRead hshape
          refine ⟨hwf.1, ?_, hwf.2.2.1, hwfInner, hwf.2.2.2.2⟩
          exact BC.Compat.trans
            (BC.Compat.ofShapeRec hwfInner.toBC hwf.2.2.2.1.toBC (hwfInner.weak hD).toBC_closed
              (hwf.2.2.2.1.weak hD).toBC_closed hshapeCurrent) hwf.2.1
      | _ => simp_all
  | pinnedMutBorrow hv hP hout hinner ih =>
      subst hv; subst hP
      cases hread with
      | base hp hv => cases hp
      | derefBox hv | derefMutBorrow hv | fakeMutLoan hv | virtualBottom hv
      | fieldTuple hv | fieldAdt hv | resLoan hv => cases hv
  | cyclicMutBorrow hv hP hout hinner ih =>
      cases hread with
      | base _ he => simp_all
      | _ => simp_all
  | virtualMutLoan hv hP hout hinner ih =>
      cases hread with
      | base _ he => simp_all
      | _ => simp_all
  | fakeMutLoan hv hP hout hinner ih =>
      subst hv
      subst hout
      cases hread with
      | fakeMutLoan hv' hP' hreadInner =>
          injection hv'
          subst_vars
          injection hP' with _ hrest
          subst hrest
          exact ih hwf hreadInner hnt hshape
            (by simpa using hnoBot) (hpath.tail rfl)
      | _ => simp_all
  | bot hv hP hout hinner ih =>
      exact (hnoBot (by rw [hP]; simp)).elim
  | deadMutBorrow hv hP hout hinner ih =>
      exact (hnoBot (by rw [hP]; simp)).elim
  | deadShrBorrow hv hP hout hinner ih =>
      exact (hnoBot (by rw [hP]; simp)).elim
  | shrLoan hv hP hout hinner ih =>
      cases hread with
      | base _ he => simp_all
      | _ => simp_all
  | @fieldTuple source new out component target vs index
      projs Pi hv hlookup hP hout hinner ih =>
      subst hv
      subst hout
      cases hread with
      | @fieldTuple _ readComponent _ readValues readIndex
          _ readPi hv' hlookup' hP' hreadInner =>
          injection hv'
          subst_vars
          injection hP' with hiEq hrest
          injection hiEq with hiEq'
          subst hiEq'
          subst hrest
          have hcomponent :=
            Option.some.inj (hlookup.symm.trans hlookup')
          subst_vars
          obtain ⟨hi, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          have hwf_i := Values.WellFormed.get hwf _ hi
          rw [hget] at hwf_i
          exact Values.WellFormed.set hwf hi
            (ih hwf_i hreadInner hnt hshape
              (by simpa using hnoBot)
              (hpath.tail (by simpa [Value.childAt] using hlookup)))
      | _ => simp_all

  | @fieldAdt source new out υ_f υ' T n? consFlag αs τs υs ηs ζ φ
      f projs Pi hv hlookup hP hout hinner ih =>
      subst hv
      subst hout
      have hcons : consFlag = true := by
        subst hP
        exact hpath.adt_cons
      subst hcons
      cases hread with
      | fieldAdt hv' hlookup' hP' hreadInner =>
          injection hv' with hT hn hc hα hτ hυ hη hζ hφ
          subst_vars
          injection hP' with hiEq hrest
          injection hiEq with hiEq'
          subst hiEq'
          subst hrest
          have hcomponent :=
            Option.some.inj (hlookup.symm.trans hlookup')
          subst hcomponent
          obtain ⟨hf, hget⟩ :=
            List.getElem?_eq_some_iff.mp hlookup
          obtain ⟨T_d, hd, hshapeADT, hlenα, hlenτs, hnlt, hcons, hnc, hlenυ, hcompat, hhas,
            hwfυs, hwfa⟩ := hwf
          have hwf_f : υ_f.WellFormed D Δ Γ Α := by
            have h := Values.WellFormed.get hwfυs f hf
            rwa [hget] at h
          have hwf' : υ'.WellFormed D Δ Γ Α :=
            ih hwf_f hreadInner hnt hshape
              (by simpa using hnoBot) (hpath.tail (by simpa [Value.childAt] using hlookup))
          have hinnerShape :=
            Write.toBC_shape hinner hreadInner.toRead hshape
          refine ⟨T_d, hd, hshapeADT, hlenα, hlenτs, hnlt, hcons, hnc, ?_, ?_, ?_,
            Values.WellFormed.set hwfυs hf hwf', hwfa⟩
          · simpa using hlenυ
          rotate_left
          · intro h
            cases h
          intro k hk hk'
          by_cases hkf : k = f
          · subst hkf
            have hμc :=
              hcompat k (by simpa using hk) hk'
            rw [hget] at hμc
            rw [List.getElem_set_self]
            exact BC.Compat.trans
              (BC.Compat.ofShapeRec hwf'.toBC hwf_f.toBC (hwf'.weak hD).toBC_closed
                (hwf_f.weak hD).toBC_closed hinnerShape) hμc
          · rw [List.getElem_set_ne (Ne.symm hkf)]
            exact hcompat k (by simpa using hk) hk'
      | _ => simp_all

theorem update_forall {P : Value → Prop} {Ω : Env} {i : Nat}
    {b : Binder} {w0 w' : Value}
    (hget : Ω.bindings[i]? = some (b, w0))
    (hall : ∀ q ∈ Ω.bindings, P q.2)
    (hw' : P w') :
    ∀ q ∈ (Ω.update i w').bindings, P q.2 := by
  intro q hq
  rw [Env.bindings_update _ _ _ hget] at hq
  rcases List.mem_or_eq_of_mem_set hq with hq | rfl
  · exact hall q hq
  · exact hw'

private theorem writeBot_readI {w w' r : Value} {Pi R : PathElems}
    {τ_v : BC.Ty}
    (hwrite : Write w Pi (.bot none τ_v) w')
    (hread : Read w' R r) :
    (PathElems.Disjoint Pi R ∧ Read w R r) ∨
    (∃ S, R = Pi ++ S ∧ Read (.bot none τ_v) S r) ∨
    (∃ S, Pi = R ++ S ∧ S ≠ [] ∧
      ∃ mid, Read w R mid ∧ Write mid S (.bot none τ_v) r) := by
  rcases Classical.em (Pi <+: R) with hprefix | hprefix
  · obtain ⟨S, rfl⟩ := hprefix
    right
    left
    refine ⟨S, rfl, ?_⟩
    obtain ⟨mid, hmid, hrest⟩ := hread.split
    have hmidEq : mid = .bot none τ_v :=
      Read.det hmid (Write.readback hwrite)
    subst mid
    exact hrest
  · rcases Classical.em (R <+: Pi) with hprefix' | hprefix'
    · obtain ⟨S, rfl⟩ := hprefix'
      have hS : S ≠ [] := by
        rintro rfl
        exact hprefix (by simp)
      right
      right
      obtain ⟨mid, mid', hreadMid, hwriteMid, hwriteOuter⟩ :=
        Write.split hwrite
      refine ⟨S, rfl, hS, mid, hreadMid, ?_⟩
      have hreadBack : Read w' R mid' :=
        Write.readback hwriteOuter
      have heq := Read.det hread hreadBack
      subst mid'
      exact hwriteMid
    · exact Or.inl
        ⟨⟨hprefix, hprefix'⟩,
          (Write.read_disjoint_value hwrite
            ⟨hprefix, hprefix'⟩).mp hread⟩

private theorem read_bot_eq {τ : BC.Ty} {P : PathElems} {r : Value}
    (h : Read (.bot none τ) P r) :
    P = [] ∧ r = .bot none τ := by
  cases h with
  | base hP hv => exact ⟨hP, hv⟩
  | _ => simp at *

private theorem reloc_zero {Ω Ω' : Env} {w v r : Value}
    {Pi Q : PathElems} {i : Nat}
    (hlook : Ω.lookup i = some w)
    (hreadV : Read w Pi v) :
    EnvRead (Env.consAnon v Ω') ⟨0, Q⟩ r ↔
      EnvRead Ω ⟨i, Pi ++ Q⟩ r := by
  rw [consAnon_envRead_zero]
  constructor
  · intro h
    exact EnvRead.base hlook (hreadV.append h)
  · intro h
    cases h with
    | base hlook' hread =>
        rw [hlook] at hlook'
        injection hlook' with heq
        subst heq
        obtain ⟨mid, hprefix, hrest⟩ := hread.split
        have heq := Read.det hprefix hreadV
        subst mid
        exact hrest

private theorem reloc_succ_ne {Ω : Env} {v r w' : Value}
    {R : PathElems} {i k : Nat}
    (hne : k ≠ i) :
    EnvRead (Env.consAnon v (Ω.update i w')) ⟨k + 1, R⟩ r ↔
      EnvRead Ω ⟨k, R⟩ r := by
  rw [consAnon_envRead_succ]
  constructor
  · intro h
    cases h with
    | base hlook hread =>
        rw [Env.lookup_update_ne (fun h => hne h.symm)] at hlook
        exact EnvRead.base hlook hread
  · intro h
    cases h with
    | base hlook hread =>
        exact EnvRead.base
          (by
            rw [Env.lookup_update_ne (fun h => hne h.symm)]
            exact hlook)
          hread

private theorem reloc_succ_self {Ω : Env} {v r w w' : Value}
    {R : PathElems} {i : Nat}
    (hlook : Ω.lookup i = some w) :
    EnvRead (Env.consAnon v (Ω.update i w')) ⟨i + 1, R⟩ r ↔
      Read w' R r := by
  rw [consAnon_envRead_succ]
  constructor
  · intro h
    cases h with
    | base hlook' hread =>
        rw [Env.lookup_update_self hlook] at hlook'
        injection hlook' with heq
        subst heq
        exact hread
  · intro h
    exact EnvRead.base (Env.lookup_update_self hlook) h

def Relocated (i : Nat) (Pi : PathElems) (source target : Path) : Prop :=
  target = ⟨source.pos + 1, source.projs⟩ ∨
  (source.pos = i ∧
    ∃ Q, source.projs = Pi ++ Q ∧ target = ⟨0, Q⟩)

theorem Relocated.append {i : Nat} {Pi : PathElems}
    {source target : Path}
    (h : Relocated i Pi source target) (e : PathElem) :
    Relocated i Pi (source ++ [e]) (target ++ [e]) := by
  rcases h with rfl | ⟨hpos, Q, hprojs, rfl⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨hpos, Q ++ [e], by
      change source.projs ++ [e] = Pi ++ (Q ++ [e])
      rw [hprojs]
      simp [List.append_assoc], rfl⟩

theorem Relocated.source_inj {i : Nat} {Pi : PathElems}
    {σ σ' ρ : Path}
    (h : Relocated i Pi σ ρ) (h' : Relocated i Pi σ' ρ) :
    σ = σ' := by
  rcases h with hs | ⟨hi, Q, hP, hρ⟩
  · rcases h' with hs' | ⟨_, Q', _, hρ'⟩
    · have heq : (⟨σ.pos + 1, σ.projs⟩ : Path) =
          ⟨σ'.pos + 1, σ'.projs⟩ := hs.symm.trans hs'
      obtain ⟨p, P⟩ := σ
      obtain ⟨p', P'⟩ := σ'
      injection heq with hpos hprojs
      have hp : p = p' := Nat.succ.inj (by simpa using hpos)
      subst p'
      congr
    · have heq : (⟨σ.pos + 1, σ.projs⟩ : Path) = ⟨0, Q'⟩ :=
        hs.symm.trans hρ'
      have hpos := congrArg Path.pos heq
      simp at hpos
  · rcases h' with hs' | ⟨hi', Q', hP', hρ'⟩
    · have heq : (⟨0, Q⟩ : Path) = ⟨σ'.pos + 1, σ'.projs⟩ :=
        hρ.symm.trans hs'
      have hpos := congrArg Path.pos heq
      simp at hpos
    · have heq : (⟨0, Q⟩ : Path) = ⟨0, Q'⟩ := hρ.symm.trans hρ'
      injection heq with _ hQ
      obtain ⟨p, P⟩ := σ
      obtain ⟨p', P'⟩ := σ'
      simp only at hi hi' hP hP'
      have hp : p = p' := hi.trans hi'.symm
      subst p'
      congr
      rw [hP, hP', hQ]

private theorem reloc_disj {i : Nat} {Pi : PathElems}
    {source₀ target₀ source₁ target₁ : Path}
    (h₀ : Relocated i Pi source₀ target₀)
    (h₁ : Relocated i Pi source₁ target₁)
    (hdisjoint : Path.Disjoint source₀ source₁) :
    Path.Disjoint target₀ target₁ := by
  obtain ⟨p₀, P₀⟩ := source₀
  obtain ⟨p₁, P₁⟩ := source₁
  simp only [Path.Disjoint, Path.IsPrefix] at hdisjoint ⊢
  rcases h₀ with rfl | ⟨rfl, Q₀, rfl, rfl⟩
  · rcases h₁ with rfl | ⟨hpos, Q₁, hprojs, rfl⟩
    · exact ⟨fun h => hdisjoint.1 ⟨Nat.succ.inj h.1, h.2⟩,
        fun h => hdisjoint.2 ⟨Nat.succ.inj h.1, h.2⟩⟩
    · subst hpos
      subst hprojs
      exact ⟨fun h => Nat.succ_ne_zero _ h.1,
        fun h => Nat.succ_ne_zero _ h.1.symm⟩
  · rcases h₁ with rfl | ⟨hpos, Q₁, hprojs, rfl⟩
    · exact ⟨fun h => Nat.succ_ne_zero _ h.1.symm,
        fun h => Nat.succ_ne_zero _ h.1⟩
    · subst hpos
      subst hprojs
      exact ⟨fun h =>
          hdisjoint.1 ⟨rfl,
            (List.prefix_self_append_iff).mpr h.2⟩,
        fun h =>
          hdisjoint.2 ⟨rfl,
            (List.prefix_self_append_iff).mpr h.2⟩⟩

private theorem MutRead.split {v₀ v₂ : Value} {P₀ P₁ : PathElems}
    (h : MutRead v₀ (P₀ ++ P₁) v₂) :
    ∃ v₁, MutRead v₀ P₀ v₁ ∧ MutRead v₁ P₁ v₂ := by
  induction P₀ generalizing v₀ with
  | nil => exact ⟨v₀, .base rfl rfl, h⟩
  | cons e P ih =>
      cases h with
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
      | fakeMutLoan hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .fakeMutLoan hv rfl hleft, hright⟩
      | resLoan hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .resLoan hv rfl hleft, hright⟩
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

/-- Extract the supported physical read returned by BC mutable access.
    Raw annotated mutable places need not have this restricted path. -/
theorem place_mut_read {Ω : Env} {π : Path} {v root : Value}
    (h : Env.MutablePath Ω π v) (hl : Ω.lookup π.pos = some root) :
    MutRead root π.projs v := h root hl

theorem Place.findVarPos_of_closed {Γ : LftCtx} {Ω : Env} {p : BC.Place}
    {v : Value} {π : Path} (h : Place Γ Ω p .mut v π)
    (hclosed : Env.ClosedCycles Ω) : Ω.findVarPos p.var = some π.pos := by
  cases h with
  | base hf hl hp =>
      obtain ⟨Q, hπ, hr, hs, hc⟩ := hp.local_cycles (hclosed.root hl)
        ⟨by simp, fun α => by simp⟩
      simpa [hπ] using hf

theorem ancestor_descendable {w v mid : Value} {Pi S : PathElems}
    (hreadV : MutRead w Pi v)
    (hmid : Read w S mid)
    (hprefix : S <+: Pi)
    (hne : S ≠ Pi) :
    (∃ x, mid = .box x) ∨
    (∃ ℓ α₀ α τ_p_0 τ_p current,
      mid = .mutBorrow ℓ α₀ α τ_p_0 τ_p current) ∨
    (∃ x τ, mid = .bot (some x) τ) ∨
    (∃ vs, mid = .tuple vs) ∨
    (∃ T n? cons αs τs vs ηs ζ φ,
      mid = .adt T n? cons αs τs vs ηs ζ φ) ∨
    (∃ α x, mid = .fakeMutLoan α x) ∨
    (∃ ℓ a₀ a p c vis b₀ b f ts, mid = .resLoan true ℓ a₀ a p c vis b₀ b f ts) := by
  obtain ⟨rest, rfl⟩ := hprefix
  obtain ⟨mid', hleft, hright⟩ := hreadV.split
  have heq := Read.det hleft.toRead hmid
  subst mid'
  cases rest with
  | nil => exact (hne (by simp)).elim
  | cons e rest =>
      cases hright with
      | base hP hv => simp at hP
      | derefBox hv hP hinner => exact Or.inl ⟨_, hv⟩
      | derefMutBorrow hv hP hinner =>
          exact Or.inr (Or.inl ⟨_, _, _, _, _, _, hv⟩)
      | fakeMutLoan hv hP hinner =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hv⟩)))))
      | resLoan hv hP hinner =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, _, _, _, _, hv⟩)))))
      | virtualBottom hv hP hinner =>
          exact Or.inr (Or.inr (Or.inl ⟨_, _, hv⟩))
      | fieldTuple hv hlookup hP hinner =>
          exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hv⟩)))

      | fieldAdt hv hlookup hP hinner =>
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
            ⟨_, _, _, _, _, _, _, _, _, hv⟩))))

theorem write_out_descendable {mid r nt : Value} {S : PathElems}
    (hwrite : Write mid S nt r)
    (hS : S ≠ [])
    (hdesc :
      (∃ x, mid = .box x) ∨
      (∃ ℓ α₀ α τ_p_0 τ_p current,
        mid = .mutBorrow ℓ α₀ α τ_p_0 τ_p current) ∨
      (∃ x τ, mid = .bot (some x) τ) ∨
      (∃ vs, mid = .tuple vs) ∨
      (∃ T n? cons αs τs vs ηs ζ φ,
        mid = .adt T n? cons αs τs vs ηs ζ φ) ∨
      (∃ α x, mid = .fakeMutLoan α x) ∨
      (∃ ℓ a₀ a p c vis b₀ b f ts, mid = .resLoan true ℓ a₀ a p c vis b₀ b f ts)) :
    (∃ x, r = .box x) ∨
    (∃ ℓ α₀ α τ_p_0 τ_p current,
      r = .mutBorrow ℓ α₀ α τ_p_0 τ_p current) ∨
    (∃ x τ, r = .bot (some x) τ) ∨
    (∃ vs, r = .tuple vs) ∨
    (∃ T n? cons αs τs vs ηs ζ φ,
      r = .adt T n? cons αs τs vs ηs ζ φ) ∨
    (∃ α x, r = .fakeMutLoan α x) ∨
    (∃ ℓ a₀ a p c vis b₀ b f ts, r = .resLoan true ℓ a₀ a p c vis b₀ b f ts) := by
  rcases hdesc with ⟨x, rfl⟩ |
      ⟨ℓ, α₀, α, τ_p_0, τ_p, current, rfl⟩ |
      ⟨x, τ, rfl⟩ | ⟨vs, rfl⟩ |
      ⟨T, n?, cons, αs, τs, vs, ηs, ζ, φ, rfl⟩ |
      ⟨α, x, rfl⟩ | ⟨ℓ, a₀, a, p, c, vis, b₀, b, f, ts, rfl⟩
  · cases hwrite with
    | base hP hout => exact (hS hP).elim
    | derefBox hv hP hout hinner => exact Or.inl ⟨_, hout⟩
    | _ => simp only [reduceCtorEq] at *
  · cases hwrite with
    | base hP hout => exact (hS hP).elim
    | derefMutBorrow hv hP hout hinner =>
        exact Or.inr (Or.inl ⟨_, _, _, _, _, _, hout⟩)
    | _ => simp only [reduceCtorEq] at *
  · cases hwrite with
    | base hP hout => exact (hS hP).elim
    | bot hv hP hout hinner =>
        exact Or.inr (Or.inr (Or.inl ⟨_, _, hout⟩))
    | _ => simp only [reduceCtorEq] at *
  · cases hwrite with
    | base hP hout => exact (hS hP).elim
    | fieldTuple hv hlookup hP hout hinner =>
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨_, hout⟩)))
    | _ => simp only [reduceCtorEq] at *
  · cases hwrite with
    | base hP hout => exact (hS hP).elim
    | fieldAdt hv hlookup hP hout hinner =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨_, _, _, _, _, _, _, _, _, hout⟩))))
    | _ => simp only [reduceCtorEq] at *
  · cases hwrite with
    | base hP hout => exact (hS hP).elim
    | fakeMutLoan hv hP hout hinner =>
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨_, _, hout⟩)))))
    | _ => simp only [reduceCtorEq] at *
  · cases hwrite with
    | base hP hout => exact (hS hP).elim
    | resLoan hv hP hout hinner =>
        cases hv
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨_, _, _, _, _, _, _, _, _, _, hout⟩)))))
    | _ => simp only [reduceCtorEq] at *

theorem reloc_in_value {Ω : Env} {v w0 w' r : Value}
    {i : Nat} {Pi : PathElems} {τ_v : BC.Ty} {π : Path}
    (hlook : Ω.lookup i = some w0) (hreadV : Read w0 Pi v)
    (hwrite : Write w0 Pi (.bot none τ_v) w')
    (hread : EnvRead (Env.consAnon v (Ω.update i w')) π r)
    (hnot : r ≠ .bot none τ_v) :
    ∃ source before, Relocated i Pi source π ∧ EnvRead Ω source before ∧
      (r = before ∨ ∃ Q, Q ≠ [] ∧ Write before Q (.bot none τ_v) r) := by
  obtain ⟨pos, projs⟩ := π
  cases pos with
  | zero =>
      exact ⟨⟨i, Pi ++ projs⟩, r, .inr ⟨rfl, projs, rfl, rfl⟩,
        (reloc_zero hlook hreadV).mp hread, .inl rfl⟩
  | succ k =>
      rw [consAnon_envRead_succ] at hread
      by_cases hk : k = i
      · subst k
        cases hread with
        | base hlook' hr =>
            rw [Env.lookup_update_self hlook] at hlook'
            cases Option.some.inj hlook'
            rcases writeBot_readI hwrite hr with ⟨hdisj, hsource⟩ |
              ⟨S, hpath, hbottom⟩ | ⟨S, hpath, hS, mid, hmid, hwriteMid⟩
            · exact ⟨⟨i, projs⟩, r, .inl rfl, .base hlook hsource, .inl rfl⟩
            · exact (hnot (read_bot_eq hbottom).2).elim
            · exact ⟨⟨i, projs⟩, mid, .inl rfl, .base hlook hmid, .inr ⟨S, hS, hwriteMid⟩⟩
      · refine ⟨⟨k, projs⟩, r, .inl rfl, ?_, .inl rfl⟩
        cases hread with
        | base hlook' hi =>
            rw [Env.lookup_update_ne (fun h => hk h.symm)] at hlook'
            exact .base hlook' hi

theorem reloc_in_resLoan {Ω : Env} {v w0 w' : Value}
    {i : Nat} {Pi : PathElems} {τ_v : BC.Ty} {π : Path}
    {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime} {b a : Option Lifetime}
    {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
    (hlook : Ω.lookup i = some w0) (hreadV : MutRead w0 Pi v)
    (hwrite : Write w0 Pi (.bot none τ_v) w')
    (hread : EnvRead (Env.consAnon v (Ω.update i w')) π (.resLoan res ℓ a₀ a p c vis b₀ b f ts)) :
    ∃ source c₀, Relocated i Pi source π ∧
      EnvRead Ω source (.resLoan res ℓ a₀ a p c₀ vis b₀ b f ts) := by
  obtain ⟨source, before, hrel, hr, he | ⟨Q, hQ, hw⟩⟩ :=
    reloc_in_value hlook hreadV.toRead hwrite hread (by simp)
  · subst before
    exact ⟨source, c, hrel, hr⟩
  · cases hw with
    | resLoan hs hp ht hi =>
        cases ht
        subst before
        exact ⟨source, _, hrel, hr⟩
    | base hp ht | var hs hp ht | derefBox hs hp ht | derefMutBorrow hs hp ht | pinnedMutBorrow hs hp ht
    | cyclicMutBorrow hs hp ht
    | virtualMutLoan hs hp ht | fakeMutLoan hs hp ht | activatedResLoan hs hp ht
    | activatedResBorrow hs hp ht | cyclicResLoan hs hp ht | shrLoan hs hp ht
    | bot hs hp ht | deadMutBorrow hs hp ht | deadShrBorrow hs hp ht | fieldTuple hs hg hp ht
        | fieldAdt hs hg hp ht | fieldVariants hs hg hp ht | ifThenElse hs hp ht => cases ht

theorem reloc_in_simple {Ω : Env} {v w0 w' r : Value}
    {i : Nat} {Pi : PathElems} {τ_v : BC.Ty} {π : Path}
    (hlook : Ω.lookup i = some w0)
    (hreadV : MutRead w0 Pi v)
    (hwrite : Write w0 Pi (.bot none τ_v) w')
    (hnd :
      (∀ x, r ≠ .box x) ∧
      (∀ ℓ α₀ α τ_p_0 τ_p current,
        r ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p current) ∧
      (∀ vs, r ≠ .tuple vs) ∧
      (∀ value τ, r ≠ .bot value τ) ∧
      (∀ α value, r ≠ .fakeMutLoan α value) ∧
      (∀ T n? cons αs τs vs {ηs ζ φ},
        r ≠ .adt T n? cons αs τs vs ηs ζ φ))
    (hread : EnvRead
      (Env.consAnon v (Ω.update i w')) π r)
    (hres : ∀ ℓ a₀ a p c vis b₀ b f ts, r ≠ .resLoan true ℓ a₀ a p c vis b₀ b f ts := by
      intros; simp) :
    ∃ source,
      Relocated i Pi source π ∧ EnvRead Ω source r := by
  obtain ⟨pos, projs⟩ := π
  cases pos with
  | zero =>
      exact ⟨⟨i, Pi ++ projs⟩,
        Or.inr ⟨rfl, projs, rfl, rfl⟩,
        (reloc_zero hlook hreadV.toRead).mp hread⟩
  | succ k =>
      rw [consAnon_envRead_succ] at hread
      by_cases hk : k = i
      · subst k
        cases hread with
        | base hlook' hread =>
            rw [Env.lookup_update_self hlook] at hlook'
            injection hlook' with heq
            subst heq
            rcases writeBot_readI hwrite hread with
              ⟨hdisjoint, hsource⟩ |
              ⟨S, hprojs, hbottom⟩ |
              ⟨S, hPi, hS, mid, hmid, hwriteMid⟩
            · exact ⟨⟨i, projs⟩, Or.inl rfl,
                EnvRead.base hlook hsource⟩
            · obtain ⟨_, hvalue⟩ := read_bot_eq hbottom
              exact (hnd.2.2.2.1 _ _ hvalue).elim
            · have hprefix : projs <+: Pi := ⟨S, hPi.symm⟩
              have hne : projs ≠ Pi := by
                rintro rfl
                exact hS (by simpa using hPi.symm)
              rcases write_out_descendable hwriteMid hS
                  (ancestor_descendable hreadV hmid hprefix hne) with
                ⟨x, hx⟩ |
                ⟨ℓ, α₀, α, τ_p_0, τ_p, current, hx⟩ |
                ⟨x, τ, hx⟩ | ⟨vs, hx⟩ |
                ⟨T, n?, cns, αs, τs, vs, ηs, ζ, φ, hx⟩ |
                ⟨α, value, hx⟩ | ⟨ℓ, a₀, a, p, c, vis, b₀, b, f, ts, hx⟩
              · exact (hnd.1 x hx).elim
              · exact (hnd.2.1 ℓ α₀ α τ_p_0 τ_p current hx).elim
              · exact (hnd.2.2.2.1 (some x) τ hx).elim
              · exact (hnd.2.2.1 vs hx).elim
              · exact (hnd.2.2.2.2.2 T n? cns αs τs vs hx).elim
              · exact (hnd.2.2.2.2.1 α value hx).elim
              · exact (hres ℓ a₀ a p c vis b₀ b f ts hx).elim
      · refine ⟨⟨k, projs⟩, Or.inl rfl, ?_⟩
        cases hread with
        | base hlook' hinner =>
            rw [Env.lookup_update_ne (fun h => hk h.symm)] at hlook'
            exact EnvRead.base hlook' hinner

theorem Eread_underPi_bot {Ω : Env} {v w0 w' r : Value}
    {i : Nat} {Pi Q : PathElems} {τ_v : BC.Ty}
    (hlook : Ω.lookup i = some w0)
    (hwrite : Write w0 Pi (.bot none τ_v) w')
    (hread : EnvRead
      (Env.consAnon v (Ω.update i w')) ⟨i + 1, Pi ++ Q⟩ r) :
    r = .bot none τ_v := by
  rw [consAnon_envRead_succ] at hread
  cases hread with
  | base hlook' hread =>
      rw [Env.lookup_update_self hlook] at hlook'
      injection hlook' with heq
      subst heq
      obtain ⟨mid, hprefix, hrest⟩ := hread.split
      have heq := Read.det hprefix (Write.readback hwrite)
      subst mid
      exact (read_bot_eq hrest).2

theorem reloc_read_inj {Ω : Env} {v w0 w' r₀ r₁ : Value}
    {i : Nat} {Pi : PathElems} {τ_v : BC.Ty}
    {source target₀ target₁ : Path}
    (hlook : Ω.lookup i = some w0)
    (hwrite : Write w0 Pi (.bot none τ_v) w')
    (h₀ : Relocated i Pi source target₀)
    (h₁ : Relocated i Pi source target₁)
    (hread₀ : EnvRead
      (Env.consAnon v (Ω.update i w')) target₀ r₀)
    (hread₁ : EnvRead
      (Env.consAnon v (Ω.update i w')) target₁ r₁)
    (hnotBot₀ : ∀ value τ, r₀ ≠ .bot value τ)
    (hnotBot₁ : ∀ value τ, r₁ ≠ .bot value τ) :
    target₀ = target₁ := by
  obtain ⟨j, S⟩ := source
  rcases h₀ with rfl | ⟨hj₀, Q₀, hS₀, rfl⟩
  · rcases h₁ with rfl | ⟨hj₁, Q₁, hS₁, rfl⟩
    · rfl
    · simp only at hj₁ hS₁
      subst hj₁
      subst hS₁
      exact (hnotBot₀ none _
        (Eread_underPi_bot hlook hwrite hread₀)).elim
  · rcases h₁ with rfl | ⟨hj₁, Q₁, hS₁, rfl⟩
    · simp only at hj₀ hS₀
      subst hj₀
      subst hS₀
      exact (hnotBot₁ none _
        (Eread_underPi_bot hlook hwrite hread₁)).elim
    · simp only at hS₀ hS₁
      obtain rfl :=
        List.append_cancel_left (hS₀.symm.trans hS₁)
      rfl

theorem reloc_out_value {Ω Ω' : Env} {v w witness : Value}
    {i : Nat} {Pi : PathElems} {τ_v : BC.Ty} {source : Path}
    (hlook : Ω.lookup i = some w) (hreadV : Read w Pi v)
    (hwrite : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_v) Ω')
    (hread : EnvRead Ω source witness) :
    ∃ target after, Relocated i Pi source target ∧ EnvRead (Env.consAnon v Ω') target after ∧
      (after = witness ∨ ∃ Q, Q ≠ [] ∧ Write witness Q (.bot none τ_v) after) := by
  obtain ⟨j, S⟩ := source
  by_cases hj : j = i
  · subst j
    by_cases hp : Pi <+: S
    · obtain ⟨Q, rfl⟩ := hp
      exact ⟨⟨0, Q⟩, witness, .inr ⟨rfl, Q, rfl, rfl⟩,
        (reloc_zero hlook hreadV).mpr hread, .inl rfl⟩
    · by_cases hq : S <+: Pi
      · obtain ⟨Q, hQ⟩ := hq
        have hn : Q ≠ [] := by
          intro he
          subst Q
          simp only [List.append_nil] at hQ
          exact hp (hQ ▸ List.prefix_rfl)
        have hpath : (⟨i, Pi⟩ : Path) = (⟨i, S⟩ : Path) ++ Q := by
          exact congrArg (Path.mk i) hQ.symm
        rw [hpath] at hwrite
        obtain ⟨before, after, hr, hi, ho⟩ := hwrite.split
        cases hr.det hread
        have hafter : EnvRead Ω' ⟨i, S⟩ after := by
          simpa only [List.append_nil] using
            ho.read_append.mpr (Read.base (projs := []) rfl rfl)
        exact ⟨⟨i + 1, S⟩, after, .inl rfl, consAnon_envRead_succ.mpr hafter,
          .inr ⟨Q, hn, hi⟩⟩
      · have hd : Path.Disjoint ⟨i, Pi⟩ ⟨i, S⟩ := ⟨fun h => hp h.2, fun h => hq h.2⟩
        exact ⟨⟨i + 1, S⟩, witness, .inl rfl,
          consAnon_envRead_succ.mpr ((hwrite.read_disjoint hd).mpr hread), .inl rfl⟩
  · have hd : Path.Disjoint ⟨i, Pi⟩ ⟨j, S⟩ := ⟨fun h => hj h.1.symm, fun h => hj h.1⟩
    exact ⟨⟨j + 1, S⟩, witness, .inl rfl,
      consAnon_envRead_succ.mpr ((hwrite.read_disjoint hd).mpr hread), .inl rfl⟩

theorem reloc_out_resLoan {Ω Ω' : Env} {v w : Value}
    {i : Nat} {Pi : PathElems} {τ_v : BC.Ty} {source : Path}
    {res vis : Bool} {ℓ : LoanId} {a₀ b₀ : Lifetime} {b a : Option Lifetime}
    {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
    (hlook : Ω.lookup i = some w) (hreadV : MutRead w Pi v)
    (hwrite : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_v) Ω')
    (hread : EnvRead Ω source (.resLoan res ℓ a₀ a p c vis b₀ b f ts)) :
    ∃ target c', Relocated i Pi source target ∧
      EnvRead (Env.consAnon v Ω') target (.resLoan res ℓ a₀ a p c' vis b₀ b f ts) := by
  obtain ⟨target, after, hrel, hr, he | ⟨Q, hQ, hw⟩⟩ :=
    reloc_out_value hlook hreadV.toRead hwrite hread
  · subst after
    exact ⟨target, c, hrel, hr⟩
  · cases hw with
    | resLoan hs hp ht hi =>
        cases hs
        subst after
        exact ⟨target, _, hrel, hr⟩
    | base hp ht => exact (hQ hp).elim
    | var hs | derefBox hs | derefMutBorrow hs | pinnedMutBorrow hs
    | cyclicMutBorrow hs | virtualMutLoan hs | fakeMutLoan hs | activatedResLoan hs
    | activatedResBorrow hs | cyclicResLoan hs | shrLoan hs | bot hs | deadMutBorrow hs | deadShrBorrow hs | fieldTuple hs
    | fieldAdt hs | fieldVariants hs | ifThenElse hs => cases hs

theorem reloc_out_simple {Ω Ω' : Env} {v w witness : Value}
    {i : Nat} {Pi : PathElems} {τ_v : BC.Ty} {source : Path}
    (hlook : Ω.lookup i = some w)
    (hreadV : MutRead w Pi v)
    (hwrite : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_v) Ω')
    (hnd :
      (∀ x, witness ≠ .box x) ∧
      (∀ ℓ α₀ α τ_p_0 τ_p current,
        witness ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p current) ∧
      (∀ value τ, witness ≠ .bot value τ) ∧
      (∀ vs, witness ≠ .tuple vs) ∧
      (∀ α value, witness ≠ .fakeMutLoan α value) ∧
      (∀ T n? cons αs τs vs {ηs ζ φ},
        witness ≠ .adt T n? cons αs τs vs ηs ζ φ))
    (hread : EnvRead Ω source witness)
    (hres : ∀ ℓ a₀ a p c vis b₀ b f ts, witness ≠ .resLoan true ℓ a₀ a p c vis b₀ b f ts := by
      intros; simp) :
    ∃ target,
      Relocated i Pi source target ∧
      EnvRead (Env.consAnon v Ω') target witness := by
  obtain ⟨j, S⟩ := source
  by_cases hj : j = i
  · subst j
    rcases Classical.em (Pi <+: S) with hprefix | hprefix
    · obtain ⟨Q, rfl⟩ := hprefix
      exact ⟨⟨0, Q⟩, Or.inr ⟨rfl, Q, rfl, rfl⟩,
        (reloc_zero hlook hreadV.toRead).mpr hread⟩
    · rcases Classical.em (S <+: Pi) with hprefix' | hprefix'
      · have hne : S ≠ Pi := by
          rintro rfl
          exact hprefix List.prefix_rfl
        cases hread with
        | base hlook' hinner =>
            rw [hlook] at hlook'
            injection hlook' with heq
            subst heq
            rcases ancestor_descendable
                hreadV hinner hprefix' hne with
              ⟨x, hx⟩ |
              ⟨ℓ, α₀, α, τ_p_0, τ_p, current, hx⟩ |
              ⟨x, τ, hx⟩ | ⟨vs, hx⟩ |
              ⟨T, n?, cns, αs, τs, vs, ηs, ζ, φ, hx⟩ |
              ⟨α, value, hx⟩ | ⟨ℓ, a₀, a, p, c, vis, b₀, b, f, ts, hx⟩
            · exact (hnd.1 x hx).elim
            · exact (hnd.2.1 ℓ α₀ α τ_p_0 τ_p current hx).elim
            · exact (hnd.2.2.1 (some x) τ hx).elim
            · exact (hnd.2.2.2.1 vs hx).elim
            · exact (hnd.2.2.2.2.2 T n? cns αs τs vs hx).elim
            · exact (hnd.2.2.2.2.1 α value hx).elim
            · exact (hres ℓ a₀ a p c vis b₀ b f ts hx).elim
      · have hdisjoint :
            Path.Disjoint ⟨i, Pi⟩ ⟨i, S⟩ :=
          ⟨fun h => hprefix h.2, fun h => hprefix' h.2⟩
        exact ⟨⟨i + 1, S⟩, Or.inl rfl,
          (consAnon_envRead_succ).mpr
            ((EnvWrite.read_disjoint hwrite hdisjoint).mpr hread)⟩
  · have hdisjoint :
        Path.Disjoint ⟨i, Pi⟩ ⟨j, S⟩ :=
      ⟨fun h => hj h.1.symm, fun h => hj h.1⟩
    exact ⟨⟨j + 1, S⟩, Or.inl rfl,
      (consAnon_envRead_succ).mpr
        ((EnvWrite.read_disjoint hwrite hdisjoint).mpr hread)⟩

theorem PlaceEval.reloc_out {Γ : LftCtx} {Ω Ω' : Env}
    {v w : Value} {i : Nat} {Pi : PathElems} {τ_v : BC.Ty}
    (hlook : Ω.lookup i = some w)
    (hreadV : MutRead w Pi v)
    (hwrite : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_v) Ω')
    {π π' ρ : Path} {u u' : Value} {P : Projs} {k : Capa}
    (hrel : Relocated i Pi π ρ)
    (h : PlaceEval Γ Ω π u P k u' π') :
    ∃ ρ',
      Relocated i Pi π' ρ' ∧
      PlaceEval Γ (Env.consAnon v Ω') ρ u P k u' ρ' := by
  induction h generalizing ρ with
  | enterReservedLoan hu hk hi ih =>
      obtain ⟨ρ', hrel', hp⟩ := ih (hrel.append .loan)
      exact ⟨ρ', hrel', .enterReservedLoan hu hk hp⟩
  | enterActivatedResLoan hu hi ih =>
      obtain ⟨ρ', hrel', hp⟩ := ih (hrel.append .loan)
      exact ⟨ρ', hrel', .enterActivatedResLoan hu hp⟩
  | enterActivatedResBorrow hu hi ih =>
      obtain ⟨ρ', hrel', hp⟩ := ih (hrel.append .loan)
      exact ⟨ρ', hrel', .enterActivatedResBorrow hu hp⟩
  | cyclicResBorrow hu hP hc hr hi ih =>
      obtain ⟨ρ_l, hrel_l, hr'⟩ :=
        reloc_out_simple hlook hreadV hwrite
          ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hr
      obtain ⟨ρ', hrel', hp⟩ := ih (hrel_l.append .loan)
      exact ⟨ρ', hrel', .cyclicResBorrow hu hP hc hr' hp⟩
  | base hP hu =>
      exact ⟨ρ, hrel, .base hP hu⟩
  | ifThenElse hu hi ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .ifThenElse)
      exact ⟨ρ', hrel', .ifThenElse hu hpe⟩
  | derefBox hu hP _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .deref)
      exact ⟨ρ', hrel', .derefBox hu hP hpe⟩
  | derefMutBorrow hu hP hallow _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .deref)
      exact ⟨ρ', hrel', .derefMutBorrow hu hP hallow hpe⟩
  | derefPinnedMutBorrow hu hP hallow _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .deref)
      exact ⟨ρ', hrel', .derefPinnedMutBorrow hu hP hallow hpe⟩
  | derefMutBorrowDerefCapa hu hP hk hle _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .deref)
      exact ⟨ρ', hrel',
        .derefMutBorrowDerefCapa hu hP hk hle hpe⟩
  | derefShrBorrow hu hloan hallow _ ih =>
      obtain ⟨ρ_l, hrel_l, hloan'⟩ :=
        reloc_out_simple hlook hreadV hwrite
          ⟨by simp, by simp, by simp, by simp, by simp⟩ hloan
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel_l.append .loan)
      exact ⟨ρ', hrel',
        .derefShrBorrow hu hloan' hallow hpe⟩
  | enterSharedLoan hu hk _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .loan)
      exact ⟨ρ', hrel', .enterSharedLoan hu hk hpe⟩
  | enterVirtualMutLoan hu hallow _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .loan)
      exact ⟨ρ', hrel', .enterVirtualMutLoan hu hallow hpe⟩
  | cyclicMutLoan hu hread_b _ ih =>
      /- The environment jump: relocate the read of the matching cyclic mutable
         borrow (which `MutRead` never descends into) and continue at
         `π_b ++ [cycle]`, exactly as for `PlaceProj-Deref-SharedBorrow`. -/
      obtain ⟨ρ_b, hrel_b, hread_b'⟩ :=
        reloc_out_simple hlook hreadV hwrite
          ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hread_b
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel_b.append .cycle)
      exact ⟨ρ', hrel', .cyclicMutLoan hu hread_b' hpe⟩
  | enterFakeMutLoan hu _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .loan)
      exact ⟨ρ', hrel', .enterFakeMutLoan hu hpe⟩
  | enterVirtualBottom hu _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .bot)
      exact ⟨ρ', hrel', .enterVirtualBottom hu hpe⟩
  | enterDeadMutBorrow hu _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .bot)
      exact ⟨ρ', hrel', .enterDeadMutBorrow hu hpe⟩
  | enterDeadShrBorrow hu _ ih =>
      obtain ⟨ρ', hrel', hpe⟩ := ih (hrel.append .bot)
      exact ⟨ρ', hrel', .enterDeadShrBorrow hu hpe⟩
  | @fieldTuple π₀ π₁ source component out vs index
      P₀ Q capa hu hlookup hP hinner ih =>
      obtain ⟨ρ', hrel', hpe⟩ :=
        ih (hrel.append (.field index))
      exact ⟨ρ', hrel', .fieldTuple hu hlookup hP hpe⟩

  | fieldAdt hu hlookup hP hinner ih =>
      obtain ⟨ρ', hrel', hpe⟩ :=
        ih (hrel.append (.field _))
      exact ⟨ρ', hrel', .fieldAdt hu hlookup hP hpe⟩
  | fieldVariants hu hlookup hP hinner ih =>
      obtain ⟨ρ', hrel', hpe⟩ :=
        ih (hrel.append (.field _))
      exact ⟨ρ', hrel', .fieldVariants hu hlookup hP hpe⟩

theorem reloc_in_mutBorrow {Ω : Env} {v w0 w' : Value}
    {i : Nat} {Pi : PathElems} {τ_v : BC.Ty}
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {current : Value}
    (hlook : Ω.lookup i = some w0)
    (hreadV : MutRead w0 Pi v)
    (hwrite : Write w0 Pi (.bot none τ_v) w')
    (hread : EnvRead (Env.consAnon v (Ω.update i w')) π
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p current)) :
    ∃ source current₀,
      Relocated i Pi source π ∧
      EnvRead Ω source (.mutBorrow ℓ α₀ α τ_p_0 τ_p current₀) := by
  obtain ⟨pos, projs⟩ := π
  cases pos with
  | zero =>
      exact ⟨⟨i, Pi ++ projs⟩, current,
        Or.inr ⟨rfl, projs, rfl, rfl⟩,
        (reloc_zero hlook hreadV.toRead).mp hread⟩
  | succ k =>
      rw [consAnon_envRead_succ] at hread
      by_cases hk : k = i
      · subst k
        cases hread with
        | base hlook' hread =>
            rw [Env.lookup_update_self hlook] at hlook'
            injection hlook' with heq
            subst heq
            rcases writeBot_readI hwrite hread with
              ⟨hdisjoint, hsource⟩ |
              ⟨S, hprojs, hbottom⟩ |
              ⟨S, hPi, hS, mid, hmid, hwriteMid⟩
            · exact ⟨⟨i, projs⟩, current, Or.inl rfl,
                EnvRead.base hlook hsource⟩
            · obtain ⟨_, hvalue⟩ := read_bot_eq hbottom
              simp at hvalue
            · have hprefix : projs <+: Pi := ⟨S, hPi.symm⟩
              have hne : projs ≠ Pi := by
                rintro rfl
                exact hS (by simpa using hPi.symm)
              rcases ancestor_descendable
                  hreadV hmid hprefix hne with
                ⟨x, rfl⟩ |
                ⟨ℓ₀, α₀₀, α₀', τ_p₀₀, τ_p₀, current₀, rfl⟩ |
                ⟨x, τ, rfl⟩ | ⟨vs, rfl⟩ |
                ⟨T_f, n?_f, cons_f, αs_f, τs_f, vs_f, ηs_f, ζ_f, φ_f, rfl⟩ |
                ⟨α_f, value_f, rfl⟩ | ⟨ℓ_f, a₀_f, a_f, p_f, c_f, vis_f, b₀_f, b_f, f_f, ts_f, rfl⟩
              · cases hwriteMid with
                | base _ _ => simp only [reduceCtorEq] at *
                | _ => simp only [reduceCtorEq] at *
              · cases hwriteMid with
                | derefMutBorrow hv hP hout hinner =>
                    injection hv with hvℓ hvα₀ hvα hvτ_p_0 hvτ_p hvcurrent
                    injection hout with hℓ hα₀ hα hτ_p_0 hτ_p hcurrent
                    have heℓ : ℓ₀ = ℓ := hvℓ.trans hℓ.symm
                    have heα₀ : α₀₀ = α₀ := hvα₀.trans hα₀.symm
                    have heα : α₀' = α := hvα.trans hα.symm
                    have heτ_p_0 : τ_p₀₀ = τ_p_0 :=
                      hvτ_p_0.trans hτ_p_0.symm
                    have heτ_p : τ_p₀ = τ_p :=
                      hvτ_p.trans hτ_p.symm
                    rw [heℓ, heα₀, heα, heτ_p_0, heτ_p] at hmid
                    exact ⟨⟨i, projs⟩, current₀, Or.inl rfl,
                      EnvRead.base hlook hmid⟩
                | base hP hout => exact (hS hP).elim
                | _ => simp only [reduceCtorEq] at *
              · cases hwriteMid with
                | base _ _ => simp only [reduceCtorEq] at *
                | _ => simp only [reduceCtorEq] at *
              · cases hwriteMid with
                | base _ _ => simp only [reduceCtorEq] at *
                | _ => simp only [reduceCtorEq] at *
              · cases hwriteMid with
                | base _ _ => simp only [reduceCtorEq] at *
                | _ => simp only [reduceCtorEq] at *
              · cases hwriteMid with
                | base _ _ => simp only [reduceCtorEq] at *
                | _ => simp only [reduceCtorEq] at *
              · cases hwriteMid with
                | base _ _ => simp only [reduceCtorEq] at *
                | _ => simp only [reduceCtorEq] at *
      · refine ⟨⟨k, projs⟩, current, Or.inl rfl, ?_⟩
        cases hread with
        | base hlook' hinner =>
            rw [Env.lookup_update_ne (fun h => hk h.symm)] at hlook'
            exact EnvRead.base hlook' hinner

theorem reloc_in_pinnedMutBorrow {Ω : Env} {v w0 w' : Value}
    {i : Nat} {Pi : PathElems} {τ_v : BC.Ty}
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p τ_c : BC.Ty} {current : Value}
    (hlook : Ω.lookup i = some w0)
    (hreadV : MutRead w0 Pi v)
    (hwrite : Write w0 Pi (.bot none τ_v) w')
    (hread : EnvRead (Env.consAnon v (Ω.update i w')) π
      (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c current)) :
    ∃ source current₀,
      Relocated i Pi source π ∧
      EnvRead Ω source (.pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c current₀) := by
  obtain ⟨pos, projs⟩ := π
  cases pos with
  | zero =>
      exact ⟨⟨i, Pi ++ projs⟩, current,
        Or.inr ⟨rfl, projs, rfl, rfl⟩,
        (reloc_zero hlook hreadV.toRead).mp hread⟩
  | succ k =>
      rw [consAnon_envRead_succ] at hread
      by_cases hk : k = i
      · subst k
        cases hread with
        | base hlook' hread =>
            rw [Env.lookup_update_self hlook] at hlook'
            injection hlook' with heq
            subst heq
            rcases writeBot_readI hwrite hread with
              ⟨hdisjoint, hsource⟩ |
              ⟨S, hprojs, hbottom⟩ |
              ⟨S, hPi, hS, mid, hmid, hwriteMid⟩
            · exact ⟨⟨i, projs⟩, current, Or.inl rfl,
                EnvRead.base hlook hsource⟩
            · obtain ⟨_, hvalue⟩ := read_bot_eq hbottom
              simp at hvalue
            · have hprefix : projs <+: Pi := ⟨S, hPi.symm⟩
              have hne : projs ≠ Pi := by
                rintro rfl
                exact hS (by simpa using hPi.symm)
              rcases ancestor_descendable
                  hreadV hmid hprefix hne with
                ⟨x, rfl⟩ |
                ⟨ℓ₀, α₀₀, α₀', τ_p₀₀, τ_p₀, current₀, rfl⟩ |
                ⟨x, τ, rfl⟩ | ⟨vs, rfl⟩ |
                ⟨T_f, n?_f, cons_f, αs_f, τs_f, vs_f, ηs_f, ζ_f, φ_f, rfl⟩ |
                ⟨α_f, value_f, rfl⟩ | ⟨ℓ_f, a₀_f, a_f, p_f, c_f, vis_f, b₀_f, b_f, f_f, ts_f, rfl⟩
              · cases hwriteMid with
                | base _ _ => simp only [reduceCtorEq] at *
                | _ => simp only [reduceCtorEq] at *
              · cases hwriteMid with
                | base hP hout => exact (hS hP).elim
                | _ => simp only [reduceCtorEq] at *
              · cases hwriteMid with
                | base _ _ => simp only [reduceCtorEq] at *
                | _ => simp only [reduceCtorEq] at *
              · cases hwriteMid with
                | base _ _ => simp only [reduceCtorEq] at *
                | _ => simp only [reduceCtorEq] at *
              · cases hwriteMid with
                | base _ _ => simp only [reduceCtorEq] at *
                | _ => simp only [reduceCtorEq] at *
              · cases hwriteMid with
                | base _ _ => simp only [reduceCtorEq] at *
                | _ => simp only [reduceCtorEq] at *
              · cases hwriteMid with
                | base _ _ => simp only [reduceCtorEq] at *
                | _ => simp only [reduceCtorEq] at *
      · refine ⟨⟨k, projs⟩, current, Or.inl rfl, ?_⟩
        cases hread with
        | base hlook' hinner =>
            rw [Env.lookup_update_ne (fun h => hk h.symm)] at hlook'
            exact EnvRead.base hlook' hinner

theorem reloc_out_mutBorrow {Ω Ω' : Env} {v w0 : Value}
    {i : Nat} {Pi : PathElems} {τ_v : BC.Ty}
    {source : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {current₀ : Value}
    (hlook : Ω.lookup i = some w0)
    (hreadV : MutRead w0 Pi v)
    (hwrite : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_v) Ω')
    (hread : EnvRead Ω source
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p current₀)) :
    ∃ target current,
      Relocated i Pi source target ∧
      EnvRead (Env.consAnon v Ω') target
        (.mutBorrow ℓ α₀ α τ_p_0 τ_p current) := by
  obtain ⟨j, S⟩ := source
  by_cases hj : j = i
  · subst j
    rcases Classical.em (Pi <+: S) with hprefix | hprefix
    · obtain ⟨Q, rfl⟩ := hprefix
      exact ⟨⟨0, Q⟩, current₀,
        Or.inr ⟨rfl, Q, rfl, rfl⟩,
        (reloc_zero hlook hreadV.toRead).mpr hread⟩
    · rcases Classical.em (S <+: Pi) with hprefix' | hprefix'
      · obtain ⟨rest, hPi⟩ := hprefix'
        have hrest : rest ≠ [] := by
          rintro rfl
          simp only [List.append_nil] at hPi
          subst Pi
          exact hprefix List.prefix_rfl
        cases hwrite with
        | @base old out hlook' hwriteValue hΩ =>
            change Ω.lookup i = some old at hlook'
            change Write old Pi (.bot none τ_v) out at hwriteValue
            obtain rfl : w0 = old :=
              Option.some.inj (hlook.symm.trans hlook')
            subst hΩ
            rw [← hPi] at hwriteValue
            obtain ⟨mid, mid', hreadMid, hwriteMid,
                hwriteOuter⟩ := Write.split hwriteValue
            cases hread with
            | base hlookSource hreadSource =>
                rw [hlook] at hlookSource
                injection hlookSource with heq
                subst heq
                have hmidEq := Read.det hreadMid hreadSource
                subst mid
                cases hwriteMid with
                | @derefMutBorrow _ _ _ ℓ' α₀' α' τ_p₀' τ_p'
                    currentOld currentNew projs rest
                    hv hP hout hinner =>
                    injection hv
                    subst_vars
                    refine ⟨⟨i + 1, S⟩, currentNew,
                      Or.inl rfl, ?_⟩
                    rw [consAnon_envRead_succ]
                    exact EnvRead.base
                      (Env.lookup_update_self hlook)
                      (by
                        simpa using Write.readback hwriteOuter)
                | base hP hout => exact (hrest hP).elim
                | _ => simp only [reduceCtorEq] at *
      · have hdisjoint :
            Path.Disjoint ⟨i, Pi⟩ ⟨i, S⟩ :=
          ⟨fun h => hprefix h.2, fun h => hprefix' h.2⟩
        exact ⟨⟨i + 1, S⟩, current₀, Or.inl rfl,
          (consAnon_envRead_succ).mpr
            ((EnvWrite.read_disjoint hwrite hdisjoint).mpr hread)⟩
  · have hdisjoint :
        Path.Disjoint ⟨i, Pi⟩ ⟨j, S⟩ :=
      ⟨fun h => hj h.1.symm, fun h => hj h.1⟩
    exact ⟨⟨j + 1, S⟩, current₀, Or.inl rfl,
      (consAnon_envRead_succ).mpr
        ((EnvWrite.read_disjoint hwrite hdisjoint).mpr hread)⟩

/-- Every value that *is* a loan (mutable, cyclic mutable or shared) is a shape
    `MutRead` never descends into. -/
private theorem loanId_notDescendable {r : Value} {ℓ : LoanId}
    (h : r.loanId = some ℓ) :
    (∀ x, r ≠ .box x) ∧
    (∀ ℓ' α₀ α τ_p_0 τ_p current, r ≠ .mutBorrow ℓ' α₀ α τ_p_0 τ_p current) ∧
    (∀ vs, r ≠ .tuple vs) ∧
    (∀ value τ, r ≠ .bot value τ) ∧
    (∀ α value, r ≠ .fakeMutLoan α value) ∧
    (∀ T n? cons αs τs vs {ηs ζ φ}, r ≠ .adt T n? cons αs τs vs ηs ζ φ) := by
  cases r with
  | ifThenElse => simp [Value.loanId] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow => simp_all [Value.loanId]
  | lit => simp_all [Value.loanId]
  | var => simp_all [Value.loanId]
  | tuple => simp_all [Value.loanId]
  | mutLoan => simp_all [Value.loanId]
  | mutBorrow => simp_all [Value.loanId]
  | deadMutBorrow => simp_all [Value.loanId]
  | cyclicMutLoan => simp_all [Value.loanId]
  | cyclicMutBorrow => simp_all [Value.loanId]
  | pinnedMutBorrow => simp_all [Value.loanId]
  | virtualMutLoan => simp_all [Value.loanId]
  | fakeMutLoan => simp_all [Value.loanId]
  | shrLoan => simp_all [Value.loanId]
  | shrBorrow => simp_all [Value.loanId]
  | deadShrBorrow => simp_all [Value.loanId]
  | box => simp_all [Value.loanId]
  | adt => simp_all [Value.loanId]
  | variants => simp_all [Value.loanId]
  | bot => simp_all [Value.loanId]
  | fnPtr => simp_all [Value.loanId]

private theorem loanId_notBot {r : Value} {ℓ : LoanId}
    (h : r.loanId = some ℓ) : ∀ value τ, r ≠ .bot value τ := by
  cases r with
  | ifThenElse => simp [Value.loanId] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow => simp_all [Value.loanId]
  | lit => simp_all [Value.loanId]
  | var => simp_all [Value.loanId]
  | tuple => simp_all [Value.loanId]
  | mutLoan => simp_all [Value.loanId]
  | mutBorrow => simp_all [Value.loanId]
  | deadMutBorrow => simp_all [Value.loanId]
  | cyclicMutLoan => simp_all [Value.loanId]
  | cyclicMutBorrow => simp_all [Value.loanId]
  | pinnedMutBorrow => simp_all [Value.loanId]
  | virtualMutLoan => simp_all [Value.loanId]
  | fakeMutLoan => simp_all [Value.loanId]
  | shrLoan => simp_all [Value.loanId]
  | shrBorrow => simp_all [Value.loanId]
  | deadShrBorrow => simp_all [Value.loanId]
  | box => simp_all [Value.loanId]
  | adt => simp_all [Value.loanId]
  | variants => simp_all [Value.loanId]
  | bot => simp_all [Value.loanId]
  | fnPtr => simp_all [Value.loanId]

private theorem mutBorrowId_notBot {r : Value} {ℓ : LoanId}
    (h : r.mutBorrowId = some ℓ) : ∀ value τ, r ≠ .bot value τ := by
  cases r with
  | ifThenElse => simp [Value.mutBorrowId] at h
  | resLoan | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan
  | cyclicResBorrow => simp_all [Value.mutBorrowId]
  | lit => simp_all [Value.mutBorrowId]
  | var => simp_all [Value.mutBorrowId]
  | tuple => simp_all [Value.mutBorrowId]
  | mutLoan => simp_all [Value.mutBorrowId]
  | mutBorrow => simp_all [Value.mutBorrowId]
  | deadMutBorrow => simp_all [Value.mutBorrowId]
  | cyclicMutLoan => simp_all [Value.mutBorrowId]
  | cyclicMutBorrow => simp_all [Value.mutBorrowId]
  | pinnedMutBorrow => simp_all [Value.mutBorrowId]
  | virtualMutLoan => simp_all [Value.mutBorrowId]
  | fakeMutLoan => simp_all [Value.mutBorrowId]
  | shrLoan => simp_all [Value.mutBorrowId]
  | shrBorrow => simp_all [Value.mutBorrowId]
  | deadShrBorrow => simp_all [Value.mutBorrowId]
  | box => simp_all [Value.mutBorrowId]
  | adt => simp_all [Value.mutBorrowId]
  | variants => simp_all [Value.mutBorrowId]
  | bot => simp_all [Value.mutBorrowId]
  | fnPtr => simp_all [Value.mutBorrowId]

private theorem Write.loanIds_back {source target : Value} {P : PathElems}
    {τ : BC.Ty} {ℓ : LoanId} (hw : Write source P (.bot none τ) target)
    (hid : target.loanId = some ℓ) :
    source.loanId = some ℓ ∧ source.toMutOrCyclicLoan = target.toMutOrCyclicLoan := by
  cases hw with
  | resLoan hs hp ht hi | cyclicResLoan hs hp ht hi | shrLoan hs hp ht hi =>
      subst hs; subst ht
      exact ⟨hid, rfl⟩
  | base hp ht | var hs hp ht | derefBox hs hp ht | derefMutBorrow hs hp ht | pinnedMutBorrow hs hp ht
  | cyclicMutBorrow hs hp ht
  | virtualMutLoan hs hp ht | fakeMutLoan hs hp ht | activatedResLoan hs hp ht
  | activatedResBorrow hs hp ht | bot hs hp ht | deadMutBorrow hs hp ht | deadShrBorrow hs hp ht | fieldTuple hs hg hp ht
  | fieldAdt hs hg hp ht | fieldVariants hs hg hp ht | ifThenElse hs hp ht =>
      subst ht
      simp only [Value.loanId, reduceCtorEq] at hid

/-- Pull a loan read back while allowing a reserved current to have changed. -/
theorem reloc_in_loan {Ω : Env} {v w0 w' r : Value}
    {i : Nat} {Pi : PathElems} {τ_v : BC.Ty} {π : Path} {ℓ : LoanId}
    (hlook : Ω.lookup i = some w0)
    (hreadV : MutRead w0 Pi v)
    (hwrite : Write w0 Pi (.bot none τ_v) w')
    (hid : r.loanId = some ℓ)
    (hread : EnvRead (Env.consAnon v (Ω.update i w')) π r) :
    ∃ source before, Relocated i Pi source π ∧ EnvRead Ω source before ∧
      before.loanId = some ℓ ∧ before.toMutOrCyclicLoan = r.toMutOrCyclicLoan := by
  obtain ⟨pos, projs⟩ := π
  cases pos with
  | zero =>
      exact ⟨⟨i, Pi ++ projs⟩, r, .inr ⟨rfl, projs, rfl, rfl⟩,
        (reloc_zero hlook hreadV.toRead).mp hread, hid, rfl⟩
  | succ k =>
      rw [consAnon_envRead_succ] at hread
      by_cases hk : k = i
      · subst k
        cases hread with
        | base hlook' hr =>
            rw [Env.lookup_update_self hlook] at hlook'
            cases Option.some.inj hlook'
            rcases writeBot_readI hwrite hr with ⟨hdisj, hsource⟩ |
              ⟨S, hpath, hbottom⟩ | ⟨S, hpath, hS, mid, hmid, hwriteMid⟩
            · exact ⟨⟨i, projs⟩, r, .inl rfl, .base hlook hsource, hid, rfl⟩
            · have he := (read_bot_eq hbottom).2
              rw [he] at hid
              cases hid
            · have hids := hwriteMid.loanIds_back hid
              exact ⟨⟨i, projs⟩, mid, .inl rfl, .base hlook hmid, hids⟩
      · refine ⟨⟨k, projs⟩, r, .inl rfl, ?_, hid, rfl⟩
        cases hread with
        | base hlook' hi =>
            rw [Env.lookup_update_ne (fun h => hk h.symm)] at hlook'
            exact .base hlook' hi

/-- Pull a mutable-borrow read (ordinary or cyclic) in the relocated environment
    back to the source environment. The ordinary case may have to change the
    borrow's current value (the moved-out region may sit inside it), which is why
    only the identifier is preserved. -/
theorem reloc_in_borrow {Ω : Env} {v w0 w' r : Value}
    {i : Nat} {Pi : PathElems} {τ_v : BC.Ty} {π : Path} {ℓ : LoanId}
    (hlook : Ω.lookup i = some w0)
    (hreadV : MutRead w0 Pi v)
    (hwrite : Write w0 Pi (.bot none τ_v) w')
    (hid : r.mutBorrowId = some ℓ)
    (hread : EnvRead (Env.consAnon v (Ω.update i w')) π r) :
    ∃ source r', Relocated i Pi source π ∧ EnvRead Ω source r' ∧
      r'.mutBorrowId = some ℓ := by
  rcases Value.mutBorrowId_eq_some_iff.mp hid with
    ⟨α₀, α, τ_p₀, τ_p, w, rfl⟩ | ⟨Α_c, β, τ_p_0, τ_p, τ_c_0, τ_c, w, rfl⟩ |
    ⟨res_b, α₀, α, p, ts, β₀, β, f₀, f, rfl⟩ | ⟨Α_c, β₀, β, f₀, f, p, ts, rfl⟩ |
    ⟨α₀, β_c, τ_p₀, τ_p, τ_c, w, rfl⟩
  · obtain ⟨source, current₀, hrel, hsrc⟩ :=
      reloc_in_mutBorrow hlook hreadV hwrite hread
    exact ⟨source, _, hrel, hsrc, rfl⟩
  · obtain ⟨source, hrel, hsrc⟩ :=
      reloc_in_simple hlook hreadV hwrite
        ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hread
    exact ⟨source, _, hrel, hsrc, rfl⟩
  · obtain ⟨source, hrel, hsrc⟩ :=
      reloc_in_simple hlook hreadV hwrite
        ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hread
    exact ⟨source, _, hrel, hsrc, rfl⟩
  · obtain ⟨source, hrel, hsrc⟩ :=
      reloc_in_simple hlook hreadV hwrite
        ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hread
    exact ⟨source, _, hrel, hsrc, rfl⟩
  · obtain ⟨source, hrel, hsrc⟩ :=
      reloc_in_simple hlook hreadV hwrite
        ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hread
    exact ⟨source, _, hrel, hsrc, rfl⟩

/-- **Moving a value out of a place and relocating it to a fresh anonymous
    binding preserves environment well-formedness.**

    The place is overwritten with `⊥(∅, τ_h)`, where `τ_h` need only be
    *compatible* with the BC image of the moved value, not equal to it:
    `Eval-Free` writes `⊥(∅, τ_b)` with `𝒟 ⊢ τ_b ~ □ τ`, while `Op-Move` and
    `Eval-Assign` write the image itself (`BC.Compat.refl rfl`). Only the two
    consequences of compatibility are used — equal shapes, so the enclosing
    value's layout obligations survive the write, and preservation of BC
    well-formedness. -/
theorem wf_move_relocate {Δ : TyVarCtx} {Γ : LftCtx} {Ω Ω' : Env}
    {v : Value} {i : Nat} {Pi : PathElems} {τ_v τ_h : BC.Ty}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hto : v.toBC = τ_v)
    (hcompat : BC.Compat D τ_h τ_v) (hwfτ_h : BC.Ty.WellFormed D Δ.toBC τ_h)
    (hwr : EnvWrite Ω ⟨i, Pi⟩ (.bot none τ_h) Ω')
    (hpath : Env.UnfoldedPath Ω ⟨i, Pi⟩)
    (hmut : Env.MutablePath Ω ⟨i, Pi⟩ v) :
    PathElem.bot ∉ Pi → WellFormedVal D Δ Γ v Ω' := by
  intro hnoBot
  cases hwr with
  | @base old out hlook hwrite hΩ =>
          have hreadV := place_mut_read hmut hlook
          change Write old Pi (.bot none τ_h) out at hwrite
          subst hΩ
          obtain ⟨binding, hget⟩ :
              ∃ binding, Ω.bindings[i]? = some (binding, old) := by
            have hlookup := hlook
            unfold Env.lookup at hlookup
            rcases hentry : Ω.bindings[i]? with
              _ | ⟨binding, value⟩
            · rw [hentry] at hlookup
              simp at hlookup
            · rw [hentry] at hlookup
              simp only [Option.map_some] at hlookup
              injection hlookup with hvalue
              subst value
              exact ⟨binding, rfl⟩
          have hΩ : Γ.extend (Env.consAnon v (Ω.update i out)).hidden [] =
              Γ.extend Ω.hidden [] :=
            BC.LftCtx.extend_nil_congr Γ
              (Env.mem_hidden_move hlook hreadV.toRead hwrite (by simp [Value.hidden]))
          have hW : Env.hctx Γ (Env.consAnon v (Ω.update i out)) = Env.hctx Γ Ω :=
            id (Env.hctx_move Γ hlook hreadV.toRead hwrite (by simp [Value.folds]))
          have hwfOld : old.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
            hwf.bindingsWf (binding, old)
              (List.mem_of_getElem? hget)
          have halOld : old.AllValidLifetimes (Γ.extend Ω.hidden []) :=
            Value.AllValidLifetimes.hctx_iff.mp <| hwf.allLive (binding, old)
              (List.mem_of_getElem? hget)
          have hwfMoved : v.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
            hwfOld.mutRead hreadV
          have halMoved : v.AllValidLifetimes (Γ.extend Ω.hidden []) :=
            Value.AllValidLifetimes.read halOld hreadV.toRead
          have hwfOut : out.WellFormed D Δ (Env.hctx Γ Ω) ∅ :=
            hwfOld.write_pres hwrite hreadV hwfτ_h
              (by
                rw [← hto] at hcompat
                simpa only [Value.toBC, BC.Ty.shape] using
                  hcompat.toShape)
              hnoBot (hpath old hlook) hwf.declsWf
          have halOut : out.AllValidLifetimes (Γ.extend Ω.hidden []) :=
            Value.AllValidLifetimes.write halOld hwrite (by trivial)
          refine {
            declsWf := hwf.declsWf
            tyVarsWf := hwf.tyVarsWf
            bindingsWf := ?_
            mlToMbH := ?_
            mbToMlH := ?_
            cmlToCmbH := ?_
            cmbToCmlH := ?_
            rlToRbH := ?_
            rbToRlH := ?_
            crlToCrbH := ?_
            crbToCrlH := ?_
            loanUnique := ?_
            borrowUnique := ?_
            sbToSlH := ?_
            allLive := ?_
            symbolicAgreement := fun hr hr' => by
              obtain ⟨π₀, hrel₀, hr₀⟩ :=
                reloc_in_simple hlook hreadV hwrite (by simp) hr
              obtain ⟨π₁, hrel₁, hr₁⟩ :=
                reloc_in_simple hlook hreadV hwrite (by simp) hr'
              exact hwf.symbolicAgreement hr₀ hr₁
            symbolicConditionalAgreement := fun hr hr' => by
              obtain ⟨π₀, hrel₀, hr₀⟩ :=
                reloc_in_simple hlook hreadV hwrite (by simp) hr
              obtain ⟨π₁, hrel₁, hr₁⟩ :=
                reloc_in_simple hlook hreadV hwrite (by simp) hr'
              exact hwf.symbolicConditionalAgreement hr₀ hr₁
            conditionalAgreement := fun hr hr' => by
              obtain ⟨π₀, hrel₀, hr₀⟩ :=
                reloc_in_simple hlook hreadV hwrite (by simp) hr
              obtain ⟨π₁, hrel₁, hr₁⟩ :=
                reloc_in_simple hlook hreadV hwrite (by simp) hr'
              exact hwf.conditionalAgreement hr₀ hr₁
          }
          · rw [hW]
            intro entry hmem
            simp only [Env.bindings_consAnon, List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact hwfMoved
            · -- `Value.WellFormed`'s trailing mode argument makes the motive
              -- no longer first-order inferable, so it is given explicitly.
              exact update_forall (P := fun w => w.WellFormed D Δ (Env.hctx Γ Ω) ∅)
                hget hwf.bindingsWf hwfOut entry hmem
          · rw [hW]
            intro π_l vis ℓ α_l₀ α_l τ_f τs hloan
            obtain ⟨source_l, hrel_l, hloanSource⟩ :=
              reloc_in_simple hlook hreadV hwrite
                ⟨by simp, by simp, by simp, by simp, by simp⟩ hloan
            obtain ⟨source_b, α_b₀, α_b, τ_p_0, τ_p, current,
                hborrowSource, hrelated⟩ :=
              hwf.mlToMbH hloanSource
            rcases hborrowSource with hborrowSource | ⟨τ_c, hborrowSource⟩
            · obtain ⟨π_b, current', hrel_b, hborrow⟩ :=
                reloc_out_mutBorrow hlook hreadV
                  (EnvWrite.base hlook hwrite rfl) hborrowSource
              exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, current', Or.inl hborrow, hrelated⟩
            · obtain ⟨π_b, hrel_b, hborrow⟩ :=
                reloc_out_simple hlook hreadV
                  (EnvWrite.base hlook hwrite rfl)
                  ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hborrowSource
              exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, current, Or.inr ⟨τ_c, hborrow⟩, hrelated⟩
          · rw [hW]
            intro π_b ℓ α_b₀ α_b τ_p_0 τ_p current hborrow
            obtain ⟨source_b, current₀, hrel_b, hborrowSource⟩ :=
              reloc_in_mutBorrow hlook hreadV hwrite hborrow
            obtain ⟨source_l, vis, α_l₀, α_l, τ_f, τs,
                hloanSource, hrelated⟩ :=
              hwf.mbToMlH hborrowSource
            obtain ⟨π_l, hrel_l, hloan⟩ :=
              reloc_out_simple hlook hreadV
                (EnvWrite.base hlook hwrite rfl)
                ⟨by simp, by simp, by simp, by simp, by simp⟩
                hloanSource
            exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hloan, hrelated⟩
          · rw [hW]
            intro π_l vis ℓ Α_c α τ_f τs hloan
            obtain ⟨source_l, hrel_l, hloanSource⟩ :=
              reloc_in_simple hlook hreadV hwrite
                ⟨by simp, by simp, by simp, by simp, by simp⟩ hloan
            obtain ⟨source_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c,
                hborrowSource, htype⟩ :=
              hwf.cmlToCmbH hloanSource
            obtain ⟨π_b, hrel_b, hborrow⟩ :=
              reloc_out_simple hlook hreadV
                (EnvWrite.base hlook hwrite rfl)
                ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩
                hborrowSource
            exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩
          · rw [hW]
            intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hborrow
            obtain ⟨source_b, hrel_b, hborrowSource⟩ :=
              reloc_in_simple hlook hreadV hwrite
                ⟨by simp, by simp, by simp, by simp, by simp⟩ hborrow
            obtain ⟨source_l, vis, α, τ_f, τs,
                hloanSource, htype⟩ :=
              hwf.cmbToCmlH hborrowSource
            obtain ⟨π_l, hrel_l, hloan⟩ :=
              reloc_out_simple hlook hreadV
                (EnvWrite.base hlook hwrite rfl)
                ⟨by simp, by simp, by simp, by simp, by simp⟩
                hloanSource
            exact ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩
          · rw [hW]
            intro π res vis ℓ α₀ β₀ β α p f ts c hr
            obtain ⟨π₀, c₀, hrel, hr₀⟩ := reloc_in_resLoan hlook hreadV hwrite hr
            obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hb, hp, hf⟩ := hwf.rlToRbH hr₀
            obtain ⟨π_b', hrel_b, hb'⟩ := reloc_out_simple hlook hreadV
              (EnvWrite.base hlook hwrite rfl)
              ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hb
            exact ⟨π_b', res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hb', hp, hf⟩
          · rw [hW]
            intro π res_b ℓ α₀ α β₀ β p f₀ f ts hr
            obtain ⟨π₀, hrel, hr₀⟩ := reloc_in_simple hlook hreadV hwrite
              ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hr
            obtain ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, hp, hf⟩ := hwf.rbToRlH hr₀
            obtain ⟨π_l', c', hrel_l, hl'⟩ := reloc_out_resLoan hlook hreadV
              (EnvWrite.base hlook hwrite rfl) hl
            exact ⟨π_l', res, vis, α_l, β_l, p_l, f_l, ts_l, c', hl', hp, hf⟩
          · rw [hW]
            intro π vis ℓ Α_c β₀ β f ts c hr
            obtain ⟨π₀, hrel, hr₀⟩ := reloc_in_simple hlook hreadV hwrite
              ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hr
            obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, ht, hf⟩ := hwf.crlToCrbH hr₀
            obtain ⟨π_b', hrel_b, hb'⟩ := reloc_out_simple hlook hreadV
              (EnvWrite.base hlook hwrite rfl)
              ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hb
            exact ⟨π_b', β_b, f_b_0, f_b, p, ts_b, hb', ht, hf⟩
          · rw [hW]
            intro π ℓ Α_c β₀ β f₀ f p ts hr
            obtain ⟨π₀, hrel, hr₀⟩ := reloc_in_simple hlook hreadV hwrite
              ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hr
            obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, ht, hf⟩ := hwf.crbToCrlH hr₀
            obtain ⟨π_l', hrel_l, hl'⟩ := reloc_out_simple hlook hreadV
              (EnvWrite.base hlook hwrite rfl)
              ⟨by simp, by simp, by simp, by simp, by simp, by simp⟩ hl
            exact ⟨π_l', vis, β_l, f_l, ts_l, c, hl', ht, hf⟩
          · intro π₀ π₁ ℓ r₀ r₁ hread₀ hread₁ hid₀ hid₁
            obtain ⟨source₀, before₀, hrel₀, hsource₀, hid'₀, hkind₀⟩ :=
              reloc_in_loan hlook hreadV hwrite hid₀ hread₀
            obtain ⟨source₁, before₁, hrel₁, hsource₁, hid'₁, hkind₁⟩ :=
              reloc_in_loan hlook hreadV hwrite hid₁ hread₁
            have heq := hwf.loanUnique hsource₀ hsource₁ hid'₀ hid'₁
            subst heq
            exact (reloc_read_inj hlook hwrite hrel₀ hrel₁
              hread₀ hread₁ (loanId_notBot hid₀) (loanId_notBot hid₁)).symm
          · intro π₀ π₁ ℓ r₀ r₁ hread₀ hread₁ hid₀ hid₁
            obtain ⟨source₀, r'₀, hrel₀, hsource₀, hid'₀⟩ :=
              reloc_in_borrow hlook hreadV hwrite hid₀ hread₀
            obtain ⟨source₁, r'₁, hrel₁, hsource₁, hid'₁⟩ :=
              reloc_in_borrow hlook hreadV hwrite hid₁ hread₁
            have heq := hwf.borrowUnique hsource₀ hsource₁ hid'₀ hid'₁
            subst heq
            exact (reloc_read_inj hlook hwrite hrel₀ hrel₁
              hread₀ hread₁ (mutBorrowId_notBot hid₀)
              (mutBorrowId_notBot hid₁)).symm
          · rw [hW]
            intro π_b ℓ α₀ τ₀ α τ hborrow
            obtain ⟨source_b, hrel_b, hborrowSource⟩ :=
              reloc_in_simple hlook hreadV hwrite
                ⟨by simp, by simp, by simp, by simp, by simp⟩ hborrow
            obtain ⟨source_l, vis, β, v_l, hloanSource, hle, hsub⟩ :=
              hwf.sbToSlH hborrowSource
            obtain ⟨π_l, -, hloan⟩ :=
              reloc_out_simple hlook hreadV
                (EnvWrite.base hlook hwrite rfl)
                ⟨by simp, by simp, by simp, by simp, by simp⟩
                hloanSource
            exact ⟨π_l, vis, β, v_l, hloan, hle, hsub⟩
          · unfold Env.AllValidLifetimes
            simp only [Value.AllValidLifetimes.hctx_iff]
            rw [hΩ]
            intro entry hmem
            simp only [Env.bindings_consAnon, List.mem_cons] at hmem
            rcases hmem with rfl | hmem
            · exact halMoved
            · exact Value.AllValidLifetimes.hctx_iff.mp <| update_forall hget hwf.allLive
                (Value.AllValidLifetimes.hctx_iff.mpr halOut) entry hmem

/-- **WF-CYCLE survives moving out of a `cycle`-free place.**

    The moved value is relocated to a fresh anonymous binding and the place is
    overwritten. Because the place path mentions no `cycle` step, no cyclic
    mutable loan can be separated from its borrow: the loan either stays inside
    the moved value together with its borrow, or stays put together with it. -/
theorem Env.ClosedCycles.movePlace {Γ : LftCtx} {Ω Ω' : Env} {p : BC.Place}
    {v nv : Value} {π : Path}
    (hclosed : Env.ClosedCycles Ω)
    (hpl : Place Γ Ω p .mut v π)
    (hwr : EnvWrite Ω π nv Ω')
    (hnv : Value.ClosedCycles nv) :
    Env.ClosedCycles (Env.consAnon v Ω') := by
  have hsafe := hpl.cycleFreePath hclosed
  have hread : EnvRead Ω π v := by
    cases hpl with
    | base hf hl hp => exact placeEval_mut_envRead (.base hl (.base rfl rfl)) hp rfl
  cases hread with
  | @base root hlook hread =>
      cases hwr with
      | @base old out hlook_w hwrite hΩ =>
          subst hΩ
          obtain rfl : old = root := Option.some.inj (hlook_w.symm.trans hlook)
          exact Env.ClosedCycles.moveRelocate hclosed hlook hread hwrite hnv (hsafe _ hlook)

end BorrowCheck.LLBCA

end
