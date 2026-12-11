module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetMBTransfer
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Body.Operations.BodyPathWellFormed

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # Reorg-Forget-MutableBorrow: the folds of the kill-step (lemma 14, items (b) and (c))

BC's Reorg-Forget-MutableBorrow folds `n` constructor applications of the borrow's current
`τ_c`, along borrow-free paths, in `kill(Γ, β)`. LLBCα folds only those with existential lifetimes
(`γ⃗_k ≠ []`): a fold hiding nothing is BC Subtype-Cons-Adt, which LLBCα leaves undone below the
borrow. The relation `ForgetRel` tracks, along the sequence, an LLBCα value against BC's current
type: they agree up to the folds LLBCα skipped (`skip`), so that the LLBCα value's BC image is a
subtype of BC's type (`ForgetRel.subtype`). Everything is stated in the LLBCα namespace of
symbols. -/

/-- **An LLBCα value against BC's type, up to the skipped folds.** `Leaf` marks the values whose
    BC image is BC's type verbatim. -/
inductive ForgetRel (D : BC.DeclCtx) (Δ : TyVarCtx) (Γk : BC.LftCtx) (Leaf : Value → Prop) :
    Value → BC.Ty → Prop where
  | leaf {v : Value} : Leaf v → ForgetRel D Δ Γk Leaf v v.toBC
  | box {v : Value} {τ : BC.Ty} :
      ForgetRel D Δ Γk Leaf v τ → ForgetRel D Δ Γk Leaf (.box v) (.box τ)
  | tuple {vs : List Value} {τs : List BC.Ty} :
      vs.length = τs.length →
      (∀ i (hi : i < vs.length) (hi' : i < τs.length), ForgetRel D Δ Γk Leaf vs[i] τs[i]) →
      ForgetRel D Δ Γk Leaf (.tuple vs) (.tuple τs)
  | cons {T : String} {n : Nat} {τs : List BC.Ty} {υs : List Value} {fields : List BC.Ty} :
      υs.length = fields.length →
      (∀ k (hk : k < υs.length) (hk' : k < fields.length),
        ForgetRel D Δ Γk Leaf υs[k] fields[k]) →
      ForgetRel D Δ Γk Leaf (.adt T n true none τs υs [] none false) (.cons T n τs fields)
  | skip {T : String} {n : Nat} {τs : List BC.Ty} {υs : List Value} {fields : List BC.Ty}
      {τ : BC.Ty} :
      υs.length = fields.length →
      (∀ k (hk : k < υs.length) (hk' : k < fields.length),
        ForgetRel D Δ Γk Leaf υs[k] fields[k]) →
      BC.Fold D Δ.toBC Γk [] (.cons T n τs fields) τ →
      (BC.Ty.cons T n τs fields).ArityOk D →
      ForgetRel D Δ Γk Leaf (.adt T n true none τs υs [] none false) τ

/-- The leaves decompose: a leaf whose BC image is a box, a tuple or a constructor application is
    the LLBCα box, tuple or constructor application, with leaf children. -/
def ForgetLeafClosed (Leaf : Value → Prop) : Prop :=
  ∀ v, Leaf v →
    (∀ τ, v.toBC = .box τ → ∃ w, v = .box w ∧ Leaf w) ∧
    (∀ τs, v.toBC = .tuple τs → ∃ ws, v = .tuple ws ∧ ∀ w ∈ ws, Leaf w) ∧
    (∀ T n τs fields, v.toBC = .cons T n τs fields →
      ∃ υs, v = .adt T n true none τs υs [] none false ∧ ∀ υ ∈ υs, Leaf υ)

section
variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γk : BC.LftCtx} {Leaf : Value → Prop}

/-- **The BC image is a subtype of BC's type** (in `Γk`): the skipped folds are
    Subtype-Cons-Adt. -/
theorem ForgetRel.subtype {v : Value} {τ : BC.Ty} (h : ForgetRel D Δ Γk Leaf v τ) :
    BC.Subtype D Δ.toBC Γk ∅ v.toBC τ := by
  induction h with
  | leaf _ => exact .reflOld rfl
  | box _ ih =>
      simp only [Value.toBC]
      exact .box rfl rfl ih
  | @tuple vs τs hlen _ ih =>
      simp only [Value.toBC]
      refine .tuple rfl rfl (by simpa using hlen) fun i hi => ?_
      have hi' : i < vs.length := by simpa using hi
      simpa only [List.getElem_map] using ih i hi' (hlen ▸ hi')
  | @cons T n τs υs fields hlen _ ih =>
      simp only [Value.toBC]
      refine .cons rfl rfl rfl (fun j _ => BC.Compat.reflOld rfl) (by simpa using hlen)
        fun k hk => ?_
      have hk' : k < υs.length := by simpa using hk
      simpa only [List.getElem_map] using ih k hk' (hlen ▸ hk')
  | @skip T n τs υs fields τ hlen _ hf harity ih =>
      have hc : BC.Subtype D Δ.toBC Γk ∅ (Value.adt T n true none τs υs [] none false).toBC
          (.cons T n τs fields) := by
        simp only [Value.toBC]
        refine .cons rfl rfl rfl (fun j _ => BC.Compat.reflOld rfl) (by simpa using hlen)
          fun k hk => ?_
        have hk' : k < υs.length := by simpa using hk
        simpa only [List.getElem_map] using ih k hk' (hlen ▸ hk')
      exact .trans hc (bcFold_nil_subtype hf harity ∅)

theorem ForgetRel.inv_box (hLC : ForgetLeafClosed Leaf) {v : Value} {σ τ : BC.Ty}
    (h : ForgetRel D Δ Γk Leaf v σ) (hσ : σ = .box τ) :
    ∃ w, v = .box w ∧ ForgetRel D Δ Γk Leaf w τ := by
  cases h with
  | leaf hl =>
      obtain ⟨w, rfl, hw⟩ := (hLC _ hl).1 τ hσ
      simp only [Value.toBC, BC.Ty.box.injEq] at hσ
      subst hσ
      exact ⟨w, rfl, .leaf hw⟩
  | box h =>
      cases hσ
      exact ⟨_, rfl, h⟩
  | tuple => cases hσ
  | cons => cases hσ
  | skip _ _ hf =>
      cases hf with
      | cons _ hv₁ => subst hv₁; cases hσ

theorem ForgetRel.inv_tuple (hLC : ForgetLeafClosed Leaf) {v : Value} {σ : BC.Ty}
    {τs : List BC.Ty} (h : ForgetRel D Δ Γk Leaf v σ) (hσ : σ = .tuple τs) :
    ∃ ws, v = .tuple ws ∧ ws.length = τs.length ∧
      ∀ i (hi : i < ws.length) (hi' : i < τs.length), ForgetRel D Δ Γk Leaf ws[i] τs[i] := by
  cases h with
  | leaf hl =>
      obtain ⟨ws, rfl, hw⟩ := (hLC _ hl).2.1 τs hσ
      simp only [Value.toBC, BC.Ty.tuple.injEq] at hσ
      subst hσ
      refine ⟨ws, rfl, by simp, fun i hi hi' => ?_⟩
      simpa only [List.getElem_map] using ForgetRel.leaf (D := D) (Δ := Δ) (Γk := Γk)
        (hw _ (List.getElem_mem hi))
  | tuple hlen hch =>
      cases hσ
      exact ⟨_, rfl, hlen, hch⟩
  | box => cases hσ
  | cons => cases hσ
  | skip _ _ hf =>
      cases hf with
      | cons _ hv₁ => subst hv₁; cases hσ

theorem ForgetRel.inv_cons (hLC : ForgetLeafClosed Leaf) {v : Value} {σ : BC.Ty}
    {T : String} {n : Nat} {τs fields : List BC.Ty}
    (h : ForgetRel D Δ Γk Leaf v σ) (hσ : σ = .cons T n τs fields) :
    ∃ υs, v = .adt T n true none τs υs [] none false ∧ υs.length = fields.length ∧
      ∀ k (hk : k < υs.length) (hk' : k < fields.length),
        ForgetRel D Δ Γk Leaf υs[k] fields[k] := by
  cases h with
  | leaf hl =>
      obtain ⟨υs, rfl, hw⟩ := (hLC _ hl).2.2 T n τs fields hσ
      simp only [Value.toBC, BC.Ty.cons.injEq] at hσ
      obtain ⟨-, -, -, hσ⟩ := hσ
      subst hσ
      refine ⟨υs, rfl, by simp, fun k hk hk' => ?_⟩
      simpa only [List.getElem_map] using ForgetRel.leaf (D := D) (Δ := Δ) (Γk := Γk)
        (hw _ (List.getElem_mem hk))
  | cons hlen hch =>
      cases hσ
      exact ⟨_, rfl, hlen, hch⟩
  | box => cases hσ
  | tuple => cases hσ
  | skip _ _ hf =>
      cases hf with
      | cons _ hv₁ => subst hv₁; cases hσ

/-- **A skipped fold** (`γ⃗ = []`): the LLBCα value stays, BC's type is folded. -/
theorem ForgetRel.skipFold (hLC : ForgetLeafClosed Leaf) {w : Value} {u u' : BC.Ty}
    (h : ForgetRel D Δ Γk Leaf w u) (hf : BC.Fold D Δ.toBC Γk [] u u') (hu : u.ArityOk D) :
    ForgetRel D Δ Γk Leaf w u' := by
  have hf' := hf
  cases hf with
  | cons hv₀ =>
      subst hv₀
      obtain ⟨υs, rfl, hlen, hch⟩ := h.inv_cons hLC rfl
      exact .skip hlen hch hf' hu

/-! ### BC reads and writes through boxes, tuples and constructor applications -/

theorem bcRead_box {τ₀ u : BC.Ty} {Pi : BC.PathElems}
    (h : BC.Ty.Read (.box τ₀) (.deref :: Pi) u) : BC.Ty.Read τ₀ Pi u := by
  cases h with
  | derefBox hv hp hr =>
      cases hv
      cases hp
      exact hr
  | _ => simp_all

theorem bcWrite_box {τ₀ u τ' : BC.Ty} {Pi : BC.PathElems}
    (h : BC.Ty.Write (.box τ₀) (.deref :: Pi) u τ') :
    ∃ out, τ' = .box out ∧ BC.Ty.Write τ₀ Pi u out := by
  cases h with
  | derefBox hv hp hout hw =>
      cases hv
      cases hp
      exact ⟨_, hout, hw⟩
  | _ => simp_all

theorem bcRead_tuple {τs : List BC.Ty} {τ_i u : BC.Ty} {i : Nat} {Pi : BC.PathElems}
    (hget : τs[i]? = some τ_i) (h : BC.Ty.Read (.tuple τs) (.field i :: Pi) u) :
    BC.Ty.Read τ_i Pi u := by
  cases h with
  | fieldTuple hv hget' hp hr =>
      cases hv
      cases hp
      rw [hget] at hget'
      cases hget'
      exact hr
  | _ => simp_all

theorem bcWrite_tuple {τs : List BC.Ty} {τ_i u τ' : BC.Ty} {i : Nat} {Pi : BC.PathElems}
    (hget : τs[i]? = some τ_i) (h : BC.Ty.Write (.tuple τs) (.field i :: Pi) u τ') :
    ∃ out, τ' = .tuple (τs.set i out) ∧ BC.Ty.Write τ_i Pi u out := by
  cases h with
  | fieldTuple hv hget' hp hout hw =>
      cases hv
      cases hp
      rw [hget] at hget'
      cases hget'
      exact ⟨_, hout, hw⟩
  | _ => simp_all

theorem bcRead_cons {T : String} {n : Nat} {τs υs : List BC.Ty} {υ_f u : BC.Ty} {f : Nat}
    {Pi : BC.PathElems} (hget : υs[f]? = some υ_f)
    (h : BC.Ty.Read (.cons T n τs υs) (.field f :: Pi) u) : BC.Ty.Read υ_f Pi u := by
  cases h with
  | fieldCons hv hget' hp hr =>
      cases hv
      cases hp
      rw [hget] at hget'
      cases hget'
      exact hr
  | _ => simp_all

theorem bcWrite_cons {T : String} {n : Nat} {τs υs : List BC.Ty} {υ_f u τ' : BC.Ty}
    {f : Nat} {Pi : BC.PathElems} (hget : υs[f]? = some υ_f)
    (h : BC.Ty.Write (.cons T n τs υs) (.field f :: Pi) u τ') :
    ∃ out, τ' = .cons T n τs (υs.set f out) ∧ BC.Ty.Write υ_f Pi u out := by
  cases h with
  | fieldCons hv hget' hp hout hw =>
      cases hv
      cases hp
      rw [hget] at hget'
      cases hget'
      exact ⟨_, hout, hw⟩
  | _ => simp_all

/-- **Focus along a borrow-free path**: BC's read along `Π` is matched by an LLBCα read along
    `ι(Π)`, and a related write-back is matched by an LLBCα write (or by no write, when the
    LLBCα value is kept). -/
theorem ForgetRel.focus (hLC : ForgetLeafClosed Leaf) {τ : BC.Ty} {P : BC.PathElems}
    (hp : BC.NoBorrowLoanPath τ P) :
    ∀ {v : Value} {u : BC.Ty}, ForgetRel D Δ Γk Leaf v τ → BC.Ty.Read τ P u →
      ∃ w, v.NoBorrowLoanPath (BC.PathElems.toLLBCA P) ∧ Read v (BC.PathElems.toLLBCA P) w ∧
        ForgetRel D Δ Γk Leaf w u ∧
        (∀ w' u' τ', ForgetRel D Δ Γk Leaf w' u' → BC.Ty.Write τ P u' τ' →
          ∃ v', Write v (BC.PathElems.toLLBCA P) w' v' ∧ ForgetRel D Δ Γk Leaf v' τ') ∧
        (∀ u' τ', ForgetRel D Δ Γk Leaf w u' → BC.Ty.Write τ P u' τ' →
          ForgetRel D Δ Γk Leaf v τ') := by
  induction hp with
  | @empty τ₀ projs hP =>
      subst hP
      intro v u hv hr
      have hu : u = τ₀ := by
        cases hr with
        | empty _ hu => exact hu
        | _ => simp_all
      subst hu
      refine ⟨v, by simp [BC.PathElems.toLLBCA, Value.NoBorrowLoanPath],
        .base (by simp [BC.PathElems.toLLBCA]) rfl, hv,
        fun w' u' τ' hw' hw => ?_, fun u' τ' hw' hw => ?_⟩
      · have hτ' : τ' = u' := by
          cases hw with
          | empty _ hout => exact hout
          | _ => simp_all
        subst hτ'
        exact ⟨w', .base (by simp [BC.PathElems.toLLBCA]) rfl, hw'⟩
      · have hτ' : τ' = u' := by
          cases hw with
          | empty _ hout => exact hout
          | _ => simp_all
        subst hτ'
        exact hw'
  | @box τv τ₀ projs Pi hτv hP _ ih =>
      subst hτv hP
      intro v u hv hr
      obtain ⟨v₀, rfl, hv₀⟩ := hv.inv_box hLC rfl
      obtain ⟨w, hfp, hrd, hw, hwb, hkeep⟩ := ih hv₀ (bcRead_box hr)
      refine ⟨w,
        by simpa [BC.PathElems.toLLBCA, BC.PathElem.toLLBCA, Value.NoBorrowLoanPath] using hfp,
        .derefBox rfl (by simp [BC.PathElems.toLLBCA, BC.PathElem.toLLBCA]) hrd, hw,
        fun w' u' τ' hw' hwr => ?_, fun u' τ' hw' hwr => ?_⟩
      · obtain ⟨out, rfl, hwr₀⟩ := bcWrite_box hwr
        obtain ⟨v', hW, hv'⟩ := hwb w' u' out hw' hwr₀
        exact ⟨.box v', .derefBox rfl (by simp [BC.PathElems.toLLBCA, BC.PathElem.toLLBCA]) rfl hW,
          .box hv'⟩
      · obtain ⟨out, rfl, hwr₀⟩ := bcWrite_box hwr
        exact .box (hkeep u' out hw' hwr₀)
  | @fieldTuple τv τ_i τs i projs Pi hτv hget hP _ ih =>
      subst hτv hP
      intro v u hv hr
      obtain ⟨ws, rfl, hlen, hch⟩ := hv.inv_tuple hLC rfl
      have hi : i < τs.length := (List.getElem?_eq_some_iff.mp hget).1
      have hiw : i < ws.length := hlen ▸ hi
      have hτi : τs[i] = τ_i := (List.getElem?_eq_some_iff.mp hget).2
      have hwi : ws[i]? = some ws[i] := List.getElem?_eq_getElem hiw
      obtain ⟨w, hfp, hrd, hw, hwb, hkeep⟩ := ih (hτi ▸ hch i hiw hi) (bcRead_tuple hget hr)
      refine ⟨w, ?_, .fieldTuple rfl hwi (by simp [BC.PathElems.toLLBCA, BC.PathElem.toLLBCA]) hrd,
        hw, fun w' u' τ' hw' hwr => ?_, fun u' τ' hw' hwr => ?_⟩
      · simp only [BC.PathElems.toLLBCA, List.map_cons, BC.PathElem.toLLBCA, Value.NoBorrowLoanPath]
        exact ⟨ws[i], hwi, hfp⟩
      · obtain ⟨out, rfl, hwr₀⟩ := bcWrite_tuple hget hwr
        obtain ⟨v', hW, hv'⟩ := hwb w' u' out hw' hwr₀
        refine ⟨.tuple (ws.set i v'), .fieldTuple rfl hwi
          (by simp [BC.PathElems.toLLBCA, BC.PathElem.toLLBCA]) rfl hW,
          .tuple (by simpa using hlen) fun j hj hj' => ?_⟩
        by_cases hji : j = i
        · subst hji
          simpa only [List.getElem_set_self] using hv'
        · simp only [List.getElem_set_ne (Ne.symm hji)]
          exact hch j (by simpa using hj) (by simpa using hj')
      · obtain ⟨out, rfl, hwr₀⟩ := bcWrite_tuple hget hwr
        have hv' := hkeep u' out hw' hwr₀
        refine .tuple (by simpa using hlen) fun j hj hj' => ?_
        by_cases hji : j = i
        · subst hji
          simpa only [List.getElem_set_self] using hv'
        · simp only [List.getElem_set_ne (Ne.symm hji)]
          exact hch j hj (by simpa using hj')
  | @fieldCons τv υ_f T n τs υs f projs Pi hτv hget hP _ ih =>
      subst hτv hP
      intro v u hv hr
      obtain ⟨ws, rfl, hlen, hch⟩ := hv.inv_cons hLC rfl
      have hi : f < υs.length := (List.getElem?_eq_some_iff.mp hget).1
      have hiw : f < ws.length := hlen ▸ hi
      have hτi : υs[f] = υ_f := (List.getElem?_eq_some_iff.mp hget).2
      have hwi : ws[f]? = some ws[f] := List.getElem?_eq_getElem hiw
      obtain ⟨w, hfp, hrd, hw, hwb, hkeep⟩ := ih (hτi ▸ hch f hiw hi) (bcRead_cons hget hr)
      refine ⟨w, ?_, .fieldAdt rfl hwi (by simp [BC.PathElems.toLLBCA, BC.PathElem.toLLBCA]) hrd,
        hw, fun w' u' τ' hw' hwr => ?_, fun u' τ' hw' hwr => ?_⟩
      · simp only [BC.PathElems.toLLBCA, List.map_cons, BC.PathElem.toLLBCA, Value.NoBorrowLoanPath]
        exact ⟨ws[f], hwi, hfp⟩
      · obtain ⟨out, rfl, hwr₀⟩ := bcWrite_cons hget hwr
        obtain ⟨v', hW, hv'⟩ := hwb w' u' out hw' hwr₀
        refine ⟨.adt T n true none τs (ws.set f v') [] none false, .fieldAdt rfl hwi
          (by simp [BC.PathElems.toLLBCA, BC.PathElem.toLLBCA]) rfl hW,
          .cons (by simpa using hlen) fun j hj hj' => ?_⟩
        by_cases hji : j = f
        · subst hji
          simpa only [List.getElem_set_self] using hv'
        · simp only [List.getElem_set_ne (Ne.symm hji)]
          exact hch j (by simpa using hj) (by simpa using hj')
      · obtain ⟨out, rfl, hwr₀⟩ := bcWrite_cons hget hwr
        have hv' := hkeep u' out hw' hwr₀
        refine .cons (by simpa using hlen) fun j hj hj' => ?_
        by_cases hji : j = f
        · subst hji
          simpa only [List.getElem_set_self] using hv'
        · simp only [List.getElem_set_ne (Ne.symm hji)]
          exact hch j hj (by simpa using hj')

/-- **A performed fold** (BC Fold-Cons as LLBCα Fold-Value at the anchor `ζ`): the related
    constructor application folds into the folded value whose BC image is BC's folded type; its
    fields are typed in `kill(Γ_L, ζ)` through the subtyping of `ForgetRel`. -/
theorem ForgetRel.foldValue (hLC : ForgetLeafClosed Leaf) {ΓL : BC.LftCtx} {ζ : Option Lifetime}
    {γs : List Lifetime} {w : Value} {u u' : BC.Ty}
    (h : ForgetRel D Δ Γk Leaf w u) (hf : BC.Fold D Δ.toBC Γk γs u u')
    (hle : BC.Ctx.Le Γk (ΓL.killOpt ζ))
    (hleaf : ∀ T n x τs vs ηs ζ' φ, Leaf (.adt T n false x τs vs ηs ζ' φ)) :
    ∃ w', FoldValue D Δ ΓL ζ γs w w' ∧ ForgetRel D Δ Γk Leaf w' u' ∧ w'.toBC = u' := by
  cases hf with
  | @cons T T_d n αs' τs τs' fields τf hv₀ hv₁ hT hn hlenα hlenτ hcompat hlenγ hnd hτf hlenυ
      hsub =>
  subst hv₀ hv₁
  obtain ⟨υs, rfl, hlen, hch⟩ := h.inv_cons hLC rfl
  refine ⟨.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs ζ ζ.isSome,
    .value rfl rfl hT hn hlenα hlenτ hcompat hlenγ hnd hτf ?_ (fun k hk hk' => ?_) ?_, ?_⟩
  · rw [hlen, hlenυ, ← hτf, BC.TypeDecl.length_fieldTypesExists]
    simp [BC.Constructor.types]
  · unfold HasType
    exact .trans ((hch k hk (hlen ▸ hk)).subtype.mono hle) ((hsub k (hlen ▸ hk)).mono hle)
  · cases ζ with
    | none => simp
    | some => simp
  · have he : (Value.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs ζ
        ζ.isSome).toBC = .adt T (αs'.map BC.LftVar.ofOpt) τs' := by
      simp only [Value.toBC]
      rw [bind_pure_ofOpt]
    have hl := ForgetRel.leaf (D := D) (Δ := Δ) (Γk := Γk)
      (hleaf T n (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs ζ ζ.isSome)
    rw [he] at hl
    exact ⟨hl, he⟩

/-! ### The LLBCα fold sequence -/

/-- **The fold sequence of LLBCα Reorg-Forget-MutableBorrow**, from `v₀` to `vN`, in
    `getElem?` form: `n` folds with existential lifetimes, at the anchor `β`, in `Γ`. -/
def ForgetSteps (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (β : Lifetime) (v₀ vN : Value)
    (n : Nat) (Pis : List PathElems) (γss : List (List Lifetime)) (vs us us' : List Value) :
    Prop :=
  Pis.length = n ∧ γss.length = n ∧ vs.length = n + 1 ∧ us.length = n ∧ us'.length = n ∧
    vs[0]? = some v₀ ∧ vs[n]? = some vN ∧
    (∀ (k : Nat) (P : PathElems) (γs : List Lifetime) (v u u' v' : Value), Pis[k]? = some P → γss[k]? = some γs → vs[k]? = some v →
      us[k]? = some u → us'[k]? = some u' → vs[k + 1]? = some v' →
      v.NoBorrowLoanPath P ∧ Read v P u ∧ FoldValue D Δ Γ (some β) γs u u' ∧ Write v P u' v') ∧
    (∀ (k : Nat) (γs : List Lifetime), γss[k]? = some γs → γs ≠ [])

theorem ForgetSteps.nil {Γ : BC.LftCtx} {β : Lifetime} (v₀ : Value) : ForgetSteps D Δ Γ β v₀ v₀ 0 [] [] [v₀] [] [] := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, ?_⟩
  · intro k P γs v u u' v' hP
    simp at hP
  · intro k γs h
    simp at h

theorem ForgetSteps.snoc {Γ : BC.LftCtx} {β : Lifetime} {v₀ vN vN' u u' : Value} {n : Nat}
    {Pis : List PathElems} {γss : List (List Lifetime)} {vs us us' : List Value}
    {P : PathElems} {γs : List Lifetime}
    (h : ForgetSteps D Δ Γ β v₀ vN n Pis γss vs us us')
    (hfp : vN.NoBorrowLoanPath P) (hr : Read vN P u) (hf : FoldValue D Δ Γ (some β) γs u u')
    (hw : Write vN P u' vN') (hne : γs ≠ []) :
    ForgetSteps D Δ Γ β v₀ vN' (n + 1) (Pis ++ [P]) (γss ++ [γs]) (vs ++ [vN']) (us ++ [u])
      (us' ++ [u']) := by
  obtain ⟨hlP, hlγ, hlv, hlu, hlu', h0, hN, hst, hne'⟩ := h
  refine ⟨by simp [hlP], by simp [hlγ], by simp [hlv], by simp [hlu], by simp [hlu'], ?_, ?_, ?_,
    ?_⟩
  · rw [List.getElem?_append_left (by omega)]
    exact h0
  · rw [List.getElem?_append_right (by omega), hlv]
    simp
  · intro k P' γs' v u₁ u₁' v' hP hγ hv hu hu' hv'
    by_cases hk : k < n
    · rw [List.getElem?_append_left (by omega)] at hP hγ hv hu hu'
      by_cases hk1 : k + 1 < n + 1
      · rw [List.getElem?_append_left (by omega)] at hv'
        exact hst k P' γs' v u₁ u₁' v' hP hγ hv hu hu' hv'
      · omega
    · have hkn : k = n := by
        by_contra hkn
        have : (Pis ++ [P]).length ≤ k := by simp [hlP]; omega
        rw [List.getElem?_eq_none this] at hP
        cases hP
      subst hkn
      rw [List.getElem?_append_right (by omega), hlP] at hP
      rw [List.getElem?_append_right (by omega), hlγ] at hγ
      rw [List.getElem?_append_left (by omega), hN] at hv
      rw [List.getElem?_append_right (by omega), hlu] at hu
      rw [List.getElem?_append_right (by omega), hlu'] at hu'
      rw [List.getElem?_append_right (by omega), hlv] at hv'
      simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at hP hγ hv hu hu' hv'
      subst hP hγ hv hu hu' hv'
      exact ⟨hfp, hr, hf, hw⟩
  · intro k γs' hγ
    by_cases hk : k < n
    · rw [List.getElem?_append_left (by omega)] at hγ
      exact hne' k γs' hγ
    · rw [List.getElem?_append_right (by omega), hlγ] at hγ
      by_cases hkn : k - n = 0
      · rw [hkn] at hγ
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hγ
        subst hγ
        exact hne
      · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hkn
        rw [hj] at hγ
        simp at hγ

/-- **The fold sequence transfer** (lemma 14 (b)/(c)): BC's `n` folds of the kill-step, in
    `Γ_k`, become the LLBCα folds with existential lifetimes, at the anchor `β`, in `Γ_L`
    (`Γ_k ≤ kill(Γ_L, β)`); the skipped folds hide nothing, so the hidden lifetimes are BC's, and
    the final LLBCα value is related to BC's final type. -/
theorem forget_fold_sequence (hLC : ForgetLeafClosed Leaf)
    (hleaf : ∀ T n x τs vs ηs ζ' φ, Leaf (.adt T n false x τs vs ηs ζ' φ))
    {ΓL : BC.LftCtx} {β : Lifetime} (hle : BC.Ctx.Le Γk (ΓL.killOpt (some β)))
    {n : Nat} {Pis : List BC.PathElems} {γss : List (List Lifetime)} {τs υs υs' : List BC.Ty}
    (hlenPi : Pis.length = γss.length) (hlenγ : γss.length = n) (hlenτ : τs.length = n + 1)
    (hlenυ : υs.length = n) (hlenυ' : υs'.length = n)
    (hsteps : ∀ k (hk : k < n),
      BC.NoBorrowLoanPath τs[k] Pis[k] ∧
      BC.Ty.Read τs[k] Pis[k] υs[k] ∧
      BC.Fold D Δ.toBC Γk γss[k] υs[k] υs'[k] ∧
      BC.Ty.Write τs[k] Pis[k] υs'[k] τs[k + 1])
    (harity : ∀ k (hk : k ≤ n), (τs[k]'(by omega)).ArityOk D)
    {v₀ : Value} (h0 : ForgetRel D Δ Γk Leaf v₀ (τs[0]'(by omega))) :
    ∃ n' Pis' γss' vs us us' vN, ForgetSteps D Δ ΓL β v₀ vN n' Pis' γss' vs us us' ∧
      γss'.flatten = γss.flatten ∧ ForgetRel D Δ Γk Leaf vN (τs[n]'(by omega)) ∧
      ∀ u' ∈ us', ∃ υ ∈ υs', u'.toBC = υ := by
  suffices key : ∀ m (hm : m ≤ n), ∃ n' Pis' γss' vs us us' vN,
      ForgetSteps D Δ ΓL β v₀ vN n' Pis' γss' vs us us' ∧
      γss'.flatten = (γss.take m).flatten ∧ ForgetRel D Δ Γk Leaf vN (τs[m]'(by omega)) ∧
      ∀ u' ∈ us', ∃ υ ∈ υs', u'.toBC = υ by
    obtain ⟨n', Pis', γss', vs, us, us', vN, h, hfl, hrel, hhd⟩ := key n le_rfl
    refine ⟨n', Pis', γss', vs, us, us', vN, h, ?_, hrel, hhd⟩
    rw [hfl, List.take_of_length_le (by omega)]
  intro m
  induction m with
  | zero =>
      intro _
      exact ⟨0, [], [], [v₀], [], [], v₀, ForgetSteps.nil v₀, by simp, h0, by simp⟩
  | succ m ih =>
      intro hm
      obtain ⟨n', Pis', γss', vs, us, us', vN, hs, hfl, hrel, hhd⟩ := ih (by omega)
      obtain ⟨hfp, hrd, hfold, hwr⟩ := hsteps m (by omega)
      obtain ⟨w, hfpL, hrdL, hw, hwb, hkeep⟩ := hrel.focus hLC hfp hrd
      have htake : (γss.take (m + 1)).flatten = (γss.take m).flatten ++ γss[m]'(by omega) := by
        rw [List.take_add_one, List.getElem?_eq_getElem (show m < γss.length by omega),
          Option.toList_some, List.flatten_append, List.flatten_singleton]
      by_cases hγ : γss[m]'(by omega) = []
      · rw [hγ] at hfold
        refine ⟨n', Pis', γss', vs, us, us', vN, hs, ?_, hkeep _ _
          (hw.skipFold hLC hfold (bcRead_arityOk hrd (harity m (by omega)))) hwr,
          hhd⟩
        rw [htake, hγ, List.append_nil, hfl]
      · obtain ⟨w', hfv, hw', hto⟩ := hw.foldValue hLC hfold hle hleaf
        obtain ⟨vN', hW, hrel'⟩ := hwb w' _ _ hw' hwr
        refine ⟨n' + 1, Pis' ++ [BC.PathElems.toLLBCA Pis[m]], γss' ++ [γss[m]], vs ++ [vN'],
          us ++ [w], us' ++ [w'], vN', hs.snoc hfpL hrdL hfv hW hγ, ?_, hrel', ?_⟩
        · rw [htake, List.flatten_append, hfl]
          simp
        · intro u' hu'
          rcases List.mem_append.mp hu' with hu' | hu'
          · exact hhd u' hu'
          · rw [List.mem_singleton.mp hu']
            exact ⟨_, List.getElem_mem _, hto⟩

/-! ### The leaves: positions of the source environment, and folded values -/

/-- **The leaves of the forget sequence**: values read in the source environment at a position
    without cycle, well formed and valid there (BC reads them verbatim), and folded values. -/
def ForgetLeaf (D : BC.DeclCtx) (Δ : TyVarCtx) (Γw : BC.LftCtx) (Ω : Env) (v : Value) : Prop :=
  (∃ π : Path, EnvRead Ω π v ∧ PathElem.cycle ∉ π.projs ∧ v.WellFormed D Δ Γw ∅ ∧
      v.AllValidLifetimes Γw) ∨
    ∃ T n x τs vs ηs ζ φ, v = .adt T n false x τs vs ηs ζ φ

theorem forgetLeaf_closed {Γw : BC.LftCtx} {Ω : Env} (hc : Ω.ClosedCycles) :
    ForgetLeafClosed (ForgetLeaf D Δ Γw Ω) := by
  intro v hv
  rcases hv with ⟨⟨pos, P⟩, hr, hnc, hwf, hal⟩ | ⟨T, n, x, τs, vs, ηs, ζ, φ, rfl⟩
  · refine ⟨fun τ h => ?_, fun τs h => ?_, fun T n τs fields h => ?_⟩
    · rcases toBC_box_inv hwf.fnPtrShaped h with ⟨v', rfl, -⟩ | hh | hh | hh | hres
      · exact ⟨v', rfl, .inl ⟨⟨pos, P ++ [.deref]⟩, hr.append (.derefBox rfl rfl (.base rfl rfl)),
          by simpa using hnc, hwf, hal⟩⟩
      · exact (hidden_absurd_empty hc hnc hr hwf hal (Or.inl hh)).elim
      · exact (hidden_absurd_empty hc hnc hr hwf hal (Or.inr (Or.inl hh))).elim
      · exact (hidden_absurd_empty hc hnc hr hwf hal (Or.inr (Or.inr hh))).elim
      · exact (hres.not_plain hwf hal trivial).elim
    · rcases toBC_tuple_inv hwf.fnPtrShaped h with ⟨ws, rfl, -, -⟩ | hh | hh | hh | hres
      · refine ⟨ws, rfl, fun w hw => ?_⟩
        obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
        exact .inl ⟨⟨pos, P ++ [.field i]⟩,
          hr.append (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)),
          by simpa using hnc, Values.WellFormed.getElem hwf i hi,
          Values.AllValidLifetimes.get hal i hi⟩
      · exact (hidden_absurd_empty hc hnc hr hwf hal (Or.inl hh)).elim
      · exact (hidden_absurd_empty hc hnc hr hwf hal (Or.inr (Or.inl hh))).elim
      · exact (hidden_absurd_empty hc hnc hr hwf hal (Or.inr (Or.inr hh))).elim
      · exact (hres.not_plain hwf hal trivial).elim
    · obtain ⟨υs, rfl, -⟩ := cons_of_mutable_image hwf hal hc hnc hr h
      refine ⟨υs, rfl, fun w hw => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hvs, _⟩ := hwf
      exact .inl ⟨⟨pos, P ++ [.field i]⟩,
        hr.append (.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (.base rfl rfl)),
        by simpa using hnc, Values.WellFormed.getElem hvs i hi,
        Values.AllValidLifetimes.get hal.2 i hi⟩
  · cases x with
    | none =>
        refine ⟨fun τ h => ?_, fun τs h => ?_, fun T n τs fields h => ?_⟩
        · simp [Value.toBC] at h
        · simp [Value.toBC] at h
        · simp [Value.toBC] at h
    | some a =>
        obtain ⟨αs, θ⟩ := a
        refine ⟨fun τ h => ?_, fun τs h => ?_, fun T n τs fields h => ?_⟩
        · simp [Value.toBC] at h
        · simp [Value.toBC] at h
        · simp [Value.toBC] at h

theorem forgetLeaf_folded {Γw : BC.LftCtx} {Ω : Env} :
    ∀ T n x τs vs ηs ζ φ, ForgetLeaf D Δ Γw Ω (.adt T n false x τs vs ηs ζ φ) :=
  fun T n x τs vs ηs ζ φ => .inr ⟨T, n, x, τs, vs, ηs, ζ, φ, rfl⟩

/-! ### BC's kill-step folds, moved to the LLBCα namespace of symbols -/

/-- A borrow-free path under a symbol renaming. -/
theorem bcNoBorrowLoanPath_substSymbols {τ : BC.Ty} {P : BC.PathElems} (h : BC.NoBorrowLoanPath τ P)
    (ρ : SymbolicId → SymbolicId) : BC.NoBorrowLoanPath (τ.substSymbolicIds ρ) P := by
  induction h with
  | empty he => exact .empty he
  | box hv hp _ ih =>
      subst hv
      simp only [BC.Ty.substSymbolicIds]
      exact .box rfl hp ih
  | fieldTuple hv hg hp _ ih =>
      subst hv
      simp only [BC.Ty.substSymbolicIds]
      exact .fieldTuple rfl (by simp only [List.getElem?_map, hg, Option.map_some]) hp ih
  | fieldCons hv hg hp _ ih =>
      subst hv
      simp only [BC.Ty.substSymbolicIds]
      exact .fieldCons rfl (by simp only [List.getElem?_map, hg, Option.map_some]) hp ih

/-- Fold-Cons under a symbol renaming. -/
theorem bcFold_substSymbols {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} {τ τ' : BC.Ty} (hD : D.WellFormed) (h : BC.Fold D Δ Γ γs τ τ')
    (hw : τ.WellFormedV D Δ) (ρ : SymbolicId → SymbolicId) :
    BC.Fold D Δ Γ γs (τ.substSymbolicIds ρ) (τ'.substSymbolicIds ρ) := by
  have hc := Call.fold_compat hD h hw.toL hw.closed
  have hw' : τ'.WellFormedV D Δ :=
    ⟨(BC.Compat.closed_iff hD hc).mpr hw.closed,
      (BC.Compat.wellFormedL_iff hD hc ((BC.Compat.closed_iff hD hc).mpr hw.closed)).mpr hw.toL⟩
  cases h with
  | @cons T T_d n αs' τs τs' υs τf hv₀ hv₁ hd hn hαs hlenτ hτs hγ hnd hτf hlenυ hsub =>
      subst hv₀ hv₁ hτf
      obtain ⟨⟨T_d', hd', -, hlenTV⟩, hτs'W, -⟩ := BC.Ty.WellFormedV.adt_iff.mp hw'
      obtain rfl := hd.unique hd'
      obtain ⟨-, -, hυsW⟩ := BC.Ty.WellFormedV.cons_iff.mp hw
      have hτs'WF : ∀ v ∈ τs', v.WellFormed D Δ := fun v hv => (hτs'W v hv).toWF
      have hok : BC.SubstWfOk D T_d Δ τs' (τs'.map (BC.Ty.substSymbolicIds ρ)) := by
        refine ⟨hD, hlenTV, by simpa only [List.length_map] using hlenTV,
          fun τ hτ => (hτs'WF τ hτ).toL, ?_, ?_, fun τ hτ => (hτs'WF τ hτ).closed _, ?_⟩
        · intro τ hτ
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
          exact ((hτs'WF u hu).substSymbolicIds _).toL
        · rw [List.map_map]
          apply List.map_congr_left
          intro u hu
          exact ((hτs'WF u hu).compat_substSymbolicIds _).toShape
        · intro τ hτ
          obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hτ
          exact ((hτs'WF u hu).substSymbolicIds _).closed _
      have hτs'ρWF : ∀ v ∈ τs'.map (BC.Ty.substSymbolicIds ρ), v.WellFormed D Δ := by
        intro v hv
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
        exact (hτs'WF u hu).substSymbolicIds ρ
      simp only [BC.Ty.substSymbolicIds]
      refine .cons rfl rfl hd hn hαs (by simpa only [List.length_map] using hlenτ) ?_ hγ hnd
        rfl (by simpa only [List.length_map, BC.TypeDecl.length_fieldTypesExists] using hlenυ) ?_
      · intro j hj
        simpa only [List.getElem_map] using
          (hτs j hj).substSymbolicIds_right (hτs'WF _ (List.getElem_mem _)) ρ
      · intro k hk
        simp only [List.length_map] at hk
        have hk' : k < (T_d.fieldTypesExists n αs' τs' (γs.map some)).length := hlenυ ▸ hk
        have hF := BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hd hlenTV hτs'WF k hk'
        have hF' := BC.TypeDecl.fieldTypesExists_wellFormed_of_args (n := n) (αs := αs')
          (γs := γs.map some) hD hd (by simpa only [List.length_map] using hlenTV) hτs'ρWF k
          (by simpa only [BC.TypeDecl.length_fieldTypesExists] using hk')
        have hυ := hυsW _ (List.getElem_mem hk)
        have h₁ := (hsub k hk).substSymbolicIds_of_compatRec hD
          (fun hw hl => hw.compat_substSymbolicIds hl ρ) hυ.toL hυ.closed hF.closed
        have h₂ := (BC.TypeDecl.fieldTypesExists_substSymbolicIds_layoutEquivalent ρ hok hd hn k
          hk').subtype hD Δ Γ ∅ (hF.substSymbolicIds ρ) hF'
        simpa only [List.getElem_map] using BC.Subtype.trans h₁ h₂.1

/-- **BC's kill-step folds under a symbol renaming**, with the well-formedness of BC's
    intermediate types. -/
theorem bcForgetSteps_substSymbols {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γk : BC.LftCtx}
    (hD : D.WellFormed) {n : Nat} {Pis : List BC.PathElems} {γss : List (List Lifetime)}
    {τs υs υs' : List BC.Ty}
    (hlenPi : Pis.length = γss.length) (hlenγ : γss.length = n) (hlenτ : τs.length = n + 1)
    (hlenυ : υs.length = n) (hlenυ' : υs'.length = n)
    (hsteps : ∀ k (hk : k < n),
      BC.NoBorrowLoanPath τs[k] Pis[k] ∧
      BC.Ty.Read τs[k] Pis[k] υs[k] ∧
      BC.Fold D Δ Γk γss[k] υs[k] υs'[k] ∧
      BC.Ty.Write τs[k] Pis[k] υs'[k] τs[k + 1])
    (hw0 : (τs[0]'(by omega)).WellFormedV D Δ) (ρ : SymbolicId → SymbolicId) :
    (∀ k (hk : k ≤ n), (τs[k]'(by omega)).WellFormedV D Δ) ∧
    ∀ k (hk : k < n),
      BC.NoBorrowLoanPath ((τs.map (BC.Ty.substSymbolicIds ρ))[k]'(by simp; omega)) Pis[k] ∧
      BC.Ty.Read ((τs.map (BC.Ty.substSymbolicIds ρ))[k]'(by simp; omega)) Pis[k]
        ((υs.map (BC.Ty.substSymbolicIds ρ))[k]'(by simp; omega)) ∧
      BC.Fold D Δ Γk γss[k] ((υs.map (BC.Ty.substSymbolicIds ρ))[k]'(by simp; omega))
        ((υs'.map (BC.Ty.substSymbolicIds ρ))[k]'(by simp; omega)) ∧
      BC.Ty.Write ((τs.map (BC.Ty.substSymbolicIds ρ))[k]'(by simp; omega)) Pis[k]
        ((υs'.map (BC.Ty.substSymbolicIds ρ))[k]'(by simp; omega))
        ((τs.map (BC.Ty.substSymbolicIds ρ))[k + 1]'(by simp; omega)) := by
  have hchain : ∀ k (hk : k ≤ n), (τs[k]'(by omega)).WellFormedV D Δ := by
    intro k
    induction k with
    | zero => exact fun _ => hw0
    | succ k ih =>
        intro hk
        obtain ⟨-, hrd, hfold, hwr⟩ := hsteps k (by omega)
        have hwk := ih (by omega)
        have hwυ := Call.read_wellFormed hrd hwk
        exact Call.write_wellFormed hD hwr hrd hwk (Call.fold_compat hD hfold hwυ.2 hwυ.1)
  refine ⟨hchain, fun k hk => ?_⟩
  obtain ⟨hfp, hrd, hfold, hwr⟩ := hsteps k hk
  have hwυ := Call.read_wellFormed hrd (hchain k (by omega))
  simp only [List.getElem_map]
  exact ⟨bcNoBorrowLoanPath_substSymbols hfp ρ, hrd.substSymbolicIds ρ,
    bcFold_substSymbols hD hfold hwυ ρ, hwr.substSymbolicIds ρ⟩

end

end BorrowCheck.LLBCA

end
