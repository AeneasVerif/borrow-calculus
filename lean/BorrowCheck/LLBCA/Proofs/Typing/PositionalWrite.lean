module

public import BorrowCheck.LLBCA.Proofs.Path
public import BorrowCheck.LLBCA.Proofs.WellFormed

@[expose] public section

/-! # Positional typing along a write path

Writes rebuild every node above the written position with the same constructor and the same
annotations; only the child on the path changes. The positional typing `HasTypeY` places its
rules at the nodes of the value, so it is transported along a write by following the path:
the structural rules descend into the child on the path, and the rules typing a node as a
whole (HasType-Exact, HasType-Bot) need the node's image, hidden lifetimes and list `own(·)`
to be unchanged (or a transport of its forgettability). -/

namespace BorrowCheck.LLBCA

/-- The list held by an ADT value does not depend on its fields. -/
theorem Value.own_adt_congr {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs ws : List Value}
    {ηs : List Lifetime} :
    (Value.adt T n cons αs? τs ws ηs).own = (Value.adt T n cons αs? τs vs ηs).own := by
  cases cons with
  | true => rfl
  | false => rfl

/-- **Inverting the first element of a write path**: the node keeps its constructor and its
    annotations, and the child on the path is written. -/
theorem Write.inv_cons {source new out : Value} {e : PathElem} {Pi : PathElems}
    (h : Write source (e :: Pi) new out) :
    match source, e with
    | .var a c, .var => ∃ c', out = .var a c' ∧ Write c Pi new c'
    | .box c, .deref => ∃ c', out = .box c' ∧ Write c Pi new c'
    | .mutBorrow ℓ α₀ α τ_p_0 τ_p c, .deref =>
        ∃ c', out = .mutBorrow ℓ α₀ α τ_p_0 τ_p c' ∧ Write c Pi new c'
    | .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c, .cycle =>
        ∃ c', out = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c' ∧ Write c Pi new c'
    | .virtualMutLoan α₀ α c τ_f τs, .loan =>
        ∃ c', out = .virtualMutLoan α₀ α c' τ_f τs ∧ Write c Pi new c'
    | .fakeMutLoan α c, .loan => ∃ c', out = .fakeMutLoan α c' ∧ Write c Pi new c'
    | .bot (some c) τ, .bot => ∃ c', out = .bot (some c') τ ∧ Write c Pi new c'
    | .shrLoan vis ℓ α c, .loan => ∃ c', out = .shrLoan vis ℓ α c' ∧ Write c Pi new c'
    | .activatedResBorrow α τ_p β τ_f c, .loan =>
        ∃ c', out = .activatedResBorrow α τ_p β τ_f c' ∧ Write c Pi new c'
    | .resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs, .loan =>
        ∃ c', out = .resLoan res ℓ α₀ α τ_p c' vis β₀ β τ_f τs ∧ Write c Pi new c'
    | .activatedResLoan α τ_p τ_c β τ_f c ηs, .loan =>
        ∃ c', out = .activatedResLoan α τ_p τ_c β τ_f c' ηs ∧ Write c Pi new c'
    | .ghost c ηs, .loan => ∃ c', out = .ghost c' ηs ∧ Write c Pi new c'
    | .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c, .loan =>
        ∃ c', out = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs c' ∧ Write c Pi new c'
    | .tuple vs, .field i =>
        ∃ c c', vs[i]? = some c ∧ out = .tuple (vs.set i c') ∧ Write c Pi new c'
    | .adt T n cons αs? τs vs ηs, .field i =>
        ∃ c c', vs[i]? = some c ∧ out = .adt T n cons αs? τs (vs.set i c') ηs ∧
          Write c Pi new c'
    | .ifThenElse s b c τ_i_0 τ, .ifThenElse =>
        ∃ c', out = .ifThenElse s b c' τ_i_0 τ ∧ Write c Pi new c'
    | _, _ => False := by
  cases h with
  | base hP _ => cases hP
  | var hv hP hout hw | derefBox hv hP hout hw | derefMutBorrow hv hP hout hw
  | cyclicMutBorrow hv hP hout hw | virtualMutLoan hv hP hout hw | fakeMutLoan hv hP hout hw
  | bot hv hP hout hw | shrLoan hv hP hout hw | activatedResBorrow hv hP hout hw
  | resLoan hv hP hout hw | activatedResLoan hv hP hout hw | ghost hv hP hout hw
  | cyclicResLoan hv hP hout hw | ifThenElse hv hP hout hw =>
      subst source
      cases hP
      exact ⟨_, hout, hw⟩
  | fieldTuple hv hi hP hout hw | fieldAdt hv hi hP hout hw =>
      subst source
      cases hP
      exact ⟨_, _, hi, hout, hw⟩

/-- The hidden lifetimes of a cyclic mutable borrow are those of its retained value, and it
    holds them all (`own(CMB) = hidden(v_c)`). -/
theorem Value.cyclicMutBorrow_hiddenOf_sub_own {ℓ : LoanId} {Α_c : BC.LftSet}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value} :
    (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c).hiddenOf -
      ((Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c).own : Multiset Lifetime) = 0 := by
  simp only [Value.own, Multiset.coe_toList, Value.hiddenOf, Value.hiddenAdt, Value.retained]
  exact (Multiset.sub_le_iff_le_add.mpr (by simp)).antisymm (Multiset.zero_le _)

/-- **The funding of the root along a write below it**: when the hidden lifetimes grow by `S`,
    the part not held by the root grows by at most `S` (the list held by the root is unchanged,
    except at a cyclic mutable borrow, which holds all of its hidden lifetimes). -/
theorem Write.hiddenSubOwn_le {source new out : Value} {P : PathElems} {S : Multiset Lifetime}
    (h : Write source P new out) (hP : P ≠ []) (hg : out.hiddenOf = source.hiddenOf + S) :
    out.hiddenOf - (out.own : Multiset Lifetime) ≤
      source.hiddenOf - (source.own : Multiset Lifetime) + S := by
  have hsame : out.own = source.own →
      out.hiddenOf - (out.own : Multiset Lifetime) ≤
        source.hiddenOf - (source.own : Multiset Lifetime) + S := by
    intro he
    rw [hg, he, add_comm source.hiddenOf S, add_comm _ S]
    exact add_tsub_le_assoc
  cases h with
  | base hP' _ => exact absurd hP' hP
  | cyclicMutBorrow hv _ hout _ =>
      subst source out
      rw [Value.cyclicMutBorrow_hiddenOf_sub_own]
      exact Multiset.zero_le _
  | var hv _ hout _ | derefBox hv _ hout _ | derefMutBorrow hv _ hout _
  | virtualMutLoan hv _ hout _ | fakeMutLoan hv _ hout _
  | bot hv _ hout _ | shrLoan hv _ hout _ | activatedResBorrow hv _ hout _
  | resLoan hv _ hout _ | activatedResLoan hv _ hout _ | ghost hv _ hout _
  | cyclicResLoan hv _ hout _ | ifThenElse hv _ hout _ | fieldTuple hv _ _ hout _ =>
      subst source out
      exact hsame rfl
  | fieldAdt hv _ _ hout _ =>
      subst source out
      exact hsame Value.own_adt_congr

private theorem toBC_set_eq {vs : List Value} {i : Nat} {old new : Value}
    (hget : vs[i]? = some old) (heq : new.toBC = old.toBC) :
    (vs.set i new).map Value.toBC = vs.map Value.toBC := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  by_cases hji : j = i
  · subst j
    simp only [List.getElem_map, List.getElem_set_self,
      (List.getElem?_eq_some_iff.mp hget).2, heq]
  · simp [Ne.symm hji]

/-- Replacing a physical subvalue by an equal BC image preserves the complete
    image, including under opaque retained nodes and hidden loans. -/
theorem Write.toBC_congr {source target old new : Value} {P : PathElems}
    (hwrite : Write source P new target) (hread : Read source P old)
    (heq : new.toBC = old.toBC) : target.toBC = source.toBC := by
  induction hwrite generalizing old with
  | base hP hout =>
      subst_vars
      have hsource := hread.det (.base rfl rfl)
      subst old
      exact heq
  | var hv hP hout hinner ih
  | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih
  | bot hv hP hout hinner ih =>
      subst_vars
      simp only [Value.toBC]
  | derefBox hv hP hout hinner ih
  | derefMutBorrow hv hP hout hinner ih
  | ifThenElse hv hP hout hinner ih
  | ghost hv hP hout hinner ih
  | fakeMutLoan hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) heq
      simp only [Value.toBC, hb]
  | @shrLoan source new target inner inner' vis ℓ α P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) heq
      cases vis with
      | false => simpa only [Value.toBC] using hb
      | true => simp only [Value.toBC, hb]
  | @resLoan source new target inner inner' res vis ℓ α₀ β₀ α β p f ts P Q hv hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child rfl) heq
      cases res with
      | false =>
          cases vis with
          | false => simp only [Value.toBC]
          | true => simp only [Value.toBC]
      | true => simp only [Value.toBC, hb]
  | @cyclicResLoan source new target inner inner' vis ℓ β₀ β f ts P Q hv hP hout hinner ih =>
      subst_vars
      cases vis with
      | false => simp only [Value.toBC]
      | true => simp only [Value.toBC]
  | fieldTuple hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) heq
      simp only [Value.toBC, toBC_set_eq hget hb]
  | @fieldAdt source new target inner inner' T n cons αs τs vs ηs i P Q
      hv hget hP hout hinner ih =>
      subst_vars
      have hb := ih (hread.after_child (by simpa [Value.childAt] using hget)) heq
      cases cons with
      | false =>
          cases αs with
          | none => simp only [Value.toBC]
          | some αs => simp only [Value.toBC]
      | true => simp only [Value.toBC, toBC_set_eq hget hb]

/-- **A positional typing survives larger budgets** (every rule bounds its budgets from
    above; the funding and binding budgets independently). -/
theorem HasTypeY.mono_budget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Y Y' U U' : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) (hY : Y ≤ Y') (hU : U ≤ U') :
    HasTypeY D Δ Γ Α Y' U' v τ := by
  induction h generalizing Y' U' with
  | exact htgt hY₀ hnf => exact .exact htgt (hY₀.trans hY) hnf
  | tail h₁ hch hY₀ hU₀ hU₁ hbind hcons hnf _ =>
    exact .tail h₁ hch (hY₀.trans hY) (hU₀.trans hU) hU₁ hbind hcons hnf
  | tuple hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs hcomp _ =>
    exact .tuple hsrc htgt hlen hlenY (hsum.trans hY) hfund hlenU (hsumU.trans hU) hUs hcomp
  | cons hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs hcomp _ =>
    exact .cons hsrc htgt hlen hlenY (hsum.trans hY) hfund hlenU (hsumU.trans hU) hUs hcomp
  | fold hsrc htgt hd hn hlenα hlenτ hcompat hlenη hnodup hcs hnfα hnfτ hηd hσ hlenυ hlenY hsum
      hfund hlenU hsumU hUs hdisjU hcomp _ =>
    exact .fold hsrc htgt hd hn hlenα hlenτ hcompat hlenη hnodup hcs hnfα hnfτ hηd hσ hlenυ hlenY
      (hsum.trans hY) hfund hlenU (hsumU.trans hU) hUs hdisjU hcomp
  | cyclicMutBorrow hsrc htgt hge hnf hp hnfp hnfp' hY₂ hY₂U hcs hY₂d hch hnfc_c hnfc hcont _ =>
    exact .cyclicMutBorrow hsrc htgt hge hnf hp hnfp hnfp' hY₂ (hY₂U.trans hU) hcs hY₂d hch hnfc_c hnfc hcont
  | mutBorrow hsrc htgt hge hnf hp hnfp hnfp' hYc hUc hUcY hdisj hcont _ =>
    exact .mutBorrow hsrc htgt hge hnf hp hnfp hnfp' (hYc.trans hY) (hUc.trans hU) hUcY hdisj
      hcont
  | resLoan hsrc htgt hge hle hnf hp hf hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj hcont _ =>
    exact .resLoan hsrc htgt hge hle hnf hp hf hnfp hnfp' hnff hnff' (hYc.trans hY)
      (hUc.trans hU) hUcY hdisj hcont
  | shrLoanHidden hsrc _ ih => exact .shrLoanHidden hsrc (ih hY hU)
  | ghost hsrc _ ih => exact .ghost hsrc (ih hY hU)
  | box hsrc htgt _ ih => exact .box hsrc htgt (ih hY hU)
  | bot htgt hY₁ hYh hc hch hxf hcompat hf hct hnf =>
    exact .bot htgt (hY₁.trans hU) hYh hc hch hxf hcompat hf hct hnf
  | ifThenElseTrue hsrc htgt hYv hUv hUvY hdisj hnf hcont _ =>
    exact .ifThenElseTrue hsrc htgt (hYv.trans hY) (hUv.trans hU) hUvY hdisj hnf hcont
  | ifThenElseFalse hsrc htgt hYv hUv hUvY hdisj hnf hcont _ =>
    exact .ifThenElseFalse hsrc htgt (hYv.trans hY) (hUv.trans hU) hUvY hdisj hnf hcont

/-! ### Inverting a write at a node typed by a structural rule -/

private theorem Write.inv_tuple {vs : List Value} {e : PathElem} {Q : PathElems}
    {new out : Value} (h : Write (.tuple vs) (e :: Q) new out) :
    ∃ i c c', e = .field i ∧ vs[i]? = some c ∧ out = .tuple (vs.set i c') ∧
      Write c Q new c' := by
  have hinv := Write.inv_cons h
  cases e with
  | field i =>
    obtain ⟨c, c', hc, hout, hw⟩ := hinv
    exact ⟨i, c, c', rfl, hc, hout, hw⟩
  | deref => exact hinv.elim
  | loan => exact hinv.elim
  | bot => exact hinv.elim
  | var => exact hinv.elim
  | cycle => exact hinv.elim
  | ifThenElse => exact hinv.elim

private theorem Write.inv_adt {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {e : PathElem} {Q : PathElems} {new out : Value}
    (h : Write (.adt T n cons αs? τs vs ηs) (e :: Q) new out) :
    ∃ i c c', e = .field i ∧ vs[i]? = some c ∧
      out = .adt T n cons αs? τs (vs.set i c') ηs ∧ Write c Q new c' := by
  have hinv := Write.inv_cons h
  cases e with
  | field i =>
    obtain ⟨c, c', hc, hout, hw⟩ := hinv
    exact ⟨i, c, c', rfl, hc, hout, hw⟩
  | deref => exact hinv.elim
  | loan => exact hinv.elim
  | bot => exact hinv.elim
  | var => exact hinv.elim
  | cycle => exact hinv.elim
  | ifThenElse => exact hinv.elim

private theorem Write.inv_mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Value} {c : Value} {e : PathElem} {Q : PathElems} {new out : Value}
    (h : Write (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) (e :: Q) new out) :
    ∃ c', e = .deref ∧ out = .mutBorrow ℓ α₀ α τ_p_0 τ_p c' ∧ Write c Q new c' := by
  have hinv := Write.inv_cons h
  cases e with
  | deref =>
    obtain ⟨c', hout, hw⟩ := hinv
    exact ⟨c', rfl, hout, hw⟩
  | field i => exact hinv.elim
  | loan => exact hinv.elim
  | bot => exact hinv.elim
  | var => exact hinv.elim
  | cycle => exact hinv.elim
  | ifThenElse => exact hinv.elim

/-- **A write strictly below a value keeps its bindable list** (a dead mutable borrow has no
    child; an activated reserved loan keeps its list when its loan is written). -/
theorem Write.bindable_of_ne {v new out : Value} {P : PathElems} (hw : Write v P new out)
    (hP : P ≠ []) {ηs : List Lifetime} (hb : Value.Bindable v ηs) : Value.Bindable out ηs := by
  obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
  have hinv := Write.inv_cons hw
  cases hb with
  | deadMutBorrow hv =>
    subst hv
    cases e with
    | field i => exact hinv.elim
    | deref => exact hinv.elim
    | loan => exact hinv.elim
    | bot => exact hinv.elim
    | var => exact hinv.elim
    | cycle => exact hinv.elim
    | ifThenElse => exact hinv.elim
  | activatedResLoan hv =>
    subst hv
    cases e with
    | loan =>
      obtain ⟨c', hout, _⟩ := hinv
      exact .activatedResLoan hout
    | field i => exact hinv.elim
    | deref => exact hinv.elim
    | bot => exact hinv.elim
    | var => exact hinv.elim
    | cycle => exact hinv.elim
    | ifThenElse => exact hinv.elim

private theorem Write.inv_cyclicMutBorrow {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {c : Value} {e : PathElem} {Q : PathElems} {new out : Value}
    (h : Write (.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c) (e :: Q) new out) :
    ∃ c', e = .cycle ∧ out = .cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c c' ∧
      Write c Q new c' := by
  have hinv := Write.inv_cons h
  cases e with
  | cycle =>
    obtain ⟨c', hout, hw⟩ := hinv
    exact ⟨c', rfl, hout, hw⟩
  | field i => exact hinv.elim
  | deref => exact hinv.elim
  | loan => exact hinv.elim
  | bot => exact hinv.elim
  | var => exact hinv.elim
  | ifThenElse => exact hinv.elim

private theorem Write.inv_resLoan {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Value} {τs : List BC.Value} {c : Value}
    {e : PathElem} {Q : PathElems} {new out : Value}
    (h : Write (.resLoan res ℓ α₀ α τ_p c vis β₀ β τ_f τs) (e :: Q) new out) :
    ∃ c', e = .loan ∧ out = .resLoan res ℓ α₀ α τ_p c' vis β₀ β τ_f τs ∧
      Write c Q new c' := by
  have hinv := Write.inv_cons h
  cases e with
  | loan =>
    obtain ⟨c', hout, hw⟩ := hinv
    exact ⟨c', rfl, hout, hw⟩
  | field i => exact hinv.elim
  | deref => exact hinv.elim
  | bot => exact hinv.elim
  | var => exact hinv.elim
  | cycle => exact hinv.elim
  | ifThenElse => exact hinv.elim

private theorem Write.inv_shrLoan {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {c : Value}
    {e : PathElem} {Q : PathElems} {new out : Value}
    (h : Write (.shrLoan vis ℓ α c) (e :: Q) new out) :
    ∃ c', e = .loan ∧ out = .shrLoan vis ℓ α c' ∧ Write c Q new c' := by
  have hinv := Write.inv_cons h
  cases e with
  | loan =>
    obtain ⟨c', hout, hw⟩ := hinv
    exact ⟨c', rfl, hout, hw⟩
  | field i => exact hinv.elim
  | deref => exact hinv.elim
  | bot => exact hinv.elim
  | var => exact hinv.elim
  | cycle => exact hinv.elim
  | ifThenElse => exact hinv.elim

private theorem Write.inv_ghost {c : Value} {ηs : List Lifetime}
    {e : PathElem} {Q : PathElems} {new out : Value}
    (h : Write (.ghost c ηs) (e :: Q) new out) :
    ∃ c', e = .loan ∧ out = .ghost c' ηs ∧ Write c Q new c' := by
  have hinv := Write.inv_cons h
  cases e with
  | loan =>
    obtain ⟨c', hout, hw⟩ := hinv
    exact ⟨c', rfl, hout, hw⟩
  | field i => exact hinv.elim
  | deref => exact hinv.elim
  | bot => exact hinv.elim
  | var => exact hinv.elim
  | cycle => exact hinv.elim
  | ifThenElse => exact hinv.elim

private theorem Write.inv_box {c : Value} {e : PathElem} {Q : PathElems} {new out : Value}
    (h : Write (.box c) (e :: Q) new out) :
    ∃ c', e = .deref ∧ out = .box c' ∧ Write c Q new c' := by
  have hinv := Write.inv_cons h
  cases e with
  | deref =>
    obtain ⟨c', hout, hw⟩ := hinv
    exact ⟨c', rfl, hout, hw⟩
  | field i => exact hinv.elim
  | loan => exact hinv.elim
  | bot => exact hinv.elim
  | var => exact hinv.elim
  | cycle => exact hinv.elim
  | ifThenElse => exact hinv.elim

private theorem Write.inv_ifThenElse {s : SymbolId} {b : Bool} {c : Value}
    {τ_i_0 τ : BC.Value} {e : PathElem} {Q : PathElems} {new out : Value}
    (h : Write (.ifThenElse s b c τ_i_0 τ) (e :: Q) new out) :
    ∃ c', e = .ifThenElse ∧ out = .ifThenElse s b c' τ_i_0 τ ∧ Write c Q new c' := by
  have hinv := Write.inv_cons h
  cases e with
  | ifThenElse =>
    obtain ⟨c', hout, hw⟩ := hinv
    exact ⟨c', rfl, hout, hw⟩
  | field i => exact hinv.elim
  | loan => exact hinv.elim
  | deref => exact hinv.elim
  | bot => exact hinv.elim
  | var => exact hinv.elim
  | cycle => exact hinv.elim

/-! ### Transport along a write keeping the image and the hidden lifetimes -/

private theorem mem_foldl_add_retained {x : Lifetime} :
    ∀ (vs : List Value) (acc : Multiset Lifetime),
      x ∈ vs.foldl (fun acc v => acc + v.retained) acc ↔ x ∈ acc ∨ ∃ v ∈ vs, x ∈ v.retained
  | [], acc => by simp
  | v :: vs, acc => by
    rw [List.foldl_cons, mem_foldl_add_retained vs, Multiset.mem_add]
    simp only [List.mem_cons, exists_eq_or_imp]
    tauto

/-- The hidden lifetimes of a value in a list are hidden in the list's fold. -/
private theorem mem_hiddenOf_of_mem_list {vs : List Value} {c : Value} (hc : c ∈ vs)
    {x : Lifetime} (hx : x ∈ c.hiddenOf) :
    x ∈ (vs.foldl (fun acc (v : Value) => acc ∪ v.hiddenAdt) ∅).val +
      vs.foldl (fun acc (v : Value) => acc + v.retained) 0 := by
  simp only [Value.hiddenOf, Multiset.mem_add, Finset.mem_val] at hx ⊢
  rcases hx with hx | hx
  · exact Or.inl ((mem_foldl_union Value.hiddenAdt vs ∅ x).mpr (Or.inr ⟨c, hc, hx⟩))
  · exact Or.inr ((mem_foldl_add_retained vs 0).mpr (Or.inr ⟨c, hc, hx⟩))

/-- The hidden lifetimes of a child are hidden in its parent. -/
theorem Value.mem_hiddenOf_of_childAt {u c : Value} {e : PathElem}
    (h : u.childAt e = some c) {x : Lifetime} (hx : x ∈ c.hiddenOf) : x ∈ u.hiddenOf := by
  unfold Value.childAt at h
  split at h
  case h_1 =>
    cases h
    simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hx
  case h_2 =>
    cases h
    simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hx
  case h_3 =>
    cases h
    simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hx
  case h_4 =>
    cases h
    simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hx
  case h_5 =>
    cases h
    simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hx
  case h_6 =>
    cases h
    simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hx
  case h_7 =>
    cases h
    simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hx
  case h_8 =>
    cases h
    simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Multiset.mem_add] at hx ⊢
    tauto
  case h_9 =>
    cases h
    simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hx
  case h_10 =>
    cases h
    simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hx
  case h_11 =>
    cases h
    simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Multiset.mem_add] at hx ⊢
    tauto
  case h_12 =>
    cases h
    simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hx
  case h_13 =>
    cases h
    simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hx
  case h_14 =>
    have hm := List.mem_of_getElem? h
    simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using
      mem_hiddenOf_of_mem_list hm hx
  case h_15 =>
    have hm := List.mem_of_getElem? h
    have h' := mem_hiddenOf_of_mem_list hm hx
    simp only [Value.hiddenOf, Value.hiddenAdt, Value.retained, Multiset.mem_add,
      Finset.mem_val, Finset.mem_union] at h' ⊢
    tauto
  case h_16 =>
    cases h
    simpa only [Value.hiddenOf, Value.hiddenAdt, Value.retained] using hx
  case h_17 => cases h

/-- The hidden lifetimes of a child lie in any set containing those of its parent. -/
theorem Value.hiddenOf_toFinset_child_sub {u c : Value} {e : PathElem}
    (h : u.childAt e = some c) {K : Finset Lifetime} (hK : u.hiddenOf.toFinset ⊆ K) :
    c.hiddenOf.toFinset ⊆ K := fun _ hx =>
  hK (Multiset.mem_toFinset.mpr (Value.mem_hiddenOf_of_childAt h (Multiset.mem_toFinset.mp hx)))

section WriteCongr

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Ok : Value → PathElems → Prop} {old new : Value}

/-- The support of a smaller budget lies in that of a larger one. -/
private theorem subset_of_le_budget {Y Y' : Multiset Lifetime} {K : Finset Lifetime}
    (h : Y ≤ Y') (hK : Y'.toFinset ⊆ K) : Y.toFinset ⊆ K :=
  fun _ hγ => hK (Multiset.mem_toFinset.mpr (Multiset.mem_of_le h (Multiset.mem_toFinset.mp hγ)))

/-- The budgets of the siblings lie in the support of the parent's budget. -/
private theorem budgetExcept_subset {Ys : List (Multiset Lifetime)} {Y : Multiset Lifetime}
    {K : Finset Lifetime} (hsum : lftBudgetSum Ys ≤ Y) (hYK : Y.toFinset ⊆ K) (i : Nat) :
    (lftBudgetSumExcept Ys i).toFinset ⊆ K :=
  subset_of_le_budget ((lftBudgetSumExcept_le_sum Ys i).trans hsum) hYK

/-- At the end of the path, the transport is the leaf hypothesis; otherwise it is the
    transport below the root. -/
private theorem HasTypeY.write_congr_leafOr
    (hleaf : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value},
      HasTypeY D Δ Γ Α Y U old τ → HasTypeY D Δ Γ Α Y U new τ)
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {c : Value} {τ : BC.Value}
    (hc : HasTypeY D Δ Γ Α Y U c τ)
    (ih : ∀ {Q : PathElems} {out : Value}, Ok c Q → Read c Q old → Write c Q new out →
      Q ≠ [] → HasTypeY D Δ Γ Α Y U out τ)
    {Q : PathElems} {out : Value} (hok : Ok c Q) (hr : Read c Q old)
    (hw : Write c Q new out) : HasTypeY D Δ Γ Α Y U out τ := by
  rcases Q with _ | ⟨e, Q⟩
  · have h1 : old = c := hr.det (.base rfl rfl)
    have h2 : out = new := hw.det (.base rfl rfl)
    subst h1 h2
    exact hleaf hc
  · exact ih hok hr hw (List.cons_ne_nil _ _)

/-- Component `i` of a list written at `i` is the written value, the others are unchanged. -/
private theorem getElem_set_cases {vs : List Value} {i j : Nat} {c' : Value}
    (hj : j < (vs.set i c').length) (P : Value → Prop) (hi : i = j → P c')
    (hne : i ≠ j → P (vs[j]'(by simpa using hj))) : P ((vs.set i c')[j]) := by
  by_cases hij : i = j
  · subst hij
    simp only [List.getElem_set_self]
    exact hi rfl
  · rw [List.getElem_set_ne hij]
    exact hne hij

/-- Consuming lifetimes of `K` keeps the forbidden lifetimes in `K`. -/
private theorem forbidden_withConsumed_subset {Γ : BC.ExtLftCtx} {X K : Finset Lifetime}
    (hΓK : Γ.forbidden ⊆ K) (hXK : X ⊆ K) :
    (Γ.withConsumed (Γ.consumed ∪ X)).forbidden ⊆ K := by
  intro a ha
  simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withConsumed, Finset.mem_union] at ha
  rcases ha with ha | ha | ha
  case inl => exact hΓK (Finset.mem_union_left _ ha)
  case inr.inl => exact hΓK (Finset.mem_union_right _ ha)
  case inr.inr => exact hXK ha

/-- Consuming lifetimes of `K` in two parts keeps the forbidden lifetimes in `K`. -/
private theorem forbidden_withConsumed_subset₂ {Γ : BC.ExtLftCtx} {A X K : Finset Lifetime}
    (hΓK : Γ.forbidden ⊆ K) (hAK : A ⊆ K) (hXK : X ⊆ K) :
    (Γ.withConsumed (Γ.consumed ∪ A ∪ X)).forbidden ⊆ K := by
  intro a ha
  simp only [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.withConsumed, Finset.mem_union] at ha
  rcases ha with ha | (ha | ha) | ha
  case inl => exact hΓK (Finset.mem_union_left _ ha)
  case inr.inl.inl => exact hΓK (Finset.mem_union_right _ ha)
  case inr.inl.inr => exact hAK ha
  case inr.inr => exact hXK ha

/-- The hidden list of a constructor application lies in any set containing its hidden
    lifetimes. -/
private theorem own_subset_of_hidden {T : String} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {K : Finset Lifetime}
    (h : (Value.adt T n cons αs? τs vs ηs).hiddenOf.toFinset ⊆ K) : ηs.toFinset ⊆ K :=
  fun _ hx => h (Multiset.mem_toFinset.mpr
    (Value.mem_hiddenOf_adt_own (List.mem_toFinset.mp hx)))

private theorem HasTypeY.write_congr_aux
    (hbc : new.toBC = old.toBC) (hadt : new.hiddenAdt = old.hiddenAdt)
    (hret : new.retained = old.retained)
    (hleaf : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value},
      HasTypeY D Δ Γ Α Y U old τ → HasTypeY D Δ Γ Α Y U new τ)
    (hstep : ∀ {u c : Value} {e : PathElem} {Q : PathElems}, Ok u (e :: Q) →
      u.childAt e = some c → Ok c Q)
    (K : Finset Lifetime)
    (hforget : ∀ {u u' : Value} {Q : PathElems} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U : Multiset Lifetime}, Γ.forbidden ⊆ K → Ok u Q → Read u Q old → Write u Q new u' →
      ForgettableU D Δ Γ none Α Y U false u → ForgettableU D Δ Γ none Α Y U false u')
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) :
    ∀ {P : PathElems} {out : Value}, Γ.forbidden ⊆ K → U.toFinset ⊆ K →
      v.hiddenOf.toFinset ⊆ K → Ok v P →
      Read v P old → Write v P new out → P ≠ [] → HasTypeY D Δ Γ Α Y U out τ := by
  induction h with
  | exact htgt hY hnf =>
    intro P out _ _ _ _ hr hw hP
    have hbc' := hw.toBC_congr hr hbc
    refine .exact (htgt.trans hbc'.symm) ?_ (hbc' ▸ hnf)
    have h0 := hw.hiddenSubOwn_le (S := 0) hP (by rw [hw.hiddenOf_congr hr hadt hret, add_zero])
    rw [add_zero] at h0
    exact h0.trans hY
  | tail _ hch hY hU hU₁ hbind hcons hnf ih =>
    intro P out hΓK hUK hVK hok hr hw hP
    refine .tail (ih hΓK (subset_of_le_budget ((Multiset.le_add_right _ _).trans hU) hUK) hVK hok
      hr hw hP) hch hY hU hU₁ (fun hne => ?_) hcons hnf
    obtain ⟨ηs, hb, hle⟩ := hbind hne
    exact ⟨ηs, hw.bindable_of_ne hP hb, hle⟩
  | @tuple Γ Α Y U _ _ vs τs Ys Us hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs hcomp ih =>
    intro P out hΓK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨i, c, c', rfl, hc, rfl, hwc⟩ := Write.inv_tuple hw
    have hch : (Value.tuple vs).childAt (.field i) = some c := hc
    have hrc := hr.after_child hch
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hc
    subst hvi
    have hhid : c'.hiddenOf = vs[i].hiddenOf := hwc.hiddenOf_congr hrc hadt hret
    refine .tuple rfl htgt (by simpa using hlen) (by simpa using hlenY) hsum
      (fun j hj hj' => ?_) (by simpa using hlenU) hsumU hUs (fun j hj hj' hj'' hj''' => ?_)
    · refine getElem_set_cases hj (fun w => w.hiddenOf ≤ Ys[j]) (fun hij => ?_)
        (fun _ => hfund j (by simpa using hj) hj')
      subst hij
      rw [hhid]
      exact hfund i hi hj'
    · refine getElem_set_cases hj
        (fun w => HasTypeY D Δ (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Us j).toFinset))
          Α Ys[j] Us[j] w τs[j]) (fun hij => ?_)
        (fun _ => hcomp j (by simpa using hj) hj' hj'' hj''')
      subst hij
      exact HasTypeY.write_congr_leafOr hleaf (hcomp i hi hj' hj'' hj''')
        (fun hok' hr' hw' hQ' => ih i hi hj' hj'' hj'''
          (forbidden_withConsumed_subset hΓK (budgetExcept_subset hsumU hUK i))
          (subset_of_le_budget ((lftBudgetSum_ge hj''').trans hsumU) hUK)
          (Value.hiddenOf_toFinset_child_sub hch hVK) hok' hr' hw' hQ')
        (hstep hok hch) hrc hwc
  | @cons Γ Α Y U _ _ T n αs? τs υs ηs τs' Ys Us hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs
      hcomp ih =>
    intro P out hΓK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨i, c, c', rfl, hc, rfl, hwc⟩ := Write.inv_adt hw
    have hch : (Value.adt T n true αs? τs υs ηs).childAt (.field i) = some c := hc
    have hrc := hr.after_child hch
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hc
    subst hvi
    have hhid : c'.hiddenOf = υs[i].hiddenOf := hwc.hiddenOf_congr hrc hadt hret
    refine .cons rfl htgt (by simpa using hlen) (by simpa using hlenY) hsum
      (fun j hj hj' => ?_) (by simpa using hlenU) hsumU hUs (fun j hj hj' hj'' hj''' => ?_)
    · refine getElem_set_cases hj (fun w => w.hiddenOf ≤ Ys[j]) (fun hij => ?_)
        (fun _ => hfund j (by simpa using hj) hj')
      subst hij
      rw [hhid]
      exact hfund i hi hj'
    · refine getElem_set_cases hj
        (fun w => HasTypeY D Δ
          (Γ.withConsumed (Γ.consumed ∪ ηs.toFinset ∪ (lftBudgetSumExcept Us j).toFinset))
          Α Ys[j] Us[j] w τs'[j]) (fun hij => ?_)
        (fun _ => hcomp j (by simpa using hj) hj' hj'' hj''')
      subst hij
      exact HasTypeY.write_congr_leafOr hleaf (hcomp i hi hj' hj'' hj''')
        (fun hok' hr' hw' hQ' => ih i hi hj' hj'' hj'''
          (forbidden_withConsumed_subset₂ hΓK (own_subset_of_hidden hVK)
            (budgetExcept_subset hsumU hUK i))
          (subset_of_le_budget ((lftBudgetSum_ge hj''').trans hsumU) hUK)
          (Value.hiddenOf_toFinset_child_sub hch hVK) hok' hr' hw' hQ')
        (hstep hok hch) hrc hwc
  | @fold Γ Α Y U _ _ T T_d n αs? αs' τs τs' υs ηs τf Ys Us hsrc htgt hd hn hlenα hlenτ hcompat
      hlenη hnodup hcs hnfα hnfτ hηd hσ hlen hlenY hsum hfund hlenU hsumU hUs hdisjU hcomp ih =>
    intro P out hΓK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨i, c, c', rfl, hc, rfl, hwc⟩ := Write.inv_adt hw
    have hch : (Value.adt T n true αs? τs υs ηs).childAt (.field i) = some c := hc
    have hrc := hr.after_child hch
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hc
    subst hvi
    have hhid : c'.hiddenOf = υs[i].hiddenOf := hwc.hiddenOf_congr hrc hadt hret
    have hsumU' : lftBudgetSum Us ≤ U := (Multiset.le_add_left _ _).trans hsumU
    refine .fold rfl htgt hd hn hlenα hlenτ hcompat hlenη hnodup hcs hnfα hnfτ hηd hσ
      (by simpa using hlen) (by simpa using hlenY) hsum
      (fun j hj hj' => ?_) (by simpa using hlenU) hsumU hUs hdisjU
      (fun j hj hj' hj'' hj''' => ?_)
    · refine getElem_set_cases hj (fun w => w.hiddenOf ≤ Ys[j]) (fun hij => ?_)
        (fun _ => hfund j (by simpa using hj) hj')
      subst hij
      rw [hhid]
      exact hfund i hi hj'
    · refine getElem_set_cases hj
        (fun w => HasTypeY D Δ (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Us j).toFinset))
          Α Ys[j] Us[j] w τf[j]) (fun hij => ?_)
        (fun _ => hcomp j (by simpa using hj) hj' hj'' hj''')
      subst hij
      exact HasTypeY.write_congr_leafOr hleaf (hcomp i hi hj' hj'' hj''')
        (fun hok' hr' hw' hQ' => ih i hi hj' hj'' hj'''
          (forbidden_withConsumed_subset hΓK (budgetExcept_subset hsumU' hUK i))
          (subset_of_le_budget ((lftBudgetSum_ge hj''').trans hsumU') hUK)
          (Value.hiddenOf_toFinset_child_sub hch hVK) hok' hr' hw' hQ')
        (hstep hok hch) hrc hwc
  | @cyclicMutBorrow _ _ _ _ _ _ _ ℓ Α_c α _ τ_p_0 τ_p τ_c_0 τ_c _ _ v_c hsrc htgt hge hnf hp hnfp
      hnfp' hY₂ hY₂U hcs hY₂d hch' hnfc_c hnfc hcont ih =>
    intro P out hΓK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_cyclicMutBorrow hw
    have hch : (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c).childAt .cycle =
        some v_c := rfl
    have hrc := hr.after_child hch
    have hhid : c'.hiddenOf = v_c.hiddenOf := hwc.hiddenOf_congr hrc hadt hret
    have hVc := Value.hiddenOf_toFinset_child_sub hch hVK
    refine .cyclicMutBorrow rfl htgt hge hnf hp hnfp hnfp' (hhid ▸ hY₂) hY₂U hcs hY₂d hch' hnfc_c hnfc ?_
    rw [hhid]
    exact HasTypeY.write_congr_leafOr hleaf hcont
      (fun hok' hr' hw' hQ' => ih (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext]) hVc hVc
        hok' hr' hw' hQ') (hstep hok hch) hrc hwc
  | @mutBorrow _ _ _ _ _ _ _ _ ℓ α₀ α _ τ_p_0 τ_p _ _ v_c hsrc htgt hge hnf hp hnfp hnfp' hYc hUc
      hUcY hdisj hcont ih =>
    intro P out hΓK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_mutBorrow hw
    have hch : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).childAt .deref = some v_c := rfl
    exact .mutBorrow rfl htgt hge hnf hp hnfp hnfp' hYc hUc hUcY hdisj
      (HasTypeY.write_congr_leafOr hleaf hcont
        (fun hok' hr' hw' hQ' => ih hΓK (subset_of_le_budget hUc hUK)
          (Value.hiddenOf_toFinset_child_sub hch hVK) hok' hr' hw' hQ') (hstep hok hch) (hr.after_child hch) hwc)
  | @resLoan _ _ _ _ _ _ _ _ ℓ α₀ β₀ α _ β _ vis τ_p _ _ τ_f _ τ_s v_c hsrc htgt hge hle hnf hp hf
      hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj hcont ih =>
    intro P out hΓK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_resLoan hw
    have hch : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s).childAt .loan = some v_c :=
      rfl
    exact .resLoan rfl htgt hge hle hnf hp hf hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj
      (HasTypeY.write_congr_leafOr hleaf hcont
        (fun hok' hr' hw' hQ' => ih hΓK (subset_of_le_budget hUc hUK)
          (Value.hiddenOf_toFinset_child_sub hch hVK) hok' hr' hw' hQ') (hstep hok hch) (hr.after_child hch) hwc)
  | @shrLoanHidden _ _ _ _ _ v_c _ ℓ α hsrc hcont ih =>
    intro P out hΓK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_shrLoan hw
    have hch : (Value.shrLoan false ℓ α v_c).childAt .loan = some v_c := rfl
    exact .shrLoanHidden rfl
      (HasTypeY.write_congr_leafOr hleaf hcont
        (fun hok' hr' hw' hQ' => ih hΓK hUK (Value.hiddenOf_toFinset_child_sub hch hVK) hok' hr' hw' hQ') (hstep hok hch) (hr.after_child hch) hwc)
  | @ghost _ _ _ _ _ v_c _ ηs hsrc hcont ih =>
    intro P out hΓK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_ghost hw
    have hch : (Value.ghost v_c ηs).childAt .loan = some v_c := rfl
    exact .ghost rfl
      (HasTypeY.write_congr_leafOr hleaf hcont
        (fun hok' hr' hw' hQ' => ih hΓK hUK (Value.hiddenOf_toFinset_child_sub hch hVK) hok' hr' hw' hQ') (hstep hok hch) (hr.after_child hch) hwc)
  | @box _ _ _ _ _ v_c _ _ hsrc htgt hcont ih =>
    intro P out hΓK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_box hw
    have hch : (Value.box v_c).childAt .deref = some v_c := rfl
    exact .box rfl htgt
      (HasTypeY.write_congr_leafOr hleaf hcont
        (fun hok' hr' hw' hQ' => ih hΓK hUK (Value.hiddenOf_toFinset_child_sub hch hVK) hok' hr' hw' hQ') (hstep hok hch) (hr.after_child hch) hwc)
  | bot htgt hY hYh hc hch hxf hcompat hf hct hnf =>
    intro P out hΓK _ _ hok hr hw _
    have hbc' := hw.toBC_congr hr hbc
    have hhid := hw.hiddenOf_congr hr hadt hret
    refine .bot htgt hY (by rw [hhid]; exact hYh) hc (hbc' ▸ hch) hxf hcompat ?_ ?_ (hbc' ▸ hnf)
    · have hf' := hforget (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext]) hok hr hw hf
      show ForgettableU D Δ _ none _ out.hiddenOf out.hiddenOf false out
      rw [hhid]
      exact hf'
    unfold CompatType at hct ⊢
    rw [hbc']
    exact hct
  | @ifThenElseTrue _ _ _ _ _ _ _ v_c _ τ_i_0 τ _ s hsrc htgt hYv hUv hUvY hdisj hnf hcont ih =>
    intro P out hΓK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_ifThenElse hw
    have hch : (Value.ifThenElse s true v_c τ_i_0 τ).childAt .ifThenElse = some v_c := rfl
    exact .ifThenElseTrue rfl htgt hYv hUv hUvY hdisj hnf
      (HasTypeY.write_congr_leafOr hleaf hcont
        (fun hok' hr' hw' hQ' => ih hΓK (subset_of_le_budget hUv hUK)
          (Value.hiddenOf_toFinset_child_sub hch hVK) hok' hr' hw' hQ') (hstep hok hch) (hr.after_child hch) hwc)
  | @ifThenElseFalse _ _ _ _ _ _ _ v_c _ τ_i_0 τ _ s hsrc htgt hYv hUv hUvY hdisj hnf hcont ih =>
    intro P out hΓK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_ifThenElse hw
    have hch : (Value.ifThenElse s false v_c τ_i_0 τ).childAt .ifThenElse = some v_c := rfl
    exact .ifThenElseFalse rfl htgt hYv hUv hUvY hdisj hnf
      (HasTypeY.write_congr_leafOr hleaf hcont
        (fun hok' hr' hw' hQ' => ih hΓK (subset_of_le_budget hUv hUK)
          (Value.hiddenOf_toFinset_child_sub hch hVK) hok' hr' hw' hQ') (hstep hok hch) (hr.after_child hch) hwc)

/-- **Positional typing along a write keeping images and hidden lifetimes.** A write of `new`
    over `old` at the end of a path satisfying a predicate `Ok` closed under stepping into the
    child keeps the positional typing when `new` has the BC image and the hidden lifetimes of
    `old`, every typing of `old` is one of `new` (the leaf), and the LLBCα forgettability of
    every node on the path is transported (HasType-Bot at a node above the leaf). The
    structural rules descend into the child on the path; HasType-Exact above the leaf keeps
    the image, the hidden lifetimes and the list `own(·)` of the node. The forgettability is
    transported in the contexts of the derivation, whose forbidden lifetimes stay in any set
    `K` containing those of the root context and its binding budget (the structural rules
    consume parts of the binding budget). -/
theorem HasTypeY.write_congr_in
    (hbc : new.toBC = old.toBC) (hadt : new.hiddenAdt = old.hiddenAdt)
    (hret : new.retained = old.retained)
    (hleaf : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value},
      HasTypeY D Δ Γ Α Y U old τ → HasTypeY D Δ Γ Α Y U new τ)
    (hstep : ∀ {u c : Value} {e : PathElem} {Q : PathElems}, Ok u (e :: Q) →
      u.childAt e = some c → Ok c Q)
    (K : Finset Lifetime)
    (hforget : ∀ {u u' : Value} {Q : PathElems} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U : Multiset Lifetime}, Γ.forbidden ⊆ K → Ok u Q → Read u Q old → Write u Q new u' →
      ForgettableU D Δ Γ none Α Y U false u → ForgettableU D Δ Γ none Α Y U false u')
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) (hΓK : Γ.forbidden ⊆ K) (hUK : U.toFinset ⊆ K)
    (hVK : v.hiddenOf.toFinset ⊆ K) {P : PathElems} {out : Value} (hok : Ok v P)
    (hr : Read v P old) (hw : Write v P new out) : HasTypeY D Δ Γ Α Y U out τ :=
  HasTypeY.write_congr_leafOr hleaf h
    (fun hok' hr' hw' hP' =>
      HasTypeY.write_congr_aux hbc hadt hret hleaf hstep K hforget h hΓK hUK hVK hok' hr' hw'
        hP')
    hok hr hw

/-- `HasTypeY.write_congr_in` with no information on the contexts. -/
theorem HasTypeY.write_congr
    (hbc : new.toBC = old.toBC) (hadt : new.hiddenAdt = old.hiddenAdt)
    (hret : new.retained = old.retained)
    (hleaf : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value},
      HasTypeY D Δ Γ Α Y U old τ → HasTypeY D Δ Γ Α Y U new τ)
    (hstep : ∀ {u c : Value} {e : PathElem} {Q : PathElems}, Ok u (e :: Q) →
      u.childAt e = some c → Ok c Q)
    (hforget : ∀ {u u' : Value} {Q : PathElems} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U : Multiset Lifetime}, Ok u Q → Read u Q old → Write u Q new u' →
      ForgettableU D Δ Γ none Α Y U false u → ForgettableU D Δ Γ none Α Y U false u')
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) {P : PathElems} {out : Value} (hok : Ok v P)
    (hr : Read v P old) (hw : Write v P new out) : HasTypeY D Δ Γ Α Y U out τ :=
  HasTypeY.write_congr_in hbc hadt hret hleaf hstep (Γ.forbidden ∪ U.toFinset ∪ v.hiddenOf.toFinset)
    (fun _ => hforget) h (Finset.subset_union_left.trans Finset.subset_union_left)
    (Finset.subset_union_right.trans Finset.subset_union_left) Finset.subset_union_right hok hr hw

/-- `HasTypeY.write_congr_in` for `has_type` (the root budget `hidden(·)` is unchanged; the
    root context `ext(Γ)` forbids nothing). -/
theorem HasType.write_congr_in
    (hbc : new.toBC = old.toBC) (hadt : new.hiddenAdt = old.hiddenAdt)
    (hret : new.retained = old.retained)
    (hleaf : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value},
      HasTypeY D Δ Γ Α Y U old τ → HasTypeY D Δ Γ Α Y U new τ)
    (hstep : ∀ {u c : Value} {e : PathElem} {Q : PathElems}, Ok u (e :: Q) →
      u.childAt e = some c → Ok c Q)
    (K : Finset Lifetime)
    (hforget : ∀ {u u' : Value} {Q : PathElems} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U : Multiset Lifetime}, Γ.forbidden ⊆ K → Ok u Q → Read u Q old → Write u Q new u' →
      ForgettableU D Δ Γ none Α Y U false u → ForgettableU D Δ Γ none Α Y U false u')
    {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    (h : HasType D Δ Γ Α v τ) (hK : v.hiddenOf.toFinset ⊆ K) {P : PathElems} {out : Value}
    (hok : Ok v P) (hr : Read v P old) (hw : Write v P new out) : HasType D Δ Γ Α out τ := by
  unfold HasType at h ⊢
  rw [hw.hiddenOf_congr hr hadt hret]
  exact HasTypeY.write_congr_in hbc hadt hret hleaf hstep K hforget h
    (by simp [BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext]) hK hK hok hr hw

/-- `HasTypeY.write_congr` for `has_type` (the root budget `hidden(·)` is unchanged). -/
theorem HasType.write_congr
    (hbc : new.toBC = old.toBC) (hadt : new.hiddenAdt = old.hiddenAdt)
    (hret : new.retained = old.retained)
    (hleaf : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value},
      HasTypeY D Δ Γ Α Y U old τ → HasTypeY D Δ Γ Α Y U new τ)
    (hstep : ∀ {u c : Value} {e : PathElem} {Q : PathElems}, Ok u (e :: Q) →
      u.childAt e = some c → Ok c Q)
    (hforget : ∀ {u u' : Value} {Q : PathElems} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U : Multiset Lifetime}, Ok u Q → Read u Q old → Write u Q new u' →
      ForgettableU D Δ Γ none Α Y U false u → ForgettableU D Δ Γ none Α Y U false u')
    {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    (h : HasType D Δ Γ Α v τ) {P : PathElems} {out : Value} (hok : Ok v P)
    (hr : Read v P old) (hw : Write v P new out) : HasType D Δ Γ Α out τ := by
  unfold HasType at h ⊢
  rw [hw.hiddenOf_congr hr hadt hret]
  exact HasTypeY.write_congr hbc hadt hret hleaf hstep hforget h hok hr hw

end WriteCongr

/-! ### Positional write-back: the image goes down along the write path -/

section WriteBack

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Ok : Value → PathElems → Prop} {old new : Value}
  {K : Finset Lifetime}

/-- At the end of the path, the transport is the leaf hypothesis; otherwise it is the
    transport below the root. -/
private theorem HasTypeY.write_back_leafOr
    (hleaf : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value},
      Γ.exists = ∅ → HasTypeY D Δ Γ Α Y U old τ → HasTypeY D Δ Γ Α Y U new τ)
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {c : Value} {τ : BC.Value}
    (hc : HasTypeY D Δ Γ Α Y U c τ) (hΓ : Γ.exists = ∅) (hΓK : Γ.consumed ⊆ K)
    (hYK : Y.toFinset ⊆ K) (hUK : U.toFinset ⊆ K) (hVK : c.hiddenOf.toFinset ⊆ K)
    (ih : ∀ {Q : PathElems} {out : Value}, Γ.exists = ∅ → Γ.consumed ⊆ K → Y.toFinset ⊆ K →
      U.toFinset ⊆ K → c.hiddenOf.toFinset ⊆ K → Ok c Q → Read c Q old →
      Write c Q new out → Q ≠ [] → HasTypeY D Δ Γ Α Y U out τ)
    {Q : PathElems} {out : Value} (hok : Ok c Q) (hr : Read c Q old)
    (hw : Write c Q new out) : HasTypeY D Δ Γ Α Y U out τ := by
  rcases Q with _ | ⟨e, Q⟩
  · have h1 : old = c := hr.det (.base rfl rfl)
    have h2 : out = new := hw.det (.base rfl rfl)
    subst h1 h2
    exact hleaf hΓ hc
  · exact ih hΓ hΓK hYK hUK hVK hok hr hw (List.cons_ne_nil _ _)

private theorem HasTypeY.write_back_aux
    (hadt : new.hiddenAdt = old.hiddenAdt) (hret : new.retained = old.retained)
    (hleaf : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value},
      Γ.exists = ∅ → HasTypeY D Δ Γ Α Y U old τ → HasTypeY D Δ Γ Α Y U new τ)
    (hstepOk : ∀ {u c : Value} {e : PathElem} {Q : PathElems}, Ok u (e :: Q) →
      u.childAt e = some c → Ok c Q)
    (hstep : ∀ {u u' : Value} {Q : PathElems} {Γ : BC.ExtLftCtx} {Α : BC.LftSet},
      Ok u Q → Read u Q old → Write u Q new u' → Q ≠ [] → Γ.exists = ∅ →
      Γ.NoForbidden u.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular u'.toBC u.toBC ∧ Γ.NoForbidden u'.toBC)
    (hbot : ∀ {u u' : Value} {Q : PathElems} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U Y₁ : Multiset Lifetime} {τ_b τ' : BC.Value} {X : Finset Lifetime},
      Ok u Q → Read u Q old → Write u Q new u' → Q ≠ [] → Γ.exists = ∅ →
      Γ.consumed ⊆ K → Y.toFinset ⊆ K → U.toFinset ⊆ K → Y₁ + X.val ≤ U →
      Y₁ + X.val ≤ u.hiddenOf → (Y₁ + X.val).toFinset ∩ Γ.consumed = ∅ →
      Chain D Δ Γ Y₁ Α .regular u.toBC τ' →
      BC.ExtForgettable D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) none Α false τ' →
      BC.Compat D τ' τ_b →
      Forgettable₀ D Δ (.ext Γ.ctx) Α false u → CompatType D u τ_b →
      Γ.NoForbidden u.toBC →
      HasTypeY D Δ Γ Α Y U u' (.bot τ_b))
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) :
    ∀ {P : PathElems} {out : Value}, Γ.exists = ∅ → Γ.consumed ⊆ K → Y.toFinset ⊆ K →
      U.toFinset ⊆ K → v.hiddenOf.toFinset ⊆ K → Ok v P → Read v P old → Write v P new out →
      P ≠ [] → HasTypeY D Δ Γ Α Y U out τ := by
  induction h with
  | @exact _ _ Yn _ _ _ htgt hY hnf =>
    intro P out hΓ hΓK hYK hUK hVK hok hr hw hP
    subst htgt
    obtain ⟨hst, hnf'⟩ := hstep hok hr hw hP hΓ hnf
    have hY' : out.hiddenOf - (out.own : Multiset Lifetime) ≤ Yn := by
      have h0 := hw.hiddenSubOwn_le (S := 0) hP (by rw [hw.hiddenOf_congr hr hadt hret, add_zero])
      rw [add_zero] at h0
      exact h0.trans hY
    refine .tail (Y₂ := 0) (U₁ := 0) (.exact rfl hY' hnf') (Chain.of_ext hst) (by simp)
      (by rw [add_zero]; exact Multiset.zero_le _) (Multiset.zero_le _) (by simp) (by simp) hnf
  | tail _ hch hY hU hU₁ hbind hcons hnf ih =>
    intro P out hΓ hΓK hYK hUK hVK hok hr hw hP
    refine .tail (ih hΓ hΓK (subset_of_le_budget ((Multiset.le_add_right _ _).trans hY) hYK)
      (subset_of_le_budget ((Multiset.le_add_right _ _).trans hU) hUK) hVK hok hr hw hP)
      hch hY hU hU₁ (fun hne => ?_) hcons hnf
    obtain ⟨ηs, hb, hle⟩ := hbind hne
    exact ⟨ηs, hw.bindable_of_ne hP hb, hle⟩
  | @tuple Γ Α Y U _ _ vs τs Ys Us hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs hcomp ih =>
    intro P out hΓ hΓK hYK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨i, c, c', rfl, hc, rfl, hwc⟩ := Write.inv_tuple hw
    have hch : (Value.tuple vs).childAt (.field i) = some c := hc
    have hrc := hr.after_child hch
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hc
    subst hvi
    have hhid : c'.hiddenOf = vs[i].hiddenOf := hwc.hiddenOf_congr hrc hadt hret
    refine .tuple rfl htgt (by simpa using hlen) (by simpa using hlenY) hsum
      (fun j hj hj' => ?_) (by simpa using hlenU) hsumU hUs (fun j hj hj' hj'' hj''' => ?_)
    · refine getElem_set_cases hj (fun w => w.hiddenOf ≤ Ys[j]) (fun hij => ?_)
        (fun _ => hfund j (by simpa using hj) hj')
      subst hij
      rw [hhid]
      exact hfund i hi hj'
    · refine getElem_set_cases hj
        (fun w => HasTypeY D Δ (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Us j).toFinset))
          Α Ys[j] Us[j] w τs[j]) (fun hij => ?_)
        (fun _ => hcomp j (by simpa using hj) hj' hj'' hj''')
      subst hij
      exact HasTypeY.write_back_leafOr hleaf (hcomp i hi hj' hj'' hj''') hΓ
        (Finset.union_subset hΓK (budgetExcept_subset hsumU hUK i))
        (subset_of_le_budget ((lftBudgetSum_ge hj'').trans hsum) hYK)
        (subset_of_le_budget ((lftBudgetSum_ge hj''').trans hsumU) hUK)
        (Value.hiddenOf_toFinset_child_sub hch hVK)
        (fun hΓ' hΓK' hYK' hUK' hVK' hok' hr' hw' hQ' =>
          ih i hi hj' hj'' hj''' hΓ' hΓK' hYK' hUK' hVK' hok' hr' hw' hQ')
        (hstepOk hok hch) hrc hwc
  | @cons Γ Α Y U _ _ T n αs? τs υs ηs τs' Ys Us hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs
      hcomp ih =>
    intro P out hΓ hΓK hYK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨i, c, c', rfl, hc, rfl, hwc⟩ := Write.inv_adt hw
    have hch : (Value.adt T n true αs? τs υs ηs).childAt (.field i) = some c := hc
    have hrc := hr.after_child hch
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hc
    subst hvi
    have hhid : c'.hiddenOf = υs[i].hiddenOf := hwc.hiddenOf_congr hrc hadt hret
    refine .cons rfl htgt (by simpa using hlen) (by simpa using hlenY) hsum
      (fun j hj hj' => ?_) (by simpa using hlenU) hsumU hUs (fun j hj hj' hj'' hj''' => ?_)
    · refine getElem_set_cases hj (fun w => w.hiddenOf ≤ Ys[j]) (fun hij => ?_)
        (fun _ => hfund j (by simpa using hj) hj')
      subst hij
      rw [hhid]
      exact hfund i hi hj'
    · refine getElem_set_cases hj
        (fun w => HasTypeY D Δ
          (Γ.withConsumed (Γ.consumed ∪ ηs.toFinset ∪ (lftBudgetSumExcept Us j).toFinset))
          Α Ys[j] Us[j] w τs'[j]) (fun hij => ?_)
        (fun _ => hcomp j (by simpa using hj) hj' hj'' hj''')
      subst hij
      exact HasTypeY.write_back_leafOr hleaf (hcomp i hi hj' hj'' hj''') hΓ
        (Finset.union_subset (Finset.union_subset hΓK (own_subset_of_hidden hVK))
          (budgetExcept_subset hsumU hUK i))
        (subset_of_le_budget ((lftBudgetSum_ge hj'').trans hsum) hYK)
        (subset_of_le_budget ((lftBudgetSum_ge hj''').trans hsumU) hUK)
        (Value.hiddenOf_toFinset_child_sub hch hVK)
        (fun hΓ' hΓK' hYK' hUK' hVK' hok' hr' hw' hQ' =>
          ih i hi hj' hj'' hj''' hΓ' hΓK' hYK' hUK' hVK' hok' hr' hw' hQ')
        (hstepOk hok hch) hrc hwc
  | @fold Γ Α Y U _ _ T T_d n αs? αs' τs τs' υs ηs τf Ys Us hsrc htgt hd hn hlenα hlenτ hcompat
      hlenη hnodup hcs hnfα hnfτ hηd hσ hlen hlenY hsum hfund hlenU hsumU hUs hdisjU hcomp ih =>
    intro P out hΓ hΓK hYK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨i, c, c', rfl, hc, rfl, hwc⟩ := Write.inv_adt hw
    have hch : (Value.adt T n true αs? τs υs ηs).childAt (.field i) = some c := hc
    have hrc := hr.after_child hch
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hc
    subst hvi
    have hhid : c'.hiddenOf = υs[i].hiddenOf := hwc.hiddenOf_congr hrc hadt hret
    have hsum' : lftBudgetSum Ys ≤ Y := (Multiset.le_add_left _ _).trans hsum
    have hsumU' : lftBudgetSum Us ≤ U := (Multiset.le_add_left _ _).trans hsumU
    refine .fold rfl htgt hd hn hlenα hlenτ hcompat hlenη hnodup hcs hnfα hnfτ hηd hσ
      (by simpa using hlen) (by simpa using hlenY) hsum
      (fun j hj hj' => ?_) (by simpa using hlenU) hsumU hUs hdisjU
      (fun j hj hj' hj'' hj''' => ?_)
    · refine getElem_set_cases hj (fun w => w.hiddenOf ≤ Ys[j]) (fun hij => ?_)
        (fun _ => hfund j (by simpa using hj) hj')
      subst hij
      rw [hhid]
      exact hfund i hi hj'
    · refine getElem_set_cases hj
        (fun w => HasTypeY D Δ (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Us j).toFinset))
          Α Ys[j] Us[j] w τf[j]) (fun hij => ?_)
        (fun _ => hcomp j (by simpa using hj) hj' hj'' hj''')
      subst hij
      exact HasTypeY.write_back_leafOr hleaf (hcomp i hi hj' hj'' hj''') hΓ
        (Finset.union_subset hΓK (budgetExcept_subset hsumU' hUK i))
        (subset_of_le_budget ((lftBudgetSum_ge hj'').trans hsum') hYK)
        (subset_of_le_budget ((lftBudgetSum_ge hj''').trans hsumU') hUK)
        (Value.hiddenOf_toFinset_child_sub hch hVK)
        (fun hΓ' hΓK' hYK' hUK' hVK' hok' hr' hw' hQ' =>
          ih i hi hj' hj'' hj''' hΓ' hΓK' hYK' hUK' hVK' hok' hr' hw' hQ')
        (hstepOk hok hch) hrc hwc
  | @cyclicMutBorrow _ _ _ _ _ _ _ ℓ Α_c α _ τ_p_0 τ_p τ_c_0 τ_c _ _ v_c hsrc htgt hge hnf hp hnfp
      hnfp' hY₂ hY₂U hcs hY₂d hch' hnfc_c hnfc hcont ih =>
    intro P out hΓ hΓK hYK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_cyclicMutBorrow hw
    have hch : (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c).childAt .cycle =
        some v_c := rfl
    have hrc := hr.after_child hch
    have hhid : c'.hiddenOf = v_c.hiddenOf := hwc.hiddenOf_congr hrc hadt hret
    have hVc := Value.hiddenOf_toFinset_child_sub hch hVK
    refine .cyclicMutBorrow rfl htgt hge hnf hp hnfp hnfp' (hhid ▸ hY₂) hY₂U hcs hY₂d hch' hnfc_c hnfc ?_
    rw [hhid]
    exact HasTypeY.write_back_leafOr hleaf hcont rfl (by simp [BC.ExtLftCtx.ext]) hVc hVc hVc ih
      (hstepOk hok hch) hrc hwc
  | @mutBorrow _ _ _ _ _ _ _ _ ℓ α₀ α _ τ_p_0 τ_p _ _ v_c hsrc htgt hge hnf hp hnfp hnfp' hYc hUc
      hUcY hdisj hcont ih =>
    intro P out hΓ hΓK hYK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_mutBorrow hw
    have hch : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).childAt .deref = some v_c := rfl
    exact .mutBorrow rfl htgt hge hnf hp hnfp hnfp' hYc hUc hUcY hdisj
      (HasTypeY.write_back_leafOr hleaf hcont hΓ hΓK (subset_of_le_budget hYc hYK)
        (subset_of_le_budget hUc hUK) (Value.hiddenOf_toFinset_child_sub hch hVK) ih
        (hstepOk hok hch) (hr.after_child hch) hwc)
  | @resLoan _ _ _ _ _ _ _ _ ℓ α₀ β₀ α _ β _ vis τ_p _ _ τ_f _ τ_s v_c hsrc htgt hge hle hnf hp hf
      hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj hcont ih =>
    intro P out hΓ hΓK hYK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_resLoan hw
    have hch : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s).childAt .loan = some v_c :=
      rfl
    exact .resLoan rfl htgt hge hle hnf hp hf hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj
      (HasTypeY.write_back_leafOr hleaf hcont hΓ hΓK (subset_of_le_budget hYc hYK)
        (subset_of_le_budget hUc hUK) (Value.hiddenOf_toFinset_child_sub hch hVK) ih
        (hstepOk hok hch) (hr.after_child hch) hwc)
  | @shrLoanHidden _ _ _ _ _ v_c _ ℓ α hsrc hcont ih =>
    intro P out hΓ hΓK hYK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_shrLoan hw
    have hch : (Value.shrLoan false ℓ α v_c).childAt .loan = some v_c := rfl
    exact .shrLoanHidden rfl
      (HasTypeY.write_back_leafOr hleaf hcont hΓ hΓK hYK hUK
        (Value.hiddenOf_toFinset_child_sub hch hVK) ih (hstepOk hok hch) (hr.after_child hch) hwc)
  | @ghost _ _ _ _ _ v_c _ ηs hsrc hcont ih =>
    intro P out hΓ hΓK hYK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_ghost hw
    have hch : (Value.ghost v_c ηs).childAt .loan = some v_c := rfl
    exact .ghost rfl
      (HasTypeY.write_back_leafOr hleaf hcont hΓ hΓK hYK hUK
        (Value.hiddenOf_toFinset_child_sub hch hVK) ih (hstepOk hok hch) (hr.after_child hch) hwc)
  | @box _ _ _ _ _ v_c _ _ hsrc htgt hcont ih =>
    intro P out hΓ hΓK hYK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_box hw
    have hch : (Value.box v_c).childAt .deref = some v_c := rfl
    exact .box rfl htgt
      (HasTypeY.write_back_leafOr hleaf hcont hΓ hΓK hYK hUK
        (Value.hiddenOf_toFinset_child_sub hch hVK) ih (hstepOk hok hch) (hr.after_child hch) hwc)
  | bot htgt hY hYh hc hch hxf hcompat hf hct hnf =>
    intro P out hΓ hΓK hYK hUK _ hok hr hw hP
    subst htgt
    exact hbot hok hr hw hP hΓ hΓK hYK hUK hY hYh hc hch hxf hcompat hf hct hnf
  | @ifThenElseTrue _ _ _ _ _ _ _ v_c _ τ_i_0 τ _ s hsrc htgt hYv hUv hUvY hdisj hnf hcont ih =>
    intro P out hΓ hΓK hYK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_ifThenElse hw
    have hch : (Value.ifThenElse s true v_c τ_i_0 τ).childAt .ifThenElse = some v_c := rfl
    exact .ifThenElseTrue rfl htgt hYv hUv hUvY hdisj hnf
      (HasTypeY.write_back_leafOr hleaf hcont hΓ hΓK (subset_of_le_budget hYv hYK)
        (subset_of_le_budget hUv hUK) (Value.hiddenOf_toFinset_child_sub hch hVK) ih
        (hstepOk hok hch) (hr.after_child hch) hwc)
  | @ifThenElseFalse _ _ _ _ _ _ _ v_c _ τ_i_0 τ _ s hsrc htgt hYv hUv hUvY hdisj hnf hcont ih =>
    intro P out hΓ hΓK hYK hUK hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_ifThenElse hw
    have hch : (Value.ifThenElse s false v_c τ_i_0 τ).childAt .ifThenElse = some v_c := rfl
    exact .ifThenElseFalse rfl htgt hYv hUv hUvY hdisj hnf
      (HasTypeY.write_back_leafOr hleaf hcont hΓ hΓK (subset_of_le_budget hYv hYK)
        (subset_of_le_budget hUv hUK) (Value.hiddenOf_toFinset_child_sub hch hVK) ih
        (hstepOk hok hch) (hr.after_child hch) hwc)

/-- **Positional write-back along a write path** (J1 / L1). A write of `new` over `old` at
    the end of a path satisfying `Ok` (closed under stepping into the child) keeps the
    positional typing when `new` has the hidden lifetimes of `old` and:
    - every typing of `old` is one of `new` (the leaf, `hleaf`);
    - at every node `u` strictly above the leaf, rewritten to `u'`, the image goes down by an
      extended step binding nothing in the node's context (`hstep`): a node typed by
      HasType-Exact is re-typed by HasType-Tail over HasType-Exact of `u'` with this one step;
    - every node strictly above the leaf typed by HasType-Bot is re-typed (`hbot`).
    The structural rules descend into the child on the path; the siblings keep their typings
    (the hidden lifetimes, hence the budgets, are unchanged). The contexts of a positional
    typing of `has_type` bind nothing (`Γ.exists = ∅`): every rule but the chains of
    HasType-Tail and the forgettability of HasType-Bot keeps `Γ.exists`. -/
theorem HasTypeY.write_back
    (hadt : new.hiddenAdt = old.hiddenAdt) (hret : new.retained = old.retained)
    (hleaf : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value},
      Γ.exists = ∅ → HasTypeY D Δ Γ Α Y U old τ → HasTypeY D Δ Γ Α Y U new τ)
    (hstepOk : ∀ {u c : Value} {e : PathElem} {Q : PathElems}, Ok u (e :: Q) →
      u.childAt e = some c → Ok c Q)
    (hstep : ∀ {u u' : Value} {Q : PathElems} {Γ : BC.ExtLftCtx} {Α : BC.LftSet},
      Ok u Q → Read u Q old → Write u Q new u' → Q ≠ [] → Γ.exists = ∅ →
      Γ.NoForbidden u.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular u'.toBC u.toBC ∧ Γ.NoForbidden u'.toBC)
    (hbot : ∀ {u u' : Value} {Q : PathElems} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U Y₁ : Multiset Lifetime} {τ_b τ' : BC.Value} {X : Finset Lifetime},
      Ok u Q → Read u Q old → Write u Q new u' → Q ≠ [] → Γ.exists = ∅ →
      Γ.consumed ⊆ K → Y.toFinset ⊆ K → U.toFinset ⊆ K → Y₁ + X.val ≤ U →
      Y₁ + X.val ≤ u.hiddenOf → (Y₁ + X.val).toFinset ∩ Γ.consumed = ∅ →
      Chain D Δ Γ Y₁ Α .regular u.toBC τ' →
      BC.ExtForgettable D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) none Α false τ' →
      BC.Compat D τ' τ_b →
      Forgettable₀ D Δ (.ext Γ.ctx) Α false u → CompatType D u τ_b →
      Γ.NoForbidden u.toBC →
      HasTypeY D Δ Γ Α Y U u' (.bot τ_b))
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) (hΓ : Γ.exists = ∅) (hΓK : Γ.consumed ⊆ K)
    (hYK : Y.toFinset ⊆ K) (hUK : U.toFinset ⊆ K) (hVK : v.hiddenOf.toFinset ⊆ K)
    {P : PathElems} {out : Value} (hok : Ok v P) (hr : Read v P old) (hw : Write v P new out) :
    HasTypeY D Δ Γ Α Y U out τ :=
  HasTypeY.write_back_leafOr hleaf h hΓ hΓK hYK hUK hVK
    (fun hΓ' hΓK' hYK' hUK' hVK' hok' hr' hw' hP' =>
      HasTypeY.write_back_aux hadt hret hleaf hstepOk hstep hbot h hΓ' hΓK' hYK' hUK' hVK' hok'
        hr' hw' hP')
    hok hr hw

/-- `HasTypeY.write_back` for `has_type` (the root budget `hidden(·)` is unchanged). -/
theorem HasType.write_back
    (hadt : new.hiddenAdt = old.hiddenAdt) (hret : new.retained = old.retained)
    (hleaf : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value},
      Γ.exists = ∅ → HasTypeY D Δ Γ Α Y U old τ → HasTypeY D Δ Γ Α Y U new τ)
    (hstepOk : ∀ {u c : Value} {e : PathElem} {Q : PathElems}, Ok u (e :: Q) →
      u.childAt e = some c → Ok c Q)
    (hstep : ∀ {u u' : Value} {Q : PathElems} {Γ : BC.ExtLftCtx} {Α : BC.LftSet},
      Ok u Q → Read u Q old → Write u Q new u' → Q ≠ [] → Γ.exists = ∅ →
      Γ.NoForbidden u.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular u'.toBC u.toBC ∧ Γ.NoForbidden u'.toBC)
    (hbot : ∀ {u u' : Value} {Q : PathElems} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U Y₁ : Multiset Lifetime} {τ_b τ' : BC.Value} {X : Finset Lifetime},
      Ok u Q → Read u Q old → Write u Q new u' → Q ≠ [] → Γ.exists = ∅ →
      Γ.consumed ⊆ K → Y.toFinset ⊆ K → U.toFinset ⊆ K → Y₁ + X.val ≤ U →
      Y₁ + X.val ≤ u.hiddenOf → (Y₁ + X.val).toFinset ∩ Γ.consumed = ∅ →
      Chain D Δ Γ Y₁ Α .regular u.toBC τ' →
      BC.ExtForgettable D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) none Α false τ' →
      BC.Compat D τ' τ_b →
      Forgettable₀ D Δ (.ext Γ.ctx) Α false u → CompatType D u τ_b →
      Γ.NoForbidden u.toBC →
      HasTypeY D Δ Γ Α Y U u' (.bot τ_b))
    {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    (h : HasType D Δ Γ Α v τ) (hvK : v.hiddenOf.toFinset ⊆ K) {P : PathElems} {out : Value}
    (hok : Ok v P) (hr : Read v P old) (hw : Write v P new out) : HasType D Δ Γ Α out τ := by
  unfold HasType at h ⊢
  rw [hw.hiddenOf_congr hr hadt hret]
  exact HasTypeY.write_back hadt hret hleaf hstepOk hstep hbot h rfl
    (by simp [BC.ExtLftCtx.ext]) hvK hvK hvK hok hr hw

end WriteBack

/-! ### The extended step along a write path

The image of a node above the written position goes down by a step built structurally from
the step at the leaf (L1): the congruence rules of extended subtyping (Tuple / Cons with the
trivial split of a context binding nothing, MutableBorrow / ReservedLoan / MutableLoan with
reflexive promises and futures, SharedLoan, Box, IfThenElse), and reflexivity at the nodes whose
image does not depend on the child (folded ADTs, cyclic, virtual and activated nodes, ⊥). -/

theorem noForbidden_of_lifetimes_subset {Γ : BC.ExtLftCtx} {τ τ' : BC.Value}
    (hsub : ∀ γ ∈ τ'.lifetimes, γ ∈ τ.lifetimes) (h : Γ.NoForbidden τ) : Γ.NoForbidden τ' :=
  BC.ExtLftCtx.noForbidden_iff.mpr fun γ hγ => BC.ExtLftCtx.noForbidden_iff.mp h γ (hsub γ hγ)

theorem notForbidden_of_noForbidden {Γ : BC.ExtLftCtx} {α : Option Lifetime}
    {τ : BC.Value} (hmem : ∀ a, α = some a → a ∈ τ.lifetimes) (h : Γ.NoForbidden τ) :
    Γ.NotForbidden α :=
  fun a ha => BC.ExtLftCtx.noForbidden_iff.mp h a (hmem a ha)

theorem noForbidden_of_mem_list {Γ : BC.ExtLftCtx} {τs : List BC.Value} {τ : BC.Value}
    (hτ : τ ∈ τs)
    (h : ∀ γ ∈ τs.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅, γ ∉ Γ.forbidden) :
    Γ.NoForbidden τ :=
  BC.ExtLftCtx.noForbidden_iff.mpr fun γ hγ =>
    h γ (BC.Values.mem_foldl_lifetimes_iff.mpr (Or.inr ⟨τ, hτ, hγ⟩))

/-- A step between equal images. -/
theorem extStep_of_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {a b : BC.Value} (h : a = b) (hnf : Γ.NoForbidden b) :
    BC.ExtSubtype D Δ.toBC Γ Α .regular a b ∧ Γ.NoForbidden a :=
  ⟨.refl h rfl hnf, h ▸ hnf⟩

/-- The components of a list written at `i`: the written component steps down by `hi`, the
    others are unchanged. -/
private theorem extStep_set {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {vs : List Value} {i : Nat} {c c' : Value} (hc : vs[i]? = some c)
    (hnf : ∀ τ ∈ vs.map Value.toBC, Γ.NoForbidden τ)
    (hi : BC.ExtSubtype D Δ.toBC Γ Α .regular c'.toBC c.toBC ∧ Γ.NoForbidden c'.toBC) :
    ((vs.set i c').map Value.toBC).length = (vs.map Value.toBC).length ∧
    (∀ j (hj : j < ((vs.set i c').map Value.toBC).length),
      BC.ExtSubtype D Δ.toBC Γ Α .regular ((vs.set i c').map Value.toBC)[j]
        ((vs.map Value.toBC)[j]'(by simpa using hj))) ∧
    ∀ τ ∈ (vs.set i c').map Value.toBC, Γ.NoForbidden τ := by
  obtain ⟨hlt, hvi⟩ := List.getElem?_eq_some_iff.mp hc
  refine ⟨by simp, fun j hj => ?_, fun τ hτ => ?_⟩
  · by_cases hji : i = j
    · subst hji
      simp only [List.getElem_map, List.getElem_set_self]
      rw [hvi]
      exact hi.1
    · simp only [List.getElem_map, List.getElem_set_ne hji]
      exact .refl rfl rfl (hnf _ (List.mem_map.mpr ⟨_, List.getElem_mem _, rfl⟩))
  · obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hτ
    rcases List.mem_or_eq_of_mem_set hw with hw | rfl
    · exact hnf _ (List.mem_map.mpr ⟨w, hw, rfl⟩)
    · exact hi.2

/-- `Write.extSubtype_back` in the contexts of a class `R` binding nothing and closed under
    sealing and restriction (the contexts the step is rebuilt in along the path): the leaf step
    is needed only there. -/
theorem Write.extSubtype_back_in {D : BC.DeclCtx} {Δ : TyVarCtx} {v new out : Value}
    {P : PathElems} {R : BC.ExtLftCtx → Prop} (hRe : ∀ {Γ : BC.ExtLftCtx}, R Γ → Γ.exists = ∅)
    (hRs : ∀ {Γ : BC.ExtLftCtx}, R Γ → R Γ.seal)
    (hRr : ∀ {Γ : BC.ExtLftCtx} {α : Option Lifetime}, R Γ → R (Γ.restrict α))
    (hw : Write v P new out) :
    ∀ {old : Value},
      (∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, R Γ → Γ.NoForbidden old.toBC →
        BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC) →
      Read v P old →
      ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, R Γ → Γ.NoForbidden v.toBC →
        BC.ExtSubtype D Δ.toBC Γ Α .regular out.toBC v.toBC ∧ Γ.NoForbidden out.toBC := by
  induction hw with
  | base hP hout =>
    subst hP hout
    intro old hleaf hr Γ Α hΓ hnf
    have hold : old = _ := hr.det (.base rfl rfl)
    subst hold
    exact hleaf hΓ hnf
  | var hv hP hout _ _ =>
    subst hv hP hout
    intro _ _ _ Γ Α _ hnf
    exact extStep_of_eq (by simp only [Value.toBC]) hnf
  | @derefBox _ _ _ c c' _ _ hv hP hout _ ih =>
    subst hv hP hout
    intro old hleaf hr Γ Α hΓ hnf
    have hnf' : Γ.NoForbidden c.toBC := by simpa only [Value.toBC, BC.ExtLftCtx.NoForbidden,
      BC.Value.lifetimes] using hnf
    obtain ⟨hs, hnfo⟩ := ih hleaf (hr.after_child rfl) (Α := Α) hΓ hnf'
    exact ⟨.box (by simp only [Value.toBC]) (by simp only [Value.toBC]) hs, by simpa only [Value.toBC, BC.ExtLftCtx.NoForbidden,
      BC.Value.lifetimes] using hnfo⟩
  | @derefMutBorrow _ _ _ ℓ α₀ α τ_p_0 τ_p c c' _ _ hv hP hout _ ih =>
    subst hv hP hout
    intro old hleaf hr Γ Α hΓ hnf
    simp only [Value.toBC] at hnf ⊢
    have hα : Γ.NotForbidden α := notForbidden_of_noForbidden (fun a ha => by
      subst ha
      simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]) hnf
    have hp : Γ.NoForbidden τ_p := noForbidden_of_lifetimes_subset (fun γ hγ => by
      simp only [BC.Value.lifetimes, Finset.mem_union]
      exact Or.inl (Or.inr hγ)) hnf
    have hc : Γ.NoForbidden c.toBC := noForbidden_of_lifetimes_subset (fun γ hγ => by
      simp only [BC.Value.lifetimes, Finset.mem_union]
      exact Or.inr hγ) hnf
    obtain ⟨hs, hnfo⟩ := ih hleaf (hr.after_child rfl)
      (Α := BC.LftSet.filterLe Γ.ctx α Α) hΓ hc
    exact ⟨.mutBorrow rfl rfl (BC.LftLe.refl rfl) ⟨hα, hα⟩
      (.refl rfl rfl (BC.ExtLftCtx.noForbidden_seal hp)) hs, noForbidden_mutBorrow hα hp hnfo⟩
  | cyclicMutBorrow hv hP hout _ _ =>
    subst hv hP hout
    intro _ _ _ Γ Α _ hnf
    exact extStep_of_eq (by simp only [Value.toBC]) hnf
  | virtualMutLoan hv hP hout _ _ =>
    subst hv hP hout
    intro _ _ _ Γ Α _ hnf
    exact extStep_of_eq (by simp only [Value.toBC]) hnf
  | @fakeMutLoan _ _ _ c c' α _ _ hv hP hout _ ih =>
    subst hv hP hout
    intro old hleaf hr Γ Α hΓ hnf
    simp only [Value.toBC] at hnf ⊢
    have hα : Γ.NotForbidden α := notForbidden_of_noForbidden (fun a ha => by
      subst ha
      simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]) hnf
    have hc : Γ.NoForbidden c.toBC := noForbidden_of_lifetimes_subset (fun γ hγ => by
      simp only [BC.Value.lifetimes, Finset.mem_union]
      exact Or.inr hγ) hnf
    obtain ⟨hs, hnfo⟩ := ih hleaf (hr.after_child rfl) (Γ := Γ.seal) (Α := Α) (hRs hΓ)
      (BC.ExtLftCtx.noForbidden_seal hc)
    have hnfo' : Γ.NoForbidden c'.toBC :=
      BC.ExtLftCtx.noForbidden_mono (BC.ExtLftCtx.forbidden_seal Γ).ge hnfo
    refine ⟨.mutLoan rfl rfl (BC.LftLe.refl rfl) ⟨hα, hα⟩ hs, ?_⟩
    rw [BC.ExtLftCtx.noForbidden_iff] at hnfo' ⊢
    intro γ hγ
    simp only [BC.Value.lifetimes, Finset.mem_union] at hγ
    rcases hγ with hγ | hγ
    · exact hα.not_mem hγ
    · exact hnfo' γ hγ
  | bot hv hP hout _ _ =>
    subst hv hP hout
    intro _ _ _ Γ Α _ hnf
    exact extStep_of_eq (by simp only [Value.toBC]) hnf
  | @shrLoan _ _ _ c c' vis ℓ α _ _ hv hP hout _ ih =>
    subst hv hP hout
    intro old hleaf hr Γ Α hΓ hnf
    cases vis with
    | false =>
      simp only [Value.toBC] at hnf ⊢
      exact ih hleaf (hr.after_child rfl) hΓ hnf
    | true =>
      simp only [Value.toBC] at hnf ⊢
      have hα : Γ.NotForbidden α := notForbidden_of_noForbidden (fun a ha => by
        subst ha
        simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]) hnf
      have hc : Γ.NoForbidden c.toBC := noForbidden_of_lifetimes_subset (fun γ hγ => by
        simp only [BC.Value.lifetimes, Finset.mem_union]
        exact Or.inr hγ) hnf
      obtain ⟨hs, hnfo⟩ := ih hleaf (hr.after_child rfl) (Γ := Γ.restrict α)
        (Α := insert α Α) (hRr hΓ)
        (BC.ExtLftCtx.noForbidden_mono (BC.ExtLftCtx.forbidden_restrict Γ α).le hc)
      have hnfo' : Γ.NoForbidden c'.toBC :=
        BC.ExtLftCtx.noForbidden_mono (BC.ExtLftCtx.forbidden_restrict Γ α).ge hnfo
      refine ⟨.shrLoan rfl rfl (BC.LftLe.refl rfl) ⟨hα, hα⟩ hs, ?_⟩
      rw [BC.ExtLftCtx.noForbidden_iff] at hnfo' ⊢
      intro γ hγ
      simp only [BC.Value.lifetimes, Finset.mem_union] at hγ
      rcases hγ with hγ | hγ
      · exact hα.not_mem hγ
      · exact hnfo' γ hγ
  | activatedResBorrow hv hP hout _ _ =>
    subst hv hP hout
    intro _ _ _ Γ Α _ hnf
    exact extStep_of_eq (by simp only [Value.toBC]) hnf
  | @resLoan _ _ _ c c' res vis ℓ α₀ β₀ α β τ_p τ_f τs _ _ hv hP hout _ ih =>
    subst hv hP hout
    intro old hleaf hr Γ Α hΓ hnf
    cases res with
    | false =>
      cases vis with
      | false => exact extStep_of_eq (by simp only [Value.toBC]) hnf
      | true => exact extStep_of_eq (by simp only [Value.toBC]) hnf
    | true =>
      simp only [Value.toBC] at hnf ⊢
      have hα : Γ.NotForbidden α := notForbidden_of_noForbidden (fun a ha => by
        subst ha
        simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]) hnf
      have hβ : Γ.NotForbidden β := notForbidden_of_noForbidden (fun a ha => by
        subst ha
        simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]) hnf
      have hp : Γ.NoForbidden τ_p := noForbidden_of_lifetimes_subset (fun γ hγ => by
        simp only [BC.Value.lifetimes, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inl (Or.inr hγ)))) hnf
      have hc : Γ.NoForbidden c.toBC := noForbidden_of_lifetimes_subset (fun γ hγ => by
        simp only [BC.Value.lifetimes, Finset.mem_union]
        exact Or.inl (Or.inl (Or.inr hγ))) hnf
      have hf : Γ.NoForbidden (latestFuture τ_f τs) := noForbidden_of_lifetimes_subset
        (fun γ hγ => by
          simp only [BC.Value.lifetimes, Finset.mem_union]
          exact Or.inr hγ) hnf
      obtain ⟨hs, hnfo⟩ := ih hleaf (hr.after_child rfl)
        (Α := BC.LftSet.filterLe Γ.ctx α Α) hΓ hc
      exact ⟨.resLoan rfl rfl (BC.LftLe.refl rfl) (BC.LftLe.refl rfl) ⟨hα, hα, hβ, hβ⟩
        (.refl rfl rfl (BC.ExtLftCtx.noForbidden_seal hp)) hs
        (.refl rfl rfl (BC.ExtLftCtx.noForbidden_seal hf)),
        noForbidden_resLoan hα hβ hp hnfo hf⟩
  | activatedResLoan hv hP hout _ _ =>
    subst hv hP hout
    intro _ _ _ Γ Α _ hnf
    exact extStep_of_eq (by simp only [Value.toBC]) hnf
  | ghost hv hP hout _ ih =>
    subst hv hP hout
    intro old hleaf hr Γ Α hΓ hnf
    simp only [Value.toBC] at hnf ⊢
    exact ih hleaf (hr.after_child rfl) hΓ hnf
  | @cyclicResLoan _ _ _ _ _ vis _ _ _ _ _ _ _ _ hv hP hout _ _ =>
    subst hv hP hout
    intro _ _ _ Γ Α _ hnf
    cases vis with
    | false => exact extStep_of_eq (by simp only [Value.toBC]) hnf
    | true => exact extStep_of_eq (by simp only [Value.toBC]) hnf
  | @fieldTuple _ _ _ c c' vs i _ _ hv hget hP hout _ ih =>
    subst hv hP hout
    intro old hleaf hr Γ Α hΓ hnf
    simp only [Value.toBC] at hnf ⊢
    have hnfs : ∀ τ ∈ vs.map Value.toBC, Γ.NoForbidden τ := fun τ hτ =>
      noForbidden_of_mem_list hτ (by
        simpa only [BC.Value.lifetimes] using BC.ExtLftCtx.noForbidden_iff.mp hnf)
    obtain ⟨hlt, hvi⟩ := List.getElem?_eq_some_iff.mp hget
    have hc : Γ.NoForbidden c.toBC := hnfs _ (List.mem_map.mpr ⟨c, hvi ▸ List.getElem_mem _, rfl⟩)
    have hrc := hr.after_child (by simpa [Value.childAt] using hget)
    obtain ⟨hlen, hcomp, hnfo⟩ := extStep_set hget hnfs (ih hleaf hrc (Α := Α) hΓ hc)
    refine ⟨.tuple rfl rfl hlen (BC.ExtLftCtx.split_replicate (hRe hΓ) _) List.length_replicate
      (fun j hj => ?_), noForbidden_tuple hnfo⟩
    rw [List.getElem_replicate]
    exact hcomp j hj
  | @fieldAdt _ _ _ c c' T n cons αs? τs υs ηs f _ _ hv hget hP hout _ ih =>
    subst hv hP hout
    intro old hleaf hr Γ Α hΓ hnf
    cases cons with
    | false =>
      cases αs? with
      | none => exact extStep_of_eq (by simp only [Value.toBC]) hnf
      | some αs => exact extStep_of_eq (by simp only [Value.toBC]) hnf
    | true =>
      simp only [Value.toBC] at hnf ⊢
      have hnfs : ∀ τ ∈ υs.map Value.toBC, Γ.NoForbidden τ := fun τ hτ =>
        noForbidden_of_mem_list hτ (by
          have h := BC.ExtLftCtx.noForbidden_iff.mp hnf
          simpa only [BC.Value.lifetimes] using h)
      obtain ⟨hlt, hvi⟩ := List.getElem?_eq_some_iff.mp hget
      have hc : Γ.NoForbidden c.toBC :=
        hnfs _ (List.mem_map.mpr ⟨c, hvi ▸ List.getElem_mem _, rfl⟩)
      have hrc := hr.after_child (by simpa [Value.childAt] using hget)
      obtain ⟨hlen, hcomp, hnfo⟩ := extStep_set hget hnfs (ih hleaf hrc (Α := Α) hΓ hc)
      refine ⟨.cons rfl rfl rfl (fun j _ => BC.Compat.refl rfl) hlen
        (BC.ExtLftCtx.split_replicate (hRe hΓ) _) List.length_replicate (fun j hj => ?_),
        noForbidden_cons hnfo⟩
      rw [List.getElem_replicate]
      exact hcomp j hj
  | @ifThenElse _ _ _ c c' s b τ_i_0 τ _ _ hv hP hout _ ih =>
    subst hv hP hout
    intro old hleaf hr Γ Α hΓ hnf
    cases b with
    | true =>
      simp only [Value.toBC, if_true] at hnf ⊢
      have hc : Γ.NoForbidden c.toBC := noForbidden_of_lifetimes_subset (fun γ hγ => by
        simp only [BC.Value.lifetimes, Finset.mem_union]
        exact Or.inl hγ) hnf
      have hτ : Γ.NoForbidden τ := noForbidden_of_lifetimes_subset (fun γ hγ => by
        simp only [BC.Value.lifetimes, Finset.mem_union]
        exact Or.inr hγ) hnf
      obtain ⟨hs, hnfo⟩ := ih hleaf (hr.after_child rfl) (Α := Α) hΓ hc
      exact ⟨.ifThenElse rfl rfl hs (.refl rfl rfl hτ), noForbidden_ifThenElse hnfo hτ⟩
    | false =>
      simp only [Value.toBC, Bool.false_eq_true, if_false] at hnf ⊢
      have hc : Γ.NoForbidden c.toBC := noForbidden_of_lifetimes_subset (fun γ hγ => by
        simp only [BC.Value.lifetimes, Finset.mem_union]
        exact Or.inr hγ) hnf
      have hτ : Γ.NoForbidden τ := noForbidden_of_lifetimes_subset (fun γ hγ => by
        simp only [BC.Value.lifetimes, Finset.mem_union]
        exact Or.inl hγ) hnf
      obtain ⟨hs, hnfo⟩ := ih hleaf (hr.after_child rfl) (Α := Α) hΓ hc
      exact ⟨.ifThenElse rfl rfl (.refl rfl rfl hτ) hs, noForbidden_ifThenElse hτ hnfo⟩

/-! ### Forgettability along a write whose image goes down -/

/-- **The extended step along a write path** (L1): a step `toBC(new) ≤ toBC(old)` binding
    nothing at the leaf, in every context binding nothing in which `toBC(old)` avoids the
    forbidden lifetimes, lifts to the written value. -/
theorem Write.extSubtype_back {D : BC.DeclCtx} {Δ : TyVarCtx} {v new out : Value}
    {P : PathElems} (hw : Write v P new out) :
    ∀ {old : Value},
      (∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, Γ.exists = ∅ → Γ.NoForbidden old.toBC →
        BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC) →
      Read v P old →
      ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, Γ.exists = ∅ → Γ.NoForbidden v.toBC →
        BC.ExtSubtype D Δ.toBC Γ Α .regular out.toBC v.toBC ∧ Γ.NoForbidden out.toBC :=
  Write.extSubtype_back_in (R := fun Γ => Γ.exists = ∅) id (fun _ => rfl)
    (fun hΓ => by simp [BC.ExtLftCtx.restrict, hΓ]) hw

/-- No forbidden lifetime in a context binding nothing whose consumed lifetimes lie in `K`, for
    an image avoiding `K`. -/
private theorem noForbidden_of_avoid {Γ : BC.ExtLftCtx} {K : Finset Lifetime} {τ : BC.Value}
    (hΓ : Γ.exists = ∅) (hK : Γ.consumed ⊆ K) (hτ : τ.lifetimes ∩ K = ∅) : Γ.NoForbidden τ := by
  rw [BC.ExtLftCtx.noForbidden_iff]
  intro γ hγ hf
  simp only [BC.ExtLftCtx.forbidden, hΓ, Finset.empty_union] at hf
  have hm : γ ∈ τ.lifetimes ∩ K := Finset.mem_inter.mpr ⟨hγ, hK hf⟩
  rw [hτ] at hm
  exact Finset.notMem_empty _ hm

/-- A step binding nothing, built along the write path in `kill(Γ, β)`, prepended to the chain
    of Forgettable-MutableBorrow / -ReservedLoan. -/
private theorem prepend_step {D : BC.DeclCtx} {Δ : TyVarCtx} {old new c c' : Value}
    {Q : PathElems} (hw : Write c Q new c')
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, Γ.exists = ∅ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    (hr : Read c Q old) {Γ : BC.ExtLftCtx} {K : Finset Lifetime} (hΓ : Γ.exists = ∅)
    (hΓK : Γ.consumed ⊆ K) (hcnf : c.toBC.lifetimes ∩ K = ∅) {β : Option Lifetime}
    {Y₁ : LftMultiset} {τ : BC.Value}
    (hch : Chain D Δ (Γ.kill β) Y₁ ∅ .regular c.toBC τ) :
    Chain D Δ (Γ.kill β) Y₁ ∅ .regular c'.toBC τ := by
  have hk : (Γ.kill β).exists = ∅ := by simp [BC.ExtLftCtx.kill, hΓ]
  obtain ⟨hstep, -⟩ := Write.extSubtype_back hw hleafStep hr (Α := ∅) hk
    (noForbidden_of_avoid hk hΓK hcnf)
  exact (Chain.of_ext (Y := ((0 : Multiset Lifetime) : LftMultiset)) hstep).append hch
    (fun γ => by simp only [LftMultiset.count_ofMultiset, Multiset.count_zero, zero_add, le_refl])

/-- The premise `no_forbidden(kill(Γ, β^?), toBC(c'))` of Forgettable-MutableBorrow /
    -ReservedLoan after a write binding nothing (`Write.extSubtype_back`). -/
private theorem write_noForbidden {D : BC.DeclCtx} {Δ : TyVarCtx} {old new c c' : Value}
    {Q : PathElems} (hw : Write c Q new c')
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, Γ.exists = ∅ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    (hr : Read c Q old) {Γ : BC.ExtLftCtx} {K : Finset Lifetime} (hΓ : Γ.exists = ∅)
    (hΓK : Γ.consumed ⊆ K) (hcnf : c.toBC.lifetimes ∩ K = ∅) (β : Option Lifetime) :
    (Γ.kill β).NoForbidden c'.toBC := by
  have hk : (Γ.kill β).exists = ∅ := by simp [BC.ExtLftCtx.kill, hΓ]
  exact (Write.extSubtype_back hw hleafStep hr (Α := ∅) hk (noForbidden_of_avoid hk hΓK hcnf)).2

/-- Lean-only: a context reached by the growth write-backs from a root lifetime context `Γ₀`:
    it binds nothing, weakens `Γ₀` (Forgettable-MutableBorrow / -ReservedLoan kill, the fields
    of a folded ADT extend it) and consumes only lifetimes of `K` (the siblings' binding
    budgets). The leaf hypotheses of the growth write-backs are needed only in these contexts,
    where a BC-origin step provides them (`BCOriginStep.leafStep`). Proof-only. -/
def LeafCtx (Γ₀ : BC.LftCtx) (K : Finset Lifetime) (Γ : BC.ExtLftCtx) : Prop :=
  Γ.exists = ∅ ∧ BC.Ctx.Le Γ₀ Γ.ctx ∧ Γ.consumed ⊆ K

namespace LeafCtx

variable {Γ₀ : BC.LftCtx} {K : Finset Lifetime} {Γ : BC.ExtLftCtx}

theorem sealCtx (h : LeafCtx Γ₀ K Γ) : LeafCtx Γ₀ K Γ.seal := by
  obtain ⟨he, hle, hK⟩ := h
  refine ⟨rfl, hle, ?_⟩
  simp only [BC.ExtLftCtx.seal, BC.ExtLftCtx.forbidden, he, Finset.empty_union]
  exact hK

theorem restrictCtx (h : LeafCtx Γ₀ K Γ) (α : Option Lifetime) : LeafCtx Γ₀ K (Γ.restrict α) := by
  obtain ⟨he, hle, hK⟩ := h
  refine ⟨by simp [BC.ExtLftCtx.restrict, he], hle, ?_⟩
  simp only [BC.ExtLftCtx.restrict, he, Finset.filter_empty, Finset.union_empty]
  exact hK

theorem killCtx (h : LeafCtx Γ₀ K Γ) (β : Option Lifetime) : LeafCtx Γ₀ K (Γ.kill β) := by
  obtain ⟨he, hle, hK⟩ := h
  exact ⟨by simp [BC.ExtLftCtx.kill, he], hle.trans (BC.Ctx.Le.kill_self _ β), hK⟩

end LeafCtx

/-- `prepend_step` with the leaf step needed only in the contexts reached (`LeafCtx`). -/
private theorem prepend_step_in {D : BC.DeclCtx} {Δ : TyVarCtx} {old new c c' : Value}
    {Q : PathElems} {Γ₀ : BC.LftCtx} {K : Finset Lifetime} (hw : Write c Q new c')
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, LeafCtx Γ₀ K Γ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    (hr : Read c Q old) {Γ : BC.ExtLftCtx} (hΓ : LeafCtx Γ₀ K Γ)
    (hcnf : c.toBC.lifetimes ∩ K = ∅) {β : Option Lifetime}
    {Y₁ : LftMultiset} {τ : BC.Value}
    (hch : Chain D Δ (Γ.kill β) Y₁ ∅ .regular c.toBC τ) :
    Chain D Δ (Γ.kill β) Y₁ ∅ .regular c'.toBC τ := by
  have hk := LeafCtx.killCtx hΓ β
  obtain ⟨hstep, -⟩ := Write.extSubtype_back_in (R := LeafCtx Γ₀ K) (fun h => h.1)
    (fun h => LeafCtx.sealCtx h) (fun h => LeafCtx.restrictCtx h _) hw hleafStep hr (Α := ∅) hk
    (noForbidden_of_avoid hk.1 hk.2.2 hcnf)
  exact (Chain.of_ext (Y := ((0 : Multiset Lifetime) : LftMultiset)) hstep).append hch
    (fun γ => by simp only [LftMultiset.count_ofMultiset, Multiset.count_zero, zero_add, le_refl])

/-- `write_noForbidden` with the leaf step needed only in the contexts reached (`LeafCtx`). -/
private theorem write_noForbidden_in {D : BC.DeclCtx} {Δ : TyVarCtx} {old new c c' : Value}
    {Q : PathElems} {Γ₀ : BC.LftCtx} {K : Finset Lifetime} (hw : Write c Q new c')
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, LeafCtx Γ₀ K Γ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    (hr : Read c Q old) {Γ : BC.ExtLftCtx} (hΓ : LeafCtx Γ₀ K Γ)
    (hcnf : c.toBC.lifetimes ∩ K = ∅) (β : Option Lifetime) :
    (Γ.kill β).NoForbidden c'.toBC := by
  have hk := LeafCtx.killCtx hΓ β
  exact (Write.extSubtype_back_in (R := LeafCtx Γ₀ K) (fun h => h.1)
    (fun h => LeafCtx.sealCtx h) (fun h => LeafCtx.restrictCtx h _) hw hleafStep hr (Α := ∅) hk
    (noForbidden_of_avoid hk.1 hk.2.2 hcnf)).2

/-- The support of a sum of budgets bounded by `K`. -/
theorem toFinset_add_subset {m m' : Multiset Lifetime} {K : Finset Lifetime}
    (hm : m.toFinset ⊆ K) (hm' : m'.toFinset ⊆ K) : (m + m').toFinset ⊆ K := by
  rw [Multiset.toFinset_add]
  exact Finset.union_subset hm hm'

/-- The hypotheses of `ForgettableU.write_back` at the child on the path. -/
private theorem write_back_child {v c : Value} {e : PathElem} {Pi : PathElems}
    {K : Finset Lifetime} (hch : v.childAt e = some c)
    (hpath : ∀ {Q : PathElems} {c : Value} {R : PathElems}, Read v Q c → Q ++ R = e :: Pi →
      Q ≠ [] → c.toBC.lifetimes ∩ K = ∅)
    (hvK : v.hiddenOf.toFinset ⊆ K) :
    (∀ {Q : PathElems} {c' : Value} {R : PathElems}, Read c Q c' → Q ++ R = Pi → Q ≠ [] →
      c'.toBC.lifetimes ∩ K = ∅) ∧ c.hiddenOf.toFinset ⊆ K ∧ c.toBC.lifetimes ∩ K = ∅ := by
  refine ⟨fun hrd hQR _ => hpath (Read.cons_iff.mpr ⟨_, hch, hrd⟩) (by rw [← hQR]; rfl)
    (List.cons_ne_nil _ _), fun x hx => hvK (Multiset.mem_toFinset.mpr
      (Value.mem_hiddenOf_of_childAt hch (Multiset.mem_toFinset.mp hx))), ?_⟩
  exact hpath (Q := [e]) (R := Pi) (Read.cons_iff.mpr ⟨_, hch, .base rfl rfl⟩) rfl
    (List.cons_ne_nil _ _)

/-- **LLBCα forgettability along a write whose image goes down** (the counterpart of
    `ForgettableU.write_congr`): the leaf by `hleafForget`; the chains of
    Forgettable-MutableBorrow / -ReservedLoan (in `kill(Γ, β)`) get the step
    `toBC(c') ≤ toBC(c)` of the child prepended (`Write.extSubtype_back`, binding nothing);
    the hidden lifetimes, hence the budgets, are unchanged. The images of the nodes strictly
    below the root on the path avoid a set `K` bounding the consumed lifetimes of every
    context the derivation reaches (the consumed lifetimes, the budget and the hidden
    lifetimes of the root lie in `K`): below the nodes whose image ignores the child (cyclic,
    virtual, activated, `res = false` reserved, folded ADT nodes) the image of the root says
    nothing about them. -/
theorem ForgettableU.write_back {D : BC.DeclCtx} {Δ : TyVarCtx} {old new : Value}
    (hadt : new.hiddenAdt = old.hiddenAdt) (hret : new.retained = old.retained)
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, Γ.exists = ∅ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    (hleafForget : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, Γ.exists = ∅ → Γ.NoForbidden old.toBC →
      ForgettableU D Δ Γ μ Α Y U inside old → ForgettableU D Δ Γ μ Α Y U inside new)
    {v out : Value} {P : PathElems} (hw : Write v P new out) (hr : Read v P old)
    (K : Finset Lifetime)
    (hpath : ∀ {Q : PathElems} {c : Value} {R : PathElems}, Read v Q c → Q ++ R = P → Q ≠ [] →
      c.toBC.lifetimes ∩ K = ∅)
    (hvK : v.hiddenOf.toFinset ⊆ K)
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime}
    {inside : Bool} (hΓ : Γ.exists = ∅) (hΓK : Γ.consumed ⊆ K) (hYK : Y.toFinset ⊆ K)
    (hUK : U.toFinset ⊆ K) (hnf : Γ.NoForbidden v.toBC)
    (h : ForgettableU D Δ Γ μ Α Y U inside v) : ForgettableU D Δ Γ μ Α Y U inside out := by
  induction hw generalizing Γ μ Α Y U inside with
  | base hP hout =>
    subst hP hout
    have hold : old = _ := hr.det (.base rfl rfl)
    subst hold
    exact hleafForget hΓ hnf h
  | var hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | var he htv =>
      cases he
      exact .var rfl htv
    | _ => simp only [reduceCtorEq] at *
  | derefBox hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    cases h with
    | box he hin =>
      cases he
      exact .box rfl (ih hadt hret hleafStep hleafForget (hr.after_child rfl) hpc hcK hΓ hΓK hYK hUK
        (noForbidden_of_avoid hΓ hΓK hcnf) hin)
    | _ => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    have hrc := hr.after_child rfl
    cases h with
    | mutBorrow he hY hcs hch _ hin =>
      cases he
      refine .mutBorrow rfl hY hcs (prepend_step hinner hleafStep hrc hΓ hΓK hcnf hch)
        (write_noForbidden hinner hleafStep hrc hΓ hΓK hcnf _)
        (ih hadt hret hleafStep hleafForget hrc hpc hcK hΓ hΓK hYK hUK (noForbidden_of_avoid hΓ hΓK hcnf) hin)
    | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    cases h with
    | cyclicMutBorrow he hY hcs hch hin =>
      cases he
      have hrc := hr.after_child rfl
      refine .cyclicMutBorrow rfl hY hcs hch ?_
      rw [hinner.hiddenOf_congr hrc hadt hret]
      exact ih hadt hret hleafStep hleafForget hrc hpc hcK hΓ hΓK (toFinset_add_subset hcK hYK)
        (toFinset_add_subset hcK hUK) (noForbidden_of_avoid hΓ hΓK hcnf) hin
    | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    cases h with
    | virtualMutLoan he hbc' hin =>
      cases he
      exact .virtualMutLoan rfl hbc' (ih hadt hret hleafStep hleafForget (hr.after_child rfl) hpc hcK hΓ hΓK hYK hUK
        (noForbidden_of_avoid hΓ hΓK hcnf) hin)
    | _ => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    cases h with
    | fakeMutLoan he hdead hin =>
      cases he
      exact .fakeMutLoan rfl hdead (ih hadt hret hleafStep hleafForget (hr.after_child rfl) hpc hcK hΓ hΓK hYK hUK
        (noForbidden_of_avoid hΓ hΓK hcnf) hin)
    | _ => simp only [reduceCtorEq] at *
  | bot hv hP hout hinner ih =>
    subst hv hP hout
    exact .bot rfl
  | shrLoan hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    cases h with
    | shrLoan he hvis hin =>
      cases he
      exact .shrLoan rfl hvis (ih hadt hret hleafStep hleafForget (hr.after_child rfl) hpc hcK hΓ hΓK hYK hUK
        (noForbidden_of_avoid hΓ hΓK hcnf) hin)
    | _ => simp only [reduceCtorEq] at *
  | activatedResBorrow hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    cases h with
    | activatedResBorrow he hbc' hin =>
      cases he
      exact .activatedResBorrow rfl hbc' (ih hadt hret hleafStep hleafForget (hr.after_child rfl) hpc hcK hΓ hΓK hYK hUK
        (noForbidden_of_avoid hΓ hΓK hcnf) hin)
    | _ => simp only [reduceCtorEq] at *
  | resLoan hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    have hrc := hr.after_child rfl
    cases h with
    | resLoan he hY hcs hch _ hin hbc' =>
      cases he
      exact .resLoan rfl hY hcs (prepend_step hinner hleafStep hrc hΓ hΓK hcnf hch)
        (write_noForbidden hinner hleafStep hrc hΓ hΓK hcnf _)
        (ih hadt hret hleafStep hleafForget hrc hpc hcK hΓ hΓK hYK hUK (noForbidden_of_avoid hΓ hΓK hcnf) hin) hbc'
    | _ => simp only [reduceCtorEq] at *
  | activatedResLoan hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    cases h with
    | activatedResLoan he hnfα hloan hin =>
      cases he
      exact .activatedResLoan rfl hnfα hloan (ih hadt hret hleafStep hleafForget (hr.after_child rfl) hpc hcK hΓ hΓK hYK hUK
        (noForbidden_of_avoid hΓ hΓK hcnf) hin)
    | _ => simp only [reduceCtorEq] at *
  | ghost hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    cases h with
    | ghost he hin =>
      cases he
      exact .ghost rfl (ih hadt hret hleafStep hleafForget (hr.after_child rfl) hpc hcK hΓ hΓK hYK hUK
        (noForbidden_of_avoid hΓ hΓK hcnf) hin)
    | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | cyclicResLoan he hbc' =>
      cases he
      exact .cyclicResLoan rfl hbc'
    | _ => simp only [reduceCtorEq] at *
  | ifThenElse hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    cases h with
    | ifThenElse he hin hτ =>
      cases he
      exact .ifThenElse rfl (ih hadt hret hleafStep hleafForget (hr.after_child rfl) hpc hcK hΓ hΓK hYK hUK
        (noForbidden_of_avoid hΓ hΓK hcnf) hin) hτ
    | _ => simp only [reduceCtorEq] at *
  | @fieldTuple _ _ _ c c' vs i _ _ hv hget hP hout hinner ih =>
    subst hv hP hout
    have hch : (Value.tuple vs).childAt (.field i) = some c := hget
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child hch hpath hvK
    have hrc := hr.after_child hch
    have hhid := hinner.hiddenOf_congr hrc hadt hret
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
    cases h with
    | @tuple _ _ _ _ _ _ _ _ Ys Us he hlenY hsumY hfund hlenU hsumU hUs hall =>
      cases he
      refine .tuple rfl (by simpa using hlenY) hsumY (fun j hj hj' => ?_) (by simpa using hlenU)
        hsumU hUs (fun j hj hj' hj'' => ?_)
      · by_cases hji : j = i
        · subst j
          simp only [List.getElem_set_self]
          rw [hhid, ← hvi]
          exact hfund i hi hj'
        · simp only [List.getElem_set_ne (fun h => hji h.symm)]
          exact hfund j (by simpa using hj) hj'
      · by_cases hji : j = i
        · subst j
          simp only [List.getElem_set_self]
          have hc := hall i hi hj' hj''
          rw [hvi] at hc
          have hΓK' : Γ.consumed ⊆ K := hΓK
          have hYK' : Ys[i].toFinset ⊆ K :=
            subset_of_le_budget ((lftBudgetSum_ge hj').trans hsumY) hYK
          have hUK' : Us[i].toFinset ⊆ K :=
            subset_of_le_budget ((lftBudgetSum_ge hj'').trans hsumU) hUK
          exact ih hadt hret hleafStep hleafForget hrc hpc hcK hΓ hΓK' hYK' hUK'
            (noForbidden_of_avoid hΓ hΓK' hcnf) hc
        · simp only [List.getElem_set_ne (fun h => hji h.symm)]
          exact hall j (by simpa using hj) hj' hj''
    | _ => simp only [reduceCtorEq] at *
  | @fieldAdt _ _ _ c c' T n cons αs τs vs ηs i _ _ hv hget hP hout hinner ih =>
    subst hv hP hout
    have hch : (Value.adt T n cons αs τs vs ηs).childAt (.field i) = some c := hget
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child hch hpath hvK
    have hrc := hr.after_child hch
    have hhid := hinner.hiddenOf_congr hrc hadt hret
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
    cases h with
    | @adt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Γ' Ys Us he hd hcons hlenτ hn hlenvs hfold hnil hγ hγcs
        hΓ' hlenY
        hlenU hconsY hnconsY hUs hall =>
      cases he
      have hYsK : ∀ j (hj : j < Ys.length), Ys[j].toFinset ⊆ K := by
        intro j hj
        cases cons with
        | true =>
          intro γ hγ
          exact hYK (Multiset.mem_toFinset.mpr (Multiset.mem_of_le (hconsY rfl).1
            (Multiset.mem_of_le (lftBudgetSum_ge hj) (Multiset.mem_toFinset.mp hγ))))
        | false =>
          have hjv : j < vs.length := hlenY ▸ hj
          rw [hnconsY rfl j hjv hj]
          intro γ hγ
          exact hvK (Multiset.mem_toFinset.mpr (Value.mem_hiddenOf_of_childAt
            (e := .field j) (c := vs[j]) (by simp [Value.childAt, hjv])
            (Multiset.mem_toFinset.mp hγ)))
      have hUsK : ∀ j (hj : j < Us.length), Us[j].toFinset ⊆ K := fun j hj =>
        subset_of_le_budget (hUs j hj (hlenY ▸ hlenU ▸ hj)) (hYsK j (hlenY ▸ hlenU ▸ hj))
      have hΓ'e : Γ'.exists = ∅ := by
        subst hΓ'
        simp [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, hΓ]
      have hΓ'c : Γ'.consumed = Γ.consumed := by
        subst hΓ'
        simp [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend]
      refine .adt rfl hd hcons hlenτ hn (by simpa using hlenvs) hfold hnil hγ hγcs hΓ'
        (by simpa using hlenY) (by simpa using hlenU)
        (fun hc => ⟨(hconsY hc).1, (hconsY hc).2.1, fun j hj hj' => ?_⟩)
        (fun hc j hj hj' => ?_) hUs (fun j hj hj' hj'' => ?_)
      · by_cases hji : j = i
        · subst j
          simp only [List.getElem_set_self]
          rw [hhid, ← hvi]
          exact (hconsY hc).2.2 i hi hj'
        · simp only [List.getElem_set_ne (fun h => hji h.symm)]
          exact (hconsY hc).2.2 j (by simpa using hj) hj'
      · rw [hnconsY hc j (by simpa using hj) hj']
        by_cases hji : j = i
        · subst j
          simp only [List.getElem_set_self]
          rw [hhid, hvi]
        · simp only [List.getElem_set_ne (fun h => hji h.symm)]
      · by_cases hji : j = i
        · subst j
          simp only [List.getElem_set_self]
          have hc := hall i hi hj' hj''
          rw [hvi] at hc
          have hΓK' : (Γ'.withConsumed (if cons then Γ'.consumed else ∅)).consumed ⊆ K := by
            simp only [BC.ExtLftCtx.withConsumed]
            split
            case isTrue => exact hΓ'c ▸ hΓK
            case isFalse => exact Finset.empty_subset _
          exact ih hadt hret hleafStep hleafForget hrc hpc hcK hΓ'e hΓK' (hYsK i hj')
            (hUsK i hj'') (noForbidden_of_avoid hΓ'e hΓK' hcnf) hc
        · simp only [List.getElem_set_ne (fun h => hji h.symm)]
          exact hall j (by simpa using hj) hj' hj''
    | _ => simp only [reduceCtorEq] at *

/-- `prepend_step` from the premise `no_forbidden(kill(Γ, β^?), toBC(v_c))` of
    Forgettable-MutableBorrow / -ReservedLoan instead of an avoidance hypothesis. -/
private theorem prepend_step_nf {D : BC.DeclCtx} {Δ : TyVarCtx} {old new c c' : Value}
    {Q : PathElems} (hw : Write c Q new c')
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, Γ.exists = ∅ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    (hr : Read c Q old) {Γ : BC.ExtLftCtx} (hΓ : Γ.exists = ∅) {β : Option Lifetime}
    (hcnf : (Γ.kill β).NoForbidden c.toBC) {Y₁ : LftMultiset} {τ : BC.Value}
    (hch : Chain D Δ (Γ.kill β) Y₁ ∅ .regular c.toBC τ) :
    Chain D Δ (Γ.kill β) Y₁ ∅ .regular c'.toBC τ ∧ (Γ.kill β).NoForbidden c'.toBC := by
  have hk : (Γ.kill β).exists = ∅ := by simp [BC.ExtLftCtx.kill, hΓ]
  obtain ⟨hstep, hnf'⟩ := Write.extSubtype_back hw hleafStep hr (Α := ∅) hk hcnf
  exact ⟨(Chain.of_ext (Y := ((0 : Multiset Lifetime) : LftMultiset)) hstep).append hch
    (fun γ => by simp only [LftMultiset.count_ofMultiset, Multiset.count_zero, zero_add, le_refl]),
    hnf'⟩

/-- **LLBCα forgettability along a write whose image goes down, without path avoidance**
    (`ForgettableU.write_back` after the rule change (a′)): the chains of
    Forgettable-MutableBorrow / -ReservedLoan get the step of the child prepended in
    `kill(Γ, β^?)`, where the child's image avoids the forbidden lifetimes by the premise
    `no_forbidden(kill(Γ, β^?), toBC(v_c))`; no other node reads the image of the child. The leaf
    transport `hleafForget` is asked in every context binding nothing, without an avoidance
    hypothesis (the leaf's own derivation provides what it needs, e.g. the first step of its
    `chain_forget`). -/
theorem ForgettableU.write_back_nf {D : BC.DeclCtx} {Δ : TyVarCtx} {old new : Value}
    (hadt : new.hiddenAdt = old.hiddenAdt) (hret : new.retained = old.retained)
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, Γ.exists = ∅ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    (hleafForget : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, Γ.exists = ∅ →
      ForgettableU D Δ Γ μ Α Y U inside old → ForgettableU D Δ Γ μ Α Y U inside new)
    {v out : Value} {P : PathElems} (hw : Write v P new out) (hr : Read v P old)
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime}
    {inside : Bool} (hΓ : Γ.exists = ∅)
    (h : ForgettableU D Δ Γ μ Α Y U inside v) : ForgettableU D Δ Γ μ Α Y U inside out := by
  induction hw generalizing Γ μ Α Y U inside with
  | base hP hout =>
    subst hP hout
    have hold : old = _ := hr.det (.base rfl rfl)
    subst hold
    exact hleafForget hΓ h
  | var hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | var he htv =>
      cases he
      exact .var rfl htv
    | _ => simp only [reduceCtorEq] at *
  | derefBox hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | box he hin =>
      cases he
      exact .box rfl (ih hadt hret hleafStep hleafForget (hr.after_child rfl) hΓ hin)
    | _ => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hP hout hinner ih =>
    subst hv hP hout
    have hrc := hr.after_child rfl
    cases h with
    | mutBorrow he hY hcs hch hnfc hin =>
      cases he
      obtain ⟨hch', hnfc'⟩ := prepend_step_nf hinner hleafStep hrc hΓ hnfc hch
      exact .mutBorrow rfl hY hcs hch' hnfc'
        (ih hadt hret hleafStep hleafForget hrc hΓ hin)
    | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | cyclicMutBorrow he hY hcs hch hin =>
      cases he
      have hrc := hr.after_child rfl
      refine .cyclicMutBorrow rfl hY hcs hch ?_
      rw [hinner.hiddenOf_congr hrc hadt hret]
      exact ih hadt hret hleafStep hleafForget hrc hΓ hin
    | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | virtualMutLoan he hbc' hin =>
      cases he
      exact .virtualMutLoan rfl hbc'
        (ih hadt hret hleafStep hleafForget (hr.after_child rfl) hΓ hin)
    | _ => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | fakeMutLoan he hdead hin =>
      cases he
      exact .fakeMutLoan rfl hdead
        (ih hadt hret hleafStep hleafForget (hr.after_child rfl) hΓ hin)
    | _ => simp only [reduceCtorEq] at *
  | bot hv hP hout hinner ih =>
    subst hv hP hout
    exact .bot rfl
  | shrLoan hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | shrLoan he hvis hin =>
      cases he
      exact .shrLoan rfl hvis (ih hadt hret hleafStep hleafForget (hr.after_child rfl) hΓ hin)
    | _ => simp only [reduceCtorEq] at *
  | activatedResBorrow hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | activatedResBorrow he hbc' hin =>
      cases he
      exact .activatedResBorrow rfl hbc'
        (ih hadt hret hleafStep hleafForget (hr.after_child rfl) hΓ hin)
    | _ => simp only [reduceCtorEq] at *
  | resLoan hv hP hout hinner ih =>
    subst hv hP hout
    have hrc := hr.after_child rfl
    cases h with
    | resLoan he hY hcs hch hnfc hin hbc' =>
      cases he
      obtain ⟨hch', hnfc'⟩ := prepend_step_nf hinner hleafStep hrc hΓ hnfc hch
      exact .resLoan rfl hY hcs hch' hnfc'
        (ih hadt hret hleafStep hleafForget hrc hΓ hin) hbc'
    | _ => simp only [reduceCtorEq] at *
  | activatedResLoan hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | activatedResLoan he hnfα hloan hin =>
      cases he
      exact .activatedResLoan rfl hnfα hloan
        (ih hadt hret hleafStep hleafForget (hr.after_child rfl) hΓ hin)
    | _ => simp only [reduceCtorEq] at *
  | ghost hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | ghost he hin =>
      cases he
      exact .ghost rfl (ih hadt hret hleafStep hleafForget (hr.after_child rfl) hΓ hin)
    | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | cyclicResLoan he hbc' =>
      cases he
      exact .cyclicResLoan rfl hbc'
    | _ => simp only [reduceCtorEq] at *
  | ifThenElse hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | ifThenElse he hin hτ =>
      cases he
      exact .ifThenElse rfl (ih hadt hret hleafStep hleafForget (hr.after_child rfl) hΓ hin) hτ
    | _ => simp only [reduceCtorEq] at *
  | @fieldTuple _ _ _ c c' vs i _ _ hv hget hP hout hinner ih =>
    subst hv hP hout
    have hch : (Value.tuple vs).childAt (.field i) = some c := hget
    have hrc := hr.after_child hch
    have hhid := hinner.hiddenOf_congr hrc hadt hret
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
    cases h with
    | @tuple _ _ _ _ _ _ _ _ Ys Us he hlenY hsumY hfund hlenU hsumU hUs hall =>
      cases he
      refine .tuple rfl (by simpa using hlenY) hsumY (fun j hj hj' => ?_) (by simpa using hlenU)
        hsumU hUs (fun j hj hj' hj'' => ?_)
      · by_cases hji : j = i
        · subst j
          simp only [List.getElem_set_self]
          rw [hhid, ← hvi]
          exact hfund i hi hj'
        · simp only [List.getElem_set_ne (fun h => hji h.symm)]
          exact hfund j (by simpa using hj) hj'
      · by_cases hji : j = i
        · subst j
          simp only [List.getElem_set_self]
          have hc := hall i hi hj' hj''
          rw [hvi] at hc
          exact ih hadt hret hleafStep hleafForget hrc hΓ hc
        · simp only [List.getElem_set_ne (fun h => hji h.symm)]
          exact hall j (by simpa using hj) hj' hj''
    | _ => simp only [reduceCtorEq] at *
  | @fieldAdt _ _ _ c c' T n cons αs τs vs ηs i _ _ hv hget hP hout hinner ih =>
    subst hv hP hout
    have hch : (Value.adt T n cons αs τs vs ηs).childAt (.field i) = some c := hget
    have hrc := hr.after_child hch
    have hhid := hinner.hiddenOf_congr hrc hadt hret
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
    cases h with
    | @adt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Γ' Ys Us he hd hcons hlenτ hn hlenvs hfold hnil hγ hγcs
        hΓ' hlenY
        hlenU hconsY hnconsY hUs hall =>
      cases he
      have hΓ'e : Γ'.exists = ∅ := by
        subst hΓ'
        simp [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, hΓ]
      refine .adt rfl hd hcons hlenτ hn (by simpa using hlenvs) hfold hnil hγ hγcs hΓ'
        (by simpa using hlenY) (by simpa using hlenU)
        (fun hc => ⟨(hconsY hc).1, (hconsY hc).2.1, fun j hj hj' => ?_⟩)
        (fun hc j hj hj' => ?_) hUs (fun j hj hj' hj'' => ?_)
      · by_cases hji : j = i
        · subst j
          simp only [List.getElem_set_self]
          rw [hhid, ← hvi]
          exact (hconsY hc).2.2 i hi hj'
        · simp only [List.getElem_set_ne (fun h => hji h.symm)]
          exact (hconsY hc).2.2 j (by simpa using hj) hj'
      · rw [hnconsY hc j (by simpa using hj) hj']
        by_cases hji : j = i
        · subst j
          simp only [List.getElem_set_self]
          rw [hhid, hvi]
        · simp only [List.getElem_set_ne (fun h => hji h.symm)]
      · by_cases hji : j = i
        · subst j
          simp only [List.getElem_set_self]
          have hc := hall i hi hj' hj''
          rw [hvi] at hc
          exact ih hadt hret hleafStep hleafForget hrc (by simpa [BC.ExtLftCtx.withConsumed] using hΓ'e) hc
        · simp only [List.getElem_set_ne (fun h => hji h.symm)]
          exact hall j (by simpa using hj) hj' hj''
    | _ => simp only [reduceCtorEq] at *

/-! ### Re-typing the nodes typed by HasType-Bot, the leaf, and the assembled write-back -/

/-- **A node typed by HasType-Bot above (or at) a write whose image goes down** is re-typed by
    HasType-Bot: the image steps down by `Write.extSubtype_back` (which also gives
    `no_forbidden` of the new image), and this step, binding nothing, is prepended to the
    chain of HasType-Bot; the chain end `τ'` and its forgettability are kept. The
    compatibility `toBC(u') ~ τ_b` follows from the step, `u` being well-formed. The LLBCα
    forgettability is written back by `ForgettableU.write_back`, given a set `K` holding the
    consumed lifetimes, the budget and the hidden lifetimes of `u`, which the images of the
    nodes strictly below `u` on the path avoid. -/
theorem HasTypeY.bot_write_back {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {old new : Value}
    (hadt : new.hiddenAdt = old.hiddenAdt) (hret : new.retained = old.retained)
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, Γ.exists = ∅ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    (hleafForget : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, Γ.exists = ∅ → Γ.NoForbidden old.toBC →
      ForgettableU D Δ Γ μ Α Y U inside old → ForgettableU D Δ Γ μ Α Y U inside new)
    {u u' : Value} {Q : PathElems} (hwf : u.WeakWellFormed D Δ) (hr : Read u Q old)
    (hw : Write u Q new u') {K : Finset Lifetime}
    (hpath : ∀ {Q' : PathElems} {c : Value} {R : PathElems}, Read u Q' c → Q' ++ R = Q →
      Q' ≠ [] → c.toBC.lifetimes ∩ K = ∅)
    (huK : u.hiddenOf.toFinset ⊆ K)
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U Y₁ : Multiset Lifetime} {τ_b τ' : BC.Value}
    {X : Finset Lifetime} (hΓ : Γ.exists = ∅) (_hΓK : Γ.consumed ⊆ K) (hY : Y₁ + X.val ≤ U)
    (hYh : Y₁ + X.val ≤ u.hiddenOf) (hc : (Y₁ + X.val).toFinset ∩ Γ.consumed = ∅)
    (hch : Chain D Δ Γ Y₁ Α .regular u.toBC τ')
    (hxf : BC.ExtForgettable D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) none Α false τ')
    (hcompat : BC.Compat D τ' τ_b)
    (hf : Forgettable₀ D Δ (.ext Γ.ctx) Α false u) (hct : CompatType D u τ_b)
    (hnf : Γ.NoForbidden u.toBC) :
    HasTypeY D Δ Γ Α Y U u' (.bot τ_b) := by
  obtain ⟨hstep, hnf'⟩ := Write.extSubtype_back hw hleafStep hr (Α := Α) hΓ hnf
  have hch' : Chain D Δ Γ Y₁ Α .regular u'.toBC τ' :=
    (Chain.of_ext (Y := ((0 : Multiset Lifetime) : LftMultiset)) hstep).append hch
      (fun γ => by simp only [LftMultiset.count_ofMultiset, Multiset.count_zero, zero_add, le_refl])
  have hhid : u'.hiddenOf = u.hiddenOf := hw.hiddenOf_congr hr hadt hret
  have hf' : ForgettableU D Δ (.ext Γ.ctx) none Α u.hiddenOf u.hiddenOf false u' :=
    ForgettableU.write_back hadt hret hleafStep hleafForget hw hr K hpath huK rfl
      (by simp [BC.ExtLftCtx.ext]) huK huK (BC.ExtLftCtx.noForbidden_ext _ _) hf
  have hct' : CompatType D u' τ_b :=
    (hstep.toCompatRec_target hD hwf.toBC hwf.toBC_closed).trans hct
  refine .bot rfl hY (hhid ▸ hYh) hc hch' hxf hcompat ?_ hct' hnf'
  show ForgettableU D Δ _ none Α u'.hiddenOf u'.hiddenOf false u'
  rw [hhid]
  exact hf'

/-- The values typed only by HasType-Exact, HasType-Tail binding nothing and HasType-Bot: no
    structural rule of the positional typing has them as source, and HasType-Tail binds nothing
    at them (`bindable(·)` is undefined). Proof-side. -/
def Value.NoStructuralTyping : Value → Prop
  | .tuple _ => False
  | .adt _ _ true _ _ _ _ => False
  | .mutBorrow .. => False
  | .resLoan true .. => False
  | .shrLoan false .. => False
  | .ghost .. => False
  | .box _ => False
  | .ifThenElse .. => False
  | .cyclicMutBorrow .. => False
  | .deadMutBorrow .. => False
  | .activatedResLoan .. => False
  | _ => True

/-- HasType-Tail binds nothing at a value without structural typing. -/
theorem Value.NoStructuralTyping.not_bindable {v : Value} (hns : v.NoStructuralTyping)
    {ηs : List Lifetime} (hb : v.Bindable ηs) : False := by
  cases hb with
  | deadMutBorrow hv =>
    subst hv
    exact hns.elim
  | activatedResLoan hv =>
    subst hv
    exact hns.elim

/-- **The leaf of a write-back** whose old value has no structural typing rule: HasType-Exact
    becomes HasType-Tail over HasType-Exact of `new` with the leaf step, HasType-Bot is
    re-typed by `HasTypeY.bot_write_back`. -/
theorem HasTypeY.leaf_of_step {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {old new : Value} (hwf : old.WeakWellFormed D Δ)
    (hadt : new.hiddenAdt = old.hiddenAdt) (hret : new.retained = old.retained)
    (hown : new.own = old.own) (hns : old.NoStructuralTyping)
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, Γ.exists = ∅ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    (hleafForget : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, Γ.exists = ∅ → Γ.NoForbidden old.toBC →
      ForgettableU D Δ Γ μ Α Y U inside old → ForgettableU D Δ Γ μ Α Y U inside new)
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value}
    (hΓ : Γ.exists = ∅) (h : HasTypeY D Δ Γ Α Y U old τ) : HasTypeY D Δ Γ Α Y U new τ := by
  generalize hv : old = v at h
  induction h with
  | @exact _ _ Yn _ _ _ htgt hY hnf =>
    subst hv htgt
    obtain ⟨hst, hnf'⟩ := hleafStep hΓ hnf
    have hY' : new.hiddenOf - (new.own : Multiset Lifetime) ≤ Yn := by
      simp only [Value.hiddenOf, hadt, hret, hown]
      exact hY
    exact .tail (Y₂ := 0) (U₁ := 0) (.exact rfl hY' hnf') (Chain.of_ext hst) (by simp)
      (by rw [add_zero]; exact Multiset.zero_le _) (Multiset.zero_le _) (by simp) (by simp) hnf
  | tail _ hch hY hU hU₁ hbind hcons hnf ih =>
    subst hv
    refine .tail (ih hΓ rfl) hch hY hU hU₁ (fun hne => ?_) hcons hnf
    obtain ⟨ηs, hb, _⟩ := hbind hne
    exact (Value.NoStructuralTyping.not_bindable hns hb).elim
  | tuple hsrc =>
    subst hv hsrc
    exact hns.elim
  | cons hsrc =>
    subst hv hsrc
    exact hns.elim
  | fold hsrc =>
    subst hv hsrc
    exact hns.elim
  | cyclicMutBorrow hsrc =>
    subst hv hsrc
    exact hns.elim
  | mutBorrow hsrc =>
    subst hv hsrc
    exact hns.elim
  | resLoan hsrc =>
    subst hv hsrc
    exact hns.elim
  | shrLoanHidden hsrc =>
    subst hv hsrc
    exact hns.elim
  | ghost hsrc =>
    subst hv hsrc
    exact hns.elim
  | box hsrc =>
    subst hv hsrc
    exact hns.elim
  | @bot Γn _ Yn Un _ _ _ _ _ _ htgt hY hYh hc hch hxf hcompat hf hct hnf =>
    subst hv htgt
    exact HasTypeY.bot_write_back hD hadt hret hleafStep hleafForget hwf (.base rfl rfl)
      (.base rfl rfl) (K := Γn.consumed ∪ (Yn + Un + old.hiddenOf).toFinset)
      (fun _ hQR hQ => absurd (List.append_eq_nil_iff.mp hQR).1 hQ)
      (fun γ hγ => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_toFinset.mp hγ)))))
      hΓ Finset.subset_union_left hY hYh hc hch hxf hcompat hf hct hnf
  | ifThenElseTrue hsrc =>
    subst hv hsrc
    exact hns.elim
  | ifThenElseFalse hsrc =>
    subst hv hsrc
    exact hns.elim

/-- **Positional write-back from the leaf step** (J1 / L1): `HasType.write_back` with the
    extended steps of the nodes built along the path from the step at the leaf
    (`Write.extSubtype_back`) and the nodes typed by HasType-Bot re-typed by
    `HasTypeY.bot_write_back` (the nodes on the path are weakly well-formed, as `v` is). -/
theorem HasType.write_back_of_step {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {old new : Value}
    (hadt : new.hiddenAdt = old.hiddenAdt) (hret : new.retained = old.retained)
    (hleaf : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value},
      Γ.exists = ∅ → HasTypeY D Δ Γ Α Y U old τ → HasTypeY D Δ Γ Α Y U new τ)
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, Γ.exists = ∅ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    (hleafForget : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, Γ.exists = ∅ → Γ.NoForbidden old.toBC →
      ForgettableU D Δ Γ μ Α Y U inside old → ForgettableU D Δ Γ μ Α Y U inside new)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    (hwf : v.WeakWellFormed D Δ) (h : HasType D Δ Γ Α v τ) {P : PathElems} {out : Value}
    (hr : Read v P old) (hw : Write v P new out)
    (hpath : ∀ {Q : PathElems} {c : Value} {R : PathElems}, Read v Q c → Q ++ R = P → Q ≠ [] →
      c.toBC.lifetimes ∩ v.hiddenOf.toFinset = ∅) : HasType D Δ Γ Α out τ :=
  HasType.write_back (K := v.hiddenOf.toFinset)
    (Ok := fun u Q => u.WeakWellFormed D Δ ∧ u.hiddenOf.toFinset ⊆ v.hiddenOf.toFinset ∧
      ∀ {Q' : PathElems} {c : Value} {R : PathElems}, Read u Q' c → Q' ++ R = Q → Q' ≠ [] →
        c.toBC.lifetimes ∩ v.hiddenOf.toFinset = ∅)
    hadt hret hleaf
    (fun hok hch => ⟨hok.1.read (Read.cons_iff.mpr ⟨_, hch, .base rfl rfl⟩),
      (write_back_child hch hok.2.2 hok.2.1).2.1, (write_back_child hch hok.2.2 hok.2.1).1⟩)
    (fun _ hr' hw' _ hΓ hnf => Write.extSubtype_back hw' hleafStep hr' hΓ hnf)
    (fun hok hr' hw' _ hΓ hΓK _ _ hY hYh hc hch hxf hcompat hf hct hnf =>
      HasTypeY.bot_write_back hD hadt hret hleafStep hleafForget hok.1 hr' hw' hok.2.2 hok.2.1
        hΓ hΓK hY hYh hc hch hxf hcompat hf hct hnf)
    h subset_rfl ⟨hwf, subset_rfl, hpath⟩ hr hw

/-- `HasTypeY.bot_write_back` through `ForgettableU.write_back_nf`: no avoidance hypothesis on
    the nodes below the re-typed node. -/
theorem HasTypeY.bot_write_back_nf {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {old new : Value}
    (hadt : new.hiddenAdt = old.hiddenAdt) (hret : new.retained = old.retained)
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, Γ.exists = ∅ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    (hleafForget : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, Γ.exists = ∅ →
      ForgettableU D Δ Γ μ Α Y U inside old → ForgettableU D Δ Γ μ Α Y U inside new)
    {u u' : Value} {Q : PathElems} (hwf : u.WeakWellFormed D Δ) (hr : Read u Q old)
    (hw : Write u Q new u')
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U Y₁ : Multiset Lifetime} {τ_b τ' : BC.Value}
    {X : Finset Lifetime} (hΓ : Γ.exists = ∅) (hY : Y₁ + X.val ≤ U)
    (hYh : Y₁ + X.val ≤ u.hiddenOf) (hc : (Y₁ + X.val).toFinset ∩ Γ.consumed = ∅)
    (hch : Chain D Δ Γ Y₁ Α .regular u.toBC τ')
    (hxf : BC.ExtForgettable D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) none Α false τ')
    (hcompat : BC.Compat D τ' τ_b)
    (hf : Forgettable₀ D Δ (.ext Γ.ctx) Α false u) (hct : CompatType D u τ_b)
    (hnf : Γ.NoForbidden u.toBC) :
    HasTypeY D Δ Γ Α Y U u' (.bot τ_b) := by
  obtain ⟨hstep, hnf'⟩ := Write.extSubtype_back hw hleafStep hr (Α := Α) hΓ hnf
  have hch' : Chain D Δ Γ Y₁ Α .regular u'.toBC τ' :=
    (Chain.of_ext (Y := ((0 : Multiset Lifetime) : LftMultiset)) hstep).append hch
      (fun γ => by simp only [LftMultiset.count_ofMultiset, Multiset.count_zero, zero_add, le_refl])
  have hhid : u'.hiddenOf = u.hiddenOf := hw.hiddenOf_congr hr hadt hret
  have hf' : ForgettableU D Δ (.ext Γ.ctx) none Α u.hiddenOf u.hiddenOf false u' :=
    ForgettableU.write_back_nf hadt hret hleafStep hleafForget hw hr rfl hf
  have hct' : CompatType D u' τ_b :=
    (hstep.toCompatRec_target hD hwf.toBC hwf.toBC_closed).trans hct
  refine .bot rfl hY (hhid ▸ hYh) hc hch' hxf hcompat ?_ hct' hnf'
  show ForgettableU D Δ _ none Α u'.hiddenOf u'.hiddenOf false u'
  rw [hhid]
  exact hf'

/-- **Positional write-back from the leaf step, without path avoidance** (`HasType.write_back_of_step`
    after the rule change (a′)): the nodes typed by HasType check their images themselves, and
    the forgettability below a node typed by HasType-Bot is written back by
    `ForgettableU.write_back_nf`. The leaf forgettability transport `hleafForget` is asked without
    an avoidance hypothesis. -/
theorem HasType.write_back_of_step_nf {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {old new : Value}
    (hadt : new.hiddenAdt = old.hiddenAdt) (hret : new.retained = old.retained)
    (hleaf : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value},
      Γ.exists = ∅ → HasTypeY D Δ Γ Α Y U old τ → HasTypeY D Δ Γ Α Y U new τ)
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, Γ.exists = ∅ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    (hleafForget : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, Γ.exists = ∅ →
      ForgettableU D Δ Γ μ Α Y U inside old → ForgettableU D Δ Γ μ Α Y U inside new)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    (hwf : v.WeakWellFormed D Δ) (h : HasType D Δ Γ Α v τ) {P : PathElems} {out : Value}
    (hr : Read v P old) (hw : Write v P new out) : HasType D Δ Γ Α out τ :=
  HasType.write_back (K := v.hiddenOf.toFinset) (Ok := fun u _ => u.WeakWellFormed D Δ)
    hadt hret hleaf
    (fun hok hch => hok.read (Read.cons_iff.mpr ⟨_, hch, .base rfl rfl⟩))
    (fun _ hr' hw' _ hΓ hnf => Write.extSubtype_back hw' hleafStep hr' hΓ hnf)
    (fun hok hr' hw' _ hΓ _ _ _ hY hYh hc hch hxf hcompat hf hct hnf =>
      HasTypeY.bot_write_back_nf hD hadt hret hleafStep hleafForget hok hr' hw' hΓ hY hYh hc hch
        hxf hcompat hf hct hnf)
    h subset_rfl hwf hr hw

/-! ### Forgettability along a write keeping the image and the hidden lifetimes -/

/-- **LLBCα forgettability along a write keeping images and hidden lifetimes.** A write of
    `new` over `old` keeps the forgettability of the written value when `new` has the BC
    image and the hidden lifetimes of `old` and every forgettability of `old` is one of
    `new`: the rules descending into the child on the path read the child's image (chains
    of Forgettable-MutableBorrow / -ReservedLoan) and its hidden lifetimes (the root
    budgets of cyclic, activated and component positions), which are unchanged. -/
theorem ForgettableU.write_congr {D : BC.DeclCtx} {Δ : TyVarCtx} {old new : Value}
    (hbc : new.toBC = old.toBC) (hadt : new.hiddenAdt = old.hiddenAdt)
    (hret : new.retained = old.retained)
    (hleaf : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool},
      ForgettableU D Δ Γ μ Α Y U inside old → ForgettableU D Δ Γ μ Α Y U inside new)
    {v out : Value} {P : PathElems} (hw : Write v P new out) (hr : Read v P old)
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime}
    {inside : Bool}
    (h : ForgettableU D Δ Γ μ Α Y U inside v) : ForgettableU D Δ Γ μ Α Y U inside out := by
  induction hw generalizing Γ μ Α Y U inside with
  | base hP hout =>
    subst hP hout
    have hold : old = _ := hr.det (.base rfl rfl)
    subst hold
    exact hleaf h
  | var hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | var he htv =>
      cases he
      exact .var rfl htv
    | _ => simp only [reduceCtorEq] at *
  | derefBox hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | box he hin =>
      cases he
      exact .box rfl (ih hbc hadt hret hleaf (hr.after_child rfl) hin)
    | _ => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hP hout hinner ih =>
    subst hv hP hout
    have hrc := hr.after_child rfl
    cases h with
    | mutBorrow he hY hcs hch hnf hin =>
      cases he
      refine .mutBorrow rfl hY hcs ?_ ?_ (ih hbc hadt hret hleaf hrc hin)
      · rw [hinner.toBC_congr hrc hbc]
        exact hch
      · rw [hinner.toBC_congr hrc hbc]
        exact hnf
    | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hv hP hout hinner ih =>
    subst hv hP hout
    have hrc := hr.after_child rfl
    cases h with
    | cyclicMutBorrow he hY hcs hch hin =>
      cases he
      refine .cyclicMutBorrow rfl hY hcs hch ?_
      rw [hinner.hiddenOf_congr hrc hadt hret]
      exact ih hbc hadt hret hleaf hrc hin
    | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | virtualMutLoan he hbc' hin =>
      cases he
      exact .virtualMutLoan rfl hbc' (ih hbc hadt hret hleaf (hr.after_child rfl) hin)
    | _ => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | fakeMutLoan he hdead hin =>
      cases he
      exact .fakeMutLoan rfl hdead (ih hbc hadt hret hleaf (hr.after_child rfl) hin)
    | _ => simp only [reduceCtorEq] at *
  | bot hv hP hout hinner ih =>
    subst hv hP hout
    exact .bot rfl
  | shrLoan hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | shrLoan he hvis hin =>
      cases he
      exact .shrLoan rfl hvis (ih hbc hadt hret hleaf (hr.after_child rfl) hin)
    | _ => simp only [reduceCtorEq] at *
  | activatedResBorrow hv hP hout hinner ih =>
    subst hv hP hout
    have hrc := hr.after_child rfl
    cases h with
    | activatedResBorrow he hbc' hin =>
      cases he
      exact .activatedResBorrow rfl hbc' (ih hbc hadt hret hleaf hrc hin)
    | _ => simp only [reduceCtorEq] at *
  | resLoan hv hP hout hinner ih =>
    subst hv hP hout
    have hrc := hr.after_child rfl
    cases h with
    | resLoan he hY hcs hch hnf hin hbc' =>
      cases he
      refine .resLoan rfl hY hcs ?_ ?_ (ih hbc hadt hret hleaf hrc hin) hbc'
      · rw [hinner.toBC_congr hrc hbc]
        exact hch
      · rw [hinner.toBC_congr hrc hbc]
        exact hnf
    | _ => simp only [reduceCtorEq] at *
  | activatedResLoan hv hP hout hinner ih =>
    subst hv hP hout
    have hrc := hr.after_child rfl
    cases h with
    | activatedResLoan he hnf hloan hin =>
      cases he
      exact .activatedResLoan rfl hnf hloan (ih hbc hadt hret hleaf hrc hin)
    | _ => simp only [reduceCtorEq] at *
  | ghost hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | ghost he hin =>
      cases he
      exact .ghost rfl (ih hbc hadt hret hleaf (hr.after_child rfl) hin)
    | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | cyclicResLoan he hbc' =>
      cases he
      exact .cyclicResLoan rfl hbc'
    | _ => simp only [reduceCtorEq] at *
  | ifThenElse hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | ifThenElse he hin hτ =>
      cases he
      exact .ifThenElse rfl (ih hbc hadt hret hleaf (hr.after_child rfl) hin) hτ
    | _ => simp only [reduceCtorEq] at *
  | @fieldTuple _ _ _ c c' vs i _ _ hv hget hP hout hinner ih =>
    subst hv hP hout
    have hrc := hr.after_child (by simpa [Value.childAt] using hget)
    have hhid := hinner.hiddenOf_congr hrc hadt hret
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
    cases h with
    | tuple he hlenY hsumY hfund hlenU hsumU hUs hall =>
      cases he
      refine .tuple rfl (by simpa using hlenY) hsumY (fun j hj hj' => ?_) (by simpa using hlenU)
        hsumU hUs (fun j hj hj' hj'' => ?_)
      · by_cases hji : j = i
        · subst j
          simp only [List.getElem_set_self]
          rw [hhid, ← hvi]
          exact hfund i hi hj'
        · simp only [List.getElem_set_ne (fun h => hji h.symm)]
          exact hfund j (by simpa using hj) hj'
      · by_cases hji : j = i
        · subst j
          simp only [List.getElem_set_self]
          have hc := hall i hi hj' hj''
          rw [hvi] at hc
          exact ih hbc hadt hret hleaf hrc hc
        · simp only [List.getElem_set_ne (fun h => hji h.symm)]
          exact hall j (by simpa using hj) hj' hj''
    | _ => simp only [reduceCtorEq] at *
  | @fieldAdt _ _ _ c c' T n cons αs τs vs ηs i _ _ hv hget hP hout hinner ih =>
    subst hv hP hout
    have hrc := hr.after_child (by simpa [Value.childAt] using hget)
    have hhid := hinner.hiddenOf_congr hrc hadt hret
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
    cases h with
    | adt he hd hcons hlenτ hn hlenvs hfold hnil hγ hγcs hΓ' hlenY hlenU hconsY hnconsY hUs hall =>
      cases he
      refine .adt rfl hd hcons hlenτ hn (by simpa using hlenvs) hfold hnil hγ hγcs hΓ'
        (by simpa using hlenY) (by simpa using hlenU)
        (fun hc => ⟨(hconsY hc).1, (hconsY hc).2.1, fun j hj hj' => ?_⟩)
        (fun hc j hj hj' => ?_) hUs (fun j hj hj' hj'' => ?_)
      · by_cases hji : j = i
        · subst j
          simp only [List.getElem_set_self]
          rw [hhid, ← hvi]
          exact (hconsY hc).2.2 i hi hj'
        · simp only [List.getElem_set_ne (fun h => hji h.symm)]
          exact (hconsY hc).2.2 j (by simpa using hj) hj'
      · rw [hnconsY hc j (by simpa using hj) hj']
        by_cases hji : j = i
        · subst j
          simp only [List.getElem_set_self]
          rw [hhid, hvi]
        · simp only [List.getElem_set_ne (fun h => hji h.symm)]
      · by_cases hji : j = i
        · subst j
          simp only [List.getElem_set_self]
          have hc := hall i hi hj' hj''
          rw [hvi] at hc
          exact ih hbc hadt hret hleaf hrc hc
        · simp only [List.getElem_set_ne (fun h => hji h.symm)]
          exact hall j (by simpa using hj) hj' hj''
    | _ => simp only [reduceCtorEq] at *

/-! ### Positional write-back with growing hidden lifetimes (P3)

A write whose replacement adds the hidden lifetimes `S` at every node of the path
(`hidden(u') = hidden(u) ⊎ S`) grows only the *funding* budgets along the path by `S`: the
binding budgets `U` are unchanged, so the siblings of the written components (whose contexts
consume the binding budgets of the others) keep their derivations verbatim. -/

/-- The sum of a list of multisets after adding `S` to its `i`-th element. -/
theorem lftBudgetSum_set_add {Ys : List (Multiset Lifetime)} {i : Nat} (hi : i < Ys.length)
    (S : Multiset Lifetime) : lftBudgetSum (Ys.set i (Ys[i] + S)) = lftBudgetSum Ys + S := by
  unfold lftBudgetSum
  induction Ys generalizing i with
  | nil => simp at hi
  | cons y ys ih =>
    cases i with
    | zero =>
      simp only [List.set_cons_zero, List.getElem_cons_zero, List.sum_cons]
      exact add_right_comm y S ys.sum
    | succ i =>
      simp only [List.set_cons_succ, List.getElem_cons_succ, List.sum_cons]
      rw [ih (by simpa using hi), add_assoc]

/-- The budget HasType-Exact needs after the growth by `S`. -/
private theorem exactBudget_grow {h o Y S : Multiset Lifetime} (hY : h - o ≤ Y) :
    (h + S) - o ≤ Y + S := by
  refine tsub_le_iff_right.mpr ?_
  calc h + S ≤ (h - o) + o + S := add_le_add_left le_tsub_add S
    _ = (h - o) + S + o := add_right_comm _ _ _
    _ ≤ Y + S + o := add_le_add_left (add_le_add_left hY S) o

section WriteBackGrow

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Ok : Value → PathElems → Prop} {old new : Value}
  {Γ₀ : BC.LftCtx} {K : Finset Lifetime} {S : Multiset Lifetime}

/-- At the end of the path, the transport is the leaf hypothesis; otherwise it is the
    transport below the root. -/
private theorem HasTypeY.write_back_grow_leafOr
    (hleaf : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value},
      LeafCtx Γ₀ K Γ → Y.toFinset ⊆ K → U.toFinset ⊆ K → U ≤ Y →
        HasTypeY D Δ Γ Α Y U old τ →
        HasTypeY D Δ Γ Α (Y + S) U new τ)
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {c : Value} {τ : BC.Value}
    (hc : HasTypeY D Δ Γ Α Y U c τ) (hΓ : Γ.exists = ∅) (hle : BC.Ctx.Le Γ₀ Γ.ctx)
    (hΓK : Γ.consumed ⊆ K)
    (hYK : Y.toFinset ⊆ K) (hUK : U.toFinset ⊆ K) (hUY : U ≤ Y) (hVK : c.hiddenOf.toFinset ⊆ K)
    (ih : ∀ {Q : PathElems} {out : Value}, Γ.exists = ∅ → BC.Ctx.Le Γ₀ Γ.ctx →
      Γ.consumed ⊆ K → Y.toFinset ⊆ K →
      U.toFinset ⊆ K → U ≤ Y → c.hiddenOf.toFinset ⊆ K → Ok c Q → Read c Q old →
      Write c Q new out → Q ≠ [] → HasTypeY D Δ Γ Α (Y + S) U out τ)
    {Q : PathElems} {out : Value} (hok : Ok c Q) (hr : Read c Q old)
    (hw : Write c Q new out) : HasTypeY D Δ Γ Α (Y + S) U out τ := by
  rcases Q with _ | ⟨e, Q⟩
  · have h1 : old = c := hr.det (.base rfl rfl)
    have h2 : out = new := hw.det (.base rfl rfl)
    subst h1 h2
    exact hleaf ⟨hΓ, hle, hΓK⟩ hYK hUK hUY hc
  · exact ih hΓ hle hΓK hYK hUK hUY hVK hok hr hw (List.cons_ne_nil _ _)

/-- The funding of the written component after the growth. -/
private theorem fund_set_grow {vs : List Value} {Ys : List (Multiset Lifetime)} {i : Nat}
    {c' : Value} (hi : i < vs.length) (hiY : i < Ys.length)
    (hfund : ∀ j (hj : j < vs.length) (hj' : j < Ys.length), vs[j].hiddenOf ≤ Ys[j])
    (hc' : c'.hiddenOf = vs[i].hiddenOf + S) :
    ∀ j (hj : j < (vs.set i c').length) (hj' : j < (Ys.set i (Ys[i] + S)).length),
      (vs.set i c')[j].hiddenOf ≤ (Ys.set i (Ys[i] + S))[j] := by
  intro j hj hj'
  by_cases hji : i = j
  · subst hji
    simp only [List.getElem_set_self]
    rw [hc']
    exact add_le_add_left (hfund i hi hiY) S
  · simp only [List.getElem_set_ne hji]
    exact hfund j (by simpa using hj) (by simpa using hj')

/-- The binding budgets stay below the grown funding budgets. -/
private theorem uses_set_grow {Us Ys : List (Multiset Lifetime)} {i : Nat}
    (hUs : ∀ j (hj : j < Us.length) (hj' : j < Ys.length), Us[j] ≤ Ys[j]) (hiY : i < Ys.length) :
    ∀ j (hj : j < Us.length) (hj' : j < (Ys.set i (Ys[i] + S)).length),
      Us[j] ≤ (Ys.set i (Ys[i] + S))[j] := by
  intro j hj hj'
  by_cases hji : i = j
  · subst hji
    simp only [List.getElem_set_self]
    exact (hUs i hj hiY).trans (Multiset.le_add_right _ _)
  · simp only [List.getElem_set_ne hji]
    exact hUs j hj (by simpa using hj')

private theorem HasTypeY.write_back_grow_aux
    (hleaf : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value},
      LeafCtx Γ₀ K Γ → Y.toFinset ⊆ K → U.toFinset ⊆ K → U ≤ Y →
        HasTypeY D Δ Γ Α Y U old τ →
        HasTypeY D Δ Γ Α (Y + S) U new τ)
    (hstepOk : ∀ {u c : Value} {e : PathElem} {Q : PathElems}, Ok u (e :: Q) →
      u.childAt e = some c → Ok c Q)
    (hgrow : ∀ {u u' : Value} {Q : PathElems}, Ok u Q → Read u Q old → Write u Q new u' →
      u'.hiddenOf = u.hiddenOf + S)
    (hstep : ∀ {u u' : Value} {Q : PathElems} {Γ : BC.ExtLftCtx} {Α : BC.LftSet},
      Ok u Q → Read u Q old → Write u Q new u' → Q ≠ [] → LeafCtx Γ₀ K Γ →
      Γ.NoForbidden u.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular u'.toBC u.toBC ∧ Γ.NoForbidden u'.toBC)
    (hbot : ∀ {u u' : Value} {Q : PathElems} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U Y₁ : Multiset Lifetime} {τ_b τ' : BC.Value} {X : Finset Lifetime},
      Ok u Q → Read u Q old → Write u Q new u' → Q ≠ [] → LeafCtx Γ₀ K Γ →
      Y.toFinset ⊆ K → U.toFinset ⊆ K → Y₁ + X.val ≤ U → Y₁ + X.val ≤ u.hiddenOf →
      (Y₁ + X.val).toFinset ∩ Γ.consumed = ∅ →
      Chain D Δ Γ Y₁ Α .regular u.toBC τ' →
      BC.ExtForgettable D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) none Α false τ' →
      BC.Compat D τ' τ_b →
      Forgettable₀ D Δ (.ext Γ.ctx) Α false u → CompatType D u τ_b →
      Γ.NoForbidden u.toBC →
      HasTypeY D Δ Γ Α (Y + S) U u' (.bot τ_b))
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) :
    ∀ {P : PathElems} {out : Value}, Γ.exists = ∅ → BC.Ctx.Le Γ₀ Γ.ctx → Γ.consumed ⊆ K →
      Y.toFinset ⊆ K →
      U.toFinset ⊆ K → U ≤ Y → v.hiddenOf.toFinset ⊆ K → Ok v P → Read v P old →
      Write v P new out → P ≠ [] → HasTypeY D Δ Γ Α (Y + S) U out τ := by
  induction h with
  | @exact _ _ Yn _ _ _ htgt hY hnf =>
    intro P out hΓ hle hΓK hYK hUK _ hVK hok hr hw hP
    subst htgt
    obtain ⟨hst, hnf'⟩ := hstep hok hr hw hP ⟨hΓ, hle, hΓK⟩ hnf
    have hY' : out.hiddenOf - (out.own : Multiset Lifetime) ≤ Yn + S := by
      exact (hw.hiddenSubOwn_le hP (hgrow hok hr hw)).trans (add_le_add_left hY S)
    exact .tail (Y₂ := 0) (U₁ := 0) (.exact rfl hY' hnf') (Chain.of_ext hst) (by simp)
      (by rw [add_zero]; exact Multiset.zero_le _) (Multiset.zero_le _) (by simp) (by simp) hnf
  | tail _ hch hY hU hU₁ hbind hcons hnf ih =>
    intro P out hΓ hle hΓK hYK hUK hUY hVK hok hr hw hP
    refine .tail (ih hΓ hle hΓK (subset_of_le_budget ((Multiset.le_add_right _ _).trans hY) hYK)
      (subset_of_le_budget ((Multiset.le_add_right _ _).trans hU) hUK) hU₁ hVK hok hr hw hP)
      hch ?_ hU (hU₁.trans (Multiset.le_add_right _ _)) (fun hne => ?_) hcons hnf
    · rw [add_right_comm]
      exact add_le_add_left hY S
    · obtain ⟨ηs, hb, hle⟩ := hbind hne
      exact ⟨ηs, hw.bindable_of_ne hP hb, hle⟩
  | @tuple Γ Α Y U _ _ vs τs Ys Us hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs hcomp ih =>
    intro P out hΓ hle hΓK hYK hUK hUY hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨i, c, c', rfl, hc, rfl, hwc⟩ := Write.inv_tuple hw
    have hch : (Value.tuple vs).childAt (.field i) = some c := hc
    have hrc := hr.after_child hch
    have hokc := hstepOk hok hch
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hc
    subst hvi
    have hiY : i < Ys.length := hlenY ▸ hi
    have hiU : i < Us.length := hlenU ▸ hi
    refine .tuple (Ys := Ys.set i (Ys[i] + S)) rfl htgt (by simpa using hlen)
      (by simpa using hlenY) (by rw [lftBudgetSum_set_add hiY]; exact add_le_add_left hsum S)
      (fund_set_grow hi hiY hfund (hgrow hokc hrc hwc)) (by simpa using hlenU) hsumU
      (uses_set_grow hUs hiY) (fun j hj hj' hj'' hj''' => ?_)
    by_cases hji : i = j
    · subst hji
      simp only [List.getElem_set_self]
      exact HasTypeY.write_back_grow_leafOr hleaf (hcomp i hi hj' hiY hiU) hΓ hle
        (Finset.union_subset hΓK (budgetExcept_subset hsumU hUK i))
        (subset_of_le_budget ((lftBudgetSum_ge hiY).trans hsum) hYK)
        (subset_of_le_budget ((lftBudgetSum_ge hiU).trans hsumU) hUK)
        (hUs i hiU hiY)
        (Value.hiddenOf_toFinset_child_sub hch hVK)
        (fun hΓ' hle' hΓK' hYK' hUK' hUY' hVK' hok' hr' hw' hQ' =>
          ih i hi hj' hiY hiU hΓ' hle' hΓK' hYK' hUK' hUY' hVK' hok' hr' hw' hQ')
        hokc hrc hwc
    · simp only [List.getElem_set_ne hji]
      exact hcomp j (by simpa using hj) hj' (by simpa using hj'') hj'''
  | @cons Γ Α Y U _ _ T n αs? τs υs ηs τs' Ys Us hsrc htgt hlen hlenY hsum hfund hlenU hsumU hUs
      hcomp ih =>
    intro P out hΓ hle hΓK hYK hUK hUY hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨i, c, c', rfl, hc, rfl, hwc⟩ := Write.inv_adt hw
    have hch : (Value.adt T n true αs? τs υs ηs).childAt (.field i) = some c := hc
    have hrc := hr.after_child hch
    have hokc := hstepOk hok hch
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hc
    subst hvi
    have hiY : i < Ys.length := hlenY ▸ hi
    have hiU : i < Us.length := hlenU ▸ hi
    refine .cons (Ys := Ys.set i (Ys[i] + S)) rfl htgt (by simpa using hlen)
      (by simpa using hlenY) (by rw [lftBudgetSum_set_add hiY]; exact add_le_add_left hsum S)
      (fund_set_grow hi hiY hfund (hgrow hokc hrc hwc)) (by simpa using hlenU) hsumU
      (uses_set_grow hUs hiY) (fun j hj hj' hj'' hj''' => ?_)
    by_cases hji : i = j
    · subst hji
      simp only [List.getElem_set_self]
      exact HasTypeY.write_back_grow_leafOr hleaf (hcomp i hi hj' hiY hiU) hΓ hle
        (Finset.union_subset (Finset.union_subset hΓK (own_subset_of_hidden hVK))
          (budgetExcept_subset hsumU hUK i))
        (subset_of_le_budget ((lftBudgetSum_ge hiY).trans hsum) hYK)
        (subset_of_le_budget ((lftBudgetSum_ge hiU).trans hsumU) hUK)
        (hUs i hiU hiY)
        (Value.hiddenOf_toFinset_child_sub hch hVK)
        (fun hΓ' hle' hΓK' hYK' hUK' hUY' hVK' hok' hr' hw' hQ' =>
          ih i hi hj' hiY hiU hΓ' hle' hΓK' hYK' hUK' hUY' hVK' hok' hr' hw' hQ')
        hokc hrc hwc
    · simp only [List.getElem_set_ne hji]
      exact hcomp j (by simpa using hj) hj' (by simpa using hj'') hj'''
  | @fold Γ Α Y U _ _ T T_d n αs? αs' τs τs' υs ηs τf Ys Us hsrc htgt hd hn hlenα hlenτ hcompat
      hlenη hnodup hcs hnfα hnfτ hηd hσ hlen hlenY hsum hfund hlenU hsumU hUs hdisjU hcomp ih =>
    intro P out hΓ hle hΓK hYK hUK hUY hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨i, c, c', rfl, hc, rfl, hwc⟩ := Write.inv_adt hw
    have hch : (Value.adt T n true αs? τs υs ηs).childAt (.field i) = some c := hc
    have hrc := hr.after_child hch
    have hokc := hstepOk hok hch
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hc
    subst hvi
    have hiY : i < Ys.length := hlenY ▸ hi
    have hiU : i < Us.length := hlenU ▸ hi
    have hsum' : lftBudgetSum Ys ≤ Y := (Multiset.le_add_left _ _).trans hsum
    have hsumU' : lftBudgetSum Us ≤ U := (Multiset.le_add_left _ _).trans hsumU
    refine .fold (Ys := Ys.set i (Ys[i] + S)) rfl htgt hd hn hlenα hlenτ hcompat hlenη hnodup
      hcs hnfα hnfτ hηd hσ (by simpa using hlen) (by simpa using hlenY)
      (by rw [lftBudgetSum_set_add hiY, ← add_assoc]; exact add_le_add_left hsum S)
      (fund_set_grow hi hiY hfund (hgrow hokc hrc hwc)) (by simpa using hlenU) hsumU
      (uses_set_grow hUs hiY) hdisjU (fun j hj hj' hj'' hj''' => ?_)
    by_cases hji : i = j
    · subst hji
      simp only [List.getElem_set_self]
      exact HasTypeY.write_back_grow_leafOr hleaf (hcomp i hi hj' hiY hiU) hΓ hle
        (Finset.union_subset hΓK (budgetExcept_subset hsumU' hUK i))
        (subset_of_le_budget ((lftBudgetSum_ge hiY).trans hsum') hYK)
        (subset_of_le_budget ((lftBudgetSum_ge hiU).trans hsumU') hUK)
        (hUs i hiU hiY)
        (Value.hiddenOf_toFinset_child_sub hch hVK)
        (fun hΓ' hle' hΓK' hYK' hUK' hUY' hVK' hok' hr' hw' hQ' =>
          ih i hi hj' hiY hiU hΓ' hle' hΓK' hYK' hUK' hUY' hVK' hok' hr' hw' hQ')
        hokc hrc hwc
    · simp only [List.getElem_set_ne hji]
      exact hcomp j (by simpa using hj) hj' (by simpa using hj'') hj'''
  | @cyclicMutBorrow _ _ _ _ _ _ _ ℓ Α_c α _ τ_p_0 τ_p τ_c_0 τ_c _ _ v_c hsrc htgt hge hnf hp hnfp
      hnfp' hY₂ hY₂U hcs hY₂d hch' hnfc_c hnfc hcont ih =>
    intro P out hΓ hle hΓK hYK hUK hUY hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_cyclicMutBorrow hw
    have hch : (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c).childAt .cycle =
        some v_c := rfl
    have hrc := hr.after_child hch
    have hokc := hstepOk hok hch
    have hhid : c'.hiddenOf = v_c.hiddenOf + S := hgrow hokc hrc hwc
    have hVc := Value.hiddenOf_toFinset_child_sub hch hVK
    refine .cyclicMutBorrow rfl htgt hge hnf hp hnfp hnfp'
      (hY₂.trans (by rw [hhid]; exact Multiset.le_add_right _ _)) hY₂U hcs hY₂d hch' hnfc_c hnfc ?_
    rw [hhid]
    exact (HasTypeY.write_back_grow_leafOr hleaf hcont rfl hle (by simp [BC.ExtLftCtx.ext]) hVc
      hVc le_rfl hVc ih hokc hrc hwc).mono_budget le_rfl (Multiset.le_add_right _ _)
  | @mutBorrow _ _ _ _ _ _ _ _ ℓ α₀ α _ τ_p_0 τ_p _ _ v_c hsrc htgt hge hnf hp hnfp hnfp' hYc hUc
      hUcY hdisj hcont ih =>
    intro P out hΓ hle hΓK hYK hUK hUY hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_mutBorrow hw
    have hch : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).childAt .deref = some v_c := rfl
    exact .mutBorrow rfl htgt hge hnf hp hnfp hnfp' (add_le_add_left hYc S) hUc
      (hUcY.trans (Multiset.le_add_right _ _)) hdisj
      (HasTypeY.write_back_grow_leafOr hleaf hcont hΓ hle hΓK (subset_of_le_budget hYc hYK)
        (subset_of_le_budget hUc hUK) hUcY (Value.hiddenOf_toFinset_child_sub hch hVK) ih
        (hstepOk hok hch) (hr.after_child hch) hwc)
  | @resLoan _ _ _ _ _ _ _ _ ℓ α₀ β₀ α _ β _ vis τ_p _ _ τ_f _ τ_s v_c hsrc htgt hge hlft hnf hp hf
      hnfp hnfp' hnff hnff' hYc hUc hUcY hdisj hcont ih =>
    intro P out hΓ hle hΓK hYK hUK hUY hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_resLoan hw
    have hch : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s).childAt .loan = some v_c :=
      rfl
    exact .resLoan rfl htgt hge hlft hnf hp hf hnfp hnfp' hnff hnff' (add_le_add_left hYc S) hUc
      (hUcY.trans (Multiset.le_add_right _ _)) hdisj
      (HasTypeY.write_back_grow_leafOr hleaf hcont hΓ hle hΓK (subset_of_le_budget hYc hYK)
        (subset_of_le_budget hUc hUK) hUcY (Value.hiddenOf_toFinset_child_sub hch hVK) ih
        (hstepOk hok hch) (hr.after_child hch) hwc)
  | @shrLoanHidden _ _ _ _ _ v_c _ ℓ α hsrc hcont ih =>
    intro P out hΓ hle hΓK hYK hUK hUY hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_shrLoan hw
    have hch : (Value.shrLoan false ℓ α v_c).childAt .loan = some v_c := rfl
    exact .shrLoanHidden rfl
      (HasTypeY.write_back_grow_leafOr hleaf hcont hΓ hle hΓK hYK hUK hUY
        (Value.hiddenOf_toFinset_child_sub hch hVK) ih (hstepOk hok hch) (hr.after_child hch) hwc)
  | @ghost _ _ _ _ _ v_c _ ηs hsrc hcont ih =>
    intro P out hΓ hle hΓK hYK hUK hUY hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_ghost hw
    have hch : (Value.ghost v_c ηs).childAt .loan = some v_c := rfl
    exact .ghost rfl
      (HasTypeY.write_back_grow_leafOr hleaf hcont hΓ hle hΓK hYK hUK hUY
        (Value.hiddenOf_toFinset_child_sub hch hVK) ih (hstepOk hok hch) (hr.after_child hch) hwc)
  | @box _ _ _ _ _ v_c _ _ hsrc htgt hcont ih =>
    intro P out hΓ hle hΓK hYK hUK hUY hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_box hw
    have hch : (Value.box v_c).childAt .deref = some v_c := rfl
    exact .box rfl htgt
      (HasTypeY.write_back_grow_leafOr hleaf hcont hΓ hle hΓK hYK hUK hUY
        (Value.hiddenOf_toFinset_child_sub hch hVK) ih (hstepOk hok hch) (hr.after_child hch) hwc)
  | bot htgt hY hYh hc hch hxf hcompat hf hct hnf =>
    intro P out hΓ hle hΓK hYK hUK _ _ hok hr hw hP
    subst htgt
    exact hbot hok hr hw hP ⟨hΓ, hle, hΓK⟩ hYK hUK hY hYh hc hch hxf hcompat hf hct hnf
  | @ifThenElseTrue _ _ _ _ _ _ _ v_c _ τ_i_0 τ _ s hsrc htgt hYv hUv hUvY hdisj hnf hcont ih =>
    intro P out hΓ hle hΓK hYK hUK hUY hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_ifThenElse hw
    have hch : (Value.ifThenElse s true v_c τ_i_0 τ).childAt .ifThenElse = some v_c := rfl
    exact .ifThenElseTrue rfl htgt (add_le_add_left hYv S) hUv
      (hUvY.trans (Multiset.le_add_right _ _)) hdisj hnf
      (HasTypeY.write_back_grow_leafOr hleaf hcont hΓ hle hΓK (subset_of_le_budget hYv hYK)
        (subset_of_le_budget hUv hUK) hUvY (Value.hiddenOf_toFinset_child_sub hch hVK) ih
        (hstepOk hok hch) (hr.after_child hch) hwc)
  | @ifThenElseFalse _ _ _ _ _ _ _ v_c _ τ_i_0 τ _ s hsrc htgt hYv hUv hUvY hdisj hnf hcont ih =>
    intro P out hΓ hle hΓK hYK hUK hUY hVK hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_ifThenElse hw
    have hch : (Value.ifThenElse s false v_c τ_i_0 τ).childAt .ifThenElse = some v_c := rfl
    exact .ifThenElseFalse rfl htgt (add_le_add_left hYv S) hUv
      (hUvY.trans (Multiset.le_add_right _ _)) hdisj hnf
      (HasTypeY.write_back_grow_leafOr hleaf hcont hΓ hle hΓK (subset_of_le_budget hYv hYK)
        (subset_of_le_budget hUv hUK) hUvY (Value.hiddenOf_toFinset_child_sub hch hVK) ih
        (hstepOk hok hch) (hr.after_child hch) hwc)

/-- **Positional write-back with growing hidden lifetimes** (P3, the replacement of W-GROW).
    As `HasTypeY.write_back`, for a write adding the hidden lifetimes `S` at every node of the
    path (`hgrow`): the leaf is transported from `(Y, U)` to `(Y ⊎ S, U)` (`hleaf`), every
    node on the path has its funding budget grown by `S` and keeps its binding budget, and
    the siblings of the written components keep their derivations: their contexts consume
    the binding budgets of the others, which are unchanged. -/
theorem HasTypeY.write_back_grow
    (hleaf : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value},
      LeafCtx Γ₀ K Γ → Y.toFinset ⊆ K → U.toFinset ⊆ K → U ≤ Y →
        HasTypeY D Δ Γ Α Y U old τ →
        HasTypeY D Δ Γ Α (Y + S) U new τ)
    (hstepOk : ∀ {u c : Value} {e : PathElem} {Q : PathElems}, Ok u (e :: Q) →
      u.childAt e = some c → Ok c Q)
    (hgrow : ∀ {u u' : Value} {Q : PathElems}, Ok u Q → Read u Q old → Write u Q new u' →
      u'.hiddenOf = u.hiddenOf + S)
    (hstep : ∀ {u u' : Value} {Q : PathElems} {Γ : BC.ExtLftCtx} {Α : BC.LftSet},
      Ok u Q → Read u Q old → Write u Q new u' → Q ≠ [] → LeafCtx Γ₀ K Γ →
      Γ.NoForbidden u.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular u'.toBC u.toBC ∧ Γ.NoForbidden u'.toBC)
    (hbot : ∀ {u u' : Value} {Q : PathElems} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y U Y₁ : Multiset Lifetime} {τ_b τ' : BC.Value} {X : Finset Lifetime},
      Ok u Q → Read u Q old → Write u Q new u' → Q ≠ [] → LeafCtx Γ₀ K Γ →
      Y.toFinset ⊆ K → U.toFinset ⊆ K → Y₁ + X.val ≤ U → Y₁ + X.val ≤ u.hiddenOf →
      (Y₁ + X.val).toFinset ∩ Γ.consumed = ∅ →
      Chain D Δ Γ Y₁ Α .regular u.toBC τ' →
      BC.ExtForgettable D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) none Α false τ' →
      BC.Compat D τ' τ_b →
      Forgettable₀ D Δ (.ext Γ.ctx) Α false u → CompatType D u τ_b →
      Γ.NoForbidden u.toBC →
      HasTypeY D Δ Γ Α (Y + S) U u' (.bot τ_b))
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y U v τ) (hΓ : Γ.exists = ∅) (hle : BC.Ctx.Le Γ₀ Γ.ctx)
    (hΓK : Γ.consumed ⊆ K) (hYK : Y.toFinset ⊆ K) (hUK : U.toFinset ⊆ K) (hUY : U ≤ Y)
    (hVK : v.hiddenOf.toFinset ⊆ K) {P : PathElems} {out : Value}
    (hok : Ok v P) (hr : Read v P old) (hw : Write v P new out) :
    HasTypeY D Δ Γ Α (Y + S) U out τ :=
  HasTypeY.write_back_grow_leafOr hleaf h hΓ hle hΓK hYK hUK hUY hVK
    (fun hΓ' hle' hΓK' hYK' hUK' hUY' hVK' hok' hr' hw' hP' =>
      HasTypeY.write_back_grow_aux hleaf hstepOk hgrow hstep hbot h hΓ' hle' hΓK' hYK' hUK' hUY'
        hVK' hok' hr' hw' hP')
    hok hr hw

/-- The growth hypothesis of `ForgettableU.write_back_grow` at the child on the path. -/
private theorem grow_child {new : Value} {S : Multiset Lifetime} {v c : Value} {e : PathElem}
    {Pi : PathElems} (hch : v.childAt e = some c)
    (hgrow : ∀ {Q : PathElems} {c₁ : Value} {R : PathElems} {c₁' : Value}, Read v Q c₁ →
      Q ++ R = e :: Pi → Write c₁ R new c₁' → c₁'.hiddenOf = c₁.hiddenOf + S) :
    ∀ {Q : PathElems} {c₁ : Value} {R : PathElems} {c₁' : Value}, Read c Q c₁ →
      Q ++ R = Pi → Write c₁ R new c₁' → c₁'.hiddenOf = c₁.hiddenOf + S :=
  fun hrd hQR hwr => hgrow (Read.cons_iff.mpr ⟨_, hch, hrd⟩) (by rw [← hQR]; rfl) hwr

/-- **LLBCα forgettability along a write with growing hidden lifetimes** (P3, the
    replacement of W-GROW for forgettability): as `ForgettableU.write_back`, for a write
    adding the hidden lifetimes `S` at every node of the path (`hgrow`). The funding budgets
    along the path grow by `S`, the binding budgets are unchanged, so the siblings of the
    written components (Forgettable-Tuple / -Adt) keep their derivations; a folded ADT's
    field written keeps its root funding `hidden(·)`. -/
theorem ForgettableU.write_back_grow {D : BC.DeclCtx} {Δ : TyVarCtx} {old new : Value}
    {S : Multiset Lifetime} {Γ₀ : BC.LftCtx} {K : Finset Lifetime}
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, LeafCtx Γ₀ K Γ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    (hleafForget : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, LeafCtx Γ₀ K Γ → U.toFinset ⊆ K → Γ.NoForbidden old.toBC →
      ForgettableU D Δ Γ μ Α Y U inside old → ForgettableU D Δ Γ μ Α (Y + S) U inside new)
    {v out : Value} {P : PathElems} (hw : Write v P new out) (hr : Read v P old)
    (hgrow : ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read v Q c →
      Q ++ R = P → Write c R new c' → c'.hiddenOf = c.hiddenOf + S)
    (hpath : ∀ {Q : PathElems} {c : Value} {R : PathElems}, Read v Q c → Q ++ R = P → Q ≠ [] →
      c.toBC.lifetimes ∩ K = ∅)
    (hvK : v.hiddenOf.toFinset ⊆ K)
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime}
    {inside : Bool} (hΓ : Γ.exists = ∅) (hle : BC.Ctx.Le Γ₀ Γ.ctx) (hΓK : Γ.consumed ⊆ K)
    (hYK : Y.toFinset ⊆ K) (hUK : U.toFinset ⊆ K) (hnf : Γ.NoForbidden v.toBC)
    (h : ForgettableU D Δ Γ μ Α Y U inside v) : ForgettableU D Δ Γ μ Α (Y + S) U inside out := by
  induction hw generalizing Γ μ Α Y U inside with
  | base hP hout =>
    subst hP hout
    have hold : old = _ := hr.det (.base rfl rfl)
    subst hold
    exact hleafForget ⟨hΓ, hle, hΓK⟩ hUK hnf h
  | var hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | var he htv =>
      cases he
      exact .var rfl htv
    | _ => simp only [reduceCtorEq] at *
  | derefBox hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    cases h with
    | box he hin =>
      cases he
      exact .box rfl (ih hleafStep hleafForget (hr.after_child rfl) (grow_child rfl hgrow) hpc hcK hΓ hle hΓK hYK hUK
        (noForbidden_of_avoid hΓ hΓK hcnf) hin)
    | _ => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    have hrc := hr.after_child rfl
    cases h with
    | mutBorrow he hY hcs hch _ hin =>
      cases he
      refine .mutBorrow rfl hY hcs (prepend_step_in hinner hleafStep hrc ⟨hΓ, hle, hΓK⟩ hcnf hch)
        (write_noForbidden_in hinner hleafStep hrc ⟨hΓ, hle, hΓK⟩ hcnf _)
        (ih hleafStep hleafForget hrc (grow_child rfl hgrow) hpc hcK hΓ hle hΓK hYK hUK (noForbidden_of_avoid hΓ hΓK hcnf) hin)
    | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    cases h with
    | cyclicMutBorrow he hY hcs hch hin =>
      cases he
      have hgc := grow_child rfl hgrow (Read.base rfl rfl) rfl hinner
      refine .cyclicMutBorrow rfl hY hcs hch ?_
      have hc' := ih hleafStep hleafForget (hr.after_child rfl) (grow_child rfl hgrow) hpc hcK hΓ hle
        hΓK (toFinset_add_subset hcK hYK) (toFinset_add_subset hcK hUK)
        (noForbidden_of_avoid hΓ hΓK hcnf) hin
      rw [hgc]
      refine hc'.mono_budget ?_ ?_
      · exact Multiset.le_iff_count.mpr fun a => by simp only [Multiset.count_add]; omega
      · exact Multiset.le_iff_count.mpr fun a => by simp only [Multiset.count_add]; omega
    | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    cases h with
    | virtualMutLoan he hbc' hin =>
      cases he
      exact .virtualMutLoan rfl hbc' (ih hleafStep hleafForget (hr.after_child rfl) (grow_child rfl hgrow) hpc hcK hΓ hle hΓK hYK hUK
        (noForbidden_of_avoid hΓ hΓK hcnf) hin)
    | _ => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    cases h with
    | fakeMutLoan he hdead hin =>
      cases he
      exact .fakeMutLoan rfl hdead (ih hleafStep hleafForget (hr.after_child rfl) (grow_child rfl hgrow) hpc hcK hΓ hle hΓK hYK hUK
        (noForbidden_of_avoid hΓ hΓK hcnf) hin)
    | _ => simp only [reduceCtorEq] at *
  | bot hv hP hout hinner ih =>
    subst hv hP hout
    exact .bot rfl
  | shrLoan hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    cases h with
    | shrLoan he hvis hin =>
      cases he
      exact .shrLoan rfl hvis (ih hleafStep hleafForget (hr.after_child rfl) (grow_child rfl hgrow) hpc hcK hΓ hle hΓK hYK hUK
        (noForbidden_of_avoid hΓ hΓK hcnf) hin)
    | _ => simp only [reduceCtorEq] at *
  | activatedResBorrow hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    cases h with
    | activatedResBorrow he hbc' hin =>
      cases he
      exact .activatedResBorrow rfl hbc' (ih hleafStep hleafForget (hr.after_child rfl) (grow_child rfl hgrow) hpc hcK hΓ hle hΓK hYK hUK
        (noForbidden_of_avoid hΓ hΓK hcnf) hin)
    | _ => simp only [reduceCtorEq] at *
  | resLoan hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    have hrc := hr.after_child rfl
    cases h with
    | resLoan he hY hcs hch _ hin hbc' =>
      cases he
      exact .resLoan rfl hY hcs (prepend_step_in hinner hleafStep hrc ⟨hΓ, hle, hΓK⟩ hcnf hch)
        (write_noForbidden_in hinner hleafStep hrc ⟨hΓ, hle, hΓK⟩ hcnf _)
        (ih hleafStep hleafForget hrc (grow_child rfl hgrow) hpc hcK hΓ hle hΓK hYK hUK (noForbidden_of_avoid hΓ hΓK hcnf) hin) hbc'
    | _ => simp only [reduceCtorEq] at *
  | activatedResLoan hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    cases h with
    | activatedResLoan he hnfα hloan hin =>
      cases he
      exact .activatedResLoan rfl hnfα hloan (ih hleafStep hleafForget (hr.after_child rfl) (grow_child rfl hgrow) hpc hcK hΓ hle hΓK hYK hUK
        (noForbidden_of_avoid hΓ hΓK hcnf) hin)
    | _ => simp only [reduceCtorEq] at *
  | ghost hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    cases h with
    | ghost he hin =>
      cases he
      exact .ghost rfl (ih hleafStep hleafForget (hr.after_child rfl) (grow_child rfl hgrow) hpc hcK hΓ hle hΓK hYK hUK
        (noForbidden_of_avoid hΓ hΓK hcnf) hin)
    | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | cyclicResLoan he hbc' =>
      cases he
      exact .cyclicResLoan rfl hbc'
    | _ => simp only [reduceCtorEq] at *
  | ifThenElse hv hP hout hinner ih =>
    subst hv hP hout
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child rfl hpath hvK
    cases h with
    | ifThenElse he hin hτ =>
      cases he
      exact .ifThenElse rfl (ih hleafStep hleafForget (hr.after_child rfl) (grow_child rfl hgrow) hpc hcK hΓ hle hΓK hYK hUK
        (noForbidden_of_avoid hΓ hΓK hcnf) hin) hτ
    | _ => simp only [reduceCtorEq] at *
  | @fieldTuple _ _ _ c c' vs i _ _ hv hget hP hout hinner ih =>
    subst hv hP hout
    have hch : (Value.tuple vs).childAt (.field i) = some c := hget
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child hch hpath hvK
    have hrc := hr.after_child hch
    have hhid : c'.hiddenOf = c.hiddenOf + S :=
      hgrow (Read.cons_iff.mpr ⟨_, hch, .base rfl rfl⟩) rfl hinner
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
    subst hvi
    cases h with
    | @tuple _ _ _ _ _ _ _ _ Ys Us he hlenY hsumY hfund hlenU hsumU hUs hall =>
      cases he
      have hiY : i < Ys.length := hlenY ▸ hi
      have hiU : i < Us.length := hlenU ▸ hi
      refine .tuple (Ys := Ys.set i (Ys[i] + S)) rfl (by simpa using hlenY)
        (by rw [lftBudgetSum_set_add hiY]; exact add_le_add_left hsumY S)
        (fund_set_grow hi hiY hfund hhid) (by simpa using hlenU) hsumU (uses_set_grow hUs hiY)
        (fun j hj hj' hj'' => ?_)
      by_cases hij : i = j
      · subst hij
        simp only [List.getElem_set_self]
        have hΓK' : Γ.consumed ⊆ K := hΓK
        exact ih hleafStep hleafForget hrc (grow_child hch hgrow) hpc hcK hΓ hle hΓK'
          (subset_of_le_budget ((lftBudgetSum_ge hiY).trans hsumY) hYK)
          (subset_of_le_budget ((lftBudgetSum_ge hiU).trans hsumU) hUK)
          (noForbidden_of_avoid hΓ hΓK' hcnf) (hall i hi hiY hiU)
      · simp only [List.getElem_set_ne hij]
        exact hall j (by simpa using hj) (by simpa using hj') hj''
    | _ => simp only [reduceCtorEq] at *
  | @fieldAdt _ _ _ c c' T n cons αs τs vs ηs i _ _ hv hget hP hout hinner ih =>
    subst hv hP hout
    have hch : (Value.adt T n cons αs τs vs ηs).childAt (.field i) = some c := hget
    obtain ⟨hpc, hcK, hcnf⟩ := write_back_child hch hpath hvK
    have hrc := hr.after_child hch
    have hhid : c'.hiddenOf = c.hiddenOf + S :=
      hgrow (Read.cons_iff.mpr ⟨_, hch, .base rfl rfl⟩) rfl hinner
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
    subst hvi
    cases h with
    | @adt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Γ' Ys Us he hd hcons hlenτ hn hlenvs hfold hnil hγ hγcs
        hΓ' hlenY
        hlenU hconsY hnconsY hUs hall =>
      cases he
      have hiY : i < Ys.length := hlenY ▸ hi
      have hiU : i < Us.length := hlenU ▸ hi
      have hYsK : ∀ j (hj : j < Ys.length), Ys[j].toFinset ⊆ K := by
        intro j hj
        cases cons with
        | true =>
          intro γ hγ
          exact hYK (Multiset.mem_toFinset.mpr (Multiset.mem_of_le (hconsY rfl).1
            (Multiset.mem_of_le (lftBudgetSum_ge hj) (Multiset.mem_toFinset.mp hγ))))
        | false =>
          have hjv : j < vs.length := hlenY ▸ hj
          rw [hnconsY rfl j hjv hj]
          intro γ hγ
          exact hvK (Multiset.mem_toFinset.mpr (Value.mem_hiddenOf_of_childAt
            (e := .field j) (c := vs[j]) (by simp [Value.childAt, hjv])
            (Multiset.mem_toFinset.mp hγ)))
      have hUsK : ∀ j (hj : j < Us.length), Us[j].toFinset ⊆ K := fun j hj =>
        subset_of_le_budget (hUs j hj (hlenY ▸ hlenU ▸ hj)) (hYsK j (hlenY ▸ hlenU ▸ hj))
      have hΓ'e : Γ'.exists = ∅ := by
        subst hΓ'
        simp [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, hΓ]
      have hle' : BC.Ctx.Le Γ₀ Γ'.ctx := by
        subst hΓ'
        exact hle.trans (BC.Ctx.Le.self_extend_nil _ _)
      have hΓ'c : Γ'.consumed = Γ.consumed := by
        subst hΓ'
        simp [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend]
      refine .adt (Ys := Ys.set i (Ys[i] + S)) rfl hd hcons hlenτ hn (by simpa using hlenvs)
        hfold hnil hγ hγcs hΓ' (by simpa using hlenY) (by simpa using hlenU)
        (fun hc => ⟨by rw [lftBudgetSum_set_add hiY]; exact add_le_add_left (hconsY hc).1 S,
          (hconsY hc).2.1, fund_set_grow hi hiY (hconsY hc).2.2 hhid⟩)
        (fun hc j hj hj' => ?_) (uses_set_grow hUs hiY) (fun j hj hj' hj'' => ?_)
      · by_cases hij : i = j
        · subst hij
          simp only [List.getElem_set_self]
          rw [hhid, hnconsY hc i hi hiY]
        · simp only [List.getElem_set_ne hij]
          exact hnconsY hc j (by simpa using hj) (by simpa using hj')
      · by_cases hij : i = j
        · subst hij
          simp only [List.getElem_set_self]
          have hΓK' : (Γ'.withConsumed (if cons then Γ'.consumed else ∅)).consumed ⊆ K := by
            simp only [BC.ExtLftCtx.withConsumed]
            split
            case isTrue => exact hΓ'c ▸ hΓK
            case isFalse => exact Finset.empty_subset _
          exact ih hleafStep hleafForget hrc (grow_child hch hgrow) hpc hcK hΓ'e hle' hΓK' (hYsK i hiY) (hUsK i hiU)
            (noForbidden_of_avoid hΓ'e hΓK' hcnf) (hall i hi hiY hiU)
        · simp only [List.getElem_set_ne hij]
          exact hall j (by simpa using hj) (by simpa using hj') hj''
    | _ => simp only [reduceCtorEq] at *



/-- The hidden lifetimes of a child of a value whose hidden lifetimes lie in `K` lie in `K`. -/
private theorem child_hiddenSub {v c : Value} {e : PathElem} {K : Finset Lifetime}
    (hch : v.childAt e = some c) (hvK : v.hiddenOf.toFinset ⊆ K) : c.hiddenOf.toFinset ⊆ K :=
  fun _ hx => hvK (Multiset.mem_toFinset.mpr
    (Value.mem_hiddenOf_of_childAt hch (Multiset.mem_toFinset.mp hx)))

/-- `prepend_step_in` from the premise `no_forbidden(kill(Γ, β^?), toBC(v_c))` of
    Forgettable-MutableBorrow / -ReservedLoan instead of an avoidance hypothesis. -/
private theorem prepend_step_in_nf {D : BC.DeclCtx} {Δ : TyVarCtx} {old new c c' : Value}
    {Q : PathElems} {Γ₀ : BC.LftCtx} {K : Finset Lifetime} (hw : Write c Q new c')
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, LeafCtx Γ₀ K Γ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    (hr : Read c Q old) {Γ : BC.ExtLftCtx} (hΓ : LeafCtx Γ₀ K Γ) {β : Option Lifetime}
    (hcnf : (Γ.kill β).NoForbidden c.toBC) {Y₁ : LftMultiset} {τ : BC.Value}
    (hch : Chain D Δ (Γ.kill β) Y₁ ∅ .regular c.toBC τ) :
    Chain D Δ (Γ.kill β) Y₁ ∅ .regular c'.toBC τ ∧ (Γ.kill β).NoForbidden c'.toBC := by
  have hk := LeafCtx.killCtx hΓ β
  obtain ⟨hstep, hnf'⟩ := Write.extSubtype_back_in (R := LeafCtx Γ₀ K) (fun h => h.1)
    (fun h => LeafCtx.sealCtx h) (fun h => LeafCtx.restrictCtx h _) hw hleafStep hr (Α := ∅) hk
    hcnf
  exact ⟨(Chain.of_ext (Y := ((0 : Multiset Lifetime) : LftMultiset)) hstep).append hch
    (fun γ => by simp only [LftMultiset.count_ofMultiset, Multiset.count_zero, zero_add, le_refl]),
    hnf'⟩

/-- **`ForgettableU.write_back_grow` without path avoidance** (rule change (a′)): as
    `ForgettableU.write_back_nf`, for a write adding the hidden lifetimes `S` at every node of
    the path. -/
theorem ForgettableU.write_back_grow_nf {D : BC.DeclCtx} {Δ : TyVarCtx} {old new : Value}
    {S : Multiset Lifetime} {Γ₀ : BC.LftCtx} {K : Finset Lifetime}
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, LeafCtx Γ₀ K Γ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    (hleafForget : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, LeafCtx Γ₀ K Γ → U.toFinset ⊆ K →
      ForgettableU D Δ Γ μ Α Y U inside old → ForgettableU D Δ Γ μ Α (Y + S) U inside new)
    {v out : Value} {P : PathElems} (hw : Write v P new out) (hr : Read v P old)
    (hgrow : ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read v Q c →
      Q ++ R = P → Write c R new c' → c'.hiddenOf = c.hiddenOf + S)
    (hvK : v.hiddenOf.toFinset ⊆ K)
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y U : Multiset Lifetime}
    {inside : Bool} (hΓ : Γ.exists = ∅) (hle : BC.Ctx.Le Γ₀ Γ.ctx) (hΓK : Γ.consumed ⊆ K)
    (hYK : Y.toFinset ⊆ K) (hUK : U.toFinset ⊆ K)
    (h : ForgettableU D Δ Γ μ Α Y U inside v) : ForgettableU D Δ Γ μ Α (Y + S) U inside out := by
  induction hw generalizing Γ μ Α Y U inside with
  | base hP hout =>
    subst hP hout
    have hold : old = _ := hr.det (.base rfl rfl)
    subst hold
    exact hleafForget ⟨hΓ, hle, hΓK⟩ hUK h
  | var hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | var he htv =>
      cases he
      exact .var rfl htv
    | _ => simp only [reduceCtorEq] at *
  | derefBox hv hP hout hinner ih =>
    subst hv hP hout
    have hcK := child_hiddenSub (e := .deref) rfl hvK
    cases h with
    | box he hin =>
      cases he
      exact .box rfl (ih hleafStep hleafForget (hr.after_child rfl) (grow_child rfl hgrow) hcK hΓ hle hΓK hYK hUK hin)
    | _ => simp only [reduceCtorEq] at *
  | derefMutBorrow hv hP hout hinner ih =>
    subst hv hP hout
    have hcK := child_hiddenSub (e := .deref) rfl hvK
    have hrc := hr.after_child rfl
    cases h with
    | mutBorrow he hY hcs hch hnfc hin =>
      cases he
      obtain ⟨hch', hnfc'⟩ := prepend_step_in_nf hinner hleafStep hrc ⟨hΓ, hle, hΓK⟩ hnfc hch
      refine .mutBorrow rfl hY hcs hch' hnfc'
        (ih hleafStep hleafForget hrc (grow_child rfl hgrow) hcK hΓ hle hΓK hYK hUK hin)
    | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hv hP hout hinner ih =>
    subst hv hP hout
    have hcK := child_hiddenSub (e := .cycle) rfl hvK
    cases h with
    | cyclicMutBorrow he hY hcs hch hin =>
      cases he
      have hgc := grow_child rfl hgrow (Read.base rfl rfl) rfl hinner
      refine .cyclicMutBorrow rfl hY hcs hch ?_
      have hc' := ih hleafStep hleafForget (hr.after_child rfl) (grow_child rfl hgrow) hcK hΓ hle
        hΓK (toFinset_add_subset hcK hYK) (toFinset_add_subset hcK hUK) hin
      rw [hgc]
      refine hc'.mono_budget ?_ ?_
      · exact Multiset.le_iff_count.mpr fun a => by simp only [Multiset.count_add]; omega
      · exact Multiset.le_iff_count.mpr fun a => by simp only [Multiset.count_add]; omega
    | _ => simp only [reduceCtorEq] at *
  | virtualMutLoan hv hP hout hinner ih =>
    subst hv hP hout
    have hcK := child_hiddenSub (e := .loan) rfl hvK
    cases h with
    | virtualMutLoan he hbc' hin =>
      cases he
      exact .virtualMutLoan rfl hbc' (ih hleafStep hleafForget (hr.after_child rfl) (grow_child rfl hgrow) hcK hΓ hle hΓK hYK hUK hin)
    | _ => simp only [reduceCtorEq] at *
  | fakeMutLoan hv hP hout hinner ih =>
    subst hv hP hout
    have hcK := child_hiddenSub (e := .loan) rfl hvK
    cases h with
    | fakeMutLoan he hdead hin =>
      cases he
      exact .fakeMutLoan rfl hdead (ih hleafStep hleafForget (hr.after_child rfl) (grow_child rfl hgrow) hcK hΓ hle hΓK hYK hUK hin)
    | _ => simp only [reduceCtorEq] at *
  | bot hv hP hout hinner ih =>
    subst hv hP hout
    exact .bot rfl
  | shrLoan hv hP hout hinner ih =>
    subst hv hP hout
    have hcK := child_hiddenSub (e := .loan) rfl hvK
    cases h with
    | shrLoan he hvis hin =>
      cases he
      exact .shrLoan rfl hvis (ih hleafStep hleafForget (hr.after_child rfl) (grow_child rfl hgrow) hcK hΓ hle hΓK hYK hUK hin)
    | _ => simp only [reduceCtorEq] at *
  | activatedResBorrow hv hP hout hinner ih =>
    subst hv hP hout
    have hcK := child_hiddenSub (e := .loan) rfl hvK
    cases h with
    | activatedResBorrow he hbc' hin =>
      cases he
      exact .activatedResBorrow rfl hbc' (ih hleafStep hleafForget (hr.after_child rfl) (grow_child rfl hgrow) hcK hΓ hle hΓK hYK hUK hin)
    | _ => simp only [reduceCtorEq] at *
  | resLoan hv hP hout hinner ih =>
    subst hv hP hout
    have hcK := child_hiddenSub (e := .loan) rfl hvK
    have hrc := hr.after_child rfl
    cases h with
    | resLoan he hY hcs hch hnfc hin hbc' =>
      cases he
      obtain ⟨hch', hnfc'⟩ := prepend_step_in_nf hinner hleafStep hrc ⟨hΓ, hle, hΓK⟩ hnfc hch
      exact .resLoan rfl hY hcs hch' hnfc'
        (ih hleafStep hleafForget hrc (grow_child rfl hgrow) hcK hΓ hle hΓK hYK hUK hin) hbc'
    | _ => simp only [reduceCtorEq] at *
  | activatedResLoan hv hP hout hinner ih =>
    subst hv hP hout
    have hcK := child_hiddenSub (e := .loan) rfl hvK
    cases h with
    | activatedResLoan he hnfα hloan hin =>
      cases he
      exact .activatedResLoan rfl hnfα hloan (ih hleafStep hleafForget (hr.after_child rfl) (grow_child rfl hgrow) hcK hΓ hle hΓK hYK hUK hin)
    | _ => simp only [reduceCtorEq] at *
  | ghost hv hP hout hinner ih =>
    subst hv hP hout
    have hcK := child_hiddenSub (e := .loan) rfl hvK
    cases h with
    | ghost he hin =>
      cases he
      exact .ghost rfl (ih hleafStep hleafForget (hr.after_child rfl) (grow_child rfl hgrow) hcK hΓ hle hΓK hYK hUK hin)
    | _ => simp only [reduceCtorEq] at *
  | cyclicResLoan hv hP hout hinner ih =>
    subst hv hP hout
    cases h with
    | cyclicResLoan he hbc' =>
      cases he
      exact .cyclicResLoan rfl hbc'
    | _ => simp only [reduceCtorEq] at *
  | ifThenElse hv hP hout hinner ih =>
    subst hv hP hout
    have hcK := child_hiddenSub (e := .ifThenElse) rfl hvK
    cases h with
    | ifThenElse he hin hτ =>
      cases he
      exact .ifThenElse rfl (ih hleafStep hleafForget (hr.after_child rfl) (grow_child rfl hgrow) hcK hΓ hle hΓK hYK hUK hin) hτ
    | _ => simp only [reduceCtorEq] at *
  | @fieldTuple _ _ _ c c' vs i _ _ hv hget hP hout hinner ih =>
    subst hv hP hout
    have hch : (Value.tuple vs).childAt (.field i) = some c := hget
    have hcK := child_hiddenSub hch hvK
    have hrc := hr.after_child hch
    have hhid : c'.hiddenOf = c.hiddenOf + S :=
      hgrow (Read.cons_iff.mpr ⟨_, hch, .base rfl rfl⟩) rfl hinner
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
    subst hvi
    cases h with
    | @tuple _ _ _ _ _ _ _ _ Ys Us he hlenY hsumY hfund hlenU hsumU hUs hall =>
      cases he
      have hiY : i < Ys.length := hlenY ▸ hi
      have hiU : i < Us.length := hlenU ▸ hi
      refine .tuple (Ys := Ys.set i (Ys[i] + S)) rfl (by simpa using hlenY)
        (by rw [lftBudgetSum_set_add hiY]; exact add_le_add_left hsumY S)
        (fund_set_grow hi hiY hfund hhid) (by simpa using hlenU) hsumU (uses_set_grow hUs hiY)
        (fun j hj hj' hj'' => ?_)
      by_cases hij : i = j
      · subst hij
        simp only [List.getElem_set_self]
        have hΓK' : Γ.consumed ⊆ K := hΓK
        exact ih hleafStep hleafForget hrc (grow_child hch hgrow) hcK hΓ hle hΓK'
          (subset_of_le_budget ((lftBudgetSum_ge hiY).trans hsumY) hYK)
          (subset_of_le_budget ((lftBudgetSum_ge hiU).trans hsumU) hUK) (hall i hi hiY hiU)
      · simp only [List.getElem_set_ne hij]
        exact hall j (by simpa using hj) (by simpa using hj') hj''
    | _ => simp only [reduceCtorEq] at *
  | @fieldAdt _ _ _ c c' T n cons αs τs vs ηs i _ _ hv hget hP hout hinner ih =>
    subst hv hP hout
    have hch : (Value.adt T n cons αs τs vs ηs).childAt (.field i) = some c := hget
    have hcK := child_hiddenSub hch hvK
    have hrc := hr.after_child hch
    have hhid : c'.hiddenOf = c.hiddenOf + S :=
      hgrow (Read.cons_iff.mpr ⟨_, hch, .base rfl rfl⟩) rfl hinner
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
    subst hvi
    cases h with
    | @adt _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ Γ' Ys Us he hd hcons hlenτ hn hlenvs hfold hnil hγ hγcs
        hΓ' hlenY
        hlenU hconsY hnconsY hUs hall =>
      cases he
      have hiY : i < Ys.length := hlenY ▸ hi
      have hiU : i < Us.length := hlenU ▸ hi
      have hYsK : ∀ j (hj : j < Ys.length), Ys[j].toFinset ⊆ K := by
        intro j hj
        cases cons with
        | true =>
          intro γ hγ
          exact hYK (Multiset.mem_toFinset.mpr (Multiset.mem_of_le (hconsY rfl).1
            (Multiset.mem_of_le (lftBudgetSum_ge hj) (Multiset.mem_toFinset.mp hγ))))
        | false =>
          have hjv : j < vs.length := hlenY ▸ hj
          rw [hnconsY rfl j hjv hj]
          intro γ hγ
          exact hvK (Multiset.mem_toFinset.mpr (Value.mem_hiddenOf_of_childAt
            (e := .field j) (c := vs[j]) (by simp [Value.childAt, hjv])
            (Multiset.mem_toFinset.mp hγ)))
      have hUsK : ∀ j (hj : j < Us.length), Us[j].toFinset ⊆ K := fun j hj =>
        subset_of_le_budget (hUs j hj (hlenY ▸ hlenU ▸ hj)) (hYsK j (hlenY ▸ hlenU ▸ hj))
      have hΓ'e : Γ'.exists = ∅ := by
        subst hΓ'
        simp [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend, hΓ]
      have hle' : BC.Ctx.Le Γ₀ Γ'.ctx := by
        subst hΓ'
        exact hle.trans (BC.Ctx.Le.self_extend_nil _ _)
      have hΓ'c : Γ'.consumed = Γ.consumed := by
        subst hΓ'
        simp [BC.ExtLftCtx.extendC, BC.ExtLftCtx.extend]
      refine .adt (Ys := Ys.set i (Ys[i] + S)) rfl hd hcons hlenτ hn (by simpa using hlenvs)
        hfold hnil hγ hγcs hΓ' (by simpa using hlenY) (by simpa using hlenU)
        (fun hc => ⟨by rw [lftBudgetSum_set_add hiY]; exact add_le_add_left (hconsY hc).1 S,
          (hconsY hc).2.1, fund_set_grow hi hiY (hconsY hc).2.2 hhid⟩)
        (fun hc j hj hj' => ?_) (uses_set_grow hUs hiY) (fun j hj hj' hj'' => ?_)
      · by_cases hij : i = j
        · subst hij
          simp only [List.getElem_set_self]
          rw [hhid, hnconsY hc i hi hiY]
        · simp only [List.getElem_set_ne hij]
          exact hnconsY hc j (by simpa using hj) (by simpa using hj')
      · by_cases hij : i = j
        · subst hij
          simp only [List.getElem_set_self]
          have hΓK' : (Γ'.withConsumed (if cons then Γ'.consumed else ∅)).consumed ⊆ K := by
            simp only [BC.ExtLftCtx.withConsumed]
            split
            case isTrue => exact hΓ'c ▸ hΓK
            case isFalse => exact Finset.empty_subset _
          exact ih hleafStep hleafForget hrc (grow_child hch hgrow) hcK hΓ'e hle' hΓK' (hYsK i hiY) (hUsK i hiU) (hall i hi hiY hiU)
        · simp only [List.getElem_set_ne hij]
          exact hall j (by simpa using hj) (by simpa using hj') hj''
    | _ => simp only [reduceCtorEq] at *


/-- `ForgettableU.write_back_grow` at `U = Y`: the binding budget, unchanged by the write, is
    raised to the grown funding budget. -/
theorem Forgettable.write_back_grow {D : BC.DeclCtx} {Δ : TyVarCtx} {old new : Value}
    {S : Multiset Lifetime} {Γ₀ : BC.LftCtx} {K : Finset Lifetime}
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, LeafCtx Γ₀ K Γ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    (hleafForget : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, LeafCtx Γ₀ K Γ → U.toFinset ⊆ K → Γ.NoForbidden old.toBC →
      ForgettableU D Δ Γ μ Α Y U inside old → ForgettableU D Δ Γ μ Α (Y + S) U inside new)
    {v out : Value} {P : PathElems} (hw : Write v P new out) (hr : Read v P old)
    (hgrow : ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read v Q c →
      Q ++ R = P → Write c R new c' → c'.hiddenOf = c.hiddenOf + S)
    (hpath : ∀ {Q : PathElems} {c : Value} {R : PathElems}, Read v Q c → Q ++ R = P → Q ≠ [] →
      c.toBC.lifetimes ∩ K = ∅)
    (hvK : v.hiddenOf.toFinset ⊆ K)
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}
    {inside : Bool} (hΓ : Γ.exists = ∅) (hle : BC.Ctx.Le Γ₀ Γ.ctx) (hΓK : Γ.consumed ⊆ K)
    (hYK : Y.toFinset ⊆ K) (hnf : Γ.NoForbidden v.toBC)
    (h : Forgettable D Δ Γ μ Α Y inside v) : Forgettable D Δ Γ μ Α (Y + S) inside out :=
  (ForgettableU.write_back_grow hleafStep hleafForget hw hr hgrow hpath hvK hΓ hle hΓK hYK hYK hnf
    h).mono_budget le_rfl (Multiset.le_add_right _ _)

/-- **A node typed by HasType-Bot above a write with growing hidden lifetimes** (P3): as
    `HasTypeY.bot_write_back`, with the forgettability written back by
    `ForgettableU.write_back_grow`; the funding budget grows by `S`, the binding budget (hence
    the chain and its binders `Y₁ ⊎ X ⊆ U`) is unchanged. -/
theorem HasTypeY.bot_write_back_grow {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {old new : Value} {S : Multiset Lifetime} {Γ₀ : BC.LftCtx} {K : Finset Lifetime}
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, LeafCtx Γ₀ K Γ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    (hleafForget : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, LeafCtx Γ₀ K Γ → U.toFinset ⊆ K → Γ.NoForbidden old.toBC →
      ForgettableU D Δ Γ μ Α Y U inside old → ForgettableU D Δ Γ μ Α (Y + S) U inside new)
    {u u' : Value} {Q : PathElems} (hwf : u.WeakWellFormed D Δ) (hr : Read u Q old)
    (hw : Write u Q new u')
    (hgrow : ∀ {Q' : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read u Q' c →
      Q' ++ R = Q → Write c R new c' → c'.hiddenOf = c.hiddenOf + S)
    (hpath : ∀ {Q' : PathElems} {c : Value} {R : PathElems}, Read u Q' c → Q' ++ R = Q →
      Q' ≠ [] → c.toBC.lifetimes ∩ K = ∅)
    (huK : u.hiddenOf.toFinset ⊆ K)
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U Y₁ : Multiset Lifetime} {τ_b τ' : BC.Value}
    {X : Finset Lifetime} (hΓ : Γ.exists = ∅) (hle : BC.Ctx.Le Γ₀ Γ.ctx) (hΓK : Γ.consumed ⊆ K)
    (hY : Y₁ + X.val ≤ U) (hYh : Y₁ + X.val ≤ u.hiddenOf)
    (hc : (Y₁ + X.val).toFinset ∩ Γ.consumed = ∅)
    (hch : Chain D Δ Γ Y₁ Α .regular u.toBC τ')
    (hxf : BC.ExtForgettable D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) none Α false τ')
    (hcompat : BC.Compat D τ' τ_b)
    (hf : Forgettable₀ D Δ (.ext Γ.ctx) Α false u) (hct : CompatType D u τ_b)
    (hnf : Γ.NoForbidden u.toBC) :
    HasTypeY D Δ Γ Α (Y + S) U u' (.bot τ_b) := by
  obtain ⟨hstep, hnf'⟩ := Write.extSubtype_back_in (R := LeafCtx Γ₀ K) (fun h => h.1)
    (fun h => LeafCtx.sealCtx h) (fun h => LeafCtx.restrictCtx h _) hw hleafStep hr (Α := Α) ⟨hΓ, hle, hΓK⟩ hnf
  have hch' : Chain D Δ Γ Y₁ Α .regular u'.toBC τ' :=
    (Chain.of_ext (Y := ((0 : Multiset Lifetime) : LftMultiset)) hstep).append hch
      (fun γ => by simp only [LftMultiset.count_ofMultiset, Multiset.count_zero, zero_add, le_refl])
  have hhid : u'.hiddenOf = u.hiddenOf + S := hgrow (.base rfl rfl) rfl hw
  have hf' : ForgettableU D Δ (.ext Γ.ctx) none Α (u.hiddenOf + S) u.hiddenOf false u' :=
    ForgettableU.write_back_grow hleafStep hleafForget hw hr hgrow hpath huK rfl hle
      (by simp [BC.ExtLftCtx.ext]) huK huK (BC.ExtLftCtx.noForbidden_ext _ _) hf
  have hct' : CompatType D u' τ_b :=
    (hstep.toCompatRec_target hD hwf.toBC hwf.toBC_closed).trans hct
  refine .bot rfl hY (hYh.trans (by rw [hhid]; exact Multiset.le_add_right _ _)) hc hch' hxf
    hcompat ?_ hct' hnf'
  show ForgettableU D Δ _ none Α u'.hiddenOf u'.hiddenOf false u'
  rw [hhid]
  exact hf'.mono_budget le_rfl (Multiset.le_add_right _ _)

/-- **Positional write-back from the leaf step, with growing hidden lifetimes** (P3): the
    growth form of `HasType.write_back_of_step`. A write adding the hidden lifetimes `S` at
    every node of the path keeps `has_type`: the funding grows by `S` along the path
    (`HasTypeY.write_back_grow`), and the binding budget, unchanged below, is raised to the new
    root budget `hidden(out) = hidden(v) ⊎ S` at the root. When `v` and `out` have
    pairwise-distinct hidden lists, `Write.hiddenOf_grow_path` provides `hgrow` with
    `S = hidden(new) ∖ hidden(old)`. The leaf hypotheses are needed only in the contexts the
    write-back reaches (`LeafCtx Γ hidden(v)`), where `BCOriginStep.leafStep` provides
    `hleafStep` from a BC-origin step whose smaller endpoint avoids `hidden(v)`. -/
theorem HasType.write_back_grow_of_step {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {old new : Value} {S : Multiset Lifetime} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value}
    (hleaf : ∀ {Γ' : BC.ExtLftCtx} {Α' : BC.LftSet} {Y U : Multiset Lifetime} {τ' : BC.Value},
      LeafCtx Γ v.hiddenOf.toFinset Γ' → Y.toFinset ⊆ v.hiddenOf.toFinset →
        U.toFinset ⊆ v.hiddenOf.toFinset → U ≤ Y →
        HasTypeY D Δ Γ' Α' Y U old τ' →
        HasTypeY D Δ Γ' Α' (Y + S) U new τ')
    (hleafStep : ∀ {Γ' : BC.ExtLftCtx} {Α' : BC.LftSet}, LeafCtx Γ v.hiddenOf.toFinset Γ' →
      Γ'.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ' Α' .regular new.toBC old.toBC ∧ Γ'.NoForbidden new.toBC)
    (hleafForget : ∀ {Γ' : BC.ExtLftCtx} {μ : Option Lifetime} {Α' : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, LeafCtx Γ v.hiddenOf.toFinset Γ' →
      U.toFinset ⊆ v.hiddenOf.toFinset →
      Γ'.NoForbidden old.toBC →
      ForgettableU D Δ Γ' μ Α' Y U inside old → ForgettableU D Δ Γ' μ Α' (Y + S) U inside new)
    (hwf : v.WeakWellFormed D Δ) (h : HasType D Δ Γ Α v τ) {P : PathElems} {out : Value}
    (hr : Read v P old) (hw : Write v P new out)
    (hgrow : ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read v Q c →
      Q ++ R = P → Write c R new c' → c'.hiddenOf = c.hiddenOf + S)
    (hpath : ∀ {Q : PathElems} {c : Value} {R : PathElems}, Read v Q c → Q ++ R = P → Q ≠ [] →
      c.toBC.lifetimes ∩ v.hiddenOf.toFinset = ∅) : HasType D Δ Γ Α out τ := by
  have hroot : out.hiddenOf = v.hiddenOf + S := hgrow (.base rfl rfl) rfl hw
  have hY : HasTypeY D Δ (.ext Γ) Α (v.hiddenOf + S) v.hiddenOf out τ :=
    HasTypeY.write_back_grow (K := v.hiddenOf.toFinset)
      (Ok := fun u Q => u.WeakWellFormed D Δ ∧ u.hiddenOf.toFinset ⊆ v.hiddenOf.toFinset ∧
        (∀ {Q' : PathElems} {c : Value} {R : PathElems}, Read u Q' c → Q' ++ R = Q → Q' ≠ [] →
          c.toBC.lifetimes ∩ v.hiddenOf.toFinset = ∅) ∧
        (∀ {Q' : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read u Q' c →
          Q' ++ R = Q → Write c R new c' → c'.hiddenOf = c.hiddenOf + S))
      hleaf
      (fun hok hch => ⟨hok.1.read (Read.cons_iff.mpr ⟨_, hch, .base rfl rfl⟩),
        (write_back_child hch hok.2.2.1 hok.2.1).2.1, (write_back_child hch hok.2.2.1 hok.2.1).1,
        grow_child hch hok.2.2.2⟩)
      (fun hok _ hw' => hok.2.2.2 (.base rfl rfl) rfl hw')
      (fun _ hr' hw' _ hΓ hnf => Write.extSubtype_back_in (R := LeafCtx Γ v.hiddenOf.toFinset)
        (fun h => h.1) (fun h => LeafCtx.sealCtx h) (fun h => LeafCtx.restrictCtx h _) hw' hleafStep hr' hΓ hnf)
      (fun hok hr' hw' _ hΓ _ _ hY hYh hc hch hxf hcompat hf hct hnf =>
        HasTypeY.bot_write_back_grow hD hleafStep hleafForget hok.1 hr' hw' hok.2.2.2 hok.2.2.1
          hok.2.1 hΓ.1 hΓ.2.1 hΓ.2.2 hY hYh hc hch hxf hcompat hf hct hnf)
      h rfl (BC.Ctx.Le.refl _) (by simp [BC.ExtLftCtx.ext]) subset_rfl subset_rfl le_rfl
      subset_rfl
      ⟨hwf, subset_rfl, hpath, hgrow⟩
      hr hw
  unfold HasType
  rw [hroot]
  exact hY.mono_budget le_rfl (Multiset.le_add_right _ _)

/-- `HasTypeY.bot_write_back_grow` through `ForgettableU.write_back_grow_nf`: no avoidance
    hypothesis on the nodes below the re-typed node. -/
theorem HasTypeY.bot_write_back_grow_nf {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {old new : Value} {S : Multiset Lifetime} {Γ₀ : BC.LftCtx} {K : Finset Lifetime}
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, LeafCtx Γ₀ K Γ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    (hleafForget : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, LeafCtx Γ₀ K Γ → U.toFinset ⊆ K →
      ForgettableU D Δ Γ μ Α Y U inside old → ForgettableU D Δ Γ μ Α (Y + S) U inside new)
    {u u' : Value} {Q : PathElems} (hwf : u.WeakWellFormed D Δ) (hr : Read u Q old)
    (hw : Write u Q new u')
    (hgrow : ∀ {Q' : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read u Q' c →
      Q' ++ R = Q → Write c R new c' → c'.hiddenOf = c.hiddenOf + S)
    (huK : u.hiddenOf.toFinset ⊆ K)
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U Y₁ : Multiset Lifetime} {τ_b τ' : BC.Value}
    {X : Finset Lifetime} (hΓ : Γ.exists = ∅) (hle : BC.Ctx.Le Γ₀ Γ.ctx)
    (hΓK : Γ.consumed ⊆ K) (hY : Y₁ + X.val ≤ U) (hYh : Y₁ + X.val ≤ u.hiddenOf)
    (hc : (Y₁ + X.val).toFinset ∩ Γ.consumed = ∅)
    (hch : Chain D Δ Γ Y₁ Α .regular u.toBC τ')
    (hxf : BC.ExtForgettable D Δ.toBC (Γ.withExists (Γ.exists ∪ X)) none Α false τ')
    (hcompat : BC.Compat D τ' τ_b)
    (hf : Forgettable₀ D Δ (.ext Γ.ctx) Α false u) (hct : CompatType D u τ_b)
    (hnf : Γ.NoForbidden u.toBC) :
    HasTypeY D Δ Γ Α (Y + S) U u' (.bot τ_b) := by
  obtain ⟨hstep, hnf'⟩ := Write.extSubtype_back_in (R := LeafCtx Γ₀ K) (fun h => h.1)
    (fun h => LeafCtx.sealCtx h) (fun h => LeafCtx.restrictCtx h _) hw hleafStep hr (Α := Α)
    ⟨hΓ, hle, hΓK⟩ hnf
  have hch' : Chain D Δ Γ Y₁ Α .regular u'.toBC τ' :=
    (Chain.of_ext (Y := ((0 : Multiset Lifetime) : LftMultiset)) hstep).append hch
      (fun γ => by simp only [LftMultiset.count_ofMultiset, Multiset.count_zero, zero_add, le_refl])
  have hhid : u'.hiddenOf = u.hiddenOf + S := hgrow (.base rfl rfl) rfl hw
  have hf' : ForgettableU D Δ (.ext Γ.ctx) none Α (u.hiddenOf + S) u.hiddenOf false u' :=
    ForgettableU.write_back_grow_nf hleafStep hleafForget hw hr hgrow huK rfl hle
      (by simp [BC.ExtLftCtx.ext]) huK huK hf
  have hct' : CompatType D u' τ_b :=
    (hstep.toCompatRec_target hD hwf.toBC hwf.toBC_closed).trans hct
  refine .bot rfl hY (hYh.trans (by rw [hhid]; exact Multiset.le_add_right _ _)) hc hch' hxf
    hcompat ?_ hct' hnf'
  show ForgettableU D Δ _ none Α u'.hiddenOf u'.hiddenOf false u'
  rw [hhid]
  exact hf'.mono_budget le_rfl (Multiset.le_add_right _ _)

/-- **`HasType.write_back_grow_of_step` without path avoidance** (rule change (a′)): the
    nodes typed by HasType check their images themselves, and below a node typed by
    HasType-Bot the forgettability is written back by `ForgettableU.write_back_grow_nf`. The
    leaf forgettability transport `hleafForget` is asked without an avoidance hypothesis. -/
theorem HasType.write_back_grow_of_step_nf {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {old new : Value} {S : Multiset Lifetime} {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value}
    {τ : BC.Value}
    (hleaf : ∀ {Γ' : BC.ExtLftCtx} {Α' : BC.LftSet} {Y U : Multiset Lifetime} {τ' : BC.Value},
      LeafCtx Γ v.hiddenOf.toFinset Γ' → Y.toFinset ⊆ v.hiddenOf.toFinset →
        U.toFinset ⊆ v.hiddenOf.toFinset → U ≤ Y →
        HasTypeY D Δ Γ' Α' Y U old τ' →
        HasTypeY D Δ Γ' Α' (Y + S) U new τ')
    (hleafStep : ∀ {Γ' : BC.ExtLftCtx} {Α' : BC.LftSet}, LeafCtx Γ v.hiddenOf.toFinset Γ' →
      Γ'.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ' Α' .regular new.toBC old.toBC ∧ Γ'.NoForbidden new.toBC)
    (hleafForget : ∀ {Γ' : BC.ExtLftCtx} {μ : Option Lifetime} {Α' : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, LeafCtx Γ v.hiddenOf.toFinset Γ' →
      U.toFinset ⊆ v.hiddenOf.toFinset →
      ForgettableU D Δ Γ' μ Α' Y U inside old → ForgettableU D Δ Γ' μ Α' (Y + S) U inside new)
    (hwf : v.WeakWellFormed D Δ) (h : HasType D Δ Γ Α v τ) {P : PathElems} {out : Value}
    (hr : Read v P old) (hw : Write v P new out)
    (hgrow : ∀ {Q : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read v Q c →
      Q ++ R = P → Write c R new c' → c'.hiddenOf = c.hiddenOf + S) :
    HasType D Δ Γ Α out τ := by
  have hroot : out.hiddenOf = v.hiddenOf + S := hgrow (.base rfl rfl) rfl hw
  have hY : HasTypeY D Δ (.ext Γ) Α (v.hiddenOf + S) v.hiddenOf out τ :=
    HasTypeY.write_back_grow (K := v.hiddenOf.toFinset)
      (Ok := fun u Q => u.WeakWellFormed D Δ ∧ u.hiddenOf.toFinset ⊆ v.hiddenOf.toFinset ∧
        (∀ {Q' : PathElems} {c : Value} {R : PathElems} {c' : Value}, Read u Q' c →
          Q' ++ R = Q → Write c R new c' → c'.hiddenOf = c.hiddenOf + S))
      hleaf
      (fun hok hch => ⟨hok.1.read (Read.cons_iff.mpr ⟨_, hch, .base rfl rfl⟩),
        child_hiddenSub hch hok.2.1, grow_child hch hok.2.2⟩)
      (fun hok _ hw' => hok.2.2 (.base rfl rfl) rfl hw')
      (fun _ hr' hw' _ hΓ hnf => Write.extSubtype_back_in (R := LeafCtx Γ v.hiddenOf.toFinset)
        (fun h => h.1) (fun h => LeafCtx.sealCtx h) (fun h => LeafCtx.restrictCtx h _) hw'
        hleafStep hr' hΓ hnf)
      (fun hok hr' hw' _ hΓ _ _ hY hYh hc hch hxf hcompat hf hct hnf =>
        HasTypeY.bot_write_back_grow_nf hD hleafStep hleafForget hok.1 hr' hw' hok.2.2 hok.2.1
          hΓ.1 hΓ.2.1 hΓ.2.2 hY hYh hc hch hxf hcompat hf hct hnf)
      h rfl (BC.Ctx.Le.refl _) (by simp [BC.ExtLftCtx.ext]) subset_rfl subset_rfl le_rfl
      subset_rfl
      ⟨hwf, subset_rfl, hgrow⟩
      hr hw
  unfold HasType
  rw [hroot]
  exact hY.mono_budget le_rfl (Multiset.le_add_right _ _)

/-- **The leaf of a growth write-back from a step** (the growth form of
    `HasTypeY.leaf_of_step`): a value typed only by HasType-Exact, -Tail and -Bot keeps its
    typing when replaced by a value whose image is a step below its own, whose hidden
    lifetimes grow by `S` (`hS`, with the non-own part bounded, `hown`), and whose
    forgettability follows from the replaced value's at the funding budget raised by `S`. -/
theorem HasTypeY.leaf_of_step_grow {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {old new : Value} {S : Multiset Lifetime} (hwf : old.WeakWellFormed D Δ)
    (hS : new.hiddenOf = old.hiddenOf + S)
    (hown : new.hiddenOf - (new.own : Multiset Lifetime) ≤
      old.hiddenOf - (old.own : Multiset Lifetime) + S)
    (hns : old.NoStructuralTyping)
    (hleafStep : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet}, Γ.exists = ∅ →
      Γ.NoForbidden old.toBC →
      BC.ExtSubtype D Δ.toBC Γ Α .regular new.toBC old.toBC ∧ Γ.NoForbidden new.toBC)
    (hleafForget : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet}
      {Y U : Multiset Lifetime} {inside : Bool}, Γ.exists = ∅ →
      ForgettableU D Δ Γ μ Α Y U inside old → ForgettableU D Δ Γ μ Α (Y + S) U inside new)
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y U : Multiset Lifetime} {τ : BC.Value}
    (hΓ : Γ.exists = ∅) (h : HasTypeY D Δ Γ Α Y U old τ) :
    HasTypeY D Δ Γ Α (Y + S) U new τ := by
  generalize hv : old = v at h
  induction h with
  | @exact _ _ Yn _ _ _ htgt hY hnf =>
    subst hv htgt
    obtain ⟨hst, hnf'⟩ := hleafStep hΓ hnf
    have hY' : new.hiddenOf - (new.own : Multiset Lifetime) ≤ Yn + S :=
      hown.trans (add_le_add_left hY S)
    exact .tail (Y₂ := 0) (U₁ := 0) (.exact rfl hY' hnf') (Chain.of_ext hst) (by simp)
      (by rw [add_zero]; exact Multiset.zero_le _) (Multiset.zero_le _) (by simp) (by simp) hnf
  | tail _ hch hY hU hU₁ hbind hcons hnf ih =>
    subst hv
    refine .tail (ih hΓ rfl) hch ?_ hU (hU₁.trans (Multiset.le_add_right _ _)) (fun hne => ?_)
      hcons hnf
    · rw [add_right_comm]
      exact add_le_add_left hY S
    · obtain ⟨ηs, hb, _⟩ := hbind hne
      exact (Value.NoStructuralTyping.not_bindable hns hb).elim
  | tuple hsrc =>
    subst hv hsrc
    exact hns.elim
  | cons hsrc =>
    subst hv hsrc
    exact hns.elim
  | fold hsrc =>
    subst hv hsrc
    exact hns.elim
  | cyclicMutBorrow hsrc =>
    subst hv hsrc
    exact hns.elim
  | mutBorrow hsrc =>
    subst hv hsrc
    exact hns.elim
  | resLoan hsrc =>
    subst hv hsrc
    exact hns.elim
  | shrLoanHidden hsrc =>
    subst hv hsrc
    exact hns.elim
  | ghost hsrc =>
    subst hv hsrc
    exact hns.elim
  | box hsrc =>
    subst hv hsrc
    exact hns.elim
  | @bot Γn _ Yn Un _ _ _ _ _ _ htgt hY hYh hc hch hxf hcompat hf hct hnf =>
    subst hv htgt
    refine HasTypeY.bot_write_back_grow_nf (Γ₀ := Γn.ctx)
      (K := Γn.consumed ∪ (Yn + Un + old.hiddenOf).toFinset) hD
      (fun h hnf => hleafStep h.1 hnf) (fun h _ hf => hleafForget h.1 hf) hwf (.base rfl rfl)
      (.base rfl rfl) ?_
      (fun γ hγ => Finset.mem_union_right _ (Multiset.mem_toFinset.mpr
        (Multiset.mem_add.mpr (Or.inr (Multiset.mem_toFinset.mp hγ)))))
      hΓ (BC.Ctx.Le.refl _) Finset.subset_union_left hY hYh hc hch hxf hcompat hf hct hnf
    intro Q c R c' hrc hQR hwc
    obtain ⟨hQ, hR⟩ := List.append_eq_nil_iff.mp hQR
    subst hQ hR
    have hc₀ : c = old := hrc.det (.base rfl rfl)
    subst hc₀
    have hc₁ : c' = new := hwc.det (.base rfl rfl)
    subst hc₁
    exact hS
  | ifThenElseTrue hsrc =>
    subst hv hsrc
    exact hns.elim
  | ifThenElseFalse hsrc =>
    subst hv hsrc
    exact hns.elim

end WriteBackGrow

end BorrowCheck.LLBCA

end
