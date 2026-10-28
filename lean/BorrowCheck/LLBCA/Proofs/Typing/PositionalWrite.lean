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

/-- A write below the root keeps the list held by the root. -/
theorem Write.own_eq_of_ne_nil {source new out : Value} {P : PathElems}
    (h : Write source P new out) (hP : P ≠ []) : out.own = source.own := by
  cases h with
  | base hP' _ => exact absurd hP' hP
  | var hv _ hout _ | derefBox hv _ hout _ | derefMutBorrow hv _ hout _
  | cyclicMutBorrow hv _ hout _ | virtualMutLoan hv _ hout _ | fakeMutLoan hv _ hout _
  | bot hv _ hout _ | shrLoan hv _ hout _ | activatedResBorrow hv _ hout _
  | resLoan hv _ hout _ | activatedResLoan hv _ hout _ | ghost hv _ hout _
  | cyclicResLoan hv _ hout _ | ifThenElse hv _ hout _ | fieldTuple hv _ _ hout _ =>
      subst source out
      rfl
  | fieldAdt hv _ _ hout _ =>
      subst source out
      exact Value.own_adt_congr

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

/-- **A positional typing survives a larger budget** (every rule bounds its budgets from
    above). -/
theorem HasTypeY.mono_budget {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {Y Y' : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y v τ) (hY : Y ≤ Y') : HasTypeY D Δ Γ Α Y' v τ := by
  induction h generalizing Y' with
  | exact htgt hY₀ hnf => exact .exact htgt (hY₀.trans hY) hnf
  | tail h₁ hch hY₀ hcons hnf _ => exact .tail h₁ hch (hY₀.trans hY) hcons hnf
  | tuple hsrc htgt hlen hlenY hsum hfund hcomp _ =>
    exact .tuple hsrc htgt hlen hlenY (hsum.trans hY) hfund hcomp
  | cons hsrc htgt hlen hlenY hsum hfund hcomp _ =>
    exact .cons hsrc htgt hlen hlenY (hsum.trans hY) hfund hcomp
  | mutBorrow hsrc htgt hge hnf hp hnfp hnfp' hYc hdisj hcont _ =>
    exact .mutBorrow hsrc htgt hge hnf hp hnfp hnfp' (hYc.trans hY) hdisj hcont
  | resLoan hsrc htgt hge hle hnf hp hf hnfp hnfp' hnff hnff' hYc hdisj hcont _ =>
    exact .resLoan hsrc htgt hge hle hnf hp hf hnfp hnfp' hnff hnff' (hYc.trans hY) hdisj hcont
  | shrLoanHidden hsrc _ ih => exact .shrLoanHidden hsrc (ih hY)
  | ghost hsrc _ ih => exact .ghost hsrc (ih hY)
  | box hsrc htgt _ ih => exact .box hsrc htgt (ih hY)
  | bot htgt hX hXc hxf hf hct hnf =>
    exact .bot htgt (hX.trans hY) hXc hxf (hf.mono_budget hY) hct
      hnf
  | ifThenElseTrue hsrc htgt hYv hdisj hnf hcont _ =>
    exact .ifThenElseTrue hsrc htgt (hYv.trans hY) hdisj hnf hcont
  | ifThenElseFalse hsrc htgt hYv hdisj hnf hcont _ =>
    exact .ifThenElseFalse hsrc htgt (hYv.trans hY) hdisj hnf hcont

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

section WriteCongr

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Ok : Value → PathElems → Prop} {old new : Value}

/-- At the end of the path, the transport is the leaf hypothesis; otherwise it is the
    transport below the root. -/
private theorem HasTypeY.write_congr_leafOr
    (hleaf : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y : Multiset Lifetime} {τ : BC.Value},
      HasTypeY D Δ Γ Α Y old τ → HasTypeY D Δ Γ Α Y new τ)
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y : Multiset Lifetime} {c : Value} {τ : BC.Value}
    (hc : HasTypeY D Δ Γ Α Y c τ)
    (ih : ∀ {Q : PathElems} {out : Value}, Ok c Q → Read c Q old → Write c Q new out →
      Q ≠ [] → HasTypeY D Δ Γ Α Y out τ)
    {Q : PathElems} {out : Value} (hok : Ok c Q) (hr : Read c Q old)
    (hw : Write c Q new out) : HasTypeY D Δ Γ Α Y out τ := by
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

private theorem HasTypeY.write_congr_aux
    (hbc : new.toBC = old.toBC) (hadt : new.hiddenAdt = old.hiddenAdt)
    (hret : new.retained = old.retained)
    (hleaf : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y : Multiset Lifetime} {τ : BC.Value},
      HasTypeY D Δ Γ Α Y old τ → HasTypeY D Δ Γ Α Y new τ)
    (hstep : ∀ {u c : Value} {e : PathElem} {Q : PathElems}, Ok u (e :: Q) →
      u.childAt e = some c → Ok c Q)
    (hforget : ∀ {u u' : Value} {Q : PathElems} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y : Multiset Lifetime}, Ok u Q → Read u Q old → Write u Q new u' →
      Forgettable D Δ Γ none Α Y false u → Forgettable D Δ Γ none Α Y false u')
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y v τ) :
    ∀ {P : PathElems} {out : Value}, Ok v P → Read v P old → Write v P new out → P ≠ [] →
      HasTypeY D Δ Γ Α Y out τ := by
  induction h with
  | exact htgt hY hnf =>
    intro P out _ hr hw hP
    have hbc' := hw.toBC_congr hr hbc
    refine .exact (htgt.trans hbc'.symm) ?_ (hbc' ▸ hnf)
    rw [hw.hiddenOf_congr hr hadt hret, hw.own_eq_of_ne_nil hP]
    exact hY
  | tail _ hch hY hcons hnf ih =>
    intro P out hok hr hw hP
    exact .tail (ih hok hr hw hP) hch hY hcons hnf
  | @tuple Γ Α Y _ _ vs τs Ys hsrc htgt hlen hlenY hsum hfund hcomp ih =>
    intro P out hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨i, c, c', rfl, hc, rfl, hwc⟩ := Write.inv_tuple hw
    have hch : (Value.tuple vs).childAt (.field i) = some c := hc
    have hrc := hr.after_child hch
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hc
    subst hvi
    have hhid : c'.hiddenOf = vs[i].hiddenOf := hwc.hiddenOf_congr hrc hadt hret
    refine .tuple rfl htgt (by simpa using hlen) (by simpa using hlenY) hsum
      (fun j hj hj' => ?_) (fun j hj hj' hj'' => ?_)
    · refine getElem_set_cases hj (fun w => w.hiddenOf ≤ Ys[j]) (fun hij => ?_)
        (fun _ => hfund j (by simpa using hj) hj')
      subst hij
      rw [hhid]
      exact hfund i hi hj'
    · refine getElem_set_cases hj
        (fun w => HasTypeY D Δ (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Ys j).toFinset))
          Α Ys[j] w τs[j]) (fun hij => ?_) (fun _ => hcomp j (by simpa using hj) hj' hj'')
      subst hij
      exact HasTypeY.write_congr_leafOr hleaf (hcomp i hi hj' hj'')
        (fun hok' hr' hw' hQ' => ih i hi hj' hj'' hok' hr' hw' hQ') (hstep hok hch) hrc hwc
  | @cons Γ Α Y _ _ T n αs? τs υs ηs τs' Ys hsrc htgt hlen hlenY hsum hfund hcomp ih =>
    intro P out hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨i, c, c', rfl, hc, rfl, hwc⟩ := Write.inv_adt hw
    have hch : (Value.adt T n true αs? τs υs ηs).childAt (.field i) = some c := hc
    have hrc := hr.after_child hch
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hc
    subst hvi
    have hhid : c'.hiddenOf = υs[i].hiddenOf := hwc.hiddenOf_congr hrc hadt hret
    refine .cons rfl htgt (by simpa using hlen) (by simpa using hlenY) hsum
      (fun j hj hj' => ?_) (fun j hj hj' hj'' => ?_)
    · refine getElem_set_cases hj (fun w => w.hiddenOf ≤ Ys[j]) (fun hij => ?_)
        (fun _ => hfund j (by simpa using hj) hj')
      subst hij
      rw [hhid]
      exact hfund i hi hj'
    · refine getElem_set_cases hj
        (fun w => HasTypeY D Δ (Γ.withConsumed (Γ.consumed ∪ (lftBudgetSumExcept Ys j).toFinset))
          Α Ys[j] w τs'[j]) (fun hij => ?_) (fun _ => hcomp j (by simpa using hj) hj' hj'')
      subst hij
      exact HasTypeY.write_congr_leafOr hleaf (hcomp i hi hj' hj'')
        (fun hok' hr' hw' hQ' => ih i hi hj' hj'' hok' hr' hw' hQ') (hstep hok hch) hrc hwc
  | @mutBorrow _ _ _ _ _ _ ℓ α₀ α _ τ_p_0 τ_p _ _ v_c hsrc htgt hge hnf hp hnfp hnfp' hYc hdisj
      hcont ih =>
    intro P out hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_mutBorrow hw
    have hch : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).childAt .deref = some v_c := rfl
    exact .mutBorrow rfl htgt hge hnf hp hnfp hnfp' hYc hdisj
      (HasTypeY.write_congr_leafOr hleaf hcont ih (hstep hok hch) (hr.after_child hch) hwc)
  | @resLoan _ _ _ _ _ _ ℓ α₀ β₀ α _ β _ vis τ_p _ _ τ_f _ τ_s v_c hsrc htgt hge hle hnf hp hf
      hnfp hnfp' hnff hnff' hYc hdisj hcont ih =>
    intro P out hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_resLoan hw
    have hch : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τ_s).childAt .loan = some v_c :=
      rfl
    exact .resLoan rfl htgt hge hle hnf hp hf hnfp hnfp' hnff hnff' hYc hdisj
      (HasTypeY.write_congr_leafOr hleaf hcont ih (hstep hok hch) (hr.after_child hch) hwc)
  | @shrLoanHidden _ _ _ _ v_c _ ℓ α hsrc hcont ih =>
    intro P out hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_shrLoan hw
    have hch : (Value.shrLoan false ℓ α v_c).childAt .loan = some v_c := rfl
    exact .shrLoanHidden rfl
      (HasTypeY.write_congr_leafOr hleaf hcont ih (hstep hok hch) (hr.after_child hch) hwc)
  | @ghost _ _ _ _ v_c _ ηs hsrc hcont ih =>
    intro P out hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_ghost hw
    have hch : (Value.ghost v_c ηs).childAt .loan = some v_c := rfl
    exact .ghost rfl
      (HasTypeY.write_congr_leafOr hleaf hcont ih (hstep hok hch) (hr.after_child hch) hwc)
  | @box _ _ _ _ v_c _ _ hsrc htgt hcont ih =>
    intro P out hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_box hw
    have hch : (Value.box v_c).childAt .deref = some v_c := rfl
    exact .box rfl htgt
      (HasTypeY.write_congr_leafOr hleaf hcont ih (hstep hok hch) (hr.after_child hch) hwc)
  | bot htgt hX hXc hxf hf hct hnf =>
    intro P out hok hr hw _
    have hbc' := hw.toBC_congr hr hbc
    refine .bot htgt hX hXc (hbc' ▸ hxf) (hforget hok hr hw hf) ?_ (hbc' ▸ hnf)
    unfold CompatType at hct ⊢
    rw [hbc']
    exact hct
  | @ifThenElseTrue _ _ _ _ _ v_c _ τ_i_0 τ _ s hsrc htgt hYv hdisj hnf hcont ih =>
    intro P out hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_ifThenElse hw
    have hch : (Value.ifThenElse s true v_c τ_i_0 τ).childAt .ifThenElse = some v_c := rfl
    exact .ifThenElseTrue rfl htgt hYv hdisj hnf
      (HasTypeY.write_congr_leafOr hleaf hcont ih (hstep hok hch) (hr.after_child hch) hwc)
  | @ifThenElseFalse _ _ _ _ _ v_c _ τ_i_0 τ _ s hsrc htgt hYv hdisj hnf hcont ih =>
    intro P out hok hr hw hP
    subst hsrc
    obtain ⟨e, Q, rfl⟩ := List.exists_cons_of_ne_nil hP
    obtain ⟨c', rfl, rfl, hwc⟩ := Write.inv_ifThenElse hw
    have hch : (Value.ifThenElse s false v_c τ_i_0 τ).childAt .ifThenElse = some v_c := rfl
    exact .ifThenElseFalse rfl htgt hYv hdisj hnf
      (HasTypeY.write_congr_leafOr hleaf hcont ih (hstep hok hch) (hr.after_child hch) hwc)

/-- **Positional typing along a write keeping images and hidden lifetimes.** A write of `new`
    over `old` at the end of a path satisfying a predicate `Ok` closed under stepping into the
    child keeps the positional typing when `new` has the BC image and the hidden lifetimes of
    `old`, every typing of `old` is one of `new` (the leaf), and the LLBCα forgettability of
    every node on the path is transported (HasType-Bot at a node above the leaf). The
    structural rules descend into the child on the path; HasType-Exact above the leaf keeps
    the image, the hidden lifetimes and the list `own(·)` of the node. -/
theorem HasTypeY.write_congr
    (hbc : new.toBC = old.toBC) (hadt : new.hiddenAdt = old.hiddenAdt)
    (hret : new.retained = old.retained)
    (hleaf : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y : Multiset Lifetime} {τ : BC.Value},
      HasTypeY D Δ Γ Α Y old τ → HasTypeY D Δ Γ Α Y new τ)
    (hstep : ∀ {u c : Value} {e : PathElem} {Q : PathElems}, Ok u (e :: Q) →
      u.childAt e = some c → Ok c Q)
    (hforget : ∀ {u u' : Value} {Q : PathElems} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y : Multiset Lifetime}, Ok u Q → Read u Q old → Write u Q new u' →
      Forgettable D Δ Γ none Α Y false u → Forgettable D Δ Γ none Α Y false u')
    {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y : Multiset Lifetime} {v : Value} {τ : BC.Value}
    (h : HasTypeY D Δ Γ Α Y v τ) {P : PathElems} {out : Value} (hok : Ok v P)
    (hr : Read v P old) (hw : Write v P new out) : HasTypeY D Δ Γ Α Y out τ :=
  HasTypeY.write_congr_leafOr hleaf h
    (fun hok' hr' hw' hP' =>
      HasTypeY.write_congr_aux hbc hadt hret hleaf hstep hforget h hok' hr' hw' hP')
    hok hr hw

/-- `HasTypeY.write_congr` for `has_type` (the root budget `hidden(·)` is unchanged). -/
theorem HasType.write_congr
    (hbc : new.toBC = old.toBC) (hadt : new.hiddenAdt = old.hiddenAdt)
    (hret : new.retained = old.retained)
    (hleaf : ∀ {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {Y : Multiset Lifetime} {τ : BC.Value},
      HasTypeY D Δ Γ Α Y old τ → HasTypeY D Δ Γ Α Y new τ)
    (hstep : ∀ {u c : Value} {e : PathElem} {Q : PathElems}, Ok u (e :: Q) →
      u.childAt e = some c → Ok c Q)
    (hforget : ∀ {u u' : Value} {Q : PathElems} {Γ : BC.ExtLftCtx} {Α : BC.LftSet}
      {Y : Multiset Lifetime}, Ok u Q → Read u Q old → Write u Q new u' →
      Forgettable D Δ Γ none Α Y false u → Forgettable D Δ Γ none Α Y false u')
    {Γ : BC.LftCtx} {Α : BC.LftSet} {v : Value} {τ : BC.Value}
    (h : HasType D Δ Γ Α v τ) {P : PathElems} {out : Value} (hok : Ok v P)
    (hr : Read v P old) (hw : Write v P new out) : HasType D Δ Γ Α out τ := by
  unfold HasType at h ⊢
  rw [hw.hiddenOf_congr hr hadt hret]
  exact HasTypeY.write_congr hbc hadt hret hleaf hstep hforget h hok hr hw

end WriteCongr

/-! ### Forgettability along a write keeping the image and the hidden lifetimes -/

/-- **LLBCα forgettability along a write keeping images and hidden lifetimes.** A write of
    `new` over `old` keeps the forgettability of the written value when `new` has the BC
    image and the hidden lifetimes of `old` and every forgettability of `old` is one of
    `new`: the rules descending into the child on the path read the child's image (chains
    of Forgettable-MutableBorrow / -ReservedLoan) and its hidden lifetimes (the root
    budgets of cyclic, activated and component positions), which are unchanged. -/
theorem Forgettable.write_congr {D : BC.DeclCtx} {Δ : TyVarCtx} {old new : Value}
    (hbc : new.toBC = old.toBC) (hadt : new.hiddenAdt = old.hiddenAdt)
    (hret : new.retained = old.retained)
    (hleaf : ∀ {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime}
      {inside : Bool}, Forgettable D Δ Γ μ Α Y inside old → Forgettable D Δ Γ μ Α Y inside new)
    {v out : Value} {P : PathElems} (hw : Write v P new out) (hr : Read v P old)
    {Γ : BC.ExtLftCtx} {μ : Option Lifetime} {Α : BC.LftSet} {Y : Multiset Lifetime} {inside : Bool}
    (h : Forgettable D Δ Γ μ Α Y inside v) : Forgettable D Δ Γ μ Α Y inside out := by
  induction hw generalizing Γ μ Α Y inside with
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
    | mutBorrow he hY hcs hch hin =>
      cases he
      refine .mutBorrow rfl hY hcs ?_ (ih hbc hadt hret hleaf hrc hin)
      rw [hinner.toBC_congr hrc hbc]
      exact hch
    | _ => simp only [reduceCtorEq] at *
  | cyclicMutBorrow hv hP hout hinner ih =>
    subst hv hP hout
    have hrc := hr.after_child rfl
    cases h with
    | cyclicMutBorrow he hY hcs hch hin =>
      cases he
      exact .cyclicMutBorrow rfl hY hcs hch (ih hbc hadt hret hleaf hrc hin)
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
    | resLoan he hY hcs hch hin hbc' =>
      cases he
      refine .resLoan rfl hY hcs ?_ (ih hbc hadt hret hleaf hrc hin) hbc'
      rw [hinner.toBC_congr hrc hbc]
      exact hch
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
    | tuple he hlenY hsumY hfund hall =>
      cases he
      refine .tuple rfl (by simpa using hlenY) hsumY (fun j hj hj' => ?_) (fun j hj hj' => ?_)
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
          have hc := hall i hi hj'
          rw [hvi] at hc
          exact ih hbc hadt hret hleaf hrc hc
        · simp only [List.getElem_set_ne (fun h => hji h.symm)]
          exact hall j (by simpa using hj) hj'
    | _ => simp only [reduceCtorEq] at *
  | @fieldAdt _ _ _ c c' T n cons αs τs vs ηs i _ _ hv hget hP hout hinner ih =>
    subst hv hP hout
    have hrc := hr.after_child (by simpa [Value.childAt] using hget)
    have hhid := hinner.hiddenOf_congr hrc hadt hret
    obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
    cases h with
    | adt he hd hcons hlenτ hn hlenvs hfold hΓ' hlenY hconsY hnconsY hall =>
      cases he
      refine .adt rfl hd hcons hlenτ hn (by simpa using hlenvs) hfold hΓ'
        (by simpa using hlenY) (fun hc => ⟨(hconsY hc).1, fun j hj hj' => ?_⟩)
        (fun hc j hj hj' => ?_) (fun j hj hj' => ?_)
      · by_cases hji : j = i
        · subst j
          simp only [List.getElem_set_self]
          rw [hhid, ← hvi]
          exact (hconsY hc).2 i hi hj'
        · simp only [List.getElem_set_ne (fun h => hji h.symm)]
          exact (hconsY hc).2 j (by simpa using hj) hj'
      · rw [hnconsY hc j (by simpa using hj) hj']
        by_cases hji : j = i
        · subst j
          simp only [List.getElem_set_self]
          rw [hhid, hvi]
        · simp only [List.getElem_set_ne (fun h => hji h.symm)]
      · by_cases hji : j = i
        · subst j
          simp only [List.getElem_set_self]
          have hc := hall i hi hj'
          rw [hvi] at hc
          exact ih hbc hadt hret hleaf hrc hc
        · simp only [List.getElem_set_ne (fun h => hji h.symm)]
          exact hall j (by simpa using hj) hj'
    | _ => simp only [reduceCtorEq] at *

end BorrowCheck.LLBCA

end
