module

public import BorrowCheck.LLBC.Proofs.Sim.Weak.Preservation
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.MutBorrowReloc
public import BorrowCheck.Tactics.Termination

@[expose] public section

namespace BorrowCheck.LLBCA.FreshShared

variable {vis : Bool}

/- Bookkeeping for an actual fresh-SL insertion, not a boundary invariant. -/
def erase (ℓ : LoanId) (v : Value) : Value :=
  match v with
  | .ifThenElse s b v τ_i_0 τ => .ifThenElse s b (erase ℓ v) τ_i_0 τ
  | .lit _ _ | .mutLoan .. | .cyclicMutLoan .. | .shrBorrow .. | .resBorrow .. | .cyclicResBorrow ..
  | .fnPtr .. => v
  | .var a v => .var a (erase ℓ v)
  | .tuple vs => .tuple (vs.map (erase ℓ))
  | .mutBorrow k α₀ α τ₀ τ v => .mutBorrow k α₀ α τ₀ τ (erase ℓ v)
  | .deadMutBorrow α tp₀ tp tc₀ tc none => .deadMutBorrow α tp₀ tp tc₀ tc none
  | .deadMutBorrow α tp₀ tp tc₀ tc (some v) => .deadMutBorrow α tp₀ tp tc₀ tc (some (erase ℓ v))
  | .cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc v => .cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc (erase ℓ v)
  | .pinnedMutBorrow k α₀ β_c tp₀ tp tc v => .pinnedMutBorrow k α₀ β_c tp₀ tp tc (erase ℓ v)
  | .virtualMutLoan α₀ α v τ ts => .virtualMutLoan α₀ α (erase ℓ v) τ ts
  | .fakeMutLoan α v => .fakeMutLoan α (erase ℓ v)
  | .activatedResBorrow α p β f v => .activatedResBorrow α p β f (erase ℓ v)
  | .activatedResLoan α p c β f v => .activatedResLoan α p c β f (erase ℓ v)
  | .resLoan res k α₀ α p v vis β₀ β f ts => .resLoan res k α₀ α p (erase ℓ v) vis β₀ β f ts
  | .cyclicResLoan vis k Α_c β₀ β f ts v => .cyclicResLoan vis k Α_c β₀ β f ts (erase ℓ v)
  | .shrLoan vis k α v => if k = ℓ then erase ℓ v else .shrLoan vis k α (erase ℓ v)
  | .deadShrBorrow α τ₀ τ none => .deadShrBorrow α τ₀ τ none
  | .deadShrBorrow α τ₀ τ (some v) => .deadShrBorrow α τ₀ τ (some (erase ℓ v))
  | .box v => .box (erase ℓ v)
  | .adt T tag cons αs ts vs ηs ζ φ => .adt T tag cons αs ts (vs.map (erase ℓ)) ηs ζ φ
  | .variants T tag ts vs V => .variants T tag ts (vs.map (erase ℓ)) V
  | .bot none τ => .bot none τ
  | .bot (some v) τ => .bot (some (erase ℓ v)) τ
termination_by sizeOf v

def freshHead (ℓ : LoanId) : Value → Bool
  | .shrLoan _ k _ _ => decide (k = ℓ)
  | _ => false

def erasePath (ℓ : LoanId) (v : Value) (P : PathElems) : Option PathElems :=
  match P with
  | [] => if freshHead ℓ v then none else some []
  | e :: Q =>
      (v.childAt e).bind fun w =>
        if freshHead ℓ v then erasePath ℓ w Q
        else (erasePath ℓ w Q).map (e :: ·)
termination_by P.length

mutual

theorem erase_fresh {ℓ : LoanId} {v : Value} (hf : ℓ ∉ v.loans) : erase ℓ v = v := by
  cases v with
  | ifThenElse s b v τ_i_0 τ =>
      simp only [Value.loans] at hf
      simp only [erase, erase_fresh hf]
  | lit tag lv | mutLoan vis k α₀ α τ ts | cyclicMutLoan vis k Α_c α τ ts | shrBorrow k α₀ τ₀ α τ
  | resBorrow | cyclicResBorrow | fnPtr =>
      simp only [erase]
  | var name v =>
      simp only [Value.loans] at hf
      simp only [erase, erase_fresh hf]
  | tuple vs =>
      simp only [Value.loans] at hf
      simp only [erase, erase_list_fresh hf]
  | mutBorrow k α₀ α τ₀ τ v | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc v | pinnedMutBorrow k α₀ β_c tp₀ tp tc v
  | resLoan res k α₀ α p v vis β₀ β f ts | cyclicResLoan vis k Α_c β₀ β f ts v =>
      simp only [Value.loans, List.mem_cons, not_or] at hf
      simp only [erase, erase_fresh hf.2]
  | virtualMutLoan α₀ α v τ ts | fakeMutLoan α v | box v
  | activatedResBorrow α p β f v | activatedResLoan α p c β f v =>
      simp only [Value.loans] at hf
      simp only [erase, erase_fresh hf]
  | shrLoan vis k α v =>
      simp only [Value.loans, List.mem_cons, not_or] at hf
      have hk : k ≠ ℓ := Ne.symm hf.1
      simp only [erase, if_neg hk, erase_fresh hf.2]
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none => simp only [erase]
      | some v =>
          simp only [Value.loans] at hf
          simp only [erase, erase_fresh hf]
  | adt T tag cons αs ts vs =>
      simp only [Value.loans] at hf
      simp only [erase, erase_list_fresh hf]
  | variants T tag ts vs V =>
      simp only [Value.loans] at hf
      simp only [erase, erase_list_fresh hf]
termination_by sizeOf v

theorem erase_list_fresh {ℓ : LoanId} {vs : List Value} (hf : ℓ ∉ Values.loans vs) :
    vs.map (erase ℓ) = vs := by
  cases vs with
  | nil => rfl
  | cons v vs =>
      simp only [Values.loans, List.mem_append, not_or] at hf
      simp only [List.map_cons, erase_fresh hf.1, erase_list_fresh hf.2]
termination_by sizeOf vs

end

theorem erase_inserted_root {ℓ : LoanId} {v : Value} {α : Option Lifetime}
    (hf : ℓ ∉ v.loans) : erase ℓ (.shrLoan vis ℓ α v) = v := by
  simp [erase, erase_fresh hf]

theorem erase_written {ℓ : LoanId} {α : Option Lifetime} {v va out : Value} {P : PathElems}
    (hw : Write v P (.shrLoan vis ℓ α va) out) (hr : Read v P va)
    (hf : ℓ ∉ v.loans) : erase ℓ out = v := by
  generalize he : Value.shrLoan vis ℓ α va = new at hw
  induction hw generalizing va with
  | base hP hout =>
      subst hP; subst hout; subst he
      have hv := hr.det (.base rfl rfl)
      subst va
      exact erase_inserted_root hf
  | ifThenElse hv hP hout hw ih | var hv hP hout hw ih | derefBox hv hP hout hw ih
  | virtualMutLoan hv hP hout hw ih | fakeMutLoan hv hP hout hw ih | bot hv hP hout hw ih
  | deadShrBorrow hv hP hout hw ih | deadMutBorrow hv hP hout hw ih
  | activatedResBorrow hv hP hout hw ih | activatedResLoan hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      simp only [Value.loans] at hf
      have hi := ih (hr.after_child rfl) hf he
      simp only [erase, hi]
  | derefMutBorrow hv hP hout hw ih | cyclicMutBorrow hv hP hout hw ih
  | pinnedMutBorrow hv hP hout hw ih
  | resLoan hv hP hout hw ih | cyclicResLoan hv hP hout hw ih =>
      subst hv; subst hP; subst hout
      simp only [Value.loans, List.mem_cons, not_or] at hf
      have hi := ih (hr.after_child rfl) hf.2 he
      simp only [erase, hi]
  | shrLoan hv hP hout hw ih =>
      rename_i k β
      subst hv; subst hP; subst hout
      simp only [Value.loans, List.mem_cons, not_or] at hf
      have hi := ih (hr.after_child rfl) hf.2 he
      simp only [erase, if_neg (Ne.symm hf.1), hi]
  | @fieldTuple v new out vi vi' vs i P Q hv hg hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hchild : Read vi Q va := hr.after_child (by simp [Value.childAt, hg])
      have hrc : Read (.tuple vs) [.field i] vi := .fieldTuple rfl hg rfl (.base rfl rfl)
      have hfi : ℓ ∉ vi.loans := fun h => hf (hrc.loans_subset ℓ h)
      have hi := ih hchild hfi he
      have hvs := erase_list_fresh (by simpa only [Value.loans] using hf)
      have hset : vs.set i vi = vs := by
        obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
        rw [← he, List.set_getElem_self]
      simp only [erase, List.map_set, hvs, hi, hset]
  | @fieldAdt v new out vi vi' T tag cons αs ts vs ηs ζ φ i P Q hv hg hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hchild : Read vi Q va := hr.after_child (by simp [Value.childAt, hg])
      have hrc : Read (.adt T tag cons αs ts vs ηs ζ φ) [.field i] vi :=
        .fieldAdt rfl hg rfl (.base rfl rfl)
      have hfi : ℓ ∉ vi.loans := fun h => hf (hrc.loans_subset ℓ h)
      have hi := ih hchild hfi he
      have hvs := erase_list_fresh (by simpa only [Value.loans] using hf)
      have hset : vs.set i vi = vs := by
        obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
        rw [← he, List.set_getElem_self]
      simp only [erase, List.map_set, hvs, hi, hset]
  | @fieldVariants v new out vi vi' T tag ts vs V i P Q hv hg hP hout hw ih =>
      subst hv; subst hP; subst hout
      have hchild : Read vi Q va := hr.after_child (by simp [Value.childAt, hg])
      have hrc : Read (.variants T tag ts vs V) [.field i] vi :=
        .fieldVariants rfl hg rfl (.base rfl rfl)
      have hfi : ℓ ∉ vi.loans := fun h => hf (hrc.loans_subset ℓ h)
      have hi := ih hchild hfi he
      have hvs := erase_list_fresh (by simpa only [Value.loans] using hf)
      have hset : vs.set i vi = vs := by
        obtain ⟨hi, he⟩ := List.getElem?_eq_some_iff.mp hg
        rw [← he, List.set_getElem_self]
      simp only [erase, List.map_set, hvs, hi, hset]

theorem erase_box_inv {ℓ : LoanId} {v w : Value}
    (h : erase ℓ w = .box v) (hn : freshHead ℓ w = false) :
    ∃ u, w = .box u ∧ erase ℓ u = v := by
  cases w with
  | ifThenElse
  | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | activatedResBorrow | activatedResLoan =>
      simp only [erase, reduceCtorEq] at h
  | box u =>
      simp only [erase, Value.box.injEq] at h
      exact ⟨u, rfl, h⟩
  | shrLoan vis k α u =>
      change decide (k = ℓ) = false at hn
      have hk : k ≠ ℓ := of_decide_eq_false hn
      simp [erase, hk] at h
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => simp only [erase, reduceCtorEq] at h
  | lit tag lv | var a u | tuple vs | mutLoan vis k α₀ α τ ts
  | mutBorrow k α₀ α τ₀ τ u | cyclicMutLoan vis k Α_c α τ ts
  | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc u
  | pinnedMutBorrow k α₀ _ tp₀ tp tc u | virtualMutLoan α₀ α u τ ts | fakeMutLoan α u
  | shrBorrow k α₀ τ₀ α τ | adt T tag cons αs ts vs | variants T tag ts vs V | fnPtr =>
      simp only [erase, reduceCtorEq] at h

theorem erase_mutBorrow_inv {ℓ k : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ₀ τ : BC.Ty} {v w : Value}
    (h : erase ℓ w = .mutBorrow k α₀ α τ₀ τ v) (hn : freshHead ℓ w = false) :
    ∃ u, w = .mutBorrow k α₀ α τ₀ τ u ∧ erase ℓ u = v := by
  cases w with
  | ifThenElse
  | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | activatedResBorrow | activatedResLoan =>
      simp only [erase, reduceCtorEq] at h
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => grind [erase, freshHead]
  | lit tag lv | var a u | tuple vs | mutLoan vis k α₀ α τ ts
  | mutBorrow k α₀ α τ₀ τ u | cyclicMutLoan vis k Α_c α τ ts
  | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc u
  | pinnedMutBorrow k α₀ _ tp₀ tp tc u | virtualMutLoan α₀ α u τ ts | fakeMutLoan α u
  | shrLoan vis k α u | shrBorrow k α₀ τ₀ α τ | box u | adt T tag cons αs ts vs | variants T tag ts vs V | fnPtr =>
      grind [erase, freshHead]

theorem erase_pinnedMutBorrow_inv {ℓ k : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime}
    {τ₀ τ τ_c : BC.Ty} {v w : Value}
    (h : erase ℓ w = .pinnedMutBorrow k α₀ β_c τ₀ τ τ_c v) (hn : freshHead ℓ w = false) :
    ∃ u, w = .pinnedMutBorrow k α₀ β_c τ₀ τ τ_c u ∧ erase ℓ u = v := by
  cases w with
  | ifThenElse
  | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | activatedResBorrow | activatedResLoan =>
      simp only [erase, reduceCtorEq] at h
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => grind [erase, freshHead]
  | lit tag lv | var a u | tuple vs | mutLoan vis k α₀ α τ ts
  | mutBorrow k α₀ α τ₀ τ u | cyclicMutLoan vis k Α_c α τ ts
  | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc u
  | pinnedMutBorrow k α₀ _ tp₀ tp tc u | virtualMutLoan α₀ α u τ ts | fakeMutLoan α u
  | shrLoan vis k α u | shrBorrow k α₀ τ₀ α τ | box u | adt T tag cons αs ts vs
  | variants T tag ts vs V | fnPtr =>
      grind [erase, freshHead]

theorem erase_shrBorrow_inv {ℓ k : LoanId} {α₀ : Lifetime} {τ₀ : BC.Ty}
    {α : Option Lifetime} {τ : BC.Ty} {w : Value}
    (h : erase ℓ w = .shrBorrow k α₀ τ₀ α τ) (hn : freshHead ℓ w = false) :
    w = .shrBorrow k α₀ τ₀ α τ := by
  cases w with
  | ifThenElse
  | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | activatedResBorrow | activatedResLoan =>
      simp only [erase, reduceCtorEq] at h
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => grind [erase, freshHead]
  | lit tag lv | var a u | tuple vs | mutLoan vis k α₀ α τ ts
  | mutBorrow k α₀ α τ₀ τ u | cyclicMutLoan vis k Α_c α τ ts
  | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc u
  | pinnedMutBorrow k α₀ _ tp₀ tp tc u | virtualMutLoan α₀ α u τ ts | fakeMutLoan α u
  | shrLoan vis k α u | shrBorrow k α₀ τ₀ α τ | box u | adt T tag cons αs ts vs | variants T tag ts vs V | fnPtr =>
      grind [erase, freshHead]

theorem erase_cml_inv {ℓ k : LoanId} {vis : Bool} {α : Option Lifetime} {τ : BC.Ty}
    {ts : List BC.Ty} {w : Value}
    (h : erase ℓ w = .cyclicMutLoan vis k Α_c α τ ts) (hn : freshHead ℓ w = false) :
    w = .cyclicMutLoan vis k Α_c α τ ts := by
  cases w with
  | ifThenElse
  | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | activatedResBorrow | activatedResLoan =>
      simp only [erase, reduceCtorEq] at h
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => grind [erase, freshHead]
  | lit tag lv | var a u | tuple vs | mutLoan vis k α₀ α τ ts
  | mutBorrow k α₀ α τ₀ τ u | cyclicMutLoan vis k Α_c α τ ts
  | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc u
  | pinnedMutBorrow k α₀ _ tp₀ tp tc u | virtualMutLoan α₀ α u τ ts | fakeMutLoan α u
  | shrLoan vis k α u | shrBorrow k α₀ τ₀ α τ | box u | adt T tag cons αs ts vs | variants T tag ts vs V | fnPtr =>
      grind [erase, freshHead]

theorem erase_cmb_inv {ℓ k : LoanId} {α : Option Lifetime} {tp₀ tp tc₀ tc : BC.Ty} {v w : Value}
    (h : erase ℓ w = .cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc v) (hn : freshHead ℓ w = false) :
    ∃ u, w = .cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc u ∧ erase ℓ u = v := by
  cases w with
  | ifThenElse
  | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | activatedResBorrow | activatedResLoan =>
      simp only [erase, reduceCtorEq] at h
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => grind [erase, freshHead]
  | lit tag lv | var a u | tuple vs | mutLoan vis k α₀ α τ ts
  | mutBorrow k α₀ α τ₀ τ u | cyclicMutLoan vis k Α_c α τ ts
  | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc u
  | pinnedMutBorrow k α₀ _ tp₀ tp tc u | virtualMutLoan α₀ α u τ ts | fakeMutLoan α u
  | shrLoan vis k α u | shrBorrow k α₀ τ₀ α τ | box u | adt T tag cons αs ts vs | variants T tag ts vs V | fnPtr =>
      grind [erase, freshHead]

theorem erase_sl_inv {ℓ k : LoanId} {vis : Bool} {α : Option Lifetime} {v w : Value}
    (h : erase ℓ w = .shrLoan vis k α v) (hn : freshHead ℓ w = false) :
    ∃ u, w = .shrLoan vis k α u ∧ erase ℓ u = v := by
  cases w with
  | ifThenElse
  | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | activatedResBorrow | activatedResLoan =>
      simp only [erase, reduceCtorEq] at h
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => grind [erase, freshHead]
  | lit tag lv | var a u | tuple vs | mutLoan vis k α₀ α τ ts
  | mutBorrow k α₀ α τ₀ τ u | cyclicMutLoan vis k Α_c α τ ts
  | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc u
  | pinnedMutBorrow k α₀ _ tp₀ tp tc u | virtualMutLoan α₀ α u τ ts | fakeMutLoan α u
  | shrLoan vis k α u | shrBorrow k α₀ τ₀ α τ | box u | adt T tag cons αs ts vs | variants T tag ts vs V | fnPtr =>
      grind [erase, freshHead]

theorem erase_dsb_inv {ℓ : LoanId} {α : Option Lifetime} {τ₀ τ : BC.Ty} {v w : Value}
    (h : erase ℓ w = .deadShrBorrow α τ₀ τ (some v)) (hn : freshHead ℓ w = false) :
    ∃ u, w = .deadShrBorrow α τ₀ τ (some u) ∧ erase ℓ u = v := by
  cases w with
  | ifThenElse
  | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | activatedResBorrow | activatedResLoan =>
      simp only [erase, reduceCtorEq] at h
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => grind [erase, freshHead]
  | lit tag lv | var a u | tuple vs | mutLoan vis k α₀ α τ ts
  | mutBorrow k α₀ α τ₀ τ u | cyclicMutLoan vis k Α_c α τ ts
  | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc u
  | pinnedMutBorrow k α₀ _ tp₀ tp tc u | virtualMutLoan α₀ α u τ ts | fakeMutLoan α u
  | shrLoan vis k α u | shrBorrow k α₀ τ₀ α τ | box u | adt T tag cons αs ts vs | variants T tag ts vs V | fnPtr =>
      grind [erase, freshHead]

theorem erase_dmb_inv {ℓ : LoanId} {α : Option Lifetime} {tp₀ tp tc₀ tc : BC.Ty} {v w : Value}
    (h : erase ℓ w = .deadMutBorrow α tp₀ tp tc₀ tc (some v)) (hn : freshHead ℓ w = false) :
    ∃ u, w = .deadMutBorrow α tp₀ tp tc₀ tc (some u) ∧ erase ℓ u = v := by
  cases w with
  | ifThenElse
  | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | activatedResBorrow | activatedResLoan =>
      simp only [erase, reduceCtorEq] at h
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => grind [erase, freshHead]
  | lit tag lv | var a u | tuple vs | mutLoan vis k α₀ α τ ts
  | mutBorrow k α₀ α τ₀ τ u | cyclicMutLoan vis k Α_c α τ ts
  | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc u
  | pinnedMutBorrow k α₀ _ tp₀ tp tc u | virtualMutLoan α₀ α u τ ts | fakeMutLoan α u
  | shrLoan vis k α u | shrBorrow k α₀ τ₀ α τ | box u | adt T tag cons αs ts vs | variants T tag ts vs V | fnPtr =>
      grind [erase, freshHead]

theorem erase_bot_inv {ℓ : LoanId} {τ : BC.Ty} {v w : Value}
    (h : erase ℓ w = .bot (some v) τ) (hn : freshHead ℓ w = false) :
    ∃ u, w = .bot (some u) τ ∧ erase ℓ u = v := by
  cases w with
  | ifThenElse
  | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | activatedResBorrow | activatedResLoan =>
      simp only [erase, reduceCtorEq] at h
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => grind [erase, freshHead]
  | lit tag lv | var a u | tuple vs | mutLoan vis k α₀ α τ ts
  | mutBorrow k α₀ α τ₀ τ u | cyclicMutLoan vis k Α_c α τ ts
  | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc u
  | pinnedMutBorrow k α₀ _ tp₀ tp tc u | virtualMutLoan α₀ α u τ ts | fakeMutLoan α u
  | shrLoan vis k α u | shrBorrow k α₀ τ₀ α τ | box u | adt T tag cons αs ts vs | variants T tag ts vs V | fnPtr =>
      grind [erase, freshHead]

theorem erase_vml_inv {ℓ : LoanId} {α₀ α : Lifetime} {τ : BC.Ty} {ts : List BC.Ty}
    {v w : Value} (h : erase ℓ w = .virtualMutLoan α₀ α v τ ts) (hn : freshHead ℓ w = false) :
    ∃ u, w = .virtualMutLoan α₀ α u τ ts ∧ erase ℓ u = v := by
  cases w with
  | ifThenElse
  | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | activatedResBorrow | activatedResLoan =>
      simp only [erase, reduceCtorEq] at h
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => grind [erase, freshHead]
  | lit tag lv | var a u | tuple vs | mutLoan vis k α₀ α τ ts
  | mutBorrow k α₀ α τ₀ τ u | cyclicMutLoan vis k Α_c α τ ts
  | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc u
  | pinnedMutBorrow k α₀ _ tp₀ tp tc u | virtualMutLoan α₀ α u τ ts | fakeMutLoan α u
  | shrLoan vis k α u | shrBorrow k α₀ τ₀ α τ | box u | adt T tag cons αs ts vs | variants T tag ts vs V | fnPtr =>
      grind [erase, freshHead]

theorem erase_fml_inv {ℓ : LoanId} {α : Option Lifetime} {v w : Value}
    (h : erase ℓ w = .fakeMutLoan α v) (hn : freshHead ℓ w = false) :
    ∃ u, w = .fakeMutLoan α u ∧ erase ℓ u = v := by
  cases w with
  | ifThenElse
  | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | activatedResBorrow | activatedResLoan =>
      simp only [erase, reduceCtorEq] at h
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => grind [erase, freshHead]
  | lit tag lv | var a u | tuple vs | mutLoan vis k α₀ α τ ts
  | mutBorrow k α₀ α τ₀ τ u | cyclicMutLoan vis k Α_c α τ ts
  | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc u
  | pinnedMutBorrow k α₀ _ tp₀ tp tc u | virtualMutLoan α₀ α u τ ts | fakeMutLoan α u
  | shrLoan vis k α u | shrBorrow k α₀ τ₀ α τ | box u | adt T tag cons αs ts vs | variants T tag ts vs V | fnPtr =>
      grind [erase, freshHead]

theorem erase_tuple_inv {ℓ : LoanId} {vs : List Value} {w : Value}
    (h : erase ℓ w = .tuple vs) (hn : freshHead ℓ w = false) :
    ∃ ws, w = .tuple ws ∧ ws.map (erase ℓ) = vs := by
  cases w with
  | ifThenElse
  | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | activatedResBorrow | activatedResLoan =>
      simp only [erase, reduceCtorEq] at h
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => grind [erase, freshHead]
  | lit tag lv | var a u | tuple vs | mutLoan vis k α₀ α τ ts
  | mutBorrow k α₀ α τ₀ τ u | cyclicMutLoan vis k Α_c α τ ts
  | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc u
  | pinnedMutBorrow k α₀ _ tp₀ tp tc u | virtualMutLoan α₀ α u τ ts | fakeMutLoan α u
  | shrLoan vis k α u | shrBorrow k α₀ τ₀ α τ | box u | adt T tag cons αs ts vs | variants T tag ts vs V | fnPtr =>
      grind [erase, freshHead]

theorem erase_adt_inv {ℓ : LoanId} {T : String} {tag : Nat} {cons : Bool}
    {αs : Option LLBCA.AdtHeader} {ts : List BC.Ty} {vs : List Value} {w : Value}
    (h : erase ℓ w = .adt T tag cons αs ts vs ηs ζ φ) (hn : freshHead ℓ w = false) :
    ∃ ws ηs ζ φ, w = .adt T tag cons αs ts ws ηs ζ φ ∧ ws.map (erase ℓ) = vs := by
  cases w with
  | ifThenElse
  | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | activatedResBorrow | activatedResLoan =>
      simp only [erase, reduceCtorEq] at h
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => grind [erase, freshHead]
  | lit tag lv | var a u | tuple vs | mutLoan vis k α₀ α τ ts
  | mutBorrow k α₀ α τ₀ τ u | cyclicMutLoan vis k Α_c α τ ts
  | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc u
  | pinnedMutBorrow k α₀ _ tp₀ tp tc u | virtualMutLoan α₀ α u τ ts | fakeMutLoan α u
  | shrLoan vis k α u | shrBorrow k α₀ τ₀ α τ | box u | adt T tag cons αs ts vs | variants T tag ts vs V | fnPtr =>
      grind [erase, freshHead]

theorem erase_variants_inv {ℓ : LoanId} {T : String} {tag : Nat}
    {ts : List BC.Ty} {vs : List Value} {V : List (Option (List BC.Ty))} {w : Value}
    (h : erase ℓ w = .variants T tag ts vs V) (hn : freshHead ℓ w = false) :
    ∃ ws, w = .variants T tag ts ws V ∧ ws.map (erase ℓ) = vs := by
  cases w with
  | ifThenElse
  | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | activatedResBorrow | activatedResLoan =>
      simp only [erase, reduceCtorEq] at h
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => grind [erase, freshHead]
  | lit tag lv | var a u | tuple vs | mutLoan vis k α₀ α τ ts
  | mutBorrow k α₀ α τ₀ τ u | cyclicMutLoan vis k Α_c α τ ts
  | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc u | pinnedMutBorrow k α₀ _ tp₀ tp tc u
  | virtualMutLoan α₀ α u τ ts | fakeMutLoan α u
  | shrLoan vis k α u | shrBorrow k α₀ τ₀ α τ | box u | adt T tag cons αs ts vs
  | variants T tag ts vs V | fnPtr =>
      grind [erase, freshHead]

private theorem read_step {ℓ : LoanId} {v child r : Value} {e : PathElem} {P Q : PathElems}
    (hAt : v.childAt e = some child)
    (hErase : (erase ℓ v).childAt e = some (erase ℓ child))
    (hFresh : freshHead ℓ v = false)
    (hp : erasePath ℓ child P = some Q) (hr : Read (erase ℓ child) Q (erase ℓ r)) :
    ∃ R, erasePath ℓ v (e :: P) = some R ∧ Read (erase ℓ v) R (erase ℓ r) := by
  refine ⟨e :: Q, ?_, Read.cons_iff.mpr ⟨erase ℓ child, hErase, hr⟩⟩
  simp [erasePath, hAt, hFresh, hp]

theorem read_erase {ℓ : LoanId} {v r : Value} {P : PathElems}
    (h : Read v P r) (hn : freshHead ℓ r = false) :
    ∃ Q, erasePath ℓ v P = some Q ∧ Read (erase ℓ v) Q (erase ℓ r) := by
  induction h with
  | base hP hv =>
      subst hP; subst hv
      exact ⟨[], by simp [erasePath, hn], .base rfl rfl⟩
  | ifThenElse hv hP hr ih | var hv hP hr ih | derefBox hv hP hr ih | derefMutBorrow hv hP hr ih
  | cyclicMutBorrow hv hP hr ih | pinnedMutBorrow hv hP hr ih | virtualMutLoan hv hP hr ih
  | fakeMutLoan hv hP hr ih | bot hv hP hr ih | deadShrBorrow hv hP hr ih | deadMutBorrow hv hP hr ih
  | resLoan hv hP hr ih | cyclicResLoan hv hP hr ih
  | activatedResBorrow hv hP hr ih | activatedResLoan hv hP hr ih =>
      subst hv; subst hP
      obtain ⟨Q, hp, hr'⟩ := ih hn
      apply read_step (hp := hp) (hr := hr')
      · rfl
      · simp only [erase, Value.childAt]
      · rfl
  | @shrLoan v r inner vis k α P Q hv hP hr ih =>
      subst hv; subst hP
      obtain ⟨R, hp, hr'⟩ := ih hn
      by_cases hk : k = ℓ
      · refine ⟨R, ?_, ?_⟩
        · simp [erasePath, freshHead, Value.childAt, hk, hp]
        · simpa only [erase, if_pos hk] using hr'
      · apply read_step (hp := hp) (hr := hr')
        · rfl
        · simp only [erase, if_neg hk, Value.childAt]
        · simp [freshHead, hk]
  | fieldTuple hv hg hP hr ih | fieldAdt hv hg hP hr ih | fieldVariants hv hg hP hr ih =>
      subst hv; subst hP
      obtain ⟨Q, hp, hr'⟩ := ih hn
      apply read_step (hp := hp) (hr := hr')
      · simpa only [Value.childAt] using hg
      · simp only [erase, Value.childAt, List.getElem?_map, hg, Option.map_some]
      · rfl

theorem childAt_erase {ℓ : LoanId} {v : Value} (hn : freshHead ℓ v = false) (e : PathElem) :
    (erase ℓ v).childAt e = (v.childAt e).map (erase ℓ) := by
  cases v with
  | ifThenElse =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse =>
          simp only [erase, Value.childAt, Option.map_some, Option.map_none]
  | shrLoan vis k α v =>
      change decide (k = ℓ) = false at hn
      have hk : k ≠ ℓ := of_decide_eq_false hn
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse =>
          simp only [erase, if_neg hk, Value.childAt, Option.map_some, Option.map_none]
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field i | ifThenElse =>
              simp only [erase, Value.childAt, Option.map_none]
      | some v =>
          cases e with
          | var | deref | loan | cycle | bot | field i | ifThenElse =>
              simp only [erase, Value.childAt, Option.map_some, Option.map_none]
  | lit tag lv | var a v | tuple vs | mutLoan vis k α₀ α τ ts | mutBorrow k α₀ α τ₀ τ v
  | cyclicMutLoan vis k Α_c α τ ts | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc v | pinnedMutBorrow k α₀ β_c tp₀ tp tc v
  | virtualMutLoan α₀ α v τ ts | fakeMutLoan α v | shrBorrow k α₀ τ₀ α τ
  | box v | adt T tag cons αs ts vs | variants T tag ts vs V | resBorrow | cyclicResBorrow
  | resLoan
  | cyclicResLoan | activatedResBorrow | activatedResLoan | fnPtr =>
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse =>
          simp only [erase, Value.childAt, List.getElem?_map, Option.map_some, Option.map_none]

theorem freshHead_true {ℓ : LoanId} {v : Value} (h : freshHead ℓ v = true) :
    ∃ vis α w, v = .shrLoan vis ℓ α w := by
  cases v with
  | shrLoan vis k α w =>
      change decide (k = ℓ) = true at h
      have he : k = ℓ := of_decide_eq_true h
      subst k
      exact ⟨vis, α, w, rfl⟩
  | lit tag lv | var a v | tuple vs | mutLoan vis k α₀ α τ ts | mutBorrow k α₀ α τ₀ τ v
  | deadMutBorrow α tp tc ov | cyclicMutLoan vis k Α_c α τ ts | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc v
  | pinnedMutBorrow k α₀ β_c tp₀ tp tc v
  | virtualMutLoan α₀ α v τ ts | fakeMutLoan α v | shrBorrow k α₀ τ₀ α τ
  | deadShrBorrow α τ ov | box v | adt T tag cons αs ts vs | variants T tag ts vs V | bot ov τ
  | ifThenElse
  | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | activatedResBorrow | activatedResLoan
  | fnPtr =>
      cases h

private theorem child_size {v w : Value} {e : PathElem} (h : v.childAt e = some w) :
    sizeOf w < sizeOf v := by
  cases v with
  | ifThenElse s b v τ_i_0 τ =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at h
          subst w
          simp only [Value.ifThenElse.sizeOf_spec]
          omega
      | var | deref | loan | cycle | bot | field => simp only [Value.childAt, reduceCtorEq] at h
  | tuple vs | adt T tag cons αs ts vs =>
      cases e with
      | field i =>
          simp only [Value.childAt] at h
          have hs := List.sizeOf_lt_of_mem (List.mem_of_getElem? h)
          simp only [Value.tuple.sizeOf_spec, Value.adt.sizeOf_spec]
          omega
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h
  | variants T tag ts vs V =>
      cases e with
      | field i =>
          simp only [Value.childAt] at h
          have hs := List.sizeOf_lt_of_mem (List.mem_of_getElem? h)
          simp only [Value.variants.sizeOf_spec]
          omega
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at h
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none =>
          cases e with
          | var | deref | loan | cycle | bot | field i | ifThenElse => simp [Value.childAt] at h
      | some v =>
          cases e with
          | var | deref | loan | cycle | bot | field i | ifThenElse =>
              simp_all [Value.childAt]
              try omega
  | lit tag lv | var a v | mutLoan vis k α₀ α τ ts | mutBorrow k α₀ α τ₀ τ v
  | cyclicMutLoan vis k Α_c α τ ts | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc v | pinnedMutBorrow k α₀ β_c tp₀ tp tc v
  | virtualMutLoan α₀ α v τ ts | fakeMutLoan α v | shrLoan vis k α v
  | shrBorrow k α₀ τ₀ α τ | box v | resBorrow | cyclicResBorrow | resLoan
  | cyclicResLoan | activatedResBorrow | activatedResLoan | fnPtr =>
      cases e with
      | var | deref | loan | cycle | bot | field i | ifThenElse =>
          simp_all [Value.childAt]
          try omega

theorem read_lift {ℓ : LoanId} {v r : Value} {P : PathElems}
    (h : Read (erase ℓ v) P r) :
    ∃ Q u, erasePath ℓ v Q = some P ∧ Read v Q u ∧ erase ℓ u = r ∧ freshHead ℓ u = false := by
  by_cases hf : freshHead ℓ v = true
  · obtain ⟨vis, α, child, rfl⟩ := freshHead_true hf
    simp [erase] at h
    obtain ⟨Q, u, hp, hr, he, hn⟩ := read_lift h
    refine ⟨.loan :: Q, u, ?_, .shrLoan rfl rfl hr, he, hn⟩
    simp [erasePath, freshHead, Value.childAt, hp]
  · have hn : freshHead ℓ v = false := Bool.eq_false_iff.mpr hf
    cases P with
    | nil =>
        have he := h.det (.base rfl rfl)
        exact ⟨[], v, by simp [erasePath, hn], .base rfl rfl, he.symm, hn⟩
    | cons e P =>
        obtain ⟨child, hget, hr⟩ := Read.cons_iff.mp h
        rw [childAt_erase hn] at hget
        obtain ⟨child', hg, he⟩ := Option.map_eq_some_iff.mp hget
        subst child
        obtain ⟨Q, u, hp, hr', he, hn'⟩ := read_lift hr
        refine ⟨e :: Q, u, ?_, Read.cons_iff.mpr ⟨child', hg, hr'⟩, he, hn'⟩
        simp [erasePath, hn, hg, hp]
termination_by sizeOf v
decreasing_by
  · remove_invImage_assumptions
    subst v
    simp only [Value.shrLoan.sizeOf_spec]
    omega
  · remove_invImage_assumptions
    exact child_size hg

theorem fresh_read {Ω : Env} {π : Path} {v : Value} {ℓ : LoanId}
    (hf : Ω.FreshLoan ℓ) (hr : EnvRead Ω π v) : ℓ ∉ v.loans := by
  intro hm
  apply hf
  cases hr with
  | @base root hl hr =>
      obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
      exact List.mem_flatMap.mpr ⟨(b, root), hb, hr.loans_subset ℓ hm⟩

theorem lookup_erased {Ω Ω' : Env} {π : Path} {v : Value} {ℓ : LoanId} {α : Option Lifetime}
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π (.shrLoan vis ℓ α v) Ω')
    (hf : Ω.FreshLoan ℓ) (i : Nat) :
    (Ω'.lookup i).map (erase ℓ) = Ω.lookup i := by
  cases hw with
  | @base root out hl hw he =>
      subst Ω'
      cases hr with
      | @base root' hl' hr =>
          have he : root' = root := Option.some.inj (hl'.symm.trans hl)
          subst root'
          have hroot : ℓ ∉ root.loans :=
            fresh_read hf (EnvRead.base (π := ⟨π.pos, []⟩) hl (.base rfl rfl))
          by_cases hi : i = π.pos
          · subst i
            rw [Env.lookup_update_self hl, hl]
            simp only [Option.map_some, erase_written hw hr hroot]
          · rw [Env.lookup_update_ne (Ne.symm hi)]
            cases hg : Ω.lookup i with
            | none => rfl
            | some w =>
                have hwf : ℓ ∉ w.loans :=
                  fresh_read hf (EnvRead.base (π := ⟨i, []⟩) hg (.base rfl rfl))
                simp only [Option.map_some, erase_fresh hwf]

theorem env_read_erase {Ω Ω' : Env} {π : Path} {v : Value} {ℓ : LoanId} {α : Option Lifetime}
    (hread : EnvRead Ω π v) (hwrite : EnvWrite Ω π (.shrLoan vis ℓ α v) Ω')
    (hf : Ω.FreshLoan ℓ) {ρ : Path} {u : Value}
    (hr : EnvRead Ω' ρ u) (hn : freshHead ℓ u = false) :
    ∃ Q, EnvRead Ω ⟨ρ.pos, Q⟩ (erase ℓ u) := by
  cases hr with
  | base hl hr =>
      have he := lookup_erased hread hwrite hf ρ.pos
      rw [hl] at he
      obtain ⟨Q, hQ, h⟩ := read_erase hr hn
      exact ⟨Q, .base he.symm h⟩

theorem env_read_lift {Ω Ω' : Env} {π : Path} {v : Value} {ℓ : LoanId} {α : Option Lifetime}
    (hread : EnvRead Ω π v) (hwrite : EnvWrite Ω π (.shrLoan vis ℓ α v) Ω')
    (hf : Ω.FreshLoan ℓ) {ρ : Path} {u : Value} (hr : EnvRead Ω ρ u) :
    ∃ Q w, EnvRead Ω' ⟨ρ.pos, Q⟩ w ∧ erase ℓ w = u ∧ freshHead ℓ w = false := by
  cases hr with
  | base hl hr =>
      have he := lookup_erased hread hwrite hf ρ.pos
      rw [hl] at he
      obtain ⟨root, hroot, he⟩ := Option.map_eq_some_iff.mp he
      rw [← he] at hr
      obtain ⟨Q, w, hQ, hw, hew, hn⟩ := read_lift hr
      exact ⟨Q, w, .base hroot hw, hew, hn⟩

theorem erase_shape (ℓ : LoanId) (v : Value) :
    (erase ℓ v).toBC.shape = v.toBC.shape := by
  cases v with
  | ifThenElse s b v τ_i_0 τ =>
      cases b with
      | false => simp only [erase, Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.shape]
      | true => simp only [erase, Value.toBC, ↓reduceIte, BC.Ty.shape, erase_shape ℓ v]
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResLoan =>
      simp only [erase, Value.toBC]
  | cyclicResLoan vis k Α_c β₀ β f ts v =>
      cases vis with
      | false | true => simp only [erase, Value.toBC]
  | resLoan res k α₀ α p v vis β₀ β f ts =>
      cases res with
      | false =>
          cases vis with
          | false => simp only [erase, Value.toBC]
          | true => simp only [erase, Value.toBC]
      | true => simp only [erase, Value.toBC, BC.Ty.shape, erase_shape ℓ v]
  | lit tag lv | var a v | mutLoan vis k α₀ α τ ts | cyclicMutLoan vis k Α_c α τ ts
  | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc v
  | pinnedMutBorrow k α₀ _ tp₀ tp tc v | virtualMutLoan α₀ α v τ ts | shrBorrow k α₀ τ₀ α τ | fnPtr =>
      simp only [erase, Value.toBC]
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => simp only [erase, Value.toBC]
  | mutBorrow k α₀ α τ₀ τ v =>
      simp only [erase, Value.toBC, BC.Ty.shape, erase_shape ℓ v]
  | box v =>
      simp only [erase, Value.toBC, BC.Ty.shape, erase_shape ℓ v]
  | fakeMutLoan α v =>
      simp only [erase, Value.toBC, BC.Ty.shape, erase_shape ℓ v]
  | shrLoan vis k α v =>
      by_cases hk : k = ℓ
      · cases vis with
        | false => simpa only [erase, if_pos hk, Value.toBC] using erase_shape ℓ v
        | true => simpa only [erase, if_pos hk, Value.toBC, BC.Ty.shape] using erase_shape ℓ v
      · cases vis with
        | false => simpa only [erase, if_neg hk, Value.toBC] using erase_shape ℓ v
        | true => simpa only [erase, if_neg hk, Value.toBC, BC.Ty.shape] using erase_shape ℓ v
  | tuple vs =>
      simp only [erase, Value.toBC, BC.Ty.shape, BC.Shape.tuple.injEq,
        List.map_map, Function.comp_def]
      apply List.map_congr_left
      intro v hv
      exact erase_shape ℓ v
  | adt T tag cons αs ts vs =>
      cases cons with
      | false =>
          cases αs with
          | none => simp only [erase, Value.toBC]
          | some hdr =>
              obtain ⟨as, θ₀⟩ := hdr
              simp only [erase, Value.toBC]
      | true => simp only [erase, Value.toBC, BC.Ty.shape]
  | variants T tag ts vs V => simp only [erase, Value.toBC, BC.Ty.shape]
termination_by sizeOf v

theorem compatible_erased {D : BC.DeclCtx} {Δ : TyVarCtx} {ℓ : LoanId} {v w : Value}
    (hv : v.WeakWellFormed D Δ) (hw : w.WeakWellFormed D Δ) (he : erase ℓ w = v) :
    BC.Compat D w.toBC v.toBC := by
  apply BC.Compat.ofShapeRec hw.toBC hv.toBC hw.toBC_closed hv.toBC_closed
  exact (erase_shape ℓ w).symm.trans (congrArg (fun v : Value => v.toBC.shape) he)

private theorem path_assoc (π : Path) (P Q : PathElems) :
    (π ++ P) ++ Q = π ++ (P ++ Q) := by
  cases π with
  | mk i R => exact congrArg (Path.mk i) (List.append_assoc R P Q)

theorem enter_erased_path {ℓ : LoanId} {v w : Value} {P : PathElems}
    (he : erasePath ℓ v P = some []) (hr : Read v P w)
    {Γ : BC.LftCtx} {Ω : Env} {π ρ : Path} {Q : Projs} {out : Value}
    (hp : PlaceEval Γ Ω (π ++ P) w Q .immut out ρ) : PlaceEval Γ Ω π v Q .immut out ρ := by
  induction P generalizing v π with
  | nil =>
      have hv := hr.det (.base rfl rfl)
      subst w
      have hnil : π ++ ([] : PathElems) = π := by
        cases π with
        | mk i R => exact congrArg (Path.mk i) (List.append_nil R)
      rw [hnil] at hp
      exact hp
  | cons e P ih =>
      by_cases hf : freshHead ℓ v = true
      · obtain ⟨vis, α, child, rfl⟩ := freshHead_true hf
        cases e with
        | loan =>
            have hchild : Read child P w := hr.after_child rfl
            have he' : erasePath ℓ child P = some [] := by
              simpa [erasePath, freshHead, Value.childAt] using he
            apply PlaceEval.enterSharedLoan rfl (by simp)
            apply ih he' hchild
            simpa only [path_assoc, List.singleton_append] using hp
        | var | deref | cycle | bot | field i | ifThenElse =>
            simp [erasePath, Value.childAt] at he
      · have hn : freshHead ℓ v = false := Bool.eq_false_iff.mpr hf
        cases hg : v.childAt e with
        | none => simp [erasePath, hg] at he
        | some child =>
            simp only [erasePath, hg, Option.bind_some, hn, Bool.false_eq_true, ↓reduceIte] at he
            obtain ⟨R, hR, hnil⟩ := Option.map_eq_some_iff.mp he
            cases hnil

private theorem lift_normalized {ℓ : LoanId} {Γ : BC.LftCtx} {Ω : Env}
    {v out w : Value} {P : Projs} {ρ : Path}
    (h : ∀ {w ρ}, erase ℓ w = v → freshHead ℓ w = false →
      ∃ u π, PlaceEval Γ Ω ρ w P .immut u π ∧ erase ℓ u = out)
    (he : erase ℓ w = v) :
    ∃ u π, PlaceEval Γ Ω ρ w P .immut u π ∧ erase ℓ u = out := by
  obtain ⟨Q, z, hQ, hr, hz, hn⟩ := read_lift (Read.base rfl he.symm)
  obtain ⟨u, π, hp, hu⟩ := h (ρ := ρ ++ Q) hz hn
  exact ⟨u, π, enter_erased_path hQ hr hp, hu⟩

private theorem erase_arb_inv {ℓ : LoanId} {w c : Value} {α β : Option Lifetime} {p f : BC.Ty}
    (he : erase ℓ w = .activatedResBorrow α p β f c) (hn : freshHead ℓ w = false) :
    ∃ c', w = .activatedResBorrow α p β f c' ∧ erase ℓ c' = c := by
  cases w with
  | ifThenElse => simp only [erase, reduceCtorEq] at he
  | activatedResBorrow =>
      simp only [erase, Value.activatedResBorrow.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, he⟩ := he
      exact ⟨_, rfl, he⟩
  | shrLoan vis k α u =>
      have hk : k ≠ ℓ := of_decide_eq_false hn
      simp [erase, hk] at he
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => simp [erase] at he
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrBorrow | resBorrow | cyclicResBorrow | resLoan
  | cyclicResLoan | activatedResLoan | box | adt | variants | fnPtr => simp [erase] at he

private theorem erase_arl_inv {ℓ : LoanId} {w u : Value} {α β : Option Lifetime} {p c f : BC.Ty}
    (he : erase ℓ w = .activatedResLoan α p c β f u) (hn : freshHead ℓ w = false) :
    ∃ u', w = .activatedResLoan α p c β f u' ∧ erase ℓ u' = u := by
  cases w with
  | ifThenElse => simp only [erase, reduceCtorEq] at he
  | activatedResLoan =>
      simp only [erase, Value.activatedResLoan.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, he⟩ := he
      exact ⟨_, rfl, he⟩
  | shrLoan vis k α u =>
      have hk : k ≠ ℓ := of_decide_eq_false hn
      simp [erase, hk] at he
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => simp [erase] at he
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrBorrow | resBorrow | cyclicResBorrow | resLoan
  | cyclicResLoan | activatedResBorrow | box | adt | variants | fnPtr => simp [erase] at he

private theorem erase_rl_inv {ℓ k : LoanId} {w c : Value} {res vis : Bool}
    {α₀ β₀ : Lifetime} {β α : Option Lifetime} {p f : BC.Ty} {ts : List BC.Ty}
    (he : erase ℓ w = .resLoan res k α₀ α p c vis β₀ β f ts) (hn : freshHead ℓ w = false) :
    ∃ c', w = .resLoan res k α₀ α p c' vis β₀ β f ts ∧ erase ℓ c' = c := by
  cases w with
  | ifThenElse => simp only [erase, reduceCtorEq] at he
  | resLoan =>
      simp only [erase, Value.resLoan.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, he, rfl, rfl, rfl, rfl, rfl⟩ := he
      exact ⟨_, rfl, he⟩
  | shrLoan vis k α u =>
      have hk : k ≠ ℓ := of_decide_eq_false hn
      simp [erase, hk] at he
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => simp [erase] at he
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrBorrow | resBorrow | cyclicResBorrow
  | cyclicResLoan | activatedResBorrow | activatedResLoan | box | adt | variants
      | fnPtr => simp [erase] at he

private theorem erase_crb_inv {ℓ k : LoanId} {w : Value} {β₀ : Lifetime}
    {β : Option Lifetime} {p f₀ f : BC.Ty} {ts : List BC.Ty}
    (he : erase ℓ w = .cyclicResBorrow k Α_c β₀ β f₀ f p ts) (hn : freshHead ℓ w = false) :
    w = .cyclicResBorrow k Α_c β₀ β f₀ f p ts := by
  cases w with
  | ifThenElse => simp only [erase, reduceCtorEq] at he
  | cyclicResBorrow => simpa only [erase] using he
  | shrLoan vis k α u =>
      have hk : k ≠ ℓ := of_decide_eq_false hn
      simp [erase, hk] at he
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => simp [erase] at he
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrBorrow | resBorrow | resLoan
  | cyclicResLoan | activatedResBorrow | activatedResLoan | box | adt | variants
      | fnPtr => simp [erase] at he

private theorem erase_crl_inv {ℓ k : LoanId} {w c : Value} {vis : Bool}
    {β₀ β : Lifetime} {f : BC.Ty} {ts : List BC.Ty}
    (he : erase ℓ w = .cyclicResLoan vis k Α_c β₀ β f ts c) (hn : freshHead ℓ w = false) :
    ∃ c', w = .cyclicResLoan vis k Α_c β₀ β f ts c' ∧ erase ℓ c' = c := by
  cases w with
  | ifThenElse => simp only [erase, reduceCtorEq] at he
  | cyclicResLoan =>
      simp only [erase, Value.cyclicResLoan.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, he⟩ := he
      exact ⟨_, rfl, he⟩
  | shrLoan vis k α u =>
      have hk : k ≠ ℓ := of_decide_eq_false hn
      simp [erase, hk] at he
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => simp [erase] at he
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrBorrow | resBorrow | cyclicResBorrow | resLoan
  | activatedResBorrow | activatedResLoan | box | adt | variants | fnPtr => simp [erase] at he

private theorem erase_ifThenElse_inv {ℓ : LoanId} {s : SymbolicId} {b : Bool}
    {τ_i_0 τ : BC.Ty} {v w : Value}
    (he : erase ℓ w = .ifThenElse s b v τ_i_0 τ) (hn : freshHead ℓ w = false) :
    ∃ u, w = .ifThenElse s b u τ_i_0 τ ∧ erase ℓ u = v := by
  cases w with
  | ifThenElse t c u other₀ other =>
      simp only [erase, Value.ifThenElse.injEq] at he
      obtain ⟨rfl, rfl, hu, rfl, rfl⟩ := he
      exact ⟨u, rfl, hu⟩
  | shrLoan vis k α u =>
      change decide (k = ℓ) = false at hn
      simp only [erase, if_neg (of_decide_eq_false hn), reduceCtorEq] at he
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => simp only [erase, reduceCtorEq] at he
  | lit | var | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | fakeMutLoan | shrBorrow | resBorrow | cyclicResBorrow
  | resLoan | cyclicResLoan | activatedResBorrow | activatedResLoan | box | adt | fnPtr
  | variants =>
      simp only [erase, reduceCtorEq] at he

private theorem place_lift_core {ℓ : LoanId} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hsl : ∀ {π vis k α v}, EnvRead Ω π (.shrLoan vis k α v) →
      ∃ ρ w, EnvRead Ω' ρ (.shrLoan vis k α w) ∧ erase ℓ w = v)
    (hcmb : ∀ {π k α tp₀ tp tc₀ tc v Α_c}, EnvRead Ω π (.cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc v) →
      ∃ ρ w, EnvRead Ω' ρ (.cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc w) ∧ erase ℓ w = v)
    (hcrl : ∀ {π vis k β₀ β f ts v Α_c}, EnvRead Ω π (.cyclicResLoan vis k Α_c β₀ β f ts v) →
      ∃ ρ w, EnvRead Ω' ρ (.cyclicResLoan vis k Α_c β₀ β f ts w) ∧ erase ℓ w = v)
    {π π' : Path} {v out : Value} {P : Projs} {k : Capa}
    (hp : PlaceEval Γ Ω π v P k out π') (hk : k = .immut)
    {w : Value} {ρ : Path} (he : erase ℓ w = v) (hn : freshHead ℓ w = false) :
    ∃ u ρ', PlaceEval Γ Ω' ρ w P .immut u ρ' ∧ erase ℓ u = out := by
  induction hp generalizing w ρ with
  | ifThenElse hv hp ih =>
      subst hv
      obtain ⟨wc, rfl, hc⟩ := erase_ifThenElse_inv he hn
      obtain ⟨u, ρ', hp', hu⟩ := lift_normalized
        (fun he hn => ih hk he hn) (ρ := ρ ++ [PathElem.ifThenElse]) hc
      exact ⟨u, ρ', .ifThenElse rfl hp', hu⟩
  | enterActivatedResBorrow hv hp ih =>
      subst hv
      obtain ⟨wc, rfl, hc⟩ := erase_arb_inv he hn
      obtain ⟨u, ρ', hp', hu⟩ := lift_normalized (fun he hn => ih hk he hn) (ρ := ρ ++ [PathElem.loan]) hc
      exact ⟨u, ρ', .enterActivatedResBorrow rfl hp', hu⟩
  | enterActivatedResLoan hv hp ih =>
      subst hv
      obtain ⟨wc, rfl, hc⟩ := erase_arl_inv he hn
      obtain ⟨u, ρ', hp', hu⟩ := lift_normalized (fun he hn => ih hk he hn) (ρ := ρ ++ [PathElem.loan]) hc
      exact ⟨u, ρ', .enterActivatedResLoan rfl hp', hu⟩
  | enterReservedLoan hv hcap hp ih =>
      subst hv
      obtain ⟨wc, rfl, hc⟩ := erase_rl_inv he hn
      obtain ⟨u, ρ', hp', hu⟩ := lift_normalized (fun he hn => ih hk he hn) (ρ := ρ ++ [PathElem.loan]) hc
      exact ⟨u, ρ', .enterReservedLoan rfl (by simp) hp', hu⟩
  | cyclicResBorrow hv hP hcap hr hp ih =>
      subst hv
      have hw := erase_crb_inv he hn
      subst w
      obtain ⟨ρ_l, wc, hr', hc⟩ := hcrl hr
      obtain ⟨u, ρ', hp', hu⟩ := lift_normalized (fun he hn => ih hk he hn) (ρ := ρ_l ++ [PathElem.loan]) hc
      exact ⟨u, ρ', .cyclicResBorrow rfl hP (Or.inr (Or.inl rfl)) hr' hp', hu⟩
  | base hP hv =>
      subst hv
      exact ⟨w, ρ, .base hP rfl, he⟩
  | derefBox hv hP hp ih =>
      subst hv
      obtain ⟨wc, rfl, hc⟩ := erase_box_inv he hn
      obtain ⟨u, ρ', hp', hu⟩ := lift_normalized (fun he hn => ih hk he hn) (ρ := ρ ++ [PathElem.deref]) hc
      exact ⟨u, ρ', .derefBox rfl hP hp', hu⟩
  | derefMutBorrow hv hP hcap hp ih =>
      subst hv
      obtain ⟨wc, rfl, hc⟩ := erase_mutBorrow_inv he hn
      obtain ⟨u, ρ', hp', hu⟩ := lift_normalized (fun he hn => ih hk he hn) (ρ := ρ ++ [PathElem.deref]) hc
      exact ⟨u, ρ', .derefMutBorrow rfl hP (Or.inr (Or.inl rfl)) hp', hu⟩
  | derefMutBorrowDerefCapa hv hP hcap hl hp ih =>
      rw [hk] at hcap
      cases hcap
  | derefPinnedMutBorrow hv hP hcap hp ih =>
      subst hv
      obtain ⟨wc, rfl, hc⟩ := erase_pinnedMutBorrow_inv he hn
      obtain ⟨u, ρ', hp', hu⟩ := lift_normalized (fun he hn => ih hk he hn) (ρ := ρ ++ [PathElem.deref]) hc
      exact ⟨u, ρ', .derefPinnedMutBorrow rfl hP (Or.inl rfl) hp', hu⟩
  | derefShrBorrow hv hr hcap hp ih =>
      subst hv
      have hw := erase_shrBorrow_inv he hn
      subst w
      obtain ⟨ρ_l, wc, hr', hc⟩ := hsl hr
      obtain ⟨u, ρ', hp', hu⟩ := lift_normalized (fun he hn => ih hk he hn) (ρ := ρ_l ++ [PathElem.loan]) hc
      exact ⟨u, ρ', .derefShrBorrow rfl hr' (Or.inl rfl) hp', hu⟩
  | enterSharedLoan hv hcap hp ih =>
      subst hv
      obtain ⟨wc, rfl, hc⟩ := erase_sl_inv he hn
      obtain ⟨u, ρ', hp', hu⟩ := lift_normalized (fun he hn => ih hk he hn) (ρ := ρ ++ [PathElem.loan]) hc
      exact ⟨u, ρ', .enterSharedLoan rfl (by decide) hp', hu⟩
  | enterVirtualMutLoan hv hcap hp ih =>
      subst hv
      obtain ⟨wc, rfl, hc⟩ := erase_vml_inv he hn
      obtain ⟨u, ρ', hp', hu⟩ := lift_normalized (fun he hn => ih hk he hn) (ρ := ρ ++ [PathElem.loan]) hc
      exact ⟨u, ρ', .enterVirtualMutLoan rfl (Or.inl rfl) hp', hu⟩
  | enterFakeMutLoan hv hp ih =>
      subst hv
      obtain ⟨wc, rfl, hc⟩ := erase_fml_inv he hn
      obtain ⟨u, ρ', hp', hu⟩ := lift_normalized (fun he hn => ih hk he hn) (ρ := ρ ++ [PathElem.loan]) hc
      exact ⟨u, ρ', .enterFakeMutLoan rfl hp', hu⟩
  | cyclicMutLoan hv hr hp ih =>
      subst hv
      have hw := erase_cml_inv he hn
      subst w
      obtain ⟨ρ_b, wc, hr', hc⟩ := hcmb hr
      obtain ⟨u, ρ', hp', hu⟩ := lift_normalized (fun he hn => ih hk he hn) (ρ := ρ_b ++ [PathElem.cycle]) hc
      exact ⟨u, ρ', .cyclicMutLoan rfl hr' hp', hu⟩
  | enterDeadMutBorrow hv hp ih =>
      subst hv
      obtain ⟨wc, rfl, hc⟩ := erase_dmb_inv he hn
      obtain ⟨u, ρ', hp', hu⟩ := lift_normalized (fun he hn => ih hk he hn) (ρ := ρ ++ [PathElem.bot]) hc
      exact ⟨u, ρ', .enterDeadMutBorrow rfl hp', hu⟩
  | enterDeadShrBorrow hv hp ih =>
      subst hv
      obtain ⟨wc, rfl, hc⟩ := erase_dsb_inv he hn
      obtain ⟨u, ρ', hp', hu⟩ := lift_normalized (fun he hn => ih hk he hn) (ρ := ρ ++ [PathElem.bot]) hc
      exact ⟨u, ρ', .enterDeadShrBorrow rfl hp', hu⟩
  | enterVirtualBottom hv hp ih =>
      subst hv
      obtain ⟨wc, rfl, hc⟩ := erase_bot_inv he hn
      obtain ⟨u, ρ', hp', hu⟩ := lift_normalized (fun he hn => ih hk he hn) (ρ := ρ ++ [PathElem.bot]) hc
      exact ⟨u, ρ', .enterVirtualBottom rfl hp', hu⟩
  | fieldTuple hv hg hP hp ih =>
      subst hv
      obtain ⟨ws, rfl, hws⟩ := erase_tuple_inv he hn
      rw [← hws, List.getElem?_map] at hg
      obtain ⟨wc, hget, hc⟩ := Option.map_eq_some_iff.mp hg
      obtain ⟨u, ρ', hp', hu⟩ := lift_normalized (fun he hn => ih hk he hn) (ρ := ρ ++ [PathElem.field _]) hc
      exact ⟨u, ρ', .fieldTuple rfl hget hP hp', hu⟩
  | fieldAdt hv hg hP hp ih =>
      subst hv
      obtain ⟨ws, _, _, _, rfl, hws⟩ := erase_adt_inv he hn
      rw [← hws, List.getElem?_map] at hg
      obtain ⟨wc, hget, hc⟩ := Option.map_eq_some_iff.mp hg
      obtain ⟨u, ρ', hp', hu⟩ := lift_normalized (fun he hn => ih hk he hn) (ρ := ρ ++ [PathElem.field _]) hc
      exact ⟨u, ρ', .fieldAdt rfl hget hP hp', hu⟩
  | fieldVariants hv hg hP hp ih =>
      subst hv
      obtain ⟨ws, rfl, hws⟩ := erase_variants_inv he hn
      rw [← hws, List.getElem?_map] at hg
      obtain ⟨wc, hget, hc⟩ := Option.map_eq_some_iff.mp hg
      obtain ⟨u, ρ', hp', hu⟩ := lift_normalized (fun he hn => ih hk he hn) (ρ := ρ ++
          [PathElem.field _]) hc
      exact ⟨u, ρ', .fieldVariants rfl hget hP hp', hu⟩

theorem place_lift {ℓ : LoanId} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hsl : ∀ {π vis k α v}, EnvRead Ω π (.shrLoan vis k α v) →
      ∃ ρ w, EnvRead Ω' ρ (.shrLoan vis k α w) ∧ erase ℓ w = v)
    (hcmb : ∀ {π k α tp₀ tp tc₀ tc v Α_c}, EnvRead Ω π (.cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc v) →
      ∃ ρ w, EnvRead Ω' ρ (.cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc w) ∧ erase ℓ w = v)
    (hcrl : ∀ {π vis k β₀ β f ts v Α_c}, EnvRead Ω π (.cyclicResLoan vis k Α_c β₀ β f ts v) →
      ∃ ρ w, EnvRead Ω' ρ (.cyclicResLoan vis k Α_c β₀ β f ts w) ∧ erase ℓ w = v)
    {π π' : Path} {v out : Value} {P : Projs}
    (hp : PlaceEval Γ Ω π v P .immut out π')
    {w : Value} {ρ : Path} (he : erase ℓ w = v) :
    ∃ u ρ', PlaceEval Γ Ω' ρ w P .immut u ρ' ∧ erase ℓ u = out :=
  lift_normalized (fun he hn => place_lift_core hsl hcmb hcrl hp rfl he hn) he

theorem ids_erased {ℓ : LoanId} {v : Value} (hn : freshHead ℓ v = false) :
    (erase ℓ v).loanId = v.loanId ∧ (erase ℓ v).mutBorrowId = v.mutBorrowId := by
  cases v with
  | ifThenElse
  | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | activatedResBorrow | activatedResLoan =>
      simp only [erase, Value.loanId, Value.mutBorrowId, and_self]
  | shrLoan vis k α v =>
      change decide (k = ℓ) = false at hn
      have hk : k ≠ ℓ := of_decide_eq_false hn
      simp only [erase, if_neg hk, Value.loanId, Value.mutBorrowId, and_self]
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => simp only [erase, Value.loanId, Value.mutBorrowId, and_self]
  | lit tag lv | var a v | tuple vs | mutLoan vis k α₀ α τ ts | mutBorrow k α₀ α τ₀ τ v
  | cyclicMutLoan vis k Α_c α τ ts | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc v | pinnedMutBorrow k α₀ β_c tp₀ tp tc v
  | virtualMutLoan α₀ α v τ ts | fakeMutLoan α v | shrBorrow k α₀ τ₀ α τ
  | box v | adt T tag cons αs ts vs | variants T tag ts vs V | fnPtr =>
      simp only [erase, Value.loanId, Value.mutBorrowId, and_self]

theorem erasePath_injective {ℓ : LoanId} {v : Value} {P P' Q : PathElems}
    (h0 : erasePath ℓ v P = some Q) (h1 : erasePath ℓ v P' = some Q) : P = P' := by
  induction P generalizing v P' Q with
  | nil =>
      by_cases hf : freshHead ℓ v = true
      · simp [erasePath, hf] at h0
      · have hn : freshHead ℓ v = false := Bool.eq_false_iff.mpr hf
        simp only [erasePath, hn, Bool.false_eq_true, ↓reduceIte, Option.some.injEq] at h0
        subst Q
        cases P' with
        | nil => rfl
        | cons e R =>
            simp only [erasePath, hn, Bool.false_eq_true, ↓reduceIte] at h1
            obtain ⟨child, hg, hm⟩ := Option.bind_eq_some_iff.mp h1
            obtain ⟨S, hS, he⟩ := Option.map_eq_some_iff.mp hm
            cases he
  | cons e P ih =>
      by_cases hf : freshHead ℓ v = true
      · obtain ⟨vis, α, child, rfl⟩ := freshHead_true hf
        cases e with
        | loan =>
            have h0' : erasePath ℓ child P = some Q := by
              simpa [erasePath, freshHead, Value.childAt] using h0
            cases P' with
            | nil => simp [erasePath, freshHead] at h1
            | cons e' R =>
                cases e' with
                | loan =>
                    have h1' : erasePath ℓ child R = some Q := by
                      simpa [erasePath, freshHead, Value.childAt] using h1
                    exact congrArg (PathElem.loan :: ·) (ih h0' h1')
                | var | deref | cycle | bot | field i | ifThenElse =>
                    simp [erasePath, Value.childAt] at h1
        | var | deref | cycle | bot | field i | ifThenElse =>
            simp [erasePath, Value.childAt] at h0
      · have hn : freshHead ℓ v = false := Bool.eq_false_iff.mpr hf
        simp only [erasePath, hn, Bool.false_eq_true, ↓reduceIte] at h0
        obtain ⟨child, hg, hm⟩ := Option.bind_eq_some_iff.mp h0
        obtain ⟨S, hS, he⟩ := Option.map_eq_some_iff.mp hm
        subst Q
        cases P' with
        | nil => simp [erasePath, hn] at h1
        | cons e' R =>
            simp only [erasePath, hn, Bool.false_eq_true, ↓reduceIte] at h1
            obtain ⟨child', hg', hm'⟩ := Option.bind_eq_some_iff.mp h1
            obtain ⟨S', hS', he'⟩ := Option.map_eq_some_iff.mp hm'
            injection he' with helem htail
            subst e'
            subst S'
            have hec : child' = child := Option.some.inj (hg'.symm.trans hg)
            subst child'
            exact congrArg (e :: ·) (ih hS hS')

theorem env_read_erase_path {Ω Ω' : Env} {π : Path} {v : Value} {ℓ : LoanId} {α : Option Lifetime}
    (hread : EnvRead Ω π v) (hwrite : EnvWrite Ω π (.shrLoan vis ℓ α v) Ω')
    (hf : Ω.FreshLoan ℓ) {ρ : Path} {u : Value}
    (hr : EnvRead Ω' ρ u) (hn : freshHead ℓ u = false) :
    ∃ root Q, Ω'.lookup ρ.pos = some root ∧ erasePath ℓ root ρ.projs = some Q ∧
      EnvRead Ω ⟨ρ.pos, Q⟩ (erase ℓ u) := by
  cases hr with
  | base hl hr =>
      have he := lookup_erased hread hwrite hf ρ.pos
      rw [hl] at he
      obtain ⟨Q, hQ, h⟩ := read_erase hr hn
      exact ⟨_, Q, hl, hQ, .base he.symm h⟩

theorem nonfresh_unique {Ω Ω' : Env} {π : Path} {v : Value} {ℓ : LoanId} {α : Option Lifetime}
    (hread : EnvRead Ω π v) (hwrite : EnvWrite Ω π (.shrLoan vis ℓ α v) Ω')
    (hf : Ω.FreshLoan ℓ) {id : Value → Option LoanId}
    (hu : ∀ {π π' : Path} {k : LoanId} {u u' : Value},
      EnvRead Ω π u → EnvRead Ω π' u' → id u = some k → id u' = some k → π' = π)
    (hi : ∀ u, freshHead ℓ u = false → id (erase ℓ u) = id u)
    {ρ ρ' : Path} {u u' : Value} {k : LoanId}
    (hr : EnvRead Ω' ρ u) (hr' : EnvRead Ω' ρ' u')
    (hn : freshHead ℓ u = false) (hn' : freshHead ℓ u' = false)
    (hid : id u = some k) (hid' : id u' = some k) : ρ' = ρ := by
  obtain ⟨root, Q, hl, hQ, hs⟩ := env_read_erase_path hread hwrite hf hr hn
  obtain ⟨root', Q', hl', hQ', hs'⟩ := env_read_erase_path hread hwrite hf hr' hn'
  have he := hu hs hs' ((hi u hn).trans hid) ((hi u' hn').trans hid')
  have hp := congrArg Path.pos he
  have hproj := congrArg Path.projs he
  change ρ'.pos = ρ.pos at hp
  change Q' = Q at hproj
  rw [hp] at hl'
  have hroot : root' = root := Option.some.inj (hl'.symm.trans hl)
  subst root'
  subst Q'
  exact congrArg₂ Path.mk hp (erasePath_injective hQ' hQ)

theorem loanId_mem {v : Value} {ℓ : LoanId} (h : v.loanId = some ℓ) : ℓ ∈ v.loans := by
  cases v with
  | ifThenElse => cases h
  | mutLoan vis k α₀ α τ ts | cyclicMutLoan vis k Α_c α τ ts | shrLoan vis k α v
  | resLoan res k α₀ α p v vis β₀ β f ts | cyclicResLoan vis k Α_c β₀ β f ts v =>
      simp only [Value.loanId, Option.some.injEq] at h
      subst k
      simp [Value.loans]
  | lit tag lv | var a v | tuple vs | mutBorrow k α₀ α τ₀ τ v | deadMutBorrow α tp tc ov
  | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc v
  | pinnedMutBorrow k α₀ _ tp₀ tp tc v | virtualMutLoan α₀ α v τ ts | fakeMutLoan α v
  | shrBorrow k α₀ τ₀ α τ | deadShrBorrow α τ ov | box v
  | adt T tag cons αs ts vs | bot ov τ | resBorrow | cyclicResBorrow | activatedResBorrow
  | activatedResLoan | fnPtr | variants T tag ts vs V =>
      cases h

theorem write_root_loanId {v w new : Value} {P : PathElems}
    (hw : Write v P new w) (hn : P ≠ []) : w.loanId = v.loanId := by
  cases hw with
  | base hp hv => exact (hn hp).elim
  | ifThenElse hv hp ho hw | var hv hp ho hw | derefBox hv hp ho hw | derefMutBorrow hv hp ho hw
  | cyclicMutBorrow hv hp ho hw | pinnedMutBorrow hv hp ho hw
  | virtualMutLoan hv hp ho hw | fakeMutLoan hv hp ho hw
  | shrLoan hv hp ho hw | bot hv hp ho hw | deadShrBorrow hv hp ho hw | deadMutBorrow hv hp ho hw
  | resLoan hv hp ho hw | cyclicResLoan hv hp ho hw
  | activatedResBorrow hv hp ho hw | activatedResLoan hv hp ho hw
  | fieldTuple hv hg hp ho hw | fieldAdt hv hg hp ho hw | fieldVariants hv hg hp ho hw =>
      subst hv; subst ho
      rfl

theorem fresh_loan_path {v w va r : Value} {P R : PathElems} {ℓ : LoanId} {α : Option Lifetime}
    (hw : Write v P (.shrLoan vis ℓ α va) w) (hread : Read v P va)
    (hf : ℓ ∉ v.loans) (hr : Read w R r) (hid : r.loanId = some ℓ) : R = P := by
  rcases write_read_cases hw hr with ⟨hd, hr⟩ | ⟨Q, hR, hr⟩ | ⟨Q, hP, hn, mid, hr, hw⟩
  · exact (hf (hr.loans_subset ℓ (loanId_mem hid))).elim
  · cases hr with
    | base hQ he =>
        subst Q
        simpa using hR
    | shrLoan hv hQ hr =>
        injection hv with hv₁ hv₂ hv₃ hv₄
        subst_vars
        rename_i inner k β Q hinner
        exact (hf (hread.loans_subset _ (hinner.loans_subset _ (loanId_mem hid)))).elim
    | ifThenElse hv hp hr | var hv hp hr | derefBox hv hp hr | derefMutBorrow hv hp hr
    | cyclicMutBorrow hv hp hr | pinnedMutBorrow hv hp hr
    | virtualMutLoan hv hp hr | fakeMutLoan hv hp hr
    | bot hv hp hr | deadShrBorrow hv hp hr | deadMutBorrow hv hp hr
    | resLoan hv hp hr | cyclicResLoan hv hp hr | activatedResBorrow hv hp hr | activatedResLoan hv hp hr
    | fieldTuple hv hg hp hr | fieldAdt hv hg hp hr | fieldVariants hv hg hp hr =>
        cases hv
  · have hi : mid.loanId = some ℓ := (write_root_loanId hw hn).symm.trans hid
    exact (hf (hr.loans_subset ℓ (loanId_mem hi))).elim

theorem env_fresh_loan_path {Ω Ω' : Env} {π ρ : Path} {v r : Value} {ℓ : LoanId} {α : Option Lifetime}
    (hread : EnvRead Ω π v) (hw : EnvWrite Ω π (.shrLoan vis ℓ α v) Ω')
    (hf : Ω.FreshLoan ℓ) (hr : EnvRead Ω' ρ r) (hid : r.loanId = some ℓ) : ρ = π := by
  cases hw with
  | @base root out hl hw he =>
      subst Ω'
      cases hread with
      | @base root' hl' hread =>
          have he : root' = root := Option.some.inj (hl'.symm.trans hl)
          subst root'
          by_cases hp : ρ.pos = π.pos
          · cases hr with
            | @base new hn hr =>
                rw [hp, Env.lookup_update_self hl] at hn
                have he : new = out := Option.some.inj hn.symm
                subst new
                have hroot := fresh_read hf (EnvRead.base (π := ⟨π.pos, []⟩) hl (.base rfl rfl))
                exact congrArg₂ Path.mk hp (fresh_loan_path hw hread hroot hr hid)
          · cases hr with
            | base hn hr =>
                rw [Env.lookup_update_ne (Ne.symm hp)] at hn
                exact (fresh_read hf (EnvRead.base (π := ρ) hn hr) (loanId_mem hid)).elim

theorem erase_ml_inv {ℓ k : LoanId} {vis : Bool} {α₀ α : Lifetime} {τ : BC.Ty}
    {ts : List BC.Ty} {w : Value}
    (h : erase ℓ w = .mutLoan vis k α₀ α τ ts) (hn : freshHead ℓ w = false) :
    w = .mutLoan vis k α₀ α τ ts := by
  cases w with
  | ifThenElse
  | resBorrow | cyclicResBorrow | resLoan | cyclicResLoan | activatedResBorrow | activatedResLoan =>
      simp only [erase, reduceCtorEq] at h
  | deadMutBorrow _ _ _ _ _ ov | deadShrBorrow _ _ _ ov | bot ov τ =>
      cases ov with
      | none | some _ => grind [erase, freshHead]
  | lit tag lv | var a u | tuple vs | mutLoan vis k α₀ α τ ts
  | mutBorrow k α₀ α τ₀ τ u | cyclicMutLoan vis k Α_c α τ ts
  | cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc u
  | pinnedMutBorrow k α₀ _ tp₀ tp tc u | virtualMutLoan α₀ α u τ ts | fakeMutLoan α u
  | shrLoan vis k α u | shrBorrow k α₀ τ₀ α τ | box u | adt T tag cons αs ts vs | variants T tag ts vs V | fnPtr =>
      grind [erase, freshHead]

theorem nonfresh_of_loanId {ℓ k : LoanId} {v : Value}
    (hi : v.loanId = some k) (hk : k ≠ ℓ) : freshHead ℓ v = false := by
  apply Bool.eq_false_iff.mpr
  intro hf
  obtain ⟨vis, α, u, rfl⟩ := freshHead_true hf
  exact hk (Option.some.inj hi).symm

theorem nonfresh_of_borrowId {ℓ k : LoanId} {v : Value}
    (hi : v.mutBorrowId = some k) : freshHead ℓ v = false := by
  apply Bool.eq_false_iff.mpr
  intro hf
  obtain ⟨vis, α, u, rfl⟩ := freshHead_true hf
  cases hi

theorem compatType_erased {D : BC.DeclCtx} {Δ : TyVarCtx} {ℓ : LoanId}
    {v w : Value} {τ : BC.Ty}
    (hv : v.WeakWellFormed D Δ) (hw : w.WeakWellFormed D Δ)
    (he : erase ℓ w = v) (hc : CompatType D v τ) : CompatType D w τ := by
  exact (compatible_erased hv hw he).trans hc

theorem place_erase {ℓ : LoanId} {α : Option Lifetime} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {v : Value}
    (hread : EnvRead Ω π v) (hw : EnvWrite Ω π (.shrLoan vis ℓ α v) Ω')
    (hf : Ω.FreshLoan ℓ) {σ σ' : Path} {w out : Value} {P : Projs} {k : Capa}
    (hp : PlaceEval Γ Ω' σ w P k out σ') (hr : EnvRead Ω' σ w) (ρ : Path) :
    ∃ ρ', PlaceEval Γ Ω ρ (erase ℓ w) P k (erase ℓ out) ρ' := by
  induction hp generalizing ρ with
  | ifThenElse he hp ih =>
      subst he
      simp only [erase]
      obtain ⟨ρ', hp'⟩ := ih (hr.append (.ifThenElse rfl rfl (.base rfl rfl)))
        (ρ ++ [PathElem.ifThenElse])
      exact ⟨ρ', .ifThenElse rfl hp'⟩
  | enterActivatedResBorrow he hp ih =>
      subst he
      simp only [erase]
      obtain ⟨ρ', hp'⟩ := ih (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
        (ρ ++ [PathElem.loan])
      exact ⟨ρ', .enterActivatedResBorrow rfl hp'⟩
  | enterActivatedResLoan he hp ih =>
      subst he
      simp only [erase]
      obtain ⟨ρ', hp'⟩ := ih (hr.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        (ρ ++ [PathElem.loan])
      exact ⟨ρ', .enterActivatedResLoan rfl hp'⟩
  | enterReservedLoan he hk hp ih =>
      subst he
      simp only [erase]
      obtain ⟨ρ', hp'⟩ := ih (hr.append (.resLoan rfl rfl (.base rfl rfl)))
        (ρ ++ [PathElem.loan])
      exact ⟨ρ', .enterReservedLoan rfl hk hp'⟩
  | @cyclicResBorrow σ σ_l σ' w vc out vis k A β₀ β β_b f b₀ b p ts ps P Q cap he hP hc hl hp ih =>
      subst he
      simp only [erase]
      obtain ⟨Ql, hl'⟩ := env_read_erase hread hw hf hl rfl
      simp only [erase] at hl'
      obtain ⟨ρ', hp'⟩ := ih (hl.append (.cyclicResLoan rfl rfl (.base rfl rfl)))
        ((⟨σ_l.pos, Ql⟩ : Path) ++ [PathElem.loan])
      exact ⟨ρ', .cyclicResBorrow rfl hP hc hl' hp'⟩
  | base hP he =>
      subst he
      exact ⟨ρ, .base hP rfl⟩
  | derefBox he hP hp ih =>
      subst he
      simp only [erase]
      obtain ⟨ρ', hp'⟩ := ih (hr.append (.derefBox rfl rfl (.base rfl rfl)))
        (ρ ++ [PathElem.deref])
      exact ⟨ρ', .derefBox rfl hP hp'⟩
  | derefMutBorrow he hP hk hp ih =>
      subst he
      simp only [erase]
      obtain ⟨ρ', hp'⟩ := ih (hr.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
        (ρ ++ [PathElem.deref])
      exact ⟨ρ', .derefMutBorrow rfl hP hk hp'⟩
  | derefMutBorrowDerefCapa he hP hk hl hp ih =>
      subst he
      simp only [erase]
      obtain ⟨ρ', hp'⟩ := ih (hr.append (.derefMutBorrow rfl rfl (.base rfl rfl)))
        (ρ ++ [PathElem.deref])
      exact ⟨ρ', .derefMutBorrowDerefCapa rfl hP hk hl hp'⟩
  | derefPinnedMutBorrow he hP hk hp ih =>
      subst he
      simp only [erase]
      obtain ⟨ρ', hp'⟩ := ih (hr.append (.pinnedMutBorrow rfl rfl (.base rfl rfl)))
        (ρ ++ [PathElem.deref])
      exact ⟨ρ', .derefPinnedMutBorrow rfl hP hk hp'⟩
  | @derefShrBorrow σ σ_l σ' w vl out k α₀ τ₀ α β τ vis P' cap he hl hc hp ih =>
      subst he
      simp only [erase]
      obtain ⟨Q, hb⟩ := env_read_erase hread hw hf hr rfl
      have hk : k ≠ ℓ := by
        intro he
        subst k
        exact fresh_read hf hb (by simp [erase, Value.loans])
      obtain ⟨Ql, hl'⟩ := env_read_erase hread hw hf hl (by simp [freshHead, hk])
      simp only [erase, if_neg hk] at hl'
      obtain ⟨ρ', hp'⟩ := ih (hl.append (.shrLoan rfl rfl (.base rfl rfl)))
        ((⟨σ_l.pos, Ql⟩ : Path) ++ [PathElem.loan])
      exact ⟨ρ', .derefShrBorrow rfl hl' hc hp'⟩
  | @enterSharedLoan σ σ' w v₀ out vis k α P cap he hk hp ih =>
      subst he
      by_cases he : k = ℓ
      · subst k
        obtain ⟨ρ', hp'⟩ := ih (hr.append (.shrLoan rfl rfl (.base rfl rfl))) ρ
        simpa only [erase, ↓reduceIte] using ⟨ρ', hp'⟩
      · obtain ⟨ρ', hp'⟩ := ih (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
          (ρ ++ [PathElem.loan])
        simp only [erase, if_neg he]
        exact ⟨ρ', .enterSharedLoan rfl hk hp'⟩
  | enterVirtualMutLoan he hk hp ih =>
      subst he
      simp only [erase]
      obtain ⟨ρ', hp'⟩ := ih (hr.append (.virtualMutLoan rfl rfl (.base rfl rfl)))
        (ρ ++ [PathElem.loan])
      exact ⟨ρ', .enterVirtualMutLoan rfl hk hp'⟩
  | enterFakeMutLoan he hp ih =>
      subst he
      simp only [erase]
      obtain ⟨ρ', hp'⟩ := ih (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl)))
        (ρ ++ [PathElem.loan])
      exact ⟨ρ', .enterFakeMutLoan rfl hp'⟩
  | @cyclicMutLoan σ σ_b σ' w vc out vis k A α β tp₀ tp tc₀ tc tf ts P cap he hb hp ih =>
      subst he
      simp only [erase]
      obtain ⟨Qb, hb'⟩ := env_read_erase hread hw hf hb rfl
      simp only [erase] at hb'
      obtain ⟨ρ', hp'⟩ := ih (hb.append (.cyclicMutBorrow rfl rfl (.base rfl rfl)))
        ((⟨σ_b.pos, Qb⟩ : Path) ++ [PathElem.cycle])
      exact ⟨ρ', .cyclicMutLoan rfl hb' hp'⟩
  | enterDeadMutBorrow he hp ih =>
      subst he
      simp only [erase]
      obtain ⟨ρ', hp'⟩ := ih (hr.append (.deadMutBorrow rfl rfl (.base rfl rfl)))
        (ρ ++ [PathElem.bot])
      exact ⟨ρ', .enterDeadMutBorrow rfl hp'⟩
  | enterDeadShrBorrow he hp ih =>
      subst he
      simp only [erase]
      obtain ⟨ρ', hp'⟩ := ih (hr.append (.deadShrBorrow rfl rfl (.base rfl rfl)))
        (ρ ++ [PathElem.bot])
      exact ⟨ρ', .enterDeadShrBorrow rfl hp'⟩
  | enterVirtualBottom he hp ih =>
      subst he
      simp only [erase]
      obtain ⟨ρ', hp'⟩ := ih (hr.append (.bot rfl rfl (.base rfl rfl)))
        (ρ ++ [PathElem.bot])
      exact ⟨ρ', .enterVirtualBottom rfl hp'⟩
  | fieldTuple he hg hP hp ih =>
      subst he
      simp only [erase]
      obtain ⟨ρ', hp'⟩ := ih (hr.append (.fieldTuple rfl hg rfl (.base rfl rfl)))
        (ρ ++ [PathElem.field _])
      refine ⟨ρ', .fieldTuple rfl ?_ hP hp'⟩
      simp [List.getElem?_map, hg]
  | fieldAdt he hg hP hp ih =>
      subst he
      simp only [erase]
      obtain ⟨ρ', hp'⟩ := ih (hr.append (.fieldAdt rfl hg rfl (.base rfl rfl)))
        (ρ ++ [PathElem.field _])
      refine ⟨ρ', .fieldAdt rfl ?_ hP hp'⟩
      simp [List.getElem?_map, hg]
  | fieldVariants he hg hP hp ih =>
      subst he
      simp only [erase]
      obtain ⟨ρ', hp'⟩ := ih (hr.append (.fieldVariants rfl hg rfl (.base rfl rfl)))
        (ρ ++ [PathElem.field _])
      refine ⟨ρ', .fieldVariants rfl ?_ hP hp'⟩
      simp [List.getElem?_map, hg]

theorem weak_insert {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {v : Value} {ℓ : LoanId} {α : Option Lifetime}
    (hs : Ω.WeakWellFormed D Δ Γ) (hr : EnvRead Ω π v)
    (hw : EnvWrite Ω π (.shrLoan vis ℓ α v) Ω') (hf : Ω.FreshLoan ℓ) :
    Ω'.WeakWellFormed D Δ Γ := by
  have hv := hs.read hr
  have hc : BC.Compat D v.toBC (Value.shrLoan vis ℓ α v).toBC := by
    cases vis with
    | true =>
        simp only [Value.toBC]
        exact BC.Compat.symm (.shrLoan rfl (.refl))
    | false =>
        simp only [Value.toBC]
        exact .refl
  have hb := hw.weak_bindings hs.declsWf hs.tyVarsWf hs.bindingsWf hv hr hc
  have hcmb : ∀ {π k Α_c α tp₀ tp tc₀ tc v}, EnvRead Ω π (.cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc v) →
      ∃ ρ w, EnvRead Ω' ρ (.cyclicMutBorrow k Α_c α tp₀ tp tc₀ tc w) ∧ erase ℓ w = v := by
    intro π k A α tp₀ tp tc₀ tc v h
    obtain ⟨Q, w, hn, he, hnf⟩ := env_read_lift hr hw hf h
    obtain ⟨u, rfl, hu⟩ := erase_cmb_inv he hnf
    exact ⟨_, u, hn, hu⟩
  refine ⟨hs.declsWf, hs.tyVarsWf, hb, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro ρ ρ' k u u' hu hu' hi hi'
    by_cases hk : k = ℓ
    · subst k
      exact (env_fresh_loan_path hr hw hf hu' hi').trans (env_fresh_loan_path hr hw hf hu hi).symm
    · exact nonfresh_unique hr hw hf hs.loanUnique (fun u hn => (ids_erased hn).1)
        hu hu' (nonfresh_of_loanId hi hk) (nonfresh_of_loanId hi' hk) hi hi'
  · intro ρ ρ' k u u' hu hu' hi hi'
    exact nonfresh_unique hr hw hf hs.borrowUnique (fun u hn => (ids_erased hn).2)
      hu hu' (nonfresh_of_borrowId hi) (nonfresh_of_borrowId hi') hi hi'
  · intro ρ vis k α₀ α τ ts h
    obtain ⟨Q, ho⟩ := env_read_erase hr hw hf h rfl
    simp only [erase] at ho
    obtain ⟨ρb, β₀, β, tp₀, tp, vc, hmb, hcomp⟩ := hs.mlToMb ho
    rcases hmb with hmb | ⟨τ_c, hmb⟩
    · obtain ⟨R, w, hn, he, hnf⟩ := env_read_lift hr hw hf hmb
      obtain ⟨u, rfl, hu⟩ := erase_mutBorrow_inv he hnf
      exact ⟨_, β₀, β, tp₀, tp, u, Or.inl hn, hcomp⟩
    · obtain ⟨R, w, hn, he, hnf⟩ := env_read_lift hr hw hf hmb
      obtain ⟨u, rfl, hu⟩ := erase_pinnedMutBorrow_inv he hnf
      exact ⟨_, β₀, β, tp₀, tp, u, Or.inr ⟨τ_c, hn⟩, hcomp⟩
  · intro ρ k α₀ α tp₀ tp vc h
    obtain ⟨Q, ho⟩ := env_read_erase hr hw hf h rfl
    simp only [erase] at ho
    obtain ⟨ρl, vis, β₀, β, tf, ts, hml, hcomp⟩ := hs.mbToMl ho
    obtain ⟨R, w, hn, he, hnf⟩ := env_read_lift hr hw hf hml
    have hew := erase_ml_inv he hnf
    subst w
    exact ⟨_, vis, β₀, β, tf, ts, hn, hcomp⟩
  · intro ρ vis k A α tf ts h
    obtain ⟨Q, ho⟩ := env_read_erase hr hw hf h rfl
    simp only [erase] at ho
    obtain ⟨ρb, β, tp₀, tp, tc₀, tc, vc, hmb, hcomp⟩ := hs.cmlToCmb ho
    obtain ⟨ρb', u, hn, he⟩ := hcmb hmb
    have hvo := (hs.read hmb).2.2.1
    have hvn := (hn.weak_value hb).2.2.1
    exact ⟨ρb', β, tp₀, tp, tc₀, tc, u, hn, compatType_erased hvo hvn he hcomp⟩
  · intro ρ k A β tp₀ tp tc₀ tc vc h
    obtain ⟨Q, ho⟩ := env_read_erase hr hw hf h rfl
    simp only [erase] at ho
    obtain ⟨ρl, vis, α, tf, ts, hml, hcomp⟩ := hs.cmbToCml ho
    obtain ⟨R, w, hn, he, hnf⟩ := env_read_lift hr hw hf hml
    have hew := erase_cml_inv he hnf
    subst w
    have hvo := (hs.read ho).2.2.1
    have hvn := (h.weak_value hb).2.2.1
    exact ⟨_, vis, α, tf, ts, hn, compatType_erased hvo hvn rfl hcomp⟩

  · intros; rename_i hl hb
    obtain ⟨Q_l, hl₀⟩ := env_read_erase hr hw hf hl rfl
    obtain ⟨Q_b, hb₀⟩ := env_read_erase hr hw hf hb rfl
    simp only [erase] at hl₀ hb₀
    exact hs.rlRbCompat hl₀ hb₀
  · intros; rename_i hl hb
    obtain ⟨Q_l, hl₀⟩ := env_read_erase hr hw hf hl rfl
    obtain ⟨Q_b, hb₀⟩ := env_read_erase hr hw hf hb rfl
    simp only [erase] at hl₀ hb₀
    exact hs.crlCrbCompat hl₀ hb₀

end BorrowCheck.LLBCA.FreshShared

end
