module

public import BorrowCheck.LLBCA.Proofs.Sim.BorrowGraph.RetargetAcyclic

@[expose] public section

namespace BorrowCheck.LLBCA

/-- All zero-distance loan targets in a value satisfy the supplied relation. -/
def Value.ZeroBound (R : LoanId → LoanId → Prop) (ℓ : LoanId) (v : Value) : Prop :=
  ∀ ℓ' ∈ v.zeroLoans, R ℓ ℓ'

mutual

/-- A proof-local bound on the zero-distance dependency edges inside a value. -/
def Value.BorrowBound (R : LoanId → LoanId → Prop) : Value → Prop
  | .ifThenElse _ _ v _ _ => v.BorrowBound R
  | .resLoan _ ℓ _ _ _ v _ _ _ _ _ | .cyclicResLoan _ ℓ _ _ _ _ _ v =>
      v.ZeroBound R ℓ ∧ v.BorrowBound R
  | .activatedResLoan _ _ _ _ _ v | .activatedResBorrow _ _ _ _ v => v.BorrowBound R
  | .mutBorrow ℓ _ _ _ _ v => v.ZeroBound R ℓ ∧ v.BorrowBound R
  | .cyclicMutBorrow ℓ _ _ _ _ _ _ v => v.ZeroBound R ℓ ∧ v.BorrowBound R
  | .var _ v => v.BorrowBound R
  | .box v => v.BorrowBound R
  | .tuple vs => Values.BorrowBound R vs
  | .adt _ _ _ _ _ vs => Values.BorrowBound R vs
  | .variants _ _ _ vs _ => Values.BorrowBound R vs
  | .virtualMutLoan _ _ v _ _ => v.BorrowBound R
  | .fakeMutLoan _ v => v.BorrowBound R
  | .shrLoan _ _ _ v => v.BorrowBound R
  | .bot (some v) _ => v.BorrowBound R
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) => v.BorrowBound R
  | _ => True

def Values.BorrowBound (R : LoanId → LoanId → Prop) : List Value → Prop
  | [] => True
  | v :: vs => v.BorrowBound R ∧ Values.BorrowBound R vs

end

theorem Values.borrowBound_iff {R : LoanId → LoanId → Prop} {vs : List Value} :
    Values.BorrowBound R vs ↔ ∀ v ∈ vs, v.BorrowBound R := by
  induction vs with
  | nil => simp [Values.BorrowBound]
  | cons v vs ih => simp [Values.BorrowBound, ih]

theorem Value.BorrowBound.read {R : LoanId → LoanId → Prop}
    {v w : Value} {P : PathElems} (h : v.BorrowBound R) (hr : Read v P w) :
    w.BorrowBound R := by
  induction hr with
  | resLoan hv hp hi ih | cyclicResLoan hv hp hi ih =>
      subst hv
      exact ih h.2
  | activatedResLoan hv hp hi ih | activatedResBorrow hv hp hi ih | ifThenElse hv hp hi ih =>
      subst hv
      exact ih h
  | base hP hw => subst hw; exact h
  | var hv hP hr ih
  | derefBox hv hP hr ih
  | virtualMutLoan hv hP hr ih
  | fakeMutLoan hv hP hr ih
  | shrLoan hv hP hr ih
  | bot hv hP hr ih
  | deadMutBorrow hv hP hr ih
  | deadShrBorrow hv hP hr ih =>
      subst hv
      exact ih h
  | derefMutBorrow hv hP hr ih
  | cyclicMutBorrow hv hP hr ih =>
      subst hv
      exact ih h.2
  | fieldTuple hv hget hP hr ih
  | fieldAdt hv hget hP hr ih =>
      subst hv
      exact ih (Values.borrowBound_iff.mp h _ (List.mem_of_getElem? hget))
  | fieldVariants hv hget hP hr ih =>
      subst hv
      exact ih (Values.borrowBound_iff.mp h _ (List.mem_of_getElem? hget))

theorem Value.BorrowBound.root {R : LoanId → LoanId → Prop}
    {v v_c : Value} {ℓ : LoanId} (h : v.BorrowBound R)
    (hid : v.toBorrowCurrent = some (ℓ, v_c)) :
    v_c.ZeroBound R ℓ := by
  cases v with
  | ifThenElse => cases hid
  | resLoan | cyclicResLoan =>
      cases hid
      exact h.1
  | resBorrow | activatedResLoan | activatedResBorrow | cyclicResBorrow => cases hid
  | mutBorrow id α₀ α τ_p current
  | cyclicMutBorrow id Α_c α τ_p_0 τ_p τ_c_0 τ_c current =>
      cases hid
      exact h.1
  | lit q l
  | var name v
  | tuple vs
  | box v
  | deadMutBorrow α τ_p τ_c v
  | mutLoan vis id α₀ α τ_f τs
  | cyclicMutLoan vis id Α_c α τ_f τs
  | virtualMutLoan α₀ α v τ_f τs
  | fakeMutLoan α v
  | shrLoan vis id α v
  | shrBorrow id α₀ τ₀ α τ
  | deadShrBorrow α τ v
  | adt T n cons αs τs vs
  | variants T n τs vs V
  | bot v τ
  | fnPtr f τs τ_fn => cases hid

/-- Every binding obeys the same relation on zero-distance dependencies. -/
def Env.BorrowBound (R : LoanId → LoanId → Prop) (Ω : Env) : Prop :=
  ∀ {i v}, Ω.lookup i = some v → v.BorrowBound R

theorem Env.BorrowBound.read {R : LoanId → LoanId → Prop} {Ω : Env}
    (h : Ω.BorrowBound R) {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    v.BorrowBound R := by
  cases hr with
  | base hlookup hread => exact (h hlookup).read hread

theorem Env.BorrowBound.direct {R : LoanId → LoanId → Prop} {Ω : Env}
    (h : Ω.BorrowBound R) {ℓ ℓ' : LoanId} (hd : DirectBorrowDep Ω ℓ ℓ' 0) :
    R ℓ ℓ' := by
  cases hd with
  | borrow houter hborrow hinner htarget hn => omega
  | loan houter hborrow hinner htarget hn =>
      exact ((h.read houter).root hborrow) ℓ'
        (hinner.mem_zeroLoans hn.symm htarget)

theorem Value.borrowBound_of_reads {R : LoanId → LoanId → Prop} (v : Value)
    (h : ∀ {P w w_c ℓ}, Read v P w →
      w.toBorrowCurrent = some (ℓ, w_c) → w_c.ZeroBound R ℓ) :
    v.BorrowBound R := by
  revert h
  apply Value.rec
    (motive_1 := fun v => (∀ {P w w_c ℓ}, Read v P w →
      w.toBorrowCurrent = some (ℓ, w_c) → w_c.ZeroBound R ℓ) →
      v.BorrowBound R)
    (motive_2 := fun vs => ∀ v ∈ vs, (∀ {P w w_c ℓ}, Read v P w →
      w.toBorrowCurrent = some (ℓ, w_c) → w_c.ZeroBound R ℓ) →
      v.BorrowBound R)
    (motive_3 := fun v? => ∀ v, v? = some v →
      (∀ {P w w_c ℓ}, Read v P w →
        w.toBorrowCurrent = some (ℓ, w_c) → w_c.ZeroBound R ℓ) →
      v.BorrowBound R)
    (t := v)
  case ifThenElse =>
    intro s b v τ_i_0 τ ih h
    exact ih (fun hr => h (.ifThenElse rfl rfl hr))
  case resLoan =>
    intro res ℓ a₀ α p c vis b₀ β f ts ih h
    exact ⟨h (.base rfl rfl) rfl, ih (fun hr => h (.resLoan rfl rfl hr))⟩
  case cyclicResLoan =>
    intro vis ℓ Α_c b₀ β f ts c ih h
    exact ⟨h (.base rfl rfl) rfl, ih (fun hr => h (.cyclicResLoan rfl rfl hr))⟩
  case activatedResLoan =>
    intro α p c β f v ih h
    exact ih (fun hr => h (.activatedResLoan rfl rfl hr))
  case activatedResBorrow =>
    intro α p β f v ih h
    exact ih (fun hr => h (.activatedResBorrow rfl rfl hr))
  case resBorrow | cyclicResBorrow => intros; trivial
  case lit => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case shrBorrow => intros; trivial
  case fnPtr => intros; trivial
  case var =>
    intro name v ih h
    exact ih (fun hr => h (.var rfl rfl hr))
  case box =>
    intro v ih h
    exact ih (fun hr => h (.derefBox rfl rfl hr))
  case mutBorrow =>
    intro ℓ α₀ α τ_p_0 τ_p v ih h
    exact ⟨h (.base rfl rfl) rfl,
      ih (fun hr => h (.derefMutBorrow rfl rfl hr))⟩
  case cyclicMutBorrow =>
    intro ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v ih h
    exact ⟨h (.base rfl rfl) rfl,
      ih (fun hr => h (.cyclicMutBorrow rfl rfl hr))⟩
  case virtualMutLoan =>
    intro α₀ α v τ_f τs ih h
    exact ih (fun hr => h (.virtualMutLoan rfl rfl hr))
  case fakeMutLoan =>
    intro α v ih h
    exact ih (fun hr => h (.fakeMutLoan rfl rfl hr))
  case shrLoan =>
    intro vis ℓ α v ih h
    exact ih (fun hr => h (.shrLoan rfl rfl hr))
  case deadMutBorrow =>
    intro α τ_p_0 τ_p τ_c_0 τ_c v ih h
    cases v with
    | none => trivial
    | some v => exact ih v rfl (fun hr => h (.deadMutBorrow rfl rfl hr))
  case deadShrBorrow =>
    intro α τ₀ τ v ih h
    cases v with
    | none => trivial
    | some v => exact ih v rfl (fun hr => h (.deadShrBorrow rfl rfl hr))
  case bot =>
    intro v τ ih h
    cases v with
    | none => trivial
    | some v => exact ih v rfl (fun hr => h (.bot rfl rfl hr))
  case tuple =>
    intro vs ih h
    apply Values.borrowBound_iff.mpr
    intro v hv
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hv
    exact ih v hv (fun hr => h (.fieldTuple rfl hi rfl hr))
  case adt =>
    intro T n cons αs τs vs ih h
    apply Values.borrowBound_iff.mpr
    intro v hv
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hv
    exact ih v hv (fun hr => h (.fieldAdt rfl hi rfl hr))
  case variants =>
    intro T n τs vs V ih h
    apply Values.borrowBound_iff.mpr
    intro v hv
    obtain ⟨i, hi⟩ := List.getElem?_of_mem hv
    exact ih v hv (fun hr => h (.fieldVariants rfl hi rfl hr))
  case nil => simp
  case cons =>
    intro v vs ih iht w hw h
    rcases List.mem_cons.mp hw with rfl | hw
    · exact ih h
    · exact iht w hw h
  case none => simp
  case some =>
    intro v ih w heq h
    cases heq
    exact ih h

theorem Env.borrowBound_self (Ω : Env) :
    Ω.BorrowBound (fun ℓ ℓ' => BorrowDep Ω ℓ ℓ' 0) := by
  intro i v hlookup
  apply v.borrowBound_of_reads
  intro P w w_c ℓ hread hid ℓ' hmem
  obtain ⟨Q, u, hinner, hloan, hz⟩ := Value.zeroLoans_read hmem
  exact .single (.loan (.base (π := ⟨i, P⟩) hlookup hread) hid hinner hloan hz.symm)

private theorem List.forall_set_transfer {α : Type} {P : α → Prop}
    {xs : List α} {i : Nat} {x y : α}
    (hget : xs[i]? = some x) (hy : P x → P y)
    (h : ∀ z ∈ xs, P z) : ∀ z ∈ xs.set i y, P z := by
  induction xs generalizing i with
  | nil => simp at hget
  | cons head tail ih =>
      cases i with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          subst head
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hy (h x (by simp))
          · exact h z (by simp [hz])
      | succ i =>
          simp only [List.getElem?_cons_succ] at hget
          intro z hz
          rcases List.mem_cons.mp hz with rfl | hz
          · exact h z (by simp)
          · exact ih hget (fun z hz => h z (by simp [hz])) z hz

private theorem Values.zeroBound_iff {R : LoanId → LoanId → Prop} {ℓ : LoanId}
    {vs : List Value} :
    (∀ ℓ' ∈ Values.zeroLoans vs, R ℓ ℓ') ↔ ∀ v ∈ vs, v.ZeroBound R ℓ := by
  induction vs with
  | nil => simp [Values.zeroLoans]
  | cons v vs ih =>
      constructor
      · intro h w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact fun ℓ' hmem => h ℓ' (List.mem_append_left _ hmem)
        · exact ih.mp (fun ℓ' hmem => h ℓ' (List.mem_append_right _ hmem)) w hw
      · intro h ℓ' hmem
        rcases List.mem_append.mp hmem with hmem | hmem
        · exact h v (by simp) ℓ' hmem
        · exact ih.mpr (fun w hw => h w (by simp [hw])) ℓ' hmem

/-- Replacing a subtree transports both its external zero-loan constraints and
    its internal edges. No restriction on the write path is needed. -/
theorem Write.borrowBound {R : LoanId → LoanId → Prop}
    {v out old new : Value} {P : PathElems}
    (hw : Write v P new out) (hr : Read v P old)
    (hzero : ∀ ℓ, old.ZeroBound R ℓ → new.ZeroBound R ℓ)
    (hnew : new.BorrowBound R) :
    (∀ ℓ, v.ZeroBound R ℓ → out.ZeroBound R ℓ) ∧
      (v.BorrowBound R → out.BorrowBound R) := by
  induction hw with
  | activatedResLoan hv hp ho hi ih | activatedResBorrow hv hp ho hi ih
  | ifThenElse hv hp ho hi ih =>
      subst hv; subst hp; subst ho
      exact ih (hr.after_child rfl) hzero hnew
  | resLoan hv hp ho hi ih | cyclicResLoan hv hp ho hi ih =>
      subst hv; subst hp; subst ho
      obtain ⟨hz, hb⟩ := ih (hr.after_child rfl) hzero hnew
      constructor
      · intro k h ℓ' hmem
        simp only [Value.zeroLoans, List.mem_cons] at hmem
        rcases hmem with rfl | hmem
        · exact h _ List.mem_cons_self
        · exact hz k (fun id hid => h id (List.mem_cons_of_mem _ hid)) ℓ' hmem
      · intro h
        exact ⟨hz _ h.1, hb h.2⟩
  | base hP hout =>
      subst hP
      subst hout
      have heq := Read.det hr (.base rfl rfl)
      subst old
      exact ⟨hzero, fun _ => hnew⟩
  | var hv hP hout hw ih
  | virtualMutLoan hv hP hout hw ih
  | fakeMutLoan hv hP hout hw ih
  | shrLoan hv hP hout hw ih
  | bot hv hP hout hw ih
  | deadMutBorrow hv hP hout hw ih
  | deadShrBorrow hv hP hout hw ih =>
      subst hv
      subst hP
      subst hout
      simp only [Read.cons_iff, Value.childAt, Option.some.injEq] at hr
      obtain ⟨_, rfl, hr⟩ := hr
      exact ih hr hzero hnew
  | derefBox hv hP hout hw ih =>
      subst hv
      subst hP
      subst hout
      simp only [Read.cons_iff, Value.childAt, Option.some.injEq] at hr
      obtain ⟨_, rfl, hr⟩ := hr
      exact ⟨fun _ _ => by simp [Value.ZeroBound, Value.zeroLoans],
        (ih hr hzero hnew).2⟩
  | derefMutBorrow hv hP hout hw ih
  | cyclicMutBorrow hv hP hout hw ih =>
      subst hv
      subst hP
      subst hout
      simp only [Read.cons_iff, Value.childAt, Option.some.injEq] at hr
      obtain ⟨_, rfl, hr⟩ := hr
      obtain ⟨hz, hb⟩ := ih hr hzero hnew
      exact ⟨fun _ _ => by simp [Value.ZeroBound, Value.zeroLoans],
        fun h => ⟨hz _ h.1, hb h.2⟩⟩
  | fieldTuple hv hget hP hout hw ih
  | fieldAdt hv hget hP hout hw ih =>
      subst hv
      subst hP
      subst hout
      simp only [Read.cons_iff, Value.childAt, hget, Option.some.injEq] at hr
      obtain ⟨_, rfl, hr⟩ := hr
      obtain ⟨hz, hb⟩ := ih hr hzero hnew
      constructor
      · intro ℓ h
        exact Values.zeroBound_iff.mpr
          (List.forall_set_transfer hget (hz ℓ) (Values.zeroBound_iff.mp h))
      · intro h
        exact Values.borrowBound_iff.mpr
          (List.forall_set_transfer hget hb (Values.borrowBound_iff.mp h))
  | fieldVariants hv hget hP hout hw ih =>
      subst hv
      subst hP
      subst hout
      simp only [Read.cons_iff, Value.childAt, hget, Option.some.injEq] at hr
      obtain ⟨_, rfl, hr⟩ := hr
      obtain ⟨hz, hb⟩ := ih hr hzero hnew
      constructor
      · intro ℓ h
        exact Values.zeroBound_iff.mpr
          (List.forall_set_transfer hget (hz ℓ) (Values.zeroBound_iff.mp h))
      · intro h
        exact Values.borrowBound_iff.mpr
          (List.forall_set_transfer hget hb (Values.borrowBound_iff.mp h))

theorem Env.BorrowBound.write {R : LoanId → LoanId → Prop}
    {Ω Ω' : Env} {π : Path} {old new : Value}
    (h : Ω.BorrowBound R) (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old)
    (hzero : ∀ ℓ, old.ZeroBound R ℓ → new.ZeroBound R ℓ)
    (hnew : new.BorrowBound R) : Ω'.BorrowBound R := by
  cases hw with
  | base hlookup hwrite hout =>
      subst Ω'
      cases hr with
      | base hlookup' hread =>
          rw [hlookup] at hlookup'
          cases hlookup'
          intro i v hget
          by_cases hi : π.pos = i
          · subst i
            rw [Env.lookup_update_self hlookup] at hget
            cases hget
            exact (hwrite.borrowBound hread hzero hnew).2 (h hlookup)
          · rw [Env.lookup_update_ne hi] at hget
            exact h hget

private theorem Values.borrowBound_transfer {R : LoanId → LoanId → Prop}
    {vs ws : List Value} (hlen : vs.length = ws.length)
    (h : ∀ i (hi : i < vs.length), vs[i].BorrowBound R → ws[i].BorrowBound R)
    (hv : Values.BorrowBound R vs) : Values.BorrowBound R ws := by
  apply Values.borrowBound_iff.mpr
  intro w hw
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
  exact h i (by omega)
    (Values.borrowBound_iff.mp hv _ (List.getElem_mem (by omega)))

/-- Retargeting can change pointer paths but preserves their zero-edge bound. -/
theorem Subtype.borrowBound {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v w : Value}
    {R : LoanId → LoanId → Prop} (h : Subtype D Δ Γ Α Λ v w)
    (hb : v.BorrowBound R) : w.BorrowBound R := by
  revert hb
  apply Subtype.rec (t := h)
    (motive_1 := fun _ _ v w _ => v.BorrowBound R → w.BorrowBound R)
    (motive_2 := fun _ _ _ _ => True)
  case literalValue | symbolicElim | symbolicSubtype | fnPtr =>
    intros; subst_vars; trivial
  case ifThenElse =>
    intros; subst_vars
    rename_i ih hb
    exact ih hb
  case ifThenElse => intros; trivial
  case resLoan =>
    intro Α Λ source target c c' res res' vis vis' ℓ a₀ b₀ α α' β β'
      p p' f ts ts' hs ht ha hb hp hc hpre hseq hd hf hty hvis ih ihf h
    subst hs; subst ht
    refine ⟨?_, ih h.2⟩
    intro id hm
    rw [hc.zeroLoans] at hm
    exact h.1 id hm
  case cyclicResLoan | activatedResLoanRight | activatedResBorrowRight =>
    intros; subst_vars; assumption
  case resBorrow | cyclicResBorrow => intros; subst_vars; trivial
  case activatedResLoan | activatedResBorrow | activatedResLoanLeft | activatedResBorrowLeft =>
    intros; subst_vars; rename_i ih h
    exact ih h
  case resLoan | resBorrow | cyclicResLoan | cyclicResBorrow | activatedResLoan | activatedResBorrow =>
    intros; trivial
  case refl => intros; subst_vars; assumption
  case transRule =>
    intro Α Λ v₀ v₁ v₂ h₀ h₁ ih₀ ih₁ hb
    exact ih₁ (ih₀ hb)
  case mutBorrow =>
    intro Α Λ source target ℓ α₀ α β τ_p_0 τ_p τ'_p v_c w_c
      hsource htarget hge hpromise hinner ih hb
    subst source
    subst target
    refine ⟨?_, ih hb.2⟩
    intro ℓ' hmem
    rw [hinner.zeroLoans] at hmem
    exact hb.1 ℓ' hmem
  case cyclicMutBorrow => intros; subst_vars; assumption
  case deadMutBorrow =>
    intro Α Λ source target α β τ_p_0 τ_p τ'_p τ_c_0 τ_c τ'_c v? hs ht hge hp hc hb
    subst source
    subst target
    cases v? with
    | none => trivial
    | some w => exact hb
  case shrBorrow => intros; subst_vars; trivial
  case deadShrBorrow =>
    intro Α Λ source target α β τ₀ τ τ' v? hs ht hge hview hb
    subst source
    subst target
    cases v? with
    | none => trivial
    | some w => exact hb
  case mutLoan => intros; subst_vars; trivial
  case cyclicMutLoan => intros; subst_vars; trivial
  case virtualMutLoan => intros; subst_vars; apply_assumption; assumption
  case fakeMutLoan => intros; subst_vars; apply_assumption; assumption
  case virtualMutLoanDeadLeft =>
    intro Α Λ v v' inner α₀ α τ_f τs vl hv hd hlen hfirst hlast hsubs htos ihs hb
    subst v
    have hchain : ∀ i (hi : i ≤ (τ_f :: τs).length),
        (vl[i]'(by omega)).BorrowBound R := by
      intro i hi
      induction i with
      | zero => rw [hfirst]; exact hb
      | succ i ih => exact ihs i (by omega) (ih (by omega))
    simpa only [hlast] using hchain (τ_f :: τs).length le_rfl
  case fakeMutLoanDeadLeft => intros; subst_vars; apply_assumption; assumption
  case shrLoan => intros; subst_vars; apply_assumption; assumption
  case shrLoanDeadLeft => intros; subst_vars; apply_assumption; assumption
  case box => intros; subst_vars; apply_assumption; assumption
  case tuple =>
    intros
    subst_vars
    apply Values.borrowBound_transfer
    · assumption
    · assumption
    · assumption
  case adt | variants | consVariants | variantsCons | variantsAdt =>
    intros
    subst_vars
    apply Values.borrowBound_transfer
    · assumption
    · assumption
    · assumption
  case bot | mutBorrowDeadRight | shrBorrowDeadRight =>
    intros; subst_vars; apply_assumption; assumption
  case botBotEmpty => intros; subst_vars; trivial
  case botBotValue => intros; subst_vars; apply_assumption; assumption
  case deadMutBorrowValue => intros; subst_vars; apply_assumption; assumption
  case deadShrBorrowValue => intros; subst_vars; apply_assumption; assumption
  case virtualMutLoanRight => intros; subst_vars; apply_assumption; assumption
  case fakeMutLoanRight => intros; subst_vars; apply_assumption; assumption
  case shrLoanRight => intros; subst_vars; apply_assumption; assumption
  case lit => intros; trivial
  case var => intros; trivial
  case tuple => intros; trivial
  case mutBorrow => intros; trivial
  case cyclicMutBorrow => intros; trivial
  case deadMutBorrow => intros; trivial
  case mutLoan => intros; trivial
  case cyclicMutLoan => intros; trivial
  case virtualMutLoan => intros; trivial
  case fakeMutLoan => intros; trivial
  case shrBorrow => intros; trivial
  case shrLoan => intros; trivial
  case deadShrBorrow => intros; trivial
  case box => intros; trivial
  case bot => intros; trivial
  case adt => intros; trivial
  case variants => intros; trivial
  case fnPtr => intros; trivial

theorem Value.BorrowBound.mono {R S : LoanId → LoanId → Prop} {v : Value}
    (h : v.BorrowBound R) (hRS : ∀ {a b}, R a b → S a b) : v.BorrowBound S := by
  apply v.borrowBound_of_reads
  intro P w w_c ℓ hr hid ℓ' hm
  exact hRS (((h.read hr).root hid) ℓ' hm)

theorem Env.BorrowBound.mono {R S : LoanId → LoanId → Prop} {Ω : Env}
    (h : Ω.BorrowBound R) (hRS : ∀ {a b}, R a b → S a b) : Ω.BorrowBound S :=
  fun hget => (h hget).mono hRS

theorem Env.borrowBound_consAnon_iff {R : LoanId → LoanId → Prop}
    {Ω : Env} {v : Value} :
    (Env.consAnon v Ω).BorrowBound R ↔ v.BorrowBound R ∧ Ω.BorrowBound R := by
  constructor
  · intro h
    refine ⟨h (i := 0) rfl, ?_⟩
    intro i w hget
    exact h (i := i + 1) hget
  · rintro ⟨hv, hΩ⟩ i w hget
    cases i with
    | zero => cases hget; exact hv
    | succ i => exact hΩ hget

theorem Env.borrowBound_consAnonList_iff {R : LoanId → LoanId → Prop}
    {Ω : Env} {vs : List Value} :
    (Env.consAnonList vs Ω).BorrowBound R ↔
      Values.BorrowBound R vs ∧ Ω.BorrowBound R := by
  induction vs with
  | nil => simp [Env.consAnonList, Values.BorrowBound]
  | cons v vs ih =>
      simp only [Env.consAnonList, Env.borrowBound_consAnon_iff, ih,
        Values.BorrowBound, and_assoc]

theorem Env.BorrowBound.acyclic {R : LoanId → LoanId → Prop} {Ω : Env}
    (h : Ω.BorrowBound R) (htrans : ∀ {a b c}, R a b → R b c → R a c)
    (hirr : ∀ ℓ, ¬ R ℓ ℓ) :
    Ω.BorrowDepAcyclic := by
  have lift : ∀ {a b n}, BorrowDep Ω a b n → n = 0 → R a b := by
    intro a b n hd
    induction hd with
    | single hd =>
        intro hn
        rw [hn] at hd
        exact h.direct hd
    | trans hn h₀ h₁ ih₀ ih₁ =>
        intro hz
        exact htrans (ih₀ (by omega)) (ih₁ (by omega))
  intro ℓ n hd
  by_cases hn : n = 0
  · exact False.elim (hirr ℓ (lift hd hn))
  · omega

theorem Env.BorrowBound.acyclic_of_origin {Ω Ω' : Env}
    (h : Ω'.BorrowBound (fun a b => BorrowDep Ω a b 0))
    (hacyc : Ω.BorrowDepAcyclic) : Ω'.BorrowDepAcyclic :=
  h.acyclic (fun h₀ h₁ => .trans rfl h₀ h₁)
    (fun _ hd => by have := hacyc hd; omega)

end BorrowCheck.LLBCA

end
