module

public import BorrowCheck.LLBC.Proofs.Sim.Operand.Preservation
@[expose] public section

namespace BorrowCheck.LLBCA.RawRelocation

theorem forward {Ω Ω' : Env} {π ρ : Path} {v u : Value} {τ : BC.Ty}
    {K : Value → Prop} (hr : EnvRead Ω π v) (hw : EnvWrite Ω π (.bot none τ) Ω')
    (hu : EnvRead Ω ρ u) (hK : K u)
    (hkeep : ∀ {a b Q}, Write a Q (.bot none τ) b → Q ≠ [] → K a → K b) :
    ∃ ρ' u', EnvRead (Env.consAnon v Ω') ρ' u' ∧ K u' := by
  obtain ⟨i, P⟩ := π
  obtain ⟨j, R⟩ := ρ
  by_cases hp : (⟨i, P⟩ : Path).IsPrefix ⟨j, R⟩
  · obtain ⟨hi, Q, hQ⟩ := hp
    simp only at hi hQ
    subst j; subst R
    obtain ⟨a, ha, hrest⟩ := hu.split
    cases ha.det hr
    exact ⟨⟨0, Q⟩, u, consAnon_envRead_zero.mpr hrest, hK⟩
  · by_cases hq : (⟨j, R⟩ : Path).IsPrefix ⟨i, P⟩
    · obtain ⟨hi, Q, hQ⟩ := hq
      simp only at hi hQ
      subst i; subst P
      have hn : Q ≠ [] := by
        intro hnil
        subst Q
        exact hp ⟨rfl, by simp⟩
      obtain ⟨a, b, ha, hinner, houter⟩ := hw.split
      cases ha.det hu
      have hb : EnvRead Ω' ⟨j, R⟩ b := by
        simpa only [List.append_nil] using
          houter.read_append.mpr (Read.base (projs := []) rfl rfl)
      exact ⟨⟨j + 1, R⟩, b, consAnon_envRead_succ.mpr hb, hkeep hinner hn hK⟩
    · exact ⟨⟨j + 1, R⟩, u,
        consAnon_envRead_succ.mpr ((hw.read_disjoint ⟨hp, hq⟩).mpr hu), hK⟩

theorem backward {Ω Ω' : Env} {π ρ : Path} {v u : Value} {τ : BC.Ty}
    {K : Value → Prop} (hr : EnvRead Ω π v) (hw : EnvWrite Ω π (.bot none τ) Ω')
    (hu : EnvRead (Env.consAnon v Ω') ρ u) (hK : K u)
    (hnot : ¬ K (.bot none τ))
    (hkeep : ∀ {a b Q}, Write a Q (.bot none τ) b → K b → K a) :
    ∃ source before, Relocated π.pos π.projs source ρ ∧ EnvRead Ω source before ∧ K before := by
  obtain ⟨source, before, hrel, hread, he | ⟨Q, hwrite⟩⟩ :=
    OperandPreservation.relocated_read_origin hr hw hu (fun he => hnot (he ▸ hK))
  · exact ⟨source, before, hrel, hread, he ▸ hK⟩
  · exact ⟨source, before, hrel, hread, hkeep hwrite hK⟩

theorem write_borrowId {v out : Value} {Q : PathElems} {τ : BC.Ty} {ℓ : LoanId}
    (hw : Write v Q (.bot none τ) out) (hi : out.mutBorrowId = some ℓ) :
    v.mutBorrowId = some ℓ := by
  cases hw with
  | ifThenElse hv hp ho => subst ho; simp [Value.mutBorrowId] at hi
  | derefMutBorrow hv hp ho | cyclicMutBorrow hv hp ho | pinnedMutBorrow hv hp ho =>
      subst hv; subst ho; exact hi
  | base hp ho | var hv hp ho | derefBox hv hp ho
  | virtualMutLoan hv hp ho | fakeMutLoan hv hp ho
  | bot hv hp ho | deadShrBorrow hv hp ho | deadMutBorrow hv hp ho | shrLoan hv hp ho | activatedResBorrow hv hp ho
  | activatedResLoan hv hp ho | resLoan hv hp ho | cyclicResLoan hv hp ho
  | fieldTuple hv hg hp ho | fieldAdt hv hg hp ho
  | fieldVariants hv hg hp ho =>
      subst ho; simp [Value.mutBorrowId] at hi

theorem write_mutBorrow_forward {v out : Value} {Q : PathElems} {τ : BC.Ty}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {p₀ p : BC.Ty}
    (hw : Write v Q (.bot none τ) out) (hn : Q ≠ [])
    (hv : ∃ c, v = .mutBorrow ℓ α₀ α p₀ p c) :
    ∃ c, out = .mutBorrow ℓ α₀ α p₀ p c := by
  obtain ⟨c, rfl⟩ := hv
  cases hw with
  | ifThenElse hv => cases hv
  | base hp ho => exact (hn hp).elim
  | derefMutBorrow hv hp ho =>
      cases hv
      exact ⟨_, ho⟩
  | var hv | derefBox hv | cyclicMutBorrow hv | pinnedMutBorrow hv
  | virtualMutLoan hv | fakeMutLoan hv | bot hv | deadShrBorrow hv | deadMutBorrow hv
  | shrLoan hv | activatedResBorrow hv
  | activatedResLoan hv | resLoan hv | cyclicResLoan hv | fieldTuple hv | fieldAdt hv
  | fieldVariants hv => cases hv


theorem write_pinnedMutBorrow_forward {v out : Value} {Q : PathElems} {τ : BC.Ty}
    {ℓ : LoanId} {α₀ : Lifetime} {β_c : Option Lifetime} {p₀ p c₀ : BC.Ty}
    (hw : Write v Q (.bot none τ) out) (hn : Q ≠ [])
    (hv : ∃ c, v = .pinnedMutBorrow ℓ α₀ β_c p₀ p c₀ c) :
    ∃ c, out = .pinnedMutBorrow ℓ α₀ β_c p₀ p c₀ c := by
  obtain ⟨c, rfl⟩ := hv
  cases hw with
  | ifThenElse hv => cases hv
  | base hp ho => exact (hn hp).elim
  | pinnedMutBorrow hv hp ho =>
      cases hv
      exact ⟨_, ho⟩
  | var hv | derefBox hv | cyclicMutBorrow hv | derefMutBorrow hv
  | virtualMutLoan hv | fakeMutLoan hv | bot hv | deadShrBorrow hv | deadMutBorrow hv | shrLoan hv | activatedResBorrow hv
  | activatedResLoan hv | resLoan hv | cyclicResLoan hv | fieldTuple hv | fieldAdt hv
      | fieldVariants hv => cases hv

theorem write_mutBorrow_backward {v out : Value} {Q : PathElems} {τ : BC.Ty}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {p₀ p : BC.Ty}
    (hw : Write v Q (.bot none τ) out) (hv : ∃ c, out = .mutBorrow ℓ α₀ α p₀ p c) :
    ∃ c, v = .mutBorrow ℓ α₀ α p₀ p c := by
  obtain ⟨c, rfl⟩ := hv
  cases hw with
  | ifThenElse hv hp ho => cases ho
  | derefMutBorrow hv hp ho =>
      cases ho
      exact ⟨_, hv⟩
  | base hp ho | var hv hp ho | derefBox hv hp ho
  | cyclicMutBorrow hv hp ho | pinnedMutBorrow hv hp ho | virtualMutLoan hv hp ho
  | fakeMutLoan hv hp ho | bot hv hp ho | deadShrBorrow hv hp ho | deadMutBorrow hv hp ho | shrLoan hv hp ho | activatedResBorrow hv hp ho
  | activatedResLoan hv hp ho | resLoan hv hp ho | cyclicResLoan hv hp ho
  | fieldTuple hv hg hp ho | fieldAdt hv hg hp ho
  | fieldVariants hv hg hp ho => cases ho

theorem write_cyclicMutBorrow_forward {v out : Value} {Q : PathElems} {τ : BC.Ty}
    {ℓ : LoanId} {α : Option Lifetime} {p₀ p c₀ c : BC.Ty}
    (hw : Write v Q (.bot none τ) out) (hn : Q ≠ [])
    (hv : ∃ body, v = .cyclicMutBorrow ℓ Α_c α p₀ p c₀ c body) :
    ∃ body, out = .cyclicMutBorrow ℓ Α_c α p₀ p c₀ c body := by
  obtain ⟨body, rfl⟩ := hv
  cases hw with
  | ifThenElse hv => cases hv
  | base hp ho => exact (hn hp).elim
  | cyclicMutBorrow hv hp ho =>
      cases hv
      exact ⟨_, ho⟩
  | var hv | derefBox hv | derefMutBorrow hv | pinnedMutBorrow hv
  | virtualMutLoan hv | fakeMutLoan hv | bot hv | deadShrBorrow hv | deadMutBorrow hv | shrLoan hv | activatedResBorrow hv
  | activatedResLoan hv | resLoan hv | cyclicResLoan hv | fieldTuple hv | fieldAdt hv
      | fieldVariants hv => cases hv

theorem write_cyclicMutBorrow_backward {v out : Value} {Q : PathElems} {τ : BC.Ty}
    {ℓ : LoanId} {α : Option Lifetime} {p₀ p c₀ c : BC.Ty}
    (hw : Write v Q (.bot none τ) out) (hv : ∃ body, out = .cyclicMutBorrow ℓ Α_c α p₀ p c₀ c body) :
    ∃ body, v = .cyclicMutBorrow ℓ Α_c α p₀ p c₀ c body := by
  obtain ⟨body, rfl⟩ := hv
  obtain ⟨before, P, he, hi⟩ := OperandSafety.write_cyclicBorrow_origin hw
  exact ⟨before, he⟩

theorem write_leaf_forward {v out : Value} {Q : PathElems} {τ : BC.Ty}
    (hw : Write v Q (.bot none τ) out) (hn : Q ≠ [])
    (hleaf : ∀ e, v.childAt e = none) : False := by
  cases hw with
  | ifThenElse hv =>
      subst hv
      have he := hleaf .ifThenElse
      simp [Value.childAt] at he
  | base hp ho => exact hn hp
  | var hv =>
      subst hv
      have he := hleaf .var
      simp [Value.childAt] at he
  | derefBox hv | derefMutBorrow hv | pinnedMutBorrow hv =>
      subst hv
      have he := hleaf .deref
      simp [Value.childAt] at he
  | bot hv =>
      subst hv
      have he := hleaf .bot
      simp [Value.childAt] at he
  | deadShrBorrow hv =>
      subst hv
      have he := hleaf .bot
      simp [Value.childAt] at he
  | deadMutBorrow hv =>
      subst hv
      have he := hleaf .bot
      simp [Value.childAt] at he
  | cyclicMutBorrow hv =>
      subst hv
      have he := hleaf .cycle
      simp [Value.childAt] at he
  | virtualMutLoan hv | fakeMutLoan hv | shrLoan hv | activatedResBorrow hv
  | activatedResLoan hv | resLoan hv | cyclicResLoan hv =>
      subst hv
      have he := hleaf .loan
      simp [Value.childAt] at he
  | fieldTuple hv hg | fieldAdt hv hg | fieldVariants hv hg =>
      subst hv
      simp only [Value.childAt] at hleaf
      have he := (hleaf (.field _)).symm.trans hg
      cases he

theorem write_mutLoan_backward {v out : Value} {Q : PathElems} {τ : BC.Ty}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {f : BC.Ty} {ts : List BC.Ty}
    (hw : Write v Q (.bot none τ) out) (hv : out = .mutLoan vis ℓ α₀ α f ts) : False := by
  subst out
  cases hw with
  | ifThenElse hv hp ho => cases ho
  | base hp ho | var hv hp ho | derefBox hv hp ho | derefMutBorrow hv hp ho
  | cyclicMutBorrow hv hp ho | pinnedMutBorrow hv hp ho
  | virtualMutLoan hv hp ho | fakeMutLoan hv hp ho | bot hv hp ho | deadShrBorrow hv hp ho | deadMutBorrow hv hp ho | shrLoan hv hp ho
  | activatedResBorrow hv hp ho | activatedResLoan hv hp ho | resLoan hv hp ho
  | cyclicResLoan hv hp ho | fieldTuple hv hg hp ho | fieldAdt hv hg hp ho
  | fieldVariants hv hg hp ho => cases ho

theorem write_cyclicMutLoan_backward {v out : Value} {Q : PathElems} {τ : BC.Ty}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {f : BC.Ty} {ts : List BC.Ty}
    (hw : Write v Q (.bot none τ) out) (hv : out = .cyclicMutLoan vis ℓ Α_c α f ts) : False := by
  subst out
  cases hw with
  | ifThenElse hv hp ho => cases ho
  | base hp ho | var hv hp ho | derefBox hv hp ho | derefMutBorrow hv hp ho
  | cyclicMutBorrow hv hp ho | pinnedMutBorrow hv hp ho
  | virtualMutLoan hv hp ho | fakeMutLoan hv hp ho | bot hv hp ho | deadShrBorrow hv hp ho | deadMutBorrow hv hp ho | shrLoan hv hp ho
  | activatedResBorrow hv hp ho | activatedResLoan hv hp ho | resLoan hv hp ho
  | cyclicResLoan hv hp ho | fieldTuple hv hg hp ho | fieldAdt hv hg hp ho
  | fieldVariants hv hg hp ho => cases ho

theorem write_resLoan_backward {v out : Value} {Q : PathElems} {τ : BC.Ty}
    {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {β α : Option Lifetime}
    {p f : BC.Ty} {ts : List BC.Ty}
    (hw : Write v Q (.bot none τ) out)
    (hv : ∃ c, out = .resLoan res ℓ α₀ α p c vis β₀ β f ts) :
    ∃ c, v = .resLoan res ℓ α₀ α p c vis β₀ β f ts := by
  obtain ⟨c, rfl⟩ := hv
  cases hw with
  | ifThenElse hv hp ho => cases ho
  | resLoan hv hp ho =>
      cases ho
      exact ⟨_, hv⟩
  | base hp ho | var hv hp ho | derefBox hv hp ho | derefMutBorrow hv hp ho
  | cyclicMutBorrow hv hp ho | pinnedMutBorrow hv hp ho
  | virtualMutLoan hv hp ho | fakeMutLoan hv hp ho | bot hv hp ho | deadShrBorrow hv hp ho | deadMutBorrow hv hp ho | shrLoan hv hp ho
  | activatedResBorrow hv hp ho | activatedResLoan hv hp ho | cyclicResLoan hv hp ho
  | fieldTuple hv hg hp ho | fieldAdt hv hg hp ho
  | fieldVariants hv hg hp ho => cases ho

theorem write_cyclicResLoan_backward {v out : Value} {Q : PathElems} {τ : BC.Ty}
    {vis : Bool} {ℓ : LoanId} {β₀ β : Lifetime} {f : BC.Ty} {ts : List BC.Ty}
    (hw : Write v Q (.bot none τ) out)
    (hv : ∃ c, out = .cyclicResLoan vis ℓ Α_c β₀ β f ts c) :
    ∃ c, v = .cyclicResLoan vis ℓ Α_c β₀ β f ts c := by
  obtain ⟨c, rfl⟩ := hv
  cases hw with
  | ifThenElse hv hp ho => cases ho
  | cyclicResLoan hv hp ho =>
      cases ho
      exact ⟨_, hv⟩
  | base hp ho | var hv hp ho | derefBox hv hp ho | derefMutBorrow hv hp ho
  | cyclicMutBorrow hv hp ho | pinnedMutBorrow hv hp ho
  | virtualMutLoan hv hp ho | fakeMutLoan hv hp ho | bot hv hp ho | deadShrBorrow hv hp ho | deadMutBorrow hv hp ho | shrLoan hv hp ho
  | activatedResBorrow hv hp ho | activatedResLoan hv hp ho | resLoan hv hp ho
  | fieldTuple hv hg hp ho | fieldAdt hv hg hp ho
  | fieldVariants hv hg hp ho => cases ho

theorem write_resBorrow_backward {v out : Value} {Q : PathElems} {τ : BC.Ty}
    {res_b : Bool} {ℓ : LoanId} {α₀ α β₀ : Lifetime} {β : Option Lifetime}
    {p f₀ f : BC.Ty} {ts : List BC.Ty}
    (hw : Write v Q (.bot none τ) out)
    (hv : out = .resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f) : False := by
  subst out
  cases hw with
  | ifThenElse hv hp ho => cases ho
  | base hp ho | var hv hp ho | derefBox hv hp ho | derefMutBorrow hv hp ho
  | cyclicMutBorrow hv hp ho | pinnedMutBorrow hv hp ho
  | virtualMutLoan hv hp ho | fakeMutLoan hv hp ho | bot hv hp ho | deadShrBorrow hv hp ho | deadMutBorrow hv hp ho | shrLoan hv hp ho
  | activatedResBorrow hv hp ho | activatedResLoan hv hp ho | resLoan hv hp ho
  | cyclicResLoan hv hp ho | fieldTuple hv hg hp ho | fieldAdt hv hg hp ho
  | fieldVariants hv hg hp ho => cases ho

theorem write_cyclicResBorrow_backward {v out : Value} {Q : PathElems} {τ : BC.Ty}
    {ℓ : LoanId} {β₀ : Lifetime} {β : Option Lifetime} {f₀ f p : BC.Ty}
    {ts : List BC.Ty}
    (hw : Write v Q (.bot none τ) out)
    (hv : out = .cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts) : False := by
  subst out
  cases hw with
  | ifThenElse hv hp ho => cases ho
  | base hp ho | var hv hp ho | derefBox hv hp ho | derefMutBorrow hv hp ho
  | cyclicMutBorrow hv hp ho | pinnedMutBorrow hv hp ho
  | virtualMutLoan hv hp ho | fakeMutLoan hv hp ho | bot hv hp ho | deadShrBorrow hv hp ho | deadMutBorrow hv hp ho | shrLoan hv hp ho
  | activatedResBorrow hv hp ho | activatedResLoan hv hp ho | resLoan hv hp ho
  | cyclicResLoan hv hp ho | fieldTuple hv hg hp ho | fieldAdt hv hg hp ho
  | fieldVariants hv hg hp ho => cases ho

theorem mutLoan_forward {Ω Ω' : Env} {π ρ : Path} {v : Value} {τ : BC.Ty}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {f : BC.Ty} {ts : List BC.Ty}
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π (.bot none τ) Ω')
    (hu : EnvRead Ω ρ (.mutLoan vis ℓ α₀ α f ts)) :
    ∃ ρ', EnvRead (Env.consAnon v Ω') ρ' (.mutLoan vis ℓ α₀ α f ts) := by
  have hkeep : ∀ {a b Q}, Write a Q (.bot none τ) b → Q ≠ [] →
      a = .mutLoan vis ℓ α₀ α f ts → b = .mutLoan vis ℓ α₀ α f ts := by
    intro a b Q hwrite hn he
    subst a
    exact (write_leaf_forward hwrite hn (by intro e; simp [Value.childAt])).elim
  obtain ⟨ρ', u', hu', rfl⟩ :=
    forward (K := fun u => u = .mutLoan vis ℓ α₀ α f ts) hr hw hu rfl hkeep
  exact ⟨ρ', hu'⟩

theorem cyclicMutLoan_forward {Ω Ω' : Env} {π ρ : Path} {v : Value} {τ : BC.Ty}
    {vis : Bool} {ℓ : LoanId} {α : Option Lifetime} {f : BC.Ty} {ts : List BC.Ty}
    (hr : EnvRead Ω π v) (hw : EnvWrite Ω π (.bot none τ) Ω')
    (hu : EnvRead Ω ρ (.cyclicMutLoan vis ℓ Α_c α f ts)) :
    ∃ ρ', EnvRead (Env.consAnon v Ω') ρ' (.cyclicMutLoan vis ℓ Α_c α f ts) := by
  have hkeep : ∀ {a b Q}, Write a Q (.bot none τ) b → Q ≠ [] →
      a = .cyclicMutLoan vis ℓ Α_c α f ts → b = .cyclicMutLoan vis ℓ Α_c α f ts := by
    intro a b Q hwrite hn he
    subst a
    exact (write_leaf_forward hwrite hn (by intro e; simp [Value.childAt])).elim
  obtain ⟨ρ', u', hu', rfl⟩ :=
    forward (K := fun u => u = .cyclicMutLoan vis ℓ Α_c α f ts) hr hw hu rfl hkeep
  exact ⟨ρ', hu'⟩

end BorrowCheck.LLBCA.RawRelocation

namespace BorrowCheck.LLBCA

private theorem values_mem_loans {vs : List Value} {ℓ : LoanId} :
    ℓ ∈ Values.loans vs ↔ ∃ v ∈ vs, ℓ ∈ v.loans := by
  induction vs with
  | nil => simp [Values.loans]
  | cons v vs ih => simp [Values.loans, ih, or_and_right, exists_or]

theorem Write.loans_subset_of_nil {v out new : Value} {P : PathElems}
    (h : Write v P new out) (hn : new.loans = []) :
    ∀ ℓ ∈ out.loans, ℓ ∈ v.loans := by
  induction h with
  | ifThenElse hv hp ho hi ih =>
      subst hv; subst ho
      simpa only [Value.loans] using ih hn
  | base hP hout =>
      subst hout
      simp [hn]
  | var hv hP hout hw ih | derefBox hv hP hout hw ih
  | virtualMutLoan hv hP hout hw ih | fakeMutLoan hv hP hout hw ih | bot hv hP hout hw ih | deadShrBorrow hv hP hout hw ih | deadMutBorrow hv hP hout hw ih
  | activatedResBorrow hv hP hout hw ih | activatedResLoan hv hP hout hw ih =>
      subst hv; subst hout
      simpa only [Value.loans] using ih hn
  | derefMutBorrow hv hP hout hw ih | cyclicMutBorrow hv hP hout hw ih
  | pinnedMutBorrow hv hP hout hw ih
  | shrLoan hv hP hout hw ih | resLoan hv hP hout hw ih | cyclicResLoan hv hP hout hw ih =>
      subst hv; subst hout
      intro ℓ hℓ
      simp only [Value.loans, List.mem_cons] at hℓ ⊢
      rcases hℓ with hℓ | hℓ
      · exact .inl hℓ
      · exact .inr (ih hn ℓ hℓ)
  | fieldTuple hv hg hP hout hw ih | fieldAdt hv hg hP hout hw ih
  | fieldVariants hv hg hP hout hw ih =>
      subst hv; subst hout
      intro ℓ hℓ
      simp only [Value.loans] at hℓ ⊢
      obtain ⟨u, hu, hm⟩ := values_mem_loans.mp hℓ
      rcases List.mem_or_eq_of_mem_set hu with hu | rfl
      · exact Values.loans_of_mem hu hm
      · exact Values.loans_of_getElem?_eq_some hg (ih hn ℓ hm)

theorem EnvWrite.loanSet_subset_of_nil {Ω Ω' : Env} {π : Path} {new : Value}
    (h : EnvWrite Ω π new Ω') (hn : new.loans = []) : Ω'.loanSet ⊆ Ω.loanSet := by
  cases h with
  | @base root out hl hw hΩ =>
      subst Ω'
      intro ℓ hℓ
      simp only [Env.loanSet, List.mem_toFinset, Env.loans, List.mem_flatMap] at hℓ ⊢
      obtain ⟨p, hp, hm⟩ := hℓ
      rcases Env.mem_bindings_update Ω π.pos out p hp with hp | ⟨he, rest⟩
      · exact ⟨p, hp, hm⟩
      · rw [he] at hm
        obtain ⟨b, hb⟩ := Env.mem_bindings_of_lookup hl
        exact ⟨(b, root), hb, hw.loans_subset_of_nil hn ℓ hm⟩

theorem EnvWrite.held_loanSet_subset {Ω Ω' : Env} {π : Path} {v : Value} {τ : BC.Ty}
    (h : EnvWrite Ω π (.bot none τ) Ω') (hr : EnvRead Ω π v) :
    (Env.consAnon v Ω').loanSet ⊆ Ω.loanSet := by
  intro ℓ hℓ
  have hm : ℓ ∈ v.loanSet ∨ ℓ ∈ Ω'.loanSet := by
    simpa [Env.loanSet, Env.loans, Env.bindings_consAnon, Value.loanSet] using hℓ
  rcases hm with hm | hm
  · exact hr.loanSet_subset hm
  · exact h.loanSet_subset_of_nil (by simp [Value.loans]) hm

theorem Write.loanSet_subset {v out new : Value} {P : PathElems}
    (h : Write v P new out) : out.loanSet ⊆ v.loanSet ∪ new.loanSet := by
  induction h with
  | ifThenElse hv hp ho hi ih =>
      subst hv; subst ho
      simpa only [Value.loanSet, Value.loans] using ih
  | base hp ho => subst ho; exact Finset.subset_union_right
  | var hv hp ho hi ih | derefBox hv hp ho hi ih
  | virtualMutLoan hv hp ho hi ih | fakeMutLoan hv hp ho hi ih
  | bot hv hp ho hi ih | deadShrBorrow hv hp ho hi ih | deadMutBorrow hv hp ho hi ih
  | activatedResBorrow hv hp ho hi ih | activatedResLoan hv hp ho hi ih =>
      subst hv; subst ho
      simpa only [Value.loanSet, Value.loans] using ih
  | derefMutBorrow hv hp ho hi ih | cyclicMutBorrow hv hp ho hi ih | shrLoan hv hp ho hi ih
  | pinnedMutBorrow hv hp ho hi ih
  | resLoan hv hp ho hi ih | cyclicResLoan hv hp ho hi ih =>
      subst hv; subst ho
      intro k hk
      simp only [Value.loanSet, Value.loans, List.toFinset_cons, Finset.mem_insert,
        Finset.mem_union] at hk ⊢
      rcases hk with hk | hk
      · exact .inl (.inl hk)
      · rcases Finset.mem_union.mp (ih hk) with hk | hk
        · exact .inl (.inr hk)
        · exact .inr hk
  | fieldTuple hv hg hp ho hi ih | fieldAdt hv hg hp ho hi ih
  | fieldVariants hv hg hp ho hi ih =>
      subst hv; subst ho
      intro k hk
      simp only [Value.loanSet, Value.loans, List.mem_toFinset, Finset.mem_union] at hk ⊢
      obtain ⟨u, hu, hm⟩ := values_mem_loans.mp hk
      rcases List.mem_or_eq_of_mem_set hu with hu | rfl
      · exact .inl (Values.loans_of_mem hu hm)
      · rcases Finset.mem_union.mp (ih (by simpa [Value.loanSet] using hm)) with hm | hm
        · exact .inl (Values.loans_of_getElem?_eq_some hg (by simpa [Value.loanSet] using hm))
        · exact .inr (by simpa [Value.loanSet] using hm)

theorem EnvWrite.loanSet_cover {Ω Ω' : Env} {π : Path} {new : Value} {Λ : Finset LoanId}
    (h : EnvWrite Ω π new Ω') (hs : Ω.loanSet ⊆ Λ) (hn : new.loanSet ⊆ Λ) :
    Ω'.loanSet ⊆ Λ := by
  cases h with
  | @base root out hl hw he =>
      subst Ω'
      intro k hk
      simp only [Env.loanSet, List.mem_toFinset, Env.loans, List.mem_flatMap] at hk
      obtain ⟨p, hp, hm⟩ := hk
      rcases Env.mem_bindings_update Ω π.pos out p hp with hp | ⟨he, rest⟩
      · apply hs
        simp only [Env.loanSet, List.mem_toFinset, Env.loans, List.mem_flatMap]
        exact ⟨p, hp, hm⟩
      · rw [he] at hm
        rcases Finset.mem_union.mp (hw.loanSet_subset (by simpa [Value.loanSet] using hm)) with hm | hm
        · exact hs ((EnvRead.base (π := ⟨π.pos, []⟩) hl (.base rfl rfl)).loanSet_subset hm)
        · exact hn hm

end BorrowCheck.LLBCA

end
