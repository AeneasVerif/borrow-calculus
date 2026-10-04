module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A proof-only root observation. An accessible reserved current retains its
    shared relation and observer bound to the source; all other pointer heads
    are blocked. A pending RB can remain live but has no direct access rule. -/
def SharedReservedRoot (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx)
    (observe : Bool) (observer : Option Lifetime) (current : BC.Value) : BC.Value → Prop
  | .resLoan α _ c β f =>
      (BC.LftDead Γ α ∨
        (observe = true ∧ BC.SharedSubtype D Δ Γ current c ∧ BC.LftLe Γ α observer)) ∧
        (BC.LftDead Γ β → SharedReservedRoot D Δ Γ observe observer current f)
  | .resBorrow α _ β _ => (¬ BC.LftDead Γ α) ∨ BC.LftDead Γ β
  | .mutLoan α τ => BC.LftDead Γ α → SharedReservedRoot D Δ Γ observe observer current τ
  | .shrLoan _ τ => SharedReservedRoot D Δ Γ observe observer current τ
  | .mutBorrow α _ _ | .shrBorrow α _ => BC.LftDead Γ α
  | .bot _ => True
  | _ => False

theorem SharedReservedRoot.transport {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {observe : Bool} {observer : Option Lifetime}
    {current a b : BC.Value} (h : BC.SharedSubtype D Δ Γ a b)
    (ha : SharedReservedRoot D Δ Γ observe observer current a) :
    SharedReservedRoot D Δ Γ observe observer current b := by
  revert ha
  induction h using BC.SharedSubtype.rec (motive_2 := fun _ _ _ _ _ => True) with
  | refl he => subst he; exact id
  | transRule h₀ h₁ ih₀ ih₁ => exact fun ha => ih₁ (ih₀ ha)
  | resLoan hs ht hα hβ hp hc hf ihc ihf =>
      subst hs; subst ht
      intro ha
      refine ⟨?_, fun hd => ihf (ha.2 (BC.LftDead.leDead hd hβ))⟩
      rcases ha.1 with hd | hc₀
      · exact Or.inl (BC.LftDead.leDead hd hα)
      · exact Or.inr ⟨hc₀.1, .transRule hc₀.2.1 hc, .trans hα hc₀.2.2⟩
  | resBorrow hs ht hα hβ hc hf ih =>
      subst hs; subst ht
      intro ha
      rcases ha with ha | hb
      · exact Or.inl (fun hd => ha (BC.LftDead.leDead hd hα))
      · exact Or.inr (BC.LftDead.leDead hb hβ)
  | resLoanActivate hs ht hd hpc hcf => subst hs; subst ht; exact fun ha => ha.2
  | resBorrowActivate hs ht hd =>
      subst hs; subst ht
      intro ha
      exact ha.resolve_left (fun hn => hn hd)
  | resLoanDeadRight hs ht hd hpc hcf => subst hs; subst ht; exact fun ha => ⟨Or.inl hd, ha⟩
  | resBorrowDeadRight hs ht hd => subst hs; subst ht; exact Or.inr
  | mutLoan hs ht hl hi ih =>
      subst hs; subst ht
      exact fun ha hd => ih (ha (BC.LftDead.leDead hd hl))
  | shrLoan hs ht hi ih => subst hs; subst ht; exact ih
  | mutLoanDeadLeft hs ht hd hi ih => subst hs; subst ht; exact fun ha => ih (ha hd)
  | shrLoanLeft hs ht hi ih => subst hs; subst ht; exact ih
  | mutLoanRight hs ht hi ih =>
      subst hs; subst ht
      intro ha hd
      rw [BC.LftCtx.kill_eq_of_dead hd] at ih
      exact ih ha
  | shrLoanRight hs ht hi ih => subst hs; subst ht; exact ih
  | mutBorrow hs ht hl hc hi ih | shrBorrow hs ht hl hi ih =>
      subst hs; subst ht
      exact fun ha => BC.LftDead.leDead ha hl
  | bot hs ht hc => subst ht; exact fun _ => trivial
  | mutBorrowDeadRight ht hd hc | shrBorrowDeadRight ht hd hc => subst ht; exact fun _ => hd
  | box hs | tuple hs | adt hs | cons hs | consAdt hs | adtStruct hs
  | literalValue hs | symbolicElim hs | symbolicSubtype hs | ifThenElse hs | ifThenElseElim hs =>
      subst hs
      simp only [SharedReservedRoot, false_implies]
  | covariant hs ih | contravariant hs ih | invariant hs hs' ih ih' => trivial

theorem SharedReservedRoot.resLoan {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α β : Option Lifetime} {p c f τ : BC.Value}
    (hb : ¬ BC.LftDead Γ β)
    (h : BC.SharedSubtype D Δ Γ (.resLoan α p c β f) τ) :
    SharedReservedRoot D Δ Γ true α c τ :=
  SharedReservedRoot.transport h ⟨Or.inr ⟨rfl, .refl rfl, .refl rfl⟩, fun hd => (hb hd).elim⟩

theorem SharedReservedRoot.resBorrow {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α β : Option Lifetime} {p f τ current : BC.Value}
    (ha : ¬ BC.LftDead Γ α)
    (h : BC.SharedSubtype D Δ Γ (.resBorrow α p β f) τ) :
    SharedReservedRoot D Δ Γ false none current τ :=
  SharedReservedRoot.transport h (Or.inl ha)

/-- A blocked/reserved view has only a base access, a transparent loan step,
    or the explicitly supported reserved-current step. -/
theorem SharedReservedRoot.access {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {observe : Bool} {observer : Option Lifetime}
    {current σ τ : BC.Value} {P : BC.Projs} {Pi : BC.PathElems}
    {k : BC.Capa} {n : Nat} (hr : SharedReservedRoot D Δ Γ observe observer current σ)
    (hal : σ.AllValidLifetimes Γ) (hacc : AccessFuel Γ n σ P k τ Pi) :
    (P = [] ∧ τ = σ) ∨
    (∃ m inner Q, m < n ∧ AccessFuel Γ m inner P k τ Q ∧ inner.AllValidLifetimes Γ ∧
      BC.SharedSubtype D Δ Γ σ inner) ∨
    (∃ m inner Q, m < n ∧ AccessFuel Γ m inner P k τ Q ∧ inner.AllValidLifetimes Γ ∧
      observe = true ∧ BC.SharedSubtype D Δ Γ current inner ∧
        ∀ γ, k = .deref γ → BC.LftLe Γ (some γ) observer) := by
  cases hacc with
  | base hp ht hi => exact Or.inl ⟨hp, ht⟩
  | enterMutableLoan hv hd hp hi hs =>
      subst hv; subst hp
      exact Or.inr (Or.inl ⟨_, _, _, Nat.lt_succ_self _, hs, hal.2,
        .mutLoanDeadLeft rfl rfl hd (.refl rfl)⟩)
  | enterSharedLoan hv hk hp hi hs =>
      subst hv; subst hp
      exact Or.inr (Or.inl ⟨_, _, _, Nat.lt_succ_self _, hs, hal.2,
        .shrLoanLeft rfl rfl (.refl rfl)⟩)
  | enterReservedLoan hv hl hk hp hi hs =>
      subst hv; subst hp
      rcases hr.1 with hd | ⟨ho, hc, hbound⟩
      · exact (BC.LftDead.iff_not_liveNonempty.mp hd hl).elim
      · refine Or.inr (Or.inr ⟨_, _, _, Nat.lt_succ_self _, hs, hal.2.2.2.1, ho, hc, ?_⟩)
        intro γ he
        rw [he] at hk
        rcases hk with hk | hk | hk | ⟨δ, hd, hle⟩
        · cases hk
        · cases hk
        · cases hk
        · cases hd
          exact .trans hle hbound
  | derefMutBorrow hv hp hi ha hs | derefSharedBorrow hv hp hi ha hs =>
      subst hv
      exact (hr.not_live hal.1).elim
  | derefBox hv hp hi hs | fieldTuple hv hg hp hi hs | fieldCons hv hg hp hi hs =>
      subst hv
      simp only [SharedReservedRoot] at hr

/-- BC place projection commutes with symbol-fact resolution: resolution keeps
    every pointer, loan, box, tuple, and constructor head, and maps components
    pointwise. -/
theorem _root_.BorrowCheck.BC.Access.resolve (S : SymbolFacts) {Γ : BC.LftCtx}
    {σ τ : BC.Value} {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (h : BC.Access Γ σ P k τ Pi) :
    BC.Access Γ (S.resolve σ) P k (S.resolve τ) Pi := by
  induction h with
  | base hp ht hi => subst ht; exact .base hp rfl hi
  | derefBox hv hp hi _ ih =>
      subst hv
      exact .derefBox (by rw [SymbolFacts.resolve]) hp hi ih
  | derefMutBorrow hv hp hi hk _ ih =>
      subst hv
      exact .derefMutBorrow (by rw [SymbolFacts.resolve]) hp hi hk ih
  | derefSharedBorrow hv hp hi hk _ ih =>
      subst hv
      exact .derefSharedBorrow (by rw [SymbolFacts.resolve]) hp hi hk ih
  | enterMutableLoan hv hd hp hi _ ih =>
      subst hv
      exact .enterMutableLoan (by rw [SymbolFacts.resolve]) hd hp hi ih
  | enterSharedLoan hv hk hp hi _ ih =>
      subst hv
      exact .enterSharedLoan (by rw [SymbolFacts.resolve]) hk hp hi ih
  | enterReservedLoan hv hl hk hp hi _ ih =>
      subst hv
      exact .enterReservedLoan (by rw [SymbolFacts.resolve]) hl hk hp hi ih
  | fieldTuple hv hg hp hi _ ih =>
      subst hv
      exact .fieldTuple (by rw [SymbolFacts.resolve])
        (by rw [List.getElem?_map, hg]; rfl) hp hi ih
  | fieldCons hv hg hp hi _ ih =>
      subst hv
      exact .fieldCons (by rw [SymbolFacts.resolve])
        (by rw [List.getElem?_map, hg]; rfl) hp hi ih

/-- `access` for a root observed on the resolved type: the BC access still runs
    on the raw type, whose head agrees with the resolved one at every
    projection step. -/
theorem SharedReservedRoot.access_resolved {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {S : SymbolFacts} {observe : Bool} {observer : Option Lifetime}
    {current σ τ : BC.Value} {P : BC.Projs} {Pi : BC.PathElems}
    {k : BC.Capa} {n : Nat}
    (hr : SharedReservedRoot D Δ Γ observe observer current (S.resolve σ))
    (hal : σ.AllValidLifetimes Γ) (hacc : AccessFuel Γ n σ P k τ Pi) :
    (P = [] ∧ τ = σ) ∨
    (∃ m inner Q, m < n ∧ AccessFuel Γ m inner P k τ Q ∧ inner.AllValidLifetimes Γ ∧
      BC.SharedSubtype D Δ Γ σ inner) ∨
    (∃ m inner Q, m < n ∧ AccessFuel Γ m inner P k τ Q ∧ inner.AllValidLifetimes Γ ∧
      observe = true ∧ BC.SharedSubtype D Δ Γ current (S.resolve inner) ∧
        (∀ γ, k = .deref γ → BC.LftLe Γ (some γ) observer) ∧
        (σ.WellFormed D Δ → inner.WellFormed D Δ)) := by
  cases hacc with
  | base hp ht hi => exact Or.inl ⟨hp, ht⟩
  | enterMutableLoan hv hd hp hi hs =>
      subst hv; subst hp
      exact Or.inr (Or.inl ⟨_, _, _, Nat.lt_succ_self _, hs, hal.2,
        .mutLoanDeadLeft rfl rfl hd (.refl rfl)⟩)
  | enterSharedLoan hv hk hp hi hs =>
      subst hv; subst hp
      exact Or.inr (Or.inl ⟨_, _, _, Nat.lt_succ_self _, hs, hal.2,
        .shrLoanLeft rfl rfl (.refl rfl)⟩)
  | enterReservedLoan hv hl hk hp hi hs =>
      subst hv; subst hp
      simp only [SymbolFacts.resolve] at hr
      rcases hr.1 with hd | ⟨ho, hc, hbound⟩
      · exact (BC.LftDead.iff_not_liveNonempty.mp hd hl).elim
      · refine Or.inr (Or.inr ⟨_, _, _, Nat.lt_succ_self _, hs, hal.2.2.2.1, ho, hc, ?_,
          fun hw => by simp only [BC.Value.WellFormed] at hw; exact hw.2.2.2.1⟩)
        intro γ he
        rw [he] at hk
        rcases hk with hk | hk | hk | ⟨δ, hd, hle⟩
        · cases hk
        · cases hk
        · cases hk
        · cases hd
          exact .trans hle hbound
  | derefMutBorrow hv hp hi ha hs =>
      subst hv
      simp only [SymbolFacts.resolve, SharedReservedRoot] at hr
      exact (hr.not_live hal.1).elim
  | derefSharedBorrow hv hp hi ha hs =>
      subst hv
      simp only [SymbolFacts.resolve, SharedReservedRoot] at hr
      exact (hr.not_live hal.1).elim
  | derefBox hv hp hi hs | fieldTuple hv hg hp hi hs | fieldCons hv hg hp hi hs =>
      subst hv
      simp only [SymbolFacts.resolve, SharedReservedRoot] at hr

/-- `access_usableMutLoan_base` for a resolved comparison. -/
theorem ResolvedSharedSubtype.access_usableMutLoan_base {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {S : SymbolFacts} {β : Option Lifetime} {τ_view σ τ : BC.Value}
    {P : BC.Projs} {k : BC.Capa} {Pi : BC.PathElems}
    (hnotDead : ¬ BC.LftDead Γ β)
    (hall : BC.Value.AllValidLifetimes Γ σ)
    (hshared : ResolvedSharedSubtype D Δ.toBC Γ S (.mutLoan β τ_view) σ)
    (hacc : BC.Access Γ σ P k τ Pi) :
    P = [] ∧ ResolvedSharedSubtype D Δ.toBC Γ S (.mutLoan β τ_view) τ := by
  unfold ResolvedSharedSubtype at hshared ⊢
  simp only [SymbolFacts.resolve] at hshared ⊢
  exact BC.SharedSubtype.access_usableMutLoan_base hnotDead
    (S.allValidLifetimes_resolve hall) hshared (hacc.resolve S)

/-- BC copying commutes with symbol-fact resolution: a copyable conditional
    has copyable alternatives, so whichever alternative resolution selects is
    still copied. -/
theorem _root_.BorrowCheck.BC.Copy.resolve (S : SymbolFacts) {Δ : BC.TyVarCtx}
    {τ τ' : BC.Value} (h : BC.Copy Δ τ τ') :
    BC.Copy Δ (S.resolve τ) (S.resolve τ') := by
  induction h with
  | lit hv ho =>
      subst hv; subst ho
      simp only [SymbolFacts.resolve]
      exact .lit rfl rfl
  | var hv ho ht =>
      subst hv; subst ho
      simp only [SymbolFacts.resolve]
      exact .var rfl rfl ht
  | shrBorrow hv ho =>
      subst hv; subst ho
      simp only [SymbolFacts.resolve]
      exact .shrBorrow rfl rfl
  | tuple hv ho hlen _ ih =>
      subst hv; subst ho
      simp only [SymbolFacts.resolve]
      exact .tuple rfl rfl (by simp only [List.length_map, hlen])
        (fun i hi => by
          simp only [List.getElem_map]
          exact ih i (by simpa only [List.length_map] using hi))
  | shrLoan hv _ ih =>
      subst hv
      simp only [SymbolFacts.resolve]
      exact .shrLoan rfl ih
  | symbolic hv ho =>
      subst hv; subst ho
      simp only [SymbolFacts.resolve]
      exact .symbolic rfl rfl
  | @ifThenElse _ _ _ _ _ _ s hv ho _ _ ih₀ ih₁ =>
      subst hv; subst ho
      simp only [SymbolFacts.resolve]
      cases hg : SymbolFacts.guard S s with
      | none => exact .ifThenElse rfl rfl ih₀ ih₁
      | some b =>
          cases b with
          | true => exact ih₀
          | false => exact ih₁

theorem SharedReservedRoot.copy {D : BC.DeclCtx} {Δ Δc : BC.TyVarCtx} {Γ : BC.LftCtx}
    {observe : Bool} {observer : Option Lifetime} {current σ τ : BC.Value}
    (hr : SharedReservedRoot D Δ Γ observe observer current σ)
    (hal : σ.AllValidLifetimes Γ) (hcp : BC.Copy Δc σ τ) : False := by
  induction hcp with
  | shrLoan hv hi ih => subst hv; exact ih hr hal.2
  | lit hv ho | var hv ho ht | tuple hv ho hn hi ih
  | symbolic hv ho | ifThenElse hv ho hi₀ hi₁ ih₀ ih₁ =>
      subst hv
      simp only [SharedReservedRoot] at hr
  | shrBorrow hv ho =>
      subst hv
      exact (hr.not_live hal.1).elim

theorem SharedReservedRoot.no_adt_access {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {current σ : BC.Value} {T : String} {αs : List (Option Lifetime)} {τs : List BC.Value}
    {P : BC.Projs} {Pi : BC.PathElems} {k : BC.Capa}
    {observer : Option Lifetime}
    (hr : SharedReservedRoot D Δ Γ false observer current σ) (hal : σ.AllValidLifetimes Γ)
    (ha : BC.Access Γ σ P k (.adt T αs τs) Pi) : False := by
  generalize ht : BC.Value.adt T αs τs = target at ha
  induction ha with
  | base hp hv hi => rw [hv] at ht; rw [← ht] at hr; exact hr
  | enterMutableLoan hv hd hp hi ha ih =>
      subst hv
      exact ih (hr hd) hal.2 ht
  | enterSharedLoan hv hk hp hi ha ih => subst hv; exact ih hr hal.2 ht
  | enterReservedLoan hv hl hk hp hi ha ih =>
      subst hv
      rcases hr.1 with hd | ⟨ho, hc, hbound⟩
      · exact BC.LftDead.iff_not_liveNonempty.mp hd hl
      · cases ho
  | derefMutBorrow hv hp hi hc ha ih | derefSharedBorrow hv hp hi hc ha ih =>
      subst hv
      exact hr.not_live hal.1
  | derefBox hv hp hi ha ih | fieldTuple hv hg hp hi ha ih | fieldCons hv hg hp hi ha ih =>
      subst hv
      exact hr

end BorrowCheck.LLBCA

end
