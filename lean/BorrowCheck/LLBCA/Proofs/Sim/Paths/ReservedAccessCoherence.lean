module

public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessB
public import BorrowCheck.LLBCA.Proofs.Typing.InitialLoanPath
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedCurrent
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.LLBCA.Proofs.Typing.WeakViewWellFormed

@[expose] public section

namespace BorrowCheck.BC

def AccessCoherent (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (source : Value) : Prop :=
  ∀ {σ : Value} {P : Projs} {Pi : PathElems} {α : Lifetime} {p c f : Value},
    σ.AllValidLifetimes Γ → SharedSubtype D Δ Γ source σ →
    Access Γ σ P .immut (.resLoan (some α) p c none f) Pi → LftLive Γ α → False

theorem AccessCoherent.mono {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : AccessCoherent D Δ Γ source) (hs : SharedSubtype D Δ Γ source target) :
    AccessCoherent D Δ Γ target := by
  intro σ P Pi α p c f hl hview ha hα
  exact h hl (.transRule hs hview) ha hα



theorem AccessCoherent.resLoan_empty_observer
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α : Option Lifetime} {p c f : Value}
    (h : AccessCoherent D Δ Γ (.resLoan α p c none f))
    (hl : (Value.resLoan α p c none f).AllValidLifetimes Γ) : α = none := by
  cases α with
  | none => rfl
  | some α =>
      exact (h hl (.refl rfl) (.base rfl rfl rfl) (BC.LftLiveOptV_free.mp hl.unfoldStep.1)).elim

/-- `AccessCoherent.resLoan_empty_observer` for a locally closed `Option LftVar` lifetime. -/
theorem AccessCoherent.resLoan_empty_observer_var
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {α : Option LftVar} {p c f : Value}
    (h : AccessCoherent D Δ Γ (.resLoan α p c none f))
    (hl : (Value.resLoan α p c none f).AllValidLifetimes Γ) (hlc : LftVar.ClosedIn [] α) :
    α = none := by
  rcases α with _ | ⟨a⟩ | b
  · rfl
  · exact (h hl (.refl rfl) (.base rfl rfl rfl) (BC.LftLiveOptV_free.mp hl.unfoldStep.1)).elim
  · exact (LftVar.LC_nil_iff.mp hlc b rfl).elim

theorem AccessCoherent.box {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {c : Value}
    (h : AccessCoherent D Δ Γ (.box c)) : AccessCoherent D Δ Γ c := by
  intro σ P Pi α p c' f hl hs ha hα
  exact h (σ := .box σ) (BC.Value.AllValidLifetimes.ofUnfoldStep hl) (.box rfl rfl hs) (.derefBox rfl rfl rfl ha) hα

/-- Re-wrapping a shared view of the child with the unchanged promise uses
    SharedSubtype-MutableBorrow, which asks the promise `well_formed`. -/
theorem AccessCoherent.mutBorrow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a : Lifetime} {p c : Value}
    (h : AccessCoherent D Δ Γ (.mutBorrow (some a) p c))
    (hl : (Value.mutBorrow (some a) p c).AllValidLifetimes Γ) :
    AccessCoherent D Δ Γ c := by
  intro σ P Pi α p' c' f hlσ hs ha hα
  exact h (σ := .mutBorrow (some a) p σ) (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.1, hl.unfoldStep.2.1, hlσ⟩)
    (.mutBorrow (α := some _) (β := some _) rfl rfl (.refl rfl) (.refl rfl) hs.of_empty_alpha)
    (.derefMutBorrow rfl rfl rfl (.inr (.inl rfl)) ha) hα

theorem AccessCoherent.shrBorrow {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a : Lifetime} {c : Value}
    (h : AccessCoherent D Δ Γ (.shrBorrow (some a) c))
    (hl : (Value.shrBorrow (some a) c).AllValidLifetimes Γ) :
    AccessCoherent D Δ Γ c := by
  intro σ P Pi α p c' f hlσ hs ha hα
  exact h (σ := .shrBorrow (some a) σ) (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.1, hlσ⟩) (.shrBorrow (α := some _) (β := some _) rfl rfl (.refl rfl) hs)
    (.derefSharedBorrow rfl rfl rfl (.inl rfl) ha) hα

theorem AccessCoherent.resLoan_current {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {a : Lifetime} {β : Option Lifetime} {p c f : Value}
    (h : AccessCoherent D Δ Γ (.resLoan (some a) p c ↑β f))
    (hl : (Value.resLoan (some a) p c ↑β f).AllValidLifetimes Γ) :
    AccessCoherent D Δ Γ c := by
  intro σ P Pi α p' c' f' hlσ hs ha hα
  exact h (σ := .resLoan (some a) p σ ↑β f) (BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hl.unfoldStep.1, hl.unfoldStep.2.1, hl.unfoldStep.2.2.1, hlσ, hl.unfoldStep.2.2.2.2⟩)
    (.resLoan (α := some _) (α' := some _) rfl rfl (.refl rfl) (.refl rfl) (.refl rfl)
        hs.of_empty_alpha
      (.refl rfl))
    (.enterReservedLoan (α := some _) rfl (BC.LftLiveOptV_free.mp hl.unfoldStep.1)
      (.inr (.inl rfl)) rfl rfl ha) hα

private theorem coherent_live_set {Γ : LftCtx} {vs : List Value} {v : Value}
    (h : Values.AllValidLifetimes Γ vs) (hv : v.AllValidLifetimes Γ) (i : Nat) :
    Values.AllValidLifetimes Γ (vs.set i v) := by
  induction vs generalizing i with
  | nil => trivial
  | cons w ws ih =>
      cases i with
      | zero => exact (BC.Values.AllValidLifetimes.ofUnfoldStep ⟨hv, h.unfoldStep.2⟩)
      | succ i => exact (BC.Values.AllValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, ih h.unfoldStep.2 i⟩)

private theorem coherent_shared_set {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs : List Value} {i : Nat} {v : Value} (hi : i < vs.length)
    (h : SharedSubtype D Δ Γ vs[i] v) :
    ∀ j (hj : j < vs.length),
      SharedSubtype D Δ Γ vs[j] ((vs.set i v)[j]'(by simpa using hj)) := by
  intro j hj
  by_cases he : j = i
  · subst j
    simpa only [List.getElem_set_self] using h
  · simp only [List.getElem_set, if_neg (Ne.symm he)]
    exact .refl rfl

theorem AccessCoherent.tuple_field {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs : List Value} {i : Nat} (hi : i < vs.length)
    (h : AccessCoherent D Δ Γ (.tuple vs)) (hl : Values.AllValidLifetimes Γ vs) :
    AccessCoherent D Δ Γ vs[i] := by
  intro σ P Pi α p c f hlσ hs ha hα
  exact h (σ := .tuple (vs.set i σ))
    (BC.Value.AllValidLifetimes.ofUnfoldStep (coherent_live_set hl hlσ i))
    (.tuple rfl rfl (by simp) (coherent_shared_set hi hs))
    (.fieldTuple (i := i) rfl (by simp [hi]) rfl rfl ha) hα

theorem AccessCoherent.cons_field {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {n : Nat} {args vs : List Value} {i : Nat} (hi : i < vs.length)
    (h : AccessCoherent D Δ Γ (.cons T n args vs)) (hl : Values.AllValidLifetimes Γ vs) :
    AccessCoherent D Δ Γ vs[i] := by
  intro σ P Pi α p c f hlσ hs ha hα
  exact h (σ := .cons T n args (vs.set i σ))
    (BC.Value.AllValidLifetimes.ofUnfoldStep (coherent_live_set hl hlσ i))
    (.cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp)
      (coherent_shared_set hi hs))
    (.fieldCons (f := i) rfl (by simp [hi]) rfl rfl ha) hα

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- Proof-only classification of the sources of an extended shared subtyping
    judgement whose target is a reserved loan with a live current lifetime and an
    empty future lifetime (the counterpart of `CurrentReservedRoot`,
    `ReservedCurrent`, specialized to the information used here). -/
private def ExtLiveReservedRoot (Γ : BC.LftCtx) : BC.Value → Prop
  | .resLoan α _ _ β f =>
      BC.LftDead Γ (BC.LftVar.toFree? β) ∧
        (¬ BC.LftDead Γ (BC.LftVar.toFree? α) ∨ ExtLiveReservedRoot Γ f)
  | .mutLoan α c => BC.LftDead Γ (BC.LftVar.toFree? α) ∧ ExtLiveReservedRoot Γ c
  | .shrLoan _ c => ExtLiveReservedRoot Γ c
  | _ => False

private theorem ExtLiveReservedRoot.backward {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {m : BC.ExtSubtypeMode} (hm : ExtModeLive Γ m)
    {source target : BC.Value} (h : BC.ExtSubtype D Δ (.ext Γ) ∅ m source target)
    (ht : ExtLiveReservedRoot Γ target) : ExtLiveReservedRoot Γ source := by
  revert hm ht
  generalize hΓx : (BC.ExtLftCtx.ext Γ) = Γx at h
  generalize (∅ : BC.LftSet) = Α at h
  have hseal : ∀ {Γy : BC.ExtLftCtx}, BC.ExtLftCtx.ext Γ = Γy → BC.ExtLftCtx.ext Γ = Γy.seal := by
    intro Γy he
    subst he
    exact (BC.ExtLftCtx.seal_ext Γ).symm
  have hkill : ∀ {Γy : BC.ExtLftCtx} {α : Option Lifetime}, BC.ExtLftCtx.ext Γ = Γy →
      BC.LftDead Γ α → BC.ExtLftCtx.ext Γ = Γy.seal.kill α := by
    intro Γy α he hd
    subst he
    rw [BC.ExtLftCtx.seal_ext, BC.ExtLftCtx.kill_ext, BC.LftCtx.kill_eq_of_dead hd]
  induction h using BC.ExtSubtype.recSV (motive_2 := fun _ _ _ _ _ _ => True) with
  | refl hv hw _ =>
      intro _ ht
      subst hv
      subst hw
      exact ht
  | literalValue _ hw =>
      intro _ ht
      subst hw
      simp only [BC.Literal.Val.toType, ExtLiveReservedRoot] at ht
  | transRule _ _ ih₀₁ ih₁₂ =>
      intro hm ht
      exact ih₀₁ (hseal hΓx) hm (ih₁₂ (hseal hΓx) hm ht)
  | mutBorrow _ hw _ _ _ _ _ _ =>
      intro _ ht
      subst hw
      simp only [ExtLiveReservedRoot] at ht
  | shrBorrow _ hw _ _ _ _ =>
      intro _ ht
      subst hw
      simp only [ExtLiveReservedRoot] at ht
  | mutLoan hv hw hle _ _ ih =>
      intro hm ht
      subst hv
      subst hw
      subst hΓx
      simp only [ExtLiveReservedRoot, BC.LftVar.toFree?_monadLift] at ht ⊢
      exact ⟨ht.1.leDead hle, ih (hseal rfl) hm.strict ht.2⟩
  | resBorrow _ hw _ _ _ _ _ _ _ =>
      intro _ ht
      subst hw
      simp only [ExtLiveReservedRoot] at ht
  | resBorrowActivate _ hw _ _ _ =>
      intro _ ht
      subst hw
      simp only [ExtLiveReservedRoot] at ht
  | resBorrowRight _ hw _ =>
      intro _ ht
      subst hw
      simp only [ExtLiveReservedRoot] at ht
  | resLoan hv hw hge hle _ _ _ _ _ _ ihf =>
      intro hm ht
      subst hv
      subst hw
      subst hΓx
      simp only [ExtLiveReservedRoot, BC.LftVar.toFree?_monadLift] at ht ⊢
      refine ⟨ht.1.leDead hle, ?_⟩
      rcases ht.2 with hlive | hf
      · exact Or.inl (fun hd => hlive (hd.leDead hge))
      · exact Or.inr (ihf (hseal rfl) hm.strict hf)
  | resLoanActivate hv hw _ _ hle _ _ _ _ ihf =>
      intro hm ht
      subst hv
      subst hw
      subst hΓx
      simp only [ExtLiveReservedRoot, BC.LftVar.toFree?_monadLift] at ht ⊢
      exact ⟨ht.1.leDead hle, Or.inr (ihf (hseal rfl) hm.strict ht.2)⟩
  | resLoanDeadRight hv hw _ hd _ _ _ _ _ =>
      intro _ ht
      subst hv
      subst hw
      subst hΓx
      simp only [ExtLiveReservedRoot, BC.LftVar.toFree?_monadLift] at ht ⊢
      refine ⟨ht.1, ?_⟩
      rcases ht.2 with hlive | hf
      · exact (hlive hd).elim
      · exact hf
  | shrLoan hv hw _ _ _ ih =>
      intro hm ht
      subst hv
      subst hw
      simp only [ExtLiveReservedRoot] at ht ⊢
      subst hΓx
      exact ih (BC.ExtLftCtx.restrict_ext Γ _).symm hm ht
  | shrLoanSubsumed hv hw _ _ _ _ _ ih =>
      intro hm ht
      subst hv
      subst hw
      simp only [ExtLiveReservedRoot]
      subst hΓx
      exact ih (BC.ExtLftCtx.restrict_ext Γ _).symm hm ht
  | box _ hw _ _ =>
      intro _ ht
      subst hw
      simp only [ExtLiveReservedRoot] at ht
  | bot _ hw _ _ _ =>
      intro _ ht
      subst hw
      simp only [ExtLiveReservedRoot] at ht
  | mutLoanDeadLeft hv hw _ hd _ ih =>
      intro hm ht
      subst hv
      subst hw
      subst hΓx
      simp only [ExtLiveReservedRoot, BC.LftVar.toFree?_monadLift]
      exact ⟨hd, ih rfl hm.strict ht⟩
  | shrLoanDeadLeft hv hw _ _ _ ih =>
      intro hm ht
      subst hv
      subst hw
      simp only [ExtLiveReservedRoot]
      subst hΓx
      exact ih (BC.ExtLftCtx.restrict_ext Γ _).symm hm ht
  | mutLoanRight hv hw _ _ _ _ ih =>
      intro hm ht
      subst hv
      subst hw
      simp only [ExtLiveReservedRoot, BC.LftVar.toFree?_monadLift] at ht
      subst hΓx
      exact ih (hkill rfl ht.1) hm.strict ht.2
  | mutLoanSame hv hw _ _ ih =>
      intro hm ht
      subst hv
      subst hw
      simp only [ExtLiveReservedRoot, BC.LftVar.toFree?_monadLift] at ht
      exact ih (hseal hΓx) hm.strict ht.2
  | shrLoanRight hv hw _ _ ih =>
      intro hm ht
      subst hv
      subst hw
      simp only [ExtLiveReservedRoot] at ht
      subst hΓx
      exact ih (BC.ExtLftCtx.restrict_ext Γ _).symm hm ht
  | tuple _ hw _ _ _ _ _ =>
      intro _ ht
      subst hw
      simp only [ExtLiveReservedRoot] at ht
  | adt _ hw _ _ _ _ _ _ _ _ =>
      intro _ ht
      subst hw
      simp only [ExtLiveReservedRoot] at ht
  | cons _ hw _ _ _ _ _ _ _ =>
      intro _ ht
      subst hw
      simp only [ExtLiveReservedRoot] at ht
  | consAdt _ hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      intro _ ht
      subst hw
      simp only [ExtLiveReservedRoot] at ht
  | adtStruct _ hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      intro _ ht
      subst hw
      simp only [ExtLiveReservedRoot] at ht
  | fnPtr _ _ _ _ _ hv₁ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      intro _ ht
      obtain ⟨_, _, _, rfl⟩ := BorrowCheck.BC.Value.eq_fnPtr_of_mapOptLifetimes hv₁
      simp only [ExtLiveReservedRoot] at ht
  | symbolicElim _ hw _ =>
      intro _ ht
      subst hw
      simp only [ExtLiveReservedRoot] at ht
  | symbolicSubtype _ hw _ _ _ =>
      intro _ ht
      subst hw
      simp only [ExtLiveReservedRoot] at ht
  | ifThenElse _ hw _ _ _ _ =>
      intro _ ht
      subst hw
      simp only [ExtLiveReservedRoot] at ht
  | sharedShrLoanLeft hv hw _ _ ih =>
      intro hm ht
      subst hv
      subst hw
      simp only [ExtLiveReservedRoot]
      subst hΓx
      exact ih (BC.ExtLftCtx.restrict_ext Γ _).symm hm ht
  | sharedBot _ hw _ _ =>
      intro _ ht
      subst hw
      simp only [ExtLiveReservedRoot] at ht
  | sharedMutLoanRight hv hw _ _ _ ih =>
      intro _ ht
      subst hv
      subst hw
      simp only [ExtLiveReservedRoot, BC.LftVar.toFree?_monadLift] at ht
      subst hΓx
      exact ih (hkill rfl ht.1) (ExtModeLive.sharedStrict _) ht.2
  | sharedResLoan hv hw _ hge hle _ _ _ _ _ ihf =>
      intro _ ht
      subst hv
      subst hw
      subst hΓx
      simp only [ExtLiveReservedRoot, BC.LftVar.toFree?_monadLift] at ht ⊢
      refine ⟨ht.1.leDead hle, ?_⟩
      rcases ht.2 with hlive | hf
      · exact Or.inl (fun hd => hlive (hd.leDead hge))
      · exact Or.inr (ihf (hseal rfl) (ExtModeLive.sharedStrict _) hf)
  | sharedResLoanActivate hv hw _ _ _ _ _ =>
      intro _ ht
      subst hv
      subst hw
      simp only [ExtLiveReservedRoot, BC.LftVar.toFree?_monadLift] at ht ⊢
      exact ⟨ht.1, Or.inr ht.2⟩
  | mutBorrowExists _ hw _ _ _ _ _ _ =>
      intro _ ht
      subst hw
      simp only [ExtLiveReservedRoot] at ht
  | sharedMutLoanExists _ hw hmρ hle _ _ _ =>
      intro hm ht
      subst hw
      subst hΓx
      simp only [ExtLiveReservedRoot, BC.LftVar.toFree?_monadLift] at ht
      exact (hm.2 _ hmρ (ht.1.leDead hle)).elim
  | sharedResLoanExists _ hw hmρ _ hle _ _ _ _ _ _ =>
      intro hm ht
      subst hw
      subst hΓx
      simp only [ExtLiveReservedRoot, BC.LftVar.toFree?_monadLift] at ht
      exact (hm.2 _ hmρ (ht.1.leDead hle)).elim
  | sharedResBorrowExists _ hw _ _ _ _ _ _ =>
      intro _ ht
      subst hw
      simp only [ExtLiveReservedRoot] at ht
  | sharedAdtStructView _ hw _ _ _ _ _ _ _ _ _ =>
      intro _ ht
      subst hw
      simp only [ExtLiveReservedRoot] at ht
  | sharedConsAdtView _ hw _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ =>
      intro _ ht
      subst hw
      simp only [ExtLiveReservedRoot] at ht
  | covariant _ _ => trivial
  | contravariant _ _ => trivial
  | invariant _ _ _ _ => trivial

private theorem ExtLiveReservedRoot.target {Γ : BC.LftCtx} {α : Lifetime}
    {p c f : BC.Value} (hα : BC.LftLive Γ α) :
    ExtLiveReservedRoot Γ (.resLoan (some α) p c none f) := by
  simp only [ExtLiveReservedRoot]
  exact ⟨.empty, .inl (fun hd => hd.not_live hα)⟩

private theorem no_live_reserved_empty_future
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {V : Finset LoanId} {v : Value} {ρ : Path}
    (hV : V ⊆ Ω.loanSet) (hr : EnvRead Ω ρ v) (hz : Env.ZeroReach Ω V v)
    {α : Lifetime} {p c f : BC.Value} (hα : BC.LftLive Γ α)
    {m : BC.ExtSubtypeMode} (hm : ExtModeLive Γ m)
    (hs : SharedSubtypeVT D Δ Γ m v (.resLoan (some α) p c none f))
    (hprov : Value.ShcProv Γ Ω m v)
    (htc : (BC.Value.resLoan (some α) p c none f).Closed) : False := by
  have hw := Env.wellFormed_read_at (hD := hwf.declsWf) hwf.bindingsWf hr
  have hv := hwf.allLive_of_envRead hr
  have hroot : ∀ {σ : BC.Value}, BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m σ
      (.resLoan (some α) p c none f) → ExtLiveReservedRoot Γ σ :=
    fun h => ExtLiveReservedRoot.backward hm h (ExtLiveReservedRoot.target hα)
  have hρ : ∀ {ρ' β' : Option Lifetime}, m = .sharedExists ρ' → BC.LftLe Γ ρ' β' →
      BC.LftDead Γ β' → False :=
    fun hmE hle hd => hm.2 _ hmE (hd.leDead hle)
  cases hs with
  | resLoan he ha hb hp hc hmem hs =>
      subst v
      have hd := (hroot hs).1
      simp only [BC.LftVar.toFree?_monadLift] at hd
      exact (hd.leDead hb).not_live hv.2.2.1
  | resLoanExists he hmE _ ha hb hp hc hmem hs =>
      subst v
      have hd := (hroot hs).1
      simp only [BC.LftVar.toFree?_monadLift] at hd
      exact hρ hmE hb hd
  | mutLoan he hl hmem hs | virtualMutLoan he hl hmem hs | cyclicResLoan he hl hmem hs =>
      subst v
      have hd := (hroot hs).1
      simp only [BC.LftVar.toFree?_monadLift] at hd
      exact (hd.leDead hl).not_live hv.1
  | mutLoanExists he hmE hl hmem hs | virtualMutLoanExists he hmE hl hmem hs
  | cyclicResLoanExists he hmE hl hmem hs =>
      subst v
      have hd := (hroot hs).1
      simp only [BC.LftVar.toFree?_monadLift] at hd
      exact hρ hmE hl hd
  | resBorrow he ha hb hmem hf hs =>
      exact hroot hs
  | resBorrowExists he hmE ha hb hmem hp hs =>
      exact hroot hs
  | activatedResLoan he htarget hd hp hc hi =>
      injection htarget with hα'
      rw [BC.LftVar.some_free_eq_monadLift] at hα'
      subst hα'
      exact hd.not_live hα
  | resLoanDeadRight htarget hd hp hf hi =>
      injection htarget with hα'
      rw [BC.LftVar.some_free_eq_monadLift] at hα'
      subst hα'
      exact hd.not_live hα
  | virtualMutLoanSkip he hi =>
      subst v
      exact no_live_reserved_empty_future hwf hacyc hV
        (hr.append (.virtualMutLoan rfl rfl (.base rfl rfl)))
        (hz.elem (.virtualMutLoan rfl rfl (.base rfl rfl)) rfl) hα hm hi
        (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) htc
  | fakeMutLoanSkip he hi =>
      subst v
      exact no_live_reserved_empty_future hwf hacyc hV
        (hr.append (.fakeMutLoan rfl rfl (.base rfl rfl)))
        (hz.elem (.fakeMutLoan rfl rfl (.base rfl rfl)) rfl) hα hm hi
        (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) htc
  | botEnter he hi =>
      subst v
      exact no_live_reserved_empty_future hwf hacyc hV
        (hr.append (.bot rfl rfl (.base rfl rfl)))
        (hz.elem (.bot rfl rfl (.base rfl rfl)) rfl) hα hm hi
        (hprov.child (e := .bot) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) htc
  | shrLoanLeft he hi =>
      subst v
      exact no_live_reserved_empty_future hwf hacyc hV
        (hr.append (.shrLoan rfl rfl (.base rfl rfl)))
        (hz.elem (.shrLoan rfl rfl (.base rfl rfl)) rfl) hα hm hi
        (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) htc
  | activatedResLoanSkip he hi =>
      subst v
      exact no_live_reserved_empty_future hwf hacyc hV
        (hr.append (.activatedResLoan rfl rfl (.base rfl rfl)))
        (hz.elem (.activatedResLoan rfl rfl (.base rfl rfl)) rfl) hα hm hi
        (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) htc
  | activatedResBorrowSkip he hi =>
      subst v
      exact no_live_reserved_empty_future hwf hacyc hV
        (hr.append (.activatedResBorrow rfl rfl (.base rfl rfl)))
        (hz.elem (.activatedResBorrow rfl rfl (.base rfl rfl)) rfl) hα hm hi
        (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) htc
  | ghost he hi =>
      subst v
      exact no_live_reserved_empty_future hwf hacyc hV
        (hr.append (.ghost rfl rfl (.base rfl rfl)))
        (hz.elem (.ghost rfl rfl (.base rfl rfl)) rfl) hα hm hi
        (hprov.child (e := .loan) rfl (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ _ _ => by simp) (fun _ _ _ _ _ _ he => nomatch he)
          (fun _ _ _ _ _ _ _ _ _ _ _ _ => by simp)) htc
  | @cyclicMutLoan _ _ _ _ vis ℓ Α_c a β τ_f τ_view τ_seq he hmem hs =>
      subst v
      -- TODO(exadt-w3): SharedSubtype-CyclicMutableLoan now relates the view through the
      -- pinned relation `pn` (reference 30384077). Missing: `SharedSubtypeVT.trans` along a
      -- `Pin` (its steps bind lifetimes and may use longer shared-exists modes); the argument
      -- below still uses a single extended-subtyping step.
      have hs := (sorry : ∀ {a b : BC.Value}, Pin D Δ (.ext Γ) ∅ m a b →
        BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m a b) hs
      obtain ⟨π_b, b, promise₀, promise, current₀, current, child, hborrow, -⟩ := hwf.cmlToCmb hr
      have hread := hborrow.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))
      have hchild := Env.wellFormed_read_at (hD := hwf.declsWf) hwf.bindingsWf hread
      have hprovC : Value.ShcProv Γ Ω m child := hprov.cml_content hborrow
      have hshcB : Value.SatBelowMode Γ ∅ m child := hprovC.satBelowMode
      have hbaseView :=
        HasType.sharedView hm.1 hwf.declsWf hshcB hchild hw.2.2.1 hmem
          (hwf.toWellFormed.cmbContent_hasType hr hborrow)
      have htarget : BC.ExtSubtype D Δ.toBC (.ext Γ) ∅ m τ_view
          (.resLoan (some α) p c none f) :=
        BC.ExtSubtype.trans_ext
          (BC.SharedSubtype.toExt hm.1 (.sharedMutLoanRight rfl rfl rfl (.refl rfl))) hs
      have hview := SharedSubtypeVT.trans hm.1 hwf.declsWf hchild hshcB hbaseView htarget
      have hid : (Value.cyclicMutLoan vis ℓ Α_c a τ_f τ_seq).toMutOrCyclicLoan = some ℓ := rfl
      have hnot := hz.not_mem hacyc hid
      have hmemℓ : ℓ ∈ Ω.loanSet := hr.loanSet_subset
        (by simpa [Value.loanSet] using Value.toMutOrCyclicLoan_mem_loans hid)
      have hdecr := Env.ZeroReach.card_lt hV hmemℓ hnot
      exact no_live_reserved_empty_future hwf hacyc
        (Env.ZeroReach.insert_subset hV hr hid) hread (hz.jump hborrow rfl hid) hα hm hview hprovC htc
  | lit he ht => simp only [reduceCtorEq] at ht
  | symbolicElim he ht | symbolicSubtype he ht
  | ifThenElseTrue he ht | ifThenElseFalse he ht => cases ht
  | var he ht | mutBorrow he ht | mutBorrowExists he ht | cyclicMutBorrow he ht
  | cyclicMutBorrowExists he ht | deadMutBorrow he ht | deadMutBorrowExists he ht
  | shrBorrow he ht | deadShrBorrow he ht | fakeMutLoan he ht | fakeMutLoanExists he ht
  | shrLoan he ht | cyclicResBorrow he ht | cyclicResBorrowExists he ht
  | activatedResBorrow he ht | box he ht | tuple he ht
  | botBot he ht | adt he ht | adtView he ht | cons he ht => cases ht
  | resBorrowRight ht | bot ht | mutLoanRight ht | shrLoanRight ht => cases ht
  | existsSubsume =>
      /- TODO(exadt-w1): SharedSubtype-Exists-Subsume: `v ⊑ τ₁` with
         `τ₁ ≤ &res_loan(α, p, c, ∅, f)` in a live mode, so `τ₁` has a live reserved root
         (`ExtLiveReservedRoot.backward`). Needs the statement generalised from the
         reserved-loan target to a target with a live reserved root, by induction on the view
         derivation (the value does not decrease at this node). -/
      sorry
  | lower hmρ hle hs =>
      -- TODO(exadt-w3): SharedSubtype-Lower case: the inner view in `shared-exists(ρ)` has the same value (no decrease of the termination measure) and needs `ShcProv` at the longer mode `shared-exists(ρ)`.
      sorry
  | fnPtr he ht => cases ht
termination_by (Ω.loanSet.card - V.card, sizeOf v)
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    first
    | apply Prod.Lex.left
      assumption
    | apply Prod.Lex.right
      omega

theorem Env.WellFormedAndLive.no_live_reserved_empty_future
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {ρ : Path} {v : Value} {α : Lifetime} {p c f : BC.Value}
    (hr : EnvRead Ω ρ v) (hα : BC.LftLive Γ α)
    {m : BC.ExtSubtypeMode} (hm : ExtModeLive Γ m)
    (hs : SharedSubtypeVT D Δ Γ m v (.resLoan (some α) p c none f))
    (hprov : Value.ShcProv Γ Ω m v) : False :=
  BorrowCheck.LLBCA.no_live_reserved_empty_future hwf hacyc (Finset.empty_subset _) hr .empty hα
    hm hs hprov
    (hs.closed hwf.declsWf (Env.wellFormed_read_at (hD := hwf.declsWf) hwf.bindingsWf hr))

theorem Env.WellFormedAndLive.accessCoherent
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    {ρ : Path} {v : Value} {source : BC.Value} {m : BC.ExtSubtypeMode}
    (hm : ExtModeLive Γ m)
    (hr : EnvRead Ω ρ v) (hs : SharedSubtypeVT D Δ Γ m v source) :
    BC.AccessCoherent D Δ.toBC Γ source := by
  intro σ P Pi α p c f hl hview ha hα
  have hv := Env.wellFormed_read_at (hD := hwf.declsWf) hwf.bindingsWf hr
  have hprovs : Value.ShcProv Γ Ω m v ∧ Env.LoansHiddenSat Γ Ω ∧ σ.AllValidLifetimes Γ.toBC := by
    /- TODO(exadt-w3): S-ADT. `SharedSubtypeVT.trans` and the shared access need the provenance
       of the mode (`m = shared-exists(ρ)`: `v` saturated below `ρ`, `Value.HiddenSatBelow`),
       the saturation of the shared loans of `Ω` (`Env.LoansHiddenSat`, from `HiddenSaturated`
       and `hidden(Ω) ⊆ hidden(Γ)`), and the validity of the view `σ` in `toBC(Γ)` (the shared
       access continues below a dereferenced shared borrow in `shared-exists(β)`, saturated only
       for `β ∉ hidden(Γ)`); `BC.AccessCoherent` quantifies over every `σ` valid in `Γ`, and the
       access coherence (a well-formedness fact) carries none of the three. -/
    sorry
  have hs' := SharedSubtypeVT.trans hm.1 hwf.declsWf hv hprovs.1.satBelowMode
    hs (BC.SharedSubtype.toExt hm.1 hview)
  have hB : SharedSubtypeVTSatB D Δ Γ Ω v σ := by
    /- TODO(exadt-w1): the shared access runs on bounded views (`placeEval_shared_subtypeB`):
       the view `hs'` of `v` must be bounded (`SharedSubtypeVTB U`, with `Value.BoundsVisible`
       and `Value.ShcProvU` for its bounds). It is when `m` is `shared-strict` (as at the caller
       `SharedCorePrefix`); otherwise the hypothesis `hs` must be stated on a bounded view by
       the callers (`EnvRead.project_initial_loan`). -/
    sorry
  obtain ⟨out, π, hp, hrelB, hout⟩ := placeEval_shared_subtypeB hwf (fun hb => hwf.sbToSl hb)
    hprovs.2.1 hacyc ha (.immut rfl rfl) v hB ρ ρ (hwf.allLive_of_envRead hr) hprovs.2.2 hr
  obtain ⟨m', hm', ht, hprov'⟩ := hrelB.toVTSat
  obtain ⟨π', hr'⟩ := hp.envRead_output hr
  exact hwf.no_live_reserved_empty_future hacyc hr' hα hm' ht hprov'

end BorrowCheck.LLBCA

end
