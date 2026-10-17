module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Constructors.ConstructorSupport
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.CoherentInitialProjection
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.CurrentConstructorStep
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold

@[expose] public section

namespace BorrowCheck.BC

/-- Constructor refinements with an explicitly live reserved-current branch.
    Legacy refinements keep their old meaning; current observations are not
    silently identified with future observations. -/
inductive SourceConstructorRefines (D : DeclCtx) (Γ : LftCtx) : Value → Value → Prop where
  | legacy {old new} : ConstructorRefines D old new → SourceConstructorRefines D Γ old new
  | resLoanCurrentRule {source target : Value} {a b : Lifetime} {p f old new} :
      source = .resLoan (some a) p old (some b) f →
      target = .resLoan (some a) p new (some b) f →
      LftLive Γ a → LftLiveOpt Γ (some b) →
      SourceConstructorRefines D Γ old new →
      SourceConstructorRefines D Γ source target
  | boxRule {source target old new} : source = .box old → target = .box new →
      SourceConstructorRefines D Γ old new → SourceConstructorRefines D Γ source target
  | mutBorrowRule {source target} {a : Lifetime} {p old new} :
      source = .mutBorrow (some a) p old → target = .mutBorrow (some a) p new →
      SourceConstructorRefines D Γ old new → SourceConstructorRefines D Γ source target
  | shrBorrowRule {source target} {a : Lifetime} {old new} :
      source = .shrBorrow (some a) old → target = .shrBorrow (some a) new →
      SourceConstructorRefines D Γ old new → SourceConstructorRefines D Γ source target
  | mutLoanRule {source target old new} : source = .mutLoan none old → target = .mutLoan none new →
      SourceConstructorRefines D Γ old new → SourceConstructorRefines D Γ source target
  | shrLoanRule {source target a old new} : source = .shrLoan a old → target = .shrLoan a new →
      SourceConstructorRefines D Γ old new → SourceConstructorRefines D Γ source target
  | tupleRule {source target} {vs : List Value} {i : Nat} {new} (hi : i < vs.length) :
      source = .tuple vs → target = .tuple (vs.set i new) →
      SourceConstructorRefines D Γ vs[i] new →
      SourceConstructorRefines D Γ source target
  | consRule {source target T n args} {vs : List Value} {i : Nat} {new} (hi : i < vs.length) :
      source = .cons T n args vs → target = .cons T n args (vs.set i new) →
      SourceConstructorRefines D Γ vs[i] new →
      SourceConstructorRefines D Γ source target
  | resLoanFutureRule {source target a p c old new} :
      source = .resLoan a p c none old → target = .resLoan a p c none new →
      SourceConstructorRefines D Γ old new → SourceConstructorRefines D Γ source target
  | resBorrowCurrentRule {source target b p old new} :
      source = .resBorrow none old (some b) p → target = .resBorrow none new (some b) p →
      SourceConstructorRefines D Γ old new → SourceConstructorRefines D Γ source target
  | trans {old middle new} :
      SourceConstructorRefines D Γ old middle → SourceConstructorRefines D Γ middle new →
      SourceConstructorRefines D Γ old new

theorem SourceConstructorRefines.resLoanCurrent {D : DeclCtx} {Γ : LftCtx}
    {a b : Lifetime} {p f old new : Value} (ha : LftLive Γ a)
    (hb : LftLiveOpt Γ (some b)) (h : SourceConstructorRefines D Γ old new) :
    SourceConstructorRefines D Γ (.resLoan (some a) p old (some b) f)
      (.resLoan (some a) p new (some b) f) := .resLoanCurrentRule rfl rfl ha hb h

theorem SourceConstructorRefines.box {D : DeclCtx} {Γ : LftCtx} {old new : Value}
    (h : SourceConstructorRefines D Γ old new) :
    SourceConstructorRefines D Γ (.box old) (.box new) := .boxRule rfl rfl h

theorem SourceConstructorRefines.mutBorrow {D : DeclCtx} {Γ : LftCtx}
    {a : Lifetime} {p old new : Value} (h : SourceConstructorRefines D Γ old new) :
    SourceConstructorRefines D Γ (.mutBorrow (some a) p old) (.mutBorrow (some a) p new) :=
  .mutBorrowRule rfl rfl h

theorem SourceConstructorRefines.shrBorrow {D : DeclCtx} {Γ : LftCtx}
    {a : Lifetime} {old new : Value} (h : SourceConstructorRefines D Γ old new) :
    SourceConstructorRefines D Γ (.shrBorrow (some a) old) (.shrBorrow (some a) new) :=
  .shrBorrowRule rfl rfl h

theorem SourceConstructorRefines.mutLoan {D : DeclCtx} {Γ : LftCtx}
    {old new : Value} (h : SourceConstructorRefines D Γ old new) :
    SourceConstructorRefines D Γ (.mutLoan none old) (.mutLoan none new) := .mutLoanRule rfl rfl h

theorem SourceConstructorRefines.shrLoan {D : DeclCtx} {Γ : LftCtx}
    {a : Option LftVar} {old new : Value} (h : SourceConstructorRefines D Γ old new) :
    SourceConstructorRefines D Γ (.shrLoan a old) (.shrLoan a new) := .shrLoanRule rfl rfl h

theorem SourceConstructorRefines.tuple_at {D : DeclCtx} {Γ : LftCtx}
    {vs : List Value} {i : Nat} {new : Value} (hi : i < vs.length)
    (h : SourceConstructorRefines D Γ vs[i] new) :
    SourceConstructorRefines D Γ (.tuple vs) (.tuple (vs.set i new)) := .tupleRule hi rfl rfl h

theorem SourceConstructorRefines.cons_at {D : DeclCtx} {Γ : LftCtx}
    {T : String} {n : Nat} {args vs : List Value} {i : Nat} {new : Value} (hi : i < vs.length)
    (h : SourceConstructorRefines D Γ vs[i] new) :
    SourceConstructorRefines D Γ (.cons T n args vs) (.cons T n args (vs.set i new)) :=
  .consRule hi rfl rfl h

theorem SourceConstructorRefines.resLoanFuture {D : DeclCtx} {Γ : LftCtx}
    {a : Option LftVar} {p c old new : Value} (h : SourceConstructorRefines D Γ old new) :
    SourceConstructorRefines D Γ (.resLoan a p c none old) (.resLoan a p c none new) :=
  .resLoanFutureRule rfl rfl h

theorem SourceConstructorRefines.resBorrowCurrent {D : DeclCtx} {Γ : LftCtx}
    {b : LftVar} {p old new : Value} (h : SourceConstructorRefines D Γ old new) :
    SourceConstructorRefines D Γ (.resBorrow none old (some b) p) (.resBorrow none new (some b) p) :=
  .resBorrowCurrentRule rfl rfl h

@[elab_as_elim] theorem SourceConstructorRefines.shapeRec
    {D : DeclCtx} {Γ : LftCtx} {motive : ∀ old new, SourceConstructorRefines D Γ old new → Prop}
    (legacy : ∀ {old new} (h : ConstructorRefines D old new), motive old new (.legacy h))
    (resLoanCurrent : ∀ {a b : Lifetime} {p f old new} (ha : LftLive Γ a)
      (hb : LftLiveOpt Γ (some b))
      (h : SourceConstructorRefines D Γ old new), motive old new h →
      motive (.resLoan (some a) p old (some b) f) (.resLoan (some a) p new (some b) f)
        (.resLoanCurrent ha hb h))
    (box : ∀ {old new} (h : SourceConstructorRefines D Γ old new), motive old new h →
      motive (.box old) (.box new) (.box h))
    (mutBorrow : ∀ {a : Lifetime} {p old new} (h : SourceConstructorRefines D Γ old new), motive old new h →
      motive (.mutBorrow (some a) p old) (.mutBorrow (some a) p new) (.mutBorrow h))
    (shrBorrow : ∀ {a : Lifetime} {old new} (h : SourceConstructorRefines D Γ old new), motive old new h →
      motive (.shrBorrow (some a) old) (.shrBorrow (some a) new) (.shrBorrow h))
    (mutLoan : ∀ {old new} (h : SourceConstructorRefines D Γ old new), motive old new h →
      motive (.mutLoan none old) (.mutLoan none new) (.mutLoan h))
    (shrLoan : ∀ {a old new} (h : SourceConstructorRefines D Γ old new), motive old new h →
      motive (.shrLoan a old) (.shrLoan a new) (.shrLoan h))
    (tuple_at : ∀ {vs : List Value} {i new} (hi : i < vs.length),
      ∀ h : SourceConstructorRefines D Γ vs[i] new, motive vs[i] new h →
        motive (.tuple vs) (.tuple (vs.set i new)) (.tuple_at hi h))
    (cons_at : ∀ {T n args} {vs : List Value} {i new} (hi : i < vs.length),
      ∀ h : SourceConstructorRefines D Γ vs[i] new, motive vs[i] new h →
        motive (.cons T n args vs) (.cons T n args (vs.set i new)) (.cons_at hi h))
    (resLoanFuture : ∀ {a p c old new} (h : SourceConstructorRefines D Γ old new), motive old new h →
      motive (.resLoan a p c none old) (.resLoan a p c none new) (.resLoanFuture h))
    (resBorrowCurrent : ∀ {b p old new} (h : SourceConstructorRefines D Γ old new), motive old new h →
      motive (.resBorrow none old (some b) p) (.resBorrow none new (some b) p) (.resBorrowCurrent h))
    (trans : ∀ {old middle new} (h₀ : SourceConstructorRefines D Γ old middle)
      (h₁ : SourceConstructorRefines D Γ middle new),
      motive old middle h₀ → motive middle new h₁ → motive old new (.trans h₀ h₁))
    {old new : Value} (h : SourceConstructorRefines D Γ old new) : motive old new h := by
  induction h with
  | legacy h => exact legacy h
  | resLoanCurrentRule hs ht ha hb h ih => subst hs; subst ht; exact resLoanCurrent ha hb h ih
  | boxRule hs ht h ih => subst hs; subst ht; exact box h ih
  | mutBorrowRule hs ht h ih => subst hs; subst ht; exact mutBorrow h ih
  | shrBorrowRule hs ht h ih => subst hs; subst ht; exact shrBorrow h ih
  | mutLoanRule hs ht h ih => subst hs; subst ht; exact mutLoan h ih
  | shrLoanRule hs ht h ih => subst hs; subst ht; exact shrLoan h ih
  | tupleRule hi hs ht h ih => subst hs; subst ht; exact tuple_at hi h ih
  | consRule hi hs ht h ih => subst hs; subst ht; exact cons_at hi h ih
  | resLoanFutureRule hs ht h ih => subst hs; subst ht; exact resLoanFuture h ih
  | resBorrowCurrentRule hs ht h ih => subst hs; subst ht; exact resBorrowCurrent h ih
  | trans h₀ h₁ ih₀ ih₁ => exact trans h₀ h₁ ih₀ ih₁

theorem SourceConstructorRefines.refl {D : DeclCtx} {Γ : LftCtx} (v : Value) :
    SourceConstructorRefines D Γ v v := .legacy (.refl D v)


theorem SourceConstructorRefines.of_currentStep
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source target : Value}
    (h : CurrentConstructorStep D Γ source target)
    (hl : source.AllValidLifetimes Γ) (hco : AccessCoherent D Δ Γ source) :
    SourceConstructorRefines D Γ source target := by
  obtain ⟨T, T_d, c, αs, τs, Q, Pi, hT, hc, ha, hwrite⟩ := h
  generalize hleaf : Value.adt T (αs.map LftVar.ofOpt) τs = leaf at ha
  generalize hcap : Capa.immut = k at ha
  induction ha generalizing target with
  | base hQ hv hPi =>
      subst hv; subst hPi; subst hleaf
      rw [hwrite.nil_inv]
      exact .legacy (.fold hT hc)
  | derefBox hv hQ hPi ha ih =>
      subst hv; subst hPi
      obtain ⟨out, rfl, hw⟩ := hwrite.cons_inv
      exact .box (ih hl.unfoldStep hco.box hw hleaf hcap)
  | derefMutBorrow hv hQ hPi hk ha ih =>
      subst hv; subst hPi
      obtain ⟨out, rfl, hw⟩ := hwrite.cons_inv
      exact .mutBorrow (ih hl.unfoldStep.2.2 (hco.mutBorrow hl) hw hleaf hcap)
  | derefSharedBorrow hv hQ hPi hk ha ih =>
      subst hv; subst hPi
      obtain ⟨out, rfl, hw⟩ := hwrite.cons_inv
      exact .shrBorrow (ih hl.unfoldStep.2 (hco.shrBorrow hl) hw hleaf hcap)
  | enterMutableLoan hv hd hQ hPi ha ih =>
      subst hv; subst hPi
      rename_i leaf child α P Q Pi k
      rcases α with _ | α
      · obtain ⟨out, rfl, hw⟩ := hwrite.cons_inv
        exact .mutLoan (ih hl.unfoldStep.2
          (hco.mono (.mutLoanDeadLeft (α := none) rfl rfl .empty (.refl rfl))) hw hleaf hcap)
      · exact (hd.not_live (LftLiveOptV_free.mp hl.unfoldStep.1)).elim
  | enterSharedLoan hv hk hQ hPi ha ih =>
      subst hv; subst hPi
      obtain ⟨out, rfl, hw⟩ := hwrite.cons_inv
      exact .shrLoan (ih hl.unfoldStep.2 (hco.mono (.shrLoanLeft rfl rfl (.refl rfl))) hw hleaf hcap)
  | enterReservedLoan hv ha hk hQ hPi hacc ih =>
      subst hv; subst hPi
      rename_i leaf p current f a b P Q Pi k
      rcases a with _ | a
      · exact ha.elim
      · cases b with
        | none => cases hco.resLoan_empty_observer (α := some a) hl
        | some b =>
            obtain ⟨out, rfl, hw⟩ := hwrite.cons_inv
            exact .resLoanCurrent ha (LftLiveOptV_free.mp hl.unfoldStep.2.1)
              (ih hl.unfoldStep.2.2.2.1 (hco.resLoan_current hl) hw hleaf hcap)
  | fieldTuple hv hi hQ hPi ha ih =>
      subst hv; subst hPi
      obtain ⟨old, out, hi', rfl, hw⟩ := hwrite.cons_inv
      cases Option.some.inj (hi.symm.trans hi')
      obtain ⟨hindex, rfl⟩ := List.getElem?_eq_some_iff.mp hi
      exact .tuple_at hindex (ih (Values.AllValidLifetimes.getElem hl.unfoldStep _ hindex)
        (hco.tuple_field hindex hl.unfoldStep) hw hleaf hcap)
  | fieldCons hv hi hQ hPi ha ih =>
      subst hv; subst hPi
      obtain ⟨old, out, hi', rfl, hw⟩ := hwrite.cons_inv
      cases Option.some.inj (hi.symm.trans hi')
      obtain ⟨hindex, rfl⟩ := List.getElem?_eq_some_iff.mp hi
      exact .cons_at hindex (ih (Values.AllValidLifetimes.getElem hl.unfoldStep _ hindex)
        (hco.cons_field hindex hl.unfoldStep) hw hleaf hcap)

private theorem shared_set_left
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {vs : List Value} {i : Nat}
    {new : Value} (hi : i < vs.length) (h : SharedSubtype D Δ Γ new vs[i]) :
    ∀ j (hj : j < (vs.set i new).length),
      SharedSubtype D Δ Γ (vs.set i new)[j] (vs[j]'(by simpa using hj)) := by
  intro j hj
  by_cases he : i = j
  · subst j
    simpa only [List.getElem_set_self] using h
  · simp only [List.getElem_set, if_neg he]
    exact .refl rfl

private theorem values_closed_set {vs : List Value} {i : Nat} {new : Value}
    (hvs : Values.ClosedIn [] vs) (hn : new.Closed) : Values.ClosedIn [] (vs.set i new) := by
  refine Values.LC_iff.mpr fun v hv => ?_
  rcases List.mem_or_eq_of_mem_set hv with hv | rfl
  · exact Values.LC_iff.mp hvs v hv
  · exact hn

/-- `SourceConstructorRefines.sharedSubtypeRec`, with the closedness of the
    refined value (the middle of a transitive step must be well formed). -/
private theorem SourceConstructorRefines.sharedSubtypeLCv
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {old new : Value}
    (h : SourceConstructorRefines D Γ old new)
    (hD : D.WellFormed) (hw : old.WellFormedV D Δ) :
    SharedSubtype D Δ Γ new old ∧ new.Closed := by
  induction h using SourceConstructorRefines.shapeRec with
  | legacy h => exact ⟨h.sharedSubtypeRec hD hw, h.closedIn hD hw.toWF⟩
  | @resLoanCurrent a b p f old new ha hb h ih =>
      obtain ⟨hs, hl⟩ := ih (Value.WellFormedV.resLoan_iff.mp hw).2.2.2.1
      exact ⟨.resLoan (α := some a) (α' := some a) (β := some b) (β' := some b) rfl rfl
          (.refl rfl) (.refl rfl) (.refl rfl) hs (.refl rfl),
        ⟨hw.1.1, hw.1.2.1, hl, hw.1.2.2.2.1, hw.1.2.2.2.2⟩⟩
  | box h ih =>
      obtain ⟨hs, hl⟩ := ih (Value.WellFormedV.box_iff.mp hw)
      exact ⟨.box rfl rfl hs, hl⟩
  | @mutBorrow a p old new h ih =>
      obtain ⟨hs, hl⟩ := ih (Value.WellFormedV.mutBorrow_iff.mp hw).2.2.1
      exact ⟨.mutBorrow (α := some a) (β := some a) rfl rfl (.refl rfl) (.refl rfl) hs,
        ⟨hw.1.1, hw.1.2.1, hl⟩⟩
  | @shrBorrow a old new h ih =>
      obtain ⟨hs, hl⟩ := ih (Value.WellFormedV.shrBorrow_iff.mp hw).1
      exact ⟨.shrBorrow (α := some a) (β := some a) rfl rfl (.refl rfl) hs, ⟨hw.1.1, hl⟩⟩
  | mutLoan h ih =>
      obtain ⟨hs, hl⟩ := ih (Value.WellFormedV.mutLoan_iff.mp hw).1
      exact ⟨.mutLoan (α := none) (β := none) rfl rfl (.refl rfl) hs, ⟨hw.1.1, hl⟩⟩
  | @shrLoan a old new h ih =>
      obtain ⟨a', rfl⟩ := LftVar.exists_monadLift_of_closed (Value.WellFormedV.shrLoan_iff.mp hw).2
      obtain ⟨hs, hl⟩ := ih (Value.WellFormedV.shrLoan_iff.mp hw).1
      exact ⟨.shrLoan (α := a') (β := a') rfl rfl hs, ⟨hw.1.1, hl⟩⟩
  | tuple_at hi h ih =>
      obtain ⟨hs, hl⟩ := ih ((Value.WellFormedV.tuple_iff.mp hw) _ (List.getElem_mem hi))
      exact ⟨.tuple rfl rfl (by simp) (shared_set_left hi hs), values_closed_set hw.1 hl⟩
  | cons_at hi h ih =>
      obtain ⟨hs, hl⟩ := ih ((Value.WellFormedV.cons_iff.mp hw).2.2 _ (List.getElem_mem hi))
      exact ⟨.cons rfl rfl rfl (fun _ _ => .refl rfl) (by simp) (shared_set_left hi hs),
        ⟨hw.1.1, values_closed_set hw.1.2 hl⟩⟩
  | @resLoanFuture a p c old new h ih =>
      obtain ⟨a', rfl⟩ := LftVar.exists_monadLift_of_closed
        (Value.WellFormedV.resLoan_iff.mp hw).2.2.2.2.2.1
      obtain ⟨hs, hl⟩ := ih (Value.WellFormedV.resLoan_iff.mp hw).2.2.2.2.1
      exact ⟨.resLoan (α := a') (α' := a') (β := none) (β' := none) rfl rfl (.refl rfl)
          (.refl rfl) (.refl rfl) (.refl rfl) hs,
        ⟨hw.1.1, hw.1.2.1, hw.1.2.2.1, hw.1.2.2.2.1, hl⟩⟩
  | @resBorrowCurrent b p old new h ih =>
      obtain ⟨b', rfl⟩ := LftVar.free_of_LC_nil (Value.WellFormedV.resBorrow_iff.mp hw).2.2.2.2
      obtain ⟨hs, hl⟩ := ih (Value.WellFormedV.resBorrow_iff.mp hw).2.1
      exact ⟨.resBorrow (α := none) (α' := none) (β := some b') (β' := some b') rfl rfl
          (.refl rfl) (.refl rfl) hs (.refl rfl),
        ⟨hw.1.1, hl, hw.1.2.2.1, hw.1.2.2.2⟩⟩
  | trans h₀ h₁ ih₀ ih₁ =>
      obtain ⟨hs₀, hl₀⟩ := ih₀ hw
      obtain ⟨hs₁, hl₁⟩ := ih₁ ⟨hl₀, (hs₀.wellFormedL_iff hD hl₀).mpr hw.2⟩
      exact ⟨.transRule hs₁ hs₀, hl₁⟩

theorem SourceConstructorRefines.sharedSubtypeRec
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {old new : Value}
    (h : SourceConstructorRefines D Γ old new)
    (hD : D.WellFormed) (hw : old.WellFormedV D Δ) :
    SharedSubtype D Δ Γ new old :=
  (h.sharedSubtypeLCv hD hw).1

/-- A source-constructor refinement of a well-formed value is closed. -/
theorem SourceConstructorRefines.closed
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {old new : Value}
    (h : SourceConstructorRefines D Γ old new)
    (hD : D.WellFormed) (hw : old.WellFormedV D Δ) : new.Closed :=
  (h.sharedSubtypeLCv hD hw).2

/-- `SourceConstructorRefines.wellFormed` outside the layout annotations. -/
theorem SourceConstructorRefines.wellFormedV
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {old new : Value}
    (h : SourceConstructorRefines D Γ old new)
    (hD : D.WellFormed) (hw : old.WellFormedV D Δ) : new.WellFormedV D Δ :=
  ⟨h.closed hD hw, ((h.sharedSubtypeRec hD hw).wellFormedL_iff hD (h.closed hD hw)).mpr hw.2⟩

theorem SourceConstructorRefines.initial_supportRec
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {old new : Value}
    (h : SourceConstructorRefines D Γ old new)
    (hD : D.WellFormed) (hw : old.WellFormedV D Δ) :
    (∀ Ξ, old.AllValidLifetimes Ξ → new.AllValidLifetimes Ξ) ∧
    (∀ Ξ, LLBCA.BCValueAllFrozenDeep Ξ old → LLBCA.BCValueAllFrozenDeep Ξ new) := by
  induction h using SourceConstructorRefines.shapeRec with
  | legacy h => exact h.initial_supportRec hD hw
  | resLoanCurrent ha hb h ih =>
      obtain ⟨hl, hf⟩ := ih (Value.WellFormedV.resLoan_iff.mp hw).2.2.2.1
      refine ⟨fun Ξ h => ?_, ?_⟩
      · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := Value.AllValidLifetimes_resLoan.mp h
        exact Value.AllValidLifetimes_resLoan.mpr ⟨h₁, h₂, h₃, hl Ξ h₄, h₅⟩
      · intro Ξ h
        simp only [LLBCA.BCValueAllFrozenDeep] at h ⊢
        exact ⟨h.1, h.2.1, h.2.2.1, hf Ξ h.2.2.2.1, h.2.2.2.2⟩
  | box h ih =>
      obtain ⟨hl, hf⟩ := ih (Value.WellFormedV.box_iff.mp hw)
      refine ⟨fun Ξ h => Value.AllValidLifetimes_box.mpr (hl Ξ (Value.AllValidLifetimes_box.mp h)),
        fun Ξ h => ?_⟩
      simp only [LLBCA.BCValueAllFrozenDeep] at h ⊢
      exact hf Ξ h
  | mutBorrow h ih =>
      obtain ⟨hl, hf⟩ := ih (Value.WellFormedV.mutBorrow_iff.mp hw).2.2.1
      refine ⟨fun Ξ h => ?_, ?_⟩
      · obtain ⟨h₁, h₂, h₃⟩ := Value.AllValidLifetimes_mutBorrow.mp h
        exact Value.AllValidLifetimes_mutBorrow.mpr ⟨h₁, h₂, hl Ξ h₃⟩
      · intro Ξ h
        simp only [LLBCA.BCValueAllFrozenDeep] at h ⊢
        exact ⟨h.1, h.2.1, hf Ξ h.2.2⟩
  | shrBorrow h ih =>
      obtain ⟨hl, hf⟩ := ih (Value.WellFormedV.shrBorrow_iff.mp hw).1
      refine ⟨fun Ξ h => ?_, ?_⟩
      · obtain ⟨h₁, h₂⟩ := Value.AllValidLifetimes_shrBorrow.mp h
        exact Value.AllValidLifetimes_shrBorrow.mpr ⟨h₁, hl Ξ h₂⟩
      · intro Ξ h
        simp only [LLBCA.BCValueAllFrozenDeep] at h ⊢
        exact ⟨h.1, hf Ξ h.2⟩
  | mutLoan h ih =>
      obtain ⟨hl, hf⟩ := ih (Value.WellFormedV.mutLoan_iff.mp hw).1
      refine ⟨fun Ξ h => ?_, ?_⟩
      · obtain ⟨h₁, h₂⟩ := Value.AllValidLifetimes_mutLoan.mp h
        exact Value.AllValidLifetimes_mutLoan.mpr ⟨h₁, hl Ξ h₂⟩
      · intro Ξ h
        simp only [LLBCA.BCValueAllFrozenDeep] at h ⊢
        exact ⟨h.1, hf Ξ h.2⟩
  | shrLoan h ih =>
      obtain ⟨hl, hf⟩ := ih (Value.WellFormedV.shrLoan_iff.mp hw).1
      refine ⟨fun Ξ h => ?_, ?_⟩
      · obtain ⟨h₁, h₂⟩ := Value.AllValidLifetimes_shrLoan.mp h
        exact Value.AllValidLifetimes_shrLoan.mpr ⟨h₁, hl Ξ h₂⟩
      · intro Ξ h
        simp only [LLBCA.BCValueAllFrozenDeep] at h ⊢
        exact ⟨h.1, hf Ξ h.2⟩
  | @tuple_at vs i new hi h ih =>
      obtain ⟨hl, hf⟩ := ih ((Value.WellFormedV.tuple_iff.mp hw) _ (List.getElem_mem hi))
      have ha : Access Γ (.tuple vs) [.field i] .immut vs[i] [.field i] :=
        .fieldTuple rfl (List.getElem?_eq_getElem hi) rfl rfl (.base rfl rfl rfl)
      exact ha.write_initial_support
        (.fieldTuple rfl (List.getElem?_eq_getElem hi) rfl rfl (.base rfl rfl)) hl hf
  | @cons_at T n args vs i new hi h ih =>
      obtain ⟨hl, hf⟩ := ih ((Value.WellFormedV.cons_iff.mp hw).2.2 _ (List.getElem_mem hi))
      have ha : Access Γ (.cons T n args vs) [.field i] .immut vs[i] [.field i] :=
        .fieldCons rfl (List.getElem?_eq_getElem hi) rfl rfl (.base rfl rfl rfl)
      exact ha.write_initial_support
        (.fieldCons rfl (List.getElem?_eq_getElem hi) rfl rfl (.base rfl rfl)) hl hf
  | resLoanFuture h ih =>
      obtain ⟨hl, hf⟩ := ih (Value.WellFormedV.resLoan_iff.mp hw).2.2.2.2.1
      refine ⟨fun Ξ h => ?_, ?_⟩
      · obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := Value.AllValidLifetimes_resLoan.mp h
        exact Value.AllValidLifetimes_resLoan.mpr ⟨h₁, h₂, h₃, h₄, hl Ξ h₅⟩
      · intro Ξ h
        simp only [LLBCA.BCValueAllFrozenDeep] at h ⊢
        exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, hf Ξ h.2.2.2.2⟩
  | resBorrowCurrent h ih =>
      obtain ⟨hl, hf⟩ := ih (Value.WellFormedV.resBorrow_iff.mp hw).2.1
      refine ⟨fun Ξ h => ?_, ?_⟩
      · obtain ⟨h₁, h₂, h₃, h₄⟩ := Value.AllValidLifetimes_resBorrow.mp h
        exact Value.AllValidLifetimes_resBorrow.mpr ⟨h₁, h₂, hl Ξ h₃, h₄⟩
      · intro Ξ h
        simp only [LLBCA.BCValueAllFrozenDeep] at h ⊢
        exact ⟨h.1, h.2.1, hf Ξ h.2.2.1, h.2.2.2⟩
  | trans h₀ h₁ ih₀ ih₁ =>
      obtain ⟨hl₀, hf₀⟩ := ih₀ hw
      obtain ⟨hl₁, hf₁⟩ := ih₁ (h₀.wellFormedV hD hw)
      exact ⟨fun Ξ h => hl₁ Ξ (hl₀ Ξ h), fun Ξ h => hf₁ Ξ (hf₀ Ξ h)⟩

private theorem values_lc_set {vs : List Value} {i : Nat} {new : Value}
    (hvs : Values.ClosedIn [] vs) (hn : new.ClosedIn []) : Values.ClosedIn [] (vs.set i new) := by
  refine Values.LC_iff.mpr fun v hv => ?_
  rcases List.mem_or_eq_of_mem_set hv with hv | rfl
  · exact Values.LC_iff.mp hvs v hv
  · exact hn

/-- Source constructor refinement preserves local closedness. -/
theorem SourceConstructorRefines.closedIn
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {old new : Value}
    (h : SourceConstructorRefines D Γ old new)
    (hD : D.WellFormed) (hw : old.WellFormed D Δ) : new.ClosedIn [] := by
  induction h using SourceConstructorRefines.shapeRec with
  | legacy h => exact h.closedIn hD hw
  | resLoanCurrent ha hb h ih =>
      have hc : Value.Closed _ := Value.WellFormed.closed _ hw
      simp only [Value.Closed, Value.ClosedIn] at hc ⊢
      exact ⟨hc.1, hc.2.1, ih (Value.WellFormed.resLoan_iff.mp hw).2.2.2.1,
        hc.2.2.2.1, hc.2.2.2.2⟩
  | box h ih =>
      have hc : Value.Closed _ := Value.WellFormed.closed _ hw
      simp only [Value.Closed, Value.ClosedIn] at hc ⊢
      exact ih (Value.WellFormed.box_iff.mp hw)
  | mutBorrow h ih =>
      have hc : Value.Closed _ := Value.WellFormed.closed _ hw
      simp only [Value.Closed, Value.ClosedIn] at hc ⊢
      exact ⟨hc.1, hc.2.1, ih (Value.WellFormed.mutBorrow_iff.mp hw).2.2.1⟩
  | shrBorrow h ih =>
      have hc : Value.Closed _ := Value.WellFormed.closed _ hw
      simp only [Value.Closed, Value.ClosedIn] at hc ⊢
      exact ⟨hc.1, ih (Value.WellFormed.shrBorrow_iff.mp hw).1⟩
  | mutLoan h ih =>
      have hc : Value.Closed _ := Value.WellFormed.closed _ hw
      simp only [Value.Closed, Value.ClosedIn] at hc ⊢
      exact ⟨hc.1, ih (Value.WellFormed.mutLoan_iff.mp hw).1⟩
  | shrLoan h ih =>
      have hc : Value.Closed _ := Value.WellFormed.closed _ hw
      simp only [Value.Closed, Value.ClosedIn] at hc ⊢
      exact ⟨hc.1, ih (Value.WellFormed.shrLoan_iff.mp hw).1⟩
  | tuple_at hi h ih =>
      have hc : Value.Closed _ := Value.WellFormed.closed _ hw
      simp only [Value.Closed, Value.ClosedIn] at hc ⊢
      exact values_lc_set hc
        (ih ((Value.WellFormed.tuple_iff.mp hw) _ (List.getElem_mem hi)))
  | cons_at hi h ih =>
      have hc : Value.Closed _ := Value.WellFormed.closed _ hw
      simp only [Value.Closed, Value.ClosedIn] at hc ⊢
      exact ⟨hc.1, values_lc_set hc.2
        (ih ((Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hi)))⟩
  | resLoanFuture h ih =>
      have hc : Value.Closed _ := Value.WellFormed.closed _ hw
      simp only [Value.Closed, Value.ClosedIn] at hc ⊢
      exact ⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2.1,
        ih (Value.WellFormed.resLoan_iff.mp hw).2.2.2.2.1⟩
  | resBorrowCurrent h ih =>
      have hc : Value.Closed _ := Value.WellFormed.closed _ hw
      simp only [Value.Closed, Value.ClosedIn] at hc ⊢
      exact ⟨hc.1, ih (Value.WellFormed.resBorrow_iff.mp hw).2.1, hc.2.2.1, hc.2.2.2⟩
  | trans h₀ h₁ ih₀ ih₁ =>
      exact ih₁ (Value.WellFormed.iff_closed_L.mpr ⟨ih₀ hw,
        ((h₀.sharedSubtypeRec (Γ := Γ) hD hw.toV).wellFormedL_iff hD (ih₀ hw)).mpr hw.toL⟩)

/-- Source constructor refinement preserves well-formedness. -/
theorem SourceConstructorRefines.wellFormed
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {old new : Value}
    (h : SourceConstructorRefines D Γ old new)
    (hD : D.WellFormed) (hw : old.WellFormed D Δ) : new.WellFormed D Δ :=
  Value.WellFormed.iff_closed_L.mpr
    ⟨h.closedIn hD hw,
      ((h.sharedSubtypeRec hD hw.toV).wellFormedL_iff hD (h.closedIn hD hw)).mpr hw.toL⟩

theorem SourceConstructorRefines.sharedSubtype
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {old new : Value}
    (h : SourceConstructorRefines D Γ old new)
    (hD : D.WellFormed) (hw : old.WellFormed D Δ) :
    SharedSubtype D Δ Γ new old :=
  h.sharedSubtypeRec hD hw.toV

theorem SourceConstructorRefines.initial_support
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {old new : Value}
    (h : SourceConstructorRefines D Γ old new)
    (hD : D.WellFormed) (hw : old.WellFormed D Δ) :
    (∀ Ξ, old.AllValidLifetimes Ξ → new.AllValidLifetimes Ξ) ∧
    (∀ Ξ, LLBCA.BCValueAllFrozenDeep Ξ old → LLBCA.BCValueAllFrozenDeep Ξ new) :=
  h.initial_supportRec hD hw.toV

theorem SourceConstructorRefines.mutBorrow_inv
    {D : DeclCtx} {Γ : LftCtx} {a : Lifetime} {p old target : Value}
    (h : SourceConstructorRefines D Γ (.mutBorrow (some a) p old) target) :
    ∃ new, target = .mutBorrow (some a) p new ∧ SourceConstructorRefines D Γ old new := by
  generalize he : Value.mutBorrow (some a) p old = source at h
  induction h using SourceConstructorRefines.shapeRec generalizing a p old with
  | legacy h =>
      subst he
      rename_i new
      cases new with
      | mutBorrow b p' new =>
          cases b with
          | none =>
              simp only [ConstructorRefines] at h
              cases h
          | some b =>
              rw [ConstructorRefines] at h
              obtain ⟨rfl, rfl, hc⟩ := h
              exact ⟨new, rfl, .legacy hc⟩
      | lit | var | tuple | shrBorrow | mutLoan | shrLoan | resLoan | resBorrow
      | box | adt | cons | bot | symbolic | ifThenElse | fnPtr =>
          simp only [ConstructorRefines, reduceCtorEq] at h
  | mutBorrow h ih =>
      cases he
      exact ⟨_, rfl, h⟩
  | trans h₀ h₁ ih₀ ih₁ =>
      obtain ⟨middle, hm, hc₀⟩ := ih₀ he
      obtain ⟨new, hn, hc₁⟩ := ih₁ hm.symm
      exact ⟨new, hn, .trans hc₀ hc₁⟩
  | resLoanCurrent | box | shrBorrow | mutLoan | shrLoan | tuple_at | cons_at
  | resLoanFuture | resBorrowCurrent => cases he


theorem SourceConstructorRefines.mutLoan_of_dead
    {D : DeclCtx} {Γ : LftCtx} {a : Option Lifetime} {old new : Value}
    (h : SourceConstructorRefines D Γ old new) (hd : LftDead Γ a)
    (hl : (Value.mutLoan a old).AllValidLifetimes Γ) :
    SourceConstructorRefines D Γ (.mutLoan a old) (.mutLoan a new) := by
  cases a with
  | none => exact .mutLoan h
  | some a => exact (hd.not_live (LftLiveOptV_free.mp hl.unfoldStep.1)).elim

theorem SourceConstructorRefines.tuple_set
    {D : DeclCtx} {Γ : LftCtx} {vs : List Value} {i : Nat} {new : Value}
    (hi : i < vs.length) (h : SourceConstructorRefines D Γ vs[i] new) :
    SourceConstructorRefines D Γ (.tuple vs) (.tuple (vs.set i new)) :=
  .tuple_at hi h

theorem SourceConstructorRefines.cons_set
    {D : DeclCtx} {Γ : LftCtx} {T : String} {n : Nat} {args vs : List Value}
    {i : Nat} {new : Value} (hi : i < vs.length) (h : SourceConstructorRefines D Γ vs[i] new) :
    SourceConstructorRefines D Γ (.cons T n args vs) (.cons T n args (vs.set i new)) :=
  .cons_at hi h

end BorrowCheck.BC

end
