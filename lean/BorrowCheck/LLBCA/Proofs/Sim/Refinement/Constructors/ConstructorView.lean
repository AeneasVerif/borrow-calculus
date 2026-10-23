module

public import BorrowCheck.BC.EvalRvalue
public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.BC.Proofs.Variance
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.Tactics.SubstFree

@[expose] public section

namespace BorrowCheck.BC




private theorem live_get {Γ : LftCtx} {vs : List Value}
    (h : Values.AllValidLifetimes Γ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].AllValidLifetimes Γ := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.unfoldStep.1
      | succ i => exact ih h.unfoldStep.2 i (by simpa using hi)

private theorem live_set {Γ : LftCtx} {vs : List Value} {v : Value}
    (h : Values.AllValidLifetimes Γ vs) (hv : v.AllValidLifetimes Γ) (i : Nat) :
    Values.AllValidLifetimes Γ (vs.set i v) := by
  induction vs generalizing i with
  | nil => trivial
  | cons w ws ih =>
      cases i with
      | zero => exact (BC.Values.AllValidLifetimes.ofUnfoldStep ⟨hv, h.unfoldStep.2⟩)
      | succ i => exact (BC.Values.AllValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, ih h.unfoldStep.2 i⟩)

private theorem live_of_mem {Γ : LftCtx} {vs : List Value}
    (h : ∀ v ∈ vs, v.AllValidLifetimes Γ) : Values.AllValidLifetimes Γ vs := by
  induction vs with
  | nil => exact BC.Values.AllValidLifetimes.ofUnfoldStep trivial
  | cons v vs ih =>
      exact (BC.Values.AllValidLifetimes.ofUnfoldStep ⟨h v (by simp), ih (fun w hw => h w (by simp [hw]))⟩)

private theorem shared_set {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs : List Value} {v w : Value} {i : Nat}
    (hi : vs[i]? = some v) (h : SharedSubtype D Δ Γ w v) :
    ∀ k (hk : k < (vs.set i w).length),
      SharedSubtype D Δ Γ (vs.set i w)[k] (vs[k]'(by simpa using hk)) := by
  obtain ⟨hi', heq⟩ := List.getElem?_eq_some_iff.mp hi
  intro k hk
  by_cases hki : k = i
  · subst k
    simpa only [List.getElem_set_self, heq] using h
  · simp only [List.getElem_set]
    rw [if_neg (Ne.symm hki)]
    exact .refl rfl

/-- A shared refinement of the accessed leaf lifts through the exact selected
    BC write. Lifetime validity is threaded separately, rather than inferred
    from arbitrary shared subtyping. -/
theorem Access.write_shared_refinement
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source old new target : Value} {P : Projs} {Pi : PathElems} {k : Capa}
    (ha : Access Γ source P k old Pi)
    (hs : SharedSubtype D Δ Γ new old)
    (hl : old.AllValidLifetimes Γ → new.AllValidLifetimes Γ)
    (hw : Write source Pi new target)
    (hsource : source.AllValidLifetimes Γ) (hwf : source.WellFormed D Δ) :
    SharedSubtype D Δ Γ target source ∧ target.AllValidLifetimes Γ := by
  induction ha generalizing target with
  | base hP hold hPi =>
      subst_vars
      cases hw with
      | base hPi hout => subst_vars; exact ⟨hs, hl hsource⟩
      | derefBox hv hPi hout hw | derefMutBorrow hv hPi hout hw
      | derefShrBorrow hv hPi hout hw | mutLoan hv hPi hout hw
      | resLoan hv hPi hout hw
      | shrLoan hv hPi hout hw | fieldTuple hv hi hPi hout hw
      | fieldCons hv hi hPi hout hw => cases hPi
  | derefBox hv hP hPi ha ih =>
      subst_vars
      cases hw with
      | base hPi hout => cases hPi
      | derefBox hv hPi hout hw =>
          cases hv
          cases hPi
          subst_vars
          obtain ⟨hs', hl'⟩ := ih hs hl hw hsource.unfoldStep (Value.WellFormed.box_iff.mp hwf)
          exact ⟨.box rfl rfl hs', BC.Value.AllValidLifetimes.ofUnfoldStep hl'⟩
      | derefMutBorrow hv hPi hout hw | derefShrBorrow hv hPi hout hw
      | resLoan hv hPi hout hw
      | mutLoan hv hPi hout hw | shrLoan hv hPi hout hw
      | fieldTuple hv hi hPi hout hw | fieldCons hv hi hPi hout hw => cases hv
  | derefMutBorrow hv hP hPi hk ha ih =>
      subst_vars
      cases hw with
      | base hPi hout => cases hPi
      | derefMutBorrow hv hPi hout hw =>
          injection hv
          cases hPi
          subst_free
          obtain ⟨-, hwp, hwc, -⟩ := Value.WellFormed.mutBorrow_iff.mp hwf
          obtain ⟨hs', hl'⟩ := ih hs hl hw hsource.unfoldStep.2.2 hwc
          exact ⟨.mutBorrow rfl rfl (.refl rfl) (.refl rfl) hwp hs'.of_empty_alpha,
            BC.Value.AllValidLifetimes.ofUnfoldStep
              ⟨hsource.unfoldStep.1, hsource.unfoldStep.2.1, hl'⟩⟩
      | derefBox hv hPi hout hw | derefShrBorrow hv hPi hout hw
      | resLoan hv hPi hout hw
      | mutLoan hv hPi hout hw | shrLoan hv hPi hout hw
      | fieldTuple hv hi hPi hout hw | fieldCons hv hi hPi hout hw => cases hv
  | derefSharedBorrow hv hP hPi hk ha ih =>
      subst_vars
      cases hw with
      | base hPi hout => cases hPi
      | derefShrBorrow hv hPi hout hw =>
          injection hv
          cases hPi
          subst_free
          obtain ⟨hs', hl'⟩ := ih hs hl hw hsource.unfoldStep.2
            (Value.WellFormed.shrBorrow_iff.mp hwf).1
          exact ⟨.shrBorrow rfl rfl (.refl rfl) hs',
            BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hsource.unfoldStep.1, hl'⟩⟩
      | derefBox hv hPi hout hw | derefMutBorrow hv hPi hout hw
      | mutLoan hv hPi hout hw | shrLoan hv hPi hout hw
      | resLoan hv hPi hout hw
      | fieldTuple hv hi hPi hout hw | fieldCons hv hi hPi hout hw => cases hv
  | enterMutableLoan hv hdead hP hPi ha ih =>
      subst_vars
      cases hw with
      | base hPi hout => cases hPi
      | mutLoan hv hPi hout hw =>
          injection hv
          cases hPi
          subst_free
          obtain ⟨hs', hl'⟩ := ih hs hl hw hsource.unfoldStep.2
            (Value.WellFormed.mutLoan_iff.mp hwf).1
          exact ⟨.mutLoan rfl rfl (.refl rfl) hs',
            BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hsource.unfoldStep.1, hl'⟩⟩
      | derefBox hv hPi hout hw | derefMutBorrow hv hPi hout hw
      | derefShrBorrow hv hPi hout hw | shrLoan hv hPi hout hw
      | resLoan hv hPi hout hw
      | fieldTuple hv hi hPi hout hw | fieldCons hv hi hPi hout hw => cases hv
  | enterSharedLoan hv hk hP hPi ha ih =>
      subst_vars
      cases hw with
      | base hPi hout => cases hPi
      | shrLoan hv hPi hout hw =>
          injection hv
          cases hPi
          subst_free
          obtain ⟨hs', hl'⟩ := ih hs hl hw hsource.unfoldStep.2
            (Value.WellFormed.shrLoan_iff.mp hwf).1
          exact ⟨BC.SubtypeM.shrLoan_shared hs',
            BC.Value.AllValidLifetimes.ofUnfoldStep ⟨hsource.unfoldStep.1, hl'⟩⟩
      | derefBox hv hPi hout hw | derefMutBorrow hv hPi hout hw
      | derefShrBorrow hv hPi hout hw | mutLoan hv hPi hout hw
      | resLoan hv hPi hout hw
      | fieldTuple hv hi hPi hout hw | fieldCons hv hi hPi hout hw => cases hv
  | enterReservedLoan hv hlive hk hP hPi ha ih =>
      subst_vars
      cases hw with
      | base hPi hout => cases hPi
      | resLoan hv hPi hout hw =>
          injection hv
          cases hPi
          subst_free
          obtain ⟨-, -, hwp, hwc, -⟩ := Value.WellFormed.resLoan_iff.mp hwf
          obtain ⟨hs', hl'⟩ := ih hs hl hw hsource.unfoldStep.2.2.2.1 hwc
          exact ⟨.resLoan rfl rfl (.refl rfl) (.refl rfl) (.refl rfl) hwp hs'.of_empty_alpha
              (.refl rfl),
            BC.Value.AllValidLifetimes.ofUnfoldStep
              ⟨hsource.unfoldStep.1, hsource.unfoldStep.2.1, hsource.unfoldStep.2.2.1, hl',
                hsource.unfoldStep.2.2.2.2⟩⟩
      | derefBox hv hPi hout hw | derefMutBorrow hv hPi hout hw
      | derefShrBorrow hv hPi hout hw | mutLoan hv hPi hout hw
      | shrLoan hv hPi hout hw
      | fieldTuple hv hi hPi hout hw | fieldCons hv hi hPi hout hw => cases hv
  | @fieldTuple source inner old vs i P Q Pi R k hv hget hP hPi ha ih =>
      subst_vars
      cases hw with
      | base hPi hout => cases hPi
      | fieldTuple hv hget' hPi hout hw =>
          cases hv
          cases hPi
          have heq := Option.some.inj (hget.symm.trans hget')
          subst_vars
          obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
          have hal := live_get hsource.unfoldStep i hi
          rw [hvalue] at hal
          obtain ⟨hs', hl'⟩ := ih hs hl hw hal
            ((Value.WellFormed.tuple_iff.mp hwf) _ (List.mem_of_getElem? hget))
          exact ⟨.tuple rfl rfl (by simp) (shared_set hget hs'), BC.Value.AllValidLifetimes.ofUnfoldStep (live_set hsource.unfoldStep hl' i)⟩
      | derefBox hv hPi hout hw | derefMutBorrow hv hPi hout hw
      | derefShrBorrow hv hPi hout hw | mutLoan hv hPi hout hw
      | shrLoan hv hPi hout hw | fieldCons hv hi hPi hout hw => cases hv
      | resLoan hv hPi hout hw => cases hv
  | @fieldCons source old inner T n τs vs i P Q Pi R k hv hget hP hPi ha ih =>
      subst_vars
      cases hw with
      | base hPi hout => cases hPi
      | fieldCons hv hget' hPi hout hw =>
          cases hv
          cases hPi
          have heq := Option.some.inj (hget.symm.trans hget')
          subst_vars
          obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
          have hal := live_get hsource.unfoldStep i hi
          rw [hvalue] at hal
          obtain ⟨hwτ, -, hwυ⟩ := Value.WellFormed.cons_iff.mp hwf
          obtain ⟨hs', hl'⟩ := ih hs hl hw hal (hwυ _ (List.mem_of_getElem? hget))
          exact ⟨.cons rfl rfl rfl (fun _ _ => .refl rfl)
            (fun j hj => hwτ _ (List.getElem_mem hj)) (by simp)
            (shared_set hget hs'),
            BC.Value.AllValidLifetimes.ofUnfoldStep (live_set hsource.unfoldStep hl' i)⟩
      | derefBox hv hPi hout hw | derefMutBorrow hv hPi hout hw
      | derefShrBorrow hv hPi hout hw | mutLoan hv hPi hout hw
      | shrLoan hv hPi hout hw | fieldTuple hv hi hPi hout hw => cases hv
      | resLoan hv hPi hout hw => cases hv

/-- The chosen constructor write decreases the stored current shared view and
    introduces no lifetime outside the original view's valid lifetimes. -/
theorem Access.write_constructor_refinement
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source target : Value} {P : Projs} {Pi : PathElems} {k : Capa}
    {T : String} {T_d : TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List Value}
    (ha : Access Γ source P k (.adt T (αs.map LftVar.ofOpt) τs) Pi)
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hlenα : αs.length = T_d.lifetimes.length)
    (hw : Write source Pi (.cons T c τs (T_d.fieldTypes c αs τs)) target)
    (hl : source.AllValidLifetimes Γ)
    (hcs : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      τs[j].Callable D Δ)
    (hwfτ : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ)
    (hwf : source.WellFormed D Δ) :
    SharedSubtype D Δ Γ target source ∧ target.AllValidLifetimes Γ :=
  ha.write_shared_refinement
    (.consAdt rfl rfl hT hlenα rfl (fun _ _ => .refl rfl) hcs hwfτ hc rfl rfl
      (fun i hi => .refl (show _ = (T_d.fieldTypes c αs τs)[i]'hi from rfl)))
    (fun h => BC.Value.AllValidLifetimes.ofUnfoldStep (live_of_mem
      (fun τ hτ => TypeDecl.fieldTypes_allLive hD hT
        (fun _ hα => LftLiveOptV_ofOpt.mp (h.unfoldStep.1 _ (List.mem_map_of_mem hα)))
        h.unfoldStep.2 c (τ := τ) hτ)))
    hw hl hwf

end BorrowCheck.BC

end
