module

public import BorrowCheck.BC.EvalRvalue
public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.BC.Proofs.Variance
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.Tactics.SubstFree

@[expose] public section

namespace BorrowCheck.BC




private theorem live_get {Γ : LftCtx} {vs : List Ty}
    (h : Tys.ValidLifetimes Γ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].ValidLifetimes Γ := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.unfoldStep.1
      | succ i => exact ih h.unfoldStep.2 i (by simpa using hi)

private theorem live_set {Γ : LftCtx} {vs : List Ty} {v : Ty}
    (h : Tys.ValidLifetimes Γ vs) (hv : v.ValidLifetimes Γ) (i : Nat) :
    Tys.ValidLifetimes Γ (vs.set i v) := by
  induction vs generalizing i with
  | nil => trivial
  | cons w ws ih =>
      cases i with
      | zero => exact (BC.Tys.ValidLifetimes.ofUnfoldStep ⟨hv, h.unfoldStep.2⟩)
      | succ i => exact (BC.Tys.ValidLifetimes.ofUnfoldStep ⟨h.unfoldStep.1, ih h.unfoldStep.2 i⟩)

private theorem live_of_mem {Γ : LftCtx} {vs : List Ty}
    (h : ∀ v ∈ vs, v.ValidLifetimes Γ) : Tys.ValidLifetimes Γ vs := by
  induction vs with
  | nil => exact BC.Tys.ValidLifetimes.ofUnfoldStep trivial
  | cons v vs ih =>
      exact (BC.Tys.ValidLifetimes.ofUnfoldStep ⟨h v (by simp), ih (fun w hw => h w (by simp [hw]))⟩)

private theorem shared_set {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs : List Ty} {v w : Ty} {i : Nat}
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
    exact .refl

/-- A shared refinement of the accessed leaf lifts through the exact selected
    BC write. Lifetime validity is threaded separately, rather than inferred
    from arbitrary shared subtyping. -/
theorem Ty.PlaceProj.write_shared_refinement
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source old new target : Ty} {P : Projs} {Pi : PathElems} {k : Capa}
    (ha : Ty.PlaceProj Γ source P k old Pi)
    (hs : SharedSubtype D Δ Γ new old)
    (hl : old.ValidLifetimes Γ → new.ValidLifetimes Γ)
    (hw : Ty.Write source Pi new target)
    (hsource : source.ValidLifetimes Γ) (hwf : source.WellFormed D Δ) :
    SharedSubtype D Δ Γ target source ∧ target.ValidLifetimes Γ := by
  induction ha generalizing target with
  | base hP hold hPi =>
      subst_vars
      cases hw with
      | empty hPi hout => subst_vars; exact ⟨hs, hl hsource⟩
      | derefBox hv hPi hout hw | mutBorrow hv hPi hout hw
      | shrBorrow hv hPi hout hw | mutLoan hv hPi hout hw
      | resLoan hv hPi hout hw
      | shrLoan hv hPi hout hw | fieldTuple hv hi hPi hout hw
      | fieldCons hv hi hPi hout hw => cases hPi
  | derefBox hv hP hPi ha ih =>
      subst_vars
      cases hw with
      | empty hPi hout => cases hPi
      | derefBox hv hPi hout hw =>
          cases hv
          cases hPi
          subst_vars
          obtain ⟨hs', hl'⟩ := ih hs hl hw hsource.unfoldStep (Ty.WellFormed.box_iff.mp hwf)
          exact ⟨.box rfl rfl hs', BC.Ty.ValidLifetimes.ofUnfoldStep hl'⟩
      | mutBorrow hv hPi hout hw | shrBorrow hv hPi hout hw
      | resLoan hv hPi hout hw
      | mutLoan hv hPi hout hw | shrLoan hv hPi hout hw
      | fieldTuple hv hi hPi hout hw | fieldCons hv hi hPi hout hw => cases hv
  | derefMutBorrow hv hP hPi hk ha ih =>
      subst_vars
      cases hw with
      | empty hPi hout => cases hPi
      | mutBorrow hv hPi hout hw =>
          injection hv
          cases hPi
          subst_free
          obtain ⟨-, -, hwc, -⟩ := Ty.WellFormed.mutBorrow_iff.mp hwf
          obtain ⟨hs', hl'⟩ := ih hs hl hw hsource.unfoldStep.2.2 hwc
          exact ⟨.mutBorrow rfl rfl (.refl) (.refl) hs'.of_empty_alpha,
            BC.Ty.ValidLifetimes.ofUnfoldStep
              ⟨hsource.unfoldStep.1, hsource.unfoldStep.2.1, hl'⟩⟩
      | derefBox hv hPi hout hw | shrBorrow hv hPi hout hw
      | resLoan hv hPi hout hw
      | mutLoan hv hPi hout hw | shrLoan hv hPi hout hw
      | fieldTuple hv hi hPi hout hw | fieldCons hv hi hPi hout hw => cases hv
  | derefShrBorrow hv hP hPi hk ha ih =>
      subst_vars
      cases hw with
      | empty hPi hout => cases hPi
      | shrBorrow hv hPi hout hw =>
          injection hv
          cases hPi
          subst_free
          obtain ⟨hs', hl'⟩ := ih hs hl hw hsource.unfoldStep.2
            (Ty.WellFormed.shrBorrow_iff.mp hwf).1
          exact ⟨.shrBorrow rfl rfl (.refl) hs',
            BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hsource.unfoldStep.1, hl'⟩⟩
      | derefBox hv hPi hout hw | mutBorrow hv hPi hout hw
      | mutLoan hv hPi hout hw | shrLoan hv hPi hout hw
      | resLoan hv hPi hout hw
      | fieldTuple hv hi hPi hout hw | fieldCons hv hi hPi hout hw => cases hv
  | enterMutLoan hv hdead hP hPi ha ih =>
      subst_vars
      cases hw with
      | empty hPi hout => cases hPi
      | mutLoan hv hPi hout hw =>
          injection hv
          cases hPi
          subst_free
          obtain ⟨hs', hl'⟩ := ih hs hl hw hsource.unfoldStep.2
            (Ty.WellFormed.mutLoan_iff.mp hwf).1
          exact ⟨.mutLoan rfl rfl (.refl) hs',
            BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hsource.unfoldStep.1, hl'⟩⟩
      | derefBox hv hPi hout hw | mutBorrow hv hPi hout hw
      | shrBorrow hv hPi hout hw | shrLoan hv hPi hout hw
      | resLoan hv hPi hout hw
      | fieldTuple hv hi hPi hout hw | fieldCons hv hi hPi hout hw => cases hv
  | enterShrLoan hv hk hP hPi ha ih =>
      subst_vars
      cases hw with
      | empty hPi hout => cases hPi
      | shrLoan hv hPi hout hw =>
          injection hv
          cases hPi
          subst_free
          obtain ⟨hs', hl'⟩ := ih hs hl hw hsource.unfoldStep.2
            (Ty.WellFormed.shrLoan_iff.mp hwf).1
          exact ⟨BC.SubtypeM.shrLoan_shared hs',
            BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hsource.unfoldStep.1, hl'⟩⟩
      | derefBox hv hPi hout hw | mutBorrow hv hPi hout hw
      | shrBorrow hv hPi hout hw | mutLoan hv hPi hout hw
      | resLoan hv hPi hout hw
      | fieldTuple hv hi hPi hout hw | fieldCons hv hi hPi hout hw => cases hv
  | enterResLoan hv hlive hk hP hPi ha ih =>
      subst_vars
      cases hw with
      | empty hPi hout => cases hPi
      | resLoan hv hPi hout hw =>
          injection hv
          cases hPi
          subst_free
          obtain ⟨-, -, -, hwc, -⟩ := Ty.WellFormed.resLoan_iff.mp hwf
          obtain ⟨hs', hl'⟩ := ih hs hl hw hsource.unfoldStep.2.2.2.1 hwc
          exact ⟨.resLoan rfl rfl (.refl) (.refl) (.refl) hs'.of_empty_alpha
              (.refl),
            BC.Ty.ValidLifetimes.ofUnfoldStep
              ⟨hsource.unfoldStep.1, hsource.unfoldStep.2.1, hsource.unfoldStep.2.2.1, hl',
                hsource.unfoldStep.2.2.2.2⟩⟩
      | derefBox hv hPi hout hw | mutBorrow hv hPi hout hw
      | shrBorrow hv hPi hout hw | mutLoan hv hPi hout hw
      | shrLoan hv hPi hout hw
      | fieldTuple hv hi hPi hout hw | fieldCons hv hi hPi hout hw => cases hv
  | @fieldTuple source inner old vs i P Q Pi R k hv hget hP hPi ha ih =>
      subst_vars
      cases hw with
      | empty hPi hout => cases hPi
      | fieldTuple hv hget' hPi hout hw =>
          cases hv
          cases hPi
          have heq := Option.some.inj (hget.symm.trans hget')
          subst_vars
          obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
          have hal := live_get hsource.unfoldStep i hi
          rw [hvalue] at hal
          obtain ⟨hs', hl'⟩ := ih hs hl hw hal
            ((Ty.WellFormed.tuple_iff.mp hwf) _ (List.mem_of_getElem? hget))
          exact ⟨.tuple rfl rfl (by simp) (shared_set hget hs'), BC.Ty.ValidLifetimes.ofUnfoldStep (live_set hsource.unfoldStep hl' i)⟩
      | derefBox hv hPi hout hw | mutBorrow hv hPi hout hw
      | shrBorrow hv hPi hout hw | mutLoan hv hPi hout hw
      | shrLoan hv hPi hout hw | fieldCons hv hi hPi hout hw => cases hv
      | resLoan hv hPi hout hw => cases hv
  | @fieldCons source old inner T n τs vs i P Q Pi R k hv hget hP hPi ha ih =>
      subst_vars
      cases hw with
      | empty hPi hout => cases hPi
      | fieldCons hv hget' hPi hout hw =>
          cases hv
          cases hPi
          have heq := Option.some.inj (hget.symm.trans hget')
          subst_vars
          obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
          have hal := live_get hsource.unfoldStep i hi
          rw [hvalue] at hal
          obtain ⟨-, -, hwυ⟩ := Ty.WellFormed.cons_iff.mp hwf
          obtain ⟨hs', hl'⟩ := ih hs hl hw hal (hwυ _ (List.mem_of_getElem? hget))
          exact ⟨.cons rfl rfl rfl (fun _ _ => .refl) (by simp)
            (shared_set hget hs'),
            BC.Ty.ValidLifetimes.ofUnfoldStep (live_set hsource.unfoldStep hl' i)⟩
      | derefBox hv hPi hout hw | mutBorrow hv hPi hout hw
      | shrBorrow hv hPi hout hw | mutLoan hv hPi hout hw
      | shrLoan hv hPi hout hw | fieldTuple hv hi hPi hout hw => cases hv
      | resLoan hv hPi hout hw => cases hv

/-- The chosen constructor write decreases the stored current shared view and
    introduces no lifetime outside the original view's valid lifetimes. -/
theorem Ty.PlaceProj.write_constructor_refinement
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source target : Ty} {P : Projs} {Pi : PathElems} {k : Capa}
    {T : String} {T_d : TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty}
    (ha : Ty.PlaceProj Γ source P k (.adt T (αs.map LftVar.ofOpt) τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hlenα : αs.length = T_d.lifetimes.length) (hlenτ : T_d.typeVars.length = τs.length)
    (hex : T_d.ctorExists c = [])
    (hw : Write source Pi (.cons T c τs (T_d.fieldTypes c αs τs)) target)
    (hl : source.ValidLifetimes Γ)
    (hwf : source.WellFormed D Δ) :
    SharedSubtype D Δ Γ target source ∧ target.ValidLifetimes Γ := by
  refine ha.write_shared_refinement
    (.consAdtOld rfl rfl hT hlenα rfl (fun _ _ => .refl) hc rfl rfl
      (fun i hi => .reflOld (show _ = (T_d.fieldTypes c αs τs)[i]'hi from rfl)) hlenτ.symm hex)
    (fun h => ?_) hw hl hwf
  rw [Ty.ValidLifetimes_cons]
  intro τ hτ
  exact TypeDecl.fieldTypes_allLive
    (fun _ hα => LftValidV_ofOpt.mp ((Ty.ValidLifetimes_adt.mp h).1 _
      (List.mem_map_of_mem hα)))
    (Ty.ValidLifetimes_adt.mp h).2 c hτ

theorem Ty.Write.validLifetimes {Γ : LftCtx} {source new target : Ty} {Pi : PathElems}
    (hw : Ty.Write source Pi new target)
    (hs : source.ValidLifetimes Γ) (hn : new.ValidLifetimes Γ) :
    target.ValidLifetimes Γ := by
  induction hw with
  | empty _ hout => subst hout; exact hn
  | derefBox h1 _ h3 _ ih =>
      subst h1 h3
      exact BC.Ty.ValidLifetimes.ofUnfoldStep (ih hs.unfoldStep hn)
  | mutBorrow h1 _ h3 _ ih =>
      subst h1 h3
      exact BC.Ty.ValidLifetimes.ofUnfoldStep
        ⟨hs.unfoldStep.1, hs.unfoldStep.2.1, ih hs.unfoldStep.2.2 hn⟩
  | shrBorrow h1 _ h3 _ ih =>
      subst h1 h3
      exact BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hs.unfoldStep.1, ih hs.unfoldStep.2 hn⟩
  | mutLoan h1 _ h3 _ ih =>
      subst h1 h3
      exact BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hs.unfoldStep.1, ih hs.unfoldStep.2 hn⟩
  | shrLoan h1 _ h3 _ ih =>
      subst h1 h3
      exact BC.Ty.ValidLifetimes.ofUnfoldStep ⟨hs.unfoldStep.1, ih hs.unfoldStep.2 hn⟩
  | resLoan h1 _ h3 _ ih =>
      subst h1 h3
      exact BC.Ty.ValidLifetimes.ofUnfoldStep
        ⟨hs.unfoldStep.1, hs.unfoldStep.2.1, hs.unfoldStep.2.2.1,
         ih hs.unfoldStep.2.2.2.1 hn, hs.unfoldStep.2.2.2.2⟩
  | fieldTuple h1 hget _ h3 _ ih =>
      subst h1 h3
      obtain ⟨hi, hval⟩ := List.getElem?_eq_some_iff.mp hget
      have h := live_get hs.unfoldStep _ hi
      rw [hval] at h
      exact BC.Ty.ValidLifetimes.ofUnfoldStep (live_set hs.unfoldStep (ih h hn) _)
  | fieldCons h1 hget _ h3 _ ih =>
      subst h1 h3
      obtain ⟨hi, hval⟩ := List.getElem?_eq_some_iff.mp hget
      have h := live_get hs.unfoldStep _ hi
      rw [hval] at h
      exact BC.Ty.ValidLifetimes.ofUnfoldStep (live_set hs.unfoldStep (ih h hn) _)

theorem Ty.PlaceProj.validLifetimes_any {Γ Γ' : LftCtx} {source old : Ty} {P : Projs}
    {Pi : PathElems} {k : Capa}
    (ha : Ty.PlaceProj Γ source P k old Pi) (hs : source.ValidLifetimes Γ') :
    old.ValidLifetimes Γ' := by
  induction ha with
  | base _ hold _ => subst hold; exact hs
  | derefBox hv _ _ _ ih => subst hv; exact ih hs.unfoldStep
  | derefMutBorrow hv _ _ _ _ ih => subst hv; exact ih hs.unfoldStep.2.2
  | derefShrBorrow hv _ _ _ _ ih => subst hv; exact ih hs.unfoldStep.2
  | enterMutLoan hv _ _ _ _ ih => subst hv; exact ih hs.unfoldStep.2
  | enterShrLoan hv _ _ _ _ ih => subst hv; exact ih hs.unfoldStep.2
  | enterResLoan hv _ _ _ _ _ ih => subst hv; exact ih hs.unfoldStep.2.2.2.1
  | fieldTuple hv hget _ _ _ ih =>
      subst hv
      obtain ⟨hi, hval⟩ := List.getElem?_eq_some_iff.mp hget
      have h := live_get hs.unfoldStep _ hi
      rw [hval] at h
      exact ih h
  | fieldCons hv hget _ _ _ ih =>
      subst hv
      obtain ⟨hi, hval⟩ := List.getElem?_eq_some_iff.mp hget
      have h := live_get hs.unfoldStep _ hi
      rw [hval] at h
      exact ih h

theorem Ty.PlaceProj.write_lifetimes_subset {Γ : LftCtx} {source old new target : Ty}
    {P : Projs} {Pi : PathElems} {k : Capa}
    (ha : Ty.PlaceProj Γ source P k old Pi) (hw : Ty.Write source Pi new target)
    (hlft : new.lifetimes ⊆ old.lifetimes) :
    target.lifetimes ⊆ source.lifetimes := by
  let Γ₀ : LftCtx :=
    { live := source.lifetimes, frozen := ∅, constraints := ∅,
      frozenLive := fun _ h => absurd h (Finset.notMem_empty _),
      liveValid := fun _ h => absurd h (Finset.notMem_empty _) }
  have hs₀ : source.ValidLifetimes Γ₀ :=
    Ty.allValidLifetimes_iff_lifetimes.mpr fun _ h => h
  have hold₀ : old.ValidLifetimes Γ₀ := ha.validLifetimes_any hs₀
  have hnew₀ : new.ValidLifetimes Γ₀ :=
    Ty.allValidLifetimes_iff_lifetimes.mpr fun a ha' =>
      Ty.allValidLifetimes_iff_lifetimes.mp hold₀ a (hlft ha')
  have ht₀ : target.ValidLifetimes Γ₀ := hw.validLifetimes hs₀ hnew₀
  exact fun a ha' => Ty.allValidLifetimes_iff_lifetimes.mp ht₀ a ha'

end BorrowCheck.BC

end
