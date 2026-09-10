module

public import BorrowCheck.BC.EvalRvalue
public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.BC.Proofs.Variance

@[expose] public section

namespace BorrowCheck.BC

private theorem live_get {Γ : LftCtx} {vs : List Value}
    (h : Values.AllValidLifetimes Γ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].AllValidLifetimes Γ := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

private theorem live_set {Γ : LftCtx} {vs : List Value} {v : Value}
    (h : Values.AllValidLifetimes Γ vs) (hv : v.AllValidLifetimes Γ) (i : Nat) :
    Values.AllValidLifetimes Γ (vs.set i v) := by
  induction vs generalizing i with
  | nil => trivial
  | cons w ws ih =>
      cases i with
      | zero => exact ⟨hv, h.2⟩
      | succ i => exact ⟨h.1, ih h.2 i⟩

private theorem live_of_mem {Γ : LftCtx} {vs : List Value}
    (h : ∀ v ∈ vs, v.AllValidLifetimes Γ) : Values.AllValidLifetimes Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h v (by simp), ih (fun w hw => h w (by simp [hw]))⟩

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
    (hsource : source.AllValidLifetimes Γ) :
    SharedSubtype D Δ Γ target source ∧ target.AllValidLifetimes Γ := by
  induction ha generalizing target with
  | base hP hold hPi =>
      subst_vars
      cases hw with
      | base hPi hout => subst_vars; exact ⟨hs, hl hsource⟩
      | derefBox hv hPi hout hw | derefMutBorrow hv hPi hout hw
      | derefShrBorrow hv hPi hout hw | mutLoan hv hPi hout hw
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
          obtain ⟨hs', hl'⟩ := ih hs hl hw hsource
          exact ⟨.box rfl rfl hs', hl'⟩
      | derefMutBorrow hv hPi hout hw | derefShrBorrow hv hPi hout hw
      | mutLoan hv hPi hout hw | shrLoan hv hPi hout hw
      | fieldTuple hv hi hPi hout hw | fieldCons hv hi hPi hout hw => cases hv
  | derefMutBorrow hv hP hPi hk ha ih =>
      subst_vars
      cases hw with
      | base hPi hout => cases hPi
      | derefMutBorrow hv hPi hout hw =>
          cases hv
          cases hPi
          subst_vars
          obtain ⟨hs', hl'⟩ := ih hs hl hw hsource.2.2
          exact ⟨.mutBorrow rfl rfl (.refl rfl) (.refl rfl) hs',
            hsource.1, hsource.2.1, hl'⟩
      | derefBox hv hPi hout hw | derefShrBorrow hv hPi hout hw
      | mutLoan hv hPi hout hw | shrLoan hv hPi hout hw
      | fieldTuple hv hi hPi hout hw | fieldCons hv hi hPi hout hw => cases hv
  | derefSharedBorrow hv hP hPi hk ha ih =>
      subst_vars
      cases hw with
      | base hPi hout => cases hPi
      | derefShrBorrow hv hPi hout hw =>
          cases hv
          cases hPi
          subst_vars
          obtain ⟨hs', hl'⟩ := ih hs hl hw hsource.2
          exact ⟨.shrBorrow rfl rfl (.refl rfl) hs', hsource.1, hl'⟩
      | derefBox hv hPi hout hw | derefMutBorrow hv hPi hout hw
      | mutLoan hv hPi hout hw | shrLoan hv hPi hout hw
      | fieldTuple hv hi hPi hout hw | fieldCons hv hi hPi hout hw => cases hv
  | enterMutableLoan hv hdead hP hPi ha ih =>
      subst_vars
      cases hw with
      | base hPi hout => cases hPi
      | mutLoan hv hPi hout hw =>
          cases hv
          cases hPi
          subst_vars
          obtain ⟨hs', hl'⟩ := ih hs hl hw hsource.2
          exact ⟨.mutLoan rfl rfl (.refl rfl) hs', hsource.1, hl'⟩
      | derefBox hv hPi hout hw | derefMutBorrow hv hPi hout hw
      | derefShrBorrow hv hPi hout hw | shrLoan hv hPi hout hw
      | fieldTuple hv hi hPi hout hw | fieldCons hv hi hPi hout hw => cases hv
  | enterSharedLoan hv hk hP hPi ha ih =>
      subst_vars
      cases hw with
      | base hPi hout => cases hPi
      | shrLoan hv hPi hout hw =>
          cases hv
          cases hPi
          subst_vars
          obtain ⟨hs', hl'⟩ := ih hs hl hw hsource.2
          exact ⟨.shrLoan rfl rfl hs', hsource.1, hl'⟩
      | derefBox hv hPi hout hw | derefMutBorrow hv hPi hout hw
      | derefShrBorrow hv hPi hout hw | mutLoan hv hPi hout hw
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
          have hal := live_get hsource i hi
          rw [hvalue] at hal
          obtain ⟨hs', hl'⟩ := ih hs hl hw hal
          exact ⟨.tuple rfl rfl (by simp) (shared_set hget hs'), live_set hsource hl' i⟩
      | derefBox hv hPi hout hw | derefMutBorrow hv hPi hout hw
      | derefShrBorrow hv hPi hout hw | mutLoan hv hPi hout hw
      | shrLoan hv hPi hout hw | fieldCons hv hi hPi hout hw => cases hv
  | @fieldCons source old inner T n αs τs vs i P Q Pi R k hv hget hP hPi ha ih =>
      subst_vars
      cases hw with
      | base hPi hout => cases hPi
      | fieldCons hv hget' hPi hout hw =>
          cases hv
          cases hPi
          have heq := Option.some.inj (hget.symm.trans hget')
          subst_vars
          obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
          have hal := live_get hsource.2.2 i hi
          rw [hvalue] at hal
          obtain ⟨hs', hl'⟩ := ih hs hl hw hal
          exact ⟨.cons rfl rfl (.refl rfl) (by simp) (shared_set hget hs'),
            hsource.1, hsource.2.1, live_set hsource.2.2 hl' i⟩
      | derefBox hv hPi hout hw | derefMutBorrow hv hPi hout hw
      | derefShrBorrow hv hPi hout hw | mutLoan hv hPi hout hw
      | shrLoan hv hPi hout hw | fieldTuple hv hi hPi hout hw => cases hv

/-- The chosen constructor write decreases the stored current shared view and
    introduces no lifetime outside the original view's valid lifetimes. -/
theorem Access.write_constructor_refinement
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source target : Value} {P : Projs} {Pi : PathElems} {k : Capa}
    {T : String} {T_d : TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List Value}
    (ha : Access Γ source P k (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hw : Write source Pi (.cons T c αs τs (T_d.fieldTypes c αs τs)) target)
    (hl : source.AllValidLifetimes Γ) :
    SharedSubtype D Δ Γ target source ∧ target.AllValidLifetimes Γ :=
  ha.write_shared_refinement
    (.consAdt rfl rfl hT (.refl rfl) hc rfl rfl
      (fun i hi => .refl (show _ = (T_d.fieldTypes c αs τs)[i]'hi from rfl)))
    (fun h => ⟨h.1, h.2, live_of_mem
      (fun τ hτ => TypeDecl.fieldTypes_allLive h.1 h.2 c (τ := τ) hτ)⟩)
    hw hl

/-- Refine both folded headers to the same selected constructor, keeping each
    header's own arguments. This is shared variance transport, not equality of
    arguments or an ordinary-subtyping conversion. -/
theorem SharedSubtype.unfold_constructor
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {T_d : TypeDecl} {c : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hwf : (Value.adt T αs τs).WellFormed D Δ)
    (h : SharedSubtype D Δ Γ (.adt T αs τs) (.adt T αs' τs')) :
    SharedSubtype D Δ Γ
      (.cons T c αs τs (T_d.fieldTypes c αs τs))
      (.cons T c αs' τs' (T_d.fieldTypes c αs' τs')) := by
  have hwf' := (h.wellFormed_iff hD).mp hwf
  have hhead := h
  cases h with
  | refl heq =>
      cases heq
      exact .refl rfl
  | adt hv hw hd hlenα hα hlenτ hτ =>
      cases hv
      cases hw
      have heq := hT.unique hd
      cases heq
      obtain ⟨⟨T_d₀, hd₀, hla, hlt⟩, hargs⟩ := Value.WellFormed.adt_iff.mp hwf
      obtain ⟨⟨T_d₁, hd₁, hla', hlt'⟩, hargs'⟩ := Value.WellFormed.adt_iff.mp hwf'
      have heq₀ := hT.unique hd₀
      have heq₁ := hT.unique hd₁
      subst T_d₀
      subst T_d₁
      have hok : SubstWfOk D T_d Δ τs τs' :=
        ⟨hD, hlt, hlt', hargs, hargs', SharedSubtypeV.map_shape hlenτ hτ⟩
      refine .cons rfl rfl hhead (by simp [TypeDecl.fieldTypes]) ?_
      exact TypeDecl.fieldTypes_sharedSubtype
        (hD.consistent hT) (hD.wfVarianceCond hT) (hD.wellFormedCtors hT)
        hok hlenα hα hlenτ hτ
  | mutBorrow hv hw hge hc hs | shrBorrow hv hw hge hs
  | mutLoan hv hw hle hs | shrLoan hv hw hs | box hv hw hs
  | tuple hv hw hlen hs | mutLoanDeadLeft hv hw hd hs | shrLoanLeft hv hw hs
  | cons hv hw hh hlen hs | consAdt hv hw hd hh hn hf hlen hs => cases hv
  | bot hv hw hc | mutLoanRight hv hw hs | shrLoanRight hv hw hs
  | adtStruct hv hw hd hn hh hf hlen hs => cases hw
  | mutBorrowDeadRight hw hd hc | shrBorrowDeadRight hw hd hc => cases hw

/-- At a folded ADT leaf, specialize the INITIAL header at its own arguments
    to obtain a genuine common refinement. The selected CURRENT header need
    not refine the original initial header itself. -/
theorem SharedSubtype.constructor_common_refinement
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {T_d : TypeDecl} {c : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d)
    (hc : c < T_d.constructors.length)
    (hwf : (Value.adt T αs τs).WellFormed D Δ)
    (h : SharedSubtype D Δ Γ (.adt T αs τs) (.adt T αs' τs')) :
    SharedSubtype D Δ Γ (.cons T c αs τs (T_d.fieldTypes c αs τs)) (.adt T αs τs) ∧
    SharedSubtype D Δ Γ
      (.cons T c αs τs (T_d.fieldTypes c αs τs))
      (.cons T c αs' τs' (T_d.fieldTypes c αs' τs')) ∧
    (∀ Γ', (Value.adt T αs τs).AllValidLifetimes Γ' →
      (Value.cons T c αs τs (T_d.fieldTypes c αs τs)).AllValidLifetimes Γ') := by
  refine ⟨.consAdt rfl rfl hT (.refl rfl) hc rfl rfl
    (fun i hi => .refl (show _ = (T_d.fieldTypes c αs τs)[i]'hi from rfl)),
    h.unfold_constructor hD hT hwf, ?_⟩
  intro Γ' hl
  exact ⟨hl.1, hl.2, live_of_mem
    (fun τ hτ => TypeDecl.fieldTypes_allLive hl.1 hl.2 c (τ := τ) hτ)⟩

end BorrowCheck.BC

end
