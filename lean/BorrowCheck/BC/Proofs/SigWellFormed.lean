/-
  BorrowCheck.BC.Proofs.SigWellFormed — the instantiated signature of a declared
  function is well formed (hence closed) for well-formed type arguments and
  optional free lifetime arguments. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.Callable
public import BorrowCheck.BC.Proofs.EndRename
public import BorrowCheck.BC.Proofs.LftDrop
public import BorrowCheck.BC.Proofs.StrongEnd.SubstDecl
public import BorrowCheck.BC.Proofs.EndableSubst

@[expose] public section

namespace BorrowCheck.BC

/-- The type variables of a function declaration and of its binders have the same
    names. -/
theorem FunDecl.binders_boundTyVarCtx_names (f_d : FunDecl) :
    f_d.binders.boundTyVarCtx.names = f_d.tyVarCtx.names := by
  ext a
  simp [FunDecl.tyVarCtx, TypeDecl.boundTyVarCtx, TypeDecl.boundTypeVars, FunDecl.binders]

/-- **The instantiated signature of a declared function is well formed.** -/
theorem FunDecl.sig_wellFormedLayout {D : DeclCtx} (hD : D.WellFormed) {f : String} {f_d : FunDecl}
    (hf : D.HasFunDecl f f_d) {Δ : TyVarCtx} (βs : List Lifetime) (κs : List (Option Lifetime))
    {τs : List Value} (hlτ : τs.length = f_d.typeVars.length)
    (hwτ : ∀ τ ∈ τs, τ.WellFormedLayout D Δ) :
    (f_d.sig βs κs τs).WellFormedLayout D Δ := by
  have hwf := hD.2 f f_d hf
  have hinst : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      (τ.substDecl f_d.binders (κs.map LftVar.ofOpt) τs).WellFormedLayout D Δ := by
    intro τ hτ
    have hτwf : τ.WellFormed D f_d.tyVarCtx := hwf.2.2.2.2.2.2.2.2.2.2.1 τ (by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hτ ⊢
      rcases hτ with ⟨p, hp, rfl⟩ | rfl
      · exact Or.inl ⟨p, Or.inl hp, rfl⟩
      · exact Or.inr rfl)
    have hτwf' : τ.WellFormedLayout D f_d.binders.boundTyVarCtx :=
      Value.WellFormedLayout.names_mono (Δ := f_d.tyVarCtx)
        (fun _ h => by rwa [FunDecl.binders_boundTyVarCtx_names]) τ hτwf.toLayout
    exact Value.WellFormedLayout.substDecl hD (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα)
      (by simpa [FunDecl.binders] using hlτ.symm) hwτ hτwf'
  rw [FunDecl.sig, Value.WellFormedLayout.fnPtr_iff]
  refine ⟨βs, rfl, ?_, fun τ' hτ' => ?_, ?_⟩
  · rw [LftOptConstraint.openBody_closeBody]
    exact LftVarConstraint.closed_map_toVar _
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ'
    have h := hinst p.2 (List.mem_append_left _ (List.mem_map_of_mem hp))
    rw [Value.openBody_closeBody βs (h.closed _)]
    exact h
  · have h := hinst f_d.output (List.mem_append_right _ (List.mem_singleton_self _))
    rw [Value.openBody_closeBody βs (h.closed _)]
    exact h

/-- The instantiation of a declared signature type at `callable` type arguments is
    well formed: the `Callable` type variables of `Δ(f_d)` are sent to `callable`
    types. -/
theorem FunDecl.substDecl_sig_wellFormed {D : DeclCtx} (hD : D.WellFormed) {f : String}
    {f_d : FunDecl} (hf : D.HasFunDecl f f_d) {Δ : TyVarCtx} (κs : List (Option Lifetime))
    {τs : List Value} (hlτ : τs.length = f_d.typeVars.length)
    (hwτ : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hcsτ : ∀ τ ∈ τs, τ.Callable D Δ) {τ : Value}
    (hτ : τ.WellFormed D f_d.tyVarCtx) :
    (τ.substDecl f_d.binders (κs.map LftVar.ofOpt) τs).WellFormed D Δ := by
  have hnd : (f_d.binders.typeVars.map TyVarBinder.name).Nodup := by
    simpa [FunDecl.binders, Function.comp_def] using (hD.2 f f_d hf).2.1
  have hlen : f_d.binders.typeVars.length ≤ τs.length := by
    simp [FunDecl.binders, hlτ]
  have hvar : ∀ a ∈ f_d.tyVarCtx.names, a ∈ f_d.binders.boundTypeVars ∨ a ∈ Δ.names := by
    intro a ha
    left
    simpa [FunDecl.tyVarCtx, TypeDecl.boundTypeVars, FunDecl.binders] using ha
  have hcall : ∀ a, TyVarCallable f_d.tyVarCtx a →
      ((f_d.binders.tyArg τs a).getD (.var a)).Callable D Δ := by
    intro a ha
    simp only [TyVarCallable, FunDecl.tyVarCtx, Set.mem_ofPred_eq] at ha
    rcases ha with ⟨i, hi, _, heq⟩ | ⟨i, hi, _, heq⟩ | ⟨i, hi, _, heq⟩
    · have hc := congrArg TyVarConstraint.capability heq
      cases hc
    · have hc := congrArg TyVarConstraint.capability heq
      cases hc
    · injection heq with hname
      subst hname
      have hiT : i < f_d.binders.typeVars.length := by simpa [FunDecl.binders] using hi
      have hnameT : (f_d.binders.typeVars[i]).name = f_d.typeVars[i] := by
        simp [FunDecl.binders]
      have hiτ : i < τs.length := by omega
      rw [← hnameT, TypeDecl.tyArg_getElem hnd hiT, List.getElem?_eq_getElem hiτ,
        Option.getD_some]
      exact hcsτ _ (List.getElem_mem hiτ)
  exact (Value.WellFormed.substTy_of hD hlen hwτ hvar hcall τ hτ).of_eraseFree hD
    (Value.eraseFree_substDecl (fun v hv => (hwτ v hv).closed) τ _
      (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα))

/-- `FunDecl.sig_wellFormedLayout` for well-formedness proper. Besides well-formed type
    arguments it needs the `callable` part: of the pointer type itself, and of the
    type arguments (for the `Callable` type variables of `Δ(f_d)`). Rv-FnPtr gives both
    (`callable(τ_j)`, `callable(τ_fn)`). -/
theorem FunDecl.sig_wellFormed {D : DeclCtx} (hD : D.WellFormed) {f : String} {f_d : FunDecl}
    (hf : D.HasFunDecl f f_d) {Δ : TyVarCtx} (βs : List Lifetime) (κs : List (Option Lifetime))
    {τs : List Value} (hlτ : τs.length = f_d.typeVars.length)
    (hwτ : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hcsτ : ∀ τ ∈ τs, τ.Callable D Δ)
    (hcs : (f_d.sig βs κs τs).Callable D Δ) :
    (f_d.sig βs κs τs).WellFormed D Δ := by
  have hwf := hD.2 f f_d hf
  have hinst : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      (τ.substDecl f_d.binders (κs.map LftVar.ofOpt) τs).WellFormed D Δ := by
    intro τ hτ
    have hτwf : τ.WellFormed D f_d.tyVarCtx := hwf.2.2.2.2.2.2.2.2.2.2.1 τ (by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hτ ⊢
      rcases hτ with ⟨p, hp, rfl⟩ | rfl
      · exact Or.inl ⟨p, Or.inl hp, rfl⟩
      · exact Or.inr rfl)
    exact FunDecl.substDecl_sig_wellFormed hD hf κs hlτ hwτ hcsτ hτwf
  refine Value.WellFormed.iff_layout_CS.mpr
    ⟨FunDecl.sig_wellFormedLayout hD hf βs κs hlτ (fun τ hτ => (hwτ τ hτ).toLayout), ?_⟩
  rw [FunDecl.sig] at hcs ⊢
  rw [Value.WellFormedCS.fnPtr_iff]
  refine ⟨hcs, fun βs' hlen' => ⟨fun τ' hτ' => ?_, ?_⟩⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ'
    have h := hinst p.2 (List.mem_append_left _ (List.mem_map_of_mem hp))
    refine Value.WellFormedCS.reopen (βs₀ := βs) hlen'.symm ?_
    rw [Value.openBody_closeBody βs h.closed]
    exact h.toCS
  · have h := hinst f_d.output (List.mem_append_right _ (List.mem_singleton_self _))
    refine Value.WellFormedCS.reopen (βs₀ := βs) hlen'.symm ?_
    rw [Value.openBody_closeBody βs h.closed]
    exact h.toCS

/-- The shape of an instantiated signature only depends on the shapes of the type
    arguments: the opening and lifetime arguments are erased. -/
theorem FunDecl.sig_shape (f_d : FunDecl) (βs βs' : List Lifetime)
    (κs κs' : List (Option Lifetime)) {τs τs' : List Value}
    (hτ : τs.map Value.shape = τs'.map Value.shape) :
    (f_d.sig βs κs τs).shape = (f_d.sig βs' κs' τs').shape := by
  simp only [FunDecl.sig, Value.shape, List.map_map, Function.comp_def, Value.shape_closeBody,
    Value.shape_substDecl (T_d := f_d.binders) (αs := κs.map LftVar.ofOpt)
      (αs' := κs'.map LftVar.ofOpt) hτ]

/-- Two instantiations of a declared signature at well-formed type arguments of
    the same shapes are compatible, whatever their opening and lifetime
    arguments. -/
theorem FunDecl.sig_compat {D : DeclCtx} (hD : D.WellFormed) {f : String} {f_d : FunDecl}
    (hf : D.HasFunDecl f f_d) {Δ : TyVarCtx} (βs βs' : List Lifetime)
    (κs κs' : List (Option Lifetime)) {τs τs' : List Value}
    (hlτ : τs.length = f_d.typeVars.length) (hlτ' : τs'.length = f_d.typeVars.length)
    (hwτ : ∀ τ ∈ τs, τ.WellFormed D Δ) (hwτ' : ∀ τ ∈ τs', τ.WellFormed D Δ)
    (hτ : τs.map Value.shape = τs'.map Value.shape) :
    Compat D (f_d.sig βs κs τs) (f_d.sig βs' κs' τs') := by
  have h₀ := FunDecl.sig_wellFormedLayout hD hf βs κs hlτ (fun τ hτ => (hwτ τ hτ).toLayout)
  have h₁ := FunDecl.sig_wellFormedLayout hD hf βs' κs' hlτ' (fun τ hτ => (hwτ' τ hτ).toLayout)
  exact Compat.ofShapeRec h₀.toL h₁.toL (h₀.closed _) (h₁.closed _)
    (f_d.sig_shape βs βs' κs κs' hτ)

/-- An instantiated signature at well-formed layout type arguments is compatible with a
    well-formed type of the same shape. -/
theorem FunDecl.sig_compat_of_shape {D : DeclCtx} (hD : D.WellFormed) {f : String}
    {f_d : FunDecl} (hf : D.HasFunDecl f f_d) {Δ : TyVarCtx} (βs : List Lifetime)
    (κs : List (Option Lifetime)) {τs : List Value} (hlτ : τs.length = f_d.typeVars.length)
    (hwτ : ∀ τ ∈ τs, τ.WellFormedLayout D Δ) {τ : Value} (hτ : τ.WellFormed D Δ)
    (hshape : (f_d.sig βs κs τs).shape = τ.shape) :
    Compat D (f_d.sig βs κs τs) τ :=
  have h := FunDecl.sig_wellFormedLayout hD hf βs κs hlτ hwτ
  Compat.ofShapeRec h.toL hτ.toL (h.closed _) hτ.closed hshape

/-- Closing lifetimes does not create symbolic identifiers. -/
theorem Value.symbols_closeLft_empty (τ : Value) :
    ∀ (k : Nat) (βs : List Lifetime), τ.symbols = ∅ → (τ.closeLft k βs).symbols = ∅ := by
  induction τ using Value.induct with
  | lit l => intro k βs h; simpa only [Value.closeLft] using h
  | var name => intro k βs h; simpa only [Value.closeLft] using h
  | symbolic s l => intro k βs h; simpa only [Value.closeLft] using h
  | tuple τs ih =>
      intro k βs h
      simp only [Value.closeLft, Value.symbols, Values.foldl_symbols_eq_empty,
        List.mem_map] at h ⊢
      refine ⟨trivial, ?_⟩
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ k βs (h.2 τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro k βs h
      simp only [Value.closeLft, Value.symbols, Finset.union_eq_empty] at h ⊢
      exact ⟨ihp k βs h.1, ihc k βs h.2⟩
  | shrBorrow α τ ih =>
      intro k βs h
      simp only [Value.closeLft, Value.symbols] at h ⊢
      exact ih k βs h
  | mutLoan α τ ih =>
      intro k βs h
      simp only [Value.closeLft, Value.symbols] at h ⊢
      exact ih k βs h
  | shrLoan α τ ih =>
      intro k βs h
      simp only [Value.closeLft, Value.symbols] at h ⊢
      exact ih k βs h
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro k βs h
      simp only [Value.closeLft, Value.symbols, Finset.union_eq_empty] at h ⊢
      exact ⟨⟨ihp k βs h.1.1, ihc k βs h.1.2⟩, ihf k βs h.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro k βs h
      simp only [Value.closeLft, Value.symbols, Finset.union_eq_empty] at h ⊢
      exact ⟨ihp k βs h.1, ihf k βs h.2⟩
  | box τ ih =>
      intro k βs h
      simp only [Value.closeLft, Value.symbols] at h ⊢
      exact ih k βs h
  | adt T αs τs ih =>
      intro k βs h
      simp only [Value.closeLft, Value.symbols, Values.foldl_symbols_eq_empty,
        List.mem_map] at h ⊢
      refine ⟨trivial, ?_⟩
      rintro _ ⟨τ, hτ, rfl⟩
      exact ih τ hτ k βs (h.2 τ hτ)
  | cons T n τs υs ihτ ihυ =>
      intro k βs h
      simp only [Value.closeLft, Value.symbols, Values.foldl_symbols_eq_empty,
        List.mem_map] at h ⊢
      refine ⟨trivial, ?_⟩
      rintro _ ⟨υ, hυ, rfl⟩
      exact ihυ υ hυ k βs (h.2 υ hυ)
  | bot τ ih =>
      intro k βs h
      simp only [Value.closeLft, Value.symbols]
  | fnPtr n C τs τ ihs ih =>
      intro k βs h
      simp only [Value.closeLft, Value.symbols, Values.foldl_symbols_eq_empty,
        Finset.union_eq_empty, List.mem_map] at h ⊢
      refine ⟨⟨trivial, ?_⟩, ih (k + 1) βs h.2⟩
      rintro _ ⟨τ', hτ', rfl⟩
      exact ihs τ' hτ' (k + 1) βs (h.1.2 τ' hτ')
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro k βs h
      simp only [Value.closeLft, Value.symbols, Finset.union_eq_empty] at h ⊢
      exact ⟨⟨h.1.1, ih₀ k βs h.1.2⟩, ih₁ k βs h.2⟩

/-- The instantiated signature of a well-formed function at symbol-free type
    arguments is symbol free. -/
theorem FunDecl.sig_symbols_empty {D : DeclCtx} {f_d : FunDecl}
    (hwf : f_d.WellFormed D) {βs : List Lifetime} {αs : List (Option Lifetime)}
    {τs : List Value} (hτs : ∀ τ ∈ τs, τ.symbols = ∅) :
    (f_d.sig βs αs τs).symbols = ∅ := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hdecl, -⟩ := hwf
  simp only [FunDecl.sig, Value.symbols, Finset.union_eq_empty,
    Values.foldl_symbols_eq_empty, List.mem_map]
  refine ⟨⟨trivial, ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact Value.symbols_closeLft_empty _ 0 βs (Value.symbols_substDecl_empty hτs _
      (hdecl _ (List.mem_append_left _ (List.mem_map_of_mem hp))))
  · exact Value.symbols_closeLft_empty _ 0 βs (Value.symbols_substDecl_empty hτs _
      (hdecl _ (List.mem_append_right _ (List.mem_singleton_self _))))


/-! ### Callability survives raising dropped lifetimes back -/

/-- **Callability survives putting back valid lifetimes where `∅` was**: a closed
    type whose lifetimes are valid is callable as soon as a type obtained from it
    by dropping lifetimes to `∅` is (the converse of `Value.Callable.ofLftDrop`). -/
theorem Value.Callable.ofLftRaise {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ (τ : Value) {Γ : LftCtx} {P : Lifetime → Prop} {τ' : Value}, τ.Closed →
      τ.AllValidLifetimes Γ → τ'.Callable D Δ →
      Value.LftDrop P τ τ' → τ.Callable D Δ := by
  have hopt : ∀ {Γ : LftCtx} {α : Option LftVar}, LftLiveOptV Γ α →
      ∃ b : Option Lifetime, α = (b : Option LftVar) ∧ LftLiveOpt Γ b := by
    rintro Γ α ⟨b, rfl, hb⟩
    exact ⟨b, (LftVar.monadLift_eq_ofOpt b).symm, hb⟩
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro l Γ P τ' _ _ _ _; exact .lit rfl
  case var =>
    intro a Γ P τ' _ _ hc hd
    cases hd
    cases hc with
    | var he hv => exact .var he hv
    | _ => cases ‹_ = _›
  case tuple =>
    intro τs ih Γ P τ' hc0 hlv hc hd
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc0
    have hlv := Value.AllValidLifetimes_tuple.mp hlv
    cases hd with
    | tuple hlen h =>
        cases hc with
        | tuple he hcs =>
            cases he
            refine .tuple rfl (fun i hi => ?_)
            exact ih _ (List.getElem_mem hi) (hc0 _ (List.getElem_mem hi))
              (hlv _ (List.getElem_mem hi)) (hcs i (by omega)) (h i hi (by omega))
        | _ => cases ‹_ = _›
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ P τ' hc0 hlv hc hd
    simp only [Value.Closed, Value.ClosedIn] at hc0
    obtain ⟨hα, hlp, hlc⟩ := Value.AllValidLifetimes_mutBorrow.mp hlv
    obtain ⟨b, rfl, hb⟩ := hopt hα
    cases hd with
    | mutBorrow _ hdp hdc =>
        cases hc with
        | mutBorrow he hp hcc =>
            cases he
            exact .mutBorrow rfl (ihp hc0.2.1 hlp hp hdp) (ihc hc0.2.2 hlc hcc hdc)
        | _ => cases ‹_ = _›
  case shrBorrow =>
    intro α τ ih Γ P τ' hc0 hlv hc hd
    simp only [Value.Closed, Value.ClosedIn] at hc0
    obtain ⟨hα, hlτ⟩ := Value.AllValidLifetimes_shrBorrow.mp hlv
    obtain ⟨b, rfl, hb⟩ := hopt hα
    cases hd with
    | shrBorrow _ hd' =>
        cases hc with
        | shrBorrow he hcc =>
            cases he
            exact .shrBorrow rfl (ih hc0.2 hlτ hcc hd')
        | _ => cases ‹_ = _›
  case mutLoan =>
    intro α τ _ Γ P τ' _ _ hc hd
    cases hd
    cases hc <;> cases ‹_ = _›
  case shrLoan =>
    intro α τ _ Γ P τ' _ _ hc hd
    cases hd
    cases hc <;> cases ‹_ = _›
  case resLoan =>
    intro α τ_p τ_c β τ_f _ _ _ Γ P τ' _ _ hc hd
    cases hd
    cases hc <;> cases ‹_ = _›
  case resBorrow =>
    intro α τ_p β τ_f _ _ Γ P τ' _ _ hc hd
    cases hd
    cases hc <;> cases ‹_ = _›
  case bot =>
    intro τ _ Γ P τ' _ _ hc hd
    cases hd
    cases hc <;> cases ‹_ = _›
  case symbolic =>
    intro s l Γ P τ' _ _ hc hd
    cases hd
    cases hc <;> cases ‹_ = _›
  case ifThenElse =>
    intro s τ₀ τ₁ _ _ Γ P τ' _ _ hc hd
    cases hd
    cases hc <;> cases ‹_ = _›
  case box =>
    intro τ ih Γ P τ' hc0 hlv hc hd
    simp only [Value.Closed, Value.ClosedIn] at hc0
    cases hd with
    | box hd' =>
        cases hc with
        | box he hcc =>
            cases he
            exact .box rfl (ih hc0 (Value.AllValidLifetimes_box.mp hlv) hcc hd')
        | _ => cases ‹_ = _›
  case adt =>
    intro T αs τs ih Γ P τ' hc0 hlv hc hd
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc0
    obtain ⟨hlα, hlτs⟩ := Value.AllValidLifetimes_adt.mp hlv
    cases hd with
    | adt hlenα _ hlen h =>
        cases hc with
        | @adt _ _ T_d αs₀ _ he hdecl hcl hτs =>
            cases he
            have hαs : αs = (αs.map LftVar.toFree?).map LftVar.ofOpt := by
              conv_lhs => rw [← List.map_id αs]
              simp only [List.map_map]
              exact (List.map_congr_left fun α hα =>
                (LftVar.Closed.ofOpt_toFree? (hc0.1 α hα)).symm)
            rw [hαs]
            refine .adt rfl hdecl hcl (fun j hj => ?_)
            exact ih _ (List.getElem_mem hj) (hc0.2 _ (List.getElem_mem hj))
              (hlτs _ (List.getElem_mem hj)) (hτs j (by omega)) (h j hj (by omega))
        | _ => cases ‹_ = _›
  case cons =>
    intro T n τs υs _ ihυ Γ P τ' hc0 hlv hc hd
    simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc0
    have hlv := Value.AllValidLifetimes_cons.mp hlv
    cases hd with
    | cons hlen h =>
        cases hc with
        | cons he hυs =>
            cases he
            refine .cons rfl (fun k hk => ?_)
            exact ihυ _ (List.getElem_mem hk) (hc0.2 _ (List.getElem_mem hk))
              (hlv _ (List.getElem_mem hk)) (hυs k (by omega)) (h k hk (by omega))
        | _ => cases ‹_ = _›
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ P τ' hc0 hlv hc hd
    cases hd with
    | @fnPtr _ _ C' _ τs' _ τ'' hlen h hτ =>
        obtain ⟨βs, hfr⟩ := Fresh.exists (Γ.lifetimes ∪ (Value.fnPtr n C τs τ).allLifetimes ∪
          (Value.fnPtr n C' τs' τ'').allLifetimes) n
        obtain ⟨hτs, hτb⟩ := hc.fnPtr_forall (hfr.mono fun x hx => by
          simp only [Finset.mem_union] at hx ⊢; tauto)
        obtain ⟨-, hvτs, hvτ⟩ := hlv.fnPtr_forall (hfr.mono fun x hx => by
          simp only [Finset.mem_union] at hx ⊢; tauto)
        have hlen' : (βs.map some).length = n := by simp [hfr.1]
        have hclosed : ∀ υ : Value, υ.ClosedIn [n] → (υ.openBody (βs.map some)).Closed :=
          fun υ hυ => Value.LC_openBody hlen' hυ
        simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc0
        exact .fnPtr rfl (hfr.mono fun x hx => by simp only [Finset.mem_union] at hx ⊢; tauto)
          (fun k hk => (ihop 0 (βs.map some)).1 _ (List.getElem_mem hk)
            (hclosed _ (hc0.2.1 _ (List.getElem_mem hk)))
            (hvτs _ (List.getElem_mem hk))
            (hτs _ (List.getElem_mem (by omega))) ((h k hk (by omega)).openLft 0))
          ((ihop 0 (βs.map some)).2 (hclosed _ hc0.2.2) hvτ hτb (hτ.openLft 0))


/-! ### Validity of an instantiated signature -/

/-- An ended optional lifetime is valid. -/
theorem LftCtx.liveOpt_endLft (Γ : LftCtx) (κ : Option Lifetime) :
    LftLiveOpt Γ (Γ.endLft κ) := by
  unfold LftCtx.endLft
  split
  · trivial
  · rename_i hd
    rcases κ with _ | a
    · trivial
    · by_contra hn
      exact hd (.mem hn)

/-- Every type drops to itself when no lifetime is constrained. -/
theorem Value.LftDrop.refl_true : ∀ τ : Value, Value.LftDrop (fun _ => True) τ τ := by
  have hα : ∀ x : Option LftVar, LftVar.Drop (fun _ => True) x x :=
    fun _ => Or.inr ⟨rfl, fun _ _ => trivial⟩
  have hl : ∀ {τs : List Value}, (∀ τ ∈ τs, Value.LftDrop (fun _ => True) τ τ) →
      ∀ i (hi : i < τs.length) (_ : i < τs.length),
        Value.LftDrop (fun _ => True) τs[i] τs[i] :=
    fun h i hi _ => h _ (List.getElem_mem hi)
  exact Value.induct (fun _ => .lit) (fun _ => .var) (fun _ ih => .tuple rfl (hl ih))
    (fun α _ _ ihp ihc => .mutBorrow (hα α) ihp ihc) (fun α _ ih => .shrBorrow (hα α) ih)
    (fun α _ ih => .mutLoan (hα α) ih) (fun α _ ih => .shrLoan (hα α) ih)
    (fun α _ _ β _ ihp ihc ihf => .resLoan (hα α) (hα β) ihp ihc ihf)
    (fun α _ β _ ihp ihf => .resBorrow (hα α) (hα β) ihp ihf) (fun _ ih => .box ih)
    (fun _ _ _ ih => .adt rfl (fun _ _ _ => hα _) rfl (hl ih))
    (fun _ _ _ _ _ ih => .cons rfl (hl ih)) (fun _ _ => .bot)
    (fun _ _ _ _ ih ihτ => .fnPtr rfl (hl ih) ihτ) (fun _ _ => .symbolic)
    (fun _ _ _ ih₀ ih₁ => .ifThenElse ih₀ ih₁)

/-- **An instantiated signature has valid lifetimes** when its lifetime arguments
    are valid (the bound lifetimes `βs` being live) and its type arguments are. -/
theorem FunDecl.sig_allValid {D : DeclCtx} (hD : D.WellFormed) {f : String}
    {f_d : FunDecl} (hf : D.HasFunDecl f f_d) {Γ : LftCtx}
    {βs : List Lifetime} (hβ : Fresh βs.length βs Γ.lifetimes) {κs : List (Option Lifetime)}
    {τs : List Value} (hκ : ∀ κ ∈ κs, LftLiveOpt (Γ.addLives βs) κ)
    (hτs : ∀ τ ∈ τs, τ.AllValidLifetimes Γ) (hτc : ∀ τ ∈ τs, τ.Closed) :
    (f_d.sig βs κs τs).AllValidLifetimes Γ := by
  have hwf := hD.2 f f_d hf
  have hdeclc : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output], τ.Closed := by
    intro τ hτ
    exact (hwf.2.2.2.2.2.2.2.2.2.2.1 τ (by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hτ ⊢
      rcases hτ with ⟨p, hp, rfl⟩ | rfl
      · exact Or.inl ⟨p, Or.inl hp, rfl⟩
      · exact Or.inr rfl)).closed
  have hclosed : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      (τ.substDecl f_d.binders (κs.map LftVar.ofOpt) τs).Closed := fun τ hτ =>
    Value.LC_substDecl τ [] _ τs (hdeclc τ hτ)
      (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα) (Values.LC_iff.mpr hτc)
  have hinst : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      (τ.substDecl f_d.binders (κs.map LftVar.ofOpt) τs).AllValidLifetimes (Γ.addLives βs) :=
    fun τ hτ => Value.substDecl_allValid τ (Value.allValid_own (hdeclc τ hτ)) hκ
      (fun v hv => (hτs v hv).mono fun a ha => LftLive.addLives_iff.mpr (Or.inl ha))
  have hfrsig : Fresh βs.length βs (Γ.lifetimes ∪ (f_d.sig βs κs τs).allLifetimes) :=
    hβ.union_of_not_mem fun β hb => FunDecl.not_mem_allLifetimes_sig f_d βs κs τs (Or.inl hb)
  rw [FunDecl.sig] at hfrsig ⊢
  refine Value.AllValidLifetimes_fnPtr.mpr ⟨βs, hfrsig, ?_, fun τ' hτ' => ?_, ?_⟩
  · rw [LftOptConstraint.openBody_closeBody]
    intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hc₀
    have hend : ∀ a, LftLiveOpt (Γ.addLives βs) (f_d.binders.lftArg κs a) := fun a => by
      rcases TypeDecl.lftArg_eq_none_or_mem (T_d := f_d.binders) (αs := κs) (α := a) with h | h
      · rw [h]; trivial
      · exact hκ _ h
    exact ⟨_, _, by simp [LftOptConstraint.toVar], hend d.shorter, hend d.longer⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ'
    have hmem : p.2 ∈ f_d.inputs.map Prod.snd ++ [f_d.output] :=
      List.mem_append_left _ (List.mem_map_of_mem hp)
    rw [Value.openBody_closeBody βs (hclosed _ hmem)]
    exact hinst _ hmem
  · have hmem : f_d.output ∈ f_d.inputs.map Prod.snd ++ [f_d.output] :=
      List.mem_append_right _ (List.mem_singleton_self _)
    rw [Value.openBody_closeBody βs (hclosed _ hmem)]
    exact hinst _ hmem


/-! ### Ending an instantiated signature -/

/-- **Ending an instantiated signature ends its lifetime arguments**: the bound
    lifetimes `βs` (fresh, opened by `End-FnPtr` at themselves) are live, so only
    the other arguments are ended. -/
theorem FunDecl.sig_endLifetimes {D : DeclCtx} (hD : D.WellFormed) {f : String}
    {f_d : FunDecl} (hf : D.HasFunDecl f f_d) {Δ : TyVarCtx} {Γ : LftCtx}
    {βs : List Lifetime} (hβ : Fresh βs.length βs Γ.lifetimes) {κs : List (Option Lifetime)}
    {τs τs' : List Value} (hok : SubstWfOk D f_d.binders Δ τs τs')
    (hwf' : ∀ v ∈ τs', v.WellFormed D Δ) (hcs' : ∀ v ∈ τs', v.Callable D Δ)
    (hlen : τs.length = τs'.length)
    (hends : ∀ j (hj : j < τs.length),
      Value.EndLifetimes D Δ (Γ.addLives βs) τs[j] (τs'[j]'(by omega))) :
    Value.EndLifetimes D Δ Γ (f_d.sig βs κs τs)
      (f_d.sig βs (endLftArgs (Γ.addLives βs) κs) τs') := by
  have hwf := hD.2 f f_d hf
  -- the annotations of the signature are well formed in `Δ_(f_d)`
  have hann : AnnOk D f_d.binders f_d.tyVarCtx Δ τs' := by
    refine ⟨le_of_eq hok.len', hwf', fun a ha => Or.inl ?_, fun a ha => ?_⟩
    · simpa [FunDecl.tyVarCtx, TypeDecl.boundTypeVars, FunDecl.binders] using ha
    · have hmem : a ∈ f_d.typeVars := by
        simp only [TyVarCallable, FunDecl.tyVarCtx, Set.mem_ofPred_eq] at ha
        rcases ha with ⟨i, hi, -, he⟩ | ⟨i, hi, -, he⟩ | ⟨i, hi, -, he⟩
        · cases he
        · cases he
        · injection he with he
          subst he
          exact List.getElem_mem hi
      cases h : f_d.binders.tyArg τs' a with
      | some v =>
          rw [Option.getD_some]
          unfold TypeDecl.tyArg at h
          split at h
          · exact hcs' v (List.mem_of_getElem? h)
          · cases h
      | none =>
          exfalso
          unfold TypeDecl.tyArg at h
          split at h
          · rename_i j hj
            have hjlt : j < f_d.binders.typeVars.length :=
              (List.findIdx?_eq_some_iff_getElem.mp hj).1
            have hlen' : f_d.binders.typeVars.length = τs'.length := hok.len'
            rw [List.getElem?_eq_getElem (by omega)] at h
            cases h
          · rename_i hn
            rw [List.findIdx?_eq_none_iff] at hn
            simpa [FunDecl.binders] using hn ⟨a, .invariant⟩ (by simp [FunDecl.binders, hmem])
  have hdeclW : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output], τ.WellFormed D f_d.tyVarCtx := by
    intro τ hτ
    exact hwf.2.2.2.2.2.2.2.2.2.2.1 τ (by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hτ ⊢
      rcases hτ with ⟨p, hp, rfl⟩ | rfl
      · exact Or.inl ⟨p, Or.inl hp, rfl⟩
      · exact Or.inr rfl)
  have hdecl : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      τ.WellFormedLayout D f_d.binders.boundTyVarCtx := by
    intro τ hτ
    have hτwf : τ.WellFormed D f_d.tyVarCtx := hwf.2.2.2.2.2.2.2.2.2.2.1 τ (by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hτ ⊢
      rcases hτ with ⟨p, hp, rfl⟩ | rfl
      · exact Or.inl ⟨p, Or.inl hp, rfl⟩
      · exact Or.inr rfl)
    exact Value.WellFormedLayout.names_mono (Δ := f_d.tyVarCtx)
      (fun _ h => by rwa [FunDecl.binders_boundTyVarCtx_names]) τ hτwf.toLayout
  have hclosed : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      (τ.substDecl f_d.binders (κs.map LftVar.ofOpt) τs).Closed := fun τ hτ =>
    Value.LC_substDecl τ [] _ τs ((hdecl τ hτ).closed _)
      (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα) (Values.LC_iff.mpr hok.closed)
  have hfrsig : Fresh βs.length βs (Γ.lifetimes ∪ (f_d.sig βs κs τs).allLifetimes) :=
    hβ.union_of_not_mem fun β hb => FunDecl.not_mem_allLifetimes_sig f_d βs κs τs (Or.inl hb)
  have hconstr : endConstraints (Γ.addLives βs) (f_d.instConstraints κs) =
      f_d.instConstraints (endLftArgs (Γ.addLives βs) κs) := by
    simp only [endConstraints, FunDecl.instConstraints, List.map_map, Function.comp_def,
      endLftArgs_eq_map]
    refine List.map_congr_left fun c _ => ?_
    rw [TypeDecl.lftArg_map (LftCtx.endLft_none _), TypeDecl.lftArg_map (LftCtx.endLft_none _)]
  rw [FunDecl.sig, FunDecl.sig]
  refine .fnPtr rfl rfl hfrsig rfl
    (τs'' := f_d.inputs.map fun p =>
      p.2.substDecl f_d.binders ((endLftArgs (Γ.addLives βs) κs).map LftVar.ofOpt) τs')
    (by simp) (by simp) (fun k hk => ?_) (fun k hk => by simp) ?_ rfl ?_ ?_
  · have hk' : k < f_d.inputs.length := by simpa using hk
    have hmem : f_d.inputs[k].2 ∈ f_d.inputs.map Prod.snd ++ [f_d.output] :=
      List.mem_append_left _ (List.mem_map_of_mem (List.getElem_mem hk'))
    simp only [List.getElem_map]
    rw [Value.openBody_closeBody βs (hclosed _ hmem)]
    exact Value.substDecl_endLifetimes hok hann hlen hends _ (hdecl _ hmem) (hdeclW _ hmem)
  · have hmem : f_d.output ∈ f_d.inputs.map Prod.snd ++ [f_d.output] :=
      List.mem_append_right _ (List.mem_singleton_self _)
    rw [Value.openBody_closeBody βs (hclosed _ hmem)]
    exact Value.substDecl_endLifetimes hok hann hlen hends _ (hdecl _ hmem) (hdeclW _ hmem)
  · rw [LftOptConstraint.openBody_closeBody]
    exact LftVarConstraint.closed_map_toVar _
  · rw [LftOptConstraint.openFree_closeBody, hconstr]

end BorrowCheck.BC

end
