/-
  BorrowCheck.BC.Proofs.SigWellFormed — the instantiated signature of a declared
  function is well formed (hence closed) for well-formed type arguments and
  optional free lifetime arguments. Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.LifetimeMaps
public import BorrowCheck.BC.Proofs.EndRename
public import BorrowCheck.BC.Proofs.LftDrop
public import BorrowCheck.BC.Proofs.StrongEnd.SubstDecl
public import BorrowCheck.BC.Proofs.EndableSubst

@[expose] public section

namespace BorrowCheck.BC

/-! ### Accessors of `FunDecl.WellFormed`

`FunDecl.WellFormed` is a conjunction following the order of
`doc/BC/16-functions.typ`; the proofs read its conjuncts through these names. -/

section FunDeclWellFormed

variable {D : DeclCtx} {f_d : FunDecl}

/-- The declared lifetime constraints only relate bound lifetimes. -/
theorem FunDecl.WellFormed.constraintsBound (hwf : f_d.WellFormed D) :
    ∀ c ∈ f_d.lifetimeConstraints,
      c.shorter ∈ f_d.lifetimes.toFinset ∧ c.longer ∈ f_d.lifetimes.toFinset := by
  obtain ⟨-, -, -, -, -, -, -, -, -, h, -⟩ := hwf
  exact h

/-- The type variables of the body are bound. -/
theorem FunDecl.WellFormed.bodyTypeVars (hwf : f_d.WellFormed D) :
    Block.typeVars f_d.body ⊆ f_d.typeVars.toFinset := by
  obtain ⟨-, -, -, -, -, -, h, -⟩ := hwf
  exact h

/-- No symbolic id occurs in the signature. -/
theorem FunDecl.WellFormed.sigSymbols (hwf : f_d.WellFormed D) :
    ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output], τ.symbols = ∅ := by
  obtain ⟨-, -, -, -, -, -, -, h, -⟩ := hwf
  exact h

/-- No symbolic id occurs in the body. -/
theorem FunDecl.WellFormed.bodySymbols (hwf : f_d.WellFormed D) :
    Block.symbols f_d.body = ∅ := by
  obtain ⟨-, -, -, -, -, -, -, -, h, -⟩ := hwf
  exact h

/-- Every input, local and output type is well formed. -/
theorem FunDecl.WellFormed.typesWf (hwf : f_d.WellFormed D) :
    ∀ τ ∈ (f_d.inputs ++ f_d.locals).map Prod.snd ++ [f_d.output],
      τ.WellFormed D f_d.tyVarCtx := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hin, hout, -⟩ := hwf
  intro τ hτ
  rcases List.mem_append.mp hτ with hτ | hτ
  · obtain ⟨⟨x, τ'⟩, hp, rfl⟩ := List.mem_map.mp hτ
    exact hin x τ' hp
  · rw [List.mem_singleton.mp hτ]
    exact hout

/-- No empty lifetime occurs in the signature. -/
theorem FunDecl.WellFormed.noEmpty (hwf : f_d.WellFormed D) :
    ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output], τ.noEmptyLifetime := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h, -⟩ := hwf
  exact h

/-- The output type is moveable. -/
theorem FunDecl.WellFormed.outputMoveable (hwf : f_d.WellFormed D) :
    f_d.output.isMoveable D f_d.tyVarCtx := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := hwf
  exact h

end FunDeclWellFormed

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
  have hwf := hD.funDecl hf
  have hinst : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      (τ.substDecl f_d.binders (κs.map LftVar.ofOpt) τs).WellFormedLayout D Δ := by
    intro τ hτ
    have hτwf : τ.WellFormed D f_d.tyVarCtx := FunDecl.WellFormed.typesWf hwf τ (by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hτ ⊢
      rcases hτ with ⟨p, hp, rfl⟩ | rfl
      · exact Or.inl ⟨p, Or.inl hp, rfl⟩
      · exact Or.inr rfl)
    have hτwf' : τ.WellFormedLayout D f_d.binders.boundTyVarCtx :=
      Value.WellFormedLayout.names_mono (Δ := f_d.tyVarCtx)
        (fun _ h => by rwa [FunDecl.binders_boundTyVarCtx_names]) τ hτwf.toLayout
    exact Value.WellFormedLayout.substDecl hD (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα)
      (by simpa [FunDecl.binders] using hlτ.symm) hwτ hτwf'
  rw [FunDecl.sig_eq, Value.WellFormedLayout.fnPtr_iff]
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

/-- The instantiation of a declared signature type at well-formed type arguments is well
    formed. -/
theorem FunDecl.substDecl_sig_wellFormed {D : DeclCtx} (hD : D.WellFormed) {f : String}
    {f_d : FunDecl} (_hf : D.HasFunDecl f f_d) {Δ : TyVarCtx} (κs : List (Option Lifetime))
    {τs : List Value} (hlτ : τs.length = f_d.typeVars.length)
    (hwτ : ∀ τ ∈ τs, τ.WellFormed D Δ) {τ : Value}
    (hτ : τ.WellFormed D f_d.tyVarCtx) :
    (τ.substDecl f_d.binders (κs.map LftVar.ofOpt) τs).WellFormed D Δ := by
  have hlen : f_d.binders.typeVars.length ≤ τs.length := by
    simp [FunDecl.binders, hlτ]
  have hvar : ∀ a ∈ f_d.tyVarCtx.names, a ∈ f_d.binders.boundTypeVars ∨ a ∈ Δ.names := by
    intro a ha
    left
    simpa [FunDecl.tyVarCtx, TypeDecl.boundTypeVars, FunDecl.binders] using ha
  exact (Value.WellFormed.substTy_of hD hlen hwτ hvar τ hτ).of_eraseFree hD
    (Value.eraseFree_substDecl (fun v hv => (hwτ v hv).closed) τ _
      (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα))

/-- `FunDecl.sig_wellFormedLayout` for well-formedness proper. -/
theorem FunDecl.sig_wellFormed {D : DeclCtx} (hD : D.WellFormed) {f : String} {f_d : FunDecl}
    (hf : D.HasFunDecl f f_d) {Δ : TyVarCtx} (βs : List Lifetime) (κs : List (Option Lifetime))
    {τs : List Value} (hlτ : τs.length = f_d.typeVars.length)
    (hwτ : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    (f_d.sig βs κs τs).WellFormed D Δ :=
  (FunDecl.sig_wellFormedLayout hD hf βs κs hlτ (fun τ hτ => (hwτ τ hτ).toLayout)).toWF

/-- The shape of an instantiated signature only depends on the shapes of the type
    arguments: the opening and lifetime arguments are erased. -/
theorem FunDecl.sig_shape (f_d : FunDecl) (βs βs' : List Lifetime)
    (κs κs' : List (Option Lifetime)) {τs τs' : List Value}
    (hτ : τs.map Value.shape = τs'.map Value.shape) :
    (f_d.sig βs κs τs).shape = (f_d.sig βs' κs' τs').shape := by
  simp only [FunDecl.sig_eq, Value.shape, List.map_map, Function.comp_def, Value.shape_closeBody,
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
  have hdecl := FunDecl.WellFormed.sigSymbols hwf
  simp only [FunDecl.sig_eq, Value.symbols, Finset.union_eq_empty,
    Values.foldl_symbols_eq_empty, List.mem_map]
  refine ⟨⟨trivial, ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact Value.symbols_closeLft_empty _ 0 βs (Value.symbols_substDecl_empty hτs _
      (hdecl _ (List.mem_append_left _ (List.mem_map_of_mem hp))))
  · exact Value.symbols_closeLft_empty _ 0 βs (Value.symbols_substDecl_empty hτs _
      (hdecl _ (List.mem_append_right _ (List.mem_singleton_self _))))


/-! ### Validity of an instantiated signature -/

/-- An ended optional lifetime is valid. -/
theorem LftCtx.liveOpt_endLft (Γ : LftCtx) (κ : Option Lifetime) :
    LftLiveOpt Γ (Γ.endLft κ) := by
  unfold LftCtx.endLft
  split
  · exact LftLiveOpt_none
  · rename_i hd
    rcases κ with _ | a
    · exact LftLiveOpt_none
    · by_contra hn
      exact hd (.mem rfl fun hm => hn (LftLiveOpt_some.mpr hm))

/-- Every type drops to itself when no lifetime is constrained. -/
theorem Value.LftDrop.refl_true : ∀ τ : Value, Value.LftDrop (fun _ => True) τ τ := by
  have hα : ∀ x : Option LftVar, LftVar.Drop (fun _ => True) x x :=
    fun _ => Or.inr ⟨rfl, fun _ _ => trivial⟩
  have hl : ∀ {τs : List Value}, (∀ τ ∈ τs, Value.LftDrop (fun _ => True) τ τ) →
      ∀ i (hi : i < τs.length) (_ : i < τs.length),
        Value.LftDrop (fun _ => True) τs[i] τs[i] :=
    fun h i hi _ => h _ (List.getElem_mem hi)
  exact Value.induct (fun _ => .lit) (fun _ => .var)
    (fun α _ _ ihp ihc => .mutBorrow (hα α) ihp ihc) (fun α _ ih => .mutLoan (hα α) ih)
    (fun α _ ih => .shrBorrow (hα α) ih) (fun α _ ih => .shrLoan (hα α) ih)
    (fun α _ β _ ihp ihf => .resBorrow (hα α) (hα β) ihp ihf)
    (fun α _ _ β _ ihp ihc ihf => .resLoan (hα α) (hα β) ihp ihc ihf) (fun _ ih => .box ih)
    (fun _ ih => .tuple rfl (hl ih))
    (fun _ _ _ ih => .adt rfl (fun _ _ _ => hα _) rfl (hl ih))
    (fun _ _ _ _ _ ih => .cons rfl (hl ih)) (fun _ _ => .bot)
    (fun _ _ _ _ ih ihτ => .fnPtr rfl (hl ih) ihτ) (fun _ _ => .symbolic)
    (fun _ _ _ ih₀ ih₁ => .ifThenElse ih₀ ih₁)

/-- Closing the lifetimes `βs` turns a lifetime valid in `Γ.addLives βs` into one
    valid in `Γ`. -/
theorem LftLiveOptV.closeLft_addLives {Γ : LftCtx} {βs : List Lifetime} {k : Nat}
    {α : Option LftVar} (h : LftLiveOptV (Γ.addLives βs) α) :
    LftLiveOptV Γ (α.map (LftVar.closeLft k βs)) := by
  rcases α with _ | (a | b)
  · exact LftLiveOptV_none
  · simp only [Option.map_some, LftVar.closeLft]
    split
    · exact LftLiveOptV_bound
    · rename_i hi
      exact LftLiveOptV_free.mpr ((LftLive.addLives_iff.mp (LftLiveOptV_free.mp h)).resolve_right
        (List.idxOf?_eq_none_iff.mp hi))
  · exact LftLiveOptV_bound

/-- Closing the lifetimes `βs` of a closed type valid in `Γ.addLives βs` gives a
    type valid in `Γ`. -/
theorem Value.AllValidLifetimes.closeBody_addLives {Γ : LftCtx} {βs : List Lifetime}
    {τ : Value} (hc : τ.Closed) (h : τ.AllValidLifetimes (Γ.addLives βs)) :
    (τ.closeBody βs).AllValidLifetimes Γ := by
  rw [Value.allValidLifetimes_iff_lifetimes] at h ⊢
  intro a ha
  have hnot : a ∉ βs := fun hb => Value.not_mem_lifetimes_closeLft hb τ 0 ha
  have hmem : a ∈ τ.lifetimes := by
    have := (Value.mem_lifetimes_openLft βs (τ.closeBody βs) 0 a).1 ha
    rwa [← Value.openBody, Value.openBody_closeBody βs hc] at this
  exact (LftLive.addLives_iff.mp (h a hmem)).resolve_right hnot

/-- **An instantiated signature has valid lifetimes** when its lifetime arguments
    are valid (the bound lifetimes `βs` being live) and its type arguments are. -/
theorem FunDecl.sig_allValid {D : DeclCtx} (hD : D.WellFormed) {f : String}
    {f_d : FunDecl} (hf : D.HasFunDecl f f_d) {Γ : LftCtx}
    {βs : List Lifetime} {κs : List (Option Lifetime)}
    {τs : List Value} (hκ : ∀ κ ∈ κs, LftLiveOpt (Γ.addLives βs) κ)
    (hτs : ∀ τ ∈ τs, τ.AllValidLifetimes Γ) (hτc : ∀ τ ∈ τs, τ.Closed) :
    (f_d.sig βs κs τs).AllValidLifetimes Γ := by
  have hwf := hD.funDecl hf
  have hdeclc : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output], τ.Closed := by
    intro τ hτ
    exact (FunDecl.WellFormed.typesWf hwf τ (by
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
    fun τ _ => Value.substDecl_allValid τ hκ
      (fun v hv => (hτs v hv).mono fun a ha => LftLive.addLives_iff.mpr (Or.inl ha))
  rw [FunDecl.sig_eq]
  refine Value.AllValidLifetimes_fnPtr.mpr ⟨?_, fun τ' hτ' => ?_, ?_⟩
  · intro c hc
    simp only [LftOptConstraint.closeBody, LftVarConstraint.closeBody, LftVarConstraint.closeLft,
      List.map_map, List.mem_map, Function.comp_apply] at hc
    obtain ⟨c₀, hc₀, rfl⟩ := hc
    obtain ⟨d, -, rfl⟩ := List.mem_map.mp hc₀
    have hend : ∀ a, LftLiveOpt (Γ.addLives βs) (f_d.binders.lftArg κs a) := fun a => by
      rcases TypeDecl.lftArg_eq_none_or_mem (T_d := f_d.binders) (αs := κs) (α := a) with h | h
      · rw [h]
        exact LftLiveOpt_none
      · exact hκ _ h
    exact ⟨LftLiveOptV.closeLft_addLives (LftLiveOptV_ofOpt.mpr (hend d.shorter)),
      LftLiveOptV.closeLft_addLives (LftLiveOptV_ofOpt.mpr (hend d.longer))⟩
  · obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ'
    have hmem : p.2 ∈ f_d.inputs.map Prod.snd ++ [f_d.output] :=
      List.mem_append_left _ (List.mem_map_of_mem hp)
    exact Value.AllValidLifetimes.closeBody_addLives (hclosed _ hmem) (hinst _ hmem)
  · have hmem : f_d.output ∈ f_d.inputs.map Prod.snd ++ [f_d.output] :=
      List.mem_append_right _ (List.mem_singleton_self _)
    exact Value.AllValidLifetimes.closeBody_addLives (hclosed _ hmem) (hinst _ hmem)


/-! ### Ending an instantiated signature -/

/-- **Ending an instantiated signature ends its lifetime arguments**: the bound
    lifetimes `βs` (fresh, opened by `End-FnPtr` at themselves) are live, so only
    the other arguments are ended. -/
theorem FunDecl.sig_endLifetimes {D : DeclCtx} (hD : D.WellFormed) {f : String}
    {f_d : FunDecl} (hf : D.HasFunDecl f f_d) {Δ : TyVarCtx} {Γ : LftCtx}
    {βs : List Lifetime} (hβ : Fresh βs.length βs Γ.lifetimes) {κs : List (Option Lifetime)}
    {τs τs' : List Value} (hok : SubstWfOk D f_d.binders Δ τs τs')
    (hwf' : ∀ v ∈ τs', v.WellFormed D Δ)
    (hlen : τs.length = τs'.length)
    (hends : ∀ j (hj : j < τs.length),
      Value.EndLifetimes D (Γ.addLives βs) τs[j] (τs'[j]'(by omega))) :
    Value.EndLifetimes D Γ (f_d.sig βs κs τs)
      (f_d.sig βs (endLftArgs (Γ.addLives βs) κs) τs') := by
  have hwf := hD.funDecl hf
  -- the annotations of the signature are well formed in `Δ_(f_d)`
  have hann : AnnOk D f_d.binders f_d.tyVarCtx Δ τs' := by
    refine ⟨le_of_eq hok.len', hwf', fun a ha => Or.inl ?_⟩
    simpa [FunDecl.tyVarCtx, TypeDecl.boundTypeVars, FunDecl.binders] using ha
  have hdeclW : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output], τ.WellFormed D f_d.tyVarCtx := by
    intro τ hτ
    exact FunDecl.WellFormed.typesWf hwf τ (by
      simp only [List.mem_append, List.mem_map, List.mem_singleton] at hτ ⊢
      rcases hτ with ⟨p, hp, rfl⟩ | rfl
      · exact Or.inl ⟨p, Or.inl hp, rfl⟩
      · exact Or.inr rfl)
  have hdecl : ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output],
      τ.WellFormedLayout D f_d.binders.boundTyVarCtx := by
    intro τ hτ
    have hτwf : τ.WellFormed D f_d.tyVarCtx := FunDecl.WellFormed.typesWf hwf τ (by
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
  have hfrsig : Fresh βs.length βs (Γ.lifetimes ∪ (f_d.sig βs κs τs).lifetimes) :=
    hβ.union_of_not_mem fun β hb => FunDecl.not_mem_lifetimes_sig f_d βs κs τs (Or.inl hb)
  have hconstr : endConstraints (Γ.addLives βs) (f_d.instConstraintsOld κs) =
      f_d.instConstraintsOld (endLftArgs (Γ.addLives βs) κs) := by
    simp only [endConstraints, FunDecl.instConstraintsOld, List.map_map, Function.comp_def,
      endLftArgs_eq_map]
    refine List.map_congr_left fun c _ => ?_
    rw [TypeDecl.lftArg_map (LftCtx.endLft_none _), TypeDecl.lftArg_map (LftCtx.endLft_none _)]
  rw [FunDecl.sig_eq] at hfrsig
  rw [FunDecl.sig_eq, FunDecl.sig_eq]
  refine .fnPtrOld rfl rfl hfrsig rfl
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
