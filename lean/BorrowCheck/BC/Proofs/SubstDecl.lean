module

public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubstDeclSyntax
public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.DeclWellFormed

@[expose] public section

/-!
# Instantiation and well-formedness

The arity invariant `Value.ArityOk`, and the preservation of well-formedness and
compatibility by declaration instantiation and lifetime maps. The purely
syntactic commutation lemmas live in `SubstDeclSyntax`.
-/

namespace BorrowCheck.BC


/-! ### The arity invariant carried by the substitution lemma

`Subtype-Cons-Adt` and `Subtype-Adt-Struct` compare their fields against
`fieldTypes`, and `Value.substDecl_substDecl` only composes when enough type
arguments were supplied. `WellTyped` records that, but it also records the
field *layout*, which the subtyping induction would then have to re-establish.
`ArityOk` keeps only what is needed, and is consequently closed under
instantiation with no side conditions. -/

mutual
/-- Every ADT node is applied to exactly its declared number of type
    arguments. -/
def Value.ArityOk (D : DeclCtx) : Value → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => Values.ArityOk D τs
  | .mutBorrow _ τ_p τ_c => τ_p.ArityOk D ∧ τ_c.ArityOk D
  | .shrBorrow _ τ => τ.ArityOk D
  | .mutLoan _ τ => τ.ArityOk D
  | .shrLoan _ τ => τ.ArityOk D
  | .resLoan _ τ_p τ_c _ τ_f => τ_p.ArityOk D ∧ τ_c.ArityOk D ∧ τ_f.ArityOk D
  | .resBorrow _ τ_p _ τ_f => τ_p.ArityOk D ∧ τ_f.ArityOk D
  | .box τ => τ.ArityOk D
  | .adt T _ τs =>
      ∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.typeVars.length = τs.length ∧ Values.ArityOk D τs
  | .cons T _ τs υs =>
      ∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.typeVars.length = τs.length ∧
        Values.ArityOk D τs ∧ Values.ArityOk D υs
  | .bot τ => τ.ArityOk D
  | .fnPtr _ _ τs τ => Values.ArityOk D τs ∧ τ.ArityOk D
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.ArityOk D ∧ τ₁.ArityOk D

def Values.ArityOk (D : DeclCtx) : List Value → Prop
  | [] => True
  | τ :: τs => τ.ArityOk D ∧ Values.ArityOk D τs
end

theorem Values.ArityOk.get {D : DeclCtx} {τs : List Value}
    (h : Values.ArityOk D τs) (i : Nat) (hi : i < τs.length) :
    τs[i].ArityOk D := by
  induction τs generalizing i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

private theorem Values.ArityOk.of_forall {D : DeclCtx} {τs : List Value}
    (h : ∀ τ ∈ τs, τ.ArityOk D) : Values.ArityOk D τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (by simp), ih (fun w hw => h w (by simp [hw]))⟩

theorem Values.ArityOk.mem {D : DeclCtx} {τs : List Value}
    (h : Values.ArityOk D τs) {τ : Value} (hτ : τ ∈ τs) : τ.ArityOk D := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
  exact h.get i hi

private theorem Values.ArityOk.congr {D : DeclCtx} {τs τs' : List Value}
    (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), τs[i].ArityOk D ↔ τs'[i].ArityOk D) :
    Values.ArityOk D τs ↔ Values.ArityOk D τs' := by
  constructor
  · intro ha
    apply Values.ArityOk.of_forall
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact (h i (by omega)).mp (ha.get i (by omega))
  · intro ha
    apply Values.ArityOk.of_forall
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact (h i hi).mpr (ha.get i (by omega))


private theorem Values.ArityOk.map {D : DeclCtx} {f : Value → Value} {vs : List Value}
    (ih : ∀ v ∈ vs, v.ArityOk D → (f v).ArityOk D) (h : Values.ArityOk D vs) :
    Values.ArityOk D (vs.map f) := by
  refine Values.ArityOk.of_forall (fun w hw => ?_)
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  exact ih v hv (h.mem hv)

/-- The arity invariant is closed under shifting bound lifetimes. -/
private theorem Value.ArityOk.shiftLft {D : DeclCtx} :
    ∀ τ : Value, ∀ c, τ.ArityOk D → (τ.shiftLft c).ArityOk D := by
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cLit => intro _ _ _; simp only [Value.shiftLft, Value.ArityOk]
  case cVar => intro _ _ _; simp only [Value.shiftLft, Value.ArityOk]
  case cSymbolic => intro _ _ _ _; simp only [Value.shiftLft, Value.ArityOk]
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ c h
      simp only [Value.shiftLft, Value.ArityOk] at h ⊢
      exact ⟨ih₀ c h.1, ih₁ c h.2⟩
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf c h
      simp only [Value.shiftLft, Value.ArityOk] at h ⊢
      exact ⟨ihp c h.1, ihc c h.2.1, ihf c h.2.2⟩
  case cResBorrow =>
      intro _ _ _ _ ihp ihf c h
      simp only [Value.shiftLft, Value.ArityOk] at h ⊢
      exact ⟨ihp c h.1, ihf c h.2⟩
  case cTuple =>
      intro vs ih c h
      simp only [Value.shiftLft, Value.ArityOk] at h ⊢
      exact Values.ArityOk.map (fun v hv => ih v hv c) h
  case cMutBorrow =>
      intro _ τ_p τ_c ihp ihc c h
      simp only [Value.shiftLft, Value.ArityOk] at h ⊢
      exact ⟨ihp c h.1, ihc c h.2⟩
  case cShrBorrow | cMutLoan | cShrLoan =>
      intro _ τ ih c h
      simp only [Value.shiftLft, Value.ArityOk] at h ⊢
      exact ih c h
  case cBox | cBot =>
      intro τ ih c h
      simp only [Value.shiftLft, Value.ArityOk] at h ⊢
      exact ih c h
  case cAdt =>
      intro T as vs ih c h
      simp only [Value.shiftLft, Value.ArityOk] at h ⊢
      obtain ⟨U_d, hd, hlen, hargs'⟩ := h
      exact ⟨U_d, hd, by simpa using hlen, Values.ArityOk.map (fun v hv => ih v hv c) hargs'⟩
  case cCons =>
      intro T n vs υs ihτ ihυ c h
      simp only [Value.shiftLft, Value.ArityOk] at h ⊢
      obtain ⟨U_d, hd, hlen, hargs', hfields⟩ := h
      exact ⟨U_d, hd, by simpa using hlen,
        Values.ArityOk.map (fun v hv => ihτ v hv c) hargs',
        Values.ArityOk.map (fun v hv => ihυ v hv c) hfields⟩
  case cFnPtr =>
      intro n C vs τ ihs ih c h
      simp only [Value.shiftLft, Value.ArityOk] at h ⊢
      exact ⟨Values.ArityOk.map (fun v hv => ihs v hv (c + 1)) h.1, ih (c + 1) h.2⟩

private theorem Values.ArityOk.map_iff {D : DeclCtx} {f : Value → Value} {vs : List Value}
    (ih : ∀ v ∈ vs, (f v).ArityOk D ↔ v.ArityOk D) :
    Values.ArityOk D (vs.map f) ↔ Values.ArityOk D vs := by
  induction vs with
  | nil => exact Iff.rfl
  | cons v vs ihv =>
      simp only [List.map_cons, Values.ArityOk]
      exact and_congr (ih v (by simp)) (ihv (fun w hw => ih w (by simp [hw])))

/-- Opening bound lifetimes does not affect the arity invariant. -/
theorem Value.ArityOk.openLft_iff {D : DeclCtx} (βs : List (Option Lifetime)) :
    ∀ τ : Value, ∀ k, (τ.openLft k βs).ArityOk D ↔ τ.ArityOk D := by
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cLit | cVar | cSymbolic => intros; simp only [Value.openLft]
  case cTuple =>
      intro vs ih k
      simp only [Value.openLft, Value.ArityOk]
      exact Values.ArityOk.map_iff (fun v hv => ih v hv k)
  case cMutBorrow =>
      intro _ p q ihp ihq k
      simp only [Value.openLft, Value.ArityOk, ihp k, ihq k]
  case cShrBorrow | cMutLoan | cShrLoan =>
      intro _ τ ih k
      simp only [Value.openLft, Value.ArityOk, ih k]
  case cBox | cBot =>
      intro τ ih k
      simp only [Value.openLft, Value.ArityOk, ih k]
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf k
      simp only [Value.openLft, Value.ArityOk, ihp k, ihc k, ihf k]
  case cResBorrow =>
      intro _ _ _ _ ihp ihf k
      simp only [Value.openLft, Value.ArityOk, ihp k, ihf k]
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ k
      simp only [Value.openLft, Value.ArityOk, ih₀ k, ih₁ k]
  case cAdt =>
      intro T as vs ih k
      simp only [Value.openLft, Value.ArityOk, List.length_map,
        Values.ArityOk.map_iff (fun v hv => ih v hv k)]
  case cCons =>
      intro T n vs υs ihτ ihυ k
      simp only [Value.openLft, Value.ArityOk, List.length_map,
        Values.ArityOk.map_iff (fun v hv => ihτ v hv k),
        Values.ArityOk.map_iff (fun v hv => ihυ v hv k)]
  case cFnPtr =>
      intro n C vs τ ihs ih k
      simp only [Value.openLft, Value.ArityOk, ih (k + 1),
        Values.ArityOk.map_iff (fun v hv => ihs v hv (k + 1))]


/-- Well-formed values satisfy the arity invariant: `Value.WellFormed` records
    the declared arity of every ADT node exactly, which is (strictly more than)
    what `Value.ArityOk` asks for. -/
theorem Value.WellFormedL.arityOk {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {τ : Value}, τ.WellFormedL D Δ → τ.ArityOk D := by
  intro τ
  induction τ using Value.induct_open with
  | lit _ => intro _; trivial
  | var _ => intro _; trivial
  | tuple τs ih =>
      intro h
      rw [Value.WellFormedL.tuple_iff] at h
      exact Values.ArityOk.of_forall (fun w hw => ih w hw (h w hw))
  | mutBorrow _ τ_p τ_c ihp ihc =>
      intro h
      rw [Value.WellFormedL.mutBorrow_iff] at h
      exact ⟨ihp h.2.1, ihc h.2.2⟩
  | shrBorrow _ _ ih => intro h; rw [Value.WellFormedL.shrBorrow_iff] at h; exact ih h
  | mutLoan _ _ ih => intro h; rw [Value.WellFormedL.mutLoan_iff] at h; exact ih h
  | shrLoan _ _ ih => intro h; rw [Value.WellFormedL.shrLoan_iff] at h; exact ih h
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro h
      rw [Value.WellFormedL.resLoan_iff] at h
      exact ⟨ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro h
      rw [Value.WellFormedL.resBorrow_iff] at h
      exact ⟨ihp h.2.1, ihf h.2.2⟩
  | box _ ih => intro h; rw [Value.WellFormedL.box_iff] at h; exact ih h
  | adt T αs τs ih =>
      intro h
      rw [Value.WellFormedL.adt_iff] at h
      obtain ⟨⟨T_d, hd, _, hlenτ⟩, hargs⟩ := h
      exact ⟨T_d, hd, hlenτ,
        Values.ArityOk.of_forall (fun w hw => ih w hw (hargs w hw))⟩
  | cons T n τs υs ihτ ihυ =>
      intro h
      rw [Value.WellFormedL.cons_iff] at h
      obtain ⟨hargs, ⟨T_d, hd, hlenτ, -⟩, hfields⟩ := h
      exact ⟨T_d, hd, hlenτ,
        Values.ArityOk.of_forall (fun w hw => ihτ w hw (hargs w hw)),
        Values.ArityOk.of_forall (fun w hw => ihυ w hw (hfields w hw))⟩
  | bot _ ih => intro h; rw [Value.WellFormedL.bot_iff] at h; exact ih h
  | fnPtr n C τs τ _ _ ihopen =>
      intro h
      rw [Value.WellFormedL.fnPtr_iff] at h
      obtain ⟨βs, -, -, hτs, hτ⟩ := h
      exact ⟨Values.ArityOk.of_forall (fun w hw =>
          (Value.ArityOk.openLft_iff (βs.map some) w 0).mp
            ((ihopen 0 (βs.map some)).1 w hw (hτs w hw))),
        (Value.ArityOk.openLft_iff (βs.map some) τ 0).mp ((ihopen 0 (βs.map some)).2 hτ)⟩
  | symbolic s l => intro h; trivial
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      rw [Value.WellFormedL.ifThenElse_iff] at h
      exact ⟨ih₀ h.2.1, ih₁ h.2.2⟩

/-- Well-formed values satisfy the arity invariant. -/
theorem Value.WellFormed.arityOk {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormed D Δ) : τ.ArityOk D :=
  Value.WellFormedL.arityOk h.toL

/-- The arity invariant is closed under instantiation. -/
private theorem Value.ArityOk.substDecl {D : DeclCtx} {T_d : TypeDecl} :
    ∀ τ : Value, ∀ (αs : List (Option LftVar)) (τs : List Value),
      Values.ArityOk D τs → τ.ArityOk D → (τ.substDecl T_d αs τs).ArityOk D := by
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cSymbolic => intro s l _ _ _ _; simp only [Value.substDecl, Value.ArityOk]
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ αs τs hargs h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ⟨ih₀ αs τs hargs h.1, ih₁ αs τs hargs h.2⟩
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf αs τs hargs h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ⟨ihp αs τs hargs h.1, ihc αs τs hargs h.2.1, ihf αs τs hargs h.2.2⟩
  case cResBorrow =>
      intro _ _ _ _ ihp ihf αs τs hargs h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ⟨ihp αs τs hargs h.1, ihf αs τs hargs h.2⟩
  case cLit => intro _ _ _ _ _; simp only [Value.substDecl, Value.ArityOk]
  case cVar =>
      intro a _ τs hargs _
      simp only [Value.substDecl, TypeDecl.tyArg]
      split
      · rename_i j _
        cases hj : τs[j]? with
        | none => simp only [Option.getD_none, Value.ArityOk]
        | some τ' =>
            simp only [Option.getD_some]
            exact hargs.mem (List.mem_of_getElem? hj)
      · trivial
  case cTuple =>
      intro vs ih αs τs hargs h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact Values.ArityOk.map (fun v hv => ih v hv αs τs hargs) h
  case cMutBorrow =>
      intro _ τ_p τ_c ihp ihc αs τs hargs h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ⟨ihp αs τs hargs h.1, ihc αs τs hargs h.2⟩
  case cShrBorrow | cMutLoan | cShrLoan =>
      intro _ τ ih αs τs hargs h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ih αs τs hargs h
  case cBox | cBot =>
      intro τ ih αs τs hargs h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      exact ih αs τs hargs h
  case cAdt =>
      intro T as vs ih αs τs hargs h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      obtain ⟨U_d, hd, hlen, hargs'⟩ := h
      exact ⟨U_d, hd, by simpa using hlen,
        Values.ArityOk.map (fun v hv => ih v hv αs τs hargs) hargs'⟩
  case cCons =>
      intro T n vs υs ihτ ihυ αs τs hargs h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      obtain ⟨U_d, hd, hlen, hargs', hfields⟩ := h
      exact ⟨U_d, hd, by simpa using hlen,
        Values.ArityOk.map (fun v hv => ihτ v hv αs τs hargs) hargs',
        Values.ArityOk.map (fun v hv => ihυ v hv αs τs hargs) hfields⟩
  case cFnPtr =>
      intro n C vs τ ihs ih αs τs hargs h
      simp only [Value.substDecl, Value.ArityOk] at h ⊢
      have hargs' : Values.ArityOk D (τs.map (Value.shiftLft 0)) :=
        Values.ArityOk.map (fun v _ hv => Value.ArityOk.shiftLft v 0 hv) hargs
      exact ⟨Values.ArityOk.map (fun v hv => ihs v hv _ _ hargs') h.1, ih _ _ hargs' h.2⟩

/-- Every declared field type of every constructor satisfies the arity
    invariant. -/
theorem DeclCtx.WellFormed.ctor_arityOk {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    (n : Nat) {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) :
    τ.ArityOk D := by
  have hmemC : U_d.ctor n ∈ U_d.constructors := by
    simp only [TypeDecl.ctor] at hτ ⊢
    cases hn : U_d.constructors[n]? with
    | none => rw [hn] at hτ; simp at hτ
    | some C => simpa using List.mem_of_getElem? hn
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hτ
  exact Value.WellFormed.arityOk ((hD.1 U U_d hd).2.1 (U_d.ctor n) hmemC k hk)

/-- Every declared field type of every constructor is well formed at the
    declaration's own binders. -/
theorem DeclCtx.WellFormed.ctor_wellFormed {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    (n : Nat) {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) :
    τ.WellFormed D U_d.boundTyVarCtx := by
  have hmemC : U_d.ctor n ∈ U_d.constructors := by
    simp only [TypeDecl.ctor] at hτ ⊢
    cases hn : U_d.constructors[n]? with
    | none => rw [hn] at hτ; simp at hτ
    | some C => simpa using List.mem_of_getElem? hn
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hτ
  exact (hD.1 U U_d hd).2.1 (U_d.ctor n) hmemC k hk

theorem DeclCtx.WellFormed.wellFormedCtors {D : DeclCtx} (h : D.WellFormed)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) :
    T_d.WellFormedCtors D :=
  (h.1 T T_d hd).2.1

/-- The instantiated field types of a constructor satisfy the arity
    invariant. -/
theorem TypeDecl.fieldTypes_arityOk {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} {n : Nat}
    {αs : List (Option LftVar)} {τs : List Value}
    (hd : D.HasTypeDecl U U_d)
    (hargs : Values.ArityOk D τs) :
    Values.ArityOk D (U_d.fieldTypes n αs τs) := by
  refine Values.ArityOk.of_forall (fun w hw => ?_)
  simp only [TypeDecl.fieldTypes] at hw
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hw
  exact Value.ArityOk.substDecl τ _ _ hargs (hD.ctor_arityOk hd n hτ)

/-- Compatible values agree on the ADT arity invariant.

It has to be stated as an *equivalence*: `Compat-Symm` is a primitive rule, so
any induction on `Compat` that concluded in one direction only would not go
through. Stating it as an `Iff` also supplies the missing hypothesis in the
`Compat-Trans` case, where nothing is known a priori about the middle value. -/
private theorem Compat.arityOk_iff {D : DeclCtx} (hD : D.WellFormed) {τ τ' : Value}
    (h : Compat D τ τ') : τ.ArityOk D ↔ τ'.ArityOk D := by
  induction h with
  | refl hv => subst hv; exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₀ ih₁ => exact ih₀.trans ih₁
  | literalValue hv₀ hv₁ =>
      subst hv₀; subst hv₁
      simp [Literal.Val.toType, Value.ArityOk]
  | symbolic hv _ ih =>
      subst hv
      simpa only [Value.ArityOk] using ih
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      exact ⟨fun h => ih₀.mp h.1, fun h => ⟨ih₀.mpr h, ih₁.mpr h⟩⟩
  | tuple hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.ArityOk]
      constructor
      · intro hk
        refine Values.ArityOk.of_forall (fun w hw => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ih i (by omega)).mp (hk.get i (by omega))
      · intro hk
        refine Values.ArityOk.of_forall (fun w hw => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ih i hi).mpr (hk.get i (by omega))
  | mutBorrow hv₀ hv₁ _ _ ihp ihc =>
      subst hv₀; subst hv₁
      simp only [Value.ArityOk]
      exact and_congr ihp ihc
  | shrBorrow hv₀ hv₁ _ ih => subst hv₀; subst hv₁; simpa only [Value.ArityOk] using ih
  | box hv₀ hv₁ _ ih => subst hv₀; subst hv₁; simpa only [Value.ArityOk] using ih
  | mutLoan hv₀ _ ih => subst hv₀; simpa only [Value.ArityOk] using ih
  | shrLoan hv₀ _ ih => subst hv₀; simpa only [Value.ArityOk] using ih
  | resLoan hv₀ hpc hcf hc ihpc ihcf ih =>
      subst hv₀
      constructor
      · exact fun hw => ih.mp hw.2.1
      · intro hw
        have hwc := ih.mpr hw
        exact ⟨ihpc.mpr hwc, hwc, ihcf.mp hwc⟩
  | resBorrow hv₀ _ ih =>
      subst hv₀
      simpa only [Value.ArityOk, and_comm] using ih
  | bot hv₀ _ ih => subst hv₀; simpa only [Value.ArityOk] using ih
  | adt hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨U_d, hd, harity, hargs⟩
        refine ⟨U_d, hd, by omega, Values.ArityOk.of_forall (fun w hw => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ih j (by omega)).mp (hargs.get j (by omega))
      · rintro ⟨U_d, hd, harity, hargs⟩
        refine ⟨U_d, hd, by omega, Values.ArityOk.of_forall (fun w hw => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ih j hj).mpr (hargs.get j (by omega))
  | consAdt hv₀ hv₁ hd hlenα hlenτ hargs hn hf hlenυ hfields ihargs ih =>
      subst hv₀; subst hv₁; subst hf
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨U_d', hd', harity, hargs, -⟩
        refine ⟨U_d', hd', by omega, Values.ArityOk.of_forall ?_⟩
        intro w hw
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihargs j (by omega)).mp (hargs.get j (by omega))
      · rintro ⟨U_d', hd', harity, hargs'⟩
        have heq := hd.unique hd'
        subst U_d'
        refine ⟨_, hd, by omega, Values.ArityOk.of_forall ?_,
          Values.ArityOk.of_forall ?_⟩
        · intro w hw
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
          exact (ihargs j hj).mpr (hargs'.get j (by omega))
        · intro w hw
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
          exact (ih k hk).mpr
            ((TypeDecl.fieldTypes_arityOk hD hd hargs').get k (by omega))
  | fnPtr hv₀ hv₁ _ _ hlen _ _ _ _ ihs ih =>
      subst hv₀; subst hv₁
      simp only [Value.openBody, Value.ArityOk.openLft_iff] at ihs ih
      simp only [Value.ArityOk]
      refine and_congr ?_ ih
      constructor
      · intro hk
        refine Values.ArityOk.of_forall (fun w hw => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihs i (by omega)).mp (hk.get i (by omega))
      · intro hk
        refine Values.ArityOk.of_forall (fun w hw => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihs i hi).mpr (hk.get i (by omega))

/-! ### Shifting declared types and compatibility

Declared field types are closed (`Value.ClosedIn []`), so shifting the bound
lifetimes of an instantiation only shifts the arguments
(`TypeDecl.fieldTypes_shiftLft`). Consequently compatibility and the recursive
part of well-formedness are closed under shifting. -/

/-- Shifting at a cutoff beyond the binders of a locally closed lifetime is the
    identity. -/
theorem LftVar.map_shift_of_LC {A : List Nat} {c : Nat} {a : Option LftVar}
    (h : LftVar.ClosedIn A a) (hc : A.length ≤ c) : a.map (LftVar.shift c) = a := by
  rcases a with _ | ⟨α⟩ | ⟨d, i⟩
  · rfl
  · rfl
  · have hd : d < A.length := by
      simp only [LftVar.ClosedIn] at h
      split at h
      · rename_i m hA
        exact (List.getElem?_eq_some_iff.mp hA).1
      · exact h.elim
    simp [LftVar.shift, show ¬ c ≤ d by omega]

/-- Shifting a locally closed lifetime keeps it locally closed under the
    enlarged binder list. -/
theorem LftVar.LC_map_shift {A : List Nat} {c m : Nat} {a : Option LftVar}
    (h : LftVar.ClosedIn A a) : LftVar.ClosedIn (A.insertIdx c m) (a.map (LftVar.shift c)) := by
  rcases a with _ | ⟨α⟩ | ⟨d, i⟩
  · trivial
  · trivial
  · by_cases hc : c ≤ d
    · simp only [Option.map_some, LftVar.shift, hc, if_true, LftVar.ClosedIn]
      rw [List.getElem?_insertIdx_of_gt (by omega), Nat.add_sub_cancel]
      exact h
    · simp only [Option.map_some, LftVar.shift, hc, if_false, LftVar.ClosedIn]
      rw [List.getElem?_insertIdx_of_lt (by omega)]
      exact h

/-- Shifting at a cutoff beyond the binders of a locally closed value is the
    identity. -/
theorem Value.shiftLft_of_LC (τ : Value) :
    ∀ (A : List Nat) (c : Nat), τ.ClosedIn A → A.length ≤ c → τ.shiftLft c = τ := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (A : List Nat) (c : Nat), τ.ClosedIn A → A.length ≤ c →
      τ.shiftLft c = τ)
    (motive_2 := fun τs => ∀ (A : List Nat) (c : Nat), Values.ClosedIn A τs → A.length ≤ c →
      τs.map (Value.shiftLft c) = τs)
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.shiftLft]
  case tuple =>
    intro τs ih A c h hc
    simp only [Value.ClosedIn] at h
    simp only [Value.shiftLft, ih A c h hc]
  case mutBorrow =>
    intro α p q ihp ihq A c h hc
    simp only [Value.ClosedIn] at h
    simp only [Value.shiftLft, ihp A c h.2.1 hc, ihq A c h.2.2 hc,
      LftVar.map_shift_of_LC h.1 hc]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A c h hc
    simp only [Value.ClosedIn] at h
    simp only [Value.shiftLft, ih A c h.2 hc, LftVar.map_shift_of_LC h.1 hc]
  case box | bot =>
    intros
    rename_i ih A c h hc
    simp only [Value.ClosedIn] at h
    simp only [Value.shiftLft, ih A c h hc]
  case resBorrow =>
    intro α p β f ihp ihf A c h hc
    simp only [Value.ClosedIn] at h
    simp only [Value.shiftLft, ihp A c h.2.1 hc, ihf A c h.2.2.2 hc,
      LftVar.map_shift_of_LC h.1 hc, LftVar.map_shift_of_LC h.2.2.1 hc]
  case resLoan =>
    intro α p q β f ihp ihq ihf A c h hc
    simp only [Value.ClosedIn] at h
    simp only [Value.shiftLft, ihp A c h.2.1 hc, ihq A c h.2.2.1 hc, ihf A c h.2.2.2.2 hc,
      LftVar.map_shift_of_LC h.1 hc, LftVar.map_shift_of_LC h.2.2.2.1 hc]
  case adt =>
    intro T αs τs ih A c h hc
    simp only [Value.ClosedIn] at h
    have hα : αs.map (·.map (LftVar.shift c)) = αs :=
      (List.map_congr_left (fun a ha => LftVar.map_shift_of_LC (h.1 a ha) hc)).trans
        (List.map_id' αs)
    simp only [Value.shiftLft, ih A c h.2 hc, hα]
  case cons =>
    intro T n τs υs ih ihυ A c h hc
    simp only [Value.ClosedIn] at h
    simp only [Value.shiftLft, ih A c h.1 hc, ihυ A c h.2 hc]
  case fnPtr =>
    intro n C τs τ ihs ih A c h hc
    simp only [Value.ClosedIn] at h
    have hc' : (n :: A).length ≤ c + 1 := by simpa using hc
    have hC : LftVarConstraint.shift (c + 1) C = C := by
      simp only [LftVarConstraint.shift]
      refine (List.map_congr_left (fun γ hγ => ?_)).trans (List.map_id' C)
      rw [LftVar.map_shift_of_LC (h.1 γ hγ).1 hc', LftVar.map_shift_of_LC (h.1 γ hγ).2 hc']
    simp only [Value.shiftLft, ihs (n :: A) (c + 1) h.2.1 hc', ih (n :: A) (c + 1) h.2.2 hc', hC]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A c h hc
    simp only [Value.ClosedIn] at h
    simp only [Value.shiftLft, ih₀ A c h.1 hc, ih₁ A c h.2 hc]
  case nil => intros; rfl
  case cons =>
    intro τ τs ih ihs A c h hc
    simp only [Values.ClosedIn] at h
    simp only [List.map_cons, ih A c h.1 hc, ihs A c h.2 hc]

/-- Shifting keeps a value locally closed under the enlarged binder list. -/
theorem Value.LC_shiftLft (τ : Value) :
    ∀ (A : List Nat) (c m : Nat), τ.ClosedIn A → (τ.shiftLft c).ClosedIn (A.insertIdx c m) := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (A : List Nat) (c m : Nat), τ.ClosedIn A →
      (τ.shiftLft c).ClosedIn (A.insertIdx c m))
    (motive_2 := fun τs => ∀ (A : List Nat) (c m : Nat), Values.ClosedIn A τs →
      Values.ClosedIn (A.insertIdx c m) (τs.map (Value.shiftLft c)))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Value.shiftLft, Value.ClosedIn]
  case tuple =>
    intro τs ih A c m h
    simp only [Value.ClosedIn] at h
    simp only [Value.shiftLft, Value.ClosedIn]
    exact ih A c m h
  case mutBorrow =>
    intro α p q ihp ihq A c m h
    simp only [Value.ClosedIn] at h
    simp only [Value.shiftLft, Value.ClosedIn]
    exact ⟨LftVar.LC_map_shift h.1, ihp A c m h.2.1, ihq A c m h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A c m h
    simp only [Value.ClosedIn] at h
    simp only [Value.shiftLft, Value.ClosedIn]
    exact ⟨LftVar.LC_map_shift h.1, ih A c m h.2⟩
  case box | bot =>
    intros
    rename_i ih A c m h
    simp only [Value.ClosedIn] at h
    simp only [Value.shiftLft, Value.ClosedIn]
    exact ih A c m h
  case resBorrow =>
    intro α p β f ihp ihf A c m h
    simp only [Value.ClosedIn] at h
    simp only [Value.shiftLft, Value.ClosedIn]
    exact ⟨LftVar.LC_map_shift h.1, ihp A c m h.2.1, LftVar.LC_map_shift h.2.2.1,
      ihf A c m h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A c m h
    simp only [Value.ClosedIn] at h
    simp only [Value.shiftLft, Value.ClosedIn]
    exact ⟨LftVar.LC_map_shift h.1, ihp A c m h.2.1, ihq A c m h.2.2.1,
      LftVar.LC_map_shift h.2.2.2.1, ihf A c m h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih A c m h
    simp only [Value.ClosedIn] at h
    simp only [Value.shiftLft, Value.ClosedIn, List.mem_map]
    refine ⟨?_, ih A c m h.2⟩
    rintro _ ⟨a, ha, rfl⟩
    exact LftVar.LC_map_shift (h.1 a ha)
  case cons =>
    intro T n τs υs ih ihυ A c m h
    simp only [Value.ClosedIn] at h
    simp only [Value.shiftLft, Value.ClosedIn]
    exact ⟨ih A c m h.1, ihυ A c m h.2⟩
  case fnPtr =>
    intro n C τs τ ihs ih A c m h
    simp only [Value.ClosedIn] at h
    simp only [Value.shiftLft, Value.ClosedIn, LftVarConstraint.shift, List.mem_map]
    refine ⟨?_, ihs (n :: A) (c + 1) m h.2.1, ih (n :: A) (c + 1) m h.2.2⟩
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨LftVar.LC_map_shift (A := n :: A) (h.1 γ hγ).1,
      LftVar.LC_map_shift (A := n :: A) (h.1 γ hγ).2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A c m h
    simp only [Value.ClosedIn] at h
    simp only [Value.shiftLft, Value.ClosedIn]
    exact ⟨ih₀ A c m h.1, ih₁ A c m h.2⟩
  case nil => intros; trivial
  case cons =>
    intro τ τs ih ihs A c m h
    simp only [Values.ClosedIn] at h
    simp only [List.map_cons, Values.ClosedIn]
    exact ⟨ih A c m h.1, ihs A c m h.2⟩

/-- Shifting the arguments of an instantiation shifts the instantiated field
    types: declared field types are closed. -/
theorem TypeDecl.fieldTypes_shiftLft {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) (n c : Nat)
    (αs : List (Option LftVar)) (τs : List Value) :
    (U_d.fieldTypes n αs τs).map (Value.shiftLft c) =
      U_d.fieldTypes n (αs.map (·.map (LftVar.shift c))) (τs.map (Value.shiftLft c)) := by
  simp only [TypeDecl.fieldTypes, List.map_map]
  refine List.map_congr_left (fun τ hτ => ?_)
  rw [Function.comp_apply, Value.substDecl_shiftLft,
    Value.shiftLft_of_LC τ [] c (hD.ctor_wellFormed hd n hτ).closed (Nat.zero_le c)]

/-- Compatibility is closed under shifting. -/
theorem Compat.shiftLft {D : DeclCtx} (hD : D.WellFormed) {τ τ' : Value}
    (h : Compat D τ τ') (c : Nat) : Compat D (τ.shiftLft c) (τ'.shiftLft c) := by
  induction h generalizing c with
  | refl hv => subst hv; exact .refl rfl
  | symm _ ih => exact .symm (ih c)
  | trans _ _ ih₀ ih₁ => exact .trans (ih₀ c) (ih₁ c)
  | literalValue hv₀ hv₁ =>
      subst hv₀; subst hv₁
      simp only [Value.shiftLft, Literal.Val.toType]
      exact .literalValue rfl rfl
  | symbolic hv _ ih =>
      subst hv
      simp only [Value.shiftLft]
      exact .symbolic rfl (by simpa only [Value.shiftLft] using ih c)
  | ifThenElse hv _ _ ih₀ ih₁ =>
      subst hv
      simp only [Value.shiftLft]
      exact .ifThenElse rfl (ih₀ c) (ih₁ c)
  | tuple hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.shiftLft]
      exact .tuple rfl rfl (by simpa using hlen)
        (fun i hi => by
          simp only [List.getElem_map]
          exact ih i (by simpa using hi) c)
  | mutBorrow hv₀ hv₁ _ _ ihp ihc =>
      subst hv₀; subst hv₁
      simp only [Value.shiftLft]
      exact .mutBorrow rfl rfl (ihp c) (ihc c)
  | shrBorrow hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.shiftLft]
      exact .shrBorrow rfl rfl (ih c)
  | box hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.shiftLft]
      exact .box rfl rfl (ih c)
  | mutLoan hv₀ _ ih =>
      subst hv₀
      simp only [Value.shiftLft]
      exact .mutLoan rfl (ih c)
  | shrLoan hv₀ _ ih =>
      subst hv₀
      simp only [Value.shiftLft]
      exact .shrLoan rfl (ih c)
  | resLoan hv₀ _ _ _ ihpc ihcf ih =>
      subst hv₀
      simp only [Value.shiftLft]
      exact .resLoan rfl (ihpc c) (ihcf c) (ih c)
  | resBorrow hv₀ _ ih =>
      subst hv₀
      simp only [Value.shiftLft]
      exact .resBorrow rfl (by simpa only [Value.shiftLft] using ih c)
  | bot hv₀ _ ih =>
      subst hv₀
      simp only [Value.shiftLft]
      exact .bot rfl (ih c)
  | adt hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.shiftLft]
      exact .adt rfl rfl (by simpa using hlenα) (by simpa using hlen)
        (fun j hj => by
          simp only [List.getElem_map]
          exact ih j (by simpa using hj) c)
  | @consAdt _ _ T U_d n as' ts ts' υs τf
      hv₀ hv₁ hd hlenα hlenArgs _ hn hf hlenυ _ ihargs ih =>
      subst hv₀; subst hv₁; subst hf
      simp only [Value.shiftLft]
      refine .consAdt (τf := (U_d.fieldTypes n as' ts').map (Value.shiftLft c)) rfl rfl hd
        (by simpa using hlenα) (by simpa using hlenArgs) ?_ hn ?_ ?_ ?_
      · intro j hj
        simp only [List.getElem_map]
        exact ihargs j (by simpa using hj) c
      · exact (TypeDecl.fieldTypes_shiftLft hD hd n c as' ts').symm
      · simpa using hlenυ
      · intro k hk
        simp only [List.getElem_map]
        exact ih k (by simpa using hk) c
  | fnPtr hv₀ hv₁ hγ hγ' hlen hC hC' _ _ ihs ih =>
      subst hv₀; subst hv₁
      simp only [Value.shiftLft]
      have hop : ∀ (a : List (Option Lifetime)) (v : Value),
          (v.shiftLft (c + 1)).openBody a = (v.openBody a).shiftLft (c + 1) :=
        fun a v => Value.openLft_shiftLft_succ a v (Nat.zero_le c)
      have hopC : ∀ (a : List (Option Lifetime)) (C : List LftVarConstraint),
          LftVarConstraint.openBody a (LftVarConstraint.shift (c + 1) C) =
            LftVarConstraint.shift (c + 1) (LftVarConstraint.openBody a C) :=
        fun a C => LftVarConstraint.openLft_shift_succ (Nat.zero_le c) a C
      refine .fnPtr rfl rfl hγ hγ' (by simpa using hlen) ?_ ?_ ?_ ?_
      · rw [hopC, LftVarConstraint.shift_eq_self_of_closed hC]; exact hC
      · rw [hopC, LftVarConstraint.shift_eq_self_of_closed hC']; exact hC'
      · intro k hk
        simp only [List.getElem_map, hop]
        exact ihs k (by simpa using hk) (c + 1)
      · simp only [hop]
        exact ih (c + 1)

/-- The recursive part of well-formedness is closed under shifting. -/
theorem Value.WellFormedL.shiftLft {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    ∀ τ : Value, ∀ c, τ.WellFormedL D Δ → (τ.shiftLft c).WellFormedL D Δ := by
  refine Value.induct_open ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cLit | cVar | cSymbolic => intros; simpa only [Value.shiftLft]
  case cTuple =>
      intro vs ih c h
      rw [Value.WellFormedL.tuple_iff] at h
      simp only [Value.shiftLft, Value.WellFormedL.tuple_iff, List.mem_map]
      rintro _ ⟨v, hv, rfl⟩
      exact ih v hv c (h v hv)
  case cMutBorrow =>
      intro _ τ_p τ_c ihp ihc c h
      rw [Value.WellFormedL.mutBorrow_iff] at h
      simp only [Value.shiftLft, Value.WellFormedL.mutBorrow_iff]
      exact ⟨Compat.shiftLft hD h.1 c, ihp c h.2.1, ihc c h.2.2⟩
  case cShrBorrow =>
      intro _ τ ih c h
      rw [Value.WellFormedL.shrBorrow_iff] at h
      simpa only [Value.shiftLft, Value.WellFormedL.shrBorrow_iff] using ih c h
  case cMutLoan =>
      intro _ τ ih c h
      rw [Value.WellFormedL.mutLoan_iff] at h
      simpa only [Value.shiftLft, Value.WellFormedL.mutLoan_iff] using ih c h
  case cShrLoan =>
      intro _ τ ih c h
      rw [Value.WellFormedL.shrLoan_iff] at h
      simpa only [Value.shiftLft, Value.WellFormedL.shrLoan_iff] using ih c h
  case cBox =>
      intro τ ih c h
      rw [Value.WellFormedL.box_iff] at h
      simpa only [Value.shiftLft, Value.WellFormedL.box_iff] using ih c h
  case cBot =>
      intro τ ih c h
      rw [Value.WellFormedL.bot_iff] at h
      simpa only [Value.shiftLft, Value.WellFormedL.bot_iff] using ih c h
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf c h
      rw [Value.WellFormedL.resLoan_iff] at h
      simp only [Value.shiftLft, Value.WellFormedL.resLoan_iff]
      exact ⟨Compat.shiftLft hD h.1 c, Compat.shiftLft hD h.2.1 c,
        ihp c h.2.2.1, ihc c h.2.2.2.1, ihf c h.2.2.2.2⟩
  case cResBorrow =>
      intro _ _ _ _ ihp ihf c h
      rw [Value.WellFormedL.resBorrow_iff] at h
      simp only [Value.shiftLft, Value.WellFormedL.resBorrow_iff]
      exact ⟨Compat.shiftLft hD h.1 c, ihp c h.2.1, ihf c h.2.2⟩
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ c h
      rw [Value.WellFormedL.ifThenElse_iff] at h
      simp only [Value.shiftLft, Value.WellFormedL.ifThenElse_iff]
      exact ⟨Compat.shiftLft hD h.1 c, ih₀ c h.2.1, ih₁ c h.2.2⟩
  case cFnPtr =>
      intro n C τs τ _ _ ihop c h
      obtain ⟨βs, hβ, hC, hτs, hτ⟩ := Value.WellFormedL.fnPtr_iff.mp h
      have hop : ∀ v : Value, (v.shiftLft (c + 1)).openBody (βs.map some) =
          (v.openBody (βs.map some)).shiftLft (c + 1) :=
        fun v => Value.openLft_shiftLft_succ _ v (Nat.zero_le c)
      simp only [Value.shiftLft, Value.WellFormedL.fnPtr_iff, List.forall_mem_map]
      refine ⟨βs, hβ, ?_, fun v hv => ?_, ?_⟩
      · rw [LftVarConstraint.openBody, LftVarConstraint.openLft_shift_succ (Nat.zero_le c),
          ← LftVarConstraint.openBody, LftVarConstraint.shift_eq_self_of_closed hC]
        exact hC
      · rw [hop]; exact (ihop 0 (βs.map some)).1 v hv (c + 1) (hτs v hv)
      · rw [hop]; exact (ihop 0 (βs.map some)).2 (c + 1) hτ
  case cAdt =>
      intro T as vs ih c h
      rw [Value.WellFormedL.adt_iff] at h
      obtain ⟨⟨U_d, hd, hlenα, hlenτ⟩, hwf⟩ := h
      simp only [Value.shiftLft, Value.WellFormedL.adt_iff, List.mem_map]
      refine ⟨⟨U_d, hd, by simpa using hlenα, by simpa using hlenτ⟩, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact ih v hv c (hwf v hv)
  case cCons =>
      intro T n vs υs ihτ ihυ c h
      rw [Value.WellFormedL.cons_iff] at h
      obtain ⟨hargsWf, ⟨U_d, hd, hlenτ, hn, hlen, hfields⟩, hυ⟩ := h
      have hmap : U_d.fieldTypes n (List.replicate U_d.lifetimes.length none)
            (vs.map (Value.shiftLft c)) =
          (U_d.fieldTypes n (List.replicate U_d.lifetimes.length none) vs).map
            (Value.shiftLft c) := by
        rw [TypeDecl.fieldTypes_shiftLft hD hd]
        simp
      simp only [Value.shiftLft, Value.WellFormedL.cons_iff, List.mem_map]
      refine ⟨?_, ⟨U_d, hd, by simpa using hlenτ, hn, ?_, ?_⟩, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact ihτ v hv c (hargsWf v hv)
      · rw [hmap]; simpa using hlen
      · simp only [hmap, List.getElem_map, List.length_map]
        intro k hk hk'
        exact Compat.shiftLft hD (hfields k hk (by simpa using hk')) c
      · rintro _ ⟨v, hv, rfl⟩
        exact ihυ v hv c (hυ v hv)

/-- Compatibility is preserved by instantiating a declaration's binders.

`Compat-Cons-Adt` compares the fields against the *declared* field types, so the
instantiation has to be pushed through `TypeDecl.fieldTypes`; that is
`TypeDecl.fieldTypes_substDecl`, whence the declaration-context well-formedness
hypothesis. -/
theorem Compat.substDecl {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl}
    {αs : List (Option LftVar)} {τs : List Value}
    {τ τ' : Value} (h : Compat D τ τ') (ha : τ.ArityOk D) :
    Compat D (τ.substDecl T_d αs τs) (τ'.substDecl T_d αs τs) := by
  revert ha
  induction h generalizing αs τs with
  | refl hv => subst hv; intro _; exact .refl rfl
  | literalValue hv₀ hv₁ =>
      subst hv₀; subst hv₁
      intro ha
      simp only [Value.substDecl, Literal.Val.toType]
      exact .literalValue rfl rfl
  | symbolic hv h ih =>
      subst hv
      intro ha
      simp only [Value.substDecl]
      exact .symbolic rfl (by simpa only [Value.substDecl] using ih ha)
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      intro ha
      simp only [Value.substDecl]
      exact .ifThenElse rfl (ih₀ ha.1) (ih₁ ha.2)
  | symm hsym ih => intro ha; exact .symm (ih ((Compat.arityOk_iff hD hsym).mpr ha))
  | trans h₀ h₁ ih₀ ih₁ =>
      intro ha
      exact .trans (ih₀ ha) (ih₁ ((Compat.arityOk_iff hD h₀).mp ha))
  | tuple hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substDecl]
      exact .tuple rfl rfl (by simpa using hlen)
        (fun i hi => by
          simp only [List.getElem_map]
          exact ih i (by simpa using hi) (ha.get i (by simpa using hi)))
  | mutBorrow hv₀ hv₁ _ _ ihp ihc =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substDecl]
      exact .mutBorrow rfl rfl (ihp ha.1) (ihc ha.2)
  | shrBorrow hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substDecl]
      exact .shrBorrow rfl rfl (ih ha)
  | box hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substDecl]
      exact .box rfl rfl (ih ha)
  | mutLoan hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [Value.substDecl]
      exact .mutLoan rfl (ih ha)
  | shrLoan hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [Value.substDecl]
      exact .shrLoan rfl (ih ha)
  | resLoan hv₀ _ _ _ ihpc ihcf ih =>
      subst hv₀
      intro ha
      simp only [Value.substDecl]
      exact .resLoan rfl (ihpc ha.1) (ihcf ha.2.1) (ih ha.2.1)
  | resBorrow hv₀ _ ih =>
      subst hv₀
      intro ha
      simp only [Value.substDecl]
      exact .resBorrow rfl (by
        simpa only [Value.substDecl] using ih ⟨ha.2, ha.1⟩)
  | bot hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [Value.substDecl]
      exact .bot rfl (ih ha)
  | adt hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substDecl]
      obtain ⟨_, _, _, hargs⟩ := ha
      exact .adt rfl rfl (by simpa using hlenα) (by simpa using hlen)
        (fun j hj => by
          simp only [List.getElem_map]
          exact ih j (by simpa using hj) (hargs.get j (by simpa using hj)))
  | @consAdt _ _ T U_d n as' ts ts' υs τf
      hv₀ hv₁ hd hlenα hlenArgs hargs hn hf hlenυ _ ihargs ih =>
      subst hv₀; subst hv₁; subst hf
      intro ha
      simp only [Value.substDecl]
      obtain ⟨U_d', hd', hlenSource, hargsSource, hfieldsSource⟩ := ha
      have heq := hd.unique hd'
      subst U_d'
      have hlenτ : U_d.typeVars.length ≤ ts'.length := by omega
      refine .consAdt (τf := (U_d.fieldTypes n as' ts').map
          (Value.substDecl T_d αs τs)) rfl rfl hd
        (by simpa using hlenα) (by simpa using hlenArgs) ?_ hn ?_ ?_ ?_
      · intro j hj
        simp only [List.getElem_map]
        exact ihargs j (by simpa using hj) (hargsSource.get j (by simpa using hj))
      · exact (TypeDecl.fieldTypes_substDecl hD (T_d := T_d) (αs := αs)
          (τs := τs) (βs := as') hd hlenτ).symm
      · simpa using hlenυ
      · intro k hk
        simp only [List.getElem_map]
        exact ih k (by simpa using hk) (hfieldsSource.get k (by simpa using hk))
  | fnPtr hv₀ hv₁ hlen _ _ ihs ih =>
    -- TODO(rule): `Compat-FnPtr` opens each pointer with arbitrary lifetimes
    -- `γ⃗`, which may clash with the lifetimes bound by `T_d`, so instantiating
    -- the opened premises does not commute with opening. Re-choosing fresh
    -- opening lifetimes needs a renaming lemma for `Compat` derivations at
    -- clashing openings (which fails for constraints that are not closed,
    -- because of the closedness premises of `Compat-FnPtr`); and the
    -- instantiated constraints are only closed for closed lifetime arguments,
    -- which the hypotheses do not provide.
    sorry




/-! ### Well-formedness survives instantiation

Instantiating a declaration's binders inside a *declared* type yields a type
that is well formed in the ambient context. The type-variable case is exactly
why `Value.WellFormed` carries a type-variable context: a declared type may
mention the declaration's own type variables, and instantiation replaces each of
them by one of the supplied arguments, whose well-formedness is a hypothesis. -/

/-- A lifetime-argument lookup is empty or one of the supplied arguments. -/
theorem TypeDecl.lftArg_eq_none_or_mem {L : Type} {T_d : TypeDecl}
    {αs : List (Option L)} {α : Lifetime} :
    T_d.lftArg αs α = none ∨ T_d.lftArg αs α ∈ αs := by
  unfold TypeDecl.lftArg
  split
  · rename_i i _
    cases h : αs[i]? with
    | none => left; rfl
    | some a => right; simpa using List.mem_of_getElem? h
  · left; rfl

private theorem TypeDecl.LC_substLftVar {T_d : TypeDecl} {A : List Nat}
    {αs : List (Option LftVar)} {a : Option LftVar}
    (ha : LftVar.ClosedIn A a) (hαs : ∀ α ∈ αs, LftVar.ClosedIn A α) :
    LftVar.ClosedIn A (T_d.substLftVar αs a) := by
  rcases a with _ | ⟨α⟩ | b
  · trivial
  · simp only [TypeDecl.substLftVar]
    rcases TypeDecl.lftArg_eq_none_or_mem (T_d := T_d) (αs := αs) (α := α) with h | h
    · rw [h]; trivial
    · exact hαs _ h
  · exact ha

/-- Instantiation keeps a value locally closed, provided the arguments are. -/
theorem Value.LC_substDecl {T_d : TypeDecl} (τ : Value) :
    ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Value),
      τ.ClosedIn A → (∀ α ∈ αs, LftVar.ClosedIn A α) → Values.ClosedIn A τs →
        (τ.substDecl T_d αs τs).ClosedIn A := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Value),
      τ.ClosedIn A → (∀ α ∈ αs, LftVar.ClosedIn A α) → Values.ClosedIn A τs →
        (τ.substDecl T_d αs τs).ClosedIn A)
    (motive_2 := fun vs => ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Value),
      Values.ClosedIn A vs → (∀ α ∈ αs, LftVar.ClosedIn A α) → Values.ClosedIn A τs →
        Values.ClosedIn A (vs.map (Value.substDecl T_d αs τs)))
    (t := τ)
  case lit | symbolic => intros; simp only [Value.substDecl, Value.ClosedIn]
  case var =>
    intro a A αs τs _ _ hτs
    simp only [Value.substDecl, TypeDecl.tyArg]
    split
    · rename_i j _
      cases hj : τs[j]? with
      | none => simp only [Option.getD_none, Value.ClosedIn]
      | some τ' =>
          simpa only [Option.getD_some] using
            Values.LC_iff.mp hτs τ' (List.mem_of_getElem? hj)
    · trivial
  case tuple =>
    intro vs ih A αs τs h hα hτ
    simp only [Value.ClosedIn] at h
    simp only [Value.substDecl, Value.ClosedIn]
    exact ih A αs τs h hα hτ
  case mutBorrow =>
    intro α p q ihp ihq A αs τs h hα hτ
    simp only [Value.ClosedIn] at h
    simp only [Value.substDecl, Value.ClosedIn]
    exact ⟨TypeDecl.LC_substLftVar h.1 hα, ihp A αs τs h.2.1 hα hτ, ihq A αs τs h.2.2 hα hτ⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A αs τs h hα hτ
    simp only [Value.ClosedIn] at h
    simp only [Value.substDecl, Value.ClosedIn]
    exact ⟨TypeDecl.LC_substLftVar h.1 hα, ih A αs τs h.2 hα hτ⟩
  case box | bot =>
    intros
    rename_i ih A αs τs h hα hτ
    simp only [Value.ClosedIn] at h
    simp only [Value.substDecl, Value.ClosedIn]
    exact ih A αs τs h hα hτ
  case resBorrow =>
    intro α p β f ihp ihf A αs τs h hα hτ
    simp only [Value.ClosedIn] at h
    simp only [Value.substDecl, Value.ClosedIn]
    exact ⟨TypeDecl.LC_substLftVar h.1 hα, ihp A αs τs h.2.1 hα hτ,
      TypeDecl.LC_substLftVar h.2.2.1 hα, ihf A αs τs h.2.2.2 hα hτ⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A αs τs h hα hτ
    simp only [Value.ClosedIn] at h
    simp only [Value.substDecl, Value.ClosedIn]
    exact ⟨TypeDecl.LC_substLftVar h.1 hα, ihp A αs τs h.2.1 hα hτ,
      ihq A αs τs h.2.2.1 hα hτ, TypeDecl.LC_substLftVar h.2.2.2.1 hα,
      ihf A αs τs h.2.2.2.2 hα hτ⟩
  case adt =>
    intro T βs vs ih A αs τs h hα hτ
    simp only [Value.ClosedIn] at h
    simp only [Value.substDecl, Value.ClosedIn, List.mem_map]
    refine ⟨?_, ih A αs τs h.2 hα hτ⟩
    rintro _ ⟨b, hb, rfl⟩
    exact TypeDecl.LC_substLftVar (h.1 b hb) hα
  case cons =>
    intro T n vs υs ih ihυ A αs τs h hα hτ
    simp only [Value.ClosedIn] at h
    simp only [Value.substDecl, Value.ClosedIn]
    exact ⟨ih A αs τs h.1 hα hτ, ihυ A αs τs h.2 hα hτ⟩
  case fnPtr =>
    intro n C vs τ ihs ih A αs τs h hα hτ
    simp only [Value.ClosedIn] at h
    have hα' : ∀ α ∈ αs.map (·.map (LftVar.shift 0)), LftVar.ClosedIn (n :: A) α := by
      simp only [List.mem_map]
      rintro _ ⟨a, ha, rfl⟩
      exact LftVar.LC_map_shift (c := 0) (m := n) (hα a ha)
    have hτ' : Values.ClosedIn (n :: A) (τs.map (Value.shiftLft 0)) := by
      rw [Values.LC_iff] at hτ ⊢
      simp only [List.mem_map]
      rintro _ ⟨v, hv, rfl⟩
      exact Value.LC_shiftLft v A 0 n (hτ v hv)
    simp only [Value.substDecl, Value.ClosedIn, TypeDecl.substConstraints, List.mem_map]
    refine ⟨?_, ihs (n :: A) _ _ h.2.1 hα' hτ', ih (n :: A) _ _ h.2.2 hα' hτ'⟩
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨TypeDecl.LC_substLftVar (h.1 γ hγ).1 hα', TypeDecl.LC_substLftVar (h.1 γ hγ).2 hα'⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A αs τs h hα hτ
    simp only [Value.ClosedIn] at h
    simp only [Value.substDecl, Value.ClosedIn]
    exact ⟨ih₀ A αs τs h.1 hα hτ, ih₁ A αs τs h.2 hα hτ⟩
  case nil => intros; trivial
  case cons =>
    intro v vs ih ihs A αs τs h hα hτ
    simp only [Values.ClosedIn] at h
    simp only [List.map_cons, Values.ClosedIn]
    exact ⟨ih A αs τs h.1 hα hτ, ihs A αs τs h.2 hα hτ⟩

/-- The recursive part of well-formedness is preserved by instantiating a
    declaration's binders. -/
theorem Value.WellFormedL.substDecl {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {Δ : TyVarCtx} :
    ∀ τ : Value, ∀ (αs : List (Option LftVar)) (τs : List Value),
      T_d.typeVars.length = τs.length → (∀ v ∈ τs, v.WellFormedL D Δ) →
      τ.WellFormedL D T_d.boundTyVarCtx → τ.ArityOk D →
        (τ.substDecl T_d αs τs).WellFormedL D Δ := by
  suffices h : ∀ τ : Value, ∀ (T_d : TypeDecl) (αs : List (Option LftVar)) (τs : List Value),
      T_d.typeVars.length = τs.length → (∀ v ∈ τs, v.WellFormedL D Δ) →
      τ.WellFormedL D T_d.boundTyVarCtx → τ.ArityOk D →
        (τ.substDecl T_d αs τs).WellFormedL D Δ from fun τ => h τ T_d
  refine Value.induct_open ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cLit => intros; simp only [Value.substDecl, Value.WellFormedL.lit_iff]
  case cSymbolic => intros; simp only [Value.substDecl, Value.WellFormedL.symbolic_iff]
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ T_d αs τs hlen hargs h ha
      rw [Value.WellFormedL.ifThenElse_iff] at h
      simp only [Value.substDecl, Value.WellFormedL.ifThenElse_iff]
      exact ⟨Compat.substDecl hD h.1 ha.1, ih₀ T_d αs τs hlen hargs h.2.1 ha.1,
        ih₁ T_d αs τs hlen hargs h.2.2 ha.2⟩
  case cVar =>
      intro a T_d αs τs hlen hargs hv _
      -- A *declared* type is well formed at the declaration's own binders, so
      -- `a` is one of them and the lookup succeeds; instantiation then replaces
      -- it by one of the arguments, whose well-formedness is `hargs`.
      rw [Value.WellFormedL.var_iff] at hv
      simp only [TypeDecl.boundTyVarCtx, Set.mem_ofPred_eq,
        TypeDecl.boundTypeVars, List.mem_toFinset, List.mem_map] at hv
      obtain ⟨b, hb, rfl⟩ := hv
      simp only [Value.substDecl, TypeDecl.tyArg]
      cases hidx : T_d.typeVars.findIdx? (fun c => c.name = b.name) with
      | none =>
          exact absurd (List.findIdx?_eq_none_iff.mp hidx b hb) (by simp)
      | some j =>
          have hj : j < τs.length := by
            obtain ⟨hlt, -, -⟩ := List.findIdx?_eq_some_iff_getElem.mp hidx
            omega
          simp only [List.getElem?_eq_getElem hj, Option.getD_some]
          exact hargs τs[j] (List.getElem_mem hj)
  case cTuple =>
      intro vs ih T_d αs τs hlen hargs h ha
      rw [Value.WellFormedL.tuple_iff] at h
      simp only [Value.substDecl, Value.WellFormedL.tuple_iff, List.mem_map]
      rintro _ ⟨v, hv, rfl⟩
      exact ih v hv T_d αs τs hlen hargs (h v hv) (ha.mem hv)
  case cFnPtr =>
      -- TODO(rule): instantiating the constraints of a function pointer keeps them
      -- closed once opened only for closed lifetime arguments, which
      -- `Value.WellFormedL` does not record (see `Compat.substDecl`); and the
      -- induction hypothesis is needed at an opening avoiding the binders of
      -- `T_d` (`Value.substDecl_openLft_extend`), which requires the
      -- invariance of `WellFormedL` under the choice of opening lifetimes
      -- (`Value.WellFormedL.openLft_congr`), proven later from this lemma.
      sorry
  case cMutBorrow =>
      intro _ τ_p τ_c ihp ihc T_d αs τs hlen hargs h ha
      rw [Value.WellFormedL.mutBorrow_iff] at h
      simp only [Value.substDecl, Value.WellFormedL.mutBorrow_iff]
      exact ⟨Compat.substDecl hD h.1 ha.1, ihp T_d αs τs hlen hargs h.2.1 ha.1,
        ihc T_d αs τs hlen hargs h.2.2 ha.2⟩
  case cShrBorrow =>
      intro _ _ ih T_d αs τs hlen hargs h ha
      rw [Value.WellFormedL.shrBorrow_iff] at h
      simpa only [Value.substDecl, Value.WellFormedL.shrBorrow_iff] using
        ih T_d αs τs hlen hargs h ha
  case cMutLoan =>
      intro _ _ ih T_d αs τs hlen hargs h ha
      rw [Value.WellFormedL.mutLoan_iff] at h
      simpa only [Value.substDecl, Value.WellFormedL.mutLoan_iff] using
        ih T_d αs τs hlen hargs h ha
  case cShrLoan =>
      intro _ _ ih T_d αs τs hlen hargs h ha
      rw [Value.WellFormedL.shrLoan_iff] at h
      simpa only [Value.substDecl, Value.WellFormedL.shrLoan_iff] using
        ih T_d αs τs hlen hargs h ha
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf T_d αs τs hlen hargs h ha
      rw [Value.WellFormedL.resLoan_iff] at h
      simp only [Value.substDecl, Value.WellFormedL.resLoan_iff]
      exact ⟨Compat.substDecl hD h.1 ha.1, Compat.substDecl hD h.2.1 ha.1,
        ihp T_d αs τs hlen hargs h.2.2.1 ha.1, ihc T_d αs τs hlen hargs h.2.2.2.1 ha.2.1,
        ihf T_d αs τs hlen hargs h.2.2.2.2 ha.2.2⟩
  case cResBorrow =>
      intro _ _ _ _ ihp ihf T_d αs τs hlen hargs h ha
      rw [Value.WellFormedL.resBorrow_iff] at h
      simp only [Value.substDecl, Value.WellFormedL.resBorrow_iff]
      exact ⟨Compat.substDecl hD h.1 ha.1, ihp T_d αs τs hlen hargs h.2.1 ha.1,
        ihf T_d αs τs hlen hargs h.2.2 ha.2⟩
  case cBox =>
      intro _ ih T_d αs τs hlen hargs h ha
      rw [Value.WellFormedL.box_iff] at h
      simpa only [Value.substDecl, Value.WellFormedL.box_iff] using
        ih T_d αs τs hlen hargs h ha
  case cBot =>
      intro _ ih T_d αs τs hlen hargs h ha
      rw [Value.WellFormedL.bot_iff] at h
      simpa only [Value.substDecl, Value.WellFormedL.bot_iff] using
        ih T_d αs τs hlen hargs h ha
  case cAdt =>
      intro T as vs ih T_d αs τs hlen hargs h ha
      rw [Value.WellFormedL.adt_iff] at h
      simp only [Value.substDecl, Value.WellFormedL.adt_iff, List.mem_map]
      obtain ⟨⟨U_d, hd, hlenα, hlenτ⟩, hwf⟩ := h
      obtain ⟨U_d', hd', _, hargs'⟩ := ha
      have heq := hd.unique hd'
      subst U_d'
      refine ⟨⟨U_d, hd, by simpa using hlenα, by simpa using hlenτ⟩, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact ih v hv T_d αs τs hlen hargs (hwf v hv) (hargs'.mem hv)
  case cCons =>
      intro T n vs υs ihτ ihυ T_d αs τs hlen hargs h ha
      rw [Value.WellFormedL.cons_iff] at h
      obtain ⟨hargsWf, ⟨U_d, hd, hlenτ', hn, hlenF, hfields⟩, hυ⟩ := h
      obtain ⟨U_d', hd', _, hargsArity, hfieldsArity⟩ := ha
      have heq := hd.unique hd'
      subst U_d'
      have hlenτ : U_d.typeVars.length ≤ vs.length := le_of_eq hlenτ'
      have hmap : (U_d.fieldTypes n (List.replicate U_d.lifetimes.length none) vs).map
            (Value.substDecl T_d αs τs)
          = U_d.fieldTypes n
              (List.replicate U_d.lifetimes.length none)
              (vs.map (Value.substDecl T_d αs τs)) := by
        simpa [TypeDecl.substLftVar] using (TypeDecl.fieldTypes_substDecl hD (T_d := T_d)
          (αs := αs) (τs := τs) (βs := List.replicate U_d.lifetimes.length none) hd hlenτ)
      simp only [Value.substDecl, Value.WellFormedL.cons_iff, List.mem_map]
      refine ⟨?_, ⟨U_d, hd, by simpa using hlenτ', hn, ?_, ?_⟩, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact ihτ v hv T_d αs τs hlen hargs (hargsWf v hv) (hargsArity.mem hv)
      · rw [← hmap]; simpa using hlenF
      · -- rewrite the goal wholesale rather than under the index, so that the
        -- index bounds stay type-correct
        simp only [← hmap, List.getElem_map, List.length_map]
        intro k hk hk'
        exact Compat.substDecl hD (hfields k hk (by simpa using hk'))
          ((TypeDecl.fieldTypes_arityOk hD hd hargsArity).get k hk)
      · rintro _ ⟨υ, hυ', rfl⟩
        exact ihυ υ hυ' T_d αs τs hlen hargs (hυ υ hυ') (hfieldsArity.mem hυ')

/-- Well-formedness is preserved by instantiating a declaration's binders with
    arguments that are not bound lifetimes. -/
theorem Value.WellFormed.substDecl {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option LftVar)} {τs : List Value}
    (hαs : ∀ α ∈ αs, LftVar.ClosedIn [] α)
    (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ τ ∈ τs, τ.WellFormed D Δ) {τ : Value}
    (h : τ.WellFormed D T_d.boundTyVarCtx) (ha : τ.ArityOk D) :
    (τ.substDecl T_d αs τs).WellFormed D Δ :=
  (Value.WellFormedL.substDecl hD τ αs τs hlen (fun v hv => (hargs v hv).toL) h.toL ha).toWF
    (Value.LC_substDecl τ [] αs τs h.closed hαs
      (Values.LC_iff.mpr (fun v hv => (hargs v hv).closed)))

/-- **The instantiated field types of a constructor are well formed.**

This is what lets a proof descend through `Subtype-Cons-Adt` and
`Subtype-Adt-Struct`, whose field premises compare a value against the *declared*
field types instantiated at the ADT's arguments. -/
theorem TypeDecl.fieldTypes_wellFormed {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option LftVar)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Value.adt T αs τs).WellFormed D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      (T_d.fieldTypes n αs τs)[k].WellFormed D Δ := by
  intro k hk
  have hadtIff := hadt
  rw [Value.WellFormed.adt_iff] at hadtIff
  obtain ⟨⟨T_d', hd', hlenα, hlenτ⟩, hargs, hαs⟩ := hadtIff
  have heq := hd.unique hd'
  subst T_d'
  have hk' : k < (T_d.ctor n).fields.length := by
    simpa [TypeDecl.fieldTypes] using hk
  have hmemC : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hk' ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hk'; simp at hk'
    | some C => simpa using List.mem_of_getElem? hn
  -- the declared field is well formed at the declaration's own binders …
  have hfield := (hD.1 T T_d hd).2.1 (T_d.ctor n) hmemC k hk'
  -- … and instantiation transports it to the ambient context
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  exact Value.WellFormed.substDecl hD hαs hlenτ hargs hfield
    (hD.ctor_arityOk hd n (List.getElem_mem hk'))

/-- The side conditions under which two instantiations of a *declared* type are
    both well formed, bundled so that they can be threaded through an induction
    without multiplying the antecedents. -/
structure SubstWfOk (D : DeclCtx) (T_d : TypeDecl) (Δ : TyVarCtx)
    (τs τs' : List Value) : Prop where
  /-- the declarations are well formed -/
  decls : D.WellFormed
  /-- both argument lists have the declared arity -/
  len : T_d.typeVars.length = τs.length
  /-- … -/
  len' : T_d.typeVars.length = τs'.length
  /- Only the lifetime-independent part of well-formedness is asked for: local
     closure is not preserved by subtyping (`∅ ≤ ⟨0, i⟩`), and no consumer of
     this bundle needs it. -/
  /-- both argument lists are recursively well formed in the ambient context -/
  args : ∀ v ∈ τs, v.WellFormedL D Δ
  /-- … -/
  args' : ∀ v ∈ τs', v.WellFormedL D Δ
  /-- corresponding arguments have the same shape -/
  shape : τs.map Value.shape = τs'.map Value.shape

/-- **Two instantiations of the same declared type are compatible** as soon as
the type arguments have the same shapes.

This is the `Compat` companion of `Value.shape_substDecl`: shapes alone do not
give compatibility (`Compat.ofShape` needs well-formedness), but both
instantiations of a *declared* type are well formed by
`Value.WellFormed.substDecl`, which supplies exactly the missing premises. -/
theorem Value.compat_substDecl {D : DeclCtx}
    {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs')
    {τ : Value} (hwf : τ.WellFormed D T_d.boundTyVarCtx) (ha : τ.ArityOk D) :
    Compat D (τ.substDecl T_d αs τs) (τ.substDecl T_d αs' τs') :=
  Compat.ofShapeRec
    (Value.WellFormedL.substDecl hok.decls τ αs τs hok.len hok.args hwf.toL ha)
    (Value.WellFormedL.substDecl hok.decls τ αs' τs' hok.len' hok.args' hwf.toL ha)
    (Value.shape_substDecl hok.shape τ)

/-- **The instantiated field types of a constructor are compatible across two
    instantiations of the same declared type.**  This is `Value.compat_substDecl`
    read at the declared field types. -/
theorem TypeDecl.fieldTypes_compat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat}
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Value.adt T αs τs).WellFormed D Δ)
    (hadt' : (Value.adt T αs' τs').WellFormed D Δ)
    (hshape : τs.map Value.shape = τs'.map Value.shape)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (hk' : k < (T_d.fieldTypes n αs' τs').length) :
    Compat D (T_d.fieldTypes n αs τs)[k]
      (T_d.fieldTypes n αs' τs')[k] := by
  obtain ⟨⟨T_d₀, hd₀, -, hlenτ⟩, hargs, -⟩ := Value.WellFormed.adt_iff.mp hadt
  obtain ⟨⟨T_d₁, hd₁, -, hlenτ'⟩, hargs', -⟩ := Value.WellFormed.adt_iff.mp hadt'
  have heq₀ := hd.unique hd₀
  have heq₁ := hd.unique hd₁
  subst T_d₀
  subst T_d₁
  have hk₀ : k < (T_d.ctor n).fields.length := by
    simpa [TypeDecl.fieldTypes] using hk
  have hmemC : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hk₀ ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hk₀; simp at hk₀
    | some C => simpa using List.mem_of_getElem? hn
  have hfield := (hD.1 T T_d hd).2.1 (T_d.ctor n) hmemC k hk₀
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  exact Value.compat_substDecl
    ⟨hD, hlenτ, hlenτ', fun v hv => (hargs v hv).toL,
      fun v hv => (hargs' v hv).toL, hshape⟩ hfield
    (Value.WellFormed.arityOk hfield)

private theorem TypeDecl.ctor_mem_of_lt {T_d : TypeDecl} {n k : Nat}
    (hk : k < (T_d.ctor n).fields.length) : T_d.ctor n ∈ T_d.constructors := by
  simp only [TypeDecl.ctor] at hk ⊢
  cases hn : T_d.constructors[n]? with
  | none => rw [hn] at hk; simp at hk
  | some C => simpa using List.mem_of_getElem? hn

/-- `TypeDecl.fieldTypes_wellFormed` for the lifetime-independent part of
    well-formedness. -/
theorem TypeDecl.fieldTypes_wellFormedL {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option LftVar)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Value.adt T αs τs).WellFormedL D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      (T_d.fieldTypes n αs τs)[k].WellFormedL D Δ := by
  intro k hk
  obtain ⟨⟨T_d', hd', -, hlenτ⟩, hargs⟩ := Value.WellFormedL.adt_iff.mp hadt
  have heq := hd.unique hd'
  subst T_d'
  have hk' : k < (T_d.ctor n).fields.length := by
    simpa [TypeDecl.fieldTypes] using hk
  have hfield := (hD.1 T T_d hd).2.1 (T_d.ctor n) (TypeDecl.ctor_mem_of_lt hk') k hk'
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  exact Value.WellFormedL.substDecl hD _ αs τs hlenτ hargs hfield.toL
    (hD.ctor_arityOk hd n (List.getElem_mem hk'))

/-- `TypeDecl.fieldTypes_compat` for the lifetime-independent part of
    well-formedness. -/
theorem TypeDecl.fieldTypes_compatRec {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat}
    {αs αs' : List (Option LftVar)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Value.adt T αs τs).WellFormedL D Δ)
    (hadt' : (Value.adt T αs' τs').WellFormedL D Δ)
    (hshape : τs.map Value.shape = τs'.map Value.shape)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (hk' : k < (T_d.fieldTypes n αs' τs').length) :
    Compat D (T_d.fieldTypes n αs τs)[k]
      (T_d.fieldTypes n αs' τs')[k] := by
  have hk₀ : k < (T_d.ctor n).fields.length := by
    simpa [TypeDecl.fieldTypes] using hk
  have hfield := (hD.1 T T_d hd).2.1 (T_d.ctor n) (TypeDecl.ctor_mem_of_lt hk₀) k hk₀
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  exact Compat.ofShapeRec
    (by simpa only [TypeDecl.fieldTypes, List.getElem_map] using
      TypeDecl.fieldTypes_wellFormedL (n := n) hD hd hadt k hk)
    (by simpa only [TypeDecl.fieldTypes, List.getElem_map] using
      TypeDecl.fieldTypes_wellFormedL (n := n) hD hd hadt' k hk')
    (Value.shape_substDecl hshape _)

/-- Between values satisfying the recursive part of well-formedness,
    compatibility is equality of shapes. -/
theorem Compat.iff_shape {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (hv : v.WellFormedL D Δ) (hw : w.WellFormedL D Δ) :
    Compat D v w ↔ v.shape = w.shape :=
  ⟨Compat.toShape, Compat.ofShapeRec hv hw⟩

/-- The field condition of a constructor application only depends on the shapes
    of its arguments and fields. -/
theorem consFields_of_shape {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat} (hd : D.HasTypeDecl T T_d)
    {τs τs' υs υs' : List Value}
    (hτ : τs.map Value.shape = τs'.map Value.shape)
    (hυ : υs.map Value.shape = υs'.map Value.shape)
    (hlen' : T_d.typeVars.length = τs'.length)
    (hτw' : ∀ τ ∈ τs', τ.WellFormedL D Δ) (hυw' : ∀ υ ∈ υs', υ.WellFormedL D Δ)
    (h : (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length = υs.length ∧
      ∀ k (hk : k < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length)
        (hk' : k < υs.length),
        Compat D (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs)[k] υs[k]) :
    (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs').length = υs'.length ∧
      ∀ k (hk : k < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs').length)
        (hk' : k < υs'.length),
        Compat D (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs')[k]
          υs'[k] := by
  have hυlen : υs.length = υs'.length := by simpa using congrArg List.length hυ
  have hflen : ∀ ts ts' : List Value,
      (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) ts).length =
        (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) ts').length := by
    intro ts ts'
    simp only [TypeDecl.fieldTypes, List.length_map]
  refine ⟨(hflen τs' τs).trans (h.1.trans hυlen), fun k hk hk' => ?_⟩
  have hadt : (Value.adt T (List.replicate T_d.lifetimes.length none) τs').WellFormedL D Δ :=
    Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, by simp, hlen'⟩, hτw'⟩
  refine Compat.ofShapeRec (TypeDecl.fieldTypes_wellFormedL hD hd hadt k hk)
    (hυw' _ (List.getElem_mem hk')) ?_
  have hk₀ : k < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length :=
    by rw [hflen τs τs']; exact hk
  have hc := (h.2 k hk₀ (by omega)).toShape
  have hυk : υs[k].shape = υs'[k].shape := by
    have := congrArg (·[k]?) hυ
    simpa [List.getElem?_map, List.getElem?_eq_getElem (h := hk'),
      List.getElem?_eq_getElem (h := (hυlen ▸ hk' : k < υs.length))] using this
  rw [← hυk, ← hc]
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  exact Value.shape_substDecl hτ.symm _

/-! ### Lifetime-insensitivity of `Value.WellFormedL`

`Value.WellFormedL` ignores the free lifetimes of a type: it only inspects its
shape, its type variables, its declarations, and the bound lifetimes of the
constraints of its function pointers (which must be closed once the pointer's own
binder is opened). It is therefore invariant under any map of the free lifetimes
(`Value.WellFormedL.mapOptLifetimes_iff`) and under the choice of the lifetimes
used to open a binder (`Value.WellFormedL.openLft_congr`); in particular the
existential choice of lifetimes in its function-pointer case can be replaced by
any other choice (`Value.WellFormedL.fnPtr_iff_at`). -/

/-! ### Boundness of lifetimes under maps and openings -/

/-- `x` is a bound lifetime. -/
private def LftVar.IsBnd (x : Option LftVar) : Prop :=
  ∃ b, x = some (.bound b)

private theorem LftVar.closed_iff_not_isBnd (x : Option LftVar) :
    LftVar.Closed x ↔ ¬ LftVar.IsBnd x := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · simp [LftVar.Closed, LftVar.ClosedIn, LftVar.IsBnd]
  · simp [LftVar.Closed, LftVar.ClosedIn, LftVar.IsBnd]
  · simp [LftVar.Closed, LftVar.ClosedIn, LftVar.IsBnd]

private theorem LftVarConstraint.closed_iff_not_isBnd (C : List LftVarConstraint) :
    LftVarConstraint.Closed C ↔
      ∀ c ∈ C, ¬ LftVar.IsBnd c.shorter ∧ ¬ LftVar.IsBnd c.longer := by
  simp only [LftVarConstraint.Closed, LftVarConstraint.ClosedIn]
  exact forall₂_congr fun c _ => and_congr (LftVar.closed_iff_not_isBnd _)
    (LftVar.closed_iff_not_isBnd _)

/-- Constraints whose lifetimes are transformed by two maps preserving boundness
    in the same way are closed together. -/
private theorem LftVarConstraint.closed_map_congr
    {f f' : Option LftVar → Option LftVar}
    (h : ∀ x, LftVar.IsBnd (f x) ↔ LftVar.IsBnd (f' x)) (C : List LftVarConstraint) :
    LftVarConstraint.Closed (C.map fun c => ⟨f c.shorter, f c.longer⟩) ↔
      LftVarConstraint.Closed (C.map fun c => ⟨f' c.shorter, f' c.longer⟩) := by
  simp only [LftVarConstraint.closed_iff_not_isBnd, List.forall_mem_map]
  exact forall₂_congr fun c _ => by rw [h c.shorter, h c.longer]

private theorem LftVar.isBnd_ofOpt (o : Option Lifetime) : ¬ LftVar.IsBnd (LftVar.ofOpt o) := by
  rcases o with _ | γ
  · simp [LftVar.IsBnd, LftVar.ofOpt]
  · simp [LftVar.IsBnd, LftVar.ofOpt]


private theorem LftVar.isBnd_openLft_congr {k : Nat} {a a' : List (Option Lifetime)}
    (hlen : a.length = a'.length) (x : Option LftVar) :
    LftVar.IsBnd (x.bind (LftVar.openLft k a)) ↔ LftVar.IsBnd (x.bind (LftVar.openLft k a')) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · simp [LftVar.IsBnd]
  · simp [LftVar.IsBnd, LftVar.openLft]
  · by_cases hd : d = k
    · subst hd
      by_cases hi : i < a.length
      · have hi' : i < a'.length := hlen ▸ hi
        simp only [Option.bind_some, LftVar.openLft, if_true, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem hi']
        exact iff_of_false (LftVar.isBnd_ofOpt _) (LftVar.isBnd_ofOpt _)
      · have hi' : ¬ i < a'.length := hlen ▸ hi
        simp [LftVar.openLft, List.getElem?_eq_none (Nat.le_of_not_lt hi),
          List.getElem?_eq_none (Nat.le_of_not_lt hi'), LftVar.IsBnd]
    · simp [LftVar.openLft, hd, LftVar.IsBnd]

private theorem LftVar.isBnd_openLft_mono {k : Nat} {a a' : List (Option Lifetime)}
    (hlen : a.length ≤ a'.length) (x : Option LftVar) :
    LftVar.IsBnd (x.bind (LftVar.openLft k a')) → LftVar.IsBnd (x.bind (LftVar.openLft k a)) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · simp [LftVar.IsBnd]
  · simp [LftVar.IsBnd, LftVar.openLft]
  · by_cases hd : d = k
    · subst hd
      by_cases hi : i < a'.length
      · simp only [Option.bind_some, LftVar.openLft, if_true, List.getElem?_eq_getElem hi]
        exact fun h => absurd h (LftVar.isBnd_ofOpt _)
      · have hi' : ¬ i < a.length := by omega
        simp [LftVar.openLft, List.getElem?_eq_none (Nat.le_of_not_lt hi),
          List.getElem?_eq_none (Nat.le_of_not_lt hi'), LftVar.IsBnd]
    · simp [LftVar.openLft, hd, LftVar.IsBnd]

private theorem LftVarConstraint.closed_map_mono
    {f f' : Option LftVar → Option LftVar}
    (h : ∀ x, LftVar.IsBnd (f' x) → LftVar.IsBnd (f x)) (C : List LftVarConstraint) :
    LftVarConstraint.Closed (C.map fun c => ⟨f c.shorter, f c.longer⟩) →
      LftVarConstraint.Closed (C.map fun c => ⟨f' c.shorter, f' c.longer⟩) := by
  simp only [LftVarConstraint.closed_iff_not_isBnd, List.forall_mem_map]
  exact fun hC c hc => ⟨fun h' => (hC c hc).1 (h _ h'), fun h' => (hC c hc).2 (h _ h')⟩

/-- Opening more bound lifetimes of an outer binder keeps opened constraints
    closed. -/
theorem LftVarConstraint.closed_openLft_openLft_mono {k j : Nat} {a a' : List (Option Lifetime)}
    (hlen : a.length ≤ a'.length) (b : List (Option Lifetime)) (C : List LftVarConstraint) :
    LftVarConstraint.Closed
        (LftVarConstraint.openLft j b (LftVarConstraint.openLft k a C)) →
      LftVarConstraint.Closed
        (LftVarConstraint.openLft j b (LftVarConstraint.openLft k a' C)) := by
  have hk : ∀ (a : List (Option Lifetime)), LftVarConstraint.openLft j b
      (LftVarConstraint.openLft k a C) = C.map fun c =>
        ⟨(c.shorter.bind (LftVar.openLft k a)).bind (LftVar.openLft j b),
          (c.longer.bind (LftVar.openLft k a)).bind (LftVar.openLft j b)⟩ := by
    intro a; simp only [LftVarConstraint.openLft, List.map_map, Function.comp_def]
  rw [hk, hk]
  refine LftVarConstraint.closed_map_mono
    (f := fun x => (x.bind (LftVar.openLft k a)).bind (LftVar.openLft j b))
    (f' := fun x => (x.bind (LftVar.openLft k a')).bind (LftVar.openLft j b)) (fun x hx => ?_) C
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · simp [LftVar.IsBnd] at hx
  · simp [LftVar.IsBnd, LftVar.openLft] at hx
  · by_cases hd : d = k
    · subst hd
      by_cases hi : i < a'.length
      · exfalso
        obtain ⟨_, hb⟩ := hx
        simp only [Option.bind_some, LftVar.openLft, if_true, List.getElem?_eq_getElem hi] at hb
        rcases ha : a'[i] with _ | γ
        · simp [ha, LftVar.ofOpt] at hb
        · simp [ha, LftVar.ofOpt, LftVar.openLft] at hb
      · have hi' : ¬ i < a.length := by omega
        simpa [LftVar.openLft, List.getElem?_eq_none (Nat.le_of_not_lt hi),
          List.getElem?_eq_none (Nat.le_of_not_lt hi')] using hx
    · simpa [LftVar.openLft, hd] using hx

/-- Mapping the free lifetimes does not change the closedness of opened
    constraints. -/
theorem LftVarConstraint.closed_openLft_mapFree (g : Option Lifetime → Option Lifetime)
    (k : Nat) (a : List (Option Lifetime)) (C : List LftVarConstraint) :
    LftVarConstraint.Closed (LftVarConstraint.openLft k a (LftVarConstraint.mapFree g C)) ↔
      LftVarConstraint.Closed (LftVarConstraint.openLft k a C) := by
  have h := LftVarConstraint.closed_map_congr
    (f := fun x => (LftVar.mapFree g x).bind (LftVar.openLft k a))
    (f' := fun x => x.bind (LftVar.openLft k a)) (fun x => ?_) C
  · simpa only [LftVarConstraint.openLft, LftVarConstraint.mapFree, List.map_map,
      Function.comp_def] using h
  · rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
    · simp only [LftVar.mapFree]
      exact iff_of_false (fun ⟨b, hb⟩ => by
          rcases hg : g none with _ | γ
          · simp [hg, LftVar.ofOpt] at hb
          · simp [hg, LftVar.ofOpt, LftVar.openLft] at hb)
        (fun ⟨b, hb⟩ => by simp at hb)
    · simp only [LftVar.mapFree]
      exact iff_of_false (fun ⟨b, hb⟩ => by
          rcases hg : g (some γ) with _ | γ'
          · simp [hg, LftVar.ofOpt] at hb
          · simp [hg, LftVar.ofOpt, LftVar.openLft] at hb)
        (fun ⟨b, hb⟩ => by simp [LftVar.openLft] at hb)
    · simp only [LftVar.mapFree]

/-- The closedness of opened constraints does not depend on the lifetimes used to
    open an outer binder. -/
theorem LftVarConstraint.closed_openLft_openLft_congr {k j : Nat} {a a' : List (Option Lifetime)}
    (hlen : a.length = a'.length) (b : List (Option Lifetime)) (C : List LftVarConstraint) :
    LftVarConstraint.Closed
        (LftVarConstraint.openLft j b (LftVarConstraint.openLft k a C)) ↔
      LftVarConstraint.Closed
        (LftVarConstraint.openLft j b (LftVarConstraint.openLft k a' C)) := by
  have h := LftVarConstraint.closed_map_congr
    (f := fun x => (x.bind (LftVar.openLft k a)).bind (LftVar.openLft j b))
    (f' := fun x => (x.bind (LftVar.openLft k a')).bind (LftVar.openLft j b)) (fun x => ?_) C
  · simpa only [LftVarConstraint.openLft, List.map_map, Function.comp_def] using h
  · rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
    · simp [LftVar.IsBnd]
    · simp [LftVar.IsBnd, LftVar.openLft]
    · by_cases hd : d = k
      · subst hd
        by_cases hi : i < a.length
        · have hi' : i < a'.length := hlen ▸ hi
          simp only [Option.bind_some, LftVar.openLft, if_true, List.getElem?_eq_getElem hi,
            List.getElem?_eq_getElem hi']
          constructor
          · rintro ⟨_, hb⟩
            rcases ha : a[i] with _ | γ
            · simp [ha, LftVar.ofOpt] at hb
            · simp [ha, LftVar.ofOpt, LftVar.openLft] at hb
          · rintro ⟨_, hb⟩
            rcases ha : a'[i] with _ | γ
            · simp [ha, LftVar.ofOpt] at hb
            · simp [ha, LftVar.ofOpt, LftVar.openLft] at hb
        · have hi' : ¬ i < a'.length := hlen ▸ hi
          simp [LftVar.openLft, List.getElem?_eq_none (Nat.le_of_not_lt hi),
            List.getElem?_eq_none (Nat.le_of_not_lt hi')]
      · simp [LftVar.openLft, hd]

/-! ### Invariance of `WellFormedL` -/



/-- The constructor step of the invariance proofs: shape-preserving operations
    `f`, `f'` on the components preserve `WellFormedL` of a constructor
    application, given the equivalences on the components. -/
private theorem Value.WellFormedL.cons_congr {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {f f' : Value → Value} (hf : ∀ v, (f v).shape = v.shape) (hf' : ∀ v, (f' v).shape = v.shape)
    {T : String} {n : Nat} {τs υs : List Value}
    (ihτ : ∀ v ∈ τs, (f v).WellFormedL D Δ ↔ (f' v).WellFormedL D Δ)
    (ihυ : ∀ v ∈ υs, (f v).WellFormedL D Δ ↔ (f' v).WellFormedL D Δ) :
    (Value.cons T n (τs.map f) (υs.map f)).WellFormedL D Δ ↔
      (Value.cons T n (τs.map f') (υs.map f')).WellFormedL D Δ := by
  simp only [Value.WellFormedL.cons_iff]
  have hτ : (∀ v ∈ τs.map f, v.WellFormedL D Δ) ↔ ∀ v ∈ τs.map f', v.WellFormedL D Δ := by
    simp only [List.forall_mem_map]; exact forall₂_congr ihτ
  have hυ : (∀ v ∈ υs.map f, v.WellFormedL D Δ) ↔ ∀ v ∈ υs.map f', v.WellFormedL D Δ := by
    simp only [List.forall_mem_map]; exact forall₂_congr ihυ
  have hsτ : (τs.map f).map Value.shape = (τs.map f').map Value.shape := by
    simp only [List.map_map, Function.comp_def, hf, hf']
  have hsυ : (υs.map f).map Value.shape = (υs.map f').map Value.shape := by
    simp only [List.map_map, Function.comp_def, hf, hf']
  constructor
  · rintro ⟨hτw, ⟨T_d, hd, hlen, hn, hfl⟩, hυw⟩
    have hlen' : T_d.typeVars.length = (τs.map f').length := by simpa using hlen
    exact ⟨hτ.mp hτw, ⟨T_d, hd, hlen', hn,
      consFields_of_shape hD hd hsτ hsυ hlen' (hτ.mp hτw) (hυ.mp hυw) hfl⟩, hυ.mp hυw⟩
  · rintro ⟨hτw, ⟨T_d, hd, hlen, hn, hfl⟩, hυw⟩
    have hlen' : T_d.typeVars.length = (τs.map f).length := by simpa using hlen
    exact ⟨hτ.mpr hτw, ⟨T_d, hd, hlen', hn,
      consFields_of_shape hD hd hsτ.symm hsυ.symm hlen' (hτ.mpr hτw) (hυ.mpr hυw) hfl⟩,
      hυ.mpr hυw⟩

/-- Compatibility of two components, for shape-preserving operations. -/
private theorem compat_congr {D : DeclCtx} {Δ : TyVarCtx} {f f' : Value → Value}
    (hf : ∀ v, (f v).shape = v.shape) (hf' : ∀ v, (f' v).shape = v.shape) {a b : Value}
    (iha : (f a).WellFormedL D Δ ↔ (f' a).WellFormedL D Δ)
    (ihb : (f b).WellFormedL D Δ ↔ (f' b).WellFormedL D Δ)
    (ha : (f a).WellFormedL D Δ) (hb : (f b).WellFormedL D Δ) :
    Compat D (f a) (f b) ↔ Compat D (f' a) (f' b) := by
  constructor
  · intro hc
    exact Compat.ofShapeRec (iha.mp ha) (ihb.mp hb) (by simpa only [hf, hf'] using hc.toShape)
  · intro hc
    exact Compat.ofShapeRec ha hb (by simpa only [hf, hf'] using hc.toShape)

/-- The two-component step (borrows, conditionals). -/
private theorem compat_wf_congr {D : DeclCtx} {Δ : TyVarCtx} {f f' : Value → Value}
    (hf : ∀ v, (f v).shape = v.shape) (hf' : ∀ v, (f' v).shape = v.shape) {a b : Value}
    (iha : (f a).WellFormedL D Δ ↔ (f' a).WellFormedL D Δ)
    (ihb : (f b).WellFormedL D Δ ↔ (f' b).WellFormedL D Δ) :
    (Compat D (f a) (f b) ∧ (f a).WellFormedL D Δ ∧ (f b).WellFormedL D Δ) ↔
      (Compat D (f' a) (f' b) ∧ (f' a).WellFormedL D Δ ∧ (f' b).WellFormedL D Δ) := by
  constructor
  · rintro ⟨hc, ha, hb⟩
    exact ⟨(compat_congr hf hf' iha ihb ha hb).mp hc, iha.mp ha, ihb.mp hb⟩
  · rintro ⟨hc, ha, hb⟩
    exact ⟨(compat_congr hf' hf iha.symm ihb.symm ha hb).mp hc, iha.mpr ha, ihb.mpr hb⟩

/-- One direction of `Value.WellFormedL.cons_congr`. -/
private theorem Value.WellFormedL.cons_mono {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {f f' : Value → Value} (hf : ∀ v, (f v).shape = v.shape) (hf' : ∀ v, (f' v).shape = v.shape)
    {T : String} {n : Nat} {τs υs : List Value}
    (ihτ : ∀ v ∈ τs, (f v).WellFormedL D Δ → (f' v).WellFormedL D Δ)
    (ihυ : ∀ v ∈ υs, (f v).WellFormedL D Δ → (f' v).WellFormedL D Δ) :
    (Value.cons T n (τs.map f) (υs.map f)).WellFormedL D Δ →
      (Value.cons T n (τs.map f') (υs.map f')).WellFormedL D Δ := by
  simp only [Value.WellFormedL.cons_iff]
  have hτ : (∀ v ∈ τs.map f, v.WellFormedL D Δ) → ∀ v ∈ τs.map f', v.WellFormedL D Δ := by
    simp only [List.forall_mem_map]; exact fun h v hv => ihτ v hv (h v hv)
  have hυ : (∀ v ∈ υs.map f, v.WellFormedL D Δ) → ∀ v ∈ υs.map f', v.WellFormedL D Δ := by
    simp only [List.forall_mem_map]; exact fun h v hv => ihυ v hv (h v hv)
  have hsτ : (τs.map f).map Value.shape = (τs.map f').map Value.shape := by
    simp only [List.map_map, Function.comp_def, hf, hf']
  have hsυ : (υs.map f).map Value.shape = (υs.map f').map Value.shape := by
    simp only [List.map_map, Function.comp_def, hf, hf']
  rintro ⟨hτw, ⟨T_d, hd, hlen, hn, hfl⟩, hυw⟩
  have hlen' : T_d.typeVars.length = (τs.map f').length := by simpa using hlen
  exact ⟨hτ hτw, ⟨T_d, hd, hlen', hn,
    consFields_of_shape hD hd hsτ hsυ hlen' (hτ hτw) (hυ hυw) hfl⟩, hυ hυw⟩

/-- One direction of `compat_wf_congr`. -/
private theorem compat_wf_mono {D : DeclCtx} {Δ : TyVarCtx} {f f' : Value → Value}
    (hf : ∀ v, (f v).shape = v.shape) (hf' : ∀ v, (f' v).shape = v.shape) {a b : Value}
    (iha : (f a).WellFormedL D Δ → (f' a).WellFormedL D Δ)
    (ihb : (f b).WellFormedL D Δ → (f' b).WellFormedL D Δ) :
    (Compat D (f a) (f b) ∧ (f a).WellFormedL D Δ ∧ (f b).WellFormedL D Δ) →
      (Compat D (f' a) (f' b) ∧ (f' a).WellFormedL D Δ ∧ (f' b).WellFormedL D Δ) := by
  rintro ⟨hc, ha, hb⟩
  exact ⟨Compat.ofShapeRec (iha ha) (ihb hb) (by simpa only [hf, hf'] using hc.toShape),
    iha ha, ihb hb⟩

/-- Opening more bound lifetimes of a binder preserves `WellFormedL`. -/
theorem Value.WellFormedL.openLft_mono {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    ∀ τ : Value, ∀ {k : Nat} {a a' : List (Option Lifetime)}, a.length ≤ a'.length →
      (τ.openLft k a).WellFormedL D Δ → (τ.openLft k a').WellFormedL D Δ := by
  have hsh : ∀ k a, ∀ v : Value, (v.openLft k a).shape = v.shape :=
    fun k a v => Value.shape_openLft a v k
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro l k a a' _; simp only [Value.openLft]; exact id
  case var => intro x k a a' _; simp only [Value.openLft]; exact id
  case symbolic => intro x l k a a' _; simp only [Value.openLft]; exact id
  case tuple =>
    intro τs ih k a a' hlen
    simp only [Value.openLft, Value.WellFormedL.tuple_iff, List.forall_mem_map]
    exact fun h v hv => ih v hv hlen (h v hv)
  case mutBorrow =>
    intro α p c ihp ihc k a a' hlen
    simp only [Value.openLft, Value.WellFormedL.mutBorrow_iff]
    exact compat_wf_mono (hsh k a) (hsh k a') (ihp hlen) (ihc hlen)
  case shrBorrow =>
    intro α τ ih k a a' hlen
    simp only [Value.openLft, Value.WellFormedL.shrBorrow_iff]
    exact ih hlen
  case mutLoan =>
    intro α τ ih k a a' hlen
    simp only [Value.openLft, Value.WellFormedL.mutLoan_iff]
    exact ih hlen
  case shrLoan =>
    intro α τ ih k a a' hlen
    simp only [Value.openLft, Value.WellFormedL.shrLoan_iff]
    exact ih hlen
  case resLoan =>
    intro α p c β f ihp ihc ihf k a a' hlen
    simp only [Value.openLft, Value.WellFormedL.resLoan_iff]
    rintro ⟨hpc, hpf, hp, hc, hf⟩
    exact ⟨Compat.ofShapeRec (ihp hlen hp) (ihc hlen hc) (by
        simpa only [hsh] using hpc.toShape),
      Compat.ofShapeRec (ihp hlen hp) (ihf hlen hf) (by simpa only [hsh] using hpf.toShape),
      ihp hlen hp, ihc hlen hc, ihf hlen hf⟩
  case resBorrow =>
    intro α p β f ihp ihf k a a' hlen
    simp only [Value.openLft, Value.WellFormedL.resBorrow_iff]
    exact compat_wf_mono (hsh k a) (hsh k a') (ihp hlen) (ihf hlen)
  case box =>
    intro τ ih k a a' hlen
    simp only [Value.openLft, Value.WellFormedL.box_iff]
    exact ih hlen
  case adt =>
    intro T αs τs ih k a a' hlen
    simp only [Value.openLft, Value.WellFormedL.adt_iff, List.forall_mem_map, List.length_map]
    exact fun ⟨hd, h⟩ => ⟨hd, fun v hv => ih v hv hlen (h v hv)⟩
  case cons =>
    intro T n τs υs ihτ ihυ k a a' hlen
    simp only [Value.openLft]
    exact Value.WellFormedL.cons_mono hD (hsh k a) (hsh k a')
      (fun v hv => ihτ v hv hlen) (fun v hv => ihυ v hv hlen)
  case bot =>
    intro τ ih k a a' hlen
    simp only [Value.openLft, Value.WellFormedL.bot_iff]
    exact ih hlen
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ k a a' hlen
    simp only [Value.openLft, Value.WellFormedL.ifThenElse_iff]
    exact compat_wf_mono (hsh k a) (hsh k a') (ih₀ hlen) (ih₁ hlen)
  case fnPtr =>
    intro n C τs τ _ _ ihop k a a' hlen
    simp only [Value.openLft, Value.WellFormedL.fnPtr_iff, List.forall_mem_map]
    rintro ⟨βs, hβ, hC, hτs, hτ⟩
    have hcomm : ∀ (v : Value) (b : List (Option Lifetime)),
        (v.openLft (k + 1) b).openBody (βs.map some) =
          (v.openLft 0 (βs.map some)).openLft (k + 1) b := fun v b =>
      Value.openLft_comm b (βs.map some) v (j := k + 1) (j' := 0) (by omega)
    simp only [hcomm] at hτs hτ
    refine ⟨βs, hβ, LftVarConstraint.closed_openLft_openLft_mono hlen _ C hC, ?_, ?_⟩
    · simp only [hcomm]
      exact fun v hv => (ihop 0 (βs.map some)).1 v hv hlen (hτs v hv)
    · simp only [hcomm]
      exact (ihop 0 (βs.map some)).2 hlen hτ

/-- `WellFormedL` does not depend on the lifetimes used to open a binder. -/
theorem Value.WellFormedL.openLft_congr {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (τ : Value) {k : Nat} {a a' : List (Option Lifetime)} (hlen : a.length = a'.length) :
    (τ.openLft k a).WellFormedL D Δ ↔ (τ.openLft k a').WellFormedL D Δ :=
  ⟨Value.WellFormedL.openLft_mono hD τ hlen.le, Value.WellFormedL.openLft_mono hD τ hlen.ge⟩

/-- Opening a binder at a level `k` preserves `WellFormedL`. -/
theorem Value.WellFormedL.openLft_of {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (a : List (Option Lifetime)) (τ : Value) (k : Nat) (h : τ.WellFormedL D Δ) :
    (τ.openLft k a).WellFormedL D Δ :=
  Value.WellFormedL.openLft_mono hD τ (a := []) (Nat.zero_le _)
    (by rwa [Value.openLft_nil])

/-- `WellFormedL` does not depend on the free lifetimes. -/
theorem Value.WellFormedL.mapOptLifetimes_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    ∀ τ : Value, ∀ (g : Option Lifetime → Option Lifetime),
      (τ.mapOptLifetimes g).WellFormedL D Δ ↔ τ.WellFormedL D Δ := by
  have hsh : ∀ g, ∀ v : Value, (v.mapOptLifetimes g).shape = v.shape :=
    fun g v => Value.shape_mapOptLifetimes g v
  have hid : ∀ v : Value, (id v).shape = v.shape := fun _ => rfl
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro l g; simp only [Value.mapOptLifetimes]
  case var => intro x g; simp only [Value.mapOptLifetimes]
  case symbolic => intro x l g; simp only [Value.mapOptLifetimes]
  case tuple =>
    intro τs ih g
    simp only [Value.mapOptLifetimes, Value.WellFormedL.tuple_iff, List.forall_mem_map]
    exact forall₂_congr fun v hv => ih v hv g
  case mutBorrow =>
    intro α p c ihp ihc g
    simp only [Value.mapOptLifetimes, Value.WellFormedL.mutBorrow_iff]
    exact compat_wf_congr (hsh g) hid (ihp g) (ihc g)
  case shrBorrow =>
    intro α τ ih g
    simp only [Value.mapOptLifetimes, Value.WellFormedL.shrBorrow_iff]
    exact ih g
  case mutLoan =>
    intro α τ ih g
    simp only [Value.mapOptLifetimes, Value.WellFormedL.mutLoan_iff]
    exact ih g
  case shrLoan =>
    intro α τ ih g
    simp only [Value.mapOptLifetimes, Value.WellFormedL.shrLoan_iff]
    exact ih g
  case resLoan =>
    intro α p c β f ihp ihc ihf g
    simp only [Value.mapOptLifetimes, Value.WellFormedL.resLoan_iff]
    constructor
    · rintro ⟨hpc, hpf, hp, hc, hf⟩
      exact ⟨(compat_congr (hsh g) hid (ihp g) (ihc g) hp hc).mp hpc,
        (compat_congr (hsh g) hid (ihp g) (ihf g) hp hf).mp hpf,
        (ihp g).mp hp, (ihc g).mp hc, (ihf g).mp hf⟩
    · rintro ⟨hpc, hpf, hp, hc, hf⟩
      exact ⟨(compat_congr hid (hsh g) (ihp g).symm (ihc g).symm hp hc).mp hpc,
        (compat_congr hid (hsh g) (ihp g).symm (ihf g).symm hp hf).mp hpf,
        (ihp g).mpr hp, (ihc g).mpr hc, (ihf g).mpr hf⟩
  case resBorrow =>
    intro α p β f ihp ihf g
    simp only [Value.mapOptLifetimes, Value.WellFormedL.resBorrow_iff]
    exact compat_wf_congr (hsh g) hid (ihp g) (ihf g)
  case box =>
    intro τ ih g
    simp only [Value.mapOptLifetimes, Value.WellFormedL.box_iff]
    exact ih g
  case adt =>
    intro T αs τs ih g
    simp only [Value.mapOptLifetimes, Value.WellFormedL.adt_iff, List.forall_mem_map,
      List.length_map]
    exact and_congr_right' (forall₂_congr fun v hv => ih v hv g)
  case cons =>
    intro T n τs υs ihτ ihυ g
    have h := Value.WellFormedL.cons_congr hD (D := D) (Δ := Δ) (hsh g) hid (T := T) (n := n)
      (fun v hv => ihτ v hv g) (fun v hv => ihυ v hv g)
    simpa only [Value.mapOptLifetimes, List.map_id_fun, id_eq] using h
  case bot =>
    intro τ ih g
    simp only [Value.mapOptLifetimes, Value.WellFormedL.bot_iff]
    exact ih g
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ g
    simp only [Value.mapOptLifetimes, Value.WellFormedL.ifThenElse_iff]
    exact compat_wf_congr (hsh g) hid (ih₀ g) (ih₁ g)
  case fnPtr =>
    intro n C τs τ _ _ ihop g
    simp only [Value.mapOptLifetimes, Value.WellFormedL.fnPtr_iff, List.forall_mem_map]
    refine exists_congr fun βs => and_congr_right fun _ => ?_
    have key : ∀ v : Value, (∀ g, ((v.openBody (βs.map some)).mapOptLifetimes g).WellFormedL D Δ ↔
        (v.openBody (βs.map some)).WellFormedL D Δ) →
        (((v.mapOptLifetimes g).openBody (βs.map some)).WellFormedL D Δ ↔
          (v.openBody (βs.map some)).WellFormedL D Δ) := by
      intro v ih
      rw [← ih g, Value.openBody, Value.openBody, Value.mapOptLifetimes_openLft]
      exact Value.WellFormedL.openLft_congr hD _ (by simp)
    refine and_congr (LftVarConstraint.closed_openLft_mapFree g 0 _ C)
      (and_congr (forall₂_congr fun v hv => key v ((ihop 0 (βs.map some)).1 v hv)) ?_)
    exact key τ (ihop 0 (βs.map some)).2


/-- The closedness of opened constraints does not depend on the opening
    lifetimes. -/
theorem LftVarConstraint.closed_openLft_congr {k : Nat} {a a' : List (Option Lifetime)}
    (hlen : a.length = a'.length) (C : List LftVarConstraint) :
    LftVarConstraint.Closed (LftVarConstraint.openLft k a C) ↔
      LftVarConstraint.Closed (LftVarConstraint.openLft k a' C) := by
  have h := LftVarConstraint.closed_map_congr
    (f := fun x => x.bind (LftVar.openLft k a))
    (f' := fun x => x.bind (LftVar.openLft k a')) (LftVar.isBnd_openLft_congr hlen) C
  simpa only [LftVarConstraint.openLft] using h

/-- The function-pointer case of `WellFormedL` holds at every choice of opening
    lifetimes as soon as it holds at one. -/
theorem Value.WellFormedL.fnPtr_open {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (h : (Value.fnPtr n C τs τ).WellFormedL D Δ) (γs : List (Option Lifetime))
    (hγ : γs.length = n) :
    LftVarConstraint.Closed (LftVarConstraint.openBody γs C) ∧
      (∀ τ' ∈ τs, (τ'.openBody γs).WellFormedL D Δ) ∧ (τ.openBody γs).WellFormedL D Δ := by
  obtain ⟨βs, hlen, hC, hτs, hτ⟩ := Value.WellFormedL.fnPtr_iff.mp h
  have hl : (βs.map some).length = γs.length := by simp [hlen, hγ]
  exact ⟨(LftVarConstraint.closed_openLft_congr hl C).mp hC,
    fun τ' hτ' => (Value.WellFormedL.openLft_congr hD τ' hl).mp (hτs τ' hτ'),
    (Value.WellFormedL.openLft_congr hD τ hl).mp hτ⟩

/-- `Value.WellFormedL.fnPtr_iff` at an arbitrary choice of opening lifetimes. -/
theorem Value.WellFormedL.fnPtr_iff_at {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (βs : List Lifetime) (hβ : βs.length = n) :
    (Value.fnPtr n C τs τ).WellFormedL D Δ ↔
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) ∧
        (∀ τ' ∈ τs, (τ'.openBody (βs.map some)).WellFormedL D Δ) ∧
        (τ.openBody (βs.map some)).WellFormedL D Δ :=
  ⟨fun h => h.fnPtr_open hD _ (by simp [hβ]),
    fun h => Value.WellFormedL.fnPtr_iff.mpr ⟨βs, hβ, h⟩⟩


/-! ### Subtyping preserves the ADT arity invariant

With `Compat-Cons` gone, every rule that relates two constructor applications
relates their type-argument lists pointwise (directly, or through the field
types the declaration prescribes), so the arity invariant travels along a
derivation with no well-formedness premise at all. As for `Compat` the
statement has to be an equivalence, because `Subtype-Adt` compares its type
arguments at a *variance*. -/


/-- The forgettability motive of `subtypeBlock_arityOk_iff`. -/
private def arityForgetMotive (D : DeclCtx) (v : Value) : Prop :=
  match v with
  | .mutBorrow _ τ_p τ_c => τ_c.ArityOk D ↔ τ_p.ArityOk D
  | _ => True

/-- Proven together: the two judgements are mutually defined. -/
private theorem subtypeBlock_arityOk_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun _ v₀ v₁ _ => v₀.ArityOk D ↔ v₁.ArityOk D) Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun _ _ v₀ v₁ _ => v₀.ArityOk D ↔ v₁.ArityOk D) Γ Α v₀ v₁ h) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun _ v₀ v₁ _ => v₀.ArityOk D ↔ v₁.ArityOk D)
      (fun _ _ τ τ' _ => τ.ArityOk D ↔ τ'.ArityOk D)
      (fun _ _ v₀ v₁ _ => v₀.ArityOk D ↔ v₁.ArityOk D)
      (fun _ _ τ τ' _ => τ.ArityOk D ↔ τ'.ArityOk D)
      (fun _ _ _ v _ => arityForgetMotive D v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse,
    @Subtype.rec D Δ
      (fun _ v₀ v₁ _ => v₀.ArityOk D ↔ v₁.ArityOk D)
      (fun _ _ τ τ' _ => τ.ArityOk D ↔ τ'.ArityOk D)
      (fun _ _ v₀ v₁ _ => v₀.ArityOk D ↔ v₁.ArityOk D)
      (fun _ _ τ τ' _ => τ.ArityOk D ↔ τ'.ArityOk D)
      (fun _ _ _ v _ => arityForgetMotive D v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse⟩
  case sLiteralValue =>
      intros; subst_vars
      simp [Literal.Val.toType, Value.ArityOk]
  case sSymbolicElim => intros; subst_vars; exact Iff.rfl
  case sSymbolicSubtype => intros; subst_vars; exact Iff.rfl
  case sIfThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      subst he₀; subst he₁
      exact and_congr ih₀ ih₁
  case sRefl => intro _ _ _ heq; subst heq; exact Iff.rfl
  case sResLoan =>
      intros; rename_i he₀ he₁ _ _ hp _ _ ihc ihf
      subst he₀; subst he₁
      exact and_congr (Compat.arityOk_iff hD hp) (and_congr ihc ihf)
  case sResBorrow =>
      intros; rename_i he₀ he₁ _ _ _ _ ihp ihf
      subst he₀; subst he₁
      exact and_congr ihp ihf.symm
  case sResLoanActivate =>
      intros; rename_i he₀ he₁ hd hpc hcf
      subst he₀; subst he₁
      constructor
      · exact fun hw => hw.2.2
      · intro hf
        have hc := (Compat.arityOk_iff hD hcf).mpr hf
        exact ⟨(Compat.arityOk_iff hD hpc).mpr hc, hc, hf⟩
  case sResBorrowActivate =>
      intros; rename_i he₀ he₁ _
      subst he₀; subst he₁
      exact and_comm
  case sResLoanDeadRight =>
      intros; rename_i he₀ he₁ _ hpc hcf
      subst he₀; subst he₁
      have hp := Compat.arityOk_iff hD hpc
      have hc := Compat.arityOk_iff hD hcf
      exact ⟨fun hf => ⟨hp.mpr (hc.mpr hf), hc.mpr hf, hf⟩, fun hr => hr.2.2⟩
  case sResBorrowRight =>
      intros; rename_i he₀ he₁
      subst he₀; subst he₁
      exact and_comm
  case sTransRule =>
      intro _ _ _ _ _ _ ih₀ ih₁
      exact ih₀.trans ih₁
  case sMutBorrow =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ ihp ih
      subst he0; subst he1
      simp only [Value.ArityOk]
      exact and_congr ihp.symm ih
  case sShrBorrow =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sMutLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sShrLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sBox =>
      intro _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sTuple =>
      intro _ _ _ τs τs' he0 he1 hlen _ ih
      subst he0; subst he1
      simp only [Value.ArityOk]
      constructor
      · intro hw
        refine Values.ArityOk.of_forall (fun w hw' => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).mp (hw.get i (by omega))
      · intro hw
        refine Values.ArityOk.of_forall (fun w hw' => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).mpr (hw.get i (by omega))
  case sBot =>
      intro _ _ _ _ _ he0 he1 hc
      subst he0; subst he1
      simpa only [Value.ArityOk] using Compat.arityOk_iff hD hc
  case sMutLoanDeadLeft =>
      intro _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sShrLoanLeft =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sMutLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sShrLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case sAdt =>
      intros
      rename_i he0 he1 hd _ _ hlenτ _ ih
      subst he0; subst he1
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd', harity, hargs⟩
        have heq := hd.unique hd'
        subst T_d
        refine ⟨_, hd, by omega, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega)).mp (hargs.get j (by omega))
      · rintro ⟨T_d, hd', harity, hargs⟩
        have heq := hd.unique hd'
        subst T_d
        refine ⟨_, hd, by omega, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj).mpr (hargs.get j (by omega))
  case sCons =>
      intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihf
      subst he0; subst he1
      have hargsIff := Values.ArityOk.congr hlenτ
        (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Values.ArityOk.congr hlenυ ihf
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd, harity, hargs, hfields⟩
        exact ⟨T_d, hd, harity.trans hlenτ, hargsIff.mp hargs, hfieldsIff.mp hfields⟩
      · rintro ⟨T_d, hd, harity, hargs, hfields⟩
        exact ⟨T_d, hd, harity.trans hlenτ.symm, hargsIff.mpr hargs, hfieldsIff.mpr hfields⟩
  case sConsAdt =>
      intros
      rename_i he0 he1 hd _ hlenτ hargs _ hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hargsIff := Values.ArityOk.congr hlenτ
        (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Values.ArityOk.congr hlenυ ihf
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd', harity, hargs, -⟩
        exact ⟨T_d, hd', harity.trans hlenτ, hargsIff.mp hargs⟩
      · rintro ⟨T_d, hd', harity, hargs'⟩
        have heq := hd.unique hd'
        subst T_d
        exact ⟨_, hd, harity.trans hlenτ.symm, hargsIff.mpr hargs',
          hfieldsIff.mpr (TypeDecl.fieldTypes_arityOk hD hd hargs')⟩
  case sAdtStruct =>
      intros
      rename_i he0 he1 hd _ _ hlenτ hargs hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hargsIff := Values.ArityOk.congr hlenτ
        (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Values.ArityOk.congr hlenυ ihf
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd', harity, hargs⟩
        have heq := hd.unique hd'
        subst T_d
        exact ⟨_, hd, harity.trans hlenτ, hargsIff.mp hargs,
          hfieldsIff.mp (TypeDecl.fieldTypes_arityOk hD hd hargs)⟩
      · rintro ⟨T_d, hd', harity, hargs, -⟩
        exact ⟨T_d, hd', harity.trans hlenτ.symm, hargsIff.mpr hargs⟩
  case sCovariant => intro _ _ _ _ ih; exact ih
  case sContravariant => intro _ _ _ _ ih; exact ih.symm
  case sInvariant => intro _ _ _ _ _ ih _; exact ih
  case sFnPtr =>
      intro _ _ _ _ n C C' τs τs' τ τ' βs hv₀ hv₁ hlen _ _ _ _ _ ihargs ihret
      subst hv₀; subst hv₁
      have hop := fun (v : Value) => Value.ArityOk.openLft_iff (D := D) (βs.map some) v 0
      simp only [Value.ArityOk]
      refine and_congr (Values.ArityOk.congr hlen fun i hi => ?_) ?_
      · have := ihargs i hi
        simp only [Value.openBody, hop] at this
        exact this.symm
      · simpa only [Value.openBody, hop] using ihret
  case literalValue =>
      intros; subst_vars
      simp [Literal.Val.toType, Value.ArityOk]
  case symbolicElim => intros; subst_vars; exact Iff.rfl
  case symbolicSubtype => intros; subst_vars; exact Iff.rfl
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      subst he₀; subst he₁
      exact and_congr ih₀ ih₁
  case fSymbolic => intros; subst_vars; trivial
  case fIfThenElse => intros; subst_vars; trivial
  case refl =>
      intro _ _ _ _ he₀; subst he₀; exact Iff.rfl
  case resLoan =>
      intros; rename_i he₀ he₁ _ _ _ _ _ ihp ihc ihf
      subst he₀; subst he₁
      exact and_congr ihp.symm (and_congr ihc ihf)
  case resBorrow =>
      intros; rename_i he₀ he₁ _ _ _ _ ihp ihf
      subst he₀; subst he₁
      exact and_congr ihp ihf.symm
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf hf ih
      subst he₀; subst he₁
      constructor
      · exact fun hw => hw.2.2
      · intro hw
        have hc := (Compat.arityOk_iff hD hcf).mpr hw
        exact ⟨ih.mp hc, hc, hw⟩
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ _
      subst he₀; subst he₁
      exact and_comm
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ _ hpc hcf
      subst he₀; subst he₁
      have hp := Compat.arityOk_iff hD hpc
      have hc := Compat.arityOk_iff hD hcf
      exact ⟨fun hf => ⟨hp.mpr (hc.mpr hf), hc.mpr hf, hf⟩, fun hr => hr.2.2⟩
  case resBorrowRight =>
      intros; rename_i he₀ he₁
      subst he₀; subst he₁
      exact and_comm
  case fResLoan => intros; subst_vars; trivial
  case fResBorrow => intros; subst_vars; trivial
  case transRule =>
      intro _ _ _ _ _ _ _ ih₀ ih₁
      exact ih₀.trans ih₁
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ ihp ihc
      subst he0; subst he1
      simp only [Value.ArityOk]
      exact and_congr ihp.symm ihc
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      simpa only [Value.ArityOk] using ih
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case box =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case tuple =>
      intro _ _ _ _ τs τs' he0 he1 hlen _ ih
      subst he0; subst he1
      simp only [Value.ArityOk]
      constructor
      · intro hw
        refine Values.ArityOk.of_forall (fun w hw' => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).mp (hw.get i (by omega))
      · intro hw
        refine Values.ArityOk.of_forall (fun w hw' => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).mpr (hw.get i (by omega))
  case bot =>
      intro _ _ _ _ _ _ he0 he1 _ hc _
      subst he0; subst he1
      simpa only [Value.ArityOk] using (Compat.arityOk_iff hD hc).symm
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih _
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; simpa only [Value.ArityOk] using ih
  case adt =>
      intros
      rename_i he0 he1 hd _ _ hlenτ _ ih
      subst he0; subst he1
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd', harity, hargs⟩
        have heq := hd.unique hd'
        subst T_d
        refine ⟨_, hd, by omega, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega)).mp (hargs.get j (by omega))
      · rintro ⟨T_d, hd', harity, hargs⟩
        have heq := hd.unique hd'
        subst T_d
        refine ⟨_, hd, by omega, Values.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj).mpr (hargs.get j (by omega))
  case cons =>
      intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihf
      subst he0; subst he1
      have hargsIff := Values.ArityOk.congr hlenτ
        (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Values.ArityOk.congr hlenυ ihf
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd, harity, hargs, hfields⟩
        exact ⟨T_d, hd, harity.trans hlenτ, hargsIff.mp hargs, hfieldsIff.mp hfields⟩
      · rintro ⟨T_d, hd, harity, hargs, hfields⟩
        exact ⟨T_d, hd, harity.trans hlenτ.symm, hargsIff.mpr hargs, hfieldsIff.mpr hfields⟩
  case consAdt =>
      intros
      rename_i he0 he1 hd _ hlenτ hargs _ hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hargsIff := Values.ArityOk.congr hlenτ
        (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Values.ArityOk.congr hlenυ ihf
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd', harity, hargs, -⟩
        exact ⟨T_d, hd', harity.trans hlenτ, hargsIff.mp hargs⟩
      · rintro ⟨T_d, hd', harity, hargs'⟩
        have heq := hd.unique hd'
        subst T_d
        exact ⟨_, hd, harity.trans hlenτ.symm, hargsIff.mpr hargs',
          hfieldsIff.mpr (TypeDecl.fieldTypes_arityOk hD hd hargs')⟩
  case adtStruct =>
      intros
      rename_i he0 he1 hd _ _ hlenτ hargs hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hargsIff := Values.ArityOk.congr hlenτ
        (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Values.ArityOk.congr hlenυ ihf
      simp only [Value.ArityOk]
      constructor
      · rintro ⟨T_d, hd', harity, hargs⟩
        have heq := hd.unique hd'
        subst T_d
        exact ⟨_, hd, harity.trans hlenτ, hargsIff.mp hargs,
          hfieldsIff.mp (TypeDecl.fieldTypes_arityOk hD hd hargs)⟩
      · rintro ⟨T_d, hd', harity, hargs, -⟩
        exact ⟨T_d, hd', harity.trans hlenτ.symm, hargsIff.mpr hargs⟩
  case covariant => intro _ _ _ _ ih; exact ih
  case contravariant => intro _ _ _ _ ih; exact ih.symm
  case invariant => intro _ _ _ _ _ ih _; exact ih
  case fVar => intros; subst_vars; trivial
  case fBox => intros; subst_vars; trivial
  case fTuple => intros; subst_vars; trivial
  case fLit => intros; subst_vars; trivial
  case fMutBorrow =>
      intros; rename_i hv _ _ ih _
      subst hv
      exact ih
  case fShrBorrow => intros; subst_vars; trivial
  case fMutLoan => intros; subst_vars; trivial
  case fShrLoan => intros; subst_vars; trivial
  case fAdt => intros; subst_vars; trivial
  case fCons => intros; subst_vars; trivial
  case fStruct => intros; subst_vars; trivial
  case fBot => intros; subst_vars; trivial
  case fnPtr =>
      intro _ _ _ _ _ n C C' τs τs' τ τ' βs hv₀ hv₁ hlen _ _ _ _ _ ihargs ihret
      subst hv₀; subst hv₁
      have hop := fun (v : Value) => Value.ArityOk.openLft_iff (D := D) (βs.map some) v 0
      simp only [Value.ArityOk]
      refine and_congr (Values.ArityOk.congr hlen fun i hi => ?_) ?_
      · have := ihargs i hi
        simp only [Value.openBody, hop] at this
        exact this.symm
      · simpa only [Value.openBody, hop] using ihret
  case fFnPtr => intros; subst_vars; trivial

/-- **Shared subtyping preserves the ADT arity invariant.** -/
private theorem SharedSubtype.arityOk_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁) :
    v₀.ArityOk D ↔ v₁.ArityOk D := by
  exact (subtypeBlock_arityOk_iff hD).1 h

/-- **Subtyping preserves the ADT arity invariant.** -/
theorem Subtype.arityOk_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) :
    v₀.ArityOk D ↔ v₁.ArityOk D := by
  exact (subtypeBlock_arityOk_iff hD).2 h

/-! ### Compatibility preserves well-formedness

Compatibility is an equivalence relation whose ADT-shaped rules mirror the
subtyping ones, so it relates only values that agree on every condition
`Value.WellFormed` records. The statement has to be an **equivalence**:
`Compat-Symm` is a primitive rule, and `Compat-Trans` says nothing about the
middle value, so a one-directional statement would not survive its own
induction. -/

/-- **`Compat` preserves well-formedness.** -/
theorem Compat.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {τ τ' : Value} (h : Compat D τ τ') :
    τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ := by
  induction h with
  | refl hv => subst hv; exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₀ ih₁ => exact ih₀.trans ih₁
  | literalValue hv₀ hv₁ =>
      subst hv₀; subst hv₁
      simp [Literal.Val.toType]
  | symbolic hv h ih =>
      subst hv
      simpa only [Value.WellFormedL.symbolic_iff, Value.WellFormedL.lit_iff] using ih
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      rw [Value.WellFormedL.ifThenElse_iff]
      exact ⟨fun h => ih₀.mp h.2.1,
        fun h => ⟨h₀.trans h₁.symm, ih₀.mpr h, ih₁.mpr h⟩⟩
  | @tuple _ _ τs τs' hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL.tuple_iff]
      constructor
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).mp (hw τs[i] (List.getElem_mem (by omega)))
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).mpr (hw τs'[i] (List.getElem_mem (by omega)))
  | mutBorrow hv₀ hv₁ hp hc ihp ihc =>
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL.mutBorrow_iff]
      constructor
      · exact fun hw => ⟨hp.symm.trans (hw.1.trans hc), ihp.mp hw.2.1, ihc.mp hw.2.2⟩
      · exact fun hw => ⟨hp.trans (hw.1.trans hc.symm), ihp.mpr hw.2.1, ihc.mpr hw.2.2⟩
  | shrBorrow hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁; simpa only [Value.WellFormedL.shrBorrow_iff] using ih
  | box hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁; simpa only [Value.WellFormedL.box_iff] using ih
  | mutLoan hv₀ _ ih =>
      subst hv₀; simpa only [Value.WellFormedL.mutLoan_iff] using ih
  | shrLoan hv₀ _ ih =>
      subst hv₀; simpa only [Value.WellFormedL.shrLoan_iff] using ih
  | resLoan hv₀ hpc hcf hc ihpc ihcf ih =>
      subst hv₀
      constructor
      · intro hw
        exact ih.mp (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.1
      · intro hw
        have hwc := ih.mpr hw
        exact Value.WellFormedL.resLoan_iff.mpr
          ⟨hpc, hpc.trans hcf, ihpc.mpr hwc, hwc, ihcf.mp hwc⟩
  | resBorrow hv₀ _ ih =>
      subst hv₀
      rw [Value.WellFormedL.resBorrow_iff]
      rw [Value.WellFormedL.mutBorrow_iff] at ih
      constructor
      · rintro ⟨hpf, hp, hf⟩
        exact ih.mp ⟨hpf.symm, hf, hp⟩
      · intro hw
        obtain ⟨hfp, hf, hp⟩ := ih.mpr hw
        exact ⟨hfp.symm, hp, hf⟩
  | bot hv₀ _ ih =>
      subst hv₀; simpa only [Value.WellFormedL.bot_iff] using ih
  | @fnPtr _ _ n n' C C' τs τs' τ τ' γs γs' hv₀ hv₁ hγ hγ' hlen hC hC' _ _ ihs ih =>
      subst hv₀; subst hv₁
      rw [Value.WellFormedL.fnPtr_iff_at hD γs hγ, Value.WellFormedL.fnPtr_iff_at hD γs' hγ']
      constructor
      · rintro ⟨_, hτs, hτ⟩
        refine ⟨hC', fun w hw => ?_, ih.mp hτ⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihs i (by omega)).mp (hτs _ (List.getElem_mem (by omega)))
      · rintro ⟨_, hτs, hτ⟩
        refine ⟨hC, fun w hw => ?_, ih.mpr hτ⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihs i hi).mpr (hτs _ (List.getElem_mem (by omega)))
  | @adt _ _ T αs αs' τs τs' hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.WellFormedL.adt_iff]
      constructor
      · rintro ⟨⟨T_d, hd, hlenα', hlenτ⟩, hwf⟩
        refine ⟨⟨T_d, hd, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega)).mp (hwf τs[j] (List.getElem_mem (by omega)))
      · rintro ⟨⟨T_d, hd, hlenα', hlenτ⟩, hwf⟩
        refine ⟨⟨T_d, hd, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj).mpr (hwf τs'[j] (List.getElem_mem (by omega)))
  | @consAdt _ _ T T_d n αs' τs τs' υs τf
      hv₀ hv₁ hd hlenα hlenτ hcompat hn hf hlenυ hfields ihargs ihf =>
      subst hv₀; subst hv₁; subst hf
      have hshape : τs.map Value.shape = τs'.map Value.shape := by
        apply List.ext_getElem
        · simpa using hlenτ
        · intro j hj hj'
          simpa only [List.getElem_map] using (hcompat j (by simpa using hj)).toShape
      rw [Value.WellFormedL.cons_iff]
      constructor
      · rintro ⟨hargs, ⟨T_d', hd', harity, -⟩, -⟩
        have heq := hd.unique hd'
        subst T_d'
        apply Value.WellFormedL.adt_iff.mpr
        refine ⟨⟨T_d, hd, hlenα.symm, by omega⟩, ?_⟩
        intro w hw
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihargs j (by omega)).mp (hargs τs[j] (List.getElem_mem (by omega)))
      · intro hw
        obtain ⟨⟨T_d', hd', harityα, harityτ⟩, hargs'⟩ := Value.WellFormedL.adt_iff.mp hw
        have heq := hd.unique hd'
        subst T_d'
        have hargs : ∀ v ∈ τs, v.WellFormedL D Δ := by
          intro w hw
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
          exact (ihargs j hj).mpr (hargs' τs'[j] (List.getElem_mem (by omega)))
        have hadtL : (Value.adt T (List.replicate T_d.lifetimes.length none) τs).WellFormedL D Δ :=
          Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, by simp, by omega⟩, hargs⟩
        have hlenf : (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length
            = (T_d.fieldTypes n αs' τs').length := by
          simp only [TypeDecl.fieldTypes, List.length_map]
        have hυwf : ∀ k (hk : k < υs.length), υs[k].WellFormedL D Δ := fun k hk =>
          (ihf k hk).mpr (TypeDecl.fieldTypes_wellFormedL hD hd hw k (by omega))
        refine ⟨hargs, ⟨T_d, hd, by omega, hn, by omega, fun k hk hk' => ?_⟩,
          fun w hw' => ?_⟩
        · exact (TypeDecl.fieldTypes_compatRec hD hd hadtL hw hshape k hk
            (by omega)).trans (Compat.symm (‹∀ k (hk : k < υs.length),
              Compat D υs[k] (T_d.fieldTypes n αs' τs')[k]› k hk'))
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact hυwf k hk

private theorem wellFormedL_compat_of_both {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {v w : Value}
    (hf : v.WellFormedL D Δ → Compat D v w)
    (hb : w.WellFormedL D Δ → Compat D v w) :
    (v.WellFormedL D Δ ↔ w.WellFormedL D Δ) ∧
      (v.WellFormedL D Δ → Compat D v w) :=
  ⟨⟨fun hw => (Compat.wellFormedL_iff hD (hf hw)).mp hw,
    fun hw => (Compat.wellFormedL_iff hD (hb hw)).mpr hw⟩, hf⟩

private theorem resBorrow_wellFormedL_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_f : Value} :
    (Value.resBorrow α τ_p β τ_f).WellFormedL D Δ ↔
      (Value.mutBorrow β τ_f τ_p).WellFormedL D Δ := by
  simp only [Value.WellFormedL.resBorrow_iff, Value.WellFormedL.mutBorrow_iff]
  exact ⟨fun h => ⟨h.1.symm, h.2.2, h.2.1⟩,
    fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩

private theorem resLoan_wellFormedL_compat {D : DeclCtx}
    {Δ : TyVarCtx} {α α' β β' : Option LftVar}
    {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Value}
    (hp : (τ_p.WellFormedL D Δ ↔ τ'_p.WellFormedL D Δ) ∧
      (τ_p.WellFormedL D Δ → Compat D τ_p τ'_p))
    (hc : (τ_c.WellFormedL D Δ ↔ τ'_c.WellFormedL D Δ) ∧
      (τ_c.WellFormedL D Δ → Compat D τ_c τ'_c))
    (hf : (τ_f.WellFormedL D Δ ↔ τ'_f.WellFormedL D Δ) ∧
      (τ_f.WellFormedL D Δ → Compat D τ_f τ'_f)) :
    ((Value.resLoan α τ_p τ_c β τ_f).WellFormedL D Δ ↔
      (Value.resLoan α' τ'_p τ'_c β' τ'_f).WellFormedL D Δ) ∧
    ((Value.resLoan α τ_p τ_c β τ_f).WellFormedL D Δ →
      Compat D (.resLoan α τ_p τ_c β τ_f) (.resLoan α' τ'_p τ'_c β' τ'_f)) := by
  have forward : (Value.resLoan α τ_p τ_c β τ_f).WellFormedL D Δ →
      (Value.resLoan α' τ'_p τ'_c β' τ'_f).WellFormedL D Δ := by
    intro hw
    have h := Value.WellFormedL.resLoan_iff.mp hw
    exact Value.WellFormedL.resLoan_iff.mpr
      ⟨(hp.2 h.2.2.1).symm.trans (h.1.trans (hc.2 h.2.2.2.1)),
        (hp.2 h.2.2.1).symm.trans (h.2.1.trans (hf.2 h.2.2.2.2)),
        hp.1.mp h.2.2.1, hc.1.mp h.2.2.2.1, hf.1.mp h.2.2.2.2⟩
  refine ⟨⟨forward, ?_⟩, ?_⟩
  · intro hw
    have h := Value.WellFormedL.resLoan_iff.mp hw
    exact Value.WellFormedL.resLoan_iff.mpr
      ⟨(hp.2 (hp.1.mpr h.2.2.1)).trans (h.1.trans (hc.2 (hc.1.mpr h.2.2.2.1)).symm),
        (hp.2 (hp.1.mpr h.2.2.1)).trans (h.2.1.trans (hf.2 (hf.1.mpr h.2.2.2.2)).symm),
        hp.1.mpr h.2.2.1, hc.1.mpr h.2.2.2.1, hf.1.mpr h.2.2.2.2⟩
  · intro hw
    have h := Value.WellFormedL.resLoan_iff.mp hw
    have h' := Value.WellFormedL.resLoan_iff.mp (forward hw)
    exact .resLoan rfl h.1 (h.1.symm.trans h.2.1)
      ((hc.2 h.2.2.2.1).trans
        (.symm (.resLoan rfl h'.1 (h'.1.symm.trans h'.2.1) (.refl rfl))))

private theorem resBorrow_wellFormedL_compat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {α α' β β' : Option LftVar} {τ_p τ'_p τ_f τ'_f : Value}
    (hp : (τ_p.WellFormedL D Δ ↔ τ'_p.WellFormedL D Δ) ∧
      (τ_p.WellFormedL D Δ → Compat D τ_p τ'_p))
    (hf : (τ_f.WellFormedL D Δ ↔ τ'_f.WellFormedL D Δ) ∧
      (τ_f.WellFormedL D Δ → Compat D τ_f τ'_f)) :
    ((Value.resBorrow α τ_p β τ_f).WellFormedL D Δ ↔
      (Value.resBorrow α' τ'_p β' τ'_f).WellFormedL D Δ) ∧
    ((Value.resBorrow α τ_p β τ_f).WellFormedL D Δ →
      Compat D (.resBorrow α τ_p β τ_f) (.resBorrow α' τ'_p β' τ'_f)) := by
  apply wellFormedL_compat_of_both hD
  · intro hw
    have hw' := Value.WellFormedL.resBorrow_iff.mp hw
    exact .resBorrow rfl (.trans (.mutBorrow rfl rfl (hf.2 hw'.2.2) (hp.2 hw'.2.1))
      (.symm (.resBorrow rfl (.refl rfl))))
  · intro hw
    have hw' := Value.WellFormedL.resBorrow_iff.mp hw
    exact .resBorrow rfl (.trans
      (.mutBorrow rfl rfl (hf.2 (hf.1.mpr hw'.2.2)) (hp.2 (hp.1.mpr hw'.2.1)))
      (.symm (.resBorrow rfl (.refl rfl))))

private theorem Compat.cons_of_wellFormedL {D : DeclCtx} {Δ : TyVarCtx}
    {T : String} {n : Nat} {τs τs' υs υs' : List Value}
    (hw : (Value.cons T n τs υs).WellFormedL D Δ)
    (hlenτ : τs.length = τs'.length)
    (hargs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlenυ : υs.length = υs'.length)
    (hfields : ∀ k (hk : k < υs.length), Compat D υs[k] υs'[k]) :
    Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
  obtain ⟨-, ⟨T_d, hd, harity, hn, hlenf, hlayout⟩, -⟩ :=
    Value.WellFormedL.cons_iff.mp hw
  apply Compat.trans (τ'' := .adt T (List.replicate T_d.lifetimes.length none) τs)
  · exact .consAdt rfl rfl hd (by simp) rfl (fun _ _ => .refl rfl)
      hn rfl hlenf.symm (fun k hk => (hlayout k (by omega) hk).symm)
  · apply Compat.symm
    refine .consAdt rfl rfl hd (by simp) hlenτ.symm
      (fun j hj => (hargs j (by omega)).symm) hn rfl (by omega) ?_
    intro k hk
    exact (hfields k (by omega)).symm.trans (hlayout k (by omega) (by omega)).symm

/-! ### Shared subtyping preserves well-formedness

`Value.WellFormed` records, for a constructor application, that its fields are
compatible with the field types its declaration prescribes. Establishing that
for the *target* of a `SharedSubtype-Cons` step needs the compatibility of the
corresponding fields, i.e. `SharedSubtype.toCompat` at a strict sub-derivation —
so preservation and `toCompat` are proved by a single recursion. -/

private theorem ifThenElse_wellFormedL_compat {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolId} {τ₀ τ₁ τ'₀ τ'₁ : Value}
    (ih₀ : (τ₀.WellFormedL D Δ ↔ τ'₀.WellFormedL D Δ) ∧
      (τ₀.WellFormedL D Δ → Compat D τ₀ τ'₀))
    (ih₁ : (τ₁.WellFormedL D Δ ↔ τ'₁.WellFormedL D Δ) ∧
      (τ₁.WellFormedL D Δ → Compat D τ₁ τ'₁)) :
    ((Value.ifThenElse s τ₀ τ₁).WellFormedL D Δ ↔
      (Value.ifThenElse s τ'₀ τ'₁).WellFormedL D Δ) ∧
    ((Value.ifThenElse s τ₀ τ₁).WellFormedL D Δ →
      Compat D (.ifThenElse s τ₀ τ₁) (.ifThenElse s τ'₀ τ'₁)) := by
  have hw : (Value.ifThenElse s τ₀ τ₁).WellFormedL D Δ ↔
      (Value.ifThenElse s τ'₀ τ'₁).WellFormedL D Δ := by
    simp only [Value.WellFormedL.ifThenElse_iff]
    constructor
    · intro h
      exact ⟨(ih₀.2 h.2.1).symm.trans (h.1.trans (ih₁.2 h.2.2)),
        ih₀.1.mp h.2.1, ih₁.1.mp h.2.2⟩
    · intro h
      exact ⟨(ih₀.2 (ih₀.1.mpr h.2.1)).trans
          (h.1.trans (ih₁.2 (ih₁.1.mpr h.2.2)).symm),
        ih₀.1.mpr h.2.1, ih₁.1.mpr h.2.2⟩
  refine ⟨hw, fun h => Compat.ofShapeRec h (hw.mp h) ?_⟩
  simpa only [Value.shape] using (ih₀.2 (Value.WellFormedL.ifThenElse_iff.mp h).2.1).toShape


/-! ### Subtyping preserves well-formedness

Same statement, same proof shape as for shared subtyping. `Subtype-SharedBorrow`
appeals to `SharedSubtype.wellFormedL_compat`, and `Subtype-MutableBorrow`
recovers the target's borrow compatibility from the source's by composing the
contravariant promise premise with the covariant current one. -/

/-- **Gap (definition-layer concern).** `SharedSubtype-FnPtr` and `Subtype-FnPtr`
    do not require the opened constraints of either pointer to be closed, whereas
    `Compat-FnPtr` and the function-pointer case of `Value.WellFormed` do. Hence
    a closed (well-formed) pointer can be a subtype of a pointer whose
    constraints have dangling bound lifetimes (e.g. `fn()` and
    `fn() where ⟨5,0⟩ ≤ ⟨5,0⟩` with no inputs), and neither well-formedness nor
    compatibility transfers along subtyping. Closing this needs the premises
    `closed(open(β⃗, C))` and `closed(open(β⃗, C'))` in the subtyping rules (owner
    decision), or a closedness hypothesis on both sides of every use. -/
private theorem fnPtr_subtype_constraints_closed_iff {n : Nat} {C C' : List LftVarConstraint}
    {βs : List Lifetime} (_hβ : βs.length = n) :
    LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) ↔
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C') := by
  -- TODO(rule): see the docstring of this declaration.
  sorry

/-- The function-pointer step of `subtypeBlock_wellFormedL_compat`. -/
private theorem fnPtr_wellFormedL_compat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {n : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    {βs : List Lifetime} (hβ : βs.length = n) (hlen : τs.length = τs'.length)
    (ihargs : ∀ k (hk : k < τs.length),
      ((τs'[k].openBody (βs.map some)).WellFormedL D Δ ↔
        (τs[k].openBody (βs.map some)).WellFormedL D Δ) ∧
      ((τs'[k].openBody (βs.map some)).WellFormedL D Δ →
        Compat D (τs'[k].openBody (βs.map some)) (τs[k].openBody (βs.map some))))
    (ihret : ((τ.openBody (βs.map some)).WellFormedL D Δ ↔
        (τ'.openBody (βs.map some)).WellFormedL D Δ) ∧
      ((τ.openBody (βs.map some)).WellFormedL D Δ →
        Compat D (τ.openBody (βs.map some)) (τ'.openBody (βs.map some)))) :
    ((Value.fnPtr n C τs τ).WellFormedL D Δ ↔ (Value.fnPtr n C' τs' τ').WellFormedL D Δ) ∧
      ((Value.fnPtr n C τs τ).WellFormedL D Δ →
        Compat D (Value.fnPtr n C τs τ) (Value.fnPtr n C' τs' τ')) := by
  have hC := fnPtr_subtype_constraints_closed_iff (C := C) (C' := C') hβ
  have hargs : (∀ v ∈ τs, (v.openBody (βs.map some)).WellFormedL D Δ) ↔
      ∀ v ∈ τs', (v.openBody (βs.map some)).WellFormedL D Δ := by
    constructor
    · intro h w hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
      exact (ihargs i (by omega)).1.mpr (h _ (List.getElem_mem (by omega)))
    · intro h w hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
      exact (ihargs i hi).1.mp (h _ (List.getElem_mem (by omega)))
  rw [Value.WellFormedL.fnPtr_iff_at hD βs hβ, Value.WellFormedL.fnPtr_iff_at hD βs hβ]
  refine ⟨and_congr hC (and_congr hargs ihret.1), ?_⟩
  rintro ⟨hC₀, hτs, hτ⟩
  refine .fnPtr rfl rfl hβ hβ hlen hC₀ (hC.mp hC₀) (fun k hk => ?_) (ihret.2 hτ)
  have hw' := (ihargs k hk).1.mpr (hτs _ (List.getElem_mem hk))
  exact ((ihargs k hk).2 hw').symm

/-- The forgettability motive of `subtypeBlock_wellFormedL_compat`. -/
private def wfForgetMotive (D : DeclCtx) (Δ : TyVarCtx) (v : Value) : Prop :=
  match v with
  | .mutBorrow _ τ_p τ_c =>
      (τ_c.WellFormedL D Δ ↔ τ_p.WellFormedL D Δ) ∧
        (τ_c.WellFormedL D Δ → Compat D τ_c τ_p)
  | _ => True

/-- Proven together: the two judgements are mutually defined. -/
private theorem subtypeBlock_wellFormedL_compat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun _ v₀ v₁ _ =>
      (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧
        (v₀.WellFormedL D Δ → Compat D v₀ v₁)) Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun _ _ v₀ v₁ _ =>
      (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧
        (v₀.WellFormedL D Δ → Compat D v₀ v₁)) Γ Α v₀ v₁ h) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun _ v₀ v₁ _ =>
      (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧
        (v₀.WellFormedL D Δ → Compat D v₀ v₁))
      (fun _ _ τ τ' _ =>
      (τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ) ∧
        (τ.WellFormedL D Δ → Compat D τ τ'))
      (fun _ _ v₀ v₁ _ =>
      (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧
        (v₀.WellFormedL D Δ → Compat D v₀ v₁))
      (fun _ _ τ τ' _ =>
      (τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ) ∧
        (τ.WellFormedL D Δ → Compat D τ τ'))
      (fun _ _ _ v _ => wfForgetMotive D Δ v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse,
    @Subtype.rec D Δ
      (fun _ v₀ v₁ _ =>
      (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧
        (v₀.WellFormedL D Δ → Compat D v₀ v₁))
      (fun _ _ τ τ' _ =>
      (τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ) ∧
        (τ.WellFormedL D Δ → Compat D τ τ'))
      (fun _ _ v₀ v₁ _ =>
      (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧
        (v₀.WellFormedL D Δ → Compat D v₀ v₁))
      (fun _ _ τ τ' _ =>
      (τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ) ∧
        (τ.WellFormedL D Δ → Compat D τ τ'))
      (fun _ _ _ v _ => wfForgetMotive D Δ v)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse⟩
  case sLiteralValue =>
      intros; rename_i he₀ he₁
      have hc : Compat D _ _ := .literalValue he₀ he₁
      exact ⟨hc.wellFormedL_iff hD, fun _ => hc⟩
  case sSymbolicElim =>
      intros; subst_vars
      exact ⟨by simp, fun _ => .symbolic rfl (.refl rfl)⟩
  case sSymbolicSubtype =>
      intros; rename_i he₀ he₁ h ih
      subst he₀; subst he₁
      exact ⟨by simp, fun _ => .symbolic rfl
        ((ih.2 (by simp)).trans (Compat.symbolic rfl (.refl rfl)).symm)⟩
  case sIfThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      subst he₀; subst he₁
      exact ifThenElse_wellFormedL_compat ih₀ ih₁
  case sResLoan =>
      intros; rename_i he₀ he₁ _ _ hp _ _ ihc ihf
      subst he₀; subst he₁
      exact resLoan_wellFormedL_compat ⟨Compat.wellFormedL_iff hD hp, fun _ => hp⟩ ihc ihf
  case sResBorrow =>
      intros; rename_i he₀ he₁ _ _ _ _ ihp ihf
      subst he₀; subst he₁
      exact resBorrow_wellFormedL_compat hD ihp
        ⟨ihf.1.symm, fun hw => (ihf.2 (ihf.1.mpr hw)).symm⟩
  case sResLoanActivate =>
      intros; rename_i he₀ he₁ hd hpc hcf
      subst he₀; subst he₁
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro hw
        exact Value.WellFormedL.mutLoan_iff.mpr
          (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2
      · intro hw
        have hwf := Value.WellFormedL.mutLoan_iff.mp hw
        have hwc := (Compat.wellFormedL_iff hD hcf).mpr hwf
        exact Value.WellFormedL.resLoan_iff.mpr
          ⟨hpc, hpc.trans hcf, (Compat.wellFormedL_iff hD hpc).mpr hwc, hwc, hwf⟩
      · intro hw
        have hr := Value.WellFormedL.resLoan_iff.mp hw
        exact .resLoan rfl hpc hcf (.trans (hr.1.symm.trans hr.2.1)
          (.symm (.mutLoan rfl (.refl rfl))))
  case sResBorrowActivate =>
      intros; rename_i he₀ he₁ _
      subst he₀; subst he₁
      exact ⟨resBorrow_wellFormedL_iff, fun _ => .resBorrow rfl (.refl rfl)⟩
  case sResLoanDeadRight =>
      intros; rename_i he₀ he₁ _ hpc hcf
      subst he₀; subst he₁
      exact ⟨Compat.wellFormedL_iff hD (.mutLoan rfl (.symm (.resLoan rfl hpc hcf hcf))),
        fun _ => .mutLoan rfl (.symm (.resLoan rfl hpc hcf hcf))⟩
  case sResBorrowRight =>
      intros; rename_i he₀ he₁
      subst he₀; subst he₁
      exact ⟨resBorrow_wellFormedL_iff.symm, fun _ => .symm (.resBorrow rfl (.refl rfl))⟩
  case sRefl =>
      intro _ _ _ heq; subst heq
      exact ⟨Iff.rfl, fun _ => .refl rfl⟩
  case sTransRule =>
      intro _ _ _ _ _ _ ih₀ ih₁
      exact ⟨ih₀.1.trans ih₁.1, fun hw => (ih₀.2 hw).trans (ih₁.2 (ih₀.1.mp hw))⟩
  case sMutBorrow =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ ihp ih
      subst he0; subst he1
      have hpc := fun hwp => (ihp.2 (ihp.1.mpr hwp)).symm
      refine ⟨?_, fun hw => .mutBorrow rfl rfl
        (hpc (Value.WellFormedL.mutBorrow_iff.mp hw).2.1)
        (ih.2 (Value.WellFormedL.mutBorrow_iff.mp hw).2.2)⟩
      simp only [Value.WellFormedL.mutBorrow_iff]
      constructor
      · intro hw
        have hp := hpc hw.2.1
        exact ⟨hp.symm.trans (hw.1.trans (ih.2 hw.2.2)),
          ihp.1.mpr hw.2.1, ih.1.mp hw.2.2⟩
      · intro hw
        have hp := hpc (ihp.1.mp hw.2.1)
        have hc : Compat D _ _ := ih.2 (ih.1.mpr hw.2.2)
        exact ⟨hp.trans (hw.1.trans hc.symm),
          ihp.1.mp hw.2.1, ih.1.mpr hw.2.2⟩
  case sShrBorrow =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      refine ⟨by simpa only [Value.WellFormedL.shrBorrow_iff] using ih.1,
        fun hw => .shrBorrow rfl rfl
          (ih.2 (Value.WellFormedL.shrBorrow_iff.mp hw))⟩
  case sMutLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      refine ⟨by simpa only [Value.WellFormedL.mutLoan_iff] using ih.1, fun hw => ?_⟩
      exact .mutLoan rfl ((ih.2 (Value.WellFormedL.mutLoan_iff.mp hw)).trans
        (Compat.mutLoan rfl (.refl rfl)).symm)
  case sShrLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      refine ⟨by simpa only [Value.WellFormedL.shrLoan_iff] using ih.1, fun hw => ?_⟩
      exact .shrLoan rfl ((ih.2 (Value.WellFormedL.shrLoan_iff.mp hw)).trans
        (Compat.shrLoan rfl (.refl rfl)).symm)
  case sBox =>
      intro _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedL.box_iff] using ih.1,
        fun hw => .box rfl rfl (ih.2 (Value.WellFormedL.box_iff.mp hw))⟩
  case sTuple =>
      intro _ _ _ τs τs' he0 he1 hlen _ ih
      subst he0; subst he1
      refine ⟨?_, fun hw => .tuple rfl rfl hlen (fun i hi =>
        (ih i hi).2 (Value.WellFormedL.tuple_iff.mp hw τs[i] (List.getElem_mem hi)))⟩
      simp only [Value.WellFormedL.tuple_iff]
      constructor
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).1.mp (hw τs[i] (List.getElem_mem (by omega)))
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).1.mpr (hw τs'[i] (List.getElem_mem (by omega)))
  case sBot =>
      intro _ _ _ _ _ he0 he1 hc
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedL.bot_iff] using Compat.wellFormedL_iff hD hc,
        fun _ => (Compat.bot rfl hc.symm).symm⟩
  case sMutLoanDeadLeft =>
      intro _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedL.mutLoan_iff] using ih.1,
        fun hw => .mutLoan rfl (ih.2 (Value.WellFormedL.mutLoan_iff.mp hw))⟩
  case sShrLoanLeft =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedL.shrLoan_iff] using ih.1,
        fun hw => .shrLoan rfl (ih.2 (Value.WellFormedL.shrLoan_iff.mp hw))⟩
  case sMutLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedL.mutLoan_iff] using ih.1,
        fun hw => (Compat.mutLoan rfl (ih.2 hw).symm).symm⟩
  case sShrLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedL.shrLoan_iff] using ih.1,
        fun hw => (Compat.shrLoan rfl (ih.2 hw).symm).symm⟩
  case sAdt =>
      intros
      rename_i he0 he1 hd hlenα _ hlenτ _ ih
      subst he0; subst he1
      refine ⟨?_, fun hw => .adt rfl rfl hlenα hlenτ (fun j hj =>
        (ih j hj).2 ((Value.WellFormedL.adt_iff.mp hw).2 _
          (List.getElem_mem hj)))⟩
      simp only [Value.WellFormedL.adt_iff]
      constructor
      · rintro ⟨⟨T_d, hd', hlenα', hlenτ'⟩, hwf⟩
        have heq := hd.unique hd'
        subst T_d
        refine ⟨⟨_, hd, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega)).1.mp (hwf _ (List.getElem_mem (by omega)))
      · rintro ⟨⟨T_d, hd', hlenα', hlenτ'⟩, hwf⟩
        have heq := hd.unique hd'
        subst T_d
        refine ⟨⟨_, hd, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj).1.mpr (hwf _ (List.getElem_mem (by omega)))
  case sCons =>
      intro _ _ _ T n τs τs' υs υs' he0 he1 hlenτ hargs hlenυ _ ihf
      subst he0; subst he1
      have fwd : (Value.cons T n τs υs).WellFormedL D Δ →
          Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
        intro hw
        exact Compat.cons_of_wellFormedL hw hlenτ hargs hlenυ (fun k hk =>
          (ihf k hk).2 ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)))
      have bwd : (Value.cons T n τs' υs').WellFormedL D Δ →
          Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
        intro hw
        apply Compat.symm
        refine Compat.cons_of_wellFormedL hw hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hlenυ.symm ?_
        intro k hk
        have hwk := (ihf k (by omega)).1.mpr
          ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        exact ((ihf k (by omega)).2 hwk).symm
      exact ⟨⟨fun hw => (Compat.wellFormedL_iff hD (fwd hw)).mp hw,
        fun hw => (Compat.wellFormedL_iff hD (bwd hw)).mpr hw⟩, fwd⟩
  case sConsAdt =>
      intro _ _ _ T T_d n αs' τs τs' υs τf
        he0 he1 hd hlenα hlenτ hargs hn hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have fwd : (Value.cons T n τs υs).WellFormedL D Δ →
          Compat D (.cons T n τs υs) (.adt T αs' τs') := by
        intro hw
        exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ (fun k hk =>
          (ihf k hk).2 ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)))
      have bwd : (Value.adt T αs' τs').WellFormedL D Δ →
          Compat D (.cons T n τs υs) (.adt T αs' τs') := by
        intro hw
        exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ (fun k hk =>
          (ihf k hk).2 ((ihf k hk).1.mpr
            (TypeDecl.fieldTypes_wellFormedL hD hd hw k (by omega))))
      exact ⟨⟨fun hw => (Compat.wellFormedL_iff hD (fwd hw)).mp hw,
        fun hw => (Compat.wellFormedL_iff hD (bwd hw)).mpr hw⟩, fwd⟩
  case sAdtStruct =>
      intro _ _ _ T T_d αs τs τs' υs τf
        he0 he1 hd hlenα hone hlenτ hargs hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hn : 0 < T_d.constructors.length := by omega
      have fwd : (Value.adt T αs τs).WellFormedL D Δ →
          Compat D (.adt T αs τs) (.cons T 0 τs' υs) := by
        intro hw
        apply Compat.symm
        exact .consAdt rfl rfl hd hlenα hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hn rfl hlenυ.symm (fun k hk =>
            ((ihf k (by omega)).2
              (TypeDecl.fieldTypes_wellFormedL hD hd hw k (by omega))).symm)
      have bwd : (Value.cons T 0 τs' υs).WellFormedL D Δ →
          Compat D (.adt T αs τs) (.cons T 0 τs' υs) := by
        intro hw
        apply Compat.symm
        refine .consAdt rfl rfl hd hlenα hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hn rfl hlenυ.symm ?_
        intro k hk
        have hwk := (ihf k (by omega)).1.mpr
          ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        exact ((ihf k (by omega)).2 hwk).symm
      exact ⟨⟨fun hw => (Compat.wellFormedL_iff hD (fwd hw)).mp hw,
        fun hw => (Compat.wellFormedL_iff hD (bwd hw)).mpr hw⟩, fwd⟩
  case sCovariant => intro _ _ _ _ ih; exact ih
  case sContravariant =>
      intro _ _ _ _ ih
      exact ⟨ih.1.symm, fun hw => (ih.2 (ih.1.mpr hw)).symm⟩
  case sInvariant => intro _ _ _ _ _ ih _; exact ih
  case sFnPtr =>
      intro _ _ _ _ n C C' τs τs' τ τ' βs hv₀ hv₁ hlen hfr _ _ _ _ ihargs ihret
      subst hv₀; subst hv₁
      exact fnPtr_wellFormedL_compat hD hfr.1 hlen ihargs ihret
  case literalValue =>
      intros; rename_i he₀ he₁
      have hc : Compat D _ _ := .literalValue he₀ he₁
      exact ⟨hc.wellFormedL_iff hD, fun _ => hc⟩
  case symbolicElim =>
      intros; subst_vars
      exact ⟨by simp, fun _ => .symbolic rfl (.refl rfl)⟩
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ h ih
      subst he₀; subst he₁
      exact ⟨by simp, fun _ => .symbolic rfl
        ((ih.2 (by simp)).trans (Compat.symbolic rfl (.refl rfl)).symm)⟩
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      subst he₀; subst he₁
      exact ifThenElse_wellFormedL_compat ih₀ ih₁
  case fSymbolic => intros; subst_vars; trivial
  case fIfThenElse => intros; subst_vars; trivial
  case resLoan =>
      intros; rename_i he₀ he₁ _ _ _ _ _ ihp ihc ihf
      subst he₀; subst he₁
      exact resLoan_wellFormedL_compat
        ⟨ihp.1.symm, fun hw => (ihp.2 (ihp.1.mpr hw)).symm⟩ ihc ihf
  case resBorrow =>
      intros; rename_i he₀ he₁ _ _ _ _ ihp ihf
      subst he₀; subst he₁
      exact resBorrow_wellFormedL_compat hD ihp
        ⟨ihf.1.symm, fun hw => (ihf.2 (ihf.1.mpr hw)).symm⟩
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf hf ih
      subst he₀; subst he₁
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro hw
        exact Value.WellFormedL.mutLoan_iff.mpr
          (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2
      · intro hw
        have hwf := Value.WellFormedL.mutLoan_iff.mp hw
        have hwc := (Compat.wellFormedL_iff hD hcf).mpr hwf
        have hpc := (ih.2 hwc).symm
        exact Value.WellFormedL.resLoan_iff.mpr
          ⟨hpc, hpc.trans hcf, ih.1.mp hwc, hwc, hwf⟩
      · intro hw
        have hr := Value.WellFormedL.resLoan_iff.mp hw
        exact .resLoan rfl hr.1 hcf (.trans (hr.1.symm.trans hr.2.1)
          (.symm (.mutLoan rfl (.refl rfl))))
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ _
      subst he₀; subst he₁
      exact ⟨resBorrow_wellFormedL_iff, fun _ => .resBorrow rfl (.refl rfl)⟩
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ _ hpc hcf
      subst he₀; subst he₁
      exact ⟨Compat.wellFormedL_iff hD (.mutLoan rfl (.symm (.resLoan rfl hpc hcf hcf))),
        fun _ => .mutLoan rfl (.symm (.resLoan rfl hpc hcf hcf))⟩
  case resBorrowRight =>
      intros; rename_i he₀ he₁
      subst he₀; subst he₁
      exact ⟨resBorrow_wellFormedL_iff.symm, fun _ => .symm (.resBorrow rfl (.refl rfl))⟩
  case fResLoan => intros; subst_vars; trivial
  case fResBorrow => intros; subst_vars; trivial
  case refl =>
      intro _ _ _ _ he₀; subst he₀
      exact ⟨Iff.rfl, fun _ => .refl rfl⟩
  case transRule =>
      intro _ _ _ _ _ _ _ ih₀ ih₁
      exact ⟨ih₀.1.trans ih₁.1,
        fun hw => (ih₀.2 hw).trans (ih₁.2 (ih₀.1.mp hw))⟩
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ ihp ihc
      subst he0; subst he1
      refine ⟨?_, fun hw => ?_⟩
      · simp only [Value.WellFormedL.mutBorrow_iff]
        constructor
        · intro hw
          have hp' := ihp.1.mpr hw.2.1
          exact ⟨(ihp.2 hp').trans (hw.1.trans (ihc.2 hw.2.2)), hp', ihc.1.mp hw.2.2⟩
        · intro hw
          have hpc := ihp.2 hw.2.1
          have hcc := ihc.2 (ihc.1.mpr hw.2.2)
          exact ⟨hpc.symm.trans (hw.1.trans hcc.symm), ihp.1.mp hw.2.1,
            ihc.1.mpr hw.2.2⟩
      · rw [Value.WellFormedL.mutBorrow_iff] at hw
        exact .mutBorrow rfl rfl (ihp.2 (ihp.1.mpr hw.2.1)).symm (ihc.2 hw.2.2)
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedL.shrBorrow_iff] using ih.1,
        fun hw => .shrBorrow rfl rfl (ih.2 (Value.WellFormedL.shrBorrow_iff.mp hw))⟩
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      refine ⟨by simpa only [Value.WellFormedL.mutLoan_iff] using ih.1, fun hw => ?_⟩
      exact .mutLoan rfl ((ih.2 (Value.WellFormedL.mutLoan_iff.mp hw)).trans
        (Compat.mutLoan rfl (.refl rfl)).symm)
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      refine ⟨by simpa only [Value.WellFormedL.shrLoan_iff] using ih.1, fun hw => ?_⟩
      exact .shrLoan rfl ((ih.2 (Value.WellFormedL.shrLoan_iff.mp hw)).trans
        (Compat.shrLoan rfl (.refl rfl)).symm)
  case shrLoanSubsumed =>
      /- The target is the inner type itself, so — exactly as in
         `Subtype-SharedLoan-Dead-Left` — the source's shared loan is simply
         dropped by `Compat-SharedLoan`. -/
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedL.shrLoan_iff] using ih.1,
        fun hw => .shrLoan rfl (ih.2 (Value.WellFormedL.shrLoan_iff.mp hw))⟩
  case box =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedL.box_iff] using ih.1,
        fun hw => .box rfl rfl (ih.2 (Value.WellFormedL.box_iff.mp hw))⟩
  case tuple =>
      intro _ _ _ _ τs τs' he0 he1 hlen _ ih
      subst he0; subst he1
      refine ⟨?_, fun hw => .tuple rfl rfl hlen (fun i hi =>
        (ih i hi).2 (Value.WellFormedL.tuple_iff.mp hw τs[i] (List.getElem_mem hi)))⟩
      simp only [Value.WellFormedL.tuple_iff]
      constructor
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).1.mp (hw τs[i] (List.getElem_mem (by omega)))
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).1.mpr (hw τs'[i] (List.getElem_mem (by omega)))
  case bot =>
      intro _ _ _ _ _ _ he0 he1 _ hc _
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedL.bot_iff]
          using (Compat.wellFormedL_iff hD hc).symm,
        fun _ => (Compat.bot rfl hc).symm⟩
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedL.mutLoan_iff] using ih.1,
        fun hw => .mutLoan rfl (ih.2 (Value.WellFormedL.mutLoan_iff.mp hw))⟩
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedL.shrLoan_iff] using ih.1,
        fun hw => .shrLoan rfl (ih.2 (Value.WellFormedL.shrLoan_iff.mp hw))⟩
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih _
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedL.mutLoan_iff] using ih.1,
        fun hw => (Compat.mutLoan rfl (ih.2 hw).symm).symm⟩
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedL.mutLoan_iff] using ih.1,
        fun hw => (Compat.mutLoan rfl (ih.2 hw).symm).symm⟩
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedL.shrLoan_iff] using ih.1,
        fun hw => (Compat.shrLoan rfl (ih.2 hw).symm).symm⟩
  case adt =>
      intro _ _ _ _ T T_d αs αs' τs τs' he0 he1 hd hlenα _ hlenτ _ ih
      subst he0; subst he1
      refine ⟨?_, fun hw => .adt rfl rfl hlenα hlenτ (fun j hj =>
        (ih j hj).2 ((Value.WellFormedL.adt_iff.mp hw).2 _
          (List.getElem_mem hj)))⟩
      simp only [Value.WellFormedL.adt_iff]
      constructor
      · rintro ⟨⟨T_d', hd', hlenα', hlenτ'⟩, hwf⟩
        have heq := hd.unique hd'
        subst T_d'
        refine ⟨⟨T_d, hd, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega)).1.mp (hwf _ (List.getElem_mem (by omega)))
      · rintro ⟨⟨T_d', hd', hlenα', hlenτ'⟩, hwf⟩
        have heq := hd.unique hd'
        subst T_d'
        refine ⟨⟨T_d, hd, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj).1.mpr (hwf _ (List.getElem_mem (by omega)))
  case cons =>
      intro _ _ _ _ T n τs τs' υs υs' he0 he1 hlenτ hargs hlenυ _ ihf
      subst he0; subst he1
      have fwd : (Value.cons T n τs υs).WellFormedL D Δ →
          Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
        intro hw
        exact Compat.cons_of_wellFormedL hw hlenτ hargs hlenυ (fun k hk =>
          (ihf k hk).2 ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)))
      have bwd : (Value.cons T n τs' υs').WellFormedL D Δ →
          Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
        intro hw
        apply Compat.symm
        refine Compat.cons_of_wellFormedL hw hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hlenυ.symm ?_
        intro k hk
        have hwk := (ihf k (by omega)).1.mpr
          ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        exact ((ihf k (by omega)).2 hwk).symm
      exact ⟨⟨fun hw => (Compat.wellFormedL_iff hD (fwd hw)).mp hw,
        fun hw => (Compat.wellFormedL_iff hD (bwd hw)).mpr hw⟩, fwd⟩
  case consAdt =>
      intro _ _ _ _ T T_d n αs' τs τs' υs τf
        he0 he1 hd hlenα hlenτ hargs hn hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have fwd : (Value.cons T n τs υs).WellFormedL D Δ →
          Compat D (.cons T n τs υs) (.adt T αs' τs') := by
        intro hw
        exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ (fun k hk =>
          (ihf k hk).2 ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)))
      have bwd : (Value.adt T αs' τs').WellFormedL D Δ →
          Compat D (.cons T n τs υs) (.adt T αs' τs') := by
        intro hw
        exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ (fun k hk =>
          (ihf k hk).2 ((ihf k hk).1.mpr
            (TypeDecl.fieldTypes_wellFormedL hD hd hw k (by omega))))
      exact ⟨⟨fun hw => (Compat.wellFormedL_iff hD (fwd hw)).mp hw,
        fun hw => (Compat.wellFormedL_iff hD (bwd hw)).mpr hw⟩, fwd⟩
  case adtStruct =>
      intro _ _ _ _ T T_d αs τs τs' υs τf
        he0 he1 hd hlenα hone hlenτ hargs hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hn : 0 < T_d.constructors.length := by omega
      have fwd : (Value.adt T αs τs).WellFormedL D Δ →
          Compat D (.adt T αs τs) (.cons T 0 τs' υs) := by
        intro hw
        apply Compat.symm
        exact .consAdt rfl rfl hd hlenα hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hn rfl hlenυ.symm (fun k hk =>
            ((ihf k (by omega)).2
              (TypeDecl.fieldTypes_wellFormedL hD hd hw k (by omega))).symm)
      have bwd : (Value.cons T 0 τs' υs).WellFormedL D Δ →
          Compat D (.adt T αs τs) (.cons T 0 τs' υs) := by
        intro hw
        apply Compat.symm
        refine .consAdt rfl rfl hd hlenα hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hn rfl hlenυ.symm ?_
        intro k hk
        have hwk := (ihf k (by omega)).1.mpr
          ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        exact ((ihf k (by omega)).2 hwk).symm
      exact ⟨⟨fun hw => (Compat.wellFormedL_iff hD (fwd hw)).mp hw,
        fun hw => (Compat.wellFormedL_iff hD (bwd hw)).mpr hw⟩, fwd⟩
  case covariant => intro _ _ _ _ ih; exact ih
  case contravariant =>
      intro _ _ _ _ ih
      exact ⟨ih.1.symm, fun hw => (ih.2 (ih.1.mpr hw)).symm⟩
  case invariant => intro _ _ _ _ _ ih _; exact ih
  case fVar => intros; subst_vars; trivial
  case fBox => intros; subst_vars; trivial
  case fTuple => intros; subst_vars; trivial
  case fLit => intros; subst_vars; trivial
  case fMutBorrow =>
      intros; rename_i hv _ _ ih _
      subst hv
      exact ih
  case fShrBorrow => intros; subst_vars; trivial
  case fMutLoan => intros; subst_vars; trivial
  case fShrLoan => intros; subst_vars; trivial
  case fAdt => intros; subst_vars; trivial
  case fCons => intros; subst_vars; trivial
  case fStruct => intros; subst_vars; trivial
  case fBot => intros; subst_vars; trivial
  case fFnPtr => intros; subst_vars; trivial
  case fnPtr =>
      intro _ _ _ _ _ n C C' τs τs' τ τ' βs hv₀ hv₁ hlen hfr _ _ _ _ ihargs ihret
      subst hv₀; subst hv₁
      exact fnPtr_wellFormedL_compat hD hfr.1 hlen ihargs ihret

/-- **Shared subtyping preserves well-formedness, and a shared-subtyping
derivation between well-formed values is a compatibility.**

The preservation half is an equivalence because `SharedSubtype-Adt` compares its
type arguments at a *variance*, so a contravariant argument is related in the
opposite direction. -/
theorem SharedSubtype.wellFormedL_compat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁) :
    (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧
      (v₀.WellFormedL D Δ → Compat D v₀ v₁) := by
  exact (subtypeBlock_wellFormedL_compat hD).1 h

/-- **Subtyping preserves well-formedness, and a subtyping derivation between
well-formed values is a compatibility.** -/
theorem Subtype.wellFormedL_compat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) :
    (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧
      (v₀.WellFormedL D Δ → Compat D v₀ v₁) := by
  exact (subtypeBlock_wellFormedL_compat hD).2 h

/-- **Shared subtyping preserves well-formedness.** -/
theorem SharedSubtype.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁) :
    v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ :=
  (h.wellFormedL_compat hD).1

/-- **Variance-indexed shared subtyping preserves well-formedness.** -/
theorem SharedSubtypeV.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Value}
    (h : SharedSubtypeV D Δ Γ p τ τ') :
    τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ := by
  cases h with
  | covariant h => exact h.wellFormedL_iff hD
  | contravariant h => exact (h.wellFormedL_iff hD).symm
  | invariant h _ => exact h.wellFormedL_iff hD

/-- Shared subtyping implies compatibility. Only the *source* needs to be well
    formed: shared subtyping preserves well-formedness. -/
theorem SharedSubtype.toCompatRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ Γ v₀ v₁) (h₀ : v₀.WellFormedL D Δ) :
    Compat D v₀ v₁ :=
  (h.wellFormedL_compat hD).2 h₀

/-- `SharedSubtype.toCompat` read from the *target*: preservation is an
    equivalence, so either endpoint's well-formedness will do. -/
theorem SharedSubtype.toCompatRec_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ Γ v₀ v₁) (h₁ : v₁.WellFormedL D Δ) :
    Compat D v₀ v₁ :=
  (h.wellFormedL_compat hD).2 ((h.wellFormedL_compat hD).1.mpr h₁)

/-- **Subtyping preserves well-formedness.** -/
theorem Subtype.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) :
    v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ :=
  (h.wellFormedL_compat hD).1

/-- **Variance-indexed subtyping preserves well-formedness.** -/
theorem SubtypeV.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Value}
    (h : SubtypeV D Δ Γ p τ τ') : τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ := by
  cases h with
  | covariant h => exact h.wellFormedL_iff hD
  | contravariant h => exact (h.wellFormedL_iff hD).symm
  | invariant h _ => exact h.wellFormedL_iff hD

/-- Subtyping implies compatibility. Only the *source* needs to be well formed:
    subtyping preserves well-formedness. -/
theorem Subtype.toCompatRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₀ : v₀.WellFormedL D Δ) : Compat D v₀ v₁ :=
  (h.wellFormedL_compat hD).2 h₀

/-- `Subtype.toCompat` read from the *target*. -/
theorem Subtype.toCompatRec_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₁ : v₁.WellFormedL D Δ) : Compat D v₀ v₁ :=
  (h.wellFormedL_compat hD).2 ((h.wellFormedL_compat hD).1.mpr h₁)

/-! ### Well-formedness proper

`Value.WellFormed` also asks the type to be closed, and closedness is *not*
preserved: compatibility ignores lifetimes and binder arities, and shared loans
(`SharedSubtype-SharedLoan`, `Subtype-MutableLoan-Right`, …) relate arbitrary
lifetimes, so a well-formed type can be related to one with a dangling bound
lifetime. The equivalences below therefore take the closedness of both sides as
a hypothesis; compatibility only needs the recursive part. -/

/-- **`Compat` preserves well-formedness** between types that are both closed or
    both not. -/
theorem Compat.wellFormed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {τ τ' : Value} (h : Compat D τ τ') (hlc : τ.ClosedIn [] ↔ τ'.ClosedIn []) :
    τ.WellFormed D Δ ↔ τ'.WellFormed D Δ :=
  Value.WellFormed.iff_closed_L.trans ((and_congr hlc (h.wellFormedL_iff hD)).trans
    Value.WellFormed.iff_closed_L.symm)

/-- **Shared subtyping preserves well-formedness** (closedness assumed). -/
theorem SharedSubtype.wellFormed_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁)
    (hlc : v₀.ClosedIn [] ↔ v₁.ClosedIn []) :
    v₀.WellFormed D Δ ↔ v₁.WellFormed D Δ :=
  Value.WellFormed.iff_closed_L.trans ((and_congr hlc (h.wellFormedL_iff hD)).trans
    Value.WellFormed.iff_closed_L.symm)

/-- **Subtyping preserves well-formedness** (closedness assumed). -/
theorem Subtype.wellFormed_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (hlc : v₀.ClosedIn [] ↔ v₁.ClosedIn []) :
    v₀.WellFormed D Δ ↔ v₁.WellFormed D Δ :=
  Value.WellFormed.iff_closed_L.trans ((and_congr hlc (h.wellFormedL_iff hD)).trans
    Value.WellFormed.iff_closed_L.symm)

/-- **Variance-indexed shared subtyping preserves well-formedness** (closedness
    assumed). -/
theorem SharedSubtypeV.wellFormed_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Value}
    (h : SharedSubtypeV D Δ Γ p τ τ') (hlc : τ.ClosedIn [] ↔ τ'.ClosedIn []) :
    τ.WellFormed D Δ ↔ τ'.WellFormed D Δ :=
  Value.WellFormed.iff_closed_L.trans ((and_congr hlc (h.wellFormedL_iff hD)).trans
    Value.WellFormed.iff_closed_L.symm)

/-- **Variance-indexed subtyping preserves well-formedness** (closedness
    assumed). -/
theorem SubtypeV.wellFormed_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Value}
    (h : SubtypeV D Δ Γ p τ τ') (hlc : τ.ClosedIn [] ↔ τ'.ClosedIn []) :
    τ.WellFormed D Δ ↔ τ'.WellFormed D Δ :=
  Value.WellFormed.iff_closed_L.trans ((and_congr hlc (h.wellFormedL_iff hD)).trans
    Value.WellFormed.iff_closed_L.symm)

/-- Shared subtyping from a well-formed source is a compatibility. -/
theorem SharedSubtype.toCompat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ Γ v₀ v₁) (h₀ : v₀.WellFormed D Δ) :
    Compat D v₀ v₁ :=
  h.toCompatRec hD h₀.toL

/-- Shared subtyping to a well-formed target is a compatibility. -/
theorem SharedSubtype.toCompat_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ Γ v₀ v₁) (h₁ : v₁.WellFormed D Δ) :
    Compat D v₀ v₁ :=
  h.toCompatRec_target hD h₁.toL

/-- Subtyping from a well-formed source is a compatibility. -/
theorem Subtype.toCompat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₀ : v₀.WellFormed D Δ) : Compat D v₀ v₁ :=
  h.toCompatRec hD h₀.toL

/-- Subtyping to a well-formed target is a compatibility. -/
theorem Subtype.toCompat_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₁ : v₁.WellFormed D Δ) : Compat D v₀ v₁ :=
  h.toCompatRec_target hD h₁.toL

end BorrowCheck.BC

end
