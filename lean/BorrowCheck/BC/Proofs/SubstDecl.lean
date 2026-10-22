module

public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubstDeclSyntax
public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.DeclWellFormed
public import BorrowCheck.Tactics.LCv
public import BorrowCheck.BC.Proofs.WellFormedCS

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

/-- Lifetime maps do not change arities. -/
theorem Value.ArityOk.mapOptLifetimes_iff {D : DeclCtx} (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Value, (τ.mapOptLifetimes g).ArityOk D ↔ τ.ArityOk D := by
  refine Value.induct ?cLit ?cVar ?cTuple ?cMutBorrow ?cShrBorrow ?cMutLoan
    ?cShrLoan ?cResLoan ?cResBorrow ?cBox ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
  case cLit | cVar | cSymbolic => intros; simp only [Value.mapOptLifetimes]
  case cTuple =>
      intro vs ih
      simp only [Value.mapOptLifetimes, Value.ArityOk]
      exact Values.ArityOk.map_iff (fun v hv => ih v hv)
  case cMutBorrow =>
      intro _ p q ihp ihq
      simp only [Value.mapOptLifetimes, Value.ArityOk, ihp, ihq]
  case cShrBorrow | cMutLoan | cShrLoan =>
      intro _ τ ih
      simp only [Value.mapOptLifetimes, Value.ArityOk, ih]
  case cBox | cBot =>
      intro τ ih
      simp only [Value.mapOptLifetimes, Value.ArityOk, ih]
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf
      simp only [Value.mapOptLifetimes, Value.ArityOk, ihp, ihc, ihf]
  case cResBorrow =>
      intro _ _ _ _ ihp ihf
      simp only [Value.mapOptLifetimes, Value.ArityOk, ihp, ihf]
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁
      simp only [Value.mapOptLifetimes, Value.ArityOk, ih₀, ih₁]
  case cAdt =>
      intro T as vs ih
      simp only [Value.mapOptLifetimes, Value.ArityOk, List.length_map,
        Values.ArityOk.map_iff (fun v hv => ih v hv)]
  case cCons =>
      intro T n vs υs ihτ ihυ
      simp only [Value.mapOptLifetimes, Value.ArityOk, List.length_map,
        Values.ArityOk.map_iff (fun v hv => ihτ v hv),
        Values.ArityOk.map_iff (fun v hv => ihυ v hv)]
  case cFnPtr =>
      intro n C vs τ ihs ih
      simp only [Value.mapOptLifetimes, Value.ArityOk, ih,
        Values.ArityOk.map_iff (fun v hv => ihs v hv)]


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

theorem Value.WellFormedLayout.arityOk {D : DeclCtx} {Δ : TyVarCtx} {τ : Value}
    (h : τ.WellFormedLayout D Δ) : τ.ArityOk D :=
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
    declaration's own binders, with the `Callable` constraints of its
    callability clause (`Δ(T_d)`). -/
theorem DeclCtx.WellFormed.ctor_wellFormed {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    (n : Nat) {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) :
    τ.WellFormed D U_d.tyVarCtx := by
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
    {αs : List (Option Lifetime)} {τs : List Value}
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
theorem Compat.arityOk_iff {D : DeclCtx} (hD : D.WellFormed) {τ τ' : Value}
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
    (αs : List (Option Lifetime)) (τs : List Value) :
    (U_d.fieldTypes n αs τs).map (Value.shiftLft c) =
      U_d.fieldTypes n αs (τs.map (Value.shiftLft c)) := by
  simp only [TypeDecl.fieldTypes, List.map_map]
  refine List.map_congr_left (fun τ hτ => ?_)
  rw [Function.comp_apply, Value.substDecl_shiftLft,
    Value.shiftLft_of_LC τ [] c (hD.ctor_wellFormed hd n hτ).closed (Nat.zero_le c),
    LftVar.map_map_ofOpt_shift]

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
      simp only [Value.shiftLft, LftVar.map_shift_bind]
      exact .mutBorrow rfl rfl (ihp c) (ihc c)
  | shrBorrow hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.shiftLft, LftVar.map_shift_bind]
      exact .shrBorrow rfl rfl (ih c)
  | box hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.shiftLft]
      exact .box rfl rfl (ih c)
  | mutLoan hv₀ _ ih =>
      subst hv₀
      simp only [Value.shiftLft, LftVar.map_shift_bind]
      exact .mutLoan rfl (ih c)
  | shrLoan hv₀ _ ih =>
      subst hv₀
      simp only [Value.shiftLft, LftVar.map_shift_bind]
      exact .shrLoan rfl (ih c)
  | resLoan hv₀ _ _ _ ihpc ihcf ih =>
      subst hv₀
      simp only [Value.shiftLft, LftVar.map_shift_bind]
      exact .resLoan rfl (ihpc c) (ihcf c) (ih c)
  | resBorrow hv₀ _ ih =>
      subst hv₀
      simp only [Value.shiftLft, LftVar.map_shift_bind]
      exact .resBorrow rfl (by simpa only [Value.shiftLft, LftVar.map_shift_bind] using ih c)
  | bot hv₀ _ ih =>
      subst hv₀
      simp only [Value.shiftLft]
      exact .bot rfl (ih c)
  | adt hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Value.shiftLft, LftVar.map_map_ofOpt_shift]
      exact .adt rfl rfl (by simpa using hlenα) (by simpa using hlen)
        (fun j hj => by
          simp only [List.getElem_map]
          exact ih j (by simpa using hj) c)
  | @consAdt _ _ T U_d n as' ts ts' υs τf
      hv₀ hv₁ hd hlenα hlenArgs _ hn hf hlenυ _ ihargs ih =>
      subst hv₀; subst hv₁; subst hf
      simp only [Value.shiftLft, LftVar.map_map_ofOpt_shift]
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

/-! ### Type-only instantiation and lifetime erasure (closed-world toolkit)

`Value.substDecl` replaces the type variables of a declaration by the type
arguments *and* maps every free lifetime (to its lifetime argument, `∅` for the
lifetimes the declaration does not bind). The lifetime half does not commute
with the openings of `Compat-FnPtr`, which may reuse a free lifetime of the
opened body: instantiating a compatibility derivation fails in general. The
type-only half `Value.substTy` commutes with everything; the lifetime half is
handled semantically, through the lifetime erasure `Value.eraseFree`: a
well-formed value is compatible with every value of the same erasure
(`Value.WellFormed.compat_of_eraseFree`), and among such values well-formedness
transfers (`Value.WellFormed.of_eraseFree`). Proof-only. -/

/-- Instantiate the type variables of `T_d` by `τs`, leaving every lifetime
    unchanged. The arguments are not shifted under binders: they are closed in
    every use. Proof-only. -/
def Value.substTy (T_d : TypeDecl) (τs : List Value) : Value → Value
  | .lit l => .lit l
  | .var a => (T_d.tyArg τs a).getD (.var a)
  | .tuple vs => .tuple (vs.map (Value.substTy T_d τs))
  | .mutBorrow α τ_p τ_c => .mutBorrow α (τ_p.substTy T_d τs) (τ_c.substTy T_d τs)
  | .shrBorrow α τ => .shrBorrow α (τ.substTy T_d τs)
  | .mutLoan α τ => .mutLoan α (τ.substTy T_d τs)
  | .shrLoan α τ => .shrLoan α (τ.substTy T_d τs)
  | .resBorrow α τ_p β τ_f => .resBorrow α (τ_p.substTy T_d τs) β (τ_f.substTy T_d τs)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan α (τ_p.substTy T_d τs) (τ_c.substTy T_d τs) β (τ_f.substTy T_d τs)
  | .box τ => .box (τ.substTy T_d τs)
  | .adt U βs υs => .adt U βs (υs.map (Value.substTy T_d τs))
  | .cons U n υs ws =>
      .cons U n (υs.map (Value.substTy T_d τs)) (ws.map (Value.substTy T_d τs))
  | .bot τ => .bot (τ.substTy T_d τs)
  | .fnPtr n C υs τ => .fnPtr n C (υs.map (Value.substTy T_d τs)) (τ.substTy T_d τs)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s (τ₀.substTy T_d τs) (τ₁.substTy T_d τs)

/-- `τ` with every free lifetime replaced by `∅`; bound lifetimes are kept.
    Proof-only. -/
abbrev Value.eraseFree (τ : Value) : Value := τ.mapOptLifetimes (fun _ => none)

private theorem TypeDecl.tyArg_map' {T_d : TypeDecl} {τs : List Value} {e : Value → Value}
    {a : String} : T_d.tyArg (τs.map e) a = (T_d.tyArg τs a).map e := by
  cases h : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [TypeDecl.tyArg, h]
  | some j => simp [TypeDecl.tyArg, h, List.getElem?_map]

private theorem TypeDecl.tyArg_mem' {T_d : TypeDecl} {τs : List Value} {a : String}
    {v : Value} (h : T_d.tyArg τs a = some v) : v ∈ τs := by
  unfold TypeDecl.tyArg at h
  split at h
  · exact List.mem_of_getElem? h
  · simp at h

/-- Type-only instantiation at closed arguments commutes with opening. -/
theorem Value.substTy_openLft {T_d : TypeDecl} {τs : List Value}
    (hτs : ∀ v ∈ τs, v.Closed) (ws : List (Option Lifetime)) :
    ∀ (τ : Value) (k : Nat),
      (τ.openLft k ws).substTy T_d τs = (τ.substTy T_d τs).openLft k ws := by
  refine Value.induct ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro _ _; simp only [Value.openLft, Value.substTy]
  case symbolic => intro _ _ _; simp only [Value.openLft, Value.substTy]
  case var =>
    intro a k
    simp only [Value.openLft, Value.substTy]
    cases h : T_d.tyArg τs a with
    | none => simp only [Option.getD_none, Value.openLft]
    | some v =>
        simp only [Option.getD_some]
        exact (Value.openLft_of_LC ws v [] k (hτs v (TypeDecl.tyArg_mem' h))
          (Nat.zero_le _)).symm
  case tuple =>
    intro vs ih k
    simp only [Value.openLft, Value.substTy, List.map_map, Function.comp_def]
    exact congrArg Value.tuple (List.map_congr_left (fun v hv => ih v hv k))
  case mutBorrow =>
    intro α p c ihp ihc k
    simp only [Value.openLft, Value.substTy, ihp k, ihc k]
  case shrBorrow =>
    intro α τ ih k
    simp only [Value.openLft, Value.substTy, ih k]
  case mutLoan =>
    intro α τ ih k
    simp only [Value.openLft, Value.substTy, ih k]
  case shrLoan =>
    intro α τ ih k
    simp only [Value.openLft, Value.substTy, ih k]
  case resLoan =>
    intro α p c β f ihp ihc ihf k
    simp only [Value.openLft, Value.substTy, ihp k, ihc k, ihf k]
  case resBorrow =>
    intro α p β f ihp ihf k
    simp only [Value.openLft, Value.substTy, ihp k, ihf k]
  case box =>
    intro τ ih k
    simp only [Value.openLft, Value.substTy, ih k]
  case bot =>
    intro τ ih k
    simp only [Value.openLft, Value.substTy, ih k]
  case adt =>
    intro U βs vs ih k
    simp only [Value.openLft, Value.substTy, List.map_map, Function.comp_def]
    exact congrArg _ (List.map_congr_left (fun v hv => ih v hv k))
  case cons =>
    intro U n vs us ihv ihu k
    simp only [Value.openLft, Value.substTy, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun v hv => ihv v hv k),
      List.map_congr_left (fun v hv => ihu v hv k)]
  case fnPtr =>
    intro n C vs τ ihs ih k
    simp only [Value.openLft, Value.substTy, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun v hv => ihs v hv (k + 1)), ih (k + 1)]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ k
    simp only [Value.openLft, Value.substTy, ih₀ k, ih₁ k]

/-- Type-only instantiation at closed arguments commutes with shifting. -/
theorem Value.substTy_shiftLft {T_d : TypeDecl} {τs : List Value}
    (hτs : ∀ v ∈ τs, v.Closed) :
    ∀ (τ : Value) (c : Nat),
      (τ.shiftLft c).substTy T_d τs = (τ.substTy T_d τs).shiftLft c := by
  refine Value.induct ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro _ _; simp only [Value.shiftLft, Value.substTy]
  case symbolic => intro _ _ _; simp only [Value.shiftLft, Value.substTy]
  case var =>
    intro a c
    simp only [Value.shiftLft, Value.substTy]
    cases h : T_d.tyArg τs a with
    | none => simp only [Option.getD_none, Value.shiftLft]
    | some v =>
        simp only [Option.getD_some]
        exact (Value.shiftLft_of_LC v [] c (hτs v (TypeDecl.tyArg_mem' h))
          (Nat.zero_le _)).symm
  case tuple =>
    intro vs ih c
    simp only [Value.shiftLft, Value.substTy, List.map_map, Function.comp_def]
    exact congrArg Value.tuple (List.map_congr_left (fun v hv => ih v hv c))
  case mutBorrow =>
    intro α p q ihp ihq c
    simp only [Value.shiftLft, Value.substTy, ihp c, ihq c]
  case shrBorrow =>
    intro α τ ih c
    simp only [Value.shiftLft, Value.substTy, ih c]
  case mutLoan =>
    intro α τ ih c
    simp only [Value.shiftLft, Value.substTy, ih c]
  case shrLoan =>
    intro α τ ih c
    simp only [Value.shiftLft, Value.substTy, ih c]
  case resLoan =>
    intro α p q β f ihp ihq ihf c
    simp only [Value.shiftLft, Value.substTy, ihp c, ihq c, ihf c]
  case resBorrow =>
    intro α p β f ihp ihf c
    simp only [Value.shiftLft, Value.substTy, ihp c, ihf c]
  case box =>
    intro τ ih c
    simp only [Value.shiftLft, Value.substTy, ih c]
  case bot =>
    intro τ ih c
    simp only [Value.shiftLft, Value.substTy, ih c]
  case adt =>
    intro U βs vs ih c
    simp only [Value.shiftLft, Value.substTy, List.map_map, Function.comp_def]
    exact congrArg _ (List.map_congr_left (fun v hv => ih v hv c))
  case cons =>
    intro U n vs us ihv ihu c
    simp only [Value.shiftLft, Value.substTy, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun v hv => ihv v hv c),
      List.map_congr_left (fun v hv => ihu v hv c)]
  case fnPtr =>
    intro n C vs τ ihs ih c
    simp only [Value.shiftLft, Value.substTy, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun v hv => ihs v hv (c + 1)), ih (c + 1)]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ c
    simp only [Value.shiftLft, Value.substTy, ih₀ c, ih₁ c]

private theorem Values.mem_foldl_typeVars' {a : String} {τs : List Value}
    {acc : Finset String} :
    a ∈ τs.foldl (fun acc τ => acc ∪ τ.typeVars) acc ↔
      a ∈ acc ∨ ∃ τ ∈ τs, a ∈ τ.typeVars := by
  induction τs generalizing acc with
  | nil => simp
  | cons τ τs ih =>
      simp only [List.foldl_cons, ih, Finset.mem_union, List.mem_cons]
      constructor
      · rintro ((h | h) | ⟨v, hv, ha⟩)
        · exact Or.inl h
        · exact Or.inr ⟨τ, Or.inl rfl, h⟩
        · exact Or.inr ⟨v, Or.inr hv, ha⟩
      · rintro (h | ⟨v, hv | hv, ha⟩)
        · exact Or.inl (Or.inl h)
        · subst hv; exact Or.inl (Or.inr ha)
        · exact Or.inr ⟨v, hv, ha⟩

private theorem Values.typeVars_subset_of_mem' {U_d : TypeDecl} {τs : List Value}
    (h : τs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ ⊆ U_d.boundTypeVars)
    {τ : Value} (hτ : τ ∈ τs) : τ.typeVars ⊆ U_d.boundTypeVars :=
  fun _ ha => h (Values.mem_foldl_typeVars'.mpr (Or.inr ⟨τ, hτ, ha⟩))

private theorem TypeDecl.tyArg_of_mem_boundTypeVars {U_d : TypeDecl} {υs : List Value}
    {a : String} (h : a ∈ U_d.boundTypeVars) (hυ : U_d.typeVars.length ≤ υs.length) :
    ∃ j, ∃ hj : j < υs.length, U_d.tyArg υs a = some υs[j] := by
  simp only [TypeDecl.boundTypeVars, List.mem_toFinset, List.mem_map] at h
  obtain ⟨b, hb, hname⟩ := h
  have hsome : (U_d.typeVars.findIdx? (fun b => b.name = a)).isSome = true := by
    rw [List.findIdx?_isSome, List.any_eq_true]
    exact ⟨b, hb, by simpa using hname⟩
  obtain ⟨j, hfind⟩ := Option.isSome_iff_exists.mp hsome
  have hj : j < U_d.typeVars.length := (List.findIdx?_eq_some_iff_findIdx_eq.mp hfind).1
  have hj' : j < υs.length := by omega
  exact ⟨j, hj', by simp [TypeDecl.tyArg, hfind, List.getElem?_eq_getElem hj']⟩

/-- **Type-only instantiation after a declaration instantiation.** -/
theorem Value.substTy_substDecl {U_d T_d : TypeDecl} {τs : List Value}
    (hτs : ∀ v ∈ τs, v.Closed) (τ : Value) :
    ∀ (βs : List (Option LftVar)) (υs : List Value),
      U_d.typeVars.length ≤ υs.length → τ.typeVars ⊆ U_d.boundTypeVars →
      (τ.substDecl U_d βs υs).substTy T_d τs
        = τ.substDecl U_d βs (υs.map (Value.substTy T_d τs)) := by
  apply Value.rec
    (motive_1 := fun τ => ∀ (βs : List (Option LftVar)) (υs : List Value),
      U_d.typeVars.length ≤ υs.length → τ.typeVars ⊆ U_d.boundTypeVars →
      (τ.substDecl U_d βs υs).substTy T_d τs
        = τ.substDecl U_d βs (υs.map (Value.substTy T_d τs)))
    (motive_2 := fun vs => ∀ (βs : List (Option LftVar)) (υs : List Value),
      U_d.typeVars.length ≤ υs.length →
      vs.foldl (fun acc τ => acc ∪ τ.typeVars) ∅ ⊆ U_d.boundTypeVars →
      (vs.map (Value.substDecl U_d βs υs)).map (Value.substTy T_d τs) =
        vs.map (Value.substDecl U_d βs (υs.map (Value.substTy T_d τs))))
    (t := τ)
  case lit | symbolic => intros; simp only [Value.substDecl, Value.substTy]
  case var =>
    intro a βs υs hυ ha
    have hmem : a ∈ U_d.boundTypeVars := ha (by simp [Value.typeVars])
    obtain ⟨j, hj, hfind⟩ := TypeDecl.tyArg_of_mem_boundTypeVars hmem hυ
    simp only [Value.substDecl, hfind, Option.getD_some, TypeDecl.tyArg_map', Option.map_some]
  case tuple =>
    intro vs ih βs υs hυ hsub
    simp only [Value.typeVars] at hsub
    simp only [Value.substDecl, Value.substTy, ih βs υs hυ hsub]
  case mutBorrow =>
    intro a τ_p τ_c ihp ihc βs υs hυ hsub
    simp only [Value.typeVars, Finset.union_subset_iff] at hsub
    simp only [Value.substDecl, Value.substTy, ihp βs υs hυ hsub.1, ihc βs υs hυ hsub.2]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih βs υs hυ hsub
    simp only [Value.typeVars] at hsub
    simp only [Value.substDecl, Value.substTy, ih βs υs hυ hsub]
  case box | bot =>
    intros
    rename_i ih βs υs hυ hsub
    simp only [Value.typeVars] at hsub
    simp only [Value.substDecl, Value.substTy, ih βs υs hυ hsub]
  case resBorrow =>
    intro _ _ _ _ ihp ihf βs υs hυ hsub
    simp only [Value.typeVars, Finset.union_subset_iff] at hsub
    simp only [Value.substDecl, Value.substTy, ihp βs υs hυ hsub.1, ihf βs υs hυ hsub.2]
  case resLoan =>
    intro _ _ _ _ _ ihp ihc ihf βs υs hυ hsub
    simp only [Value.typeVars, Finset.union_subset_iff] at hsub
    simp only [Value.substDecl, Value.substTy, ihp βs υs hυ hsub.1.1, ihc βs υs hυ hsub.1.2,
      ihf βs υs hυ hsub.2]
  case adt =>
    intro T as vs ih βs υs hυ hsub
    simp only [Value.typeVars] at hsub
    simp only [Value.substDecl, Value.substTy, ih βs υs hυ hsub]
  case cons =>
    intro T n vs υs' ihτ ihυ βs υs hυ hsub
    simp only [Value.typeVars, Finset.union_subset_iff] at hsub
    simp only [Value.substDecl, Value.substTy, ihτ βs υs hυ hsub.1, ihυ βs υs hυ hsub.2]
  case fnPtr =>
    intro n C vs τ ihs ih βs υs hυ hsub
    simp only [Value.typeVars, Finset.union_subset_iff] at hsub
    have hυ' : U_d.typeVars.length ≤ (υs.map (Value.shiftLft 0)).length := by simpa using hυ
    have hυs : (υs.map (Value.shiftLft 0)).map (Value.substTy T_d τs) =
        (υs.map (Value.substTy T_d τs)).map (Value.shiftLft 0) := by
      simp only [List.map_map, Function.comp_def, Value.substTy_shiftLft hτs]
    simp only [Value.substDecl, Value.substTy, ihs _ _ hυ' hsub.1, ih _ _ hυ' hsub.2, hυs]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ βs υs hυ hsub
    simp only [Value.typeVars, Finset.union_subset_iff] at hsub
    simp only [Value.substDecl, Value.substTy, ih₀ βs υs hυ hsub.1, ih₁ βs υs hυ hsub.2]
  case nil => intros; rfl
  case cons =>
    intro τ vs ih ihs βs υs hυ hsub
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨ih βs υs hυ (Values.typeVars_subset_of_mem' hsub (by simp)),
      ihs βs υs hυ (fun _ ha => hsub (Values.mem_foldl_typeVars'.mpr
        (Or.inr (by
          obtain ⟨v, hv, hva⟩ := Values.mem_foldl_typeVars'.mp ha |>.resolve_left
            (by simp)
          exact ⟨v, List.mem_cons_of_mem _ hv, hva⟩))))⟩

private theorem DeclCtx.WellFormed.ctor_typeVars' {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    (n : Nat) {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) :
    τ.typeVars ⊆ U_d.boundTypeVars := by
  refine ((hD.1 U U_d hd).1.1 (U_d.ctor n) ?_ τ hτ).2
  simp only [TypeDecl.ctor] at hτ ⊢
  cases hn : U_d.constructors[n]? with
  | none => rw [hn] at hτ; simp at hτ
  | some C => simpa using List.mem_of_getElem? hn

/-- **The instantiated field types commute with a type-only instantiation.** -/
theorem TypeDecl.fieldTypes_substTy {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {τs : List Value} (hτs : ∀ v ∈ τs, v.Closed)
    {U : String} {U_d : TypeDecl} {n : Nat}
    {βs : List (Option Lifetime)} {υs : List Value}
    (hd : D.HasTypeDecl U U_d) (hυ : U_d.typeVars.length ≤ υs.length) :
    (U_d.fieldTypes n βs υs).map (Value.substTy T_d τs) =
      U_d.fieldTypes n βs (υs.map (Value.substTy T_d τs)) := by
  unfold TypeDecl.fieldTypes
  rw [List.map_map]
  refine List.map_congr_left (fun τ hτ => ?_)
  exact Value.substTy_substDecl hτs τ _ υs hυ (hD.ctor_typeVars' hd n hτ)


theorem Value.substTy_openBody {T_d : TypeDecl} {τs : List Value}
    (hτs : ∀ v ∈ τs, v.Closed) (ws : List (Option Lifetime)) (τ : Value) :
    (τ.openBody ws).substTy T_d τs = (τ.substTy T_d τs).openBody ws :=
  Value.substTy_openLft hτs ws τ 0

/-- **Compatibility survives a type-only instantiation at closed arguments.**
    Unlike `Value.substDecl`, `Value.substTy` leaves the lifetimes unchanged, so
    it commutes with the openings of `Compat-FnPtr`, whatever lifetimes they
    use. -/
theorem Compat.substTy {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl}
    {τs : List Value} (hτs : ∀ v ∈ τs, v.Closed)
    {τ τ' : Value} (h : Compat D τ τ') (ha : τ.ArityOk D) :
    Compat D (τ.substTy T_d τs) (τ'.substTy T_d τs) := by
  revert ha
  induction h with
  | refl hv => subst hv; intro _; exact .refl rfl
  | literalValue hv₀ hv₁ =>
      subst hv₀; subst hv₁
      intro _
      simp only [Value.substTy, Literal.Val.toType]
      exact .literalValue rfl rfl
  | symbolic hv _ ih =>
      subst hv
      intro ha
      simp only [Value.substTy]
      exact .symbolic rfl (by simpa only [Value.substTy] using ih ha)
  | ifThenElse hv _ _ ih₀ ih₁ =>
      subst hv
      intro ha
      simp only [Value.substTy]
      exact .ifThenElse rfl (ih₀ ha.1) (ih₁ ha.2)
  | symm hsym ih => intro ha; exact .symm (ih ((Compat.arityOk_iff hD hsym).mpr ha))
  | trans h₀ _ ih₀ ih₁ =>
      intro ha
      exact .trans (ih₀ ha) (ih₁ ((Compat.arityOk_iff hD h₀).mp ha))
  | tuple hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substTy]
      exact .tuple rfl rfl (by simpa using hlen)
        (fun i hi => by
          simp only [List.getElem_map]
          exact ih i (by simpa using hi) (ha.get i (by simpa using hi)))
  | mutBorrow hv₀ hv₁ _ _ ihp ihc =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substTy]
      exact .mutBorrow rfl rfl (ihp ha.1) (ihc ha.2)
  | shrBorrow hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substTy]
      exact .shrBorrow rfl rfl (ih ha)
  | box hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substTy]
      exact .box rfl rfl (ih ha)
  | mutLoan hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [Value.substTy]
      exact .mutLoan rfl (ih ha)
  | shrLoan hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [Value.substTy]
      exact .shrLoan rfl (ih ha)
  | resLoan hv₀ _ _ _ ihpc ihcf ih =>
      subst hv₀
      intro ha
      simp only [Value.substTy]
      exact .resLoan rfl (ihpc ha.1) (ihcf ha.2.1) (ih ha.2.1)
  | resBorrow hv₀ _ ih =>
      subst hv₀
      intro ha
      simp only [Value.substTy]
      exact .resBorrow rfl (by simpa only [Value.substTy] using ih ⟨ha.2, ha.1⟩)
  | bot hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [Value.substTy]
      exact .bot rfl (ih ha)
  | adt hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substTy]
      obtain ⟨_, _, _, hargs⟩ := ha
      exact .adt rfl rfl hlenα (by simpa using hlen)
        (fun j hj => by
          simp only [List.getElem_map]
          exact ih j (by simpa using hj) (hargs.get j (by simpa using hj)))
  | @consAdt _ _ T U_d n as' ts ts' υs τf
      hv₀ hv₁ hd hlenα hlenArgs hargs hn hf hlenυ _ ihargs ih =>
      subst hv₀; subst hv₁; subst hf
      intro ha
      simp only [Value.substTy]
      obtain ⟨U_d', hd', hlenSource, hargsSource, hfieldsSource⟩ := ha
      have heq := hd.unique hd'
      subst U_d'
      have hlenτ : U_d.typeVars.length ≤ ts'.length := by omega
      refine .consAdt (τf := (U_d.fieldTypes n as' ts').map (Value.substTy T_d τs)) rfl rfl hd
        hlenα (by simpa using hlenArgs) ?_ hn ?_ ?_ ?_
      · intro j hj
        simp only [List.getElem_map]
        exact ihargs j (by simpa using hj) (hargsSource.get j (by simpa using hj))
      · exact (TypeDecl.fieldTypes_substTy hD hτs hd hlenτ).symm
      · simpa using hlenυ
      · intro k hk
        simp only [List.getElem_map]
        exact ih k (by simpa using hk) (hfieldsSource.get k (by simpa using hk))
  | @fnPtr _ _ n n' C C' τs₀ τs₀' τ₀ τ₀' γs γs' hv₀ hv₁ hγ hγ' hlen hC hC' _ _ ihs ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Value.substTy]
      refine .fnPtr (γs := γs) (γs' := γs') rfl rfl hγ hγ' (by simpa using hlen) hC hC'
        (fun k hk => ?_) ?_
      · simp only [List.getElem_map]
        rw [← Value.substTy_openBody hτs, ← Value.substTy_openBody hτs]
        exact ihs k (by simpa using hk)
          ((Value.ArityOk.openLft_iff _ _ 0).mpr (ha.1.get k (by simpa using hk)))
      · rw [← Value.substTy_openBody hτs, ← Value.substTy_openBody hτs]
        exact ih ((Value.ArityOk.openLft_iff _ _ 0).mpr ha.2)

/-- **Type-only instantiation preserves well-formed layouts.** A type well formed
    at the binders of `T_d` is well formed once its type variables are replaced
    by well-formed arguments; no lifetime is touched. -/
theorem Value.WellFormedLayout.substTy_of {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl}
    {Δ₁ Δ : TyVarCtx} {τs : List Value} (hlen : T_d.typeVars.length ≤ τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormedLayout D Δ)
    (hvar : ∀ a ∈ Δ₁.names, a ∈ T_d.boundTypeVars ∨ a ∈ Δ.names) :
    ∀ τ : Value, τ.WellFormedLayout D Δ₁ → (τ.substTy T_d τs).WellFormedLayout D Δ := by
  have hτs : ∀ v ∈ τs, v.Closed := fun v hv => (hargs v hv).closed
  have harity : ∀ {x : Value} {Δ' : TyVarCtx}, x.WellFormedLayout D Δ' → x.ArityOk D :=
    fun h => h.arityOk
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro _ _; simp [Value.substTy]
  case symbolic => intro _ _ _; simp [Value.substTy]
  case var =>
    intro a h
    rw [Value.WellFormedLayout.var_iff] at h
    rcases hvar a h with hmem | hmem
    · obtain ⟨j, hj, hfind⟩ := TypeDecl.tyArg_of_mem_boundTypeVars hmem hlen
      simp only [Value.substTy, hfind, Option.getD_some]
      exact hargs _ (List.getElem_mem hj)
    · cases hfind : T_d.tyArg τs a with
      | none => simpa [Value.substTy, hfind, Value.WellFormedLayout.var_iff] using hmem
      | some v =>
          simp only [Value.substTy, hfind, Option.getD_some]
          exact hargs _ (TypeDecl.tyArg_mem' hfind)
  case tuple =>
    intro vs ih h
    rw [Value.WellFormedLayout.tuple_iff] at h
    simp only [Value.substTy, Value.WellFormedLayout.tuple_iff, List.mem_map]
    rintro _ ⟨v, hv, rfl⟩
    exact ih v hv (h v hv)
  case mutBorrow =>
    intro α p c ihp ihc h
    rw [Value.WellFormedLayout.mutBorrow_iff] at h
    simp only [Value.substTy, Value.WellFormedLayout.mutBorrow_iff]
    exact ⟨Compat.substTy hD hτs h.1 (harity h.2.1), ihp h.2.1, ihc h.2.2.1, h.2.2.2⟩
  case shrBorrow =>
    intro α τ ih h
    rw [Value.WellFormedLayout.shrBorrow_iff] at h
    simp only [Value.substTy, Value.WellFormedLayout.shrBorrow_iff]
    exact ⟨ih h.1, h.2⟩
  case mutLoan =>
    intro α τ ih h
    rw [Value.WellFormedLayout.mutLoan_iff] at h
    simp only [Value.substTy, Value.WellFormedLayout.mutLoan_iff]
    exact ⟨ih h.1, h.2⟩
  case shrLoan =>
    intro α τ ih h
    rw [Value.WellFormedLayout.shrLoan_iff] at h
    simp only [Value.substTy, Value.WellFormedLayout.shrLoan_iff]
    exact ⟨ih h.1, h.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf h
    rw [Value.WellFormedLayout.resLoan_iff] at h
    simp only [Value.substTy, Value.WellFormedLayout.resLoan_iff]
    exact ⟨Compat.substTy hD hτs h.1 (harity h.2.2.1),
      Compat.substTy hD hτs h.2.1 (harity h.2.2.1), ihp h.2.2.1, ihc h.2.2.2.1,
      ihf h.2.2.2.2.1, h.2.2.2.2.2⟩
  case resBorrow =>
    intro α p β f ihp ihf h
    rw [Value.WellFormedLayout.resBorrow_iff] at h
    simp only [Value.substTy, Value.WellFormedLayout.resBorrow_iff]
    exact ⟨Compat.substTy hD hτs h.1 (harity h.2.1), ihp h.2.1, ihf h.2.2.1, h.2.2.2⟩
  case box =>
    intro τ ih h
    rw [Value.WellFormedLayout.box_iff] at h
    simpa only [Value.substTy, Value.WellFormedLayout.box_iff] using ih h
  case bot =>
    intro τ ih h
    rw [Value.WellFormedLayout.bot_iff] at h
    simpa only [Value.substTy, Value.WellFormedLayout.bot_iff] using ih h
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ h
    rw [Value.WellFormedLayout.ifThenElse_iff] at h
    simp only [Value.substTy, Value.WellFormedLayout.ifThenElse_iff]
    exact ⟨Compat.substTy hD hτs h.1 (harity h.2.1), ih₀ h.2.1, ih₁ h.2.2⟩
  case adt =>
    intro U βs vs ih h
    rw [Value.WellFormedLayout.adt_iff] at h
    obtain ⟨⟨U_d, hd, hlenβ, hlenv⟩, hvs, hβs⟩ := h
    simp only [Value.substTy]
    refine Value.WellFormedLayout.adt_iff.mpr ⟨⟨U_d, hd, hlenβ, by simpa using hlenv⟩, ?_, hβs⟩
    simp only [List.mem_map]
    rintro _ ⟨v, hv, rfl⟩
    exact ih v hv (hvs v hv)
  case cons =>
    intro U n vs us ihv ihu h
    rw [Value.WellFormedLayout.cons_iff] at h
    obtain ⟨hvs, ⟨U_d, hd, hlenv, hn, hlenF, hfields⟩, hus⟩ := h
    have hvsA : Values.ArityOk D vs := Values.ArityOk.of_forall (fun v hv => harity (hvs v hv))
    have hmap : (U_d.fieldTypes n (List.replicate U_d.lifetimes.length none) vs).map
          (Value.substTy T_d τs) =
        U_d.fieldTypes n (List.replicate U_d.lifetimes.length none)
          (vs.map (Value.substTy T_d τs)) :=
      TypeDecl.fieldTypes_substTy hD hτs hd (le_of_eq hlenv)
    simp only [Value.substTy]
    refine Value.WellFormedLayout.cons_iff.mpr ⟨?_, ⟨U_d, hd, by simpa using hlenv, hn, ?_, ?_⟩, ?_⟩
    · simp only [List.mem_map]
      rintro _ ⟨v, hv, rfl⟩
      exact ihv v hv (hvs v hv)
    · rw [← hmap]; simpa using hlenF
    · simp only [← hmap, List.getElem_map, List.length_map]
      intro k hk hk'
      exact Compat.substTy hD hτs (hfields k hk (by simpa using hk'))
        ((TypeDecl.fieldTypes_arityOk hD hd hvsA).get k hk)
    · simp only [List.mem_map]
      rintro _ ⟨u, hu, rfl⟩
      exact ihu u hu (hus u hu)
  case fnPtr =>
    intro n C vs τ _ _ ihopen h
    rw [Value.WellFormedLayout.fnPtr_iff] at h
    obtain ⟨βs, hβ, hC, hvs, hτ⟩ := h
    simp only [Value.substTy]
    refine Value.WellFormedLayout.fnPtr_iff.mpr ⟨βs, hβ, hC, ?_, ?_⟩
    · simp only [List.mem_map]
      rintro _ ⟨v, hv, rfl⟩
      rw [← Value.substTy_openBody hτs]
      exact (ihopen 0 (βs.map some)).1 v hv (hvs v hv)
    · rw [← Value.substTy_openBody hτs]
      exact (ihopen 0 (βs.map some)).2 hτ


private theorem findIdx?_map_nodup {α β : Type} [DecidableEq β] (f : α → β) :
    ∀ {xs : List α}, (xs.map f).Nodup → ∀ {l : Nat} (hl : l < xs.length),
      xs.findIdx? (fun b => f b = f (xs[l]'hl)) = some l := by
  intro xs
  induction xs with
  | nil => intro _ l hl; simp at hl
  | cons x xs ih =>
      intro hnd l hl
      simp only [List.map_cons, List.nodup_cons] at hnd
      cases l with
      | zero => simp [List.findIdx?_cons]
      | succ l =>
          have hl' : l < xs.length := by simpa using hl
          have hne : ¬ (f x = f (xs[l]'hl')) := fun heq =>
            hnd.1 (by rw [heq]; exact List.mem_map_of_mem (List.getElem_mem hl'))
          show List.findIdx? (fun b => f b = f (xs[l]'hl')) (x :: xs) = some (l + 1)
          simp only [List.findIdx?_cons, decide_eq_true_eq, if_neg hne,
            ih hnd.2 hl']
          rfl

/-- Under distinct binder names, the by-name lifetime lookup is the positional
    one. -/
theorem TypeDecl.lftArg_getElem {L : Type} {T_d : TypeDecl}
    (hnd : (T_d.lifetimes.map LftBinder.name).Nodup)
    {αs : List (Option L)} {l : Nat} (hl : l < T_d.lifetimes.length) :
    T_d.lftArg αs (T_d.lifetimes[l]).name = (αs[l]?).getD none := by
  simp only [TypeDecl.lftArg, findIdx?_map_nodup LftBinder.name hnd hl]

/-- Under distinct binder names, the by-name type-argument lookup is the
    positional one. -/
theorem TypeDecl.tyArg_getElem {T_d : TypeDecl}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    {τs : List Value} {j : Nat} (hj : j < T_d.typeVars.length) :
    T_d.tyArg τs (T_d.typeVars[j]).name = τs[j]? := by
  simp only [TypeDecl.tyArg, findIdx?_map_nodup TyVarBinder.name hnd hj]

/-- The instantiations of the `Callable` type variables of `Δ(T_d)` at positional
    `callable` arguments are `callable`. -/
theorem TypeDecl.tyArg_callableShape_of_positional {D : DeclCtx} {Δ : TyVarCtx}
    {T_d : TypeDecl} (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup) {τs : List Value}
    (hlen : T_d.typeVars.length ≤ τs.length)
    (h : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      τs[j].Callable D Δ) :
    ∀ a, TyVarCallable T_d.tyVarCtx a →
      ((T_d.tyArg τs a).getD (.var a)).Callable D Δ := by
  intro a ha
  simp only [TyVarCallable, TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at ha
  rcases ha with ⟨_, _, _, _, _, heq⟩ | ⟨_, _, _, heq⟩ | ⟨i, hi, hci, heq⟩
  · exact absurd heq (by simp)
  · exact absurd heq (by simp)
  injection heq with hname
  subst hname
  have hlt : i < τs.length := by omega
  rw [TypeDecl.tyArg_getElem hnd hi, List.getElem?_eq_getElem hlt, Option.getD_some]
  exact h i hlt hci

/-- `callable` survives a type-only instantiation whose instantiations of
    the `Callable` type variables are `callable`. -/
theorem Value.Callable.substTy {D : DeclCtx} {T_d : TypeDecl} {Δ₁ Δ : TyVarCtx}
    {τs : List Value} (hτs : ∀ v ∈ τs, v.Closed)
    (hcall : ∀ a, TyVarCallable Δ₁ a →
      ((T_d.tyArg τs a).getD (.var a)).Callable D Δ)
    {x : Value} (h : x.Callable D Δ₁) :
    (x.substTy T_d τs).Callable D Δ := by
  induction h with
  | lit he => subst he; simp only [Value.substTy]; exact .lit rfl
  | var he hv => subst he; simp only [Value.substTy]; exact (hcall _ hv)
  | tuple he _ ih =>
      subst he
      simp only [Value.substTy]
      exact .tuple rfl (fun i hi => by
        simpa only [List.getElem_map] using ih i (by simpa using hi))
  | mutBorrow he _ _ ihp ihc =>
      subst he
      simp only [Value.substTy]
      exact .mutBorrow rfl ihp ihc
  | shrBorrow he _ ih =>
      subst he
      simp only [Value.substTy]
      exact .shrBorrow rfl ih
  | box he _ ih =>
      subst he
      simp only [Value.substTy]
      exact .box rfl ih
  | adt he hd hc _ ih =>
      subst he
      simp only [Value.substTy]
      exact .adt rfl hd hc (fun j hj => by
        simpa only [List.getElem_map] using ih j (by simpa using hj))
  | cons he _ ih =>
      subst he
      simp only [Value.substTy]
      exact .cons rfl (fun k hk => by
        simpa only [List.getElem_map] using ih k (by simpa using hk))
  | @fnPtr v n C vs τ βs he hfr _ _ ihs ih =>
      subst he
      simp only [Value.substTy]
      apply Value.Callable.fnPtr_of_open
      intro βs' hβs'
      have hlen : βs.length = βs'.length := hfr.1.trans hβs'.symm
      refine ⟨fun k hk => ?_, ?_⟩
      · have hk' : k < vs.length := by simpa using hk
        have h₁ := ihs k hk'
        rw [Value.substTy_openBody hτs] at h₁
        simp only [List.getElem_map]
        exact Value.Callable.reopen hlen h₁
      · have h₁ := ih
        rw [Value.substTy_openBody hτs] at h₁
        exact Value.Callable.reopen hlen h₁

/-- The `callable` part of well-formedness survives a type-only
    instantiation by arguments satisfying it, whose instantiations of the
    `Callable` type variables are `callable`. -/
theorem Value.WellFormedCS.substTy {D : DeclCtx} {T_d : TypeDecl} {Δ₁ Δ : TyVarCtx}
    {τs : List Value} (hτs : ∀ v ∈ τs, v.Closed) (hargs : ∀ v ∈ τs, v.WellFormedCS D Δ)
    (hcall : ∀ a, TyVarCallable Δ₁ a →
      ((T_d.tyArg τs a).getD (.var a)).Callable D Δ) :
    ∀ τ : Value, τ.WellFormedCS D Δ₁ → (τ.substTy T_d τs).WellFormedCS D Δ := by
  intro τ
  induction τ using Value.induct_open with
  | lit l => intro _; simp [Value.substTy]
  | symbolic s l => intro _; simp [Value.substTy]
  | bot τ ih =>
      intro h
      simp only [Value.substTy, Value.WellFormedCS.bot_iff] at h ⊢
      exact ih h
  | var a =>
      intro _
      cases hfind : T_d.tyArg τs a with
      | none => simp [Value.substTy, hfind]
      | some v =>
          simp only [Value.substTy, hfind, Option.getD_some]
          exact hargs _ (TypeDecl.tyArg_mem' hfind)
  | tuple vs ih =>
      intro h
      simp only [Value.substTy, Value.WellFormedCS.tuple_iff, List.forall_mem_map] at h ⊢
      exact fun v hv => ih v hv (h v hv)
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [Value.substTy, Value.WellFormedCS.mutBorrow_iff] at h ⊢
      exact ⟨ihp h.1, ihc h.2⟩
  | shrBorrow α v ih =>
      intro h
      simp only [Value.substTy, Value.WellFormedCS.shrBorrow_iff] at h ⊢
      exact ih h
  | mutLoan α v ih =>
      intro h
      simp only [Value.substTy, Value.WellFormedCS.mutLoan_iff] at h ⊢
      exact ih h
  | shrLoan α v ih =>
      intro h
      simp only [Value.substTy, Value.WellFormedCS.shrLoan_iff] at h ⊢
      exact ih h
  | box v ih =>
      intro h
      simp only [Value.substTy, Value.WellFormedCS.box_iff] at h ⊢
      exact ih h
  | resBorrow α p β f ihp ihf =>
      intro h
      simp only [Value.substTy, Value.WellFormedCS.resBorrow_iff] at h ⊢
      exact ⟨ihp h.1, ihf h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [Value.substTy, Value.WellFormedCS.resLoan_iff] at h ⊢
      exact ⟨ihp h.1, ihc h.2.1, ihf h.2.2⟩
  | ifThenElse s a b iha ihb =>
      intro h
      simp only [Value.substTy, Value.WellFormedCS.ifThenElse_iff] at h ⊢
      exact ⟨iha h.1, ihb h.2⟩
  | cons U n vs us ihv ihu =>
      intro h
      simp only [Value.substTy, Value.WellFormedCS.cons_iff, List.forall_mem_map] at h ⊢
      exact ⟨fun v hv => ihv v hv (h.1 v hv), fun u hu => ihu u hu (h.2 u hu)⟩
  | adt U βs vs ih =>
      intro h
      rw [Value.WellFormedCS.adt_iff] at h
      simp only [Value.substTy]
      rw [Value.WellFormedCS.adt_iff]
      refine ⟨fun U_d hd j hj hcj => ?_, ?_⟩
      · have hj' : j < vs.length := by simpa using hj
        simp only [List.getElem_map]
        exact Value.Callable.substTy hτs hcall (h.1 U_d hd j hj' hcj)
      · simp only [List.forall_mem_map]
        exact fun v hv => ih v hv (h.2 v hv)
  | fnPtr n C vs τ _ _ ihopen =>
      intro h
      rw [Value.WellFormedCS.fnPtr_iff] at h
      obtain ⟨hcs, hβ⟩ := h
      have hcs' := Value.Callable.substTy hτs hcall hcs
      simp only [Value.substTy] at hcs' ⊢
      rw [Value.WellFormedCS.fnPtr_iff]
      refine ⟨hcs', fun βs hβlen => ⟨fun v' hv' => ?_, ?_⟩⟩
      · obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hv'
        rw [← Value.substTy_openBody hτs]
        exact (ihopen 0 (βs.map some)).1 v hv ((hβ βs hβlen).1 v hv)
      · rw [← Value.substTy_openBody hτs]
        exact (ihopen 0 (βs.map some)).2 (hβ βs hβlen).2

/-- **Type-only instantiation preserves well-formedness**, at well-formed
    arguments whose instantiations of the `Callable` type variables of `Δ₁` are
    `callable`. -/
theorem Value.WellFormed.substTy_of {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl}
    {Δ₁ Δ : TyVarCtx} {τs : List Value} (hlen : T_d.typeVars.length ≤ τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ)
    (hvar : ∀ a ∈ Δ₁.names, a ∈ T_d.boundTypeVars ∨ a ∈ Δ.names)
    (hcall : ∀ a, TyVarCallable Δ₁ a →
      ((T_d.tyArg τs a).getD (.var a)).Callable D Δ) :
    ∀ τ : Value, τ.WellFormed D Δ₁ → (τ.substTy T_d τs).WellFormed D Δ := fun τ h =>
  Value.WellFormed.iff_layout_CS.mpr
    ⟨Value.WellFormedLayout.substTy_of hD hlen (fun v hv => (hargs v hv).toLayout) hvar τ
        h.toLayout,
      Value.WellFormedCS.substTy (fun v hv => (hargs v hv).closed _)
        (fun v hv => (hargs v hv).toCS) hcall τ h.toCS⟩

theorem Value.WellFormedLayout.substTy {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl}
    {Δ : TyVarCtx} {τs : List Value} (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormedLayout D Δ) :
    ∀ τ : Value, τ.WellFormedLayout D T_d.boundTyVarCtx → (τ.substTy T_d τs).WellFormedLayout D Δ :=
  Value.WellFormedLayout.substTy_of hD (le_of_eq hlen) hargs
    (fun a ha => Or.inl (by simpa [TypeDecl.boundTyVarCtx] using ha))

theorem Value.WellFormed.substTy {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl}
    {Δ : TyVarCtx} {τs : List Value} (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) :
    ∀ τ : Value, τ.WellFormed D T_d.boundTyVarCtx → (τ.substTy T_d τs).WellFormed D Δ :=
  Value.WellFormed.substTy_of hD (le_of_eq hlen) hargs
    (fun a ha => Or.inl (by simpa [TypeDecl.boundTyVarCtx] using ha))
    (fun a ha => absurd ha (by simp [TyVarCallable, TypeDecl.boundTyVarCtx]))

/-- Well-formed layouts are monotone in the names of the type-variable context. -/
theorem Value.WellFormedLayout.names_mono {D : DeclCtx} {Δ Δ' : TyVarCtx}
    (hn : Δ.names ⊆ Δ'.names) : ∀ v : Value, v.WellFormedLayout D Δ → v.WellFormedLayout D Δ' := by
  refine Value.induct_open ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intros; simp only [Value.WellFormedLayout.lit_iff]
  case var => intro a h; rw [Value.WellFormedLayout.var_iff] at h ⊢; exact hn h
  case symbolic => intros; simp only [Value.WellFormedLayout.symbolic_iff]
  case tuple =>
    intro τs ih h
    simp only [Value.WellFormedLayout.tuple_iff] at h ⊢
    exact fun τ hτ => ih τ hτ (h τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc h
    simp only [Value.WellFormedLayout.mutBorrow_iff] at h ⊢
    exact ⟨h.1, ihp h.2.1, ihc h.2.2.1, h.2.2.2⟩
  case shrBorrow =>
    intro α τ ih h
    simp only [Value.WellFormedLayout.shrBorrow_iff] at h ⊢
    exact ⟨ih h.1, h.2⟩
  case mutLoan =>
    intro α τ ih h
    simp only [Value.WellFormedLayout.mutLoan_iff] at h ⊢
    exact ⟨ih h.1, h.2⟩
  case shrLoan =>
    intro α τ ih h
    simp only [Value.WellFormedLayout.shrLoan_iff] at h ⊢
    exact ⟨ih h.1, h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf h
    simp only [Value.WellFormedLayout.resLoan_iff] at h ⊢
    exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2.1, h.2.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf h
    simp only [Value.WellFormedLayout.resBorrow_iff] at h ⊢
    exact ⟨h.1, ihp h.2.1, ihf h.2.2.1, h.2.2.2⟩
  case box =>
    intro τ ih h
    simp only [Value.WellFormedLayout.box_iff] at h ⊢
    exact ih h
  case bot =>
    intro τ ih h
    simp only [Value.WellFormedLayout.bot_iff] at h ⊢
    exact ih h
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ h
    simp only [Value.WellFormedLayout.ifThenElse_iff] at h ⊢
    exact ⟨h.1, ih₀ h.2.1, ih₁ h.2.2⟩
  case adt =>
    intro T αs τs ih h
    simp only [Value.WellFormedLayout.adt_iff] at h ⊢
    exact ⟨h.1, fun τ hτ => ih τ hτ (h.2.1 τ hτ), h.2.2⟩
  case cons =>
    intro T n τs υs ihτ ihυ h
    simp only [Value.WellFormedLayout.cons_iff] at h ⊢
    exact ⟨fun τ hτ => ihτ τ hτ (h.1 τ hτ), h.2.1, fun υ hυ => ihυ υ hυ (h.2.2 υ hυ)⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop h
    simp only [Value.WellFormedLayout.fnPtr_iff] at h ⊢
    obtain ⟨βs, hβ, hC, hτs, hτ⟩ := h
    exact ⟨βs, hβ, hC, fun τ' hτ' => (ihop 0 (βs.map some)).1 τ' hτ' (hτs τ' hτ'),
      (ihop 0 (βs.map some)).2 hτ⟩


/-- A type well formed at `Δ(T_d)` is a well-formed layout at the bare binders of
    `T_d`. -/
theorem Value.WellFormed.toLayoutBound {D : DeclCtx} {T_d : TypeDecl} {τ : Value}
    (h : τ.WellFormed D T_d.tyVarCtx) : τ.WellFormedLayout D T_d.boundTyVarCtx :=
  Value.WellFormedLayout.names_mono (Δ := T_d.tyVarCtx) (Δ' := T_d.boundTyVarCtx)
    (fun _ h => h) τ h.toLayout

/-- A well-formed layout at `Δ(T_d)` is one at the bare binders of `T_d`. -/
theorem Value.WellFormedLayout.toBound {D : DeclCtx} {T_d : TypeDecl} {τ : Value}
    (h : τ.WellFormedLayout D T_d.tyVarCtx) : τ.WellFormedLayout D T_d.boundTyVarCtx :=
  Value.WellFormedLayout.names_mono (Δ := T_d.tyVarCtx) (Δ' := T_d.boundTyVarCtx)
    (fun _ h => h) τ h

/-- Every declared field type of every constructor is a well-formed layout at
    the bare binders of the declaration. -/
theorem DeclCtx.WellFormed.ctor_wellFormedLayout {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    (n : Nat) {τ : Value} (hτ : τ ∈ (U_d.ctor n).fields) :
    τ.WellFormedLayout D U_d.boundTyVarCtx :=
  Value.WellFormedLayout.names_mono (Δ := U_d.tyVarCtx) (Δ' := U_d.boundTyVarCtx)
    (fun _ h => h) τ (hD.ctor_wellFormed hd n hτ).toLayout

/-- Well-formedness is monotone in the type-variable context. -/
theorem Value.WellFormed.names_mono {D : DeclCtx} {Δ Δ' : TyVarCtx}
    (hn : Δ.names ⊆ Δ'.names) (hcl : ∀ a, TyVarCallable Δ a → TyVarCallable Δ' a) :
    ∀ v : Value, v.WellFormed D Δ → v.WellFormed D Δ' := fun v h =>
  Value.WellFormed.iff_layout_CS.mpr
    ⟨Value.WellFormedLayout.names_mono hn v h.toLayout, h.toCS.tyVar_mono hcl v⟩

/-! #### Lifetime erasure -/

/-- An erased lifetime is `∅` exactly when the lifetime is not bound. -/
theorem LftVar.closed_iff_eraseFree {a : Option LftVar} :
    LftVar.ClosedIn [] a ↔ LftVar.mapFree (fun _ => none) a = none := by
  rcases a with _ | ⟨α⟩ | b
  · simp [LftVar.mapFree, LftVar.ofOpt]
  · simp [LftVar.mapFree, LftVar.ofOpt]
  · simp [LftVar.mapFree]

/-- Lifetimes with the same erasure are closed together. -/
theorem LftVar.closed_of_eraseFree_eq {a a' : Option LftVar}
    (h : LftVar.mapFree (fun _ => none) a' = LftVar.mapFree (fun _ => none) a)
    (ha : LftVar.ClosedIn [] a) : LftVar.ClosedIn [] a' := by
  rw [LftVar.closed_iff_eraseFree] at ha ⊢
  rw [h, ha]

/-- A closed lifetime of a type is a coerced optional free lifetime (in the
    form produced by the elaboration of the rules). -/
theorem LftVar.LC_nil_exists_bind {a : Option LftVar} (h : LftVar.ClosedIn [] a) :
    ∃ a' : Option Lifetime, a = (a' >>= fun β => pure (LftVar.free β)) := by
  obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists h
  exact ⟨a', (LftVar.monadLift_eq_ofOpt a').symm⟩

/-- Two lists with the same image agree pointwise on the image. -/
theorem List.map_eq_map_pointwise {α β : Type} {f : α → β} {xs ys : List α}
    (h : xs.map f = ys.map f) :
    xs.length = ys.length ∧ ∀ i (hi : i < xs.length) (hj : i < ys.length), f xs[i] = f ys[i] := by
  have hlen : xs.length = ys.length := by simpa using congrArg List.length h
  refine ⟨hlen, fun i hi hj => ?_⟩
  have := congrArg (fun l => l[i]?) h
  simpa [List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using this

/-- Erasing commutes with opening (the opening lifetimes are erased too). -/
theorem Value.eraseFree_openBody (ws : List (Option Lifetime)) (τ : Value) :
    (τ.openBody ws).eraseFree = τ.eraseFree.openBody (ws.map (fun _ => none)) :=
  Value.mapOptLifetimes_openLft _ ws τ 0

/-- The closedness of the opened constraints of a function pointer only depends
    on their erasure. -/
theorem LftVarConstraint.closed_openBody_of_eraseFree_eq {C C' : List LftVarConstraint}
    {ws : List (Option Lifetime)}
    (h : LftVarConstraint.mapFree (fun _ => none) C' = LftVarConstraint.mapFree (fun _ => none) C)
    (hC : LftVarConstraint.Closed (LftVarConstraint.openBody ws C)) :
    LftVarConstraint.Closed (LftVarConstraint.openBody ws C') := by
  unfold LftVarConstraint.openBody at hC ⊢
  rw [← LftVarConstraint.closed_openLft_mapFree (fun _ => none), h,
    LftVarConstraint.closed_openLft_mapFree]
  exact hC

/-- **A well-formed layout is compatible with every value of the same lifetime
    erasure.** Compatibility relates arbitrary free lifetimes; the only rules
    comparing values themselves are reflexivity, which the well-formedness of
    the source replaces by the structural rules, and the constructor rule,
    which goes through the declared field types at the source's own arguments.
    No lifetime of a function-pointer opening matters: both sides are opened at
    the witness of the source's well-formedness. -/
theorem Value.WellFormedLayout.compat_of_eraseFree {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {X : Value}, X.WellFormedLayout D Δ → ∀ {Y : Value}, Y.eraseFree = X.eraseFree →
      Compat D X Y := by
  intro X
  induction X using Value.induct_open with
  | lit l =>
      intro _ Y heq
      cases Y with
      | lit l' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.lit.injEq] at heq
          subst heq; exact .refl rfl
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | var a =>
      intro _ Y heq
      cases Y with
      | var a' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.var.injEq] at heq
          subst heq; exact .refl rfl
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | symbolic s l =>
      intro _ Y heq
      cases Y with
      | symbolic s' l' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.symbolic.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact .refl rfl
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | tuple τs ih =>
      intro h Y heq
      rw [Value.WellFormedLayout.tuple_iff] at h
      cases Y with
      | tuple τs' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.tuple.injEq] at heq
          obtain ⟨hlen, hpt⟩ := List.map_eq_map_pointwise heq
          exact .tuple rfl rfl hlen.symm (fun i hi =>
            ih _ (List.getElem_mem hi) (h _ (List.getElem_mem hi))
              (hpt i (by omega) hi))
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | mutBorrow α p c ihp ihc =>
      intro h Y heq
      rw [Value.WellFormedLayout.mutBorrow_iff] at h
      obtain ⟨_, hp, hc, hα⟩ := h
      cases Y with
      | mutBorrow α' p' c' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.mutBorrow.injEq] at heq
          obtain ⟨hα', hp', hc'⟩ := heq
          obtain ⟨a, rfl⟩ := LftVar.LC_nil_exists_bind hα
          obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists_bind (LftVar.closed_of_eraseFree_eq hα' hα)
          exact .mutBorrow rfl rfl (ihp hp hp') (ihc hc hc')
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | shrBorrow α τ ih =>
      intro h Y heq
      rw [Value.WellFormedLayout.shrBorrow_iff] at h
      cases Y with
      | shrBorrow α' τ' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.shrBorrow.injEq] at heq
          obtain ⟨a, rfl⟩ := LftVar.LC_nil_exists_bind h.2
          obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists_bind (LftVar.closed_of_eraseFree_eq heq.1 h.2)
          exact .shrBorrow rfl rfl (ih h.1 heq.2)
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | mutLoan α τ ih =>
      intro h Y heq
      rw [Value.WellFormedLayout.mutLoan_iff] at h
      cases Y with
      | mutLoan α' τ' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.mutLoan.injEq] at heq
          obtain ⟨a, rfl⟩ := LftVar.LC_nil_exists_bind h.2
          obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists_bind (LftVar.closed_of_eraseFree_eq heq.1 h.2)
          exact .mutLoan rfl ((ih h.1 heq.2).trans (Compat.mutLoan rfl (.refl rfl)).symm)
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | shrLoan α τ ih =>
      intro h Y heq
      rw [Value.WellFormedLayout.shrLoan_iff] at h
      cases Y with
      | shrLoan α' τ' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.shrLoan.injEq] at heq
          obtain ⟨a, rfl⟩ := LftVar.LC_nil_exists_bind h.2
          obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists_bind (LftVar.closed_of_eraseFree_eq heq.1 h.2)
          exact .shrLoan rfl ((ih h.1 heq.2).trans (Compat.shrLoan rfl (.refl rfl)).symm)
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | resBorrow α p β f ihp ihf =>
      intro h Y heq
      rw [Value.WellFormedLayout.resBorrow_iff] at h
      obtain ⟨_, hp, hf, hα, hβ⟩ := h
      cases Y with
      | resBorrow α' p' β' f' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.resBorrow.injEq] at heq
          obtain ⟨hα', hp', hβ', hf'⟩ := heq
          obtain ⟨a, rfl⟩ := LftVar.LC_nil_exists_bind hα
          obtain ⟨b, rfl⟩ := LftVar.LC_nil_exists_bind hβ
          obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists_bind (LftVar.closed_of_eraseFree_eq hα' hα)
          obtain ⟨b', rfl⟩ := LftVar.LC_nil_exists_bind (LftVar.closed_of_eraseFree_eq hβ' hβ)
          exact .resBorrow rfl ((Compat.mutBorrow rfl rfl (ihf hf hf') (ihp hp hp')).trans
            (Compat.resBorrow rfl (.refl rfl)).symm)
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | resLoan α p c β f ihp ihc ihf =>
      intro h Y heq
      rw [Value.WellFormedLayout.resLoan_iff] at h
      obtain ⟨hpc, hpf, hp, hc, hf, hα, hβ⟩ := h
      cases Y with
      | resLoan α' p' c' β' f' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.resLoan.injEq] at heq
          obtain ⟨hα', hp', hc', hβ', hf'⟩ := heq
          obtain ⟨a, rfl⟩ := LftVar.LC_nil_exists_bind hα
          obtain ⟨b, rfl⟩ := LftVar.LC_nil_exists_bind hβ
          obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists_bind (LftVar.closed_of_eraseFree_eq hα' hα)
          obtain ⟨b', rfl⟩ := LftVar.LC_nil_exists_bind (LftVar.closed_of_eraseFree_eq hβ' hβ)
          have hpp := ihp hp hp'
          have hcc := ihc hc hc'
          have hff := ihf hf hf'
          exact (Compat.resLoan rfl hpc (hpc.symm.trans hpf) hcc).trans
            (Compat.resLoan rfl (hpp.symm.trans (hpc.trans hcc))
              (hcc.symm.trans (hpc.symm.trans (hpf.trans hff))) (.refl rfl)).symm
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | box τ ih =>
      intro h Y heq
      rw [Value.WellFormedLayout.box_iff] at h
      cases Y with
      | box τ' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.box.injEq] at heq
          exact .box rfl rfl (ih h heq)
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | bot τ ih =>
      intro h Y heq
      rw [Value.WellFormedLayout.bot_iff] at h
      cases Y with
      | bot τ' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.bot.injEq] at heq
          exact .bot rfl ((ih h heq).trans (Compat.bot rfl (.refl rfl)).symm)
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h Y heq
      rw [Value.WellFormedLayout.ifThenElse_iff] at h
      obtain ⟨h01, h₀, h₁⟩ := h
      cases Y with
      | ifThenElse s' τ₀' τ₁' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.ifThenElse.injEq] at heq
          obtain ⟨rfl, he₀, he₁⟩ := heq
          have hc₀ := ih₀ h₀ he₀
          have hc₁ := ih₁ h₁ he₁
          exact (Compat.ifThenElse rfl hc₀ (h01.symm.trans hc₀)).trans
            (Compat.ifThenElse rfl (.refl rfl) (hc₁.symm.trans (h01.symm.trans hc₀))).symm
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | adt T αs τs ih =>
      intro h Y heq
      rw [Value.WellFormedLayout.adt_iff] at h
      obtain ⟨_, hτs, hαs⟩ := h
      cases Y with
      | adt T' αs' τs' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.adt.injEq] at heq
          obtain ⟨rfl, hα', hτ'⟩ := heq
          obtain ⟨hlenα, hptα⟩ := List.map_eq_map_pointwise hα'
          obtain ⟨hlen, hpt⟩ := List.map_eq_map_pointwise hτ'
          have hαs' : ∀ α ∈ αs', LftVar.ClosedIn [] α := by
            intro α hα
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hα
            exact LftVar.closed_of_eraseFree_eq (hptα i hi (by omega))
              (hαs _ (List.getElem_mem (by omega)))
          rw [← LftVar.map_ofOpt_toFree?_of_closed hαs, ← LftVar.map_ofOpt_toFree?_of_closed hαs']
          exact .adt rfl rfl (by simp [hlenα]) hlen.symm (fun j hj =>
            ih _ (List.getElem_mem hj) (hτs _ (List.getElem_mem hj))
              (hpt j (by omega) hj))
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | cons T n τs υs ihτ ihυ =>
      intro h Y heq
      rw [Value.WellFormedLayout.cons_iff] at h
      obtain ⟨hτs, ⟨T_d, hd, hlenτ, hn, hlenF, hcomp⟩, hυs⟩ := h
      cases Y with
      | cons T' n' τs' υs' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.cons.injEq] at heq
          obtain ⟨rfl, rfl, hτ', hυ'⟩ := heq
          obtain ⟨hlτ, hpτ⟩ := List.map_eq_map_pointwise hτ'
          obtain ⟨hlυ, hpυ⟩ := List.map_eq_map_pointwise hυ'
          have hτc : ∀ j (hj : j < τs.length) (hj' : j < τs'.length), Compat D τs[j] τs'[j] :=
            fun j hj hj' => ihτ _ (List.getElem_mem hj) (hτs _ (List.getElem_mem hj))
              (hpτ j hj' hj)
          have hυc : ∀ k (hk : k < υs.length) (hk' : k < υs'.length), Compat D υs[k] υs'[k] :=
            fun k hk hk' => ihυ _ (List.getElem_mem hk) (hυs _ (List.getElem_mem hk))
              (hpυ k hk' hk)
          have hX : Compat D (.cons _ _ τs υs)
              (.adt _ ((List.replicate T_d.lifetimes.length none).map LftVar.ofOpt) τs) :=
            .consAdt rfl rfl hd (by simp) rfl (fun _ _ => .refl rfl) hn rfl hlenF.symm
              (fun k hk => (hcomp k (by omega) hk).symm)
          have hY : Compat D (.cons _ _ τs' υs')
              (.adt _ ((List.replicate T_d.lifetimes.length none).map LftVar.ofOpt) τs) :=
            .consAdt rfl rfl hd (by simp) hlτ (fun j hj => (hτc j (by omega) hj).symm) hn rfl
              (by omega) (fun k hk =>
                (hυc k (by omega) hk).symm.trans (hcomp k (by omega) (by omega)).symm)
          exact hX.trans hY.symm
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | fnPtr n C τs τ _ _ ihopen =>
      intro h Y heq
      rw [Value.WellFormedLayout.fnPtr_iff] at h
      obtain ⟨βs, hβ, hC, hτs, hτ⟩ := h
      cases Y with
      | fnPtr n' C' τs' τ' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.fnPtr.injEq] at heq
          obtain ⟨rfl, hC', hτs', hτ'⟩ := heq
          obtain ⟨hlen, hpt⟩ := List.map_eq_map_pointwise hτs'
          refine .fnPtr (γs := βs) (γs' := βs) rfl rfl hβ hβ hlen.symm hC
            (LftVarConstraint.closed_openBody_of_eraseFree_eq hC' hC) (fun k hk => ?_) ?_
          · refine (ihopen 0 (βs.map some)).1 _ (List.getElem_mem hk)
              (hτs _ (List.getElem_mem hk)) ?_
            show (τs'[k].openBody _).eraseFree = (τs[k].openBody _).eraseFree
            rw [Value.eraseFree_openBody, Value.eraseFree_openBody]
            exact congrArg _ (hpt k (by omega) hk)
          · refine (ihopen 0 (βs.map some)).2 hτ ?_
            show (τ'.openBody _).eraseFree = (τ.openBody _).eraseFree
            rw [Value.eraseFree_openBody, Value.eraseFree_openBody]
            exact congrArg _ hτ'
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq



theorem Value.WellFormed.compat_of_eraseFree {D : DeclCtx} {Δ : TyVarCtx} {X : Value}
    (h : X.WellFormed D Δ) {Y : Value} (heq : Y.eraseFree = X.eraseFree) : Compat D X Y :=
  h.toLayout.compat_of_eraseFree heq

/-- Erasing commutes with a type-only instantiation. -/
theorem Value.eraseFree_substTy {T_d : TypeDecl} {τs : List Value} :
    ∀ τ : Value, (τ.substTy T_d τs).eraseFree = τ.eraseFree.substTy T_d (τs.map Value.eraseFree) := by
  refine Value.induct ?lit ?var ?tuple ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resLoan
    ?resBorrow ?box ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro _; simp only [Value.eraseFree, Value.substTy, Value.mapOptLifetimes]
  case symbolic => intro _ _; simp only [Value.eraseFree, Value.substTy, Value.mapOptLifetimes]
  case var =>
    intro a
    simp only [Value.eraseFree, Value.substTy, Value.mapOptLifetimes, TypeDecl.tyArg_map']
    cases T_d.tyArg τs a with
    | none => simp only [Option.getD_none, Option.map_none, Value.mapOptLifetimes]
    | some v => simp only [Option.getD_some, Option.map_some]
  case tuple =>
    intro vs ih
    simp only [Value.eraseFree, Value.substTy, Value.mapOptLifetimes, List.map_map, Function.comp_def]
    exact congrArg Value.tuple (List.map_congr_left (fun v hv => ih v hv))
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [Value.eraseFree, Value.substTy, Value.mapOptLifetimes] at ihp ihc ⊢
    rw [ihp, ihc]
  case shrBorrow | mutLoan | shrLoan =>
    intro α τ ih
    simp only [Value.eraseFree, Value.substTy, Value.mapOptLifetimes] at ih ⊢
    rw [ih]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [Value.eraseFree, Value.substTy, Value.mapOptLifetimes] at ihp ihc ihf ⊢
    rw [ihp, ihc, ihf]
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Value.eraseFree, Value.substTy, Value.mapOptLifetimes] at ihp ihf ⊢
    rw [ihp, ihf]
  case box | bot =>
    intro τ ih
    simp only [Value.eraseFree, Value.substTy, Value.mapOptLifetimes] at ih ⊢
    rw [ih]
  case adt =>
    intro U βs vs ih
    simp only [Value.eraseFree, Value.substTy, Value.mapOptLifetimes, List.map_map, Function.comp_def]
    exact congrArg _ (List.map_congr_left (fun v hv => ih v hv))
  case cons =>
    intro U n vs us ihv ihu
    simp only [Value.eraseFree, Value.substTy, Value.mapOptLifetimes, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun v hv => ihv v hv), List.map_congr_left (fun v hv => ihu v hv)]
  case fnPtr =>
    intro n C vs τ ihs ih
    simp only [Value.eraseFree, Value.substTy, Value.mapOptLifetimes, List.map_map, Function.comp_def] at ih ⊢
    rw [List.map_congr_left (fun v hv => ihs v hv), ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    simp only [Value.eraseFree, Value.substTy, Value.mapOptLifetimes] at ih₀ ih₁ ⊢
    rw [ih₀, ih₁]

/-- Instantiating a lifetime of a type at closed lifetime arguments does not
    change its erasure. -/
theorem TypeDecl.eraseFree_substLftVar {T_d : TypeDecl} {αs : List (Option LftVar)}
    (hαs : ∀ α ∈ αs, LftVar.ClosedIn [] α) (x : Option LftVar) :
    LftVar.mapFree (fun _ => none) (T_d.substLftVar αs x) =
      LftVar.mapFree (fun _ => none) x := by
  rcases x with _ | ⟨α⟩ | b
  · rfl
  · simp only [TypeDecl.substLftVar]
    rcases TypeDecl.lftArg_eq_none_or_mem (T_d := T_d) (αs := αs) (α := α) with h | h
    · rw [h]; rfl
    · rw [(LftVar.closed_iff_eraseFree).mp (hαs _ h)]; rfl
  · rfl

private theorem LftVar.closed_map_shift {a : Option LftVar} (h : LftVar.ClosedIn [] a) (c : Nat) :
    LftVar.ClosedIn [] (a.map (LftVar.shift c)) := by
  obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists h
  rcases a' with _ | α
  · trivial
  · trivial

/-- **A declaration instantiation has the erasure of the type-only one**, at
    closed lifetime and type arguments. -/
theorem Value.eraseFree_substDecl {T_d : TypeDecl} {τs : List Value}
    (hτs : ∀ v ∈ τs, v.Closed) (τ : Value) :
    ∀ (αs : List (Option LftVar)), (∀ α ∈ αs, LftVar.ClosedIn [] α) →
      (τ.substDecl T_d αs τs).eraseFree = (τ.substTy T_d τs).eraseFree := by
  have hshift : τs.map (Value.shiftLft 0) = τs := by
    conv_rhs => rw [← List.map_id τs]
    exact List.map_congr_left (fun v hv => Value.shiftLft_of_LC v [] 0 (hτs v hv) (Nat.zero_le _))
  induction τ using Value.induct with
  | lit l => intro _ _; simp only [Value.substDecl, Value.substTy]
  | symbolic s l => intro _ _; simp only [Value.substDecl, Value.substTy]
  | var a => intro _ _; simp only [Value.substDecl, Value.substTy]
  | tuple vs ih =>
      intro αs hαs
      simp only [Value.eraseFree, Value.substDecl, Value.substTy, Value.mapOptLifetimes, List.map_map,
        Function.comp_def]
      exact congrArg Value.tuple (List.map_congr_left (fun v hv => ih v hv αs hαs))
  | mutBorrow α p c ihp ihc =>
      intro αs hαs
      have hp := ihp αs hαs
      have hc := ihc αs hαs
      simp only [Value.eraseFree, Value.substDecl, Value.substTy, Value.mapOptLifetimes] at hp hc ⊢
      rw [hp, hc, TypeDecl.eraseFree_substLftVar hαs]
  | shrBorrow α τ ih =>
      intro αs hαs
      have h := ih αs hαs
      simp only [Value.eraseFree, Value.substDecl, Value.substTy, Value.mapOptLifetimes] at h ⊢
      rw [h, TypeDecl.eraseFree_substLftVar hαs]
  | mutLoan α τ ih =>
      intro αs hαs
      have h := ih αs hαs
      simp only [Value.eraseFree, Value.substDecl, Value.substTy, Value.mapOptLifetimes] at h ⊢
      rw [h, TypeDecl.eraseFree_substLftVar hαs]
  | shrLoan α τ ih =>
      intro αs hαs
      have h := ih αs hαs
      simp only [Value.eraseFree, Value.substDecl, Value.substTy, Value.mapOptLifetimes] at h ⊢
      rw [h, TypeDecl.eraseFree_substLftVar hαs]
  | resLoan α p c β f ihp ihc ihf =>
      intro αs hαs
      have hp := ihp αs hαs
      have hc := ihc αs hαs
      have hf := ihf αs hαs
      simp only [Value.eraseFree, Value.substDecl, Value.substTy, Value.mapOptLifetimes] at hp hc hf ⊢
      rw [hp, hc, hf, TypeDecl.eraseFree_substLftVar hαs, TypeDecl.eraseFree_substLftVar hαs]
  | resBorrow α p β f ihp ihf =>
      intro αs hαs
      have hp := ihp αs hαs
      have hf := ihf αs hαs
      simp only [Value.eraseFree, Value.substDecl, Value.substTy, Value.mapOptLifetimes] at hp hf ⊢
      rw [hp, hf, TypeDecl.eraseFree_substLftVar hαs, TypeDecl.eraseFree_substLftVar hαs]
  | box τ ih =>
      intro αs hαs
      have h := ih αs hαs
      simp only [Value.eraseFree, Value.substDecl, Value.substTy, Value.mapOptLifetimes] at h ⊢
      rw [h]
  | bot τ ih =>
      intro αs hαs
      have h := ih αs hαs
      simp only [Value.eraseFree, Value.substDecl, Value.substTy, Value.mapOptLifetimes] at h ⊢
      rw [h]
  | adt U βs vs ih =>
      intro αs hαs
      simp only [Value.eraseFree, Value.substDecl, Value.substTy, Value.mapOptLifetimes, List.map_map,
        Function.comp_def, TypeDecl.eraseFree_substLftVar hαs]
      exact congrArg _ (List.map_congr_left (fun v hv => ih v hv αs hαs))
  | cons U n vs us ihv ihu =>
      intro αs hαs
      simp only [Value.eraseFree, Value.substDecl, Value.substTy, Value.mapOptLifetimes, List.map_map,
        Function.comp_def]
      rw [List.map_congr_left (fun v hv => ihv v hv αs hαs),
        List.map_congr_left (fun v hv => ihu v hv αs hαs)]
  | fnPtr n C vs τ ihs ih =>
      intro αs hαs
      have hαs' : ∀ α ∈ αs.map (·.map (LftVar.shift 0)), LftVar.ClosedIn [] α := by
        simp only [List.mem_map]
        rintro _ ⟨a, ha, rfl⟩
        exact LftVar.closed_map_shift (hαs a ha) 0
      have h := ih _ hαs'
      simp only [Value.eraseFree, Value.substDecl, Value.substTy, Value.mapOptLifetimes, hshift, List.map_map,
        Function.comp_def, TypeDecl.substConstraints, LftVarConstraint.mapFree] at h ⊢
      rw [h, List.map_congr_left (fun v hv => ihs v hv _ hαs')]
      simp only [TypeDecl.eraseFree_substLftVar hαs']
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro αs hαs
      have h₀ := ih₀ αs hαs
      have h₁ := ih₁ αs hαs
      simp only [Value.eraseFree, Value.substDecl, Value.substTy, Value.mapOptLifetimes] at h₀ h₁ ⊢
      rw [h₀, h₁]


/-- The `k`-th instantiated field type is the instantiation of the `k`-th
    declared field type. -/
private theorem TypeDecl.fieldTypes_getElem' {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Value} {k : Nat}
    (hk : k < (T_d.fieldTypes n αs τs).length) :
    ∃ hk' : k < (T_d.ctor n).fields.length,
      (T_d.fieldTypes n αs τs)[k] =
        (T_d.ctor n).fields[k].substDecl T_d (αs.map LftVar.ofOpt) τs := by
  have hk' : k < (T_d.ctor n).fields.length := by simpa [TypeDecl.fieldTypes] using hk
  exact ⟨hk', by simp [TypeDecl.fieldTypes]⟩

/-- **Well-formed layouts only depend on the lifetime erasure**, among values with
    the same erasure: compatibility premises transfer by
    `Value.WellFormedLayout.compat_of_eraseFree`; the field premise of a constructor
    goes through the declared field type instantiated by `Value.substTy`, which
    is well formed (`Value.WellFormedLayout.substTy`) and has the erasure of both
    instantiations. -/
theorem Value.WellFormedLayout.of_eraseFree {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    ∀ {X : Value}, X.WellFormedLayout D Δ → ∀ {Y : Value}, Y.eraseFree = X.eraseFree →
      Y.WellFormedLayout D Δ := by
  intro X
  induction X using Value.induct_open with
  | lit l =>
      intro h Y heq
      cases Y with
      | lit l' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.lit.injEq] at heq
          subst heq; exact h
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | var a =>
      intro h Y heq
      cases Y with
      | var a' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.var.injEq] at heq
          subst heq; exact h
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | symbolic s l =>
      intro h Y heq
      cases Y with
      | symbolic s' l' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.symbolic.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact h
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | tuple τs ih =>
      intro h Y heq
      rw [Value.WellFormedLayout.tuple_iff] at h
      cases Y with
      | tuple τs' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.tuple.injEq] at heq
          obtain ⟨hlen, hpt⟩ := List.map_eq_map_pointwise heq
          rw [Value.WellFormedLayout.tuple_iff]
          intro v hv
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
          exact ih _ (List.getElem_mem (by omega)) (h _ (List.getElem_mem (by omega)))
            (hpt i hi (by omega))
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | mutBorrow α p c ihp ihc =>
      intro h Y heq
      rw [Value.WellFormedLayout.mutBorrow_iff] at h
      obtain ⟨hpc, hp, hc, hα⟩ := h
      cases Y with
      | mutBorrow α' p' c' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.mutBorrow.injEq] at heq
          obtain ⟨hα', hp', hc'⟩ := heq
          exact Value.WellFormedLayout.mutBorrow_iff.mpr
            ⟨(hp.compat_of_eraseFree hp').symm.trans (hpc.trans (hc.compat_of_eraseFree hc')),
              ihp hp hp', ihc hc hc', LftVar.closed_of_eraseFree_eq hα' hα⟩
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | shrBorrow α τ ih =>
      intro h Y heq
      rw [Value.WellFormedLayout.shrBorrow_iff] at h
      cases Y with
      | shrBorrow α' τ' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.shrBorrow.injEq] at heq
          exact Value.WellFormedLayout.shrBorrow_iff.mpr
            ⟨ih h.1 heq.2, LftVar.closed_of_eraseFree_eq heq.1 h.2⟩
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | mutLoan α τ ih =>
      intro h Y heq
      rw [Value.WellFormedLayout.mutLoan_iff] at h
      cases Y with
      | mutLoan α' τ' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.mutLoan.injEq] at heq
          exact Value.WellFormedLayout.mutLoan_iff.mpr
            ⟨ih h.1 heq.2, LftVar.closed_of_eraseFree_eq heq.1 h.2⟩
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | shrLoan α τ ih =>
      intro h Y heq
      rw [Value.WellFormedLayout.shrLoan_iff] at h
      cases Y with
      | shrLoan α' τ' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.shrLoan.injEq] at heq
          exact Value.WellFormedLayout.shrLoan_iff.mpr
            ⟨ih h.1 heq.2, LftVar.closed_of_eraseFree_eq heq.1 h.2⟩
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | resBorrow α p β f ihp ihf =>
      intro h Y heq
      rw [Value.WellFormedLayout.resBorrow_iff] at h
      obtain ⟨hpf, hp, hf, hα, hβ⟩ := h
      cases Y with
      | resBorrow α' p' β' f' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.resBorrow.injEq] at heq
          obtain ⟨hα', hp', hβ', hf'⟩ := heq
          exact Value.WellFormedLayout.resBorrow_iff.mpr
            ⟨(hp.compat_of_eraseFree hp').symm.trans (hpf.trans (hf.compat_of_eraseFree hf')),
              ihp hp hp', ihf hf hf', LftVar.closed_of_eraseFree_eq hα' hα,
              LftVar.closed_of_eraseFree_eq hβ' hβ⟩
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | resLoan α p c β f ihp ihc ihf =>
      intro h Y heq
      rw [Value.WellFormedLayout.resLoan_iff] at h
      obtain ⟨hpc, hpf, hp, hc, hf, hα, hβ⟩ := h
      cases Y with
      | resLoan α' p' c' β' f' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.resLoan.injEq] at heq
          obtain ⟨hα', hp', hc', hβ', hf'⟩ := heq
          have hpp := hp.compat_of_eraseFree hp'
          exact Value.WellFormedLayout.resLoan_iff.mpr
            ⟨hpp.symm.trans (hpc.trans (hc.compat_of_eraseFree hc')),
              hpp.symm.trans (hpf.trans (hf.compat_of_eraseFree hf')),
              ihp hp hp', ihc hc hc', ihf hf hf', LftVar.closed_of_eraseFree_eq hα' hα,
              LftVar.closed_of_eraseFree_eq hβ' hβ⟩
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | box τ ih =>
      intro h Y heq
      rw [Value.WellFormedLayout.box_iff] at h
      cases Y with
      | box τ' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.box.injEq] at heq
          exact Value.WellFormedLayout.box_iff.mpr (ih h heq)
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | bot τ ih =>
      intro h Y heq
      rw [Value.WellFormedLayout.bot_iff] at h
      cases Y with
      | bot τ' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.bot.injEq] at heq
          exact Value.WellFormedLayout.bot_iff.mpr (ih h heq)
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h Y heq
      rw [Value.WellFormedLayout.ifThenElse_iff] at h
      obtain ⟨h01, h₀, h₁⟩ := h
      cases Y with
      | ifThenElse s' τ₀' τ₁' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.ifThenElse.injEq] at heq
          obtain ⟨rfl, he₀, he₁⟩ := heq
          exact Value.WellFormedLayout.ifThenElse_iff.mpr
            ⟨(h₀.compat_of_eraseFree he₀).symm.trans (h01.trans (h₁.compat_of_eraseFree he₁)),
              ih₀ h₀ he₀, ih₁ h₁ he₁⟩
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | adt T αs τs ih =>
      intro h Y heq
      rw [Value.WellFormedLayout.adt_iff] at h
      obtain ⟨⟨T_d, hd, hlenα₀, hlenτ₀⟩, hτs, hαs⟩ := h
      cases Y with
      | adt T' αs' τs' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.adt.injEq] at heq
          obtain ⟨rfl, hα', hτ'⟩ := heq
          obtain ⟨hlenα, hptα⟩ := List.map_eq_map_pointwise hα'
          obtain ⟨hlen, hpt⟩ := List.map_eq_map_pointwise hτ'
          refine Value.WellFormedLayout.adt_iff.mpr ⟨⟨T_d, hd, by omega, by omega⟩, ?_, ?_⟩
          · intro v hv
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ih _ (List.getElem_mem (by omega)) (hτs _ (List.getElem_mem (by omega)))
              (hpt i hi (by omega))
          · intro α hα
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hα
            exact LftVar.closed_of_eraseFree_eq (hptα i hi (by omega))
              (hαs _ (List.getElem_mem (by omega)))
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | cons T n τs υs ihτ ihυ =>
      intro h Y heq
      rw [Value.WellFormedLayout.cons_iff] at h
      obtain ⟨hτs, ⟨T_d, hd, hlenτ, hn, hlenF, hcomp⟩, hυs⟩ := h
      cases Y with
      | cons T' n' τs' υs' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.cons.injEq] at heq
          obtain ⟨rfl, rfl, hτ', hυ'⟩ := heq
          obtain ⟨hlτ, hpτ⟩ := List.map_eq_map_pointwise hτ'
          obtain ⟨hlυ, hpυ⟩ := List.map_eq_map_pointwise hυ'
          have hτs' : ∀ v ∈ τs', v.WellFormedLayout D Δ := by
            intro v hv
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ihτ _ (List.getElem_mem (by omega)) (hτs _ (List.getElem_mem (by omega)))
              (hpτ i hi (by omega))
          have hυs' : ∀ v ∈ υs', v.WellFormedLayout D Δ := by
            intro v hv
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ihυ _ (List.getElem_mem (by omega)) (hυs _ (List.getElem_mem (by omega)))
              (hpυ i hi (by omega))
          have hcl : ∀ v ∈ τs, v.Closed := fun v hv => (hτs v hv).closed
          have hcl' : ∀ v ∈ τs', v.Closed := fun v hv => (hτs' v hv).closed
          have hempty : ∀ α ∈ (List.replicate T_d.lifetimes.length (none : Option Lifetime)).map
              LftVar.ofOpt, LftVar.ClosedIn [] α := by
            intro α hα
            obtain ⟨a, _, rfl⟩ := List.mem_map.mp hα
            exact LftVar.LC_ofOpt [] a
          refine Value.WellFormedLayout.cons_iff.mpr ⟨hτs', ⟨T_d, hd, by omega, hn, ?_, ?_⟩, hυs'⟩
          · simpa [TypeDecl.fieldTypes] using (show (T_d.ctor n').fields.length = υs'.length by
              simp only [TypeDecl.fieldTypes, List.length_map] at hlenF; omega)
          · intro k hk hk'
            obtain ⟨hkf, hF'⟩ := TypeDecl.fieldTypes_getElem' hk
            have hk₀ : k < (T_d.fieldTypes n' (List.replicate T_d.lifetimes.length none) τs).length := by
              simpa [TypeDecl.fieldTypes] using hkf
            obtain ⟨_, hF⟩ := TypeDecl.fieldTypes_getElem' hk₀
            have hP := Value.WellFormedLayout.substTy hD (T_d := T_d) hlenτ hτs _
              (hD.ctor_wellFormedLayout hd n' (List.getElem_mem hkf))
            have heF : ((T_d.fieldTypes n' (List.replicate T_d.lifetimes.length none) τs)[k]).eraseFree =
                ((T_d.ctor n').fields[k].substTy T_d τs).eraseFree := by
              rw [hF]; exact Value.eraseFree_substDecl hcl _ _ hempty
            have heF' : ((T_d.fieldTypes n' (List.replicate T_d.lifetimes.length none) τs')[k]).eraseFree =
                ((T_d.ctor n').fields[k].substTy T_d τs).eraseFree := by
              rw [hF', Value.eraseFree_substDecl hcl' _ _ hempty, Value.eraseFree_substTy,
                Value.eraseFree_substTy, hτ']
            exact (hP.compat_of_eraseFree heF').symm.trans ((hP.compat_of_eraseFree heF).trans
              ((hcomp k hk₀ (by omega)).trans
                ((hυs _ (List.getElem_mem (by omega))).compat_of_eraseFree (hpυ k hk' (by omega)))))
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq
  | fnPtr n C τs τ _ _ ihopen =>
      intro h Y heq
      rw [Value.WellFormedLayout.fnPtr_iff] at h
      obtain ⟨βs, hβ, hC, hτs, hτ⟩ := h
      cases Y with
      | fnPtr n' C' τs' τ' =>
          simp only [Value.eraseFree, Value.mapOptLifetimes, Value.fnPtr.injEq] at heq
          obtain ⟨rfl, hC', hτs', hτ'⟩ := heq
          obtain ⟨hlen, hpt⟩ := List.map_eq_map_pointwise hτs'
          refine Value.WellFormedLayout.fnPtr_iff.mpr ⟨βs, hβ,
            LftVarConstraint.closed_openBody_of_eraseFree_eq hC' hC, fun v hv => ?_, ?_⟩
          · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
            have hk' : k < τs.length := by omega
            refine (ihopen 0 (βs.map some)).1 τs[k] (List.getElem_mem hk')
              (hτs _ (List.getElem_mem hk')) ?_
            show (τs'[k].openBody _).eraseFree = (τs[k].openBody _).eraseFree
            rw [Value.eraseFree_openBody, Value.eraseFree_openBody]
            exact congrArg _ (hpt k hk (by omega))
          · refine (ihopen 0 (βs.map some)).2 hτ ?_
            show (τ'.openBody _).eraseFree = (τ.openBody _).eraseFree
            rw [Value.eraseFree_openBody, Value.eraseFree_openBody]
            exact congrArg _ hτ'
      | _ => simp [Value.eraseFree, Value.mapOptLifetimes] at heq


/-- **Well-formedness only depends on the lifetime erasure.** -/
theorem Value.WellFormed.of_eraseFree {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {X : Value} (h : X.WellFormed D Δ) {Y : Value} (heq : Y.eraseFree = X.eraseFree) :
    Y.WellFormed D Δ := by
  refine Value.WellFormed.iff_layout_CS.mpr ⟨h.toLayout.of_eraseFree hD heq, ?_⟩
  have h₁ := h.toCS.mapOpt _ (fun _ => none)
  have heq' : X.mapOptLifetimes (fun _ => none) = Y.mapOptLifetimes (fun _ => none) := heq.symm
  rw [heq'] at h₁
  exact Value.WellFormedCS.of_mapOpt _ _ h₁
/-- **The instantiated field types of a constructor are well formed**, at
    well-formed type arguments and arbitrary lifetime arguments: they have the
    erasure of the declared field types instantiated by `Value.substTy`. -/
theorem TypeDecl.fieldTypes_wellFormed_of_args {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d) (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ)
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      τs[j].Callable D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      (T_d.fieldTypes n αs τs)[k].WellFormed D Δ := by
  intro k hk
  obtain ⟨hkf, hF⟩ := TypeDecl.fieldTypes_getElem' hk
  have hP := Value.WellFormed.substTy_of hD (T_d := T_d) (le_of_eq hlen) hargs
    (fun a ha => Or.inl (by simpa [TypeDecl.tyVarCtx] using ha))
    (TypeDecl.tyArg_callableShape_of_positional (hD.1 T T_d hd).1.2.2.2.2.1 (le_of_eq hlen)
      hcall)
    _ (hD.ctor_wellFormed hd n (List.getElem_mem hkf))
  refine hP.of_eraseFree hD ?_
  rw [hF]
  refine Value.eraseFree_substDecl (fun v hv => (hargs v hv).closed) _ _ ?_
  intro α hα
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hα
  exact LftVar.LC_ofOpt [] a

/-- The instantiated field types of a constructor are well-formed layouts, at
    well-formed layout type arguments and arbitrary lifetime arguments. -/
theorem TypeDecl.fieldTypes_wellFormedLayout_of_args {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d) (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormedLayout D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      (T_d.fieldTypes n αs τs)[k].WellFormedLayout D Δ := by
  intro k hk
  obtain ⟨hkf, hF⟩ := TypeDecl.fieldTypes_getElem' hk
  have hP := Value.WellFormedLayout.substTy hD (T_d := T_d) hlen hargs _
    (hD.ctor_wellFormedLayout hd n (List.getElem_mem hkf))
  refine hP.of_eraseFree hD ?_
  rw [hF]
  refine Value.eraseFree_substDecl (fun v hv => (hargs v hv).closed _) _ _ ?_
  intro α hα
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hα
  exact LftVar.LC_ofOpt [] a

/-- **Compatibility is preserved by instantiating a declaration's binders**,
between types well formed at the declaration's binders, at well-formed type
arguments. Instantiating the lifetimes of a compatibility derivation does not
commute with the openings of `Compat-FnPtr` (which may reuse a free lifetime of
the opened body), and fails for ill-formed values (see the session-5 journal);
the type-only part is transported syntactically (`Compat.substTy`) and each
endpoint is compatible with its full instantiation by its lifetime erasure
(`Value.WellFormed.compat_of_eraseFree`). -/
theorem Compat.substDeclL {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl} {Δ Δ₁ : TyVarCtx}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hlen : T_d.typeVars.length ≤ τs.length) (hargs : ∀ v ∈ τs, v.WellFormedLayout D Δ)
    {τ τ' : Value} (h : Compat D τ τ')
    (hw : τ.WellFormedLayout D Δ₁) (hw' : τ'.WellFormedLayout D Δ₁) :
    Compat D (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ'.substDecl T_d (αs.map LftVar.ofOpt) τs) := by
  have hcl : ∀ v ∈ τs, v.Closed := fun v hv => (hargs v hv).closed _
  have hα : ∀ α ∈ αs.map LftVar.ofOpt, LftVar.ClosedIn [] α := by
    intro α hα
    obtain ⟨a, _, rfl⟩ := List.mem_map.mp hα
    exact LftVar.LC_ofOpt [] a
  let Δ' : TyVarCtx := ⟨Δ₁.names ∪ Δ.names, ∅⟩
  have hargs' : ∀ v ∈ τs, v.WellFormedLayout D Δ' := fun v hv =>
    Value.WellFormedLayout.names_mono (Δ' := Δ') (fun _ ha => Set.mem_union_right _ ha) v
      (hargs v hv)
  have hvar : ∀ a ∈ Δ₁.names, a ∈ T_d.boundTypeVars ∨ a ∈ Δ'.names :=
    fun _ ha => Or.inr (Set.mem_union_left _ ha)
  have hP := Value.WellFormedLayout.substTy_of hD hlen hargs' hvar τ hw
  have hP' := Value.WellFormedLayout.substTy_of hD hlen hargs' hvar τ' hw'
  exact (hP.compat_of_eraseFree (Value.eraseFree_substDecl hcl τ _ hα)).symm.trans
    ((Compat.substTy hD hcl h hw.arityOk).trans
      (hP'.compat_of_eraseFree (Value.eraseFree_substDecl hcl τ' _ hα)))

/-- `Compat.substDeclL` at well-formed types and arguments. -/
theorem Compat.substDecl {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl} {Δ Δ₁ : TyVarCtx}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hlen : T_d.typeVars.length ≤ τs.length) (hargs : ∀ v ∈ τs, v.WellFormed D Δ)
    {τ τ' : Value} (h : Compat D τ τ')
    (hw : τ.WellFormed D Δ₁) (hw' : τ'.WellFormed D Δ₁) :
    Compat D (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ'.substDecl T_d (αs.map LftVar.ofOpt) τs) :=
  Compat.substDeclL hD hlen (fun v hv => (hargs v hv).toLayout) h hw.toLayout hw'.toLayout

/-! ### Well-formedness survives instantiation

Instantiating a declaration's binders inside a *declared* type yields a type
that is well formed in the ambient context. The type-variable case is exactly
why `Value.WellFormed` carries a type-variable context: a declared type may
mention the declaration's own type variables, and instantiation replaces each of
them by one of the supplied arguments, whose well-formedness is a hypothesis. -/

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

/-- Well-formedness is preserved by instantiating a declaration's binders with
    arguments that are not bound lifetimes. -/
theorem Value.WellFormed.substDecl {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option LftVar)} {τs : List Value}
    (hαs : ∀ α ∈ αs, LftVar.ClosedIn [] α)
    (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ τ ∈ τs, τ.WellFormed D Δ) {τ : Value}
    (h : τ.WellFormed D T_d.boundTyVarCtx) :
    (τ.substDecl T_d αs τs).WellFormed D Δ :=
  (Value.WellFormed.substTy hD hlen hargs τ h).of_eraseFree hD
    (Value.eraseFree_substDecl (fun v hv => (hargs v hv).closed) τ αs hαs)

/-- Well-formed layouts are preserved by instantiating a declaration's binders
    with arguments that are not bound lifetimes. -/
theorem Value.WellFormedLayout.substDecl {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option LftVar)} {τs : List Value}
    (hαs : ∀ α ∈ αs, LftVar.ClosedIn [] α)
    (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ τ ∈ τs, τ.WellFormedLayout D Δ) {τ : Value}
    (h : τ.WellFormedLayout D T_d.boundTyVarCtx) :
    (τ.substDecl T_d αs τs).WellFormedLayout D Δ :=
  (Value.WellFormedLayout.substTy hD hlen hargs τ h).of_eraseFree hD
    (Value.eraseFree_substDecl (fun v hv => (hargs v hv).closed _) τ αs hαs)

/-- Well-formedness is preserved by instantiating a declaration's binders, at the
    `Callable` constraints of its callability clause (`Δ(T_d)`), with arguments
    that are not bound lifetimes and whose arguments at the `Callable`-marked
    parameters are `callable`. -/
theorem Value.WellFormed.substDeclC {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option LftVar)} {τs : List Value}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    (hαs : ∀ α ∈ αs, LftVar.ClosedIn [] α)
    (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (hcall : ∀ j (hj : j < τs.length), T_d.callable[j]? = some true →
      τs[j].Callable D Δ) {τ : Value}
    (h : τ.WellFormed D T_d.tyVarCtx) :
    (τ.substDecl T_d αs τs).WellFormed D Δ :=
  (Value.WellFormed.substTy_of hD (le_of_eq hlen) hargs
    (fun a ha => Or.inl (by simpa [TypeDecl.tyVarCtx] using ha))
    (TypeDecl.tyArg_callableShape_of_positional hnd (le_of_eq hlen) hcall) τ h).of_eraseFree hD
    (Value.eraseFree_substDecl (fun v hv => (hargs v hv).closed) τ αs hαs)

/-- `Value.WellFormed.substDecl` for the recursive part of well-formedness, for a
    closed declared type and closed type arguments. -/
theorem Value.WellFormedL.substDecl {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {Δ : TyVarCtx} (τ : Value) (αs : List (Option Lifetime))
    (τs : List Value) (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormedL D Δ) (h : τ.WellFormedL D T_d.boundTyVarCtx)
    (hτs : ∀ v ∈ τs, v.Closed) (hc : τ.Closed := by lcv_close) :
    (τ.substDecl T_d (αs.map LftVar.ofOpt) τs).WellFormedL D Δ :=
  (Value.WellFormedLayout.substDecl hD (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα) hlen
    (fun v hv => (hargs v hv).toLayout (hτs v hv)) (h.toLayout hc)).toL

/-- **The instantiated field types of a constructor are well formed.**

This is what lets a proof descend through `Subtype-Cons-Adt` and
`Subtype-Adt-Struct`, whose field premises compare a value against the *declared*
field types instantiated at the ADT's arguments. -/
theorem TypeDecl.fieldTypes_wellFormed {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      (T_d.fieldTypes n αs τs)[k].WellFormed D Δ := by
  obtain ⟨⟨T_d', hd', -, hlenτ, hcs⟩, hargs, -⟩ := Value.WellFormed.adt_iff.mp hadt
  obtain rfl := hd.unique hd'
  exact TypeDecl.fieldTypes_wellFormed_of_args hD hd hlenτ hargs hcs

/-- `TypeDecl.fieldTypes_wellFormed` for well-formed layouts. -/
theorem TypeDecl.fieldTypes_wellFormedLayout {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedLayout D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      (T_d.fieldTypes n αs τs)[k].WellFormedLayout D Δ := by
  obtain ⟨⟨T_d', hd', -, hlenτ⟩, hargs, -⟩ := Value.WellFormedLayout.adt_iff.mp hadt
  obtain rfl := hd.unique hd'
  exact TypeDecl.fieldTypes_wellFormedLayout_of_args hD hd hlenτ hargs

/-- The instantiated field types of a constructor at closed type arguments are
    closed. -/
theorem TypeDecl.fieldTypes_closed {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} {n : Nat} (hd : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)}
    {τs : List Value} (hτs : ∀ τ ∈ τs, τ.Closed) :
    ∀ τ ∈ T_d.fieldTypes n αs τs, τ.Closed := by
  intro τ hτ
  simp only [TypeDecl.fieldTypes, List.mem_map] at hτ
  obtain ⟨f, hf, rfl⟩ := hτ
  exact Value.LC_substDecl f [] _ τs (hD.ctor_wellFormed hd n hf).closed
    (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα) (Values.LC_iff.mpr hτs)

/-- `TypeDecl.fieldTypes_closed`, for one field; used by `lcv_close`. -/
theorem TypeDecl.fieldTypes_getElem_closed {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} {n : Nat} (hd : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)}
    {τs : List Value} (hτs : Values.ClosedIn [] τs) (k : Nat)
    (hk : k < (T_d.fieldTypes n αs τs).length) :
    (T_d.fieldTypes n αs τs)[k].ClosedIn [] :=
  TypeDecl.fieldTypes_closed hD hd (Values.LC_iff.mp hτs) _ (List.getElem_mem hk)

/-- Instantiating a closed value at free lifetime arguments and closed type
    arguments yields a closed value; used by `lcv_close`. -/
theorem Value.Closed.substDecl_ofOpt {T_d : TypeDecl} {τ : Value}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hτ : τ.Closed) (hτs : Values.ClosedIn [] τs) :
    (τ.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed :=
  Value.LC_substDecl τ [] _ τs hτ (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα) hτs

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
  /-- both argument lists are recursively well formed in the ambient context -/
  args : ∀ v ∈ τs, v.WellFormedL D Δ
  /-- … -/
  args' : ∀ v ∈ τs', v.WellFormedL D Δ
  /-- corresponding arguments have the same shape -/
  shape : τs.map Value.shape = τs'.map Value.shape
  /-- both argument lists are closed: compatibility only relates free lifetimes -/
  closed : ∀ v ∈ τs, v.Closed
  /-- … -/
  closed' : ∀ v ∈ τs', v.Closed

/-- The first argument list of a `SubstWfOk` is closed; used by `lcv_close`. -/
theorem SubstWfOk.closedArgs {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {τs τs' : List Value} (h : SubstWfOk D T_d Δ τs τs') : Values.ClosedIn [] τs :=
  Values.LC_iff.mpr h.closed

/-- The second argument list of a `SubstWfOk` is closed; used by `lcv_close`. -/
theorem SubstWfOk.closedArgs' {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {τs τs' : List Value} (h : SubstWfOk D T_d Δ τs τs') : Values.ClosedIn [] τs' :=
  Values.LC_iff.mpr h.closed'

/-- **Two instantiations of the same declared type are compatible** as soon as
the type arguments have the same shapes.

This is the `Compat` companion of `Value.shape_substDecl`: shapes alone do not
give compatibility (`Compat.ofShape` needs well-formedness), but both
instantiations of a *declared* type are well formed by
`Value.WellFormed.substDecl`, which supplies exactly the missing premises. -/
theorem Value.compat_substDecl {D : DeclCtx}
    {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hok : SubstWfOk D T_d Δ τs τs')
    {τ : Value} (hwf : τ.WellFormedLayout D T_d.boundTyVarCtx) :
    Compat D (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs') := by
  have h₀ := Value.WellFormedLayout.substDecl hok.decls
    (αs := αs.map LftVar.ofOpt) (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα)
    hok.len (fun v hv => (hok.args v hv).toLayout (hok.closed v hv)) hwf
  have h₁ := Value.WellFormedLayout.substDecl hok.decls
    (αs := αs'.map LftVar.ofOpt) (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα)
    hok.len' (fun v hv => (hok.args' v hv).toLayout (hok.closed' v hv)) hwf
  exact Compat.ofShapeRec h₀.toL h₁.toL (h₀.closed _) (h₁.closed _)
    (Value.shape_substDecl hok.shape τ)


/-- `Compat.substDecl` at the first instantiation of a `SubstWfOk`. -/
theorem SubstWfOk.compatSub₀ {D : DeclCtx} {T_d : TypeDecl} {Δ Δ₁ : TyVarCtx}
    {τs τs' : List Value} (hok : SubstWfOk D T_d Δ τs τs') {αs : List (Option Lifetime)}
    {g g' : Value} (h : Compat D g g') (hg : g.WellFormed D Δ₁) (hg' : g'.WellFormed D Δ₁) :
    Compat D (g.substDecl T_d (αs.map LftVar.ofOpt) τs) (g'.substDecl T_d (αs.map LftVar.ofOpt) τs) :=
  Compat.substDeclL hok.decls (le_of_eq hok.len)
    (fun v hv => (hok.args v hv).toLayout (hok.closed v hv)) h hg.toLayout hg'.toLayout

/-- `Compat.substDecl` at the second instantiation of a `SubstWfOk`. -/
theorem SubstWfOk.compatSub₁ {D : DeclCtx} {T_d : TypeDecl} {Δ Δ₁ : TyVarCtx}
    {τs τs' : List Value} (hok : SubstWfOk D T_d Δ τs τs') {αs : List (Option Lifetime)}
    {g g' : Value} (h : Compat D g g') (hg : g.WellFormed D Δ₁) (hg' : g'.WellFormed D Δ₁) :
    Compat D (g.substDecl T_d (αs.map LftVar.ofOpt) τs') (g'.substDecl T_d (αs.map LftVar.ofOpt) τs') :=
  Compat.substDeclL hok.decls (le_of_eq hok.len')
    (fun v hv => (hok.args' v hv).toLayout (hok.closed' v hv)) h hg.toLayout hg'.toLayout

/-- **The instantiated field types of a constructor are compatible across two
    instantiations of the same declared type.**  This is `Value.compat_substDecl`
    read at the declared field types. -/
theorem TypeDecl.fieldTypes_compat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ)
    (hadt' : (Value.adt T (αs'.map LftVar.ofOpt) τs').WellFormed D Δ)
    (hshape : τs.map Value.shape = τs'.map Value.shape)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (hk' : k < (T_d.fieldTypes n αs' τs').length) :
    Compat D (T_d.fieldTypes n αs τs)[k]
      (T_d.fieldTypes n αs' τs')[k] := by
  obtain ⟨⟨T_d₀, hd₀, -, hlenτ, -⟩, hargs, -⟩ := Value.WellFormed.adt_iff.mp hadt
  obtain ⟨⟨T_d₁, hd₁, -, hlenτ', -⟩, hargs', -⟩ := Value.WellFormed.adt_iff.mp hadt'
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
  have hfield := hD.ctor_wellFormedLayout hd n (List.getElem_mem hk₀)
  simp only [TypeDecl.fieldTypes, List.getElem_map]
  exact Value.compat_substDecl
    ⟨hD, hlenτ, hlenτ', fun v hv => (hargs v hv).toL,
      fun v hv => (hargs' v hv).toL, hshape, fun v hv => (hargs v hv).closed,
      fun v hv => (hargs' v hv).closed⟩ hfield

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
    {αs : List (Option Lifetime)} {τs : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (hc : Values.ClosedIn [] τs := by lcv_close) :
      (T_d.fieldTypes n αs τs)[k].WellFormedL D Δ := by
  obtain ⟨⟨T_d', hd', -, hlenτ⟩, hargs⟩ := Value.WellFormedL.adt_iff.mp hadt
  obtain rfl := hd.unique hd'
  have hcl := Values.LC_iff.mp hc
  exact (TypeDecl.fieldTypes_wellFormedLayout_of_args hD hd (by simpa using hlenτ)
    (fun v hv => (hargs v hv).toLayout (hcl v hv)) k hk).toL

/-- `TypeDecl.fieldTypes_compat` for the lifetime-independent part of
    well-formedness. -/
theorem TypeDecl.fieldTypes_compatRec {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hadt' : (Value.adt T (αs'.map LftVar.ofOpt) τs').WellFormedL D Δ)
    (hshape : τs.map Value.shape = τs'.map Value.shape)
    (hc : ∀ τ ∈ τs, τ.Closed) (hc' : ∀ τ ∈ τs', τ.Closed)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (hk' : k < (T_d.fieldTypes n αs' τs').length) :
    Compat D (T_d.fieldTypes n αs τs)[k]
      (T_d.fieldTypes n αs' τs')[k] := by
  have hk₀ : k < (T_d.ctor n).fields.length := by
    simpa [TypeDecl.fieldTypes] using hk
  have hcf := TypeDecl.fieldTypes_closed hD hd (n := n) (αs := αs) hc _ (List.getElem_mem hk)
  have hcf' := TypeDecl.fieldTypes_closed hD hd (n := n) (αs := αs') hc' _ (List.getElem_mem hk')
  simp only [TypeDecl.fieldTypes, List.getElem_map] at hcf hcf' ⊢
  exact Compat.ofShapeRec
    (by simpa only [TypeDecl.fieldTypes, List.getElem_map] using
      TypeDecl.fieldTypes_wellFormedL (n := n) hD hd hadt k hk (Values.LC_iff.mpr hc))
    (by simpa only [TypeDecl.fieldTypes, List.getElem_map] using
      TypeDecl.fieldTypes_wellFormedL (n := n) hD hd hadt' k hk' (Values.LC_iff.mpr hc'))
    hcf hcf' (Value.shape_substDecl hshape _)

/-- Between closed values satisfying the recursive part of well-formedness,
    compatibility is equality of shapes. -/
theorem Compat.iff_shape {D : DeclCtx} {Δ : TyVarCtx} {v w : Value}
    (hv : v.WellFormedL D Δ) (hw : w.WellFormedL D Δ) (hcv : v.Closed) (hcw : w.Closed) :
    Compat D v w ↔ v.shape = w.shape :=
  ⟨Compat.toShape, Compat.ofShapeRec hv hw hcv hcw⟩

/-- The field condition of a constructor application only depends on the shapes
    of its arguments and fields, for closed arguments and fields. -/
theorem consFields_of_shape {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat} (hd : D.HasTypeDecl T T_d)
    {τs τs' υs υs' : List Value}
    (hτ : τs.map Value.shape = τs'.map Value.shape)
    (hυ : υs.map Value.shape = υs'.map Value.shape)
    (hlen' : T_d.typeVars.length = τs'.length)
    (hτw' : ∀ τ ∈ τs', τ.WellFormedL D Δ) (hυw' : ∀ υ ∈ υs', υ.WellFormedL D Δ)
    (hτc' : ∀ τ ∈ τs', τ.Closed) (hυc' : ∀ υ ∈ υs', υ.Closed)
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
  have hadt : (Value.adt T ((List.replicate T_d.lifetimes.length none).map LftVar.ofOpt)
      τs').WellFormedL D Δ :=
    Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, by simp, hlen'⟩, hτw'⟩
  refine Compat.ofShapeRec (TypeDecl.fieldTypes_wellFormedL hD hd hadt k hk (Values.LC_iff.mpr hτc'))
    (hυw' _ (List.getElem_mem hk'))
    (TypeDecl.fieldTypes_closed hD hd hτc' _ (List.getElem_mem hk))
    (hυc' _ (List.getElem_mem hk')) ?_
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

/-! ### Lifetime-insensitivity of `Value.WellFormedL`, for closed values

Among *closed* values `Value.WellFormedL` is `Value.WellFormed`, which only
depends on the lifetime erasure (`Value.WellFormed.of_eraseFree`). It is
therefore invariant under any map of the free lifetimes
(`Value.WellFormedL.mapOptLifetimes_iff`) and under the choice of the lifetimes
used to open a binder (`Value.WellFormedL.openLft_congr`); in particular the
existential choice of lifetimes in its function-pointer case can be replaced by
any other choice (`Value.WellFormedL.fnPtr_iff_at`). None of this holds for
values with dangling bound lifetimes: compatibility only relates free lifetimes
(`Compat-Refl` aside), so whether two components with a dangling bound lifetime
are compatible may depend on a coincidence of free lifetimes, e.g.
`&⟨1,0⟩ mut (&⟨0,0⟩ u32 | …)` and `&⟨1,0⟩ mut (&ℓ u32 | …)` after opening the
binder `0` with `ℓ`. -/

/-- Erasing the lifetimes keeps the closedness. -/
theorem Value.closedIn_eraseFree_iff (τ : Value) :
    ∀ A : List Nat, τ.eraseFree.ClosedIn A ↔ τ.ClosedIn A := by
  have hl : ∀ (A : List Nat) (x : Option LftVar),
      LftVar.ClosedIn A (LftVar.mapFree (fun _ => none) x) ↔ LftVar.ClosedIn A x := by
    intro A x
    rcases x with _ | ⟨α⟩ | b
    · simp [LftVar.mapFree, LftVar.ofOpt, LftVar.ClosedIn]
    · simp [LftVar.mapFree, LftVar.ofOpt, LftVar.ClosedIn]
    · rfl
  have hlist : ∀ (τs : List Value), (∀ τ ∈ τs, ∀ A, τ.eraseFree.ClosedIn A ↔ τ.ClosedIn A) →
      ∀ A, Values.ClosedIn A (τs.map Value.eraseFree) ↔ Values.ClosedIn A τs := by
    intro τs ih A
    rw [Values.LC_iff, Values.LC_iff]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr (fun τ hτ => ih τ hτ A)
  induction τ using Value.induct with
  | lit l => intro A; simp [Value.eraseFree, Value.mapOptLifetimes, Value.ClosedIn]
  | var a => intro A; simp [Value.eraseFree, Value.mapOptLifetimes, Value.ClosedIn]
  | symbolic s l => intro A; simp [Value.eraseFree, Value.mapOptLifetimes, Value.ClosedIn]
  | tuple vs ih =>
      intro A
      simp only [Value.eraseFree, Value.mapOptLifetimes, Value.ClosedIn]
      exact hlist vs ih A
  | mutBorrow α p c ihp ihc =>
      intro A
      simp only [Value.eraseFree, Value.mapOptLifetimes, Value.ClosedIn] at ihp ihc ⊢
      rw [hl, ihp, ihc]
  | shrBorrow α τ ih =>
      intro A
      simp only [Value.eraseFree, Value.mapOptLifetimes, Value.ClosedIn] at ih ⊢
      rw [hl, ih]
  | mutLoan α τ ih =>
      intro A
      simp only [Value.eraseFree, Value.mapOptLifetimes, Value.ClosedIn] at ih ⊢
      rw [hl, ih]
  | shrLoan α τ ih =>
      intro A
      simp only [Value.eraseFree, Value.mapOptLifetimes, Value.ClosedIn] at ih ⊢
      rw [hl, ih]
  | resLoan α p c β f ihp ihc ihf =>
      intro A
      simp only [Value.eraseFree, Value.mapOptLifetimes, Value.ClosedIn] at ihp ihc ihf ⊢
      rw [hl, hl, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      intro A
      simp only [Value.eraseFree, Value.mapOptLifetimes, Value.ClosedIn] at ihp ihf ⊢
      rw [hl, hl, ihp, ihf]
  | box τ ih =>
      intro A
      simp only [Value.eraseFree, Value.mapOptLifetimes, Value.ClosedIn] at ih ⊢
      exact ih A
  | bot τ ih =>
      intro A
      simp only [Value.eraseFree, Value.mapOptLifetimes, Value.ClosedIn] at ih ⊢
      exact ih A
  | adt T αs vs ih =>
      intro A
      simp only [Value.eraseFree, Value.mapOptLifetimes, Value.ClosedIn]
      refine and_congr ?_ (hlist vs ih A)
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact forall₂_congr (fun x _ => hl A x)
  | cons T n vs us ihv ihu =>
      intro A
      simp only [Value.eraseFree, Value.mapOptLifetimes, Value.ClosedIn]
      exact and_congr (hlist vs ihv A) (hlist us ihu A)
  | fnPtr n C vs τ ihs ih =>
      intro A
      simp only [Value.eraseFree, Value.mapOptLifetimes, Value.ClosedIn,
        LftVarConstraint.mapFree] at ih ⊢
      refine and_congr ?_ (and_congr (hlist vs ihs (n :: A)) (ih (n :: A)))
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact forall₂_congr (fun c _ => and_congr (hl _ _) (hl _ _))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A
      simp only [Value.eraseFree, Value.mapOptLifetimes, Value.ClosedIn] at ih₀ ih₁ ⊢
      rw [ih₀, ih₁]

/-- Values with the same erasure are closed together. -/
theorem Value.closed_of_eraseFree_eq {τ τ' : Value} (h : τ'.eraseFree = τ.eraseFree)
    (hc : τ.Closed) : τ'.Closed := by
  unfold Value.Closed at hc ⊢
  rw [← Value.closedIn_eraseFree_iff, h, Value.closedIn_eraseFree_iff]
  exact hc

/-- Mapping the free lifetimes does not change the erasure. -/
theorem Value.eraseFree_mapOptLifetimes (g : Option Lifetime → Option Lifetime) (τ : Value) :
    (τ.mapOptLifetimes g).eraseFree = τ.eraseFree := by
  have hl : ∀ x : Option LftVar,
      LftVar.mapFree (fun _ => none) (LftVar.mapFree g x) = LftVar.mapFree (fun _ => none) x := by
    intro x
    rcases x with _ | ⟨α⟩ | b
    · rcases hg : g none with _ | γ
      · simp [LftVar.mapFree, hg, LftVar.ofOpt]
      · simp [LftVar.mapFree, hg, LftVar.ofOpt]
    · rcases hg : g (some α) with _ | γ
      · simp [LftVar.mapFree, hg, LftVar.ofOpt]
      · simp [LftVar.mapFree, hg, LftVar.ofOpt]
    · rfl
  induction τ using Value.induct with
  | lit l => simp only [Value.eraseFree, Value.mapOptLifetimes]
  | var a => simp only [Value.eraseFree, Value.mapOptLifetimes]
  | symbolic s l => simp only [Value.eraseFree, Value.mapOptLifetimes]
  | tuple vs ih =>
      simp only [Value.eraseFree, Value.mapOptLifetimes, List.map_map, Function.comp_def]
      exact congrArg Value.tuple (List.map_congr_left ih)
  | mutBorrow α p c ihp ihc =>
      simp only [Value.eraseFree, Value.mapOptLifetimes] at ihp ihc ⊢
      rw [hl, ihp, ihc]
  | shrBorrow α τ ih =>
      simp only [Value.eraseFree, Value.mapOptLifetimes] at ih ⊢
      rw [hl, ih]
  | mutLoan α τ ih =>
      simp only [Value.eraseFree, Value.mapOptLifetimes] at ih ⊢
      rw [hl, ih]
  | shrLoan α τ ih =>
      simp only [Value.eraseFree, Value.mapOptLifetimes] at ih ⊢
      rw [hl, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.eraseFree, Value.mapOptLifetimes] at ihp ihc ihf ⊢
      rw [hl, hl, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [Value.eraseFree, Value.mapOptLifetimes] at ihp ihf ⊢
      rw [hl, hl, ihp, ihf]
  | box τ ih =>
      simp only [Value.eraseFree, Value.mapOptLifetimes] at ih ⊢
      rw [ih]
  | bot τ ih =>
      simp only [Value.eraseFree, Value.mapOptLifetimes] at ih ⊢
      rw [ih]
  | adt T αs vs ih =>
      simp only [Value.eraseFree, Value.mapOptLifetimes, List.map_map, Function.comp_def, hl]
      exact congrArg _ (List.map_congr_left ih)
  | cons T n vs us ihv ihu =>
      simp only [Value.eraseFree, Value.mapOptLifetimes, List.map_map, Function.comp_def]
      rw [List.map_congr_left ihv, List.map_congr_left ihu]
  | fnPtr n C vs τ ihs ih =>
      simp only [Value.eraseFree, Value.mapOptLifetimes, List.map_map, Function.comp_def,
        LftVarConstraint.mapFree, hl] at ih ⊢
      rw [List.map_congr_left ihs, ih]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.eraseFree, Value.mapOptLifetimes] at ih₀ ih₁ ⊢
      rw [ih₀, ih₁]

/-- Two openings of the same binder at lists of the same length have the same
    erasure. -/
theorem Value.eraseFree_openLft_congr (τ : Value) (k : Nat) {a a' : List (Option Lifetime)}
    (hlen : a.length = a'.length) :
    (τ.openLft k a').eraseFree = (τ.openLft k a).eraseFree := by
  simp only [Value.eraseFree, Value.mapOptLifetimes_openLft]
  congr 1
  apply List.ext_getElem (by simp [hlen])
  intro i _ _
  simp

/-- **`WellFormedL` does not depend on the lifetimes used to open a binder**, for
    a closed opening. -/
theorem Value.WellFormedL.openLft_congr {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (τ : Value) {k : Nat} {a a' : List (Option Lifetime)} (hlen : a.length = a'.length)
    (hc : (τ.openLft k a).Closed) :
    (τ.openLft k a).WellFormedL D Δ ↔ (τ.openLft k a').WellFormedL D Δ := by
  have he := Value.eraseFree_openLft_congr τ k hlen
  have hc' := Value.closed_of_eraseFree_eq he hc
  exact ⟨fun h => ((h.toLayout hc).of_eraseFree hD he).toL,
    fun h => ((h.toLayout hc').of_eraseFree hD he.symm).toL⟩

/-- **`WellFormedL` does not depend on the free lifetimes**, for a closed value. -/
theorem Value.WellFormedL.mapOptLifetimes_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (τ : Value) (g : Option Lifetime → Option Lifetime) (hc : τ.Closed) :
    (τ.mapOptLifetimes g).WellFormedL D Δ ↔ τ.WellFormedL D Δ := by
  have he := Value.eraseFree_mapOptLifetimes g τ
  have hc' := Value.closed_of_eraseFree_eq he hc
  exact ⟨fun h => ((h.toLayout hc').of_eraseFree hD he.symm).toL,
    fun h => ((h.toLayout hc).of_eraseFree hD he).toL⟩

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
    lifetimes as soon as it holds at one, for a closed function pointer. -/
theorem Value.WellFormedL.fnPtr_open {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (h : (Value.fnPtr n C τs τ).WellFormedL D Δ) (hc : (Value.fnPtr n C τs τ).Closed)
    (γs : List (Option Lifetime)) (hγ : γs.length = n) :
    LftVarConstraint.Closed (LftVarConstraint.openBody γs C) ∧
      (∀ τ' ∈ τs, (τ'.openBody γs).WellFormedL D Δ) ∧ (τ.openBody γs).WellFormedL D Δ := by
  obtain ⟨βs, hlen, hC, hτs, hτ⟩ := Value.WellFormedL.fnPtr_iff.mp h
  have hl : (βs.map some).length = γs.length := by simp [hlen, hγ]
  have hl' : (βs.map some).length = n := by simp [hlen]
  simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
  exact ⟨(LftVarConstraint.closed_openLft_congr hl C).mp hC,
    fun τ' hτ' => (Value.WellFormedL.openLft_congr hD τ' hl
      (Value.LC_openLft hl' τ' [] (hc.2.1 τ' hτ'))).mp (hτs τ' hτ'),
    (Value.WellFormedL.openLft_congr hD τ hl (Value.LC_openLft hl' τ [] hc.2.2)).mp hτ⟩

/-- `Value.WellFormedL.fnPtr_iff` at an arbitrary choice of opening lifetimes,
    for a closed function pointer. -/
theorem Value.WellFormedL.fnPtr_iff_at {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (βs : List Lifetime) (hβ : βs.length = n) (hc : (Value.fnPtr n C τs τ).Closed) :
    (Value.fnPtr n C τs τ).WellFormedL D Δ ↔
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C) ∧
        (∀ τ' ∈ τs, (τ'.openBody (βs.map some)).WellFormedL D Δ) ∧
        (τ.openBody (βs.map some)).WellFormedL D Δ :=
  ⟨fun h => h.fnPtr_open hD hc _ (by simp [hβ]),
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
      intros; rename_i he₀ he₁ _ _ hp _ _ _ ihc ihf
      subst he₀; subst he₁
      exact and_congr (Compat.arityOk_iff hD hp) (and_congr ihc ihf)
  case sResBorrow =>
      intros; rename_i he₀ he₁ _ _ _ _ _ ihp ihf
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
      intros; rename_i he₀ he₁ _ hpc hcf _ _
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
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ _ ihp ih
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
      intro _ _ _ _ _ he0 he1 hc _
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
      rename_i he0 he1 hd _ _ hlenτ _ _ _ ih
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
      intros; rename_i he0 he1 hlenτ hargs _ hlenυ _ ihf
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
      rename_i he0 he1 hd _ hlenτ hargs _ _ _ hf hlenυ _ ihf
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
      rename_i he0 he1 hd _ _ hlenτ hargs _ _ _ hf hlenυ _ ihf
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
      intro Γ Γ_fb _ _ v₀ v₁ γ _ n _ C C' τs τs' τ τ' βs ιs _ _ _ _ hΓ_fb hv₀ hv₁ hlen _ _ _ _ _ _ _ _
        _ _ _ ihargs ihret
      subst hΓ_fb
      unfold Value.replaceDead at hv₀ hv₁
      rw [← Value.ArityOk.mapOptLifetimes_iff (Γ.substDead γ) v₀,
        ← Value.ArityOk.mapOptLifetimes_iff (Γ.substDead γ) v₁, hv₀, hv₁]
      have hop := fun (l : List (Option Lifetime)) (v : Value) =>
        Value.ArityOk.openLft_iff (D := D) l v 0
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
      intros; rename_i he₀ he₁ _ _ _ _ _ _ ihp ihc ihf
      subst he₀; subst he₁
      exact and_congr ihp.symm (and_congr ihc ihf)
  case resBorrow =>
      intros; rename_i he₀ he₁ _ _ _ _ _ ihp ihf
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
      intros; rename_i he₀ he₁ _ hpc hcf _ _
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
      intro _ _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ _ ihp ihc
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
      intro _ _ _ _ _ _ he0 he1 _ hc _ _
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
      rename_i he0 he1 hd _ _ hlenτ _ _ _ ih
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
      intros; rename_i he0 he1 hlenτ hargs _ hlenυ _ ihf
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
      rename_i he0 he1 hd _ hlenτ hargs _ _ _ hf hlenυ _ ihf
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
      rename_i he0 he1 hd _ _ hlenτ hargs _ _ _ hf hlenυ _ ihf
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
      intro Γ Γ_fb _ _ _ v₀ v₁ γ _ n _ C C' τs τs' τ τ' βs ιs _ _ _ _ hΓ_fb hv₀ hv₁ hlen _ _ _ _ _ _ _ _
        _ _ _ ihargs ihret
      subst hΓ_fb
      unfold Value.replaceDead at hv₀ hv₁
      rw [← Value.ArityOk.mapOptLifetimes_iff (Γ.substDead γ) v₀,
        ← Value.ArityOk.mapOptLifetimes_iff (Γ.substDead γ) v₁, hv₀, hv₁]
      have hop := fun (l : List (Option Lifetime)) (v : Value) =>
        Value.ArityOk.openLft_iff (D := D) l v 0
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

/-- **The instantiated field types of a constructor are compatible across
    instantiations with pointwise compatible well-formed type arguments**, at
    arbitrary lifetime arguments: both are well formed
    (`TypeDecl.fieldTypes_wellFormed_of_args`) and have the same shape. -/
theorem TypeDecl.fieldTypes_compat_of_args {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat} (hd : D.HasTypeDecl T T_d)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hlenτ : T_d.typeVars.length = τs.length) (hlen : τs.length = τs'.length)
    (hw : ∀ v ∈ τs, v.WellFormedLayout D Δ) (hw' : ∀ v ∈ τs', v.WellFormedLayout D Δ)
    (hargs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (hk' : k < (T_d.fieldTypes n αs' τs').length) :
    Compat D (T_d.fieldTypes n αs τs)[k] (T_d.fieldTypes n αs' τs')[k] := by
  have hshape : τs.map Value.shape = τs'.map Value.shape := by
    apply List.ext_getElem (by simpa using hlen)
    intro j hj hj'
    simpa only [List.getElem_map] using (hargs j (by simpa using hj)).toShape
  have h₀ := TypeDecl.fieldTypes_wellFormedLayout_of_args hD hd hlenτ hw k hk
  have h₁ := TypeDecl.fieldTypes_wellFormedLayout_of_args hD hd (hlenτ.trans hlen) hw' k hk'
  refine Compat.ofShapeRec h₀.toL h₁.toL (h₀.closed _) (h₁.closed _) ?_
  obtain ⟨hkf, hF⟩ := TypeDecl.fieldTypes_getElem' hk
  obtain ⟨_, hF'⟩ := TypeDecl.fieldTypes_getElem' hk'
  rw [hF, hF']
  exact Value.shape_substDecl hshape _

/-! ### Closedness of compatible types -/

private theorem TypeDecl.ctor_mem' {T_d : TypeDecl} {n : Nat}
    (hn : n < T_d.constructors.length) : T_d.ctor n ∈ T_d.constructors := by
  simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
  exact List.getElem_mem hn

/-- Opening the binder of a function-pointer body at `n` free lifetimes
    characterizes its closedness under the binder. -/
theorem Value.closedIn_iff_openBody {n : Nat} {γs : List Lifetime}
    (hγ : γs.length = n) (X : Value) :
    X.ClosedIn [n] ↔ (X.openBody (γs.map some)).Closed :=
  ⟨fun h => Value.LC_openBody (by simpa using hγ) h,
    fun h => Value.closedIn_of_openLft (by simpa using hγ) X [] h⟩

/-- The constraints of a function pointer whose opening is closed are closed under
    its binder. -/
theorem LftVarConstraint.closedIn_of_openBody {n : Nat} {γs : List Lifetime}
    (hγ : γs.length = n) {C : List LftVarConstraint}
    (h : LftVarConstraint.Closed (LftVarConstraint.openBody (γs.map some) C)) :
    ∀ c ∈ C, LftVar.ClosedIn [n] c.shorter ∧ LftVar.ClosedIn [n] c.longer := by
  intro c hc
  have hc' := h _ (List.mem_map_of_mem (f := fun γ : LftVarConstraint =>
    (⟨γ.shorter.bind (LftVar.openLft 0 (γs.map some)),
      γ.longer.bind (LftVar.openLft 0 (γs.map some))⟩ : LftVarConstraint)) hc)
  exact ⟨LftVar.closedIn_of_openLft (A := []) (by simpa using hγ) hc'.1,
    LftVar.closedIn_of_openLft (A := []) (by simpa using hγ) hc'.2⟩

/-- **Compatible types are closed together**: compatibility only relates free
    lifetimes. -/
theorem Compat.closed_iff {D : DeclCtx} (hD : D.WellFormed) {τ τ' : Value}
    (h : Compat D τ τ') : τ.Closed ↔ τ'.Closed := by
  induction h with
  | refl he => subst he; exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | tuple hv₀ hv₁ hlen _ ih =>
      subst hv₀ hv₁
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff,
        List.forall_mem_iff_forall_getElem]
      constructor
      · intro hc i hi
        exact (ih i (by omega)).mp (hc i (by omega))
      · intro hc i hi
        exact (ih i hi).mpr (hc i (by omega))
  | literalValue hv₀ hv₁ =>
      subst hv₀ hv₁
      simp only [Value.Closed, Value.ClosedIn, Literal.Val.toType]
  | mutBorrow hv₀ hv₁ _ _ ih₁ ih₂ =>
      subst hv₀ hv₁
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih₁ ih₂ ⊢
      exact and_congr ih₁ ih₂
  | shrBorrow hv₀ hv₁ _ ih =>
      subst hv₀ hv₁
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | box hv₀ hv₁ _ ih =>
      subst hv₀ hv₁
      simp only [Value.Closed, Value.ClosedIn] at ih ⊢
      exact ih
  | mutLoan hv₀ _ ih =>
      subst hv₀
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | shrLoan hv₀ _ ih =>
      subst hv₀
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | resBorrow hv₀ _ ih =>
      subst hv₀
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact and_comm.trans ih
  | resLoan hv₀ _ _ _ ihpc ihcf ihcτ =>
      subst hv₀
      simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ihpc ihcf ihcτ ⊢
      constructor
      · rintro ⟨_, hc, _⟩
        exact ihcτ.mp hc
      · intro hτ
        have hc := ihcτ.mpr hτ
        exact ⟨ihpc.mpr hc, hc, ihcf.mp hc⟩
  | bot hv₀ _ ih =>
      subst hv₀
      simp only [Value.Closed, Value.ClosedIn] at ih ⊢
      exact ih
  | adt hv₀ hv₁ _ hlen _ ih =>
      subst hv₀ hv₁
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff, List.forall_mem_map,
        LftVar.LC_ofOpt, implies_true, true_and, List.forall_mem_iff_forall_getElem]
      constructor
      · intro hc i hi
        exact (ih i (by omega)).mp (hc i (by omega))
      · intro hc i hi
        exact (ih i hi).mpr (hc i (by omega))
  | @consAdt v₀ v₁ T T_d n αs' τs τs' υs τf hv₀ hv₁ hd _ hlenτ _ hn hf hlenυ _ ihτ ihυ =>
      subst hv₀ hv₁
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff, List.forall_mem_map,
        LftVar.LC_ofOpt, implies_true, true_and, List.forall_mem_iff_forall_getElem]
      constructor
      · rintro ⟨hτs, _⟩ i hi
        exact (ihτ i (by omega)).mp (hτs i (by omega))
      · intro hτs'
        have hτs : ∀ i (hi : i < τs.length), τs[i].ClosedIn [] := fun i hi =>
          (ihτ i hi).mpr (hτs' i (by omega))
        refine ⟨hτs, fun k hk => (ihυ k hk).mpr ?_⟩
        have hk' : k < (T_d.ctor n).fields.length := by
          have hkf : k < τf.length := by omega
          subst hf
          simpa [TypeDecl.fieldTypes] using hkf
        subst hf
        simp only [TypeDecl.fieldTypes, List.getElem_map]
        exact Value.LC_substDecl _ [] _ _
          ((hD.wellFormedCtors hd) _ (TypeDecl.ctor_mem' hn) k hk').closed
          (fun α hα => by
            obtain ⟨a, _, rfl⟩ := List.mem_map.mp hα
            exact LftVar.LC_ofOpt [] a)
          (Values.LC_iff.mpr (List.forall_mem_iff_forall_getElem.mpr hτs'))
  | fnPtr hv₀ hv₁ hγ hγ' hlen hC hC' _ _ ihs ih =>
      subst hv₀ hv₁
      have hCn := LftVarConstraint.closedIn_of_openBody hγ hC
      have hCn' := LftVarConstraint.closedIn_of_openBody hγ' hC'
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff,
        List.forall_mem_iff_forall_getElem]
      constructor
      · rintro ⟨_, hτs, hτ⟩
        refine ⟨fun i hi => hCn' _ (List.getElem_mem hi), fun k hk => ?_,
          (Value.closedIn_iff_openBody hγ' _).mpr (ih.mp ((Value.closedIn_iff_openBody hγ _).mp hτ))⟩
        have := (ihs k (by omega)).mp ((Value.closedIn_iff_openBody hγ _).mp (hτs k (by omega)))
        exact (Value.closedIn_iff_openBody hγ' _).mpr this
      · rintro ⟨_, hτs', hτ'⟩
        refine ⟨fun i hi => hCn _ (List.getElem_mem hi), fun k hk => ?_,
          (Value.closedIn_iff_openBody hγ _).mpr (ih.mpr ((Value.closedIn_iff_openBody hγ' _).mp hτ'))⟩
        have := (ihs k hk).mpr ((Value.closedIn_iff_openBody hγ' _).mp (hτs' k (by omega)))
        exact (Value.closedIn_iff_openBody hγ _).mpr this
  | symbolic hv₀ _ ih =>
      subst hv₀
      simp only [Value.Closed, Value.ClosedIn, true_iff] at ih ⊢
      exact ih
  | ifThenElse hv₀ _ _ ih₀ ih₁ =>
      subst hv₀
      simp only [Value.Closed, Value.ClosedIn] at ih₀ ih₁ ⊢
      constructor
      · rintro ⟨h₀, _⟩
        exact ih₀.mp h₀
      · intro h
        exact ⟨ih₀.mpr h, ih₁.mpr h⟩

/-! ### Subtyping relates closed types to closed types

Every rule of the subtyping block relates free lifetimes, compares layout
annotations by compatibility (`Compat.closed_iff`), and relates the promise of a
forgettable mutable borrow to its current value by subtyping; so a derivation
relates closed types to closed types, in both directions. -/

private theorem Values.closed_congr {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), τs[i].Closed ↔ τs'[i].Closed) :
    Values.ClosedIn [] τs ↔ Values.ClosedIn [] τs' := by
  rw [Values.LC_iff, Values.LC_iff]
  constructor
  · intro hw w hw'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
    exact (h i (by omega)).mp (hw _ (List.getElem_mem (by omega)))
  · intro hw w hw'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
    exact (h i hi).mpr (hw _ (List.getElem_mem (by omega)))

private theorem Values.closed_congr_compat {D : DeclCtx} (hD : D.WellFormed)
    {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), Compat D τs[i] τs'[i]) :
    Values.ClosedIn [] τs ↔ Values.ClosedIn [] τs' :=
  Values.closed_congr hlen (fun i hi => Compat.closed_iff hD (h i hi))

/-- The forgettability motive of `subtypeBlock_closed_iff`. -/
private def closedForgetMotive (v : Value) : Prop :=
  match v with
  | .mutBorrow _ τ_p τ_c => τ_c.Closed ↔ τ_p.Closed
  | _ => True

set_option hygiene false in
/-- Unfold the closedness of rule endpoints, whose lifetimes are free. -/
local macro "unfold_closed" : tactic => `(tactic|
  simp only [Value.Closed, Value.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
    true_and, and_true] at *)

/-- Proven together: the judgements are mutually defined. -/
private theorem subtypeBlock_closed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun _ v₀ v₁ _ => v₀.Closed ↔ v₁.Closed) Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun _ _ v₀ v₁ _ => v₀.Closed ↔ v₁.Closed) Γ Α v₀ v₁ h) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun _ v₀ v₁ _ => v₀.Closed ↔ v₁.Closed)
      (fun _ _ τ τ' _ => τ.Closed ↔ τ'.Closed)
      (fun _ _ v₀ v₁ _ => v₀.Closed ↔ v₁.Closed)
      (fun _ _ τ τ' _ => τ.Closed ↔ τ'.Closed)
      (fun _ _ _ v _ => closedForgetMotive v)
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
      (fun _ v₀ v₁ _ => v₀.Closed ↔ v₁.Closed)
      (fun _ _ τ τ' _ => τ.Closed ↔ τ'.Closed)
      (fun _ _ v₀ v₁ _ => v₀.Closed ↔ v₁.Closed)
      (fun _ _ τ τ' _ => τ.Closed ↔ τ'.Closed)
      (fun _ _ _ v _ => closedForgetMotive v)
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
      simp [Literal.Val.toType, Value.Closed, Value.ClosedIn]
  case sSymbolicElim => intros; subst_vars; simp [Value.Closed, Value.ClosedIn]
  case sSymbolicSubtype => intros; subst_vars; exact Iff.rfl
  case sIfThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      subst he₀; subst he₁
      unfold_closed
      exact and_congr ih₀ ih₁
  case sRefl => intro _ _ _ heq; subst heq; exact Iff.rfl
  case sResLoan =>
      intros; rename_i he₀ he₁ _ _ hp _ _ _ ihc ihf
      subst he₀; subst he₁
      have hp' := Compat.closed_iff hD hp
      unfold_closed
      exact and_congr hp' (and_congr ihc ihf)
  case sResBorrow =>
      intros; rename_i he₀ he₁ _ _ _ _ _ ihp ihf
      subst he₀; subst he₁
      unfold_closed
      exact and_congr ihp ihf.symm
  case sResLoanActivate =>
      intros; rename_i he₀ he₁ hd hpc hcf
      subst he₀; subst he₁
      have hpc' := Compat.closed_iff hD hpc
      have hcf' := Compat.closed_iff hD hcf
      unfold_closed
      exact ⟨fun hw => hw.2.2, fun hf => ⟨hpc'.mpr (hcf'.mpr hf), hcf'.mpr hf, hf⟩⟩
  case sResBorrowActivate =>
      intros; rename_i he₀ he₁ _
      subst he₀; subst he₁
      unfold_closed
      exact and_comm
  case sResLoanDeadRight =>
      intros; rename_i he₀ he₁ _ hpc hcf _ _
      subst he₀; subst he₁
      have hp := Compat.closed_iff hD hpc
      have hc := Compat.closed_iff hD hcf
      unfold_closed
      exact ⟨fun hf => ⟨hp.mpr (hc.mpr hf), hc.mpr hf, hf⟩, fun hr => hr.2.2⟩
  case sResBorrowRight =>
      intros; rename_i he₀ he₁
      subst he₀; subst he₁
      unfold_closed
      exact and_comm
  case sTransRule =>
      intro _ _ _ _ _ _ ih₀ ih₁
      exact ih₀.trans ih₁
  case sMutBorrow =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ _ ihp ih
      subst he0; subst he1
      unfold_closed
      exact and_congr ihp.symm ih
  case sShrBorrow =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; unfold_closed; exact ih
  case sMutLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; unfold_closed; exact ih
  case sShrLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; unfold_closed; exact ih
  case sBox =>
      intro _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; unfold_closed; exact ih
  case sTuple =>
      intro _ _ _ τs τs' he0 he1 hlen _ ih
      subst he0; subst he1
      unfold_closed
      exact Values.closed_congr hlen ih
  case sBot =>
      intro _ _ _ _ _ he0 he1 hc _
      subst he0; subst he1
      have hc' := Compat.closed_iff hD hc
      unfold_closed
      exact hc'
  case sMutLoanDeadLeft =>
      intro _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; unfold_closed; exact ih
  case sShrLoanLeft =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; unfold_closed; exact ih
  case sMutLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; unfold_closed; exact ih
  case sShrLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; unfold_closed; exact ih
  case sAdt =>
      intros
      rename_i he0 he1 _ _ _ hlenτ _ _ _ ih
      subst he0; subst he1
      have hc := Values.closed_congr hlenτ ih
      unfold_closed
      exact and_congr (iff_of_true (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα)
        (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα)) hc
  case sCons =>
      intros; rename_i he0 he1 hlenτ hargs _ hlenυ _ ihf
      subst he0; subst he1
      have hargsIff := Values.closed_congr_compat hD hlenτ hargs
      have hfieldsIff := Values.closed_congr hlenυ ihf
      unfold_closed
      exact and_congr hargsIff hfieldsIff
  case sConsAdt =>
      intros
      rename_i he0 he1 hd _ hlenτ hargs _ _ _ hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hargsIff := Values.closed_congr_compat hD hlenτ hargs
      have hfieldsIff := Values.closed_congr hlenυ ihf
      unfold_closed
      exact ⟨fun h => ⟨fun _ hα => LftVar.closed_of_mem_map_ofOpt hα, hargsIff.mp h.1⟩,
        fun h => ⟨hargsIff.mpr h.2, hfieldsIff.mpr
          (Values.LC_iff.mpr (TypeDecl.fieldTypes_closed hD hd (Values.LC_iff.mp h.2)))⟩⟩
  case sAdtStruct =>
      intros
      rename_i he0 he1 hd _ _ hlenτ hargs _ _ _ hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hargsIff := Values.closed_congr_compat hD hlenτ hargs
      have hfieldsIff := Values.closed_congr hlenυ ihf
      unfold_closed
      exact ⟨fun h => ⟨hargsIff.mp h.2, hfieldsIff.mp
          (Values.LC_iff.mpr (TypeDecl.fieldTypes_closed hD hd (Values.LC_iff.mp h.2)))⟩,
        fun h => ⟨fun _ hα => LftVar.closed_of_mem_map_ofOpt hα, hargsIff.mpr h.1⟩⟩
  case sCovariant => intro _ _ _ _ ih; exact ih
  case sContravariant => intro _ _ _ _ ih; exact ih.symm
  case sInvariant => intro _ _ _ _ _ ih _; exact ih
  case sFnPtr =>
      intro _ Γ_fb _ _ τ_fn τ'_fn γ _ n n' C C' τs τs' τ τ' βs ιs _ _ _ _ hΓ_fb hv₀ hv₁ hlen hfr hC'
        _ _ _ hιlen _ hC _ _ _ ihargs ihret
      subst hΓ_fb
      unfold Value.replaceDead at hv₀ hv₁
      simp only [Value.Closed]
      rw [← Value.closedIn_mapOptLifetimes_iff _ τ_fn, ← Value.closedIn_mapOptLifetimes_iff _ τ'_fn,
        hv₀, hv₁]
      have hγ := hfr.1
      have hCn := LftVarConstraint.closedIn_of_openBody hιlen hC
      have hCn' := LftVarConstraint.closedIn_of_openBody hγ hC'
      have hargs : Values.ClosedIn [n] τs ↔ Values.ClosedIn [n'] τs' := by
        rw [Values.LC_iff, Values.LC_iff]
        constructor
        · intro hw w hw'
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (Value.closedIn_iff_openBody hγ _).mpr ((ihargs i (by omega)).mpr
            ((Value.closedIn_iff_openBody hιlen _).mp (hw _ (List.getElem_mem (by omega)))))
        · intro hw w hw'
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (Value.closedIn_iff_openBody hιlen _).mpr ((ihargs i hi).mp
            ((Value.closedIn_iff_openBody hγ _).mp (hw _ (List.getElem_mem (by omega)))))
      have hret : τ.ClosedIn [n] ↔ τ'.ClosedIn [n'] :=
        (Value.closedIn_iff_openBody hιlen _).trans
          (ihret.trans (Value.closedIn_iff_openBody hγ _).symm)
      simp only [Value.ClosedIn]
      exact ⟨fun h => ⟨hCn', hargs.mp h.2.1, hret.mp h.2.2⟩,
        fun h => ⟨hCn, hargs.mpr h.2.1, hret.mpr h.2.2⟩⟩
  case literalValue =>
      intros; subst_vars
      simp [Literal.Val.toType, Value.Closed, Value.ClosedIn]
  case symbolicElim => intros; subst_vars; simp [Value.Closed, Value.ClosedIn]
  case symbolicSubtype => intros; subst_vars; exact Iff.rfl
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      subst he₀; subst he₁
      unfold_closed
      exact and_congr ih₀ ih₁
  case fSymbolic => intros; subst_vars; trivial
  case fIfThenElse => intros; subst_vars; trivial
  case refl =>
      intro _ _ _ _ he₀; subst he₀; exact Iff.rfl
  case resLoan =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ ihp ihc ihf
      subst he₀; subst he₁
      unfold_closed
      exact and_congr ihp.symm (and_congr ihc ihf)
  case resBorrow =>
      intros; rename_i he₀ he₁ _ _ _ _ _ ihp ihf
      subst he₀; subst he₁
      unfold_closed
      exact and_congr ihp ihf.symm
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf hf ih
      subst he₀; subst he₁
      have hcf' := Compat.closed_iff hD hcf
      unfold_closed
      exact ⟨fun hw => hw.2.2, fun hw => ⟨ih.mp (hcf'.mpr hw), hcf'.mpr hw, hw⟩⟩
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ _
      subst he₀; subst he₁
      unfold_closed
      exact and_comm
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ _ hpc hcf _ _
      subst he₀; subst he₁
      have hp := Compat.closed_iff hD hpc
      have hc := Compat.closed_iff hD hcf
      unfold_closed
      exact ⟨fun hf => ⟨hp.mpr (hc.mpr hf), hc.mpr hf, hf⟩, fun hr => hr.2.2⟩
  case resBorrowRight =>
      intros; rename_i he₀ he₁
      subst he₀; subst he₁
      unfold_closed
      exact and_comm
  case fResLoan => intros; subst_vars; trivial
  case fResBorrow => intros; subst_vars; trivial
  case transRule =>
      intro _ _ _ _ _ _ _ ih₀ ih₁
      exact ih₀.trans ih₁
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ _ ihp ihc
      subst he0; subst he1
      unfold_closed
      exact and_congr ihp.symm ihc
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; unfold_closed; exact ih
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; unfold_closed; exact ih
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; unfold_closed; exact ih
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ ih
      subst he0; subst he1; unfold_closed; exact ih
  case box =>
      intro _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; unfold_closed; exact ih
  case tuple =>
      intro _ _ _ _ τs τs' he0 he1 hlen _ ih
      subst he0; subst he1
      unfold_closed
      exact Values.closed_congr hlen ih
  case bot =>
      intro _ _ _ _ _ _ he0 he1 _ hc _ _
      subst he0; subst he1
      have hc' := Compat.closed_iff hD hc
      unfold_closed
      exact hc'.symm
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; unfold_closed; exact ih
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1; unfold_closed; exact ih
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih _
      subst he0; subst he1; unfold_closed; exact ih
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; unfold_closed; exact ih
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1; unfold_closed; exact ih
  case adt =>
      intros
      rename_i he0 he1 _ _ _ hlenτ _ _ _ ih
      subst he0; subst he1
      have hc := Values.closed_congr hlenτ ih
      unfold_closed
      exact and_congr (iff_of_true (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα)
        (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα)) hc
  case cons =>
      intros; rename_i he0 he1 hlenτ hargs _ hlenυ _ ihf
      subst he0; subst he1
      have hargsIff := Values.closed_congr_compat hD hlenτ hargs
      have hfieldsIff := Values.closed_congr hlenυ ihf
      unfold_closed
      exact and_congr hargsIff hfieldsIff
  case consAdt =>
      intros
      rename_i he0 he1 hd _ hlenτ hargs _ _ _ hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hargsIff := Values.closed_congr_compat hD hlenτ hargs
      have hfieldsIff := Values.closed_congr hlenυ ihf
      unfold_closed
      exact ⟨fun h => ⟨fun _ hα => LftVar.closed_of_mem_map_ofOpt hα, hargsIff.mp h.1⟩,
        fun h => ⟨hargsIff.mpr h.2, hfieldsIff.mpr
          (Values.LC_iff.mpr (TypeDecl.fieldTypes_closed hD hd (Values.LC_iff.mp h.2)))⟩⟩
  case adtStruct =>
      intros
      rename_i he0 he1 hd _ _ hlenτ hargs _ _ _ hf hlenυ _ ihf
      subst he0; subst he1; subst hf
      have hargsIff := Values.closed_congr_compat hD hlenτ hargs
      have hfieldsIff := Values.closed_congr hlenυ ihf
      unfold_closed
      exact ⟨fun h => ⟨hargsIff.mp h.2, hfieldsIff.mp
          (Values.LC_iff.mpr (TypeDecl.fieldTypes_closed hD hd (Values.LC_iff.mp h.2)))⟩,
        fun h => ⟨fun _ hα => LftVar.closed_of_mem_map_ofOpt hα, hargsIff.mpr h.1⟩⟩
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
      intro _ Γ_fb _ _ _ τ_fn τ'_fn γ _ n n' C C' τs τs' τ τ' βs ιs _ _ _ _ hΓ_fb hv₀ hv₁ hlen hfr
        hC' _ _ _ hιlen _ hC _ _ _ ihargs ihret
      subst hΓ_fb
      unfold Value.replaceDead at hv₀ hv₁
      simp only [Value.Closed]
      rw [← Value.closedIn_mapOptLifetimes_iff _ τ_fn, ← Value.closedIn_mapOptLifetimes_iff _ τ'_fn,
        hv₀, hv₁]
      have hγ := hfr.1
      have hCn := LftVarConstraint.closedIn_of_openBody hιlen hC
      have hCn' := LftVarConstraint.closedIn_of_openBody hγ hC'
      have hargs : Values.ClosedIn [n] τs ↔ Values.ClosedIn [n'] τs' := by
        rw [Values.LC_iff, Values.LC_iff]
        constructor
        · intro hw w hw'
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (Value.closedIn_iff_openBody hγ _).mpr ((ihargs i (by omega)).mpr
            ((Value.closedIn_iff_openBody hιlen _).mp (hw _ (List.getElem_mem (by omega)))))
        · intro hw w hw'
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (Value.closedIn_iff_openBody hιlen _).mpr ((ihargs i hi).mp
            ((Value.closedIn_iff_openBody hγ _).mp (hw _ (List.getElem_mem (by omega)))))
      have hret : τ.ClosedIn [n] ↔ τ'.ClosedIn [n'] :=
        (Value.closedIn_iff_openBody hιlen _).trans
          (ihret.trans (Value.closedIn_iff_openBody hγ _).symm)
      simp only [Value.ClosedIn]
      exact ⟨fun h => ⟨hCn', hargs.mp h.2.1, hret.mp h.2.2⟩,
        fun h => ⟨hCn, hargs.mpr h.2.1, hret.mpr h.2.2⟩⟩
  case fFnPtr => intros; subst_vars; trivial

/-- **Shared subtyping relates closed types to closed types.** -/
theorem SharedSubtype.closed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') : τ.Closed ↔ τ'.Closed :=
  (subtypeBlock_closed_iff hD).1 h

/-- **Subtyping relates closed types to closed types.** -/
theorem Subtype.closed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {τ τ' : Value} (h : Subtype D Δ Γ Α τ τ') :
    τ.Closed ↔ τ'.Closed :=
  (subtypeBlock_closed_iff hD).2 h

/-! ### Compatibility preserves well-formedness

Compatibility is an equivalence relation whose ADT-shaped rules mirror the
subtyping ones, so it relates only values that agree on every condition
`Value.WellFormed` records. The statement has to be an **equivalence**:
`Compat-Symm` is a primitive rule, and `Compat-Trans` says nothing about the
middle value, so a one-directional statement would not survive its own
induction. -/

/-- **`Compat` preserves well-formedness**, between closed values (a compatible
    value is closed too, `Compat.closed_iff`). For values with dangling bound
    lifetimes it fails: see the counterexample in the session-5 journal. -/
theorem Compat.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {τ τ' : Value} (h : Compat D τ τ') (hc : τ.Closed := by lcv_close) :
    τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ := by
  revert hc
  induction h with
  | refl hv => subst hv; intro _; exact Iff.rfl
  | symm h ih => intro hc; exact (ih ((Compat.closed_iff hD h).mpr hc)).symm
  | trans h₀ _ ih₀ ih₁ => intro hc; exact (ih₀ hc).trans (ih₁ ((Compat.closed_iff hD h₀).mp hc))
  | literalValue hv₀ hv₁ =>
      subst hv₀; subst hv₁
      intro _
      simp [Literal.Val.toType]
  | symbolic hv _ ih =>
      subst hv
      intro _
      simpa only [Value.WellFormedL.symbolic_iff, Value.WellFormedL.lit_iff] using
        ih (by simp [Value.Closed, Value.ClosedIn])
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      intro hc
      simp only [Value.Closed, Value.ClosedIn] at hc
      rw [Value.WellFormedL.ifThenElse_iff]
      exact ⟨fun h => (ih₀ hc.1).mp h.2.1,
        fun h => ⟨h₀.trans h₁.symm, (ih₀ hc.1).mpr h, (ih₁ hc.2).mpr h⟩⟩
  | @tuple _ _ τs τs' hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁
      intro hc
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc
      simp only [Value.WellFormedL.tuple_iff]
      constructor
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega) (hc _ (List.getElem_mem (by omega)))).mp
          (hw τs[i] (List.getElem_mem (by omega)))
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi (hc _ (List.getElem_mem hi))).mpr (hw τs'[i] (List.getElem_mem (by omega)))
  | mutBorrow hv₀ hv₁ hp hc ihp ihc =>
      subst hv₀; subst hv₁
      intro hcl
      simp only [Value.Closed, Value.ClosedIn] at hcl
      simp only [Value.WellFormedL.mutBorrow_iff]
      constructor
      · exact fun hw => ⟨hp.symm.trans (hw.1.trans hc), (ihp hcl.2.1).mp hw.2.1,
          (ihc hcl.2.2).mp hw.2.2⟩
      · exact fun hw => ⟨hp.trans (hw.1.trans hc.symm), (ihp hcl.2.1).mpr hw.2.1,
          (ihc hcl.2.2).mpr hw.2.2⟩
  | shrBorrow hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁
      intro hcl
      simp only [Value.Closed, Value.ClosedIn] at hcl
      simpa only [Value.WellFormedL.shrBorrow_iff] using ih hcl.2
  | box hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁
      intro hcl
      simpa only [Value.WellFormedL.box_iff] using ih hcl
  | mutLoan hv₀ _ ih =>
      subst hv₀
      intro hcl
      simp only [Value.Closed, Value.ClosedIn] at hcl
      simpa only [Value.WellFormedL.mutLoan_iff] using ih hcl.2
  | shrLoan hv₀ _ ih =>
      subst hv₀
      intro hcl
      simp only [Value.Closed, Value.ClosedIn] at hcl
      simpa only [Value.WellFormedL.shrLoan_iff] using ih hcl.2
  | resLoan hv₀ hpc hcf _ ihpc ihcf ih =>
      subst hv₀
      intro hcl
      simp only [Value.Closed, Value.ClosedIn] at hcl
      constructor
      · intro hw
        exact (ih hcl.2.2.1).mp (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.1
      · intro hw
        have hwc := (ih hcl.2.2.1).mpr hw
        exact Value.WellFormedL.resLoan_iff.mpr
          ⟨hpc, hpc.trans hcf, (ihpc hcl.2.1).mpr hwc, hwc, (ihcf hcl.2.2.1).mp hwc⟩
  | resBorrow hv₀ _ ih =>
      subst hv₀
      intro hcl
      simp only [Value.Closed, Value.ClosedIn] at hcl
      have ih' := ih ⟨hcl.2.2.1, hcl.2.2.2, hcl.2.1⟩
      rw [Value.WellFormedL.resBorrow_iff]
      rw [Value.WellFormedL.mutBorrow_iff] at ih'
      constructor
      · rintro ⟨hpf, hp, hf⟩
        exact ih'.mp ⟨hpf.symm, hf, hp⟩
      · intro hw
        obtain ⟨hfp, hf, hp⟩ := ih'.mpr hw
        exact ⟨hfp.symm, hp, hf⟩
  | bot hv₀ _ ih =>
      subst hv₀
      intro hcl
      simpa only [Value.WellFormedL.bot_iff] using ih hcl
  | @fnPtr _ _ n n' C C' τs τs' τ τ' γs γs' hv₀ hv₁ hγ hγ' hlen hC hC' hcs hcr ihs ih =>
      subst hv₀; subst hv₁
      intro hcl
      have hcl' := (Compat.closed_iff hD (Compat.fnPtr rfl rfl hγ hγ' hlen hC hC' hcs hcr)).mp hcl
      have hγl : (γs.map some).length = n := by simp [hγ]
      have hγl' : (γs'.map some).length = n' := by simp [hγ']
      have hcl₀ := hcl
      have hcl₀' := hcl'
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcl₀ hcl₀'
      rw [Value.WellFormedL.fnPtr_iff_at hD γs hγ hcl, Value.WellFormedL.fnPtr_iff_at hD γs' hγ' hcl']
      constructor
      · rintro ⟨_, hτs, hτ⟩
        refine ⟨hC', fun w hw => ?_, (ih (Value.LC_openLft hγl τ [] hcl₀.2.2)).mp hτ⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihs i (by omega) (Value.LC_openLft hγl _ [] (hcl₀.2.1 _ (List.getElem_mem (by omega))))).mp
          (hτs _ (List.getElem_mem (by omega)))
      · rintro ⟨_, hτs, hτ⟩
        refine ⟨hC, fun w hw => ?_, (ih (Value.LC_openLft hγl τ [] hcl₀.2.2)).mpr hτ⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihs i hi (Value.LC_openLft hγl _ [] (hcl₀.2.1 _ (List.getElem_mem hi)))).mpr
          (hτs _ (List.getElem_mem (by omega)))
  | @adt _ _ T αs αs' τs τs' hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁
      intro hcl
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcl
      simp only [Value.WellFormedL.adt_iff, List.length_map]
      constructor
      · rintro ⟨⟨T_d, hd, hlenα', hlenτ⟩, hwf⟩
        refine ⟨⟨T_d, hd, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega) (hcl.2 _ (List.getElem_mem (by omega)))).mp
          (hwf τs[j] (List.getElem_mem (by omega)))
      · rintro ⟨⟨T_d, hd, hlenα', hlenτ⟩, hwf⟩
        refine ⟨⟨T_d, hd, by omega, by omega⟩, fun w hw' => ?_⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj (hcl.2 _ (List.getElem_mem hj))).mpr (hwf τs'[j] (List.getElem_mem (by omega)))
  | @consAdt _ _ T T_d n αs' τs τs' υs τf
      hv₀ hv₁ hd hlenα hlenτ hcompat hn hf hlenυ hfields ihargs ihf =>
      subst hv₀; subst hv₁; subst hf
      intro hcl
      have hcl' := (Compat.closed_iff hD (Compat.consAdt rfl rfl hd hlenα hlenτ hcompat hn rfl
        hlenυ hfields)).mp hcl
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hcl hcl'
      have hτc : ∀ j (hj : j < τs.length), τs[j].Closed :=
        fun j hj => hcl.1 _ (List.getElem_mem hj)
      have hτc' : ∀ v ∈ τs', v.Closed := hcl'.2
      have hfc : ∀ v ∈ T_d.fieldTypes n αs' τs', v.Closed :=
        TypeDecl.fieldTypes_closed hD hd hτc'
      rw [Value.WellFormedL.cons_iff]
      constructor
      · rintro ⟨hargs, ⟨T_d', hd', harity, -⟩, -⟩
        have heq := hd.unique hd'
        subst T_d'
        apply Value.WellFormedL.adt_iff.mpr
        refine ⟨⟨T_d, hd, by simpa using hlenα.symm, by omega⟩, ?_⟩
        intro w hw
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihargs j (by omega) (hτc j (by omega))).mp (hargs τs[j] (List.getElem_mem (by omega)))
      · intro hw
        obtain ⟨⟨T_d', hd', harityα, harityτ⟩, hargs'⟩ := Value.WellFormedL.adt_iff.mp hw
        have heq := hd.unique hd'
        subst T_d'
        have hargs : ∀ v ∈ τs, v.WellFormedL D Δ := by
          intro w hw
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
          exact (ihargs j hj (hτc j hj)).mpr (hargs' τs'[j] (List.getElem_mem (by omega)))
        have hlenf : (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length
            = (T_d.fieldTypes n αs' τs').length := by
          simp only [TypeDecl.fieldTypes, List.length_map]
        have hυwf : ∀ k (hk : k < υs.length), υs[k].WellFormedL D Δ := fun k hk =>
          (ihf k hk (hcl.2 _ (List.getElem_mem hk))).mpr
            (TypeDecl.fieldTypes_wellFormedL hD hd hw k (by omega) (Values.LC_iff.mpr hτc'))
        refine ⟨hargs, ⟨T_d, hd, by omega, hn, by omega, fun k hk hk' => ?_⟩,
          fun w hw' => ?_⟩
        · exact (TypeDecl.fieldTypes_compat_of_args hD hd (by omega) hlenτ
            (fun v hv => (hargs v hv).toLayout (hcl.1 v hv))
            (fun v hv => (hargs' v hv).toLayout (hτc' v hv)) hcompat
            k hk (by omega)).trans (Compat.symm (hfields k hk'))
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact hυwf k hk

private theorem wellFormedL_compat_of_both {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {v w : Value} (hcv : v.Closed)
    (hf : v.WellFormedL D Δ → Compat D v w)
    (hb : w.WellFormedL D Δ → Compat D v w) :
    (v.WellFormedL D Δ ↔ w.WellFormedL D Δ) ∧
      (v.WellFormedL D Δ → Compat D v w) :=
  ⟨⟨fun hw => (Compat.wellFormedL_iff hD (hf hw) hcv).mp hw,
    fun hw => (Compat.wellFormedL_iff hD (hb hw) hcv).mpr hw⟩, hf⟩

private theorem resBorrow_wellFormedL_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_f : Value} :
    (Value.resBorrow α τ_p β τ_f).WellFormedL D Δ ↔
      (Value.mutBorrow β τ_f τ_p).WellFormedL D Δ := by
  simp only [Value.WellFormedL.resBorrow_iff, Value.WellFormedL.mutBorrow_iff]
  exact ⟨fun h => ⟨h.1.symm, h.2.2, h.2.1⟩,
    fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩

private theorem resLoan_wellFormedL_compat {D : DeclCtx}
    {Δ : TyVarCtx} {α α' β β' : Option Lifetime}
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
    {Δ : TyVarCtx} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Value}
    (hcl : (Value.resBorrow α τ_p β τ_f).Closed)
    (hp : (τ_p.WellFormedL D Δ ↔ τ'_p.WellFormedL D Δ) ∧
      (τ_p.WellFormedL D Δ → Compat D τ_p τ'_p))
    (hf : (τ_f.WellFormedL D Δ ↔ τ'_f.WellFormedL D Δ) ∧
      (τ_f.WellFormedL D Δ → Compat D τ_f τ'_f)) :
    ((Value.resBorrow α τ_p β τ_f).WellFormedL D Δ ↔
      (Value.resBorrow α' τ'_p β' τ'_f).WellFormedL D Δ) ∧
    ((Value.resBorrow α τ_p β τ_f).WellFormedL D Δ →
      Compat D (.resBorrow α τ_p β τ_f) (.resBorrow α' τ'_p β' τ'_f)) := by
  apply wellFormedL_compat_of_both hD hcl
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
  apply Compat.trans (τ'' := .adt T
    ((List.replicate T_d.lifetimes.length (none : Option Lifetime)).map LftVar.ofOpt) τs)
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
  refine ⟨hw, fun h => ?_⟩
  obtain ⟨h01, h0, h1⟩ := Value.WellFormedL.ifThenElse_iff.mp h
  have ha : Compat D τ₀ τ'₀ := ih₀.2 h0
  have hb : Compat D τ₁ τ'₁ := ih₁.2 h1
  have hX : Compat D τ₀ (.ifThenElse s τ'₀ τ'₁) :=
    .symm (.ifThenElse rfl ha.symm (hb.symm.trans h01.symm))
  exact .ifThenElse rfl hX (h01.symm.trans hX)


/-! ### Subtyping preserves well-formedness

Same statement, same proof shape as for shared subtyping. `Subtype-SharedBorrow`
appeals to `SharedSubtype.wellFormedL_compat`, and `Subtype-MutableBorrow`
recovers the target's borrow compatibility from the source's by composing the
contravariant promise premise with the covariant current one. -/

/-- Transporting the `WellFormedL`/`Compat` conclusion of subtyping back along a lifetime
    map (used by the function-pointer rules, whose premises are stated on the types after
    the replacement of the dead lifetimes). -/
private theorem wellFormedL_compat_of_mapOptLifetimes {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {g : Option Lifetime → Option Lifetime} {v₀ v₁ : Value}
    (hc₀ : v₀.Closed) (hc₁ : v₁.Closed)
    (h : ((v₀.mapOptLifetimes g).WellFormedL D Δ ↔ (v₁.mapOptLifetimes g).WellFormedL D Δ) ∧
      ((v₀.mapOptLifetimes g).WellFormedL D Δ →
        Compat D (v₀.mapOptLifetimes g) (v₁.mapOptLifetimes g))) :
    (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧ (v₀.WellFormedL D Δ → Compat D v₀ v₁) := by
  have hw₀ := Value.WellFormedL.mapOptLifetimes_iff (Δ := Δ) hD v₀ g hc₀
  have hw₁ := Value.WellFormedL.mapOptLifetimes_iff (Δ := Δ) hD v₁ g hc₁
  have hm₀ := Value.LC_mapOptLifetimes g v₀ hc₀
  have hm₁ := Value.LC_mapOptLifetimes g v₁ hc₁
  refine ⟨hw₀.symm.trans (h.1.trans hw₁), fun hw => ?_⟩
  have hw' := hw₀.mpr hw
  have hw₁' := h.1.mp hw'
  exact Compat.trans
    (Compat.ofShapeRec hw hw' hc₀ hm₀ (Value.shape_mapOptLifetimes g v₀).symm)
    (Compat.trans (h.2 hw') (Compat.symm (Compat.ofShapeRec (hw₁.mp hw₁') hw₁' hc₁ hm₁
      (Value.shape_mapOptLifetimes g v₁).symm)))

/-- The function-pointer step of `subtypeBlock_wellFormedL_compat`. -/
private theorem fnPtr_wellFormedL_compat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
    {βs ιs : List Lifetime} (hβ : βs.length = n') (hι : ιs.length = n)
    (hlen : τs.length = τs'.length)
    (hcl : (Value.fnPtr n C τs τ).Closed) (hcl' : (Value.fnPtr n' C' τs' τ').Closed)
    (hC : LftVarConstraint.Closed (LftVarConstraint.openBody (ιs.map some) C))
    (hC' : LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C'))
    (ihargs : ∀ k (hk : k < τs.length),
      ((τs'[k].openBody (βs.map some)).WellFormedL D Δ ↔
        (τs[k].openBody (ιs.map some)).WellFormedL D Δ) ∧
      ((τs'[k].openBody (βs.map some)).WellFormedL D Δ →
        Compat D (τs'[k].openBody (βs.map some)) (τs[k].openBody (ιs.map some))))
    (ihret : ((τ.openBody (ιs.map some)).WellFormedL D Δ ↔
        (τ'.openBody (βs.map some)).WellFormedL D Δ) ∧
      ((τ.openBody (ιs.map some)).WellFormedL D Δ →
        Compat D (τ.openBody (ιs.map some)) (τ'.openBody (βs.map some)))) :
    ((Value.fnPtr n C τs τ).WellFormedL D Δ ↔ (Value.fnPtr n' C' τs' τ').WellFormedL D Δ) ∧
      ((Value.fnPtr n C τs τ).WellFormedL D Δ →
        Compat D (Value.fnPtr n C τs τ) (Value.fnPtr n' C' τs' τ')) := by
  have hCiff : LftVarConstraint.Closed (LftVarConstraint.openBody (ιs.map some) C) ↔
      LftVarConstraint.Closed (LftVarConstraint.openBody (βs.map some) C') :=
    ⟨fun _ => hC', fun _ => hC⟩
  have hargs : (∀ v ∈ τs, (v.openBody (ιs.map some)).WellFormedL D Δ) ↔
      ∀ v ∈ τs', (v.openBody (βs.map some)).WellFormedL D Δ := by
    constructor
    · intro h w hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
      exact (ihargs i (by omega)).1.mpr (h _ (List.getElem_mem (by omega)))
    · intro h w hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
      exact (ihargs i hi).1.mp (h _ (List.getElem_mem (by omega)))
  rw [Value.WellFormedL.fnPtr_iff_at hD ιs hι hcl, Value.WellFormedL.fnPtr_iff_at hD βs hβ hcl']
  refine ⟨and_congr hCiff (and_congr hargs ihret.1), ?_⟩
  rintro ⟨hC₀, hτs, hτ⟩
  refine .fnPtr rfl rfl hι hβ hlen hC₀ hC' (fun k hk => ?_) (ihret.2 hτ)
  have hw' := (ihargs k hk).1.mpr (hτs _ (List.getElem_mem hk))
  exact ((ihargs k hk).2 hw').symm

/-- The forgettability motive of `subtypeBlock_wellFormedL_compat`. -/
private def wfForgetMotive (D : DeclCtx) (Δ : TyVarCtx) (v : Value) : Prop :=
  match v with
  | .mutBorrow _ τ_p τ_c =>
      τ_c.Closed → τ_p.Closed →
      (τ_c.WellFormedL D Δ ↔ τ_p.WellFormedL D Δ) ∧
        (τ_c.WellFormedL D Δ → Compat D τ_c τ_p)
  | _ => True

/-- Proven together: the two judgements are mutually defined. -/
private theorem subtypeBlock_wellFormedL_compat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁),
      (fun _ v₀ v₁ _ => v₀.Closed → v₁.Closed →
      (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧
        (v₀.WellFormedL D Δ → Compat D v₀ v₁)) Γ v₀ v₁ h) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value} (h : Subtype D Δ Γ Α v₀ v₁),
      (fun _ _ v₀ v₁ _ => v₀.Closed → v₁.Closed →
      (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧
        (v₀.WellFormedL D Δ → Compat D v₀ v₁)) Γ Α v₀ v₁ h) := by
  refine ⟨@SharedSubtype.rec D Δ
      (fun _ v₀ v₁ _ => v₀.Closed → v₁.Closed →
      (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧
        (v₀.WellFormedL D Δ → Compat D v₀ v₁))
      (fun _ _ τ τ' _ => τ.Closed → τ'.Closed →
      (τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ) ∧
        (τ.WellFormedL D Δ → Compat D τ τ'))
      (fun _ _ v₀ v₁ _ => v₀.Closed → v₁.Closed →
      (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧
        (v₀.WellFormedL D Δ → Compat D v₀ v₁))
      (fun _ _ τ τ' _ => τ.Closed → τ'.Closed →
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
      (fun _ v₀ v₁ _ => v₀.Closed → v₁.Closed →
      (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧
        (v₀.WellFormedL D Δ → Compat D v₀ v₁))
      (fun _ _ τ τ' _ => τ.Closed → τ'.Closed →
      (τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ) ∧
        (τ.WellFormedL D Δ → Compat D τ τ'))
      (fun _ _ v₀ v₁ _ => v₀.Closed → v₁.Closed →
      (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧
        (v₀.WellFormedL D Δ → Compat D v₀ v₁))
      (fun _ _ τ τ' _ => τ.Closed → τ'.Closed →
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
      intros; rename_i he₀ he₁ hc₀ hc₁
      have hc : Compat D _ _ := .literalValue he₀ he₁
      exact ⟨hc.wellFormedL_iff hD (by lcv_close), fun _ => hc⟩
  case sSymbolicElim =>
      intros; subst_vars
      exact ⟨by simp, fun _ => .symbolic rfl (.refl rfl)⟩
  case sSymbolicSubtype =>
      intros; rename_i he₀ he₁ h ih hc₀ hc₁
      subst he₀; subst he₁
      have ih := ih (by lcv_close) (by lcv_close)
      exact ⟨by simp, fun _ => .symbolic rfl
        ((ih.2 (by simp)).trans (Compat.symbolic rfl (.refl rfl)).symm)⟩
  case sIfThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ hc₀ hc₁
      subst he₀; subst he₁
      have ih₀ := ih₀ (by lcv_close) (by lcv_close)
      have ih₁ := ih₁ (by lcv_close) (by lcv_close)
      exact ifThenElse_wellFormedL_compat ih₀ ih₁
  case sResLoan =>
      intros; rename_i he₀ he₁ _ _ hp _ _ _ ihc ihf hc₀ hc₁
      subst he₀; subst he₁
      have ihc := ihc (by lcv_close) (by lcv_close)
      have ihf := ihf (by lcv_close) (by lcv_close)
      exact resLoan_wellFormedL_compat ⟨Compat.wellFormedL_iff hD hp (by lcv_close), fun _ => hp⟩ ihc ihf
  case sResBorrow =>
      intros; rename_i he₀ he₁ _ _ _ _ _ ihp ihf hc₀ hc₁
      subst he₀; subst he₁
      have ihp := ihp (by lcv_close) (by lcv_close)
      have ihf := ihf (by lcv_close) (by lcv_close)
      exact resBorrow_wellFormedL_compat hD (by lcv_close) ihp
        ⟨ihf.1.symm, fun hw => (ihf.2 (ihf.1.mpr hw)).symm⟩
  case sResLoanActivate =>
      intros; rename_i he₀ he₁ hd hpc hcf hc₀ hc₁
      subst he₀; subst he₁
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro hw
        exact Value.WellFormedL.mutLoan_iff.mpr
          (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2
      · intro hw
        have hwf := Value.WellFormedL.mutLoan_iff.mp hw
        have hwc := (Compat.wellFormedL_iff hD hcf (by lcv_close)).mpr hwf
        exact Value.WellFormedL.resLoan_iff.mpr
          ⟨hpc, hpc.trans hcf, (Compat.wellFormedL_iff hD hpc (by lcv_close)).mpr hwc, hwc, hwf⟩
      · intro hw
        have hr := Value.WellFormedL.resLoan_iff.mp hw
        exact .resLoan rfl hpc hcf (.trans (hr.1.symm.trans hr.2.1)
          (.symm (.mutLoan rfl (.refl rfl))))
  case sResBorrowActivate =>
      intros; rename_i he₀ he₁ _ hc₀ hc₁
      subst he₀; subst he₁
      exact ⟨resBorrow_wellFormedL_iff, fun _ => .resBorrow rfl (.refl rfl)⟩
  case sResLoanDeadRight =>
      intros; rename_i he₀ he₁ _ hpc hcf _ _ hc₀ hc₁
      subst he₀; subst he₁
      exact ⟨Compat.wellFormedL_iff hD (.mutLoan rfl (.symm (.resLoan rfl hpc hcf hcf))) (by lcv_close),
        fun _ => .mutLoan rfl (.symm (.resLoan rfl hpc hcf hcf))⟩
  case sResBorrowRight =>
      intros; rename_i he₀ he₁ hc₀ hc₁
      subst he₀; subst he₁
      exact ⟨resBorrow_wellFormedL_iff.symm, fun _ => .symm (.resBorrow rfl (.refl rfl))⟩
  case sRefl =>
      intro _ _ _ heq _ _; subst heq
      exact ⟨Iff.rfl, fun _ => .refl rfl⟩
  case sTransRule =>
      intro _ _ _ _ h₀ _ ih₀ ih₁ hc₀ hc₁
      have hcm := (SharedSubtype.closed_iff hD h₀).mp hc₀
      have ih₀ := ih₀ hc₀ hcm
      have ih₁ := ih₁ hcm hc₁
      exact ⟨ih₀.1.trans ih₁.1, fun hw => (ih₀.2 hw).trans (ih₁.2 (ih₀.1.mp hw))⟩
  case sMutBorrow =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ _ ihp ih hc₀ hc₁
      subst he0; subst he1
      have ihp := ihp (by lcv_close) (by lcv_close)
      have ih := ih (by lcv_close) (by lcv_close)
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
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih hc₀ hc₁
      subst he0; subst he1
      have ih := ih (by lcv_close) (by lcv_close)
      refine ⟨by simpa only [Value.WellFormedL.shrBorrow_iff] using ih.1,
        fun hw => .shrBorrow rfl rfl
          (ih.2 (Value.WellFormedL.shrBorrow_iff.mp hw))⟩
  case sMutLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih hc₀ hc₁
      subst he0; subst he1
      have ih := ih (by lcv_close) (by lcv_close)
      refine ⟨by simpa only [Value.WellFormedL.mutLoan_iff] using ih.1, fun hw => ?_⟩
      exact .mutLoan rfl ((ih.2 (Value.WellFormedL.mutLoan_iff.mp hw)).trans
        (Compat.mutLoan rfl (.refl rfl)).symm)
  case sShrLoan =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih hc₀ hc₁
      subst he0; subst he1
      have ih := ih (by lcv_close) (by lcv_close)
      refine ⟨by simpa only [Value.WellFormedL.shrLoan_iff] using ih.1, fun hw => ?_⟩
      exact .shrLoan rfl ((ih.2 (Value.WellFormedL.shrLoan_iff.mp hw)).trans
        (Compat.shrLoan rfl (.refl rfl)).symm)
  case sBox =>
      intro _ _ _ _ _ he0 he1 _ ih hc₀ hc₁
      subst he0; subst he1
      have ih := ih (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Value.WellFormedL.box_iff] using ih.1,
        fun hw => .box rfl rfl (ih.2 (Value.WellFormedL.box_iff.mp hw))⟩
  case sTuple =>
      intro _ _ _ τs τs' he0 he1 hlen _ ih hc₀ hc₁
      subst he0; subst he1
      have ih := fun k hk => ih k hk (by lcv_close) (by lcv_close)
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
      intro _ _ _ _ _ he0 he1 hc _ hc₀ hc₁
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedL.bot_iff] using Compat.wellFormedL_iff hD hc (by lcv_close),
        fun _ => (Compat.bot rfl hc.symm).symm⟩
  case sMutLoanDeadLeft =>
      intro _ _ _ _ _ _ he0 he1 _ _ ih hc₀ hc₁
      subst he0; subst he1
      have ih := ih (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Value.WellFormedL.mutLoan_iff] using ih.1,
        fun hw => .mutLoan rfl (ih.2 (Value.WellFormedL.mutLoan_iff.mp hw))⟩
  case sShrLoanLeft =>
      intro _ _ _ _ _ _ he0 he1 _ ih hc₀ hc₁
      subst he0; subst he1
      have ih := ih (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Value.WellFormedL.shrLoan_iff] using ih.1,
        fun hw => .shrLoan rfl (ih.2 (Value.WellFormedL.shrLoan_iff.mp hw))⟩
  case sMutLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih hc₀ hc₁
      subst he0; subst he1
      have ih := ih (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Value.WellFormedL.mutLoan_iff] using ih.1,
        fun hw => (Compat.mutLoan rfl (ih.2 hw).symm).symm⟩
  case sShrLoanRight =>
      intro _ _ _ _ _ _ he0 he1 _ ih hc₀ hc₁
      subst he0; subst he1
      have ih := ih (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Value.WellFormedL.shrLoan_iff] using ih.1,
        fun hw => (Compat.shrLoan rfl (ih.2 hw).symm).symm⟩
  case sAdt =>
      intros
      rename_i he0 he1 hd hlenα _ hlenτ _ _ _ ih hc₀ hc₁
      subst he0; subst he1
      have ih := fun k hk => ih k hk (by lcv_close) (by lcv_close)
      refine ⟨?_, fun hw => .adt rfl rfl hlenα hlenτ (fun j hj =>
        (ih j hj).2 ((Value.WellFormedL.adt_iff.mp hw).2 _
          (List.getElem_mem hj)))⟩
      simp only [Value.WellFormedL.adt_iff, List.length_map]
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
      intro _ _ _ T n τs τs' υs υs' he0 he1 hlenτ hargs _ hlenυ _ ihf hc₀ hc₁
      subst he0; subst he1
      have ihf := fun k hk => ihf k hk (by lcv_close) (by lcv_close)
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
      exact ⟨⟨fun hw => (Compat.wellFormedL_iff hD (fwd hw) (by lcv_close)).mp hw,
        fun hw => (Compat.wellFormedL_iff hD (bwd hw) (by lcv_close)).mpr hw⟩, fwd⟩
  case sConsAdt =>
      intro _ _ _ T T_d n αs' τs τs' υs τf
        he0 he1 hd hlenα hlenτ hargs _ _ hn hf hlenυ _ ihf hc₀ hc₁
      subst he0; subst he1; subst hf
      have hτc' : ∀ v ∈ τs', v.Closed := by
        have h := hc₁
        simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at h
        exact h.2
      have ihf := fun k (hk : k < υs.length) => ihf k hk (by lcv_close)
        (TypeDecl.fieldTypes_closed hD hd hτc' _ (List.getElem_mem (by omega)))
      have fwd : (Value.cons T n τs υs).WellFormedL D Δ →
          Compat D (.cons T n τs υs) (.adt T (αs'.map LftVar.ofOpt) τs') := by
        intro hw
        exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ (fun k hk =>
          (ihf k hk).2 ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)))
      have bwd : (Value.adt T (αs'.map LftVar.ofOpt) τs').WellFormedL D Δ →
          Compat D (.cons T n τs υs) (.adt T (αs'.map LftVar.ofOpt) τs') := by
        intro hw
        exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ (fun k hk =>
          (ihf k hk).2 ((ihf k hk).1.mpr
            (TypeDecl.fieldTypes_wellFormedL hD hd hw k (by omega) (by lcv_close))))
      exact ⟨⟨fun hw => (Compat.wellFormedL_iff hD (fwd hw) (by lcv_close)).mp hw,
        fun hw => (Compat.wellFormedL_iff hD (bwd hw) (by lcv_close)).mpr hw⟩, fwd⟩
  case sAdtStruct =>
      intro _ _ _ T T_d αs τs τs' υs τf
        he0 he1 hd hlenα hone hlenτ hargs _ _ _ hf hlenυ _ ihf hc₀ hc₁
      subst he0; subst he1; subst hf
      have hτc : ∀ v ∈ τs, v.Closed := by
        have h := hc₀
        simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at h
        exact h.2
      have ihf := fun k (hk : k < (T_d.fieldTypes 0 αs τs).length) => ihf k hk
        (TypeDecl.fieldTypes_closed hD hd hτc _ (List.getElem_mem hk)) (by lcv_close)
      have hn : 0 < T_d.constructors.length := by omega
      have fwd : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ →
          Compat D (.adt T (αs.map LftVar.ofOpt) τs) (.cons T 0 τs' υs) := by
        intro hw
        apply Compat.symm
        exact .consAdt rfl rfl hd hlenα hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hn rfl hlenυ.symm (fun k hk =>
            ((ihf k (by omega)).2
              (TypeDecl.fieldTypes_wellFormedL hD hd hw k (by omega) (by lcv_close))).symm)
      have bwd : (Value.cons T 0 τs' υs).WellFormedL D Δ →
          Compat D (.adt T (αs.map LftVar.ofOpt) τs) (.cons T 0 τs' υs) := by
        intro hw
        apply Compat.symm
        refine .consAdt rfl rfl hd hlenα hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hn rfl hlenυ.symm ?_
        intro k hk
        have hwk := (ihf k (by omega)).1.mpr
          ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        exact ((ihf k (by omega)).2 hwk).symm
      exact ⟨⟨fun hw => (Compat.wellFormedL_iff hD (fwd hw) (by lcv_close)).mp hw,
        fun hw => (Compat.wellFormedL_iff hD (bwd hw) (by lcv_close)).mpr hw⟩, fwd⟩
  case sCovariant => intro _ _ _ _ ih; exact ih
  case sContravariant =>
      intro _ _ _ _ ih hc hc'
      have ih := ih hc' hc
      exact ⟨ih.1.symm, fun hw => (ih.2 (ih.1.mpr hw)).symm⟩
  case sInvariant => intro _ _ _ _ _ ih _; exact ih
  case sFnPtr =>
      intro Γ Γ_fb _ _ τ_fn τ'_fn γ _ n n' C C' τs τs' τ τ' βs ιs _ _ _ _ hΓ_fb hv₀ hv₁ hlen hfr hC' hΓ'
        _ _ hιlen _ hC hsat _ _ ihargs ihret hc₀ hc₁
      subst hΓ_fb
      unfold Value.replaceDead at hv₀ hv₁
      refine wellFormedL_compat_of_mapOptLifetimes (g := Γ.substDead γ) hD hc₀ hc₁ ?_
      have hm₀ : (Value.fnPtr n C τs τ).Closed := hv₀ ▸ Value.LC_mapOptLifetimes _ _ hc₀
      have hm₁ : (Value.fnPtr n' C' τs' τ').Closed := hv₁ ▸ Value.LC_mapOptLifetimes _ _ hc₁
      rw [hv₀, hv₁]
      have hγl : (βs.map some).length = n' := by simp [hfr.1]
      have hιl : (ιs.map some).length = n := by simp [hιlen]
      have hc₀' := hm₀
      have hc₁' := hm₁
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc₀' hc₁'
      have ihargs := fun k (hk : k < τs.length) => ihargs k hk
        (Value.LC_openLft hγl _ [] (hc₁'.2.1 _ (List.getElem_mem (by omega))))
        (Value.LC_openLft hιl _ [] (hc₀'.2.1 _ (List.getElem_mem hk)))
      have ihret := ihret (Value.LC_openLft hιl τ [] hc₀'.2.2) (Value.LC_openLft hγl τ' [] hc₁'.2.2)
      exact fnPtr_wellFormedL_compat hD hfr.1 hιlen hlen hm₀ hm₁ hC hC' ihargs ihret
  case literalValue =>
      intros; rename_i he₀ he₁ hc₀ hc₁
      have hc : Compat D _ _ := .literalValue he₀ he₁
      exact ⟨hc.wellFormedL_iff hD (by lcv_close), fun _ => hc⟩
  case symbolicElim =>
      intros; subst_vars
      exact ⟨by simp, fun _ => .symbolic rfl (.refl rfl)⟩
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ h ih hc₀ hc₁
      subst he₀; subst he₁
      have ih := ih (by lcv_close) (by lcv_close)
      exact ⟨by simp, fun _ => .symbolic rfl
        ((ih.2 (by simp)).trans (Compat.symbolic rfl (.refl rfl)).symm)⟩
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁ hc₀ hc₁
      subst he₀; subst he₁
      have ih₀ := ih₀ (by lcv_close) (by lcv_close)
      have ih₁ := ih₁ (by lcv_close) (by lcv_close)
      exact ifThenElse_wellFormedL_compat ih₀ ih₁
  case fSymbolic => intros; subst_vars; trivial
  case fIfThenElse => intros; subst_vars; trivial
  case resLoan =>
      intros; rename_i he₀ he₁ _ _ _ _ _ _ ihp ihc ihf hc₀ hc₁
      subst he₀; subst he₁
      have ihp := ihp (by lcv_close) (by lcv_close)
      have ihc := ihc (by lcv_close) (by lcv_close)
      have ihf := ihf (by lcv_close) (by lcv_close)
      exact resLoan_wellFormedL_compat
        ⟨ihp.1.symm, fun hw => (ihp.2 (ihp.1.mpr hw)).symm⟩ ihc ihf
  case resBorrow =>
      intros; rename_i he₀ he₁ _ _ _ _ _ ihp ihf hc₀ hc₁
      subst he₀; subst he₁
      have ihp := ihp (by lcv_close) (by lcv_close)
      have ihf := ihf (by lcv_close) (by lcv_close)
      exact resBorrow_wellFormedL_compat hD (by lcv_close) ihp
        ⟨ihf.1.symm, fun hw => (ihf.2 (ihf.1.mpr hw)).symm⟩
  case resLoanActivate =>
      intros; rename_i he₀ he₁ hd hcf hf ih hc₀ hc₁
      subst he₀; subst he₁
      have ih := ih (by lcv_close) (by lcv_close)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro hw
        exact Value.WellFormedL.mutLoan_iff.mpr
          (Value.WellFormedL.resLoan_iff.mp hw).2.2.2.2
      · intro hw
        have hwf := Value.WellFormedL.mutLoan_iff.mp hw
        have hwc := (Compat.wellFormedL_iff hD hcf (by lcv_close)).mpr hwf
        have hpc := (ih.2 hwc).symm
        exact Value.WellFormedL.resLoan_iff.mpr
          ⟨hpc, hpc.trans hcf, ih.1.mp hwc, hwc, hwf⟩
      · intro hw
        have hr := Value.WellFormedL.resLoan_iff.mp hw
        exact .resLoan rfl hr.1 hcf (.trans (hr.1.symm.trans hr.2.1)
          (.symm (.mutLoan rfl (.refl rfl))))
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ _ hc₀ hc₁
      subst he₀; subst he₁
      exact ⟨resBorrow_wellFormedL_iff, fun _ => .resBorrow rfl (.refl rfl)⟩
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ _ hpc hcf _ _ hc₀ hc₁
      subst he₀; subst he₁
      exact ⟨Compat.wellFormedL_iff hD (.mutLoan rfl (.symm (.resLoan rfl hpc hcf hcf))) (by lcv_close),
        fun _ => .mutLoan rfl (.symm (.resLoan rfl hpc hcf hcf))⟩
  case resBorrowRight =>
      intros; rename_i he₀ he₁ hc₀ hc₁
      subst he₀; subst he₁
      exact ⟨resBorrow_wellFormedL_iff.symm, fun _ => .symm (.resBorrow rfl (.refl rfl))⟩
  case fResLoan => intros; subst_vars; trivial
  case fResBorrow => intros; subst_vars; trivial
  case refl =>
      intro _ _ _ _ he₀ _ _; subst he₀
      exact ⟨Iff.rfl, fun _ => .refl rfl⟩
  case transRule =>
      intro _ _ _ _ _ h₀ _ ih₀ ih₁ hc₀ hc₁
      have hcm := (Subtype.closed_iff hD h₀).mp hc₀
      have ih₀ := ih₀ hc₀ hcm
      have ih₁ := ih₁ hcm hc₁
      exact ⟨ih₀.1.trans ih₁.1,
        fun hw => (ih₀.2 hw).trans (ih₁.2 (ih₀.1.mp hw))⟩
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ _ ihp ihc hc₀ hc₁
      subst he0; subst he1
      have ihp := ihp (by lcv_close) (by lcv_close)
      have ihc := ihc (by lcv_close) (by lcv_close)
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
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih hc₀ hc₁
      subst he0; subst he1
      have ih := ih (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Value.WellFormedL.shrBorrow_iff] using ih.1,
        fun hw => .shrBorrow rfl rfl (ih.2 (Value.WellFormedL.shrBorrow_iff.mp hw))⟩
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih hc₀ hc₁
      subst he0; subst he1
      have ih := ih (by lcv_close) (by lcv_close)
      refine ⟨by simpa only [Value.WellFormedL.mutLoan_iff] using ih.1, fun hw => ?_⟩
      exact .mutLoan rfl ((ih.2 (Value.WellFormedL.mutLoan_iff.mp hw)).trans
        (Compat.mutLoan rfl (.refl rfl)).symm)
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ ih hc₀ hc₁
      subst he0; subst he1
      have ih := ih (by lcv_close) (by lcv_close)
      refine ⟨by simpa only [Value.WellFormedL.shrLoan_iff] using ih.1, fun hw => ?_⟩
      exact .shrLoan rfl ((ih.2 (Value.WellFormedL.shrLoan_iff.mp hw)).trans
        (Compat.shrLoan rfl (.refl rfl)).symm)
  case shrLoanSubsumed =>
      /- The target is the inner type itself, so — exactly as in
         `Subtype-SharedLoan-Dead-Left` — the source's shared loan is simply
         dropped by `Compat-SharedLoan`. -/
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ ih hc₀ hc₁
      subst he0; subst he1
      have ih := ih (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Value.WellFormedL.shrLoan_iff] using ih.1,
        fun hw => .shrLoan rfl (ih.2 (Value.WellFormedL.shrLoan_iff.mp hw))⟩
  case box =>
      intro _ _ _ _ _ _ he0 he1 _ ih hc₀ hc₁
      subst he0; subst he1
      have ih := ih (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Value.WellFormedL.box_iff] using ih.1,
        fun hw => .box rfl rfl (ih.2 (Value.WellFormedL.box_iff.mp hw))⟩
  case tuple =>
      intro _ _ _ _ τs τs' he0 he1 hlen _ ih hc₀ hc₁
      subst he0; subst he1
      have ih := fun k hk => ih k hk (by lcv_close) (by lcv_close)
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
      intro _ _ _ _ _ _ he0 he1 _ hc _ _ hc₀ hc₁
      subst he0; subst he1
      exact ⟨by simpa only [Value.WellFormedL.bot_iff]
          using (Compat.wellFormedL_iff hD hc (by lcv_close)).symm,
        fun _ => (Compat.bot rfl hc).symm⟩
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih hc₀ hc₁
      subst he0; subst he1
      have ih := ih (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Value.WellFormedL.mutLoan_iff] using ih.1,
        fun hw => .mutLoan rfl (ih.2 (Value.WellFormedL.mutLoan_iff.mp hw))⟩
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih hc₀ hc₁
      subst he0; subst he1
      have ih := ih (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Value.WellFormedL.shrLoan_iff] using ih.1,
        fun hw => .shrLoan rfl (ih.2 (Value.WellFormedL.shrLoan_iff.mp hw))⟩
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ he0 he1 _ _ ih _ hc₀ hc₁
      subst he0; subst he1
      have ih := ih (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Value.WellFormedL.mutLoan_iff] using ih.1,
        fun hw => (Compat.mutLoan rfl (ih.2 hw).symm).symm⟩
  case mutLoanSame =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih hc₀ hc₁
      subst he0; subst he1
      have ih := ih (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Value.WellFormedL.mutLoan_iff] using ih.1,
        fun hw => (Compat.mutLoan rfl (ih.2 hw).symm).symm⟩
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih hc₀ hc₁
      subst he0; subst he1
      have ih := ih (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Value.WellFormedL.shrLoan_iff] using ih.1,
        fun hw => (Compat.shrLoan rfl (ih.2 hw).symm).symm⟩
  case adt =>
      intro _ _ _ _ T T_d αs αs' τs τs' he0 he1 hd hlenα _ hlenτ _ _ _ ih hc₀ hc₁
      subst he0; subst he1
      have ih := fun k hk => ih k hk (by lcv_close) (by lcv_close)
      refine ⟨?_, fun hw => .adt rfl rfl hlenα hlenτ (fun j hj =>
        (ih j hj).2 ((Value.WellFormedL.adt_iff.mp hw).2 _
          (List.getElem_mem hj)))⟩
      simp only [Value.WellFormedL.adt_iff, List.length_map]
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
      intro _ _ _ _ T n τs τs' υs υs' he0 he1 hlenτ hargs _ hlenυ _ ihf hc₀ hc₁
      subst he0; subst he1
      have ihf := fun k hk => ihf k hk (by lcv_close) (by lcv_close)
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
      exact ⟨⟨fun hw => (Compat.wellFormedL_iff hD (fwd hw) (by lcv_close)).mp hw,
        fun hw => (Compat.wellFormedL_iff hD (bwd hw) (by lcv_close)).mpr hw⟩, fwd⟩
  case consAdt =>
      intro _ _ _ _ T T_d n αs' τs τs' υs τf
        he0 he1 hd hlenα hlenτ hargs _ _ hn hf hlenυ _ ihf hc₀ hc₁
      subst he0; subst he1; subst hf
      have hτc' : ∀ v ∈ τs', v.Closed := by
        have h := hc₁
        simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at h
        exact h.2
      have ihf := fun k (hk : k < υs.length) => ihf k hk (by lcv_close)
        (TypeDecl.fieldTypes_closed hD hd hτc' _ (List.getElem_mem (by omega)))
      have fwd : (Value.cons T n τs υs).WellFormedL D Δ →
          Compat D (.cons T n τs υs) (.adt T (αs'.map LftVar.ofOpt) τs') := by
        intro hw
        exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ (fun k hk =>
          (ihf k hk).2 ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)))
      have bwd : (Value.adt T (αs'.map LftVar.ofOpt) τs').WellFormedL D Δ →
          Compat D (.cons T n τs υs) (.adt T (αs'.map LftVar.ofOpt) τs') := by
        intro hw
        exact .consAdt rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ (fun k hk =>
          (ihf k hk).2 ((ihf k hk).1.mpr
            (TypeDecl.fieldTypes_wellFormedL hD hd hw k (by omega) (by lcv_close))))
      exact ⟨⟨fun hw => (Compat.wellFormedL_iff hD (fwd hw) (by lcv_close)).mp hw,
        fun hw => (Compat.wellFormedL_iff hD (bwd hw) (by lcv_close)).mpr hw⟩, fwd⟩
  case adtStruct =>
      intro _ _ _ _ T T_d αs τs τs' υs τf
        he0 he1 hd hlenα hone hlenτ hargs _ _ _ hf hlenυ _ ihf hc₀ hc₁
      subst he0; subst he1; subst hf
      have hτc : ∀ v ∈ τs, v.Closed := by
        have h := hc₀
        simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at h
        exact h.2
      have ihf := fun k (hk : k < (T_d.fieldTypes 0 αs τs).length) => ihf k hk
        (TypeDecl.fieldTypes_closed hD hd hτc _ (List.getElem_mem hk)) (by lcv_close)
      have hn : 0 < T_d.constructors.length := by omega
      have fwd : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ →
          Compat D (.adt T (αs.map LftVar.ofOpt) τs) (.cons T 0 τs' υs) := by
        intro hw
        apply Compat.symm
        exact .consAdt rfl rfl hd hlenα hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hn rfl hlenυ.symm (fun k hk =>
            ((ihf k (by omega)).2
              (TypeDecl.fieldTypes_wellFormedL hD hd hw k (by omega) (by lcv_close))).symm)
      have bwd : (Value.cons T 0 τs' υs).WellFormedL D Δ →
          Compat D (.adt T (αs.map LftVar.ofOpt) τs) (.cons T 0 τs' υs) := by
        intro hw
        apply Compat.symm
        refine .consAdt rfl rfl hd hlenα hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hn rfl hlenυ.symm ?_
        intro k hk
        have hwk := (ihf k (by omega)).1.mpr
          ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        exact ((ihf k (by omega)).2 hwk).symm
      exact ⟨⟨fun hw => (Compat.wellFormedL_iff hD (fwd hw) (by lcv_close)).mp hw,
        fun hw => (Compat.wellFormedL_iff hD (bwd hw) (by lcv_close)).mpr hw⟩, fwd⟩
  case covariant => intro _ _ _ _ ih; exact ih
  case contravariant =>
      intro _ _ _ _ ih hc hc'
      have ih := ih hc' hc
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
      intro Γ Γ_fb _ _ _ τ_fn τ'_fn γ _ n n' C C' τs τs' τ τ' βs ιs _ _ _ _ hΓ_fb hv₀ hv₁ hlen hfr hC' hΓ'
        _ _ hιlen _ hC hsat _ _ ihargs ihret hc₀ hc₁
      subst hΓ_fb
      unfold Value.replaceDead at hv₀ hv₁
      refine wellFormedL_compat_of_mapOptLifetimes (g := Γ.substDead γ) hD hc₀ hc₁ ?_
      have hm₀ : (Value.fnPtr n C τs τ).Closed := hv₀ ▸ Value.LC_mapOptLifetimes _ _ hc₀
      have hm₁ : (Value.fnPtr n' C' τs' τ').Closed := hv₁ ▸ Value.LC_mapOptLifetimes _ _ hc₁
      rw [hv₀, hv₁]
      have hγl : (βs.map some).length = n' := by simp [hfr.1]
      have hιl : (ιs.map some).length = n := by simp [hιlen]
      have hc₀' := hm₀
      have hc₁' := hm₁
      simp only [Value.Closed, Value.ClosedIn, Values.LC_iff] at hc₀' hc₁'
      have ihargs := fun k (hk : k < τs.length) => ihargs k hk
        (Value.LC_openLft hγl _ [] (hc₁'.2.1 _ (List.getElem_mem (by omega))))
        (Value.LC_openLft hιl _ [] (hc₀'.2.1 _ (List.getElem_mem hk)))
      have ihret := ihret (Value.LC_openLft hιl τ [] hc₀'.2.2) (Value.LC_openLft hγl τ' [] hc₁'.2.2)
      exact fnPtr_wellFormedL_compat hD hfr.1 hιlen hlen hm₀ hm₁ hC hC' ihargs ihret
/-- **Shared subtyping preserves well-formedness, and a shared-subtyping
derivation between well-formed values is a compatibility** (closed world).

The preservation half is an equivalence because `SharedSubtype-Adt` compares its
type arguments at a *variance*, so a contravariant argument is related in the
opposite direction. Closedness of the source is needed: for a type with a
dangling bound lifetime, the rigid `Compat-Refl` borrows inside a function
pointer can make one side well formed and not the other. -/
theorem SharedSubtype.wellFormedL_compat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁)
    (hc : v₀.Closed := by lcv_close) :
    (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧
      (v₀.WellFormedL D Δ → Compat D v₀ v₁) :=
  (subtypeBlock_wellFormedL_compat hD).1 h hc ((h.closed_iff hD).mp hc)

/-- **Subtyping preserves well-formedness, and a subtyping derivation between
well-formed values is a compatibility** (closed world). -/
theorem Subtype.wellFormedL_compat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (hc : v₀.Closed := by lcv_close) :
    (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧
      (v₀.WellFormedL D Δ → Compat D v₀ v₁) :=
  (subtypeBlock_wellFormedL_compat hD).2 h hc ((h.closed_iff hD).mp hc)

/-- **Shared subtyping preserves well-formedness** (closed world). -/
theorem SharedSubtype.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁)
    (hc : v₀.Closed := by lcv_close) :
    v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ :=
  (h.wellFormedL_compat hD hc).1

/-- **Variance-indexed shared subtyping preserves well-formedness** (closed
    world). -/
theorem SharedSubtypeV.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Value}
    (h : SharedSubtypeV D Δ Γ p τ τ') (hc : τ.Closed := by lcv_close) :
    τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ := by
  cases h with
  | covariant h => exact h.wellFormedL_iff hD hc
  | contravariant h => exact (h.wellFormedL_iff hD ((h.closed_iff hD).mpr hc)).symm
  | invariant h _ => exact h.wellFormedL_iff hD hc

/-- Shared subtyping implies compatibility. Only the *source* needs to be well
    formed (and closed): shared subtyping preserves well-formedness. -/
theorem SharedSubtype.toCompatRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ Γ v₀ v₁) (h₀ : v₀.WellFormedL D Δ)
    (hc : v₀.Closed := by lcv_close) :
    Compat D v₀ v₁ :=
  (h.wellFormedL_compat hD hc).2 h₀

/-- `SharedSubtype.toCompat` read from the *target*: preservation is an
    equivalence, so either endpoint's well-formedness will do. -/
theorem SharedSubtype.toCompatRec_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ Γ v₀ v₁) (h₁ : v₁.WellFormedL D Δ)
    (hc : v₁.Closed := by lcv_close) :
    Compat D v₀ v₁ :=
  have hc₀ := (h.closed_iff hD).mpr hc
  (h.wellFormedL_compat hD hc₀).2 ((h.wellFormedL_compat hD hc₀).1.mpr h₁)

/-- **Subtyping preserves well-formedness** (closed world). -/
theorem Subtype.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (hc : v₀.Closed := by lcv_close) :
    v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ :=
  (h.wellFormedL_compat hD hc).1

/-- **Variance-indexed subtyping preserves well-formedness** (closed world). -/
theorem SubtypeV.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Value}
    (h : SubtypeV D Δ Γ p τ τ') (hc : τ.Closed := by lcv_close) :
    τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ := by
  cases h with
  | covariant h => exact h.wellFormedL_iff hD hc
  | contravariant h => exact (h.wellFormedL_iff hD ((h.closed_iff hD).mpr hc)).symm
  | invariant h _ => exact h.wellFormedL_iff hD hc

/-- Subtyping implies compatibility. Only the *source* needs to be well formed
    (and closed): subtyping preserves well-formedness. -/
theorem Subtype.toCompatRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₀ : v₀.WellFormedL D Δ)
    (hc : v₀.Closed := by lcv_close) : Compat D v₀ v₁ :=
  (h.wellFormedL_compat hD hc).2 h₀

/-- `Subtype.toCompat` read from the *target*. -/
theorem Subtype.toCompatRec_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₁ : v₁.WellFormedL D Δ)
    (hc : v₁.Closed := by lcv_close) : Compat D v₀ v₁ :=
  have hc₀ := (h.closed_iff hD).mpr hc
  (h.wellFormedL_compat hD hc₀).2 ((h.wellFormedL_compat hD hc₀).1.mpr h₁)

/-! ### Well-formed layouts

`Value.WellFormedLayout` is the closed part of `Value.WellFormedL`. Compatibility and
(shared) subtyping relate closed types to closed types
(`Compat.closed_iff`, `SharedSubtype.closed_iff`, `Subtype.closed_iff`), so they
preserve well-formed layouts outright. They do not preserve the
`callable` part of well-formedness (`Value.WellFormedCS`): compatibility
ignores `⊥` and loans. -/

/-- **`Compat` preserves well-formed layouts.** -/
theorem Compat.wellFormedLayout_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {τ τ' : Value} (h : Compat D τ τ') :
    τ.WellFormedLayout D Δ ↔ τ'.WellFormedLayout D Δ := by
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have hc := hw.closed τ
    exact Value.WellFormedLayout.iff_closed_L.mpr
      ⟨(h.closed_iff hD).mp hc, (h.wellFormedL_iff hD hc).mp hw.toL⟩
  · have hc := (h.closed_iff hD).mpr (hw.closed τ')
    exact Value.WellFormedLayout.iff_closed_L.mpr ⟨hc, (h.wellFormedL_iff hD hc).mpr hw.toL⟩

/-- **Shared subtyping preserves well-formed layouts.** -/
theorem SharedSubtype.wellFormedLayout_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value} (h : SharedSubtype D Δ Γ v₀ v₁) :
    v₀.WellFormedLayout D Δ ↔ v₁.WellFormedLayout D Δ := by
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have hc := hw.closed v₀
    exact Value.WellFormedLayout.iff_closed_L.mpr
      ⟨(h.closed_iff hD).mp hc, (h.wellFormedL_iff hD hc).mp hw.toL⟩
  · have hc := (h.closed_iff hD).mpr (hw.closed v₁)
    exact Value.WellFormedLayout.iff_closed_L.mpr ⟨hc, (h.wellFormedL_iff hD hc).mpr hw.toL⟩

/-- **Subtyping preserves well-formed layouts.** -/
theorem Subtype.wellFormedLayout_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) :
    v₀.WellFormedLayout D Δ ↔ v₁.WellFormedLayout D Δ := by
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have hc := hw.closed v₀
    exact Value.WellFormedLayout.iff_closed_L.mpr
      ⟨(h.closed_iff hD).mp hc, (h.wellFormedL_iff hD hc).mp hw.toL⟩
  · have hc := (h.closed_iff hD).mpr (hw.closed v₁)
    exact Value.WellFormedLayout.iff_closed_L.mpr ⟨hc, (h.wellFormedL_iff hD hc).mpr hw.toL⟩

/-- **Variance-indexed shared subtyping preserves well-formed layouts.** -/
theorem SharedSubtypeV.wellFormedLayout_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Value}
    (h : SharedSubtypeV D Δ Γ p τ τ') :
    τ.WellFormedLayout D Δ ↔ τ'.WellFormedLayout D Δ := by
  cases h with
  | covariant h => exact h.wellFormedLayout_iff hD
  | contravariant h => exact (h.wellFormedLayout_iff hD).symm
  | invariant h _ => exact h.wellFormedLayout_iff hD

/-- **Variance-indexed subtyping preserves well-formed layouts.** -/
theorem SubtypeV.wellFormedLayout_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Value}
    (h : SubtypeV D Δ Γ p τ τ') :
    τ.WellFormedLayout D Δ ↔ τ'.WellFormedLayout D Δ := by
  cases h with
  | covariant h => exact h.wellFormedLayout_iff hD
  | contravariant h => exact (h.wellFormedLayout_iff hD).symm
  | invariant h _ => exact h.wellFormedLayout_iff hD

/-- Shared subtyping from a well-formed source is a compatibility. -/
theorem SharedSubtype.toCompat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ Γ v₀ v₁) (h₀ : v₀.WellFormed D Δ) :
    Compat D v₀ v₁ :=
  h.toCompatRec hD h₀.toL (h₀.closed v₀)

/-- Shared subtyping to a well-formed target is a compatibility. -/
theorem SharedSubtype.toCompat_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Value}
    (h : SharedSubtype D Δ Γ v₀ v₁) (h₁ : v₁.WellFormed D Δ) :
    Compat D v₀ v₁ :=
  h.toCompatRec_target hD h₁.toL (h₁.closed v₁)

/-- Subtyping from a well-formed source is a compatibility. -/
theorem Subtype.toCompat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₀ : v₀.WellFormed D Δ) : Compat D v₀ v₁ :=
  h.toCompatRec hD h₀.toL (h₀.closed v₀)

/-- Subtyping to a well-formed target is a compatibility. -/
theorem Subtype.toCompat_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₁ : v₁.WellFormed D Δ) : Compat D v₀ v₁ :=
  h.toCompatRec_target hD h₁.toL (h₁.closed v₁)

end BorrowCheck.BC

end
