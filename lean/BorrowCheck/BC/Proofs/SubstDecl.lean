module

public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.SubstDeclSyntax
public import BorrowCheck.BC.Reorganization
public import BorrowCheck.BC.FunDeclWellFormed
public import BorrowCheck.Tactics.LCv
public import BorrowCheck.BC.Proofs.OpenMap

@[expose] public section

/-!
# Instantiation and well-formedness

The arity invariant `Ty.ArityOk`, and the preservation of well-formedness and
compatibility by declaration instantiation and lifetime maps. The purely
syntactic commutation lemmas live in `SubstDeclSyntax`.
-/

namespace BorrowCheck.BC

/-- Two sets of variants with the same image under a map have the same variants,
    up to the map. -/
theorem Variants.lookup_of_map_optMap_eq {f : Ty → Ty} {V V' : List (Option (List Ty))}
    (h : V'.map (Option.map (List.map f)) = V.map (Option.map (List.map f))) {n : Nat}
    {υs : List Ty} (hn : Variants.lookup V n = some υs) :
    ∃ υs', Variants.lookup V' n = some υs' ∧ υs'.map f = υs.map f := by
  have := congrArg (fun W => Variants.lookup W n) h
  simp only [Variants.lookup_map_optMap, hn, Option.map_some] at this
  exact Option.map_eq_some_iff.mp this

theorem Variants.closedIn_iff_tys {A : List Nat} {V : List (Option (List Ty))} :
    Variants.ClosedIn A V ↔ ∀ υs, some υs ∈ V → Tys.ClosedIn A υs :=
  Variants.LC_iff.trans (forall_congr' fun _ => imp_congr_right fun _ => Tys.LC_iff.symm)


/-! ### The arity invariant carried by the substitution lemma

`Subtype-Cons-Adt` and `Subtype-Adt-Struct` compare their fields against
`fieldTypes`, and `Ty.substDecl_substDecl` only composes when enough type
arguments were supplied. `WellTyped` records that, but it also records the
field *layout*, which the subtyping induction would then have to re-establish.
`ArityOk` keeps only what is needed, and is consequently closed under
instantiation with no side conditions. -/

mutual
/-- Every ADT node is applied to exactly its declared number of type
    arguments. -/
def Ty.ArityOk (D : DeclCtx) : Ty → Prop
  | .lit _ => True
  | .var _ => True
  | .tuple τs => Tys.ArityOk D τs
  | .mutBorrow _ τ_p τ_c => τ_p.ArityOk D ∧ τ_c.ArityOk D
  | .shrBorrow _ τ => τ.ArityOk D
  | .mutLoan _ τ => τ.ArityOk D
  | .shrLoan _ τ => τ.ArityOk D
  | .resLoan _ τ_p τ_c _ τ_f => τ_p.ArityOk D ∧ τ_c.ArityOk D ∧ τ_f.ArityOk D
  | .resBorrow _ τ_p _ τ_f => τ_p.ArityOk D ∧ τ_f.ArityOk D
  | .box τ => τ.ArityOk D
  | .adt T _ τs =>
      ∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.typeVars.length = τs.length ∧ Tys.ArityOk D τs
  | .cons T _ τs υs =>
      ∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.typeVars.length = τs.length ∧
        Tys.ArityOk D τs ∧ Tys.ArityOk D υs
  | .bot τ => τ.ArityOk D
  | .fnPtr _ _ τs τ => Tys.ArityOk D τs ∧ τ.ArityOk D
  | .symbolic _ _ => True
  | .ifThenElse _ τ₀ τ₁ => τ₀.ArityOk D ∧ τ₁.ArityOk D
  | .variants T τs V =>
      ∃ T_d, D.HasTypeDecl T T_d ∧
        T_d.typeVars.length = τs.length ∧
        Tys.ArityOk D τs ∧ Variants.ArityOk D V

def Tys.ArityOk (D : DeclCtx) : List Ty → Prop
  | [] => True
  | τ :: τs => τ.ArityOk D ∧ Tys.ArityOk D τs

/-- `Ty.ArityOk` on the field types of a set of variants. -/
def Variants.ArityOk (D : DeclCtx) : List (Option (List Ty)) → Prop
  | [] => True
  | υs? :: V => OptTys.ArityOk D υs? ∧ Variants.ArityOk D V

/-- `Ty.ArityOk` on optional field types. -/
def OptTys.ArityOk (D : DeclCtx) : Option (List Ty) → Prop
  | none => True
  | some υs => Tys.ArityOk D υs
end

theorem Variants.ArityOk_iff {D : DeclCtx} {V : List (Option (List Ty))} :
    Variants.ArityOk D V ↔ ∀ υs, some υs ∈ V → Tys.ArityOk D υs := by
  induction V with
  | nil => simp [Variants.ArityOk]
  | cons υs? V ih =>
      simp only [Variants.ArityOk, ih, List.mem_cons]
      cases υs? with
      | none => simp [OptTys.ArityOk]
      | some υs => simp [OptTys.ArityOk]

/-- Mapping the field types of a set of variants preserves the arity invariant
    as soon as it does on each field type. -/
theorem Variants.ArityOk.map_iff {D : DeclCtx} {f : Ty → Ty} {V : List (Option (List Ty))}
    (ih : ∀ υs, some υs ∈ V → (Tys.ArityOk D (υs.map f) ↔ Tys.ArityOk D υs)) :
    Variants.ArityOk D (V.map (Option.map (List.map f))) ↔ Variants.ArityOk D V := by
  simp only [Variants.ArityOk_iff]
  constructor
  · intro h υs hυs
    exact (ih υs hυs).mp (h _ (Variants.some_mem_map_optMap.mpr ⟨υs, hυs, rfl⟩))
  · intro h υs hυs
    obtain ⟨υs₀, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs
    exact (ih υs₀ h₀).mpr (h υs₀ h₀)

theorem Tys.ArityOk.get {D : DeclCtx} {τs : List Ty}
    (h : Tys.ArityOk D τs) (i : Nat) (hi : i < τs.length) :
    τs[i].ArityOk D := by
  induction τs generalizing i with
  | nil => simp at hi
  | cons τ τs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

private theorem Tys.ArityOk.of_forall {D : DeclCtx} {τs : List Ty}
    (h : ∀ τ ∈ τs, τ.ArityOk D) : Tys.ArityOk D τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨h τ (by simp), ih (fun w hw => h w (by simp [hw]))⟩

theorem Tys.ArityOk.mem {D : DeclCtx} {τs : List Ty}
    (h : Tys.ArityOk D τs) {τ : Ty} (hτ : τ ∈ τs) : τ.ArityOk D := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
  exact h.get i hi

private theorem Tys.ArityOk.congr {D : DeclCtx} {τs τs' : List Ty}
    (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), τs[i].ArityOk D ↔ τs'[i].ArityOk D) :
    Tys.ArityOk D τs ↔ Tys.ArityOk D τs' := by
  constructor
  · intro ha
    apply Tys.ArityOk.of_forall
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact (h i (by omega)).mp (ha.get i (by omega))
  · intro ha
    apply Tys.ArityOk.of_forall
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
    exact (h i hi).mpr (ha.get i (by omega))


private theorem Tys.ArityOk.map {D : DeclCtx} {f : Ty → Ty} {vs : List Ty}
    (ih : ∀ v ∈ vs, v.ArityOk D → (f v).ArityOk D) (h : Tys.ArityOk D vs) :
    Tys.ArityOk D (vs.map f) := by
  refine Tys.ArityOk.of_forall (fun w hw => ?_)
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hw
  exact ih v hv (h.mem hv)

private theorem Variants.ArityOk.map {D : DeclCtx} {f : Ty → Ty} {V : List (Option (List Ty))}
    (ih : ∀ υs, some υs ∈ V → ∀ v ∈ υs, v.ArityOk D → (f v).ArityOk D)
    (h : Variants.ArityOk D V) :
    Variants.ArityOk D (V.map (Option.map (List.map f))) := by
  rw [Variants.ArityOk_iff] at h ⊢
  intro υs hυs
  obtain ⟨υs₀, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs
  exact Tys.ArityOk.map (ih υs₀ h₀) (h υs₀ h₀)

/-- The arity invariant is closed under shifting bound lifetimes. -/
private theorem Ty.ArityOk.shiftLft {D : DeclCtx} :
    ∀ τ : Ty, ∀ c, τ.ArityOk D → (τ.shiftLft c).ArityOk D := by
  refine Ty.induct ?cLit ?cVar ?cMutBorrow ?cMutLoan ?cShrBorrow ?cShrLoan
    ?cResBorrow ?cResLoan ?cBox ?cTuple ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
        ?cVariants
  case cLit => intro _ _ _; simp only [Ty.shiftLft, Ty.ArityOk]
  case cVar => intro _ _ _; simp only [Ty.shiftLft, Ty.ArityOk]
  case cSymbolic => intro _ _ _ _; simp only [Ty.shiftLft, Ty.ArityOk]
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ c h
      simp only [Ty.shiftLft, Ty.ArityOk] at h ⊢
      exact ⟨ih₀ c h.1, ih₁ c h.2⟩
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf c h
      simp only [Ty.shiftLft, Ty.ArityOk] at h ⊢
      exact ⟨ihp c h.1, ihc c h.2.1, ihf c h.2.2⟩
  case cResBorrow =>
      intro _ _ _ _ ihp ihf c h
      simp only [Ty.shiftLft, Ty.ArityOk] at h ⊢
      exact ⟨ihp c h.1, ihf c h.2⟩
  case cTuple =>
      intro vs ih c h
      simp only [Ty.shiftLft, Ty.ArityOk] at h ⊢
      exact Tys.ArityOk.map (fun v hv => ih v hv c) h
  case cMutBorrow =>
      intro _ τ_p τ_c ihp ihc c h
      simp only [Ty.shiftLft, Ty.ArityOk] at h ⊢
      exact ⟨ihp c h.1, ihc c h.2⟩
  case cShrBorrow | cMutLoan | cShrLoan =>
      intro _ τ ih c h
      simp only [Ty.shiftLft, Ty.ArityOk] at h ⊢
      exact ih c h
  case cBox | cBot =>
      intro τ ih c h
      simp only [Ty.shiftLft, Ty.ArityOk] at h ⊢
      exact ih c h
  case cAdt =>
      intro T as vs ih c h
      simp only [Ty.shiftLft, Ty.ArityOk] at h ⊢
      obtain ⟨U_d, hd, hlen, hargs'⟩ := h
      exact ⟨U_d, hd, by simpa using hlen, Tys.ArityOk.map (fun v hv => ih v hv c) hargs'⟩
  case cCons =>
      intro T n vs υs ihτ ihυ c h
      simp only [Ty.shiftLft, Ty.ArityOk] at h ⊢
      obtain ⟨U_d, hd, hlen, hargs', hfields⟩ := h
      exact ⟨U_d, hd, by simpa using hlen,
        Tys.ArityOk.map (fun v hv => ihτ v hv c) hargs',
        Tys.ArityOk.map (fun v hv => ihυ v hv c) hfields⟩
  case cFnPtr =>
      intro n C vs τ ihs ih c h
      simp only [Ty.shiftLft, Ty.ArityOk] at h ⊢
      exact ⟨Tys.ArityOk.map (fun v hv => ihs v hv (c + 1)) h.1, ih (c + 1) h.2⟩
  case cVariants =>
      intro T vs V ihτ ihV c h
      rw [Ty.shiftLft_variants]
      simp only [Ty.ArityOk] at h ⊢
      obtain ⟨U_d, hd, hlen, hargs', hV⟩ := h
      exact ⟨U_d, hd, by simpa using hlen, Tys.ArityOk.map (fun v hv => ihτ v hv c) hargs',
        Variants.ArityOk.map (fun υs hυs v hv => ihV υs hυs v hv c) hV⟩

private theorem Tys.ArityOk.map_iff {D : DeclCtx} {f : Ty → Ty} {vs : List Ty}
    (ih : ∀ v ∈ vs, (f v).ArityOk D ↔ v.ArityOk D) :
    Tys.ArityOk D (vs.map f) ↔ Tys.ArityOk D vs := by
  induction vs with
  | nil => exact Iff.rfl
  | cons v vs ihv =>
      simp only [List.map_cons, Tys.ArityOk]
      exact and_congr (ih v (by simp)) (ihv (fun w hw => ih w (by simp [hw])))

/-- Opening bound lifetimes does not affect the arity invariant. -/
theorem Ty.ArityOk.openLft_iff {D : DeclCtx} (βs : List (Option Lifetime)) :
    ∀ τ : Ty, ∀ k, (τ.open βs k).ArityOk D ↔ τ.ArityOk D := by
  refine Ty.induct ?cLit ?cVar ?cMutBorrow ?cMutLoan ?cShrBorrow ?cShrLoan
    ?cResBorrow ?cResLoan ?cBox ?cTuple ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
        ?cVariants
  case cLit | cVar | cSymbolic => intros; simp only [Ty.open]
  case cTuple =>
      intro vs ih k
      simp only [Ty.open, Ty.ArityOk]
      exact Tys.ArityOk.map_iff (fun v hv => ih v hv k)
  case cMutBorrow =>
      intro _ p q ihp ihq k
      simp only [Ty.open, Ty.ArityOk, ihp k, ihq k]
  case cShrBorrow | cMutLoan | cShrLoan =>
      intro _ τ ih k
      simp only [Ty.open, Ty.ArityOk, ih k]
  case cBox | cBot =>
      intro τ ih k
      simp only [Ty.open, Ty.ArityOk, ih k]
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf k
      simp only [Ty.open, Ty.ArityOk, ihp k, ihc k, ihf k]
  case cResBorrow =>
      intro _ _ _ _ ihp ihf k
      simp only [Ty.open, Ty.ArityOk, ihp k, ihf k]
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ k
      simp only [Ty.open, Ty.ArityOk, ih₀ k, ih₁ k]
  case cAdt =>
      intro T as vs ih k
      simp only [Ty.open, Ty.ArityOk, List.length_map,
        Tys.ArityOk.map_iff (fun v hv => ih v hv k)]
  case cCons =>
      intro T n vs υs ihτ ihυ k
      simp only [Ty.open, Ty.ArityOk, List.length_map,
        Tys.ArityOk.map_iff (fun v hv => ihτ v hv k),
        Tys.ArityOk.map_iff (fun v hv => ihυ v hv k)]
  case cFnPtr =>
      intro n C vs τ ihs ih k
      simp only [Ty.open, Ty.ArityOk, ih (k + 1),
        Tys.ArityOk.map_iff (fun v hv => ihs v hv (k + 1))]
  case cVariants =>
      intro T vs V ihτ ihV k
      rw [Ty.open_variants]
      simp only [Ty.ArityOk, List.length_map, Tys.ArityOk.map_iff (fun v hv => ihτ v hv k),
        Variants.ArityOk.map_iff (fun υs hυs => Tys.ArityOk.map_iff
                                                  (fun v hv => ihV υs hυs v hv k))]

/-- Lifetime maps do not change arities. -/
theorem Ty.ArityOk.mapOptLifetimes_iff {D : DeclCtx} (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Ty, (τ.mapOptLifetimes g).ArityOk D ↔ τ.ArityOk D := by
  refine Ty.induct ?cLit ?cVar ?cMutBorrow ?cMutLoan ?cShrBorrow ?cShrLoan
    ?cResBorrow ?cResLoan ?cBox ?cTuple ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
        ?cVariants
  case cLit | cVar | cSymbolic => intros; simp only [Ty.mapOptLifetimes]
  case cTuple =>
      intro vs ih
      simp only [Ty.mapOptLifetimes, Ty.ArityOk]
      exact Tys.ArityOk.map_iff (fun v hv => ih v hv)
  case cMutBorrow =>
      intro _ p q ihp ihq
      simp only [Ty.mapOptLifetimes, Ty.ArityOk, ihp, ihq]
  case cShrBorrow | cMutLoan | cShrLoan =>
      intro _ τ ih
      simp only [Ty.mapOptLifetimes, Ty.ArityOk, ih]
  case cBox | cBot =>
      intro τ ih
      simp only [Ty.mapOptLifetimes, Ty.ArityOk, ih]
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf
      simp only [Ty.mapOptLifetimes, Ty.ArityOk, ihp, ihc, ihf]
  case cResBorrow =>
      intro _ _ _ _ ihp ihf
      simp only [Ty.mapOptLifetimes, Ty.ArityOk, ihp, ihf]
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁
      simp only [Ty.mapOptLifetimes, Ty.ArityOk, ih₀, ih₁]
  case cAdt =>
      intro T as vs ih
      simp only [Ty.mapOptLifetimes, Ty.ArityOk, List.length_map,
        Tys.ArityOk.map_iff (fun v hv => ih v hv)]
  case cCons =>
      intro T n vs υs ihτ ihυ
      simp only [Ty.mapOptLifetimes, Ty.ArityOk, List.length_map,
        Tys.ArityOk.map_iff (fun v hv => ihτ v hv),
        Tys.ArityOk.map_iff (fun v hv => ihυ v hv)]
  case cFnPtr =>
      intro n C vs τ ihs ih
      simp only [Ty.mapOptLifetimes, Ty.ArityOk, ih,
        Tys.ArityOk.map_iff (fun v hv => ihs v hv)]
  case cVariants =>
      intro T vs V ihτ ihV
      rw [Ty.mapOptLifetimes_variants]
      simp only [Ty.ArityOk, List.length_map, Tys.ArityOk.map_iff (fun v hv => ihτ v hv),
        Variants.ArityOk.map_iff (fun υs hυs => Tys.ArityOk.map_iff (fun v hv => ihV υs hυs v hv))]

/-- Well-formed values satisfy the arity invariant: `Ty.WellFormed` records
    the declared arity of every ADT node exactly, which is (strictly more than)
    what `Ty.ArityOk` asks for. -/
theorem Ty.WellFormedL.arityOk {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {τ : Ty}, τ.WellFormedL D Δ → τ.ArityOk D := by
  intro τ
  induction τ using Ty.induct_open with
  | lit _ => intro _; trivial
  | var _ => intro _; trivial
  | tuple τs ih =>
      intro h
      rw [Ty.WellFormedL.tuple_iff] at h
      exact Tys.ArityOk.of_forall (fun w hw => ih w hw (h w hw))
  | mutBorrow _ τ_p τ_c ihp ihc =>
      intro h
      rw [Ty.WellFormedL.mutBorrow_iff] at h
      exact ⟨ihp h.2.1, ihc h.2.2⟩
  | shrBorrow _ _ ih => intro h; rw [Ty.WellFormedL.shrBorrow_iff] at h; exact ih h
  | mutLoan _ _ ih => intro h; rw [Ty.WellFormedL.mutLoan_iff] at h; exact ih h
  | shrLoan _ _ ih => intro h; rw [Ty.WellFormedL.shrLoan_iff] at h; exact ih h
  | resLoan _ _ _ _ _ ihp ihc ihf =>
      intro h
      rw [Ty.WellFormedL.resLoan_iff] at h
      exact ⟨ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow _ _ _ _ ihp ihf =>
      intro h
      rw [Ty.WellFormedL.resBorrow_iff] at h
      exact ⟨ihp h.2.1, ihf h.2.2⟩
  | box _ ih => intro h; rw [Ty.WellFormedL.box_iff] at h; exact ih h
  | adt T αs τs ih =>
      intro h
      rw [Ty.WellFormedL.adt_iff] at h
      obtain ⟨⟨T_d, hd, _, hlenτ⟩, hargs⟩ := h
      exact ⟨T_d, hd, hlenτ,
        Tys.ArityOk.of_forall (fun w hw => ih w hw (hargs w hw))⟩
  | cons T n τs υs ihτ ihυ =>
      intro h
      rw [Ty.WellFormedL.cons_iff] at h
      obtain ⟨hargs, ⟨T_d, hd, hlenτ, -⟩, hfields⟩ := h
      exact ⟨T_d, hd, hlenτ,
        Tys.ArityOk.of_forall (fun w hw => ihτ w hw (hargs w hw)),
        Tys.ArityOk.of_forall (fun w hw => ihυ w hw (hfields w hw))⟩
  | bot _ ih => intro h; rw [Ty.WellFormedL.bot_iff] at h; exact ih h
  | fnPtr n C τs τ _ _ ihopen =>
      intro h
      rw [Ty.WellFormedL.fnPtr_iff] at h
      obtain ⟨βs, -, -, hτs, hτ⟩ := h
      exact ⟨Tys.ArityOk.of_forall (fun w hw =>
          (Ty.ArityOk.openLft_iff (βs.map some) w 0).mp
            ((ihopen 0 (βs.map some)).1 w hw (hτs w hw))),
        (Ty.ArityOk.openLft_iff (βs.map some) τ 0).mp ((ihopen 0 (βs.map some)).2 hτ)⟩
  | symbolic s l => intro h; trivial
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      rw [Ty.WellFormedL.ifThenElse_iff] at h
      exact ⟨ih₀ h.2.1, ih₁ h.2.2⟩
  | variants T τs V ihτ ihV =>
      intro h
      rw [Ty.WellFormedL.variants_iff] at h
      obtain ⟨hargs, ⟨T_d, hd, hlenτ, -⟩, hfields⟩ := h
      exact ⟨T_d, hd, hlenτ,
        Tys.ArityOk.of_forall (fun w hw => ihτ w hw (hargs w hw)),
        Variants.ArityOk_iff.mpr (fun υs hυs => Tys.ArityOk.of_forall
          (fun w hw => ihV υs hυs w hw (hfields υs hυs w hw)))⟩

/-- Well-formed values satisfy the arity invariant. -/
theorem Ty.WellFormed.arityOk {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty}
    (h : τ.WellFormed D Δ) : τ.ArityOk D :=
  Ty.WellFormedL.arityOk h.toL

theorem Ty.WellFormedLayout.arityOk {D : DeclCtx} {Δ : TyVarCtx} {τ : Ty}
    (h : τ.WellFormedLayout D Δ) : τ.ArityOk D :=
  Ty.WellFormedL.arityOk h.toL

/-- The arity invariant is closed under instantiation. -/
private theorem Ty.ArityOk.substDecl {D : DeclCtx} {T_d : TypeDecl} :
    ∀ τ : Ty, ∀ (αs : List (Option LftVar)) (τs : List Ty),
      Tys.ArityOk D τs → τ.ArityOk D → (τ.substDecl T_d αs τs).ArityOk D := by
  refine Ty.induct ?cLit ?cVar ?cMutBorrow ?cMutLoan ?cShrBorrow ?cShrLoan
    ?cResBorrow ?cResLoan ?cBox ?cTuple ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
        ?cVariants
  case cSymbolic => intro s l _ _ _ _; simp only [Ty.substDecl, Ty.ArityOk]
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ αs τs hargs h
      simp only [Ty.substDecl, Ty.ArityOk] at h ⊢
      exact ⟨ih₀ αs τs hargs h.1, ih₁ αs τs hargs h.2⟩
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf αs τs hargs h
      simp only [Ty.substDecl, Ty.ArityOk] at h ⊢
      exact ⟨ihp αs τs hargs h.1, ihc αs τs hargs h.2.1, ihf αs τs hargs h.2.2⟩
  case cResBorrow =>
      intro _ _ _ _ ihp ihf αs τs hargs h
      simp only [Ty.substDecl, Ty.ArityOk] at h ⊢
      exact ⟨ihp αs τs hargs h.1, ihf αs τs hargs h.2⟩
  case cLit => intro _ _ _ _ _; simp only [Ty.substDecl, Ty.ArityOk]
  case cVar =>
      intro a _ τs hargs _
      simp only [Ty.substDecl, TypeDecl.tyArg]
      split
      · rename_i j _
        cases hj : τs[j]? with
        | none => simp only [Option.getD_none, Ty.ArityOk]
        | some τ' =>
            simp only [Option.getD_some]
            exact hargs.mem (List.mem_of_getElem? hj)
      · trivial
  case cTuple =>
      intro vs ih αs τs hargs h
      simp only [Ty.substDecl, Ty.ArityOk] at h ⊢
      exact Tys.ArityOk.map (fun v hv => ih v hv αs τs hargs) h
  case cMutBorrow =>
      intro _ τ_p τ_c ihp ihc αs τs hargs h
      simp only [Ty.substDecl, Ty.ArityOk] at h ⊢
      exact ⟨ihp αs τs hargs h.1, ihc αs τs hargs h.2⟩
  case cShrBorrow | cMutLoan | cShrLoan =>
      intro _ τ ih αs τs hargs h
      simp only [Ty.substDecl, Ty.ArityOk] at h ⊢
      exact ih αs τs hargs h
  case cBox | cBot =>
      intro τ ih αs τs hargs h
      simp only [Ty.substDecl, Ty.ArityOk] at h ⊢
      exact ih αs τs hargs h
  case cAdt =>
      intro T as vs ih αs τs hargs h
      simp only [Ty.substDecl, Ty.ArityOk] at h ⊢
      obtain ⟨U_d, hd, hlen, hargs'⟩ := h
      exact ⟨U_d, hd, by simpa using hlen,
        Tys.ArityOk.map (fun v hv => ih v hv αs τs hargs) hargs'⟩
  case cCons =>
      intro T n vs υs ihτ ihυ αs τs hargs h
      simp only [Ty.substDecl, Ty.ArityOk] at h ⊢
      obtain ⟨U_d, hd, hlen, hargs', hfields⟩ := h
      exact ⟨U_d, hd, by simpa using hlen,
        Tys.ArityOk.map (fun v hv => ihτ v hv αs τs hargs) hargs',
        Tys.ArityOk.map (fun v hv => ihυ v hv αs τs hargs) hfields⟩
  case cFnPtr =>
      intro n C vs τ ihs ih αs τs hargs h
      simp only [Ty.substDecl, Ty.ArityOk] at h ⊢
      have hargs' : Tys.ArityOk D (τs.map (Ty.shiftLft 0)) :=
        Tys.ArityOk.map (fun v _ hv => Ty.ArityOk.shiftLft v 0 hv) hargs
      exact ⟨Tys.ArityOk.map (fun v hv => ihs v hv _ _ hargs') h.1, ih _ _ hargs' h.2⟩
  case cVariants =>
      intro T vs V ihτ ihV αs τs hargs h
      rw [Ty.substDecl_variants]
      simp only [Ty.ArityOk] at h ⊢
      obtain ⟨U_d, hd, hlen, hargs', hV⟩ := h
      exact ⟨U_d, hd, by simpa using hlen,
        Tys.ArityOk.map (fun v hv => ihτ v hv αs τs hargs) hargs',
        Variants.ArityOk.map (fun υs hυs v hv => ihV υs hυs v hv αs τs hargs) hV⟩

/-- Every declared field type of every constructor satisfies the arity
    invariant. -/
theorem DeclCtx.WellFormed.ctor_arityOk {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    (n : Nat) {τ : Ty} (hτ : τ ∈ (U_d.ctor n).types) :
    τ.ArityOk D := by
  have hmemC : U_d.ctor n ∈ U_d.constructors := by
    simp only [TypeDecl.ctor] at hτ ⊢
    cases hn : U_d.constructors[n]? with
    | none => rw [hn] at hτ; simp at hτ
    | some C => simpa using List.mem_of_getElem? hn
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hτ
  rw [Constructor.getElem_types]
  exact Ty.WellFormed.arityOk ((hD.typeDecl hd).2.1.mem hmemC k _)

/-- Every declared field type of every constructor is well formed at the
    declaration's own binders, with the `Call` constraints of its
    callability clause (`Δ(T_d)`). -/
theorem DeclCtx.WellFormed.ctor_wellFormed {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    (n : Nat) {τ : Ty} (hτ : τ ∈ (U_d.ctor n).types) :
    τ.WellFormed D U_d.tyVarCtx := by
  have hmemC : U_d.ctor n ∈ U_d.constructors := by
    simp only [TypeDecl.ctor] at hτ ⊢
    cases hn : U_d.constructors[n]? with
    | none => rw [hn] at hτ; simp at hτ
    | some C => simpa using List.mem_of_getElem? hn
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hτ
  rw [Constructor.getElem_types]
  exact (hD.typeDecl hd).2.1.mem hmemC k _

theorem DeclCtx.WellFormed.wellFormedCtors {D : DeclCtx} (h : D.WellFormed)
    {T : String} {T_d : TypeDecl} (hd : D.HasTypeDecl T T_d) :
    T_d.WellFormedCtors D :=
  (h.typeDecl hd).2.1

/-- The instantiated field types of a constructor satisfy the arity
    invariant. -/
theorem TypeDecl.fieldTypes_arityOk {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty}
    (hd : D.HasTypeDecl U U_d)
    (hargs : Tys.ArityOk D τs) :
    Tys.ArityOk D (U_d.fieldTypes n αs τs) := by
  refine Tys.ArityOk.of_forall (fun w hw => ?_)
  simp only [TypeDecl.fieldTypes_eq_substDecl] at hw
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hw
  exact Ty.ArityOk.substDecl τ _ _ hargs (hD.ctor_arityOk hd n hτ)

/-- Compatible values agree on the ADT arity invariant.

It has to be stated as an *equivalence*: `Compat-Symm` is a primitive rule, so
any induction on `Compat` that concluded in one direction only would not go
through. Stating it as an `Iff` also supplies the missing hypothesis in the
`Compat-Trans` case, where nothing is known a priori about the middle value. -/
theorem Compat.arityOk_iff {D : DeclCtx} (hD : D.WellFormed) {τ τ' : Ty}
    (h : Compat D τ τ') : τ.ArityOk D ↔ τ'.ArityOk D := by
  induction h with
  | refl hv => subst hv; exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₀ ih₁ => exact ih₀.trans ih₁
  | literalValue hv₀ hv₁ =>
      subst hv₀; subst hv₁
      simp [Literal.Val.toType, Ty.ArityOk]
  | symbolic hv _ ih =>
      subst hv
      simpa only [Ty.ArityOk] using ih
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      exact ⟨fun h => ih₀.mp h.1, fun h => ⟨ih₀.mpr h, ih₁.mpr h⟩⟩
  | tuple hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Ty.ArityOk]
      constructor
      · intro hk
        refine Tys.ArityOk.of_forall (fun w hw => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ih i (by omega)).mp (hk.get i (by omega))
      · intro hk
        refine Tys.ArityOk.of_forall (fun w hw => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ih i hi).mpr (hk.get i (by omega))
  | mutBorrow hv₀ hv₁ _ _ ihp ihc =>
      subst hv₀; subst hv₁
      simp only [Ty.ArityOk]
      exact and_congr ihp ihc
  | shrBorrow hv₀ hv₁ _ ih => subst hv₀; subst hv₁; simpa only [Ty.ArityOk] using ih
  | box hv₀ hv₁ _ ih => subst hv₀; subst hv₁; simpa only [Ty.ArityOk] using ih
  | mutLoan hv₀ _ ih => subst hv₀; simpa only [Ty.ArityOk] using ih
  | shrLoan hv₀ _ ih => subst hv₀; simpa only [Ty.ArityOk] using ih
  | resLoan hv₀ hpc hcf hc ihpc ihcf ih =>
      subst hv₀
      constructor
      · exact fun hw => ih.mp hw.2.1
      · intro hw
        have hwc := ih.mpr hw
        exact ⟨ihpc.mpr hwc, hwc, ihcf.mp hwc⟩
  | resBorrow hv₀ _ ih =>
      subst hv₀
      simpa only [Ty.ArityOk, and_comm] using ih
  | bot hv₀ _ ih => subst hv₀; simpa only [Ty.ArityOk] using ih
  | adt hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Ty.ArityOk]
      constructor
      · rintro ⟨U_d, hd, harity, hargs⟩
        refine ⟨U_d, hd, by omega, Tys.ArityOk.of_forall (fun w hw => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ih j (by omega)).mp (hargs.get j (by omega))
      · rintro ⟨U_d, hd, harity, hargs⟩
        refine ⟨U_d, hd, by omega, Tys.ArityOk.of_forall (fun w hw => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ih j hj).mpr (hargs.get j (by omega))
  | consAdt hv₀ hv₁ hd hlenα hlenτ hargs hn hf hlenυ hfields ihargs ih =>
      subst hv₀; subst hv₁; subst hf
      simp only [Ty.ArityOk]
      constructor
      · rintro ⟨U_d', hd', harity, hargs, -⟩
        refine ⟨U_d', hd', by omega, Tys.ArityOk.of_forall ?_⟩
        intro w hw
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihargs j (by omega)).mp (hargs.get j (by omega))
      · rintro ⟨U_d', hd', harity, hargs'⟩
        have heq := hd.unique hd'
        subst U_d'
        refine ⟨_, hd, by omega, Tys.ArityOk.of_forall ?_,
          Tys.ArityOk.of_forall ?_⟩
        · intro w hw
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
          exact (ihargs j hj).mpr (hargs'.get j (by omega))
        · intro w hw
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
          exact (ih k hk).mpr
            ((TypeDecl.fieldTypes_arityOk hD hd hargs').get k (by omega))
  | fnPtr hv₀ hv₁ _ _ hlen _ _ _ _ ihs ih =>
      subst hv₀; subst hv₁
      simp only [Ty.ArityOk.openLft_iff] at ihs ih
      simp only [Ty.ArityOk]
      refine and_congr ?_ ih
      constructor
      · intro hk
        refine Tys.ArityOk.of_forall (fun w hw => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihs i (by omega)).mp (hk.get i (by omega))
      · intro hk
        refine Tys.ArityOk.of_forall (fun w hw => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihs i hi).mpr (hk.get i (by omega))
  | @variantsAdt _ _ _ T_d αs' _ _ _ _ hv₀ hv₁ hd hlenα hlenτ harity hargs hV hne hf hlenυ hfields
      ihargs ih =>
      subst hv₀; subst hv₁; subst hf
      simp only [Ty.ArityOk]
      constructor
      · rintro ⟨U_d', hd', harity', hargs', -⟩
        refine ⟨U_d', hd', by omega, Tys.ArityOk.of_forall ?_⟩
        intro w hw
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihargs j (by omega)).mp (hargs'.get j (by omega))
      · rintro ⟨U_d', hd', harity', hargs'⟩
        have heq := hd.unique hd'
        subst U_d'
        refine ⟨_, hd, by omega, Tys.ArityOk.of_forall ?_, Variants.ArityOk_iff.mpr ?_⟩
        · intro w hw
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
          exact (ihargs j hj).mpr (hargs'.get j (by omega))
        · intro υs hυs
          obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
          refine Tys.ArityOk.of_forall (fun w hw => ?_)
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
          have hk' : k < (T_d.ctor n).fields.length := hlenυ n υs hn ▸ hk
          have hF := (TypeDecl.fieldTypes_arityOk (n := n) (αs := αs') hD hd hargs').get k
            (by simpa [TypeDecl.fieldTypes, Constructor.types] using hk')
          simp only [TypeDecl.fieldTypes, Constructor.types, List.getElem_map] at hF
          exact (ih n υs hn k hk hk').mpr hF

/-! ### Shifting declared types and compatibility

Declared field types are closed (`Ty.ClosedIn []`), so shifting the bound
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
      obtain ⟨m, hA, -⟩ := (LftVar.LC_bound_iff A ⟨d, i⟩).mp h
      exact (List.getElem?_eq_some_iff.mp hA).1
    simp [LftVar.shift, show ¬ c ≤ d by omega]

/-- Shifting a locally closed lifetime keeps it locally closed under the
    enlarged binder list. -/
theorem LftVar.LC_map_shift {A : List Nat} {c m : Nat} {a : Option LftVar}
    (h : LftVar.ClosedIn A a) : LftVar.ClosedIn (A.insertIdx c m) (a.map (LftVar.shift c)) := by
  rcases a with _ | ⟨α⟩ | ⟨d, i⟩
  · trivial
  · trivial
  · by_cases hc : c ≤ d
    · simp only [Option.map_some, LftVar.shift, hc, if_true, LftVar.LC_bound_iff] at h ⊢
      rw [List.getElem?_insertIdx_of_gt (by omega), Nat.add_sub_cancel]
      exact h
    · simp only [Option.map_some, LftVar.shift, hc, if_false, LftVar.LC_bound_iff] at h ⊢
      rw [List.getElem?_insertIdx_of_lt (by omega)]
      exact h

/-- Shifting at a cutoff beyond the binders of a locally closed value is the
    identity. -/
theorem Ty.shiftLft_of_LC (τ : Ty) :
    ∀ (A : List Nat) (c : Nat), τ.ClosedIn A → A.length ≤ c → τ.shiftLft c = τ := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (A : List Nat) (c : Nat), τ.ClosedIn A → A.length ≤ c →
      τ.shiftLft c = τ)
    (motive_2 := fun τs => ∀ (A : List Nat) (c : Nat), Tys.ClosedIn A τs → A.length ≤ c →
      τs.map (Ty.shiftLft c) = τs)
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ (A : List Nat) (c : Nat),
                            Tys.ClosedIn A υs → A.length ≤ c →
      υs.map (Ty.shiftLft c) = υs)
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ (A : List Nat) (c : Nat),
                              Tys.ClosedIn A υs → A.length ≤ c →
      υs.map (Ty.shiftLft c) = υs)
    (t := τ)
  case lit | var | symbolic => intros; simp only [Ty.shiftLft]
  case tuple =>
    intro τs ih A c h hc
    simp only [Ty.ClosedIn] at h
    simp only [Ty.shiftLft, ih A c h hc]
  case mutBorrow =>
    intro α p q ihp ihq A c h hc
    simp only [Ty.ClosedIn] at h
    simp only [Ty.shiftLft, ihp A c h.2.1 hc, ihq A c h.2.2 hc,
      LftVar.map_shift_of_LC h.1 hc]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A c h hc
    simp only [Ty.ClosedIn] at h
    simp only [Ty.shiftLft, ih A c h.2 hc, LftVar.map_shift_of_LC h.1 hc]
  case box | bot =>
    intros
    rename_i ih A c h hc
    simp only [Ty.ClosedIn] at h
    simp only [Ty.shiftLft, ih A c h hc]
  case resBorrow =>
    intro α p β f ihp ihf A c h hc
    simp only [Ty.ClosedIn] at h
    simp only [Ty.shiftLft, ihp A c h.2.1 hc, ihf A c h.2.2.2 hc,
      LftVar.map_shift_of_LC h.1 hc, LftVar.map_shift_of_LC h.2.2.1 hc]
  case resLoan =>
    intro α p q β f ihp ihq ihf A c h hc
    simp only [Ty.ClosedIn] at h
    simp only [Ty.shiftLft, ihp A c h.2.1 hc, ihq A c h.2.2.1 hc, ihf A c h.2.2.2.2 hc,
      LftVar.map_shift_of_LC h.1 hc, LftVar.map_shift_of_LC h.2.2.2.1 hc]
  case adt =>
    intro T αs τs ih A c h hc
    simp only [Ty.ClosedIn] at h
    have hα : αs.map (·.map (LftVar.shift c)) = αs :=
      (List.map_congr_left (fun a ha => LftVar.map_shift_of_LC (h.1 a ha) hc)).trans
        (List.map_id' αs)
    simp only [Ty.shiftLft, ih A c h.2 hc, hα]
  case cons =>
    intro T n τs υs ih ihυ A c h hc
    simp only [Ty.ClosedIn] at h
    simp only [Ty.shiftLft, ih A c h.1 hc, ihυ A c h.2 hc]
  case fnPtr =>
    intro n C τs τ ihs ih A c h hc
    simp only [Ty.ClosedIn] at h
    have hc' : (n :: A).length ≤ c + 1 := by simpa using hc
    have hC : LftVarConstraint.shift (c + 1) C = C := by
      simp only [LftVarConstraint.shift]
      refine (List.map_congr_left (fun γ hγ => ?_)).trans (List.map_id' C)
      rw [LftVar.map_shift_of_LC (h.1 γ hγ).1 hc', LftVar.map_shift_of_LC (h.1 γ hγ).2 hc']
    simp only [Ty.shiftLft, ihs (n :: A) (c + 1) h.2.1 hc', ih (n :: A) (c + 1) h.2.2 hc', hC]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A c h hc
    simp only [Ty.ClosedIn] at h
    simp only [Ty.shiftLft, ih₀ A c h.1 hc, ih₁ A c h.2 hc]
  case variants =>
    intro T τs V ih ihV A c h hc
    simp only [Ty.ClosedIn] at h
    rw [Ty.shiftLft_variants, ih A c h.1 hc, Variants.map_optMap_id fun υs hυs =>
      ihV υs hυs A c (Variants.closedIn_iff_tys.mp h.2 υs hυs) hc]
  case nil => intros; rfl
  case cons =>
    intro τ τs ih ihs A c h hc
    simp only [Tys.ClosedIn] at h
    simp only [List.map_cons, ih A c h.1 hc, ihs A c h.2 hc]
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- Shifting keeps a value locally closed under the enlarged binder list. -/
theorem Ty.LC_shiftLft (τ : Ty) :
    ∀ (A : List Nat) (c m : Nat), τ.ClosedIn A → (τ.shiftLft c).ClosedIn (A.insertIdx c m) := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (A : List Nat) (c m : Nat), τ.ClosedIn A →
      (τ.shiftLft c).ClosedIn (A.insertIdx c m))
    (motive_2 := fun τs => ∀ (A : List Nat) (c m : Nat), Tys.ClosedIn A τs →
      Tys.ClosedIn (A.insertIdx c m) (τs.map (Ty.shiftLft c)))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ (A : List Nat) (c m : Nat), Tys.ClosedIn A υs →
      Tys.ClosedIn (A.insertIdx c m) (υs.map (Ty.shiftLft c)))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ (A : List Nat) (c m : Nat), Tys.ClosedIn A υs →
      Tys.ClosedIn (A.insertIdx c m) (υs.map (Ty.shiftLft c)))
    (t := τ)
  case lit | var | symbolic => intros; simp only [Ty.shiftLft, Ty.ClosedIn]
  case tuple =>
    intro τs ih A c m h
    simp only [Ty.ClosedIn] at h
    simp only [Ty.shiftLft, Ty.ClosedIn]
    exact ih A c m h
  case mutBorrow =>
    intro α p q ihp ihq A c m h
    simp only [Ty.ClosedIn] at h
    simp only [Ty.shiftLft, Ty.ClosedIn]
    exact ⟨LftVar.LC_map_shift h.1, ihp A c m h.2.1, ihq A c m h.2.2⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A c m h
    simp only [Ty.ClosedIn] at h
    simp only [Ty.shiftLft, Ty.ClosedIn]
    exact ⟨LftVar.LC_map_shift h.1, ih A c m h.2⟩
  case box | bot =>
    intros
    rename_i ih A c m h
    simp only [Ty.ClosedIn] at h
    simp only [Ty.shiftLft, Ty.ClosedIn]
    exact ih A c m h
  case resBorrow =>
    intro α p β f ihp ihf A c m h
    simp only [Ty.ClosedIn] at h
    simp only [Ty.shiftLft, Ty.ClosedIn]
    exact ⟨LftVar.LC_map_shift h.1, ihp A c m h.2.1, LftVar.LC_map_shift h.2.2.1,
      ihf A c m h.2.2.2⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A c m h
    simp only [Ty.ClosedIn] at h
    simp only [Ty.shiftLft, Ty.ClosedIn]
    exact ⟨LftVar.LC_map_shift h.1, ihp A c m h.2.1, ihq A c m h.2.2.1,
      LftVar.LC_map_shift h.2.2.2.1, ihf A c m h.2.2.2.2⟩
  case adt =>
    intro T αs τs ih A c m h
    simp only [Ty.ClosedIn] at h
    simp only [Ty.shiftLft, Ty.ClosedIn, List.mem_map]
    refine ⟨?_, ih A c m h.2⟩
    rintro _ ⟨a, ha, rfl⟩
    exact LftVar.LC_map_shift (h.1 a ha)
  case cons =>
    intro T n τs υs ih ihυ A c m h
    simp only [Ty.ClosedIn] at h
    simp only [Ty.shiftLft, Ty.ClosedIn]
    exact ⟨ih A c m h.1, ihυ A c m h.2⟩
  case fnPtr =>
    intro n C τs τ ihs ih A c m h
    simp only [Ty.ClosedIn] at h
    simp only [Ty.shiftLft, Ty.ClosedIn, LftVarConstraint.shift, List.mem_map]
    refine ⟨?_, ihs (n :: A) (c + 1) m h.2.1, ih (n :: A) (c + 1) m h.2.2⟩
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨LftVar.LC_map_shift (A := n :: A) (h.1 γ hγ).1,
      LftVar.LC_map_shift (A := n :: A) (h.1 γ hγ).2⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A c m h
    simp only [Ty.ClosedIn] at h
    simp only [Ty.shiftLft, Ty.ClosedIn]
    exact ⟨ih₀ A c m h.1, ih₁ A c m h.2⟩
  case variants =>
    intro T τs V ih ihV A c m h
    simp only [Ty.ClosedIn] at h
    rw [Ty.shiftLft_variants]
    simp only [Ty.ClosedIn]
    refine ⟨ih A c m h.1, Variants.closedIn_iff_tys.mpr fun υs hυs => ?_⟩
    obtain ⟨υs₀, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs
    exact ihV υs₀ h₀ A c m (Variants.closedIn_iff_tys.mp h.2 υs₀ h₀)
  case nil => intros; trivial
  case cons =>
    intro τ τs ih ihs A c m h
    simp only [Tys.ClosedIn] at h
    simp only [List.map_cons, Tys.ClosedIn]
    exact ⟨ih A c m h.1, ihs A c m h.2⟩
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- Shifting the arguments of an instantiation shifts the instantiated field
    types: declared field types are closed. -/
theorem TypeDecl.fieldTypes_shiftLft {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) (n c : Nat)
    (αs : List (Option Lifetime)) (τs : List Ty) :
    (U_d.fieldTypes n αs τs).map (Ty.shiftLft c) =
      U_d.fieldTypes n αs (τs.map (Ty.shiftLft c)) := by
  simp only [TypeDecl.fieldTypes_eq_substDecl, List.map_map]
  refine List.map_congr_left (fun τ hτ => ?_)
  rw [Function.comp_apply, Ty.substDecl_shiftLft,
    Ty.shiftLft_of_LC τ [] c (hD.ctor_wellFormed hd n hτ).closed (Nat.zero_le c),
    LftVar.map_map_ofOpt_shift]

/-- `TypeDecl.fieldTypes_shiftLft`, pointwise on a declared field. -/
theorem TypeDecl.subst_field_shiftLft {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d) (n c : Nat)
    (αs : List (Option Lifetime)) (τs : List Ty) {k : Nat}
    (hk : k < (U_d.ctor n).fields.length) :
    Ty.subst (U_d.substParams αs (τs.map (Ty.shiftLft c))) (U_d.ctor n).fields[k] =
      (Ty.subst (U_d.substParams αs τs) (U_d.ctor n).fields[k]).shiftLft c := by
  have h := congrArg (fun l => l[k]?) (TypeDecl.fieldTypes_shiftLft hD hd n c αs τs)
  simpa [TypeDecl.fieldTypes, Constructor.types, List.getElem?_map,
    List.getElem?_eq_getElem hk] using h.symm

/-- Compatibility is closed under shifting. -/
theorem Compat.shiftLft {D : DeclCtx} (hD : D.WellFormed) {τ τ' : Ty}
    (h : Compat D τ τ') (c : Nat) : Compat D (τ.shiftLft c) (τ'.shiftLft c) := by
  induction h generalizing c with
  | refl hv => subst hv; exact .refl
  | symm _ ih => exact .symm (ih c)
  | trans _ _ ih₀ ih₁ => exact .trans (ih₀ c) (ih₁ c)
  | literalValue hv₀ hv₁ =>
      subst hv₀; subst hv₁
      simp only [Ty.shiftLft, Literal.Val.toType]
      exact .literalValue rfl rfl
  | symbolic hv _ ih =>
      subst hv
      simp only [Ty.shiftLft]
      exact .symbolic rfl (by simpa only [Ty.shiftLft] using ih c)
  | ifThenElse hv _ _ ih₀ ih₁ =>
      subst hv
      simp only [Ty.shiftLft]
      exact .ifThenElse rfl (ih₀ c) (ih₁ c)
  | tuple hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Ty.shiftLft]
      exact .tuple rfl rfl (by simpa using hlen)
        (fun i hi => by
          simp only [List.getElem_map]
          exact ih i (by simpa using hi) c)
  | mutBorrow hv₀ hv₁ _ _ ihp ihc =>
      subst hv₀; subst hv₁
      simp only [Ty.shiftLft, LftVar.map_shift_bind]
      exact .mutBorrow rfl rfl (ihp c) (ihc c)
  | shrBorrow hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁
      simp only [Ty.shiftLft, LftVar.map_shift_bind]
      exact .shrBorrow rfl rfl (ih c)
  | box hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁
      simp only [Ty.shiftLft]
      exact .box rfl rfl (ih c)
  | mutLoan hv₀ _ ih =>
      subst hv₀
      simp only [Ty.shiftLft, LftVar.map_shift_bind]
      exact .mutLoan rfl (ih c)
  | shrLoan hv₀ _ ih =>
      subst hv₀
      simp only [Ty.shiftLft, LftVar.map_shift_bind]
      exact .shrLoan rfl (ih c)
  | resLoan hv₀ _ _ _ ihpc ihcf ih =>
      subst hv₀
      simp only [Ty.shiftLft, LftVar.map_shift_bind]
      exact .resLoan rfl (ihpc c) (ihcf c) (ih c)
  | resBorrow hv₀ _ ih =>
      subst hv₀
      simp only [Ty.shiftLft, LftVar.map_shift_bind]
      exact .resBorrow rfl (by simpa only [Ty.shiftLft, LftVar.map_shift_bind] using ih c)
  | bot hv₀ _ ih =>
      subst hv₀
      simp only [Ty.shiftLft]
      exact .bot rfl (ih c)
  | adt hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁
      simp only [Ty.shiftLft, LftVar.map_map_ofOpt_shift]
      exact .adt rfl rfl (by simpa using hlenα) (by simpa using hlen)
        (fun j hj => by
          simp only [List.getElem_map]
          exact ih j (by simpa using hj) c)
  | @consAdt _ _ T U_d n as' ts ts' υs τf
      hv₀ hv₁ hd hlenα hlenArgs _ hn hf hlenυ _ ihargs ih harity =>
      subst hv₀; subst hv₁; subst hf
      simp only [Ty.shiftLft, LftVar.map_map_ofOpt_shift]
      refine .consAdtOld (τf := (U_d.fieldTypes n as' ts').map (Ty.shiftLft c)) rfl rfl hd
        (by simpa using hlenα) (by simpa using hlenArgs) ?_ hn ?_ ?_ ?_ (by simpa using harity)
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
      simp only [Ty.shiftLft]
      have hop : ∀ (a : List (Option Lifetime)) (v : Ty),
          (v.shiftLft (c + 1)).open a = (v.open a).shiftLft (c + 1) :=
        fun a v => Ty.openLft_shiftLft_succ a v (Nat.zero_le c)
      have hopC : ∀ (a : List (Option Lifetime)) (C : List LftVarConstraint),
          LftVarConstraint.open a 0 (LftVarConstraint.shift (c + 1) C) =
            LftVarConstraint.shift (c + 1) (LftVarConstraint.open a 0 C) :=
        fun a C => LftVarConstraint.openLft_shift_succ (Nat.zero_le c) a C
      refine .fnPtr rfl rfl hγ hγ' (by simpa using hlen) ?_ ?_ ?_ ?_
      · rw [hopC, LftVarConstraint.shift_eq_self_of_closed hC]; exact hC
      · rw [hopC, LftVarConstraint.shift_eq_self_of_closed hC']; exact hC'
      · intro k hk
        simp only [List.getElem_map, hop]
        exact ihs k (by simpa using hk) (c + 1)
      · simp only [hop]
        exact ih (c + 1)
  | @variantsAdt _ _ T U_d as' ts ts' V σ hv₀ hv₁ hd hlenα hlenτ harity _ hV hne hf hlenυ _ ihargs
      ih =>
      subst hv₀; subst hv₁; subst hf
      rw [Ty.shiftLft_variants]
      simp only [Ty.shiftLft, LftVar.map_map_ofOpt_shift]
      refine .variantsAdt rfl rfl hd hlenα (by simpa using hlenτ) (by simpa using harity) ?_
        (by simpa using hV) (Variants.exists_ne_none_map_optMap hne) rfl ?_ ?_
      · intro j hj
        simp only [List.getElem_map]
        exact ihargs j (by simpa using hj) c
      · intro n υs h
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simpa using hlenυ n υs₀ h₀
      · intro n υs h k hk hk'
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simp only [List.getElem_map]
        rw [TypeDecl.subst_field_shiftLft hD hd n c as' ts' hk']
        exact ih n υs₀ h₀ k (by simpa using hk) hk' c

/-- The recursive part of well-formedness is closed under shifting. -/
theorem Ty.WellFormedL.shiftLft {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    ∀ τ : Ty, ∀ c, τ.WellFormedL D Δ → (τ.shiftLft c).WellFormedL D Δ := by
  refine Ty.induct_open ?cLit ?cVar ?cMutBorrow ?cMutLoan ?cShrBorrow ?cShrLoan
    ?cResBorrow ?cResLoan ?cBox ?cTuple ?cAdt ?cCons ?cBot ?cFnPtr ?cSymbolic ?cIfThenElse
        ?cVariants
  case cLit | cVar | cSymbolic => intros; simpa only [Ty.shiftLft]
  case cTuple =>
      intro vs ih c h
      rw [Ty.WellFormedL.tuple_iff] at h
      simp only [Ty.shiftLft, Ty.WellFormedL.tuple_iff, List.mem_map]
      rintro _ ⟨v, hv, rfl⟩
      exact ih v hv c (h v hv)
  case cMutBorrow =>
      intro _ τ_p τ_c ihp ihc c h
      rw [Ty.WellFormedL.mutBorrow_iff] at h
      simp only [Ty.shiftLft, Ty.WellFormedL.mutBorrow_iff]
      exact ⟨Compat.shiftLft hD h.1 c, ihp c h.2.1, ihc c h.2.2⟩
  case cShrBorrow =>
      intro _ τ ih c h
      rw [Ty.WellFormedL.shrBorrow_iff] at h
      simpa only [Ty.shiftLft, Ty.WellFormedL.shrBorrow_iff] using ih c h
  case cMutLoan =>
      intro _ τ ih c h
      rw [Ty.WellFormedL.mutLoan_iff] at h
      simpa only [Ty.shiftLft, Ty.WellFormedL.mutLoan_iff] using ih c h
  case cShrLoan =>
      intro _ τ ih c h
      rw [Ty.WellFormedL.shrLoan_iff] at h
      simpa only [Ty.shiftLft, Ty.WellFormedL.shrLoan_iff] using ih c h
  case cBox =>
      intro τ ih c h
      rw [Ty.WellFormedL.box_iff] at h
      simpa only [Ty.shiftLft, Ty.WellFormedL.box_iff] using ih c h
  case cBot =>
      intro τ ih c h
      rw [Ty.WellFormedL.bot_iff] at h
      simpa only [Ty.shiftLft, Ty.WellFormedL.bot_iff] using ih c h
  case cResLoan =>
      intro _ _ _ _ _ ihp ihc ihf c h
      rw [Ty.WellFormedL.resLoan_iff] at h
      simp only [Ty.shiftLft, Ty.WellFormedL.resLoan_iff]
      exact ⟨Compat.shiftLft hD h.1 c, Compat.shiftLft hD h.2.1 c,
        ihp c h.2.2.1, ihc c h.2.2.2.1, ihf c h.2.2.2.2⟩
  case cResBorrow =>
      intro _ _ _ _ ihp ihf c h
      rw [Ty.WellFormedL.resBorrow_iff] at h
      simp only [Ty.shiftLft, Ty.WellFormedL.resBorrow_iff]
      exact ⟨Compat.shiftLft hD h.1 c, ihp c h.2.1, ihf c h.2.2⟩
  case cIfThenElse =>
      intro s τ₀ τ₁ ih₀ ih₁ c h
      rw [Ty.WellFormedL.ifThenElse_iff] at h
      simp only [Ty.shiftLft, Ty.WellFormedL.ifThenElse_iff]
      exact ⟨Compat.shiftLft hD h.1 c, ih₀ c h.2.1, ih₁ c h.2.2⟩
  case cFnPtr =>
      intro n C τs τ _ _ ihop c h
      obtain ⟨βs, hβ, hC, hτs, hτ⟩ := Ty.WellFormedL.fnPtr_iff.mp h
      have hop : ∀ v : Ty, (v.shiftLft (c + 1)).open (βs.map some) =
          (v.open (βs.map some)).shiftLft (c + 1) :=
        fun v => Ty.openLft_shiftLft_succ _ v (Nat.zero_le c)
      simp only [Ty.shiftLft, Ty.WellFormedL.fnPtr_iff, List.forall_mem_map]
      refine ⟨βs, hβ, ?_, fun v hv => ?_, ?_⟩
      · rw [LftVarConstraint.openLft_shift_succ (Nat.zero_le c), LftVarConstraint.shift_eq_self_of_closed hC]
        exact hC
      · rw [hop]; exact (ihop 0 (βs.map some)).1 v hv (c + 1) (hτs v hv)
      · rw [hop]; exact (ihop 0 (βs.map some)).2 (c + 1) hτ
  case cAdt =>
      intro T as vs ih c h
      rw [Ty.WellFormedL.adt_iff] at h
      obtain ⟨⟨U_d, hd, hlenα, hlenτ⟩, hwf⟩ := h
      simp only [Ty.shiftLft, Ty.WellFormedL.adt_iff, List.mem_map]
      refine ⟨⟨U_d, hd, by simpa using hlenα, by simpa using hlenτ⟩, ?_⟩
      rintro _ ⟨v, hv, rfl⟩
      exact ih v hv c (hwf v hv)
  case cCons =>
      intro T n vs υs ihτ ihυ c h
      rw [Ty.WellFormedL.cons_iff] at h
      obtain ⟨hargsWf, ⟨U_d, hd, hlenτ, hn, hlen, hfields⟩, hυ⟩ := h
      have hmap : U_d.fieldTypes n (List.replicate U_d.lifetimes.length none)
            (vs.map (Ty.shiftLft c)) =
          (U_d.fieldTypes n (List.replicate U_d.lifetimes.length none) vs).map
            (Ty.shiftLft c) := by
        rw [TypeDecl.fieldTypes_shiftLft hD hd]
      simp only [Ty.shiftLft, Ty.WellFormedL.cons_iff, List.mem_map]
      refine ⟨?_, ⟨U_d, hd, by simpa using hlenτ, hn, ?_, ?_⟩, ?_⟩
      · rintro _ ⟨v, hv, rfl⟩
        exact ihτ v hv c (hargsWf v hv)
      · rw [hmap]; simpa using hlen
      · simp only [hmap, List.getElem_map, List.length_map]
        intro k hk hk'
        exact Compat.shiftLft hD (hfields k hk (by simpa using hk')) c
      · rintro _ ⟨v, hv, rfl⟩
        exact ihυ v hv c (hυ v hv)
  case cVariants =>
      intro T vs V ihτ ihV c h
      rw [Ty.WellFormedL.variants_iff] at h
      obtain ⟨hargsWf, ⟨U_d, hd, hlenτ, hV, hne, hlen, hfields⟩, hυ⟩ := h
      rw [Ty.shiftLft_variants, Ty.WellFormedL.variants_iff]
      refine ⟨?_, ⟨U_d, hd, by simpa using hlenτ, by simpa using hV,
        Variants.exists_ne_none_map_optMap hne, ?_, ?_⟩, ?_⟩
      · simp only [List.mem_map]
        rintro _ ⟨v, hv, rfl⟩
        exact ihτ v hv c (hargsWf v hv)
      · intro n υs hn
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hn
        simpa using hlen n υs₀ h₀
      · intro n υs hn k hk hk'
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hn
        simp only [List.getElem_map]
        rw [TypeDecl.subst_field_shiftLft hD hd n c _ vs hk']
        exact Compat.shiftLft hD (hfields n υs₀ h₀ k (by simpa using hk) hk') c
      · intro υs hυs υ hυ'
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs
        obtain ⟨υ₀, hυ₀, rfl⟩ := List.mem_map.mp hυ'
        exact ihV υs₀ h₀ υ₀ hυ₀ c (hυ υs₀ h₀ υ₀ hυ₀)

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
    LftVar.IsBnd (x.bind (LftVar.open a k)) ↔ LftVar.IsBnd (x.bind (LftVar.open a' k)) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · simp [LftVar.IsBnd]
  · simp [LftVar.IsBnd, LftVar.open]
  · by_cases hd : d = k
    · subst hd
      by_cases hi : i < a.length
      · have hi' : i < a'.length := hlen ▸ hi
        simp only [Option.bind_some, LftVar.open, if_true, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem hi']
        exact iff_of_false (LftVar.isBnd_ofOpt _) (LftVar.isBnd_ofOpt _)
      · have hi' : ¬ i < a'.length := hlen ▸ hi
        simp [LftVar.open, List.getElem?_eq_none (Nat.le_of_not_lt hi),
          List.getElem?_eq_none (Nat.le_of_not_lt hi'), LftVar.IsBnd]
    · simp [LftVar.open, hd, LftVar.IsBnd]

private theorem LftVar.isBnd_openLft_mono {k : Nat} {a a' : List (Option Lifetime)}
    (hlen : a.length ≤ a'.length) (x : Option LftVar) :
    LftVar.IsBnd (x.bind (LftVar.open a' k)) → LftVar.IsBnd (x.bind (LftVar.open a k)) := by
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · simp [LftVar.IsBnd]
  · simp [LftVar.IsBnd, LftVar.open]
  · by_cases hd : d = k
    · subst hd
      by_cases hi : i < a'.length
      · simp only [Option.bind_some, LftVar.open, if_true, List.getElem?_eq_getElem hi]
        exact fun h => absurd h (LftVar.isBnd_ofOpt _)
      · have hi' : ¬ i < a.length := by omega
        simp [LftVar.open, List.getElem?_eq_none (Nat.le_of_not_lt hi),
          List.getElem?_eq_none (Nat.le_of_not_lt hi'), LftVar.IsBnd]
    · simp [LftVar.open, hd, LftVar.IsBnd]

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
        (LftVarConstraint.open b j (LftVarConstraint.open a k C)) →
      LftVarConstraint.Closed
        (LftVarConstraint.open b j (LftVarConstraint.open a' k C)) := by
  have hk : ∀ (a : List (Option Lifetime)), LftVarConstraint.open b j
      (LftVarConstraint.open a k C) = C.map fun c =>
        ⟨(c.shorter.bind (LftVar.open a k)).bind (LftVar.open b j),
          (c.longer.bind (LftVar.open a k)).bind (LftVar.open b j)⟩ := by
    intro a; simp only [LftVarConstraint.open, List.map_map, Function.comp_def]
  rw [hk, hk]
  refine LftVarConstraint.closed_map_mono
    (f := fun x => (x.bind (LftVar.open a k)).bind (LftVar.open b j))
    (f' := fun x => (x.bind (LftVar.open a' k)).bind (LftVar.open b j)) (fun x hx => ?_) C
  rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
  · simp [LftVar.IsBnd] at hx
  · simp [LftVar.IsBnd, LftVar.open] at hx
  · by_cases hd : d = k
    · subst hd
      by_cases hi : i < a'.length
      · exfalso
        obtain ⟨_, hb⟩ := hx
        simp only [Option.bind_some, LftVar.open, if_true, List.getElem?_eq_getElem hi] at hb
        rcases ha : a'[i] with _ | γ
        · simp [ha, LftVar.ofOpt] at hb
        · simp [ha, LftVar.ofOpt, LftVar.open] at hb
      · have hi' : ¬ i < a.length := by omega
        simpa [LftVar.open, List.getElem?_eq_none (Nat.le_of_not_lt hi),
          List.getElem?_eq_none (Nat.le_of_not_lt hi')] using hx
    · simpa [LftVar.open, hd] using hx

/-- Mapping the free lifetimes does not change the closedness of opened
    constraints. -/
theorem LftVarConstraint.closed_openLft_mapFree (g : Option Lifetime → Option Lifetime)
    (k : Nat) (a : List (Option Lifetime)) (C : List LftVarConstraint) :
    LftVarConstraint.Closed (LftVarConstraint.open a k (LftVarConstraint.mapFree g C)) ↔
      LftVarConstraint.Closed (LftVarConstraint.open a k C) := by
  have h := LftVarConstraint.closed_map_congr
    (f := fun x => (LftVar.mapFree g x).bind (LftVar.open a k))
    (f' := fun x => x.bind (LftVar.open a k)) (fun x => ?_) C
  · simpa only [LftVarConstraint.open, LftVarConstraint.mapFree, List.map_map,
      Function.comp_def] using h
  · rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
    · simp only [LftVar.mapFree]
      exact iff_of_false (fun ⟨b, hb⟩ => by
          rcases hg : g none with _ | γ
          · simp [hg, LftVar.ofOpt] at hb
          · simp [hg, LftVar.ofOpt, LftVar.open] at hb)
        (fun ⟨b, hb⟩ => by simp at hb)
    · simp only [LftVar.mapFree]
      exact iff_of_false (fun ⟨b, hb⟩ => by
          rcases hg : g (some γ) with _ | γ'
          · simp [hg, LftVar.ofOpt] at hb
          · simp [hg, LftVar.ofOpt, LftVar.open] at hb)
        (fun ⟨b, hb⟩ => by simp [LftVar.open] at hb)
    · simp only [LftVar.mapFree]

/-- The closedness of opened constraints does not depend on the lifetimes used to
    open an outer binder. -/
theorem LftVarConstraint.closed_openLft_openLft_congr {k j : Nat} {a a' : List (Option Lifetime)}
    (hlen : a.length = a'.length) (b : List (Option Lifetime)) (C : List LftVarConstraint) :
    LftVarConstraint.Closed
        (LftVarConstraint.open b j (LftVarConstraint.open a k C)) ↔
      LftVarConstraint.Closed
        (LftVarConstraint.open b j (LftVarConstraint.open a' k C)) := by
  have h := LftVarConstraint.closed_map_congr
    (f := fun x => (x.bind (LftVar.open a k)).bind (LftVar.open b j))
    (f' := fun x => (x.bind (LftVar.open a' k)).bind (LftVar.open b j)) (fun x => ?_) C
  · simpa only [LftVarConstraint.open, List.map_map, Function.comp_def] using h
  · rcases x with _ | ⟨γ⟩ | ⟨d, i⟩
    · simp [LftVar.IsBnd]
    · simp [LftVar.IsBnd, LftVar.open]
    · by_cases hd : d = k
      · subst hd
        by_cases hi : i < a.length
        · have hi' : i < a'.length := hlen ▸ hi
          simp only [Option.bind_some, LftVar.open, if_true, List.getElem?_eq_getElem hi,
            List.getElem?_eq_getElem hi']
          constructor
          · rintro ⟨_, hb⟩
            rcases ha : a[i] with _ | γ
            · simp [ha, LftVar.ofOpt] at hb
            · simp [ha, LftVar.ofOpt, LftVar.open] at hb
          · rintro ⟨_, hb⟩
            rcases ha : a'[i] with _ | γ
            · simp [ha, LftVar.ofOpt] at hb
            · simp [ha, LftVar.ofOpt, LftVar.open] at hb
        · have hi' : ¬ i < a'.length := hlen ▸ hi
          simp [LftVar.open, List.getElem?_eq_none (Nat.le_of_not_lt hi),
            List.getElem?_eq_none (Nat.le_of_not_lt hi')]
      · simp [LftVar.open, hd]

/-! ### Type-only instantiation and lifetime erasure (closed-world toolkit)

`Ty.substDecl` replaces the type variables of a declaration by the type
arguments *and* maps every free lifetime (to its lifetime argument, `∅` for the
lifetimes the declaration does not bind). The lifetime half does not commute
with the openings of `Compat-FnPtr`, which may reuse a free lifetime of the
opened body: instantiating a compatibility derivation fails in general. The
type-only half `Ty.substTy` commutes with everything; the lifetime half is
handled semantically, through the lifetime erasure `Ty.eraseFree`: a
well-formed value is compatible with every value of the same erasure
(`Ty.WellFormed.compat_of_eraseFree`), and among such values well-formedness
transfers (`Ty.WellFormed.of_eraseFree`). Proof-only. -/

/-- Instantiate the type variables of `T_d` by `τs`, leaving every lifetime
    unchanged. The arguments are not shifted under binders: they are closed in
    every use. Proof-only. -/
def Ty.substTy (T_d : TypeDecl) (τs : List Ty) : Ty → Ty
  | .lit l => .lit l
  | .var a => (T_d.tyArg τs a).getD (.var a)
  | .tuple vs => .tuple (vs.map (Ty.substTy T_d τs))
  | .mutBorrow α τ_p τ_c => .mutBorrow α (τ_p.substTy T_d τs) (τ_c.substTy T_d τs)
  | .shrBorrow α τ => .shrBorrow α (τ.substTy T_d τs)
  | .mutLoan α τ => .mutLoan α (τ.substTy T_d τs)
  | .shrLoan α τ => .shrLoan α (τ.substTy T_d τs)
  | .resBorrow α τ_p β τ_f => .resBorrow α (τ_p.substTy T_d τs) β (τ_f.substTy T_d τs)
  | .resLoan α τ_p τ_c β τ_f =>
      .resLoan α (τ_p.substTy T_d τs) (τ_c.substTy T_d τs) β (τ_f.substTy T_d τs)
  | .box τ => .box (τ.substTy T_d τs)
  | .adt U βs υs => .adt U βs (υs.map (Ty.substTy T_d τs))
  | .cons U n υs ws =>
      .cons U n (υs.map (Ty.substTy T_d τs)) (ws.map (Ty.substTy T_d τs))
  | .bot τ => .bot (τ.substTy T_d τs)
  | .fnPtr n C υs τ => .fnPtr n C (υs.map (Ty.substTy T_d τs)) (τ.substTy T_d τs)
  | .symbolic s τ => .symbolic s τ
  | .ifThenElse s τ₀ τ₁ => .ifThenElse s (τ₀.substTy T_d τs) (τ₁.substTy T_d τs)
  | .variants U υs V =>
      .variants U (υs.map (Ty.substTy T_d τs)) (V.map fun ws? => match _ : ws? with
        | none => none
        | some ws => some (ws.map (Ty.substTy T_d τs)))

theorem Ty.substTy_variants (T_d : TypeDecl) (τs : List Ty) (U : String) (υs : List Ty)
    (V : List (Option (List Ty))) :
    Ty.substTy T_d τs (.variants U υs V) =
      .variants U (υs.map (Ty.substTy T_d τs))
        (V.map (Option.map (List.map (Ty.substTy T_d τs)))) := by
  simp only [Ty.substTy, Ty.variants.injEq, true_and]
  congr 1
  funext ws?
  cases ws? <;> rfl

/-- `τ` with every free lifetime replaced by `∅`; bound lifetimes are kept.
    Proof-only. -/
abbrev Ty.eraseFree (τ : Ty) : Ty := τ.mapOptLifetimes (fun _ => none)

private theorem TypeDecl.tyArg_map' {T_d : TypeDecl} {τs : List Ty} {e : Ty → Ty}
    {a : String} : T_d.tyArg (τs.map e) a = (T_d.tyArg τs a).map e := by
  cases h : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [TypeDecl.tyArg, h]
  | some j => simp [TypeDecl.tyArg, h, List.getElem?_map]

private theorem TypeDecl.tyArg_mem' {T_d : TypeDecl} {τs : List Ty} {a : String}
    {v : Ty} (h : T_d.tyArg τs a = some v) : v ∈ τs := by
  unfold TypeDecl.tyArg at h
  split at h
  · exact List.mem_of_getElem? h
  · simp at h

/-- Type-only instantiation at closed arguments commutes with opening. -/
theorem Ty.substTy_openLft {T_d : TypeDecl} {τs : List Ty}
    (hτs : ∀ v ∈ τs, v.Closed) (ws : List (Option Lifetime)) :
    ∀ (τ : Ty) (k : Nat),
      (τ.open ws k).substTy T_d τs = (τ.substTy T_d τs).open ws k := by
  refine Ty.induct ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit => intro _ _; simp only [Ty.open, Ty.substTy]
  case symbolic => intro _ _ _; simp only [Ty.open, Ty.substTy]
  case var =>
    intro a k
    simp only [Ty.open, Ty.substTy]
    cases h : T_d.tyArg τs a with
    | none => simp only [Option.getD_none, Ty.open]
    | some v =>
        simp only [Option.getD_some]
        exact (Ty.openLft_of_LC ws v [] k (hτs v (TypeDecl.tyArg_mem' h))
          (Nat.zero_le _)).symm
  case tuple =>
    intro vs ih k
    simp only [Ty.open, Ty.substTy, List.map_map, Function.comp_def]
    exact congrArg Ty.tuple (List.map_congr_left (fun v hv => ih v hv k))
  case mutBorrow =>
    intro α p c ihp ihc k
    simp only [Ty.open, Ty.substTy, ihp k, ihc k]
  case shrBorrow =>
    intro α τ ih k
    simp only [Ty.open, Ty.substTy, ih k]
  case mutLoan =>
    intro α τ ih k
    simp only [Ty.open, Ty.substTy, ih k]
  case shrLoan =>
    intro α τ ih k
    simp only [Ty.open, Ty.substTy, ih k]
  case resLoan =>
    intro α p c β f ihp ihc ihf k
    simp only [Ty.open, Ty.substTy, ihp k, ihc k, ihf k]
  case resBorrow =>
    intro α p β f ihp ihf k
    simp only [Ty.open, Ty.substTy, ihp k, ihf k]
  case box =>
    intro τ ih k
    simp only [Ty.open, Ty.substTy, ih k]
  case bot =>
    intro τ ih k
    simp only [Ty.open, Ty.substTy, ih k]
  case adt =>
    intro U βs vs ih k
    simp only [Ty.open, Ty.substTy, List.map_map, Function.comp_def]
    exact congrArg _ (List.map_congr_left (fun v hv => ih v hv k))
  case cons =>
    intro U n vs us ihv ihu k
    simp only [Ty.open, Ty.substTy, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun v hv => ihv v hv k),
      List.map_congr_left (fun v hv => ihu v hv k)]
  case fnPtr =>
    intro n C vs τ ihs ih k
    simp only [Ty.open, Ty.substTy, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun v hv => ihs v hv (k + 1)), ih (k + 1)]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ k
    simp only [Ty.open, Ty.substTy, ih₀ k, ih₁ k]
  case variants =>
    intro U vs V ih ihV k
    rw [Ty.open_variants, Ty.substTy_variants, Ty.substTy_variants, Ty.open_variants]
    congr 1
    · simp only [List.map_map, Function.comp_def]
      exact List.map_congr_left (fun v hv => ih v hv k)
    · apply Variants.map_optMap_comm
      intro υs hυs
      simp only [List.map_map, Function.comp_def]
      exact List.map_congr_left (fun v hv => ihV υs hυs v hv k)

/-- Type-only instantiation at closed arguments commutes with shifting. -/
theorem Ty.substTy_shiftLft {T_d : TypeDecl} {τs : List Ty}
    (hτs : ∀ v ∈ τs, v.Closed) :
    ∀ (τ : Ty) (c : Nat),
      (τ.shiftLft c).substTy T_d τs = (τ.substTy T_d τs).shiftLft c := by
  refine Ty.induct ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit => intro _ _; simp only [Ty.shiftLft, Ty.substTy]
  case symbolic => intro _ _ _; simp only [Ty.shiftLft, Ty.substTy]
  case var =>
    intro a c
    simp only [Ty.shiftLft, Ty.substTy]
    cases h : T_d.tyArg τs a with
    | none => simp only [Option.getD_none, Ty.shiftLft]
    | some v =>
        simp only [Option.getD_some]
        exact (Ty.shiftLft_of_LC v [] c (hτs v (TypeDecl.tyArg_mem' h))
          (Nat.zero_le _)).symm
  case tuple =>
    intro vs ih c
    simp only [Ty.shiftLft, Ty.substTy, List.map_map, Function.comp_def]
    exact congrArg Ty.tuple (List.map_congr_left (fun v hv => ih v hv c))
  case mutBorrow =>
    intro α p q ihp ihq c
    simp only [Ty.shiftLft, Ty.substTy, ihp c, ihq c]
  case shrBorrow =>
    intro α τ ih c
    simp only [Ty.shiftLft, Ty.substTy, ih c]
  case mutLoan =>
    intro α τ ih c
    simp only [Ty.shiftLft, Ty.substTy, ih c]
  case shrLoan =>
    intro α τ ih c
    simp only [Ty.shiftLft, Ty.substTy, ih c]
  case resLoan =>
    intro α p q β f ihp ihq ihf c
    simp only [Ty.shiftLft, Ty.substTy, ihp c, ihq c, ihf c]
  case resBorrow =>
    intro α p β f ihp ihf c
    simp only [Ty.shiftLft, Ty.substTy, ihp c, ihf c]
  case box =>
    intro τ ih c
    simp only [Ty.shiftLft, Ty.substTy, ih c]
  case bot =>
    intro τ ih c
    simp only [Ty.shiftLft, Ty.substTy, ih c]
  case adt =>
    intro U βs vs ih c
    simp only [Ty.shiftLft, Ty.substTy, List.map_map, Function.comp_def]
    exact congrArg _ (List.map_congr_left (fun v hv => ih v hv c))
  case cons =>
    intro U n vs us ihv ihu c
    simp only [Ty.shiftLft, Ty.substTy, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun v hv => ihv v hv c),
      List.map_congr_left (fun v hv => ihu v hv c)]
  case fnPtr =>
    intro n C vs τ ihs ih c
    simp only [Ty.shiftLft, Ty.substTy, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun v hv => ihs v hv (c + 1)), ih (c + 1)]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ c
    simp only [Ty.shiftLft, Ty.substTy, ih₀ c, ih₁ c]
  case variants =>
    intro U vs V ih ihV c
    rw [Ty.shiftLft_variants, Ty.substTy_variants, Ty.substTy_variants, Ty.shiftLft_variants]
    congr 1
    · simp only [List.map_map, Function.comp_def]
      exact List.map_congr_left (fun v hv => ih v hv c)
    · apply Variants.map_optMap_comm
      intro υs hυs
      simp only [List.map_map, Function.comp_def]
      exact List.map_congr_left (fun v hv => ihV υs hυs v hv c)

private theorem Tys.mem_foldl_typeVars' {a : String} {τs : List Ty}
    {acc : Finset String} :
    a ∈ τs.foldl (fun acc τ => acc ∪ τ.allTypeVars) acc ↔
      a ∈ acc ∨ ∃ τ ∈ τs, a ∈ τ.allTypeVars := by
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

private theorem Tys.allTypeVars_subset_of_mem' {U_d : TypeDecl} {τs : List Ty}
    (h : τs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ ⊆ U_d.boundTypeVars)
    {τ : Ty} (hτ : τ ∈ τs) : τ.allTypeVars ⊆ U_d.boundTypeVars :=
  fun _ ha => h (Tys.mem_foldl_typeVars'.mpr (Or.inr ⟨τ, hτ, ha⟩))

private theorem TypeDecl.tyArg_of_mem_boundTypeVars {U_d : TypeDecl} {υs : List Ty}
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
theorem Ty.substTy_substDecl {U_d T_d : TypeDecl} {τs : List Ty}
    (hτs : ∀ v ∈ τs, v.Closed) (τ : Ty) :
    ∀ (βs : List (Option LftVar)) (υs : List Ty),
      U_d.typeVars.length ≤ υs.length → τ.allTypeVars ⊆ U_d.boundTypeVars →
      (τ.substDecl U_d βs υs).substTy T_d τs
        = τ.substDecl U_d βs (υs.map (Ty.substTy T_d τs)) := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (βs : List (Option LftVar)) (υs : List Ty),
      U_d.typeVars.length ≤ υs.length → τ.allTypeVars ⊆ U_d.boundTypeVars →
      (τ.substDecl U_d βs υs).substTy T_d τs
        = τ.substDecl U_d βs (υs.map (Ty.substTy T_d τs)))
    (motive_2 := fun vs => ∀ (βs : List (Option LftVar)) (υs : List Ty),
      U_d.typeVars.length ≤ υs.length →
      vs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ ⊆ U_d.boundTypeVars →
      (vs.map (Ty.substDecl U_d βs υs)).map (Ty.substTy T_d τs) =
        vs.map (Ty.substDecl U_d βs (υs.map (Ty.substTy T_d τs))))
    (motive_3 := fun V => ∀ ws, some ws ∈ V → ∀ (βs : List (Option LftVar)) (υs : List Ty),
      U_d.typeVars.length ≤ υs.length →
      ws.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ ⊆ U_d.boundTypeVars →
      (ws.map (Ty.substDecl U_d βs υs)).map (Ty.substTy T_d τs) =
        ws.map (Ty.substDecl U_d βs (υs.map (Ty.substTy T_d τs))))
    (motive_4 := fun ws? => ∀ ws, ws? = some ws → ∀ (βs : List (Option LftVar)) (υs : List Ty),
      U_d.typeVars.length ≤ υs.length →
      ws.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ ⊆ U_d.boundTypeVars →
      (ws.map (Ty.substDecl U_d βs υs)).map (Ty.substTy T_d τs) =
        ws.map (Ty.substDecl U_d βs (υs.map (Ty.substTy T_d τs))))
    (t := τ)
  case lit | symbolic => intros; simp only [Ty.substDecl, Ty.substTy]
  case var =>
    intro a βs υs hυ ha
    have hmem : a ∈ U_d.boundTypeVars := ha (by simp [Ty.allTypeVars])
    obtain ⟨j, hj, hfind⟩ := TypeDecl.tyArg_of_mem_boundTypeVars hmem hυ
    simp only [Ty.substDecl, hfind, Option.getD_some, TypeDecl.tyArg_map', Option.map_some]
  case tuple =>
    intro vs ih βs υs hυ hsub
    simp only [Ty.allTypeVars] at hsub
    simp only [Ty.substDecl, Ty.substTy, ih βs υs hυ hsub]
  case mutBorrow =>
    intro a τ_p τ_c ihp ihc βs υs hυ hsub
    simp only [Ty.allTypeVars, Finset.union_subset_iff] at hsub
    simp only [Ty.substDecl, Ty.substTy, ihp βs υs hυ hsub.1, ihc βs υs hυ hsub.2]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih βs υs hυ hsub
    simp only [Ty.allTypeVars] at hsub
    simp only [Ty.substDecl, Ty.substTy, ih βs υs hυ hsub]
  case box | bot =>
    intros
    rename_i ih βs υs hυ hsub
    simp only [Ty.allTypeVars] at hsub
    simp only [Ty.substDecl, Ty.substTy, ih βs υs hυ hsub]
  case resBorrow =>
    intro _ _ _ _ ihp ihf βs υs hυ hsub
    simp only [Ty.allTypeVars, Finset.union_subset_iff] at hsub
    simp only [Ty.substDecl, Ty.substTy, ihp βs υs hυ hsub.1, ihf βs υs hυ hsub.2]
  case resLoan =>
    intro _ _ _ _ _ ihp ihc ihf βs υs hυ hsub
    simp only [Ty.allTypeVars, Finset.union_subset_iff] at hsub
    simp only [Ty.substDecl, Ty.substTy, ihp βs υs hυ hsub.1.1, ihc βs υs hυ hsub.1.2,
      ihf βs υs hυ hsub.2]
  case adt =>
    intro T as vs ih βs υs hυ hsub
    simp only [Ty.allTypeVars] at hsub
    simp only [Ty.substDecl, Ty.substTy, ih βs υs hυ hsub]
  case cons =>
    intro T n vs υs' ihτ ihυ βs υs hυ hsub
    simp only [Ty.allTypeVars, Finset.union_subset_iff] at hsub
    simp only [Ty.substDecl, Ty.substTy, ihτ βs υs hυ hsub.1, ihυ βs υs hυ hsub.2]
  case fnPtr =>
    intro n C vs τ ihs ih βs υs hυ hsub
    simp only [Ty.allTypeVars, Finset.union_subset_iff] at hsub
    have hυ' : U_d.typeVars.length ≤ (υs.map (Ty.shiftLft 0)).length := by simpa using hυ
    have hυs : (υs.map (Ty.shiftLft 0)).map (Ty.substTy T_d τs) =
        (υs.map (Ty.substTy T_d τs)).map (Ty.shiftLft 0) := by
      simp only [List.map_map, Function.comp_def, Ty.substTy_shiftLft hτs]
    simp only [Ty.substDecl, Ty.substTy, ihs _ _ hυ' hsub.1, ih _ _ hυ' hsub.2, hυs]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ βs υs hυ hsub
    simp only [Ty.allTypeVars, Finset.union_subset_iff] at hsub
    simp only [Ty.substDecl, Ty.substTy, ih₀ βs υs hυ hsub.1, ih₁ βs υs hυ hsub.2]
  case variants =>
    intro T vs V ih ihV βs υs hυ hsub
    have h₁ : vs.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ ⊆ U_d.boundTypeVars :=
      fun x hx => hsub (Ty.mem_allTypeVars_variants.mpr (Or.inl hx))
    have h₂ : ∀ ws, some ws ∈ V →
        ws.foldl (fun acc τ => acc ∪ τ.allTypeVars) ∅ ⊆ U_d.boundTypeVars := by
      intro ws hws x hx
      obtain ⟨υ, hυ', hx'⟩ := (Tys.mem_foldl_typeVars'.mp hx).resolve_left (by simp)
      exact hsub (Ty.mem_allTypeVars_variants.mpr (Or.inr ⟨ws, hws, υ, hυ', hx'⟩))
    rw [Ty.substDecl_variants, Ty.substTy_variants, Ty.substDecl_variants, ih βs υs hυ h₁,
      Variants.map_optMap_map]
    congr 1
    apply Variants.map_optMap_congr
    intro ws hws
    rw [← List.map_map]
    exact ihV ws hws βs υs hυ (h₂ ws hws)
  case nil => intros; rfl
  case cons =>
    intro τ vs ih ihs βs υs hυ hsub
    simp only [List.map_cons, List.cons.injEq]
    exact ⟨ih βs υs hυ (Tys.allTypeVars_subset_of_mem' hsub (by simp)),
      ihs βs υs hυ (fun _ ha => hsub (Tys.mem_foldl_typeVars'.mpr
        (Or.inr (by
          obtain ⟨v, hv, hva⟩ := Tys.mem_foldl_typeVars'.mp ha |>.resolve_left
            (by simp)
          exact ⟨v, List.mem_cons_of_mem _ hv, hva⟩))))⟩
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

private theorem DeclCtx.WellFormed.ctor_typeVars' {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    (n : Nat) {τ : Ty} (hτ : τ ∈ (U_d.ctor n).types) :
    τ.allTypeVars ⊆ U_d.boundTypeVars := by
  refine ((hD.typeDecl hd).1.1 (U_d.ctor n) ?_ τ hτ).2
  simp only [TypeDecl.ctor] at hτ ⊢
  cases hn : U_d.constructors[n]? with
  | none => rw [hn] at hτ; simp at hτ
  | some C => simpa using List.mem_of_getElem? hn

/-- **The instantiated field types commute with a type-only instantiation.** -/
theorem TypeDecl.fieldTypes_substTy {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {τs : List Ty} (hτs : ∀ v ∈ τs, v.Closed)
    {U : String} {U_d : TypeDecl} {n : Nat}
    {βs : List (Option Lifetime)} {υs : List Ty}
    (hd : D.HasTypeDecl U U_d) (hυ : U_d.typeVars.length ≤ υs.length) :
    (U_d.fieldTypes n βs υs).map (Ty.substTy T_d τs) =
      U_d.fieldTypes n βs (υs.map (Ty.substTy T_d τs)) := by
  simp only [TypeDecl.fieldTypes_eq_substDecl]
  rw [List.map_map]
  refine List.map_congr_left (fun τ hτ => ?_)
  exact Ty.substTy_substDecl hτs τ _ υs hυ (hD.ctor_typeVars' hd n hτ)


/-- `TypeDecl.fieldTypes_substTy`, pointwise on a declared field. -/
theorem TypeDecl.subst_field_substTy {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {τs : List Ty} (hτs : ∀ v ∈ τs, v.Closed)
    {U : String} {U_d : TypeDecl} {n : Nat}
    {βs : List (Option Lifetime)} {υs : List Ty}
    (hd : D.HasTypeDecl U U_d) (hυ : U_d.typeVars.length ≤ υs.length) {k : Nat}
    (hk : k < (U_d.ctor n).fields.length) :
    Ty.subst (U_d.substParams βs (υs.map (Ty.substTy T_d τs))) (U_d.ctor n).fields[k] =
      (Ty.subst (U_d.substParams βs υs) (U_d.ctor n).fields[k]).substTy T_d τs := by
  have h := congrArg (fun l => l[k]?)
    (TypeDecl.fieldTypes_substTy (T_d := T_d) (n := n) (βs := βs) hD hτs hd hυ)
  simpa [TypeDecl.fieldTypes, Constructor.types, List.getElem?_map,
    List.getElem?_eq_getElem hk] using h.symm

theorem Ty.substTy_openBody {T_d : TypeDecl} {τs : List Ty}
    (hτs : ∀ v ∈ τs, v.Closed) (ws : List (Option Lifetime)) (τ : Ty) :
    (τ.open ws).substTy T_d τs = (τ.substTy T_d τs).open ws :=
  Ty.substTy_openLft hτs ws τ 0

/-- **Compatibility survives a type-only instantiation at closed arguments.**
    Unlike `Ty.substDecl`, `Ty.substTy` leaves the lifetimes unchanged, so
    it commutes with the openings of `Compat-FnPtr`, whatever lifetimes they
    use. -/
theorem Compat.substTy {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl}
    {τs : List Ty} (hτs : ∀ v ∈ τs, v.Closed)
    {τ τ' : Ty} (h : Compat D τ τ') (ha : τ.ArityOk D) :
    Compat D (τ.substTy T_d τs) (τ'.substTy T_d τs) := by
  revert ha
  induction h with
  | refl hv => subst hv; intro _; exact .refl
  | literalValue hv₀ hv₁ =>
      subst hv₀; subst hv₁
      intro _
      simp only [Ty.substTy, Literal.Val.toType]
      exact .literalValue rfl rfl
  | symbolic hv _ ih =>
      subst hv
      intro ha
      simp only [Ty.substTy]
      exact .symbolic rfl (by simpa only [Ty.substTy] using ih ha)
  | ifThenElse hv _ _ ih₀ ih₁ =>
      subst hv
      intro ha
      simp only [Ty.substTy]
      exact .ifThenElse rfl (ih₀ ha.1) (ih₁ ha.2)
  | symm hsym ih => intro ha; exact .symm (ih ((Compat.arityOk_iff hD hsym).mpr ha))
  | trans h₀ _ ih₀ ih₁ =>
      intro ha
      exact .trans (ih₀ ha) (ih₁ ((Compat.arityOk_iff hD h₀).mp ha))
  | tuple hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Ty.substTy]
      exact .tuple rfl rfl (by simpa using hlen)
        (fun i hi => by
          simp only [List.getElem_map]
          exact ih i (by simpa using hi) (ha.get i (by simpa using hi)))
  | mutBorrow hv₀ hv₁ _ _ ihp ihc =>
      subst hv₀; subst hv₁; intro ha
      simp only [Ty.substTy]
      exact .mutBorrow rfl rfl (ihp ha.1) (ihc ha.2)
  | shrBorrow hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Ty.substTy]
      exact .shrBorrow rfl rfl (ih ha)
  | box hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Ty.substTy]
      exact .box rfl rfl (ih ha)
  | mutLoan hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [Ty.substTy]
      exact .mutLoan rfl (ih ha)
  | shrLoan hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [Ty.substTy]
      exact .shrLoan rfl (ih ha)
  | resLoan hv₀ _ _ _ ihpc ihcf ih =>
      subst hv₀
      intro ha
      simp only [Ty.substTy]
      exact .resLoan rfl (ihpc ha.1) (ihcf ha.2.1) (ih ha.2.1)
  | resBorrow hv₀ _ ih =>
      subst hv₀
      intro ha
      simp only [Ty.substTy]
      exact .resBorrow rfl (by simpa only [Ty.substTy] using ih ⟨ha.2, ha.1⟩)
  | bot hv₀ _ ih =>
      subst hv₀; intro ha
      simp only [Ty.substTy]
      exact .bot rfl (ih ha)
  | adt hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁; intro ha
      simp only [Ty.substTy]
      obtain ⟨_, _, _, hargs⟩ := ha
      exact .adt rfl rfl hlenα (by simpa using hlen)
        (fun j hj => by
          simp only [List.getElem_map]
          exact ih j (by simpa using hj) (hargs.get j (by simpa using hj)))
  | @consAdt _ _ T U_d n as' ts ts' υs τf
      hv₀ hv₁ hd hlenα hlenArgs hargs hn hf hlenυ _ ihargs ih harity =>
      subst hv₀; subst hv₁; subst hf
      intro ha
      simp only [Ty.substTy]
      obtain ⟨U_d', hd', hlenSource, hargsSource, hfieldsSource⟩ := ha
      have heq := hd.unique hd'
      subst U_d'
      have hlenτ : U_d.typeVars.length ≤ ts'.length := by omega
      refine .consAdtOld (τf := (U_d.fieldTypes n as' ts').map (Ty.substTy T_d τs)) rfl rfl hd
        hlenα (by simpa using hlenArgs) ?_ hn ?_ ?_ ?_ (by simpa using harity)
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
      simp only [Ty.substTy]
      refine .fnPtr (γs := γs) (γs' := γs') rfl rfl hγ hγ' (by simpa using hlen) hC hC'
        (fun k hk => ?_) ?_
      · simp only [List.getElem_map]
        rw [← Ty.substTy_openBody hτs, ← Ty.substTy_openBody hτs]
        exact ihs k (by simpa using hk)
          ((Ty.ArityOk.openLft_iff _ _ 0).mpr (ha.1.get k (by simpa using hk)))
      · rw [← Ty.substTy_openBody hτs, ← Ty.substTy_openBody hτs]
        exact ih ((Ty.ArityOk.openLft_iff _ _ 0).mpr ha.2)
  | @variantsAdt _ _ T U_d as' ts ts' V σ hv₀ hv₁ hd hlenα hlenτ harity _ hV hne hf hlenυ _ ihargs
      ih =>
      subst hv₀; subst hv₁; subst hf
      intro ha
      rw [Ty.substTy_variants]
      simp only [Ty.substTy]
      obtain ⟨U_d', hd', hlenSource, hargsSource, hVSource⟩ := ha
      have heq := hd.unique hd'
      subst U_d'
      have hlenτ' : U_d.typeVars.length ≤ ts'.length := by omega
      refine .variantsAdt rfl rfl hd hlenα (by simpa using hlenτ) (by simpa using harity) ?_
        (by simpa using hV) (Variants.exists_ne_none_map_optMap hne) rfl ?_ ?_
      · intro j hj
        simp only [List.getElem_map]
        exact ihargs j (by simpa using hj) (hargsSource.get j (by simpa using hj))
      · intro n υs h
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simpa using hlenυ n υs₀ h₀
      · intro n υs h k hk hk'
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp h
        simp only [List.getElem_map]
        rw [TypeDecl.subst_field_substTy hD hτs hd hlenτ' hk']
        exact ih n υs₀ h₀ k (by simpa using hk) hk'
          ((Variants.ArityOk_iff.mp hVSource υs₀ (Variants.lookup_mem h₀)).get k
            (by simpa using hk))

/-- **Type-only instantiation preserves well-formed layouts.** A type well formed
    at the binders of `T_d` is well formed once its type variables are replaced
    by well-formed arguments; no lifetime is touched. -/
theorem Ty.WellFormedLayout.substTy_of {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl}
    {Δ₁ Δ : TyVarCtx} {τs : List Ty} (hlen : T_d.typeVars.length ≤ τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormedLayout D Δ)
    (hvar : ∀ a ∈ Δ₁.names, a ∈ T_d.boundTypeVars ∨ a ∈ Δ.names) :
    ∀ τ : Ty, τ.WellFormedLayout D Δ₁ → (τ.substTy T_d τs).WellFormedLayout D Δ := by
  have hτs : ∀ v ∈ τs, v.Closed := fun v hv => (hargs v hv).closed
  have harity : ∀ {x : Ty} {Δ' : TyVarCtx}, x.WellFormedLayout D Δ' → x.ArityOk D :=
    fun h => h.arityOk
  refine Ty.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit => intro _ _; simp [Ty.substTy]
  case symbolic => intro _ _ _; simp [Ty.substTy]
  case var =>
    intro a h
    rw [Ty.WellFormedLayout.var_iff] at h
    rcases hvar a h with hmem | hmem
    · obtain ⟨j, hj, hfind⟩ := TypeDecl.tyArg_of_mem_boundTypeVars hmem hlen
      simp only [Ty.substTy, hfind, Option.getD_some]
      exact hargs _ (List.getElem_mem hj)
    · cases hfind : T_d.tyArg τs a with
      | none => simpa [Ty.substTy, hfind, Ty.WellFormedLayout.var_iff] using hmem
      | some v =>
          simp only [Ty.substTy, hfind, Option.getD_some]
          exact hargs _ (TypeDecl.tyArg_mem' hfind)
  case tuple =>
    intro vs ih h
    rw [Ty.WellFormedLayout.tuple_iff] at h
    simp only [Ty.substTy, Ty.WellFormedLayout.tuple_iff, List.mem_map]
    rintro _ ⟨v, hv, rfl⟩
    exact ih v hv (h v hv)
  case mutBorrow =>
    intro α p c ihp ihc h
    rw [Ty.WellFormedLayout.mutBorrow_iff] at h
    simp only [Ty.substTy, Ty.WellFormedLayout.mutBorrow_iff]
    exact ⟨Compat.substTy hD hτs h.1 (harity h.2.1), ihp h.2.1, ihc h.2.2.1, h.2.2.2⟩
  case shrBorrow =>
    intro α τ ih h
    rw [Ty.WellFormedLayout.shrBorrow_iff] at h
    simp only [Ty.substTy, Ty.WellFormedLayout.shrBorrow_iff]
    exact ⟨ih h.1, h.2⟩
  case mutLoan =>
    intro α τ ih h
    rw [Ty.WellFormedLayout.mutLoan_iff] at h
    simp only [Ty.substTy, Ty.WellFormedLayout.mutLoan_iff]
    exact ⟨ih h.1, h.2⟩
  case shrLoan =>
    intro α τ ih h
    rw [Ty.WellFormedLayout.shrLoan_iff] at h
    simp only [Ty.substTy, Ty.WellFormedLayout.shrLoan_iff]
    exact ⟨ih h.1, h.2⟩
  case resLoan =>
    intro α p c β f ihp ihc ihf h
    rw [Ty.WellFormedLayout.resLoan_iff] at h
    simp only [Ty.substTy, Ty.WellFormedLayout.resLoan_iff]
    exact ⟨Compat.substTy hD hτs h.1 (harity h.2.2.1),
      Compat.substTy hD hτs h.2.1 (harity h.2.2.1), ihp h.2.2.1, ihc h.2.2.2.1,
      ihf h.2.2.2.2.1, h.2.2.2.2.2⟩
  case resBorrow =>
    intro α p β f ihp ihf h
    rw [Ty.WellFormedLayout.resBorrow_iff] at h
    simp only [Ty.substTy, Ty.WellFormedLayout.resBorrow_iff]
    exact ⟨Compat.substTy hD hτs h.1 (harity h.2.1), ihp h.2.1, ihf h.2.2.1, h.2.2.2⟩
  case box =>
    intro τ ih h
    rw [Ty.WellFormedLayout.box_iff] at h
    simpa only [Ty.substTy, Ty.WellFormedLayout.box_iff] using ih h
  case bot =>
    intro τ ih h
    rw [Ty.WellFormedLayout.bot_iff] at h
    simpa only [Ty.substTy, Ty.WellFormedLayout.bot_iff] using ih h
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ h
    rw [Ty.WellFormedLayout.ifThenElse_iff] at h
    simp only [Ty.substTy, Ty.WellFormedLayout.ifThenElse_iff]
    exact ⟨Compat.substTy hD hτs h.1 (harity h.2.1), ih₀ h.2.1, ih₁ h.2.2⟩
  case adt =>
    intro U βs vs ih h
    rw [Ty.WellFormedLayout.adt_iff] at h
    obtain ⟨⟨U_d, hd, hlenβ, hlenv⟩, hvs, hβs⟩ := h
    simp only [Ty.substTy]
    refine Ty.WellFormedLayout.adt_iff.mpr ⟨⟨U_d, hd, hlenβ, by simpa using hlenv⟩, ?_, hβs⟩
    simp only [List.mem_map]
    rintro _ ⟨v, hv, rfl⟩
    exact ih v hv (hvs v hv)
  case cons =>
    intro U n vs us ihv ihu h
    rw [Ty.WellFormedLayout.cons_iff] at h
    obtain ⟨hvs, ⟨U_d, hd, hlenv, hn, hlenF, hfields⟩, hus⟩ := h
    have hvsA : Tys.ArityOk D vs := Tys.ArityOk.of_forall (fun v hv => harity (hvs v hv))
    have hmap : (U_d.fieldTypes n (List.replicate U_d.lifetimes.length none) vs).map
          (Ty.substTy T_d τs) =
        U_d.fieldTypes n (List.replicate U_d.lifetimes.length none)
          (vs.map (Ty.substTy T_d τs)) :=
      TypeDecl.fieldTypes_substTy hD hτs hd (le_of_eq hlenv)
    simp only [Ty.substTy]
    refine Ty.WellFormedLayout.cons_iff.mpr ⟨?_, ⟨U_d, hd, by simpa using hlenv, hn, ?_, ?_⟩, ?_⟩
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
    rw [Ty.WellFormedLayout.fnPtr_iff] at h
    obtain ⟨βs, hβ, hC, hvs, hτ⟩ := h
    simp only [Ty.substTy]
    refine Ty.WellFormedLayout.fnPtr_iff.mpr ⟨βs, hβ, hC, ?_, ?_⟩
    · simp only [List.mem_map]
      rintro _ ⟨v, hv, rfl⟩
      rw [← Ty.substTy_openBody hτs]
      exact (ihopen 0 (βs.map some)).1 v hv (hvs v hv)
    · rw [← Ty.substTy_openBody hτs]
      exact (ihopen 0 (βs.map some)).2 hτ
  case variants =>
    intro U vs V ihv ihV h
    rw [Ty.WellFormedLayout.variants_iff] at h
    obtain ⟨hvs, ⟨U_d, hd, hlenv, hV, hne, hlenF, hfields⟩, hus⟩ := h
    have hvsA : Tys.ArityOk D vs := Tys.ArityOk.of_forall (fun v hv => harity (hvs v hv))
    rw [Ty.substTy_variants, Ty.WellFormedLayout.variants_iff]
    refine ⟨?_, ⟨U_d, hd, by simpa using hlenv, by simpa using hV,
      Variants.exists_ne_none_map_optMap hne, ?_, ?_⟩, ?_⟩
    · simp only [List.mem_map]
      rintro _ ⟨v, hv, rfl⟩
      exact ihv v hv (hvs v hv)
    · intro n υs hn
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hn
      simpa using hlenF n υs₀ h₀
    · intro n υs hn k hk hk'
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hn
      simp only [List.getElem_map]
      rw [TypeDecl.subst_field_substTy hD hτs hd (le_of_eq hlenv) hk']
      have hA := (TypeDecl.fieldTypes_arityOk (n := n) (αs := U_d.emptyLftArgs) hD hd hvsA).get
        k (by simpa [TypeDecl.fieldTypes, Constructor.types] using hk')
      simp only [TypeDecl.fieldTypes, Constructor.types, List.getElem_map] at hA
      exact Compat.substTy hD hτs (hfields n υs₀ h₀ k (by simpa using hk) hk') hA
    · intro υs hυs υ hυ'
      obtain ⟨υs₀, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs
      obtain ⟨υ₀, hυ₀, rfl⟩ := List.mem_map.mp hυ'
      exact ihV υs₀ h₀ υ₀ hυ₀ (hus υs₀ h₀ υ₀ hυ₀)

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
    {τs : List Ty} {j : Nat} (hj : j < T_d.typeVars.length) :
    T_d.tyArg τs (T_d.typeVars[j]).name = τs[j]? := by
  simp only [TypeDecl.tyArg, findIdx?_map_nodup TyVarBinder.name hnd hj]

/-- **Type-only instantiation preserves well-formedness**, at well-formed
    arguments. -/
theorem Ty.WellFormed.substTy_of {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl}
    {Δ₁ Δ : TyVarCtx} {τs : List Ty} (hlen : T_d.typeVars.length ≤ τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ)
    (hvar : ∀ a ∈ Δ₁.names, a ∈ T_d.boundTypeVars ∨ a ∈ Δ.names) :
    ∀ τ : Ty, τ.WellFormed D Δ₁ → (τ.substTy T_d τs).WellFormed D Δ := fun τ h =>
  (Ty.WellFormedLayout.substTy_of hD hlen (fun v hv => (hargs v hv).toLayout) hvar τ
    h.toLayout).toWF

theorem Ty.WellFormedLayout.substTy {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl}
    {Δ : TyVarCtx} {τs : List Ty} (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormedLayout D Δ) :
    ∀ τ : Ty, τ.WellFormedLayout D T_d.boundTyVarCtx → (τ.substTy T_d τs).WellFormedLayout D Δ :=
  Ty.WellFormedLayout.substTy_of hD (le_of_eq hlen) hargs
    (fun a ha => Or.inl (by simpa [TypeDecl.boundTyVarCtx] using ha))

theorem Ty.WellFormed.substTy {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl}
    {Δ : TyVarCtx} {τs : List Ty} (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) :
    ∀ τ : Ty, τ.WellFormed D T_d.boundTyVarCtx → (τ.substTy T_d τs).WellFormed D Δ :=
  Ty.WellFormed.substTy_of hD (le_of_eq hlen) hargs
    (fun a ha => Or.inl (by simpa [TypeDecl.boundTyVarCtx] using ha))

/-- Well-formed layouts are monotone in the names of the type-variable context. -/
theorem Ty.WellFormedLayout.names_mono {D : DeclCtx} {Δ Δ' : TyVarCtx}
    (hn : Δ.names ⊆ Δ'.names) : ∀ v : Ty, v.WellFormedLayout D Δ → v.WellFormedLayout D Δ' := by
  refine Ty.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit => intros; simp only [Ty.WellFormedLayout.lit_iff]
  case var => intro a h; rw [Ty.WellFormedLayout.var_iff] at h ⊢; exact hn h
  case symbolic => intros; simp only [Ty.WellFormedLayout.symbolic_iff]
  case tuple =>
    intro τs ih h
    simp only [Ty.WellFormedLayout.tuple_iff] at h ⊢
    exact fun τ hτ => ih τ hτ (h τ hτ)
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc h
    simp only [Ty.WellFormedLayout.mutBorrow_iff] at h ⊢
    exact ⟨h.1, ihp h.2.1, ihc h.2.2.1, h.2.2.2⟩
  case shrBorrow =>
    intro α τ ih h
    simp only [Ty.WellFormedLayout.shrBorrow_iff] at h ⊢
    exact ⟨ih h.1, h.2⟩
  case mutLoan =>
    intro α τ ih h
    simp only [Ty.WellFormedLayout.mutLoan_iff] at h ⊢
    exact ⟨ih h.1, h.2⟩
  case shrLoan =>
    intro α τ ih h
    simp only [Ty.WellFormedLayout.shrLoan_iff] at h ⊢
    exact ⟨ih h.1, h.2⟩
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf h
    simp only [Ty.WellFormedLayout.resLoan_iff] at h ⊢
    exact ⟨h.1, h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2.1, h.2.2.2.2.2⟩
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf h
    simp only [Ty.WellFormedLayout.resBorrow_iff] at h ⊢
    exact ⟨h.1, ihp h.2.1, ihf h.2.2.1, h.2.2.2⟩
  case box =>
    intro τ ih h
    simp only [Ty.WellFormedLayout.box_iff] at h ⊢
    exact ih h
  case bot =>
    intro τ ih h
    simp only [Ty.WellFormedLayout.bot_iff] at h ⊢
    exact ih h
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ h
    simp only [Ty.WellFormedLayout.ifThenElse_iff] at h ⊢
    exact ⟨h.1, ih₀ h.2.1, ih₁ h.2.2⟩
  case adt =>
    intro T αs τs ih h
    simp only [Ty.WellFormedLayout.adt_iff] at h ⊢
    exact ⟨h.1, fun τ hτ => ih τ hτ (h.2.1 τ hτ), h.2.2⟩
  case cons =>
    intro T n τs υs ihτ ihυ h
    simp only [Ty.WellFormedLayout.cons_iff] at h ⊢
    exact ⟨fun τ hτ => ihτ τ hτ (h.1 τ hτ), h.2.1, fun υ hυ => ihυ υ hυ (h.2.2 υ hυ)⟩
  case fnPtr =>
    intro n C τs τ _ _ ihop h
    simp only [Ty.WellFormedLayout.fnPtr_iff] at h ⊢
    obtain ⟨βs, hβ, hC, hτs, hτ⟩ := h
    exact ⟨βs, hβ, hC, fun τ' hτ' => (ihop 0 (βs.map some)).1 τ' hτ' (hτs τ' hτ'),
      (ihop 0 (βs.map some)).2 hτ⟩
  case variants =>
    intro T τs V ih ihV h
    rw [Ty.WellFormedLayout.variants_iff] at h ⊢
    exact ⟨fun τ hτ => ih τ hτ (h.1 τ hτ), h.2.1,
      fun υs hυs υ hυ => ihV υs hυs υ hυ (h.2.2 υs hυs υ hυ)⟩

/-- A type well formed at `Δ(T_d)` is a well-formed layout at the bare binders of
    `T_d`. -/
theorem Ty.WellFormed.toLayoutBound {D : DeclCtx} {T_d : TypeDecl} {τ : Ty}
    (h : τ.WellFormed D T_d.tyVarCtx) : τ.WellFormedLayout D T_d.boundTyVarCtx :=
  Ty.WellFormedLayout.names_mono (Δ := T_d.tyVarCtx) (Δ' := T_d.boundTyVarCtx)
    (fun _ h => h) τ h.toLayout

/-- A well-formed layout at `Δ(T_d)` is one at the bare binders of `T_d`. -/
theorem Ty.WellFormedLayout.toBound {D : DeclCtx} {T_d : TypeDecl} {τ : Ty}
    (h : τ.WellFormedLayout D T_d.tyVarCtx) : τ.WellFormedLayout D T_d.boundTyVarCtx :=
  Ty.WellFormedLayout.names_mono (Δ := T_d.tyVarCtx) (Δ' := T_d.boundTyVarCtx)
    (fun _ h => h) τ h

/-- Every declared field type of every constructor is a well-formed layout at
    the bare binders of the declaration. -/
theorem DeclCtx.WellFormed.ctor_wellFormedLayout {D : DeclCtx} (hD : D.WellFormed)
    {U : String} {U_d : TypeDecl} (hd : D.HasTypeDecl U U_d)
    (n : Nat) {τ : Ty} (hτ : τ ∈ (U_d.ctor n).types) :
    τ.WellFormedLayout D U_d.boundTyVarCtx :=
  Ty.WellFormedLayout.names_mono (Δ := U_d.tyVarCtx) (Δ' := U_d.boundTyVarCtx)
    (fun _ h => h) τ (hD.ctor_wellFormed hd n hτ).toLayout

/-- Well-formedness is monotone in the type-variable context. -/
theorem Ty.WellFormed.names_mono {D : DeclCtx} {Δ Δ' : TyVarCtx}
    (hn : Δ.names ⊆ Δ'.names) :
    ∀ v : Ty, v.WellFormed D Δ → v.WellFormed D Δ' := fun v h =>
  (Ty.WellFormedLayout.names_mono hn v h.toLayout).toWF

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
theorem Ty.eraseFree_openBody (ws : List (Option Lifetime)) (τ : Ty) :
    (τ.open ws).eraseFree = τ.eraseFree.open (ws.map (fun _ => none)) :=
  Ty.mapOptLifetimes_openLft _ ws τ 0

/-- The closedness of the opened constraints of a function pointer only depends
    on their erasure. -/
theorem LftVarConstraint.closed_openBody_of_eraseFree_eq {C C' : List LftVarConstraint}
    {ws : List (Option Lifetime)}
    (h : LftVarConstraint.mapFree (fun _ => none) C' = LftVarConstraint.mapFree (fun _ => none) C)
    (hC : LftVarConstraint.Closed (LftVarConstraint.open ws 0 C)) :
    LftVarConstraint.Closed (LftVarConstraint.open ws 0 C') := by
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
theorem Ty.WellFormedLayout.compat_of_eraseFree {D : DeclCtx} {Δ : TyVarCtx} :
    ∀ {X : Ty}, X.WellFormedLayout D Δ → ∀ {Y : Ty}, Y.eraseFree = X.eraseFree →
      Compat D X Y := by
  intro X
  induction X using Ty.induct_open with
  | lit l =>
      intro _ Y heq
      cases Y with
      | lit l' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.lit.injEq] at heq
          subst heq; exact .refl
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | var a =>
      intro _ Y heq
      cases Y with
      | var a' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.var.injEq] at heq
          subst heq; exact .refl
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | symbolic s l =>
      intro _ Y heq
      cases Y with
      | symbolic s' l' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.symbolic.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact .refl
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | tuple τs ih =>
      intro h Y heq
      rw [Ty.WellFormedLayout.tuple_iff] at h
      cases Y with
      | tuple τs' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.tuple.injEq] at heq
          obtain ⟨hlen, hpt⟩ := List.map_eq_map_pointwise heq
          exact .tuple rfl rfl hlen.symm (fun i hi =>
            ih _ (List.getElem_mem hi) (h _ (List.getElem_mem hi))
              (hpt i (by omega) hi))
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | mutBorrow α p c ihp ihc =>
      intro h Y heq
      rw [Ty.WellFormedLayout.mutBorrow_iff] at h
      obtain ⟨_, hp, hc, hα⟩ := h
      cases Y with
      | mutBorrow α' p' c' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.mutBorrow.injEq] at heq
          obtain ⟨hα', hp', hc'⟩ := heq
          obtain ⟨a, rfl⟩ := LftVar.LC_nil_exists_bind hα
          obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists_bind (LftVar.closed_of_eraseFree_eq hα' hα)
          exact .mutBorrow rfl rfl (ihp hp hp') (ihc hc hc')
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | shrBorrow α τ ih =>
      intro h Y heq
      rw [Ty.WellFormedLayout.shrBorrow_iff] at h
      cases Y with
      | shrBorrow α' τ' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.shrBorrow.injEq] at heq
          obtain ⟨a, rfl⟩ := LftVar.LC_nil_exists_bind h.2
          obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists_bind (LftVar.closed_of_eraseFree_eq heq.1 h.2)
          exact .shrBorrow rfl rfl (ih h.1 heq.2)
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | mutLoan α τ ih =>
      intro h Y heq
      rw [Ty.WellFormedLayout.mutLoan_iff] at h
      cases Y with
      | mutLoan α' τ' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.mutLoan.injEq] at heq
          obtain ⟨a, rfl⟩ := LftVar.LC_nil_exists_bind h.2
          obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists_bind (LftVar.closed_of_eraseFree_eq heq.1 h.2)
          exact .mutLoan rfl ((ih h.1 heq.2).trans (Compat.mutLoan rfl (.refl)).symm)
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | shrLoan α τ ih =>
      intro h Y heq
      rw [Ty.WellFormedLayout.shrLoan_iff] at h
      cases Y with
      | shrLoan α' τ' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.shrLoan.injEq] at heq
          obtain ⟨a, rfl⟩ := LftVar.LC_nil_exists_bind h.2
          obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists_bind (LftVar.closed_of_eraseFree_eq heq.1 h.2)
          exact .shrLoan rfl ((ih h.1 heq.2).trans (Compat.shrLoan rfl (.refl)).symm)
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | resBorrow α p β f ihp ihf =>
      intro h Y heq
      rw [Ty.WellFormedLayout.resBorrow_iff] at h
      obtain ⟨_, hp, hf, hα, hβ⟩ := h
      cases Y with
      | resBorrow α' p' β' f' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.resBorrow.injEq] at heq
          obtain ⟨hα', hp', hβ', hf'⟩ := heq
          obtain ⟨a, rfl⟩ := LftVar.LC_nil_exists_bind hα
          obtain ⟨b, rfl⟩ := LftVar.LC_nil_exists_bind hβ
          obtain ⟨a', rfl⟩ := LftVar.LC_nil_exists_bind (LftVar.closed_of_eraseFree_eq hα' hα)
          obtain ⟨b', rfl⟩ := LftVar.LC_nil_exists_bind (LftVar.closed_of_eraseFree_eq hβ' hβ)
          exact .resBorrow rfl ((Compat.mutBorrow rfl rfl (ihf hf hf') (ihp hp hp')).trans
            (Compat.resBorrow rfl (.refl)).symm)
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | resLoan α p c β f ihp ihc ihf =>
      intro h Y heq
      rw [Ty.WellFormedLayout.resLoan_iff] at h
      obtain ⟨hpc, hpf, hp, hc, hf, hα, hβ⟩ := h
      cases Y with
      | resLoan α' p' c' β' f' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.resLoan.injEq] at heq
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
              (hcc.symm.trans (hpc.symm.trans (hpf.trans hff))) (.refl)).symm
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | box τ ih =>
      intro h Y heq
      rw [Ty.WellFormedLayout.box_iff] at h
      cases Y with
      | box τ' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.box.injEq] at heq
          exact .box rfl rfl (ih h heq)
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | bot τ ih =>
      intro h Y heq
      rw [Ty.WellFormedLayout.bot_iff] at h
      cases Y with
      | bot τ' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.bot.injEq] at heq
          exact .bot rfl ((ih h heq).trans (Compat.bot rfl (.refl)).symm)
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h Y heq
      rw [Ty.WellFormedLayout.ifThenElse_iff] at h
      obtain ⟨h01, h₀, h₁⟩ := h
      cases Y with
      | ifThenElse s' τ₀' τ₁' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.ifThenElse.injEq] at heq
          obtain ⟨rfl, he₀, he₁⟩ := heq
          have hc₀ := ih₀ h₀ he₀
          have hc₁ := ih₁ h₁ he₁
          exact (Compat.ifThenElse rfl hc₀ (h01.symm.trans hc₀)).trans
            (Compat.ifThenElse rfl (.refl) (hc₁.symm.trans (h01.symm.trans hc₀))).symm
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | adt T αs τs ih =>
      intro h Y heq
      rw [Ty.WellFormedLayout.adt_iff] at h
      obtain ⟨_, hτs, hαs⟩ := h
      cases Y with
      | adt T' αs' τs' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.adt.injEq] at heq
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
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | cons T n τs υs ihτ ihυ =>
      intro h Y heq
      rw [Ty.WellFormedLayout.cons_iff] at h
      obtain ⟨hτs, ⟨T_d, hd, hlenτ, hn, hlenF, hcomp⟩, hυs⟩ := h
      cases Y with
      | cons T' n' τs' υs' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.cons.injEq] at heq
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
            .consAdtOld rfl rfl hd (by simp) rfl (fun _ _ => .refl) hn rfl hlenF.symm
              (fun k hk => (hcomp k (by omega) hk).symm) hlenτ.symm
          have hY : Compat D (.cons _ _ τs' υs')
              (.adt _ ((List.replicate T_d.lifetimes.length none).map LftVar.ofOpt) τs) :=
            .consAdtOld rfl rfl hd (by simp) hlτ (fun j hj => (hτc j (by omega) hj).symm) hn rfl
              (by omega) (fun k hk =>
                (hυc k (by omega) hk).symm.trans (hcomp k (by omega) (by omega)).symm)
              hlenτ.symm
          exact hX.trans hY.symm
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | fnPtr n C τs τ _ _ ihopen =>
      intro h Y heq
      rw [Ty.WellFormedLayout.fnPtr_iff] at h
      obtain ⟨βs, hβ, hC, hτs, hτ⟩ := h
      cases Y with
      | fnPtr n' C' τs' τ' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.fnPtr.injEq] at heq
          obtain ⟨rfl, hC', hτs', hτ'⟩ := heq
          obtain ⟨hlen, hpt⟩ := List.map_eq_map_pointwise hτs'
          refine .fnPtr (γs := βs) (γs' := βs) rfl rfl hβ hβ hlen.symm hC
            (LftVarConstraint.closed_openBody_of_eraseFree_eq hC' hC) (fun k hk => ?_) ?_
          · refine (ihopen 0 (βs.map some)).1 _ (List.getElem_mem hk)
              (hτs _ (List.getElem_mem hk)) ?_
            show (τs'[k].open _).eraseFree = (τs[k].open _).eraseFree
            rw [Ty.eraseFree_openBody, Ty.eraseFree_openBody]
            exact congrArg _ (hpt k (by omega) hk)
          · refine (ihopen 0 (βs.map some)).2 hτ ?_
            show (τ'.open _).eraseFree = (τ.open _).eraseFree
            rw [Ty.eraseFree_openBody, Ty.eraseFree_openBody]
            exact congrArg _ hτ'
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | variants T τs V ihτ ihV =>
      intro h Y heq
      rw [Ty.WellFormedLayout.variants_iff] at h
      obtain ⟨hτs, ⟨T_d, hd, hlenτ, hV, hne, hlenF, hcomp⟩, hυs⟩ := h
      cases Y with
      | variants T' τs' V' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes_variants, Ty.variants.injEq] at heq
          obtain ⟨rfl, hτ', hV'⟩ := heq
          obtain ⟨hlτ, hpτ⟩ := List.map_eq_map_pointwise hτ'
          have hlenV : V'.length = V.length := by simpa using congrArg List.length hV'
          have hτc : ∀ j (hj : j < τs.length) (hj' : j < τs'.length), Compat D τs[j] τs'[j] :=
            fun j hj hj' => ihτ _ (List.getElem_mem hj) (hτs _ (List.getElem_mem hj))
              (hpτ j hj' hj)
          have hne' : ∃ n, Variants.lookup V' n ≠ none := by
            obtain ⟨n, hn⟩ := hne
            obtain ⟨υs, hυs⟩ := Option.ne_none_iff_exists'.mp hn
            obtain ⟨υs', hυs', -⟩ := Variants.lookup_of_map_optMap_eq hV' hυs
            exact ⟨n, by simp [hυs']⟩
          have hX : Compat D (.variants T' τs V)
              (.adt T' (T_d.emptyLftArgs.map LftVar.ofOpt) τs) :=
            .variantsAdt rfl rfl hd (by simp [TypeDecl.emptyLftArgs]) rfl hlenτ.symm
              (fun _ _ => .refl) hV.symm hne rfl (fun n υs hn => (hlenF n υs hn).symm)
              (fun n υs hn k hk hk' => (hcomp n υs hn k hk hk').symm)
          have hY : Compat D (.variants T' τs' V')
              (.adt T' (T_d.emptyLftArgs.map LftVar.ofOpt) τs) := by
            refine .variantsAdt rfl rfl hd (by simp [TypeDecl.emptyLftArgs]) hlτ (by omega)
              (fun j hj => (hτc j (by omega) hj).symm) (by omega) hne' rfl ?_ ?_
            · intro n υs' hn
              obtain ⟨υs, hυs₀, he⟩ := Variants.lookup_of_map_optMap_eq hV'.symm hn
              obtain ⟨hl, -⟩ := List.map_eq_map_pointwise he
              rw [← hl]
              exact (hlenF n υs hυs₀).symm
            · intro n υs' hn k hk hk'
              obtain ⟨υs, hυs₀, he⟩ := Variants.lookup_of_map_optMap_eq hV'.symm hn
              obtain ⟨hl, hp⟩ := List.map_eq_map_pointwise he
              have hk₀ : k < υs.length := by omega
              have hc := ihV υs (Variants.lookup_mem hυs₀) _ (List.getElem_mem hk₀)
                (hυs υs (Variants.lookup_mem hυs₀) _ (List.getElem_mem hk₀))
                (Y := υs'[k]) (hp k hk₀ hk).symm
              exact hc.symm.trans (hcomp n υs hυs₀ k hk₀ hk').symm
          exact hX.trans hY.symm
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq


theorem Ty.WellFormed.compat_of_eraseFree {D : DeclCtx} {Δ : TyVarCtx} {X : Ty}
    (h : X.WellFormed D Δ) {Y : Ty} (heq : Y.eraseFree = X.eraseFree) : Compat D X Y :=
  h.toLayout.compat_of_eraseFree heq

/-- Erasing commutes with a type-only instantiation. -/
theorem Ty.eraseFree_substTy {T_d : TypeDecl} {τs : List Ty} :
    ∀ τ : Ty, (τ.substTy T_d τs).eraseFree = τ.eraseFree.substTy T_d (τs.map Ty.eraseFree) := by
  refine Ty.induct ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow ?resLoan
    ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse ?variants
  case lit => intro _; simp only [Ty.eraseFree, Ty.substTy, Ty.mapOptLifetimes]
  case symbolic => intro _ _; simp only [Ty.eraseFree, Ty.substTy, Ty.mapOptLifetimes]
  case var =>
    intro a
    simp only [Ty.eraseFree, Ty.substTy, Ty.mapOptLifetimes, TypeDecl.tyArg_map']
    cases T_d.tyArg τs a with
    | none => simp only [Option.getD_none, Option.map_none, Ty.mapOptLifetimes]
    | some v => simp only [Option.getD_some, Option.map_some]
  case tuple =>
    intro vs ih
    simp only [Ty.eraseFree, Ty.substTy, Ty.mapOptLifetimes, List.map_map, Function.comp_def]
    exact congrArg Ty.tuple (List.map_congr_left (fun v hv => ih v hv))
  case mutBorrow =>
    intro α p c ihp ihc
    simp only [Ty.eraseFree, Ty.substTy, Ty.mapOptLifetimes] at ihp ihc ⊢
    rw [ihp, ihc]
  case shrBorrow | mutLoan | shrLoan =>
    intro α τ ih
    simp only [Ty.eraseFree, Ty.substTy, Ty.mapOptLifetimes] at ih ⊢
    rw [ih]
  case resLoan =>
    intro α p c β f ihp ihc ihf
    simp only [Ty.eraseFree, Ty.substTy, Ty.mapOptLifetimes] at ihp ihc ihf ⊢
    rw [ihp, ihc, ihf]
  case resBorrow =>
    intro α p β f ihp ihf
    simp only [Ty.eraseFree, Ty.substTy, Ty.mapOptLifetimes] at ihp ihf ⊢
    rw [ihp, ihf]
  case box | bot =>
    intro τ ih
    simp only [Ty.eraseFree, Ty.substTy, Ty.mapOptLifetimes] at ih ⊢
    rw [ih]
  case adt =>
    intro U βs vs ih
    simp only [Ty.eraseFree, Ty.substTy, Ty.mapOptLifetimes, List.map_map, Function.comp_def]
    exact congrArg _ (List.map_congr_left (fun v hv => ih v hv))
  case cons =>
    intro U n vs us ihv ihu
    simp only [Ty.eraseFree, Ty.substTy, Ty.mapOptLifetimes, List.map_map, Function.comp_def]
    rw [List.map_congr_left (fun v hv => ihv v hv), List.map_congr_left (fun v hv => ihu v hv)]
  case fnPtr =>
    intro n C vs τ ihs ih
    simp only [Ty.eraseFree, Ty.substTy, Ty.mapOptLifetimes, List.map_map, Function.comp_def] at ih ⊢
    rw [List.map_congr_left (fun v hv => ihs v hv), ih]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁
    simp only [Ty.eraseFree, Ty.substTy, Ty.mapOptLifetimes] at ih₀ ih₁ ⊢
    rw [ih₀, ih₁]
  case variants =>
    intro U vs V ih ihV
    rw [Ty.substTy_variants]
    simp only [Ty.eraseFree, Ty.mapOptLifetimes_variants]
    rw [Ty.substTy_variants]
    congr 1
    · simp only [List.map_map]
      exact List.map_congr_left (fun v hv => ih v hv)
    · apply Variants.map_optMap_comm
      intro υs hυs
      simp only [List.map_map]
      exact List.map_congr_left (fun v hv => ihV υs hυs v hv)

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
theorem Ty.eraseFree_substDecl {T_d : TypeDecl} {τs : List Ty}
    (hτs : ∀ v ∈ τs, v.Closed) (τ : Ty) :
    ∀ (αs : List (Option LftVar)), (∀ α ∈ αs, LftVar.ClosedIn [] α) →
      (τ.substDecl T_d αs τs).eraseFree = (τ.substTy T_d τs).eraseFree := by
  have hshift : τs.map (Ty.shiftLft 0) = τs := by
    conv_rhs => rw [← List.map_id τs]
    exact List.map_congr_left (fun v hv => Ty.shiftLft_of_LC v [] 0 (hτs v hv) (Nat.zero_le _))
  induction τ using Ty.induct with
  | lit l => intro _ _; simp only [Ty.substDecl, Ty.substTy]
  | symbolic s l => intro _ _; simp only [Ty.substDecl, Ty.substTy]
  | var a => intro _ _; simp only [Ty.substDecl, Ty.substTy]
  | tuple vs ih =>
      intro αs hαs
      simp only [Ty.eraseFree, Ty.substDecl, Ty.substTy, Ty.mapOptLifetimes, List.map_map,
        Function.comp_def]
      exact congrArg Ty.tuple (List.map_congr_left (fun v hv => ih v hv αs hαs))
  | mutBorrow α p c ihp ihc =>
      intro αs hαs
      have hp := ihp αs hαs
      have hc := ihc αs hαs
      simp only [Ty.eraseFree, Ty.substDecl, Ty.substTy, Ty.mapOptLifetimes] at hp hc ⊢
      rw [hp, hc, TypeDecl.eraseFree_substLftVar hαs]
  | shrBorrow α τ ih =>
      intro αs hαs
      have h := ih αs hαs
      simp only [Ty.eraseFree, Ty.substDecl, Ty.substTy, Ty.mapOptLifetimes] at h ⊢
      rw [h, TypeDecl.eraseFree_substLftVar hαs]
  | mutLoan α τ ih =>
      intro αs hαs
      have h := ih αs hαs
      simp only [Ty.eraseFree, Ty.substDecl, Ty.substTy, Ty.mapOptLifetimes] at h ⊢
      rw [h, TypeDecl.eraseFree_substLftVar hαs]
  | shrLoan α τ ih =>
      intro αs hαs
      have h := ih αs hαs
      simp only [Ty.eraseFree, Ty.substDecl, Ty.substTy, Ty.mapOptLifetimes] at h ⊢
      rw [h, TypeDecl.eraseFree_substLftVar hαs]
  | resLoan α p c β f ihp ihc ihf =>
      intro αs hαs
      have hp := ihp αs hαs
      have hc := ihc αs hαs
      have hf := ihf αs hαs
      simp only [Ty.eraseFree, Ty.substDecl, Ty.substTy, Ty.mapOptLifetimes] at hp hc hf ⊢
      rw [hp, hc, hf, TypeDecl.eraseFree_substLftVar hαs, TypeDecl.eraseFree_substLftVar hαs]
  | resBorrow α p β f ihp ihf =>
      intro αs hαs
      have hp := ihp αs hαs
      have hf := ihf αs hαs
      simp only [Ty.eraseFree, Ty.substDecl, Ty.substTy, Ty.mapOptLifetimes] at hp hf ⊢
      rw [hp, hf, TypeDecl.eraseFree_substLftVar hαs, TypeDecl.eraseFree_substLftVar hαs]
  | box τ ih =>
      intro αs hαs
      have h := ih αs hαs
      simp only [Ty.eraseFree, Ty.substDecl, Ty.substTy, Ty.mapOptLifetimes] at h ⊢
      rw [h]
  | bot τ ih =>
      intro αs hαs
      have h := ih αs hαs
      simp only [Ty.eraseFree, Ty.substDecl, Ty.substTy, Ty.mapOptLifetimes] at h ⊢
      rw [h]
  | adt U βs vs ih =>
      intro αs hαs
      simp only [Ty.eraseFree, Ty.substDecl, Ty.substTy, Ty.mapOptLifetimes, List.map_map,
        Function.comp_def, TypeDecl.eraseFree_substLftVar hαs]
      exact congrArg _ (List.map_congr_left (fun v hv => ih v hv αs hαs))
  | cons U n vs us ihv ihu =>
      intro αs hαs
      simp only [Ty.eraseFree, Ty.substDecl, Ty.substTy, Ty.mapOptLifetimes, List.map_map,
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
      simp only [Ty.eraseFree, Ty.substDecl, Ty.substTy, Ty.mapOptLifetimes, hshift, List.map_map,
        Function.comp_def, TypeDecl.substConstraints, LftVarConstraint.mapFree] at h ⊢
      rw [h, List.map_congr_left (fun v hv => ihs v hv _ hαs')]
      simp only [TypeDecl.eraseFree_substLftVar hαs']
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro αs hαs
      have h₀ := ih₀ αs hαs
      have h₁ := ih₁ αs hαs
      simp only [Ty.eraseFree, Ty.substDecl, Ty.substTy, Ty.mapOptLifetimes] at h₀ h₁ ⊢
      rw [h₀, h₁]
  | variants U vs V ih ihV =>
      intro αs hαs
      rw [Ty.substDecl_variants, Ty.substTy_variants]
      simp only [Ty.eraseFree, Ty.mapOptLifetimes_variants]
      congr 1
      · simp only [List.map_map]
        exact List.map_congr_left (fun v hv => ih v hv αs hαs)
      · apply Variants.map_optMap_comm
        intro υs hυs
        simp only [List.map_map]
        exact List.map_congr_left (fun v hv => ihV υs hυs v hv αs hαs)

/-- The `k`-th instantiated field type is the instantiation of the `k`-th
    declared field type. -/
private theorem TypeDecl.fieldTypes_getElem' {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty} {k : Nat}
    (hk : k < (T_d.fieldTypes n αs τs).length) :
    ∃ hk' : k < (T_d.ctor n).types.length,
      (T_d.fieldTypes n αs τs)[k] =
        (T_d.ctor n).types[k].substDecl T_d (αs.map LftVar.ofOpt) τs := by
  have hk' : k < (T_d.ctor n).types.length := by simpa [TypeDecl.fieldTypes_eq_substDecl] using hk
  exact ⟨hk', by simp [TypeDecl.fieldTypes_eq_substDecl]⟩

/-- The `k`-th instantiated field type is the `k`-th declared field instantiated by
    `Ty.subst`. -/
theorem TypeDecl.getElem_fieldTypes {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty} {k : Nat}
    (hk : k < (T_d.fieldTypes n αs τs).length) (hk' : k < (T_d.ctor n).fields.length) :
    (T_d.fieldTypes n αs τs)[k] = Ty.subst (T_d.substParams αs τs) (T_d.ctor n).fields[k] := by
  simp [TypeDecl.fieldTypes, Constructor.types]

/-- A declared field instantiated by `Ty.subst` is its `Ty.substDecl` instance. -/
private theorem TypeDecl.subst_field_eq_substDecl {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty} {k : Nat}
    (hk : k < (T_d.ctor n).fields.length) :
    ∃ hk' : k < (T_d.ctor n).types.length,
      Ty.subst (T_d.substParams αs τs) (T_d.ctor n).fields[k] =
        (T_d.ctor n).types[k].substDecl T_d (αs.map LftVar.ofOpt) τs := by
  have hk₂ : k < (T_d.fieldTypes n αs τs).length := by
    simpa [TypeDecl.fieldTypes, Constructor.types] using hk
  obtain ⟨hk', hF⟩ := TypeDecl.fieldTypes_getElem' hk₂
  refine ⟨hk', ?_⟩
  rw [← hF]
  simp [TypeDecl.fieldTypes, Constructor.types]

/-- **Well-formed layouts only depend on the lifetime erasure**, among values with
    the same erasure: compatibility premises transfer by
    `Ty.WellFormedLayout.compat_of_eraseFree`; the field premise of a constructor
    goes through the declared field type instantiated by `Ty.substTy`, which
    is well formed (`Ty.WellFormedLayout.substTy`) and has the erasure of both
    instantiations. -/
theorem Ty.WellFormedLayout.of_eraseFree {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    ∀ {X : Ty}, X.WellFormedLayout D Δ → ∀ {Y : Ty}, Y.eraseFree = X.eraseFree →
      Y.WellFormedLayout D Δ := by
  intro X
  induction X using Ty.induct_open with
  | lit l =>
      intro h Y heq
      cases Y with
      | lit l' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.lit.injEq] at heq
          subst heq; exact h
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | var a =>
      intro h Y heq
      cases Y with
      | var a' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.var.injEq] at heq
          subst heq; exact h
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | symbolic s l =>
      intro h Y heq
      cases Y with
      | symbolic s' l' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.symbolic.injEq] at heq
          obtain ⟨rfl, rfl⟩ := heq
          exact h
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | tuple τs ih =>
      intro h Y heq
      rw [Ty.WellFormedLayout.tuple_iff] at h
      cases Y with
      | tuple τs' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.tuple.injEq] at heq
          obtain ⟨hlen, hpt⟩ := List.map_eq_map_pointwise heq
          rw [Ty.WellFormedLayout.tuple_iff]
          intro v hv
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
          exact ih _ (List.getElem_mem (by omega)) (h _ (List.getElem_mem (by omega)))
            (hpt i hi (by omega))
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | mutBorrow α p c ihp ihc =>
      intro h Y heq
      rw [Ty.WellFormedLayout.mutBorrow_iff] at h
      obtain ⟨hpc, hp, hc, hα⟩ := h
      cases Y with
      | mutBorrow α' p' c' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.mutBorrow.injEq] at heq
          obtain ⟨hα', hp', hc'⟩ := heq
          exact Ty.WellFormedLayout.mutBorrow_iff.mpr
            ⟨(hp.compat_of_eraseFree hp').symm.trans (hpc.trans (hc.compat_of_eraseFree hc')),
              ihp hp hp', ihc hc hc', LftVar.closed_of_eraseFree_eq hα' hα⟩
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | shrBorrow α τ ih =>
      intro h Y heq
      rw [Ty.WellFormedLayout.shrBorrow_iff] at h
      cases Y with
      | shrBorrow α' τ' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.shrBorrow.injEq] at heq
          exact Ty.WellFormedLayout.shrBorrow_iff.mpr
            ⟨ih h.1 heq.2, LftVar.closed_of_eraseFree_eq heq.1 h.2⟩
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | mutLoan α τ ih =>
      intro h Y heq
      rw [Ty.WellFormedLayout.mutLoan_iff] at h
      cases Y with
      | mutLoan α' τ' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.mutLoan.injEq] at heq
          exact Ty.WellFormedLayout.mutLoan_iff.mpr
            ⟨ih h.1 heq.2, LftVar.closed_of_eraseFree_eq heq.1 h.2⟩
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | shrLoan α τ ih =>
      intro h Y heq
      rw [Ty.WellFormedLayout.shrLoan_iff] at h
      cases Y with
      | shrLoan α' τ' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.shrLoan.injEq] at heq
          exact Ty.WellFormedLayout.shrLoan_iff.mpr
            ⟨ih h.1 heq.2, LftVar.closed_of_eraseFree_eq heq.1 h.2⟩
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | resBorrow α p β f ihp ihf =>
      intro h Y heq
      rw [Ty.WellFormedLayout.resBorrow_iff] at h
      obtain ⟨hpf, hp, hf, hα, hβ⟩ := h
      cases Y with
      | resBorrow α' p' β' f' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.resBorrow.injEq] at heq
          obtain ⟨hα', hp', hβ', hf'⟩ := heq
          exact Ty.WellFormedLayout.resBorrow_iff.mpr
            ⟨(hp.compat_of_eraseFree hp').symm.trans (hpf.trans (hf.compat_of_eraseFree hf')),
              ihp hp hp', ihf hf hf', LftVar.closed_of_eraseFree_eq hα' hα,
              LftVar.closed_of_eraseFree_eq hβ' hβ⟩
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | resLoan α p c β f ihp ihc ihf =>
      intro h Y heq
      rw [Ty.WellFormedLayout.resLoan_iff] at h
      obtain ⟨hpc, hpf, hp, hc, hf, hα, hβ⟩ := h
      cases Y with
      | resLoan α' p' c' β' f' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.resLoan.injEq] at heq
          obtain ⟨hα', hp', hc', hβ', hf'⟩ := heq
          have hpp := hp.compat_of_eraseFree hp'
          exact Ty.WellFormedLayout.resLoan_iff.mpr
            ⟨hpp.symm.trans (hpc.trans (hc.compat_of_eraseFree hc')),
              hpp.symm.trans (hpf.trans (hf.compat_of_eraseFree hf')),
              ihp hp hp', ihc hc hc', ihf hf hf', LftVar.closed_of_eraseFree_eq hα' hα,
              LftVar.closed_of_eraseFree_eq hβ' hβ⟩
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | box τ ih =>
      intro h Y heq
      rw [Ty.WellFormedLayout.box_iff] at h
      cases Y with
      | box τ' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.box.injEq] at heq
          exact Ty.WellFormedLayout.box_iff.mpr (ih h heq)
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | bot τ ih =>
      intro h Y heq
      rw [Ty.WellFormedLayout.bot_iff] at h
      cases Y with
      | bot τ' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.bot.injEq] at heq
          exact Ty.WellFormedLayout.bot_iff.mpr (ih h heq)
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h Y heq
      rw [Ty.WellFormedLayout.ifThenElse_iff] at h
      obtain ⟨h01, h₀, h₁⟩ := h
      cases Y with
      | ifThenElse s' τ₀' τ₁' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.ifThenElse.injEq] at heq
          obtain ⟨rfl, he₀, he₁⟩ := heq
          exact Ty.WellFormedLayout.ifThenElse_iff.mpr
            ⟨(h₀.compat_of_eraseFree he₀).symm.trans (h01.trans (h₁.compat_of_eraseFree he₁)),
              ih₀ h₀ he₀, ih₁ h₁ he₁⟩
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | adt T αs τs ih =>
      intro h Y heq
      rw [Ty.WellFormedLayout.adt_iff] at h
      obtain ⟨⟨T_d, hd, hlenα₀, hlenτ₀⟩, hτs, hαs⟩ := h
      cases Y with
      | adt T' αs' τs' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.adt.injEq] at heq
          obtain ⟨rfl, hα', hτ'⟩ := heq
          obtain ⟨hlenα, hptα⟩ := List.map_eq_map_pointwise hα'
          obtain ⟨hlen, hpt⟩ := List.map_eq_map_pointwise hτ'
          refine Ty.WellFormedLayout.adt_iff.mpr ⟨⟨T_d, hd, by omega, by omega⟩, ?_, ?_⟩
          · intro v hv
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ih _ (List.getElem_mem (by omega)) (hτs _ (List.getElem_mem (by omega)))
              (hpt i hi (by omega))
          · intro α hα
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hα
            exact LftVar.closed_of_eraseFree_eq (hptα i hi (by omega))
              (hαs _ (List.getElem_mem (by omega)))
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | cons T n τs υs ihτ ihυ =>
      intro h Y heq
      rw [Ty.WellFormedLayout.cons_iff] at h
      obtain ⟨hτs, ⟨T_d, hd, hlenτ, hn, hlenF, hcomp⟩, hυs⟩ := h
      cases Y with
      | cons T' n' τs' υs' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.cons.injEq] at heq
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
          refine Ty.WellFormedLayout.cons_iff.mpr ⟨hτs', ⟨T_d, hd, by omega, hn, ?_, ?_⟩, hυs'⟩
          · simpa [TypeDecl.fieldTypes_eq_substDecl] using (show (T_d.ctor n').types.length = υs'.length by
              simp only [TypeDecl.fieldTypes_eq_substDecl, List.length_map] at hlenF; omega)
          · intro k hk hk'
            obtain ⟨hkf, hF'⟩ := TypeDecl.fieldTypes_getElem' hk
            have hk₀ : k < (T_d.fieldTypes n' (List.replicate T_d.lifetimes.length none) τs).length := by
              simpa [TypeDecl.fieldTypes_eq_substDecl] using hkf
            obtain ⟨_, hF⟩ := TypeDecl.fieldTypes_getElem' hk₀
            have hP := Ty.WellFormedLayout.substTy hD (T_d := T_d) hlenτ hτs _
              (hD.ctor_wellFormedLayout hd n' (List.getElem_mem hkf))
            have heF : ((T_d.fieldTypes n' (List.replicate T_d.lifetimes.length none) τs)[k]).eraseFree =
                ((T_d.ctor n').types[k].substTy T_d τs).eraseFree := by
              rw [hF]; exact Ty.eraseFree_substDecl hcl _ _ hempty
            have heF' : ((T_d.fieldTypes n' (List.replicate T_d.lifetimes.length none) τs')[k]).eraseFree =
                ((T_d.ctor n').types[k].substTy T_d τs).eraseFree := by
              rw [hF', Ty.eraseFree_substDecl hcl' _ _ hempty, Ty.eraseFree_substTy,
                Ty.eraseFree_substTy, hτ']
            exact (hP.compat_of_eraseFree heF').symm.trans ((hP.compat_of_eraseFree heF).trans
              ((hcomp k hk₀ (by omega)).trans
                ((hυs _ (List.getElem_mem (by omega))).compat_of_eraseFree (hpυ k hk' (by omega)))))
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | fnPtr n C τs τ _ _ ihopen =>
      intro h Y heq
      rw [Ty.WellFormedLayout.fnPtr_iff] at h
      obtain ⟨βs, hβ, hC, hτs, hτ⟩ := h
      cases Y with
      | fnPtr n' C' τs' τ' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.fnPtr.injEq] at heq
          obtain ⟨rfl, hC', hτs', hτ'⟩ := heq
          obtain ⟨hlen, hpt⟩ := List.map_eq_map_pointwise hτs'
          refine Ty.WellFormedLayout.fnPtr_iff.mpr ⟨βs, hβ,
            LftVarConstraint.closed_openBody_of_eraseFree_eq hC' hC, fun v hv => ?_, ?_⟩
          · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hv
            have hk' : k < τs.length := by omega
            refine (ihopen 0 (βs.map some)).1 τs[k] (List.getElem_mem hk')
              (hτs _ (List.getElem_mem hk')) ?_
            show (τs'[k].open _).eraseFree = (τs[k].open _).eraseFree
            rw [Ty.eraseFree_openBody, Ty.eraseFree_openBody]
            exact congrArg _ (hpt k hk (by omega))
          · refine (ihopen 0 (βs.map some)).2 hτ ?_
            show (τ'.open _).eraseFree = (τ.open _).eraseFree
            rw [Ty.eraseFree_openBody, Ty.eraseFree_openBody]
            exact congrArg _ hτ'
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq
  | variants T τs V ihτ ihV =>
      intro h Y heq
      rw [Ty.WellFormedLayout.variants_iff] at h
      obtain ⟨hτs, ⟨T_d, hd, hlenτ, hV, hne, hlenF, hcomp⟩, hυs⟩ := h
      cases Y with
      | variants T' τs' V' =>
          simp only [Ty.eraseFree, Ty.mapOptLifetimes_variants, Ty.variants.injEq] at heq
          obtain ⟨rfl, hτ', hV'⟩ := heq
          obtain ⟨hlτ, hpτ⟩ := List.map_eq_map_pointwise hτ'
          have hlenV : V'.length = V.length := by simpa using congrArg List.length hV'
          have hτs' : ∀ v ∈ τs', v.WellFormedLayout D Δ := by
            intro v hv
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ihτ _ (List.getElem_mem (by omega)) (hτs _ (List.getElem_mem (by omega)))
              (hpτ i hi (by omega))
          have hcl : ∀ v ∈ τs, v.Closed := fun v hv => (hτs v hv).closed
          have hcl' : ∀ v ∈ τs', v.Closed := fun v hv => (hτs' v hv).closed
          have hempty : ∀ α ∈ T_d.emptyLftArgs.map LftVar.ofOpt, LftVar.ClosedIn [] α := by
            intro α hα
            obtain ⟨a, _, rfl⟩ := List.mem_map.mp hα
            exact LftVar.LC_ofOpt [] a
          have hne' : ∃ n, Variants.lookup V' n ≠ none := by
            obtain ⟨n, hn⟩ := hne
            obtain ⟨υs, hυs⟩ := Option.ne_none_iff_exists'.mp hn
            obtain ⟨υs', hυs', -⟩ := Variants.lookup_of_map_optMap_eq hV' hυs
            exact ⟨n, by simp [hυs']⟩
          refine Ty.WellFormedLayout.variants_iff.mpr
            ⟨hτs', ⟨T_d, hd, by omega, by omega, hne', ?_, ?_⟩, ?_⟩
          · intro n υs' hn
            obtain ⟨υs, hυs₀, he⟩ := Variants.lookup_of_map_optMap_eq hV'.symm hn
            obtain ⟨hl, -⟩ := List.map_eq_map_pointwise he
            rw [← hl]
            exact hlenF n υs hυs₀
          · intro n υs' hn k hk hk'
            obtain ⟨υs, hυs₀, he⟩ := Variants.lookup_of_map_optMap_eq hV'.symm hn
            obtain ⟨hl, hp⟩ := List.map_eq_map_pointwise he
            have hk₀ : k < υs.length := by omega
            obtain ⟨hkf, hF'⟩ :=
              TypeDecl.subst_field_eq_substDecl (αs := T_d.emptyLftArgs) (τs := τs') hk'
            obtain ⟨_, hF⟩ :=
              TypeDecl.subst_field_eq_substDecl (αs := T_d.emptyLftArgs) (τs := τs) hk'
            have hP := Ty.WellFormedLayout.substTy hD (T_d := T_d) hlenτ hτs _
              (hD.ctor_wellFormedLayout hd n (List.getElem_mem hkf))
            have heF : (Ty.subst (T_d.substParams T_d.emptyLftArgs τs)
                (T_d.ctor n).fields[k]).eraseFree =
                ((T_d.ctor n).types[k].substTy T_d τs).eraseFree := by
              rw [hF]; exact Ty.eraseFree_substDecl hcl _ _ hempty
            have heF' : (Ty.subst (T_d.substParams T_d.emptyLftArgs τs')
                (T_d.ctor n).fields[k]).eraseFree =
                ((T_d.ctor n).types[k].substTy T_d τs).eraseFree := by
              rw [hF', Ty.eraseFree_substDecl hcl' _ _ hempty, Ty.eraseFree_substTy,
                Ty.eraseFree_substTy, hτ']
            exact (hP.compat_of_eraseFree heF').symm.trans ((hP.compat_of_eraseFree heF).trans
              ((hcomp n υs hυs₀ k hk₀ hk').trans
                ((hυs υs (Variants.lookup_mem hυs₀) _ (List.getElem_mem hk₀)).compat_of_eraseFree
                  (hp k hk₀ hk).symm)))
          · intro υs' hυs' υ' hυ'
            obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs'
            obtain ⟨υs, hυs₀, he⟩ := Variants.lookup_of_map_optMap_eq hV'.symm hn
            obtain ⟨hl, hp⟩ := List.map_eq_map_pointwise he
            obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hυ'
            exact ihV υs (Variants.lookup_mem hυs₀) _ (List.getElem_mem (by omega))
              (hυs υs (Variants.lookup_mem hυs₀) _ (List.getElem_mem (by omega)))
              (hp i (by omega) hi).symm
      | _ => simp [Ty.eraseFree, Ty.mapOptLifetimes] at heq

/-- **Well-formedness only depends on the lifetime erasure.** -/
theorem Ty.WellFormed.of_eraseFree {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {X : Ty} (h : X.WellFormed D Δ) {Y : Ty} (heq : Y.eraseFree = X.eraseFree) :
    Y.WellFormed D Δ :=
  (h.toLayout.of_eraseFree hD heq).toWF

/-- **The instantiated field types of a constructor are well formed**, at
    well-formed type arguments and arbitrary lifetime arguments: they have the
    erasure of the declared field types instantiated by `Ty.substTy`. -/
theorem TypeDecl.fieldTypes_wellFormed_of_args {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty}
    (hd : D.HasTypeDecl T T_d) (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormed D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      (T_d.fieldTypes n αs τs)[k].WellFormed D Δ := by
  intro k hk
  obtain ⟨hkf, hF⟩ := TypeDecl.fieldTypes_getElem' hk
  have hP := Ty.WellFormed.substTy_of hD (T_d := T_d) (le_of_eq hlen) hargs
    (fun a ha => Or.inl (by simpa [TypeDecl.tyVarCtx] using ha))
    _ (hD.ctor_wellFormed hd n (List.getElem_mem hkf))
  refine hP.of_eraseFree hD ?_
  rw [hF]
  refine Ty.eraseFree_substDecl (fun v hv => (hargs v hv).closed) _ _ ?_
  intro α hα
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp hα
  exact LftVar.LC_ofOpt [] a

/-- The instantiated field types of a constructor are well-formed layouts, at
    well-formed layout type arguments and arbitrary lifetime arguments. -/
theorem TypeDecl.fieldTypes_wellFormedLayout_of_args {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty}
    (hd : D.HasTypeDecl T T_d) (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormedLayout D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      (T_d.fieldTypes n αs τs)[k].WellFormedLayout D Δ := by
  intro k hk
  obtain ⟨hkf, hF⟩ := TypeDecl.fieldTypes_getElem' hk
  have hP := Ty.WellFormedLayout.substTy hD (T_d := T_d) hlen hargs _
    (hD.ctor_wellFormedLayout hd n (List.getElem_mem hkf))
  refine hP.of_eraseFree hD ?_
  rw [hF]
  refine Ty.eraseFree_substDecl (fun v hv => (hargs v hv).closed _) _ _ ?_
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
(`Ty.WellFormed.compat_of_eraseFree`). -/
theorem Compat.substDeclL {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl} {Δ Δ₁ : TyVarCtx}
    {αs : List (Option Lifetime)} {τs : List Ty}
    (hlen : T_d.typeVars.length ≤ τs.length) (hargs : ∀ v ∈ τs, v.WellFormedLayout D Δ)
    {τ τ' : Ty} (h : Compat D τ τ')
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
    Ty.WellFormedLayout.names_mono (Δ' := Δ') (fun _ ha => Set.mem_union_right _ ha) v
      (hargs v hv)
  have hvar : ∀ a ∈ Δ₁.names, a ∈ T_d.boundTypeVars ∨ a ∈ Δ'.names :=
    fun _ ha => Or.inr (Set.mem_union_left _ ha)
  have hP := Ty.WellFormedLayout.substTy_of hD hlen hargs' hvar τ hw
  have hP' := Ty.WellFormedLayout.substTy_of hD hlen hargs' hvar τ' hw'
  exact (hP.compat_of_eraseFree (Ty.eraseFree_substDecl hcl τ _ hα)).symm.trans
    ((Compat.substTy hD hcl h hw.arityOk).trans
      (hP'.compat_of_eraseFree (Ty.eraseFree_substDecl hcl τ' _ hα)))

/-- `Compat.substDeclL` at well-formed types and arguments. -/
theorem Compat.substDecl {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl} {Δ Δ₁ : TyVarCtx}
    {αs : List (Option Lifetime)} {τs : List Ty}
    (hlen : T_d.typeVars.length ≤ τs.length) (hargs : ∀ v ∈ τs, v.WellFormed D Δ)
    {τ τ' : Ty} (h : Compat D τ τ')
    (hw : τ.WellFormed D Δ₁) (hw' : τ'.WellFormed D Δ₁) :
    Compat D (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ'.substDecl T_d (αs.map LftVar.ofOpt) τs) :=
  Compat.substDeclL hD hlen (fun v hv => (hargs v hv).toLayout) h hw.toLayout hw'.toLayout

/-! ### Well-formedness survives instantiation

Instantiating a declaration's binders inside a *declared* type yields a type
that is well formed in the ambient context. The type-variable case is exactly
why `Ty.WellFormed` carries a type-variable context: a declared type may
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
theorem Ty.LC_substDecl {T_d : TypeDecl} (τ : Ty) :
    ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Ty),
      τ.ClosedIn A → (∀ α ∈ αs, LftVar.ClosedIn A α) → Tys.ClosedIn A τs →
        (τ.substDecl T_d αs τs).ClosedIn A := by
  apply Ty.rec
    (motive_1 := fun τ => ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Ty),
      τ.ClosedIn A → (∀ α ∈ αs, LftVar.ClosedIn A α) → Tys.ClosedIn A τs →
        (τ.substDecl T_d αs τs).ClosedIn A)
    (motive_2 := fun vs => ∀ (A : List Nat) (αs : List (Option LftVar)) (τs : List Ty),
      Tys.ClosedIn A vs → (∀ α ∈ αs, LftVar.ClosedIn A α) → Tys.ClosedIn A τs →
        Tys.ClosedIn A (vs.map (Ty.substDecl T_d αs τs)))
    (motive_3 := fun V => ∀ υs, some υs ∈ V → ∀ (A : List Nat) (αs : List (Option LftVar))
                            (τs : List Ty),
      Tys.ClosedIn A υs → (∀ α ∈ αs, LftVar.ClosedIn A α) → Tys.ClosedIn A τs →
        Tys.ClosedIn A (υs.map (Ty.substDecl T_d αs τs)))
    (motive_4 := fun υs? => ∀ υs, υs? = some υs → ∀ (A : List Nat) (αs : List (Option LftVar))
                              (τs : List Ty),
      Tys.ClosedIn A υs → (∀ α ∈ αs, LftVar.ClosedIn A α) → Tys.ClosedIn A τs →
        Tys.ClosedIn A (υs.map (Ty.substDecl T_d αs τs)))
    (t := τ)
  case lit | symbolic => intros; simp only [Ty.substDecl, Ty.ClosedIn]
  case var =>
    intro a A αs τs _ _ hτs
    simp only [Ty.substDecl, TypeDecl.tyArg]
    split
    · rename_i j _
      cases hj : τs[j]? with
      | none => simp only [Option.getD_none, Ty.ClosedIn]
      | some τ' =>
          simpa only [Option.getD_some] using
            Tys.LC_iff.mp hτs τ' (List.mem_of_getElem? hj)
    · trivial
  case tuple =>
    intro vs ih A αs τs h hα hτ
    simp only [Ty.ClosedIn] at h
    simp only [Ty.substDecl, Ty.ClosedIn]
    exact ih A αs τs h hα hτ
  case mutBorrow =>
    intro α p q ihp ihq A αs τs h hα hτ
    simp only [Ty.ClosedIn] at h
    simp only [Ty.substDecl, Ty.ClosedIn]
    exact ⟨TypeDecl.LC_substLftVar h.1 hα, ihp A αs τs h.2.1 hα hτ, ihq A αs τs h.2.2 hα hτ⟩
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih A αs τs h hα hτ
    simp only [Ty.ClosedIn] at h
    simp only [Ty.substDecl, Ty.ClosedIn]
    exact ⟨TypeDecl.LC_substLftVar h.1 hα, ih A αs τs h.2 hα hτ⟩
  case box | bot =>
    intros
    rename_i ih A αs τs h hα hτ
    simp only [Ty.ClosedIn] at h
    simp only [Ty.substDecl, Ty.ClosedIn]
    exact ih A αs τs h hα hτ
  case resBorrow =>
    intro α p β f ihp ihf A αs τs h hα hτ
    simp only [Ty.ClosedIn] at h
    simp only [Ty.substDecl, Ty.ClosedIn]
    exact ⟨TypeDecl.LC_substLftVar h.1 hα, ihp A αs τs h.2.1 hα hτ,
      TypeDecl.LC_substLftVar h.2.2.1 hα, ihf A αs τs h.2.2.2 hα hτ⟩
  case resLoan =>
    intro α p q β f ihp ihq ihf A αs τs h hα hτ
    simp only [Ty.ClosedIn] at h
    simp only [Ty.substDecl, Ty.ClosedIn]
    exact ⟨TypeDecl.LC_substLftVar h.1 hα, ihp A αs τs h.2.1 hα hτ,
      ihq A αs τs h.2.2.1 hα hτ, TypeDecl.LC_substLftVar h.2.2.2.1 hα,
      ihf A αs τs h.2.2.2.2 hα hτ⟩
  case adt =>
    intro T βs vs ih A αs τs h hα hτ
    simp only [Ty.ClosedIn] at h
    simp only [Ty.substDecl, Ty.ClosedIn, List.mem_map]
    refine ⟨?_, ih A αs τs h.2 hα hτ⟩
    rintro _ ⟨b, hb, rfl⟩
    exact TypeDecl.LC_substLftVar (h.1 b hb) hα
  case cons =>
    intro T n vs υs ih ihυ A αs τs h hα hτ
    simp only [Ty.ClosedIn] at h
    simp only [Ty.substDecl, Ty.ClosedIn]
    exact ⟨ih A αs τs h.1 hα hτ, ihυ A αs τs h.2 hα hτ⟩
  case fnPtr =>
    intro n C vs τ ihs ih A αs τs h hα hτ
    simp only [Ty.ClosedIn] at h
    have hα' : ∀ α ∈ αs.map (·.map (LftVar.shift 0)), LftVar.ClosedIn (n :: A) α := by
      simp only [List.mem_map]
      rintro _ ⟨a, ha, rfl⟩
      exact LftVar.LC_map_shift (c := 0) (m := n) (hα a ha)
    have hτ' : Tys.ClosedIn (n :: A) (τs.map (Ty.shiftLft 0)) := by
      rw [Tys.LC_iff] at hτ ⊢
      simp only [List.mem_map]
      rintro _ ⟨v, hv, rfl⟩
      exact Ty.LC_shiftLft v A 0 n (hτ v hv)
    simp only [Ty.substDecl, Ty.ClosedIn, TypeDecl.substConstraints, List.mem_map]
    refine ⟨?_, ihs (n :: A) _ _ h.2.1 hα' hτ', ih (n :: A) _ _ h.2.2 hα' hτ'⟩
    rintro _ ⟨γ, hγ, rfl⟩
    exact ⟨TypeDecl.LC_substLftVar (h.1 γ hγ).1 hα', TypeDecl.LC_substLftVar (h.1 γ hγ).2 hα'⟩
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ A αs τs h hα hτ
    simp only [Ty.ClosedIn] at h
    simp only [Ty.substDecl, Ty.ClosedIn]
    exact ⟨ih₀ A αs τs h.1 hα hτ, ih₁ A αs τs h.2 hα hτ⟩
  case variants =>
    intro T vs V ih ihV A αs τs h hα hτ
    simp only [Ty.ClosedIn] at h
    rw [Ty.substDecl_variants]
    simp only [Ty.ClosedIn]
    refine ⟨ih A αs τs h.1 hα hτ, Variants.closedIn_iff_tys.mpr fun υs hυs => ?_⟩
    obtain ⟨υs₀, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs
    exact ihV υs₀ h₀ A αs τs (Variants.closedIn_iff_tys.mp h.2 υs₀ h₀) hα hτ
  case nil => intros; trivial
  case cons =>
    intro v vs ih ihs A αs τs h hα hτ
    simp only [Tys.ClosedIn] at h
    simp only [List.map_cons, Tys.ClosedIn]
    exact ⟨ih A αs τs h.1 hα hτ, ihs A αs τs h.2 hα hτ⟩
  case nil => exact Variants.forall_nil
  case cons =>
    intro υs? V h₀ h
    exact Variants.forall_cons h₀ h
  case none => exact OptTys.forall_none
  case some =>
    intro υs h
    exact OptTys.forall_some h

/-- Well-formedness is preserved by instantiating a declaration's binders with
    arguments that are not bound lifetimes. -/
theorem Ty.WellFormed.substDecl {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option LftVar)} {τs : List Ty}
    (hαs : ∀ α ∈ αs, LftVar.ClosedIn [] α)
    (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ τ ∈ τs, τ.WellFormed D Δ) {τ : Ty}
    (h : τ.WellFormed D T_d.boundTyVarCtx) :
    (τ.substDecl T_d αs τs).WellFormed D Δ :=
  (Ty.WellFormed.substTy hD hlen hargs τ h).of_eraseFree hD
    (Ty.eraseFree_substDecl (fun v hv => (hargs v hv).closed) τ αs hαs)

/-- Well-formed layouts are preserved by instantiating a declaration's binders
    with arguments that are not bound lifetimes. -/
theorem Ty.WellFormedLayout.substDecl {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs : List (Option LftVar)} {τs : List Ty}
    (hαs : ∀ α ∈ αs, LftVar.ClosedIn [] α)
    (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ τ ∈ τs, τ.WellFormedLayout D Δ) {τ : Ty}
    (h : τ.WellFormedLayout D T_d.boundTyVarCtx) :
    (τ.substDecl T_d αs τs).WellFormedLayout D Δ :=
  (Ty.WellFormedLayout.substTy hD hlen hargs τ h).of_eraseFree hD
    (Ty.eraseFree_substDecl (fun v hv => (hargs v hv).closed _) τ αs hαs)

/-- `Ty.WellFormed.substDecl` for the recursive part of well-formedness, for a
    closed declared type and closed type arguments. -/
theorem Ty.WellFormedL.substDecl {D : DeclCtx} (hD : D.WellFormed)
    {T_d : TypeDecl} {Δ : TyVarCtx} (τ : Ty) (αs : List (Option Lifetime))
    (τs : List Ty) (hlen : T_d.typeVars.length = τs.length)
    (hargs : ∀ v ∈ τs, v.WellFormedL D Δ) (h : τ.WellFormedL D T_d.boundTyVarCtx)
    (hτs : ∀ v ∈ τs, v.Closed) (hc : τ.Closed := by lcv_close) :
    (τ.substDecl T_d (αs.map LftVar.ofOpt) τs).WellFormedL D Δ :=
  (Ty.WellFormedLayout.substDecl hD (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα) hlen
    (fun v hv => (hargs v hv).toLayout (hτs v hv)) (h.toLayout hc)).toL

/-- **The instantiated field types of a constructor are well formed.**

This is what lets a proof descend through `Subtype-Cons-Adt` and
`Subtype-Adt-Struct`, whose field premises compare a value against the *declared*
field types instantiated at the ADT's arguments. -/
theorem TypeDecl.fieldTypes_wellFormed {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      (T_d.fieldTypes n αs τs)[k].WellFormed D Δ := by
  obtain ⟨⟨T_d', hd', -, hlenτ⟩, hargs, -⟩ := Ty.WellFormed.adt_iff.mp hadt
  obtain rfl := hd.unique hd'
  exact TypeDecl.fieldTypes_wellFormed_of_args hD hd hlenτ hargs

/-- `TypeDecl.fieldTypes_wellFormed` for well-formed layouts. -/
theorem TypeDecl.fieldTypes_wellFormedLayout {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormedLayout D Δ) :
    ∀ k (hk : k < (T_d.fieldTypes n αs τs).length),
      (T_d.fieldTypes n αs τs)[k].WellFormedLayout D Δ := by
  obtain ⟨⟨T_d', hd', -, hlenτ⟩, hargs, -⟩ := Ty.WellFormedLayout.adt_iff.mp hadt
  obtain rfl := hd.unique hd'
  exact TypeDecl.fieldTypes_wellFormedLayout_of_args hD hd hlenτ hargs

/-- The instantiated field types of a constructor at closed type arguments are
    closed. -/
theorem TypeDecl.fieldTypes_closed {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} {n : Nat} (hd : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)}
    {τs : List Ty} (hτs : ∀ τ ∈ τs, τ.Closed) :
    ∀ τ ∈ T_d.fieldTypes n αs τs, τ.Closed := by
  intro τ hτ
  simp only [TypeDecl.fieldTypes_eq_substDecl, List.mem_map] at hτ
  obtain ⟨f, hf, rfl⟩ := hτ
  exact Ty.LC_substDecl f [] _ τs (hD.ctor_wellFormed hd n hf).closed
    (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα) (Tys.LC_iff.mpr hτs)

/-- `TypeDecl.fieldTypes_closed`, for one field; used by `lcv_close`. -/
theorem TypeDecl.fieldTypes_getElem_closed {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} {n : Nat} (hd : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)}
    {τs : List Ty} (hτs : Tys.ClosedIn [] τs) (k : Nat)
    (hk : k < (T_d.fieldTypes n αs τs).length) :
    (T_d.fieldTypes n αs τs)[k].ClosedIn [] :=
  TypeDecl.fieldTypes_closed hD hd (Tys.LC_iff.mp hτs) _ (List.getElem_mem hk)

/-- A declared field instantiated at closed type arguments is closed. -/
theorem TypeDecl.subst_field_closed {D : DeclCtx} (hD : D.WellFormed) {T : String}
    {T_d : TypeDecl} {n : Nat} (hd : D.HasTypeDecl T T_d) {αs : List (Option Lifetime)}
    {τs : List Ty} (hτs : ∀ τ ∈ τs, τ.Closed) {k : Nat}
    (hk : k < (T_d.ctor n).fields.length) :
    (Ty.subst (T_d.substParams αs τs) (T_d.ctor n).fields[k]).Closed := by
  have hk₂ : k < (T_d.fieldTypes n αs τs).length := by
    simpa [TypeDecl.fieldTypes, Constructor.types] using hk
  have h := TypeDecl.fieldTypes_closed hD hd (n := n) (αs := αs) hτs _ (List.getElem_mem hk₂)
  simpa [TypeDecl.fieldTypes, Constructor.types] using h

/-- Instantiating a closed value at free lifetime arguments and closed type
    arguments yields a closed value; used by `lcv_close`. -/
theorem Ty.Closed.substDecl_ofOpt {T_d : TypeDecl} {τ : Ty}
    {αs : List (Option Lifetime)} {τs : List Ty}
    (hτ : τ.Closed) (hτs : Tys.ClosedIn [] τs) :
    (τ.substDecl T_d (αs.map LftVar.ofOpt) τs).Closed :=
  Ty.LC_substDecl τ [] _ τs hτ (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα) hτs

/-- The side conditions under which two instantiations of a *declared* type are
    both well formed, bundled so that they can be threaded through an induction
    without multiplying the antecedents. -/
structure SubstWfOk (D : DeclCtx) (T_d : TypeDecl) (Δ : TyVarCtx)
    (τs τs' : List Ty) : Prop where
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
  shape : τs.map Ty.shape = τs'.map Ty.shape
  /-- both argument lists are closed: compatibility only relates free lifetimes -/
  closed : ∀ v ∈ τs, v.Closed
  /-- … -/
  closed' : ∀ v ∈ τs', v.Closed

/-- The first argument list of a `SubstWfOk` is closed; used by `lcv_close`. -/
theorem SubstWfOk.closedArgs {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {τs τs' : List Ty} (h : SubstWfOk D T_d Δ τs τs') : Tys.ClosedIn [] τs :=
  Tys.LC_iff.mpr h.closed

/-- The second argument list of a `SubstWfOk` is closed; used by `lcv_close`. -/
theorem SubstWfOk.closedArgs' {D : DeclCtx} {T_d : TypeDecl} {Δ : TyVarCtx}
    {τs τs' : List Ty} (h : SubstWfOk D T_d Δ τs τs') : Tys.ClosedIn [] τs' :=
  Tys.LC_iff.mpr h.closed'

/-- **Two instantiations of the same declared type are compatible** as soon as
the type arguments have the same shapes.

This is the `Compat` companion of `Ty.shape_substDecl`: shapes alone do not
give compatibility (`Compat.ofShape` needs well-formedness), but both
instantiations of a *declared* type are well formed by
`Ty.WellFormed.substDecl`, which supplies exactly the missing premises. -/
theorem Ty.compat_substDecl {D : DeclCtx}
    {T_d : TypeDecl} {Δ : TyVarCtx}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hok : SubstWfOk D T_d Δ τs τs')
    {τ : Ty} (hwf : τ.WellFormedLayout D T_d.boundTyVarCtx) :
    Compat D (τ.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (τ.substDecl T_d (αs'.map LftVar.ofOpt) τs') := by
  have h₀ := Ty.WellFormedLayout.substDecl hok.decls
    (αs := αs.map LftVar.ofOpt) (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα)
    hok.len (fun v hv => (hok.args v hv).toLayout (hok.closed v hv)) hwf
  have h₁ := Ty.WellFormedLayout.substDecl hok.decls
    (αs := αs'.map LftVar.ofOpt) (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα)
    hok.len' (fun v hv => (hok.args' v hv).toLayout (hok.closed' v hv)) hwf
  exact Compat.ofShapeRec h₀.toL h₁.toL (h₀.closed _) (h₁.closed _)
    (Ty.shape_substDecl hok.shape τ)


/-- `Compat.substDecl` at the first instantiation of a `SubstWfOk`. -/
theorem SubstWfOk.compatSub₀ {D : DeclCtx} {T_d : TypeDecl} {Δ Δ₁ : TyVarCtx}
    {τs τs' : List Ty} (hok : SubstWfOk D T_d Δ τs τs') {αs : List (Option Lifetime)}
    {g g' : Ty} (h : Compat D g g') (hg : g.WellFormed D Δ₁) (hg' : g'.WellFormed D Δ₁) :
    Compat D (g.substDecl T_d (αs.map LftVar.ofOpt) τs) (g'.substDecl T_d (αs.map LftVar.ofOpt) τs) :=
  Compat.substDeclL hok.decls (le_of_eq hok.len)
    (fun v hv => (hok.args v hv).toLayout (hok.closed v hv)) h hg.toLayout hg'.toLayout

/-- `Compat.substDecl` at the second instantiation of a `SubstWfOk`. -/
theorem SubstWfOk.compatSub₁ {D : DeclCtx} {T_d : TypeDecl} {Δ Δ₁ : TyVarCtx}
    {τs τs' : List Ty} (hok : SubstWfOk D T_d Δ τs τs') {αs : List (Option Lifetime)}
    {g g' : Ty} (h : Compat D g g') (hg : g.WellFormed D Δ₁) (hg' : g'.WellFormed D Δ₁) :
    Compat D (g.substDecl T_d (αs.map LftVar.ofOpt) τs') (g'.substDecl T_d (αs.map LftVar.ofOpt) τs') :=
  Compat.substDeclL hok.decls (le_of_eq hok.len')
    (fun v hv => (hok.args' v hv).toLayout (hok.closed' v hv)) h hg.toLayout hg'.toLayout

/-- **The instantiated field types of a constructor are compatible across two
    instantiations of the same declared type.**  This is `Ty.compat_substDecl`
    read at the declared field types. -/
theorem TypeDecl.fieldTypes_compat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ)
    (hadt' : (Ty.adt T (αs'.map LftVar.ofOpt) τs').WellFormed D Δ)
    (hshape : τs.map Ty.shape = τs'.map Ty.shape)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (hk' : k < (T_d.fieldTypes n αs' τs').length) :
    Compat D (T_d.fieldTypes n αs τs)[k]
      (T_d.fieldTypes n αs' τs')[k] := by
  obtain ⟨⟨T_d₀, hd₀, -, hlenτ⟩, hargs, -⟩ := Ty.WellFormed.adt_iff.mp hadt
  obtain ⟨⟨T_d₁, hd₁, -, hlenτ'⟩, hargs', -⟩ := Ty.WellFormed.adt_iff.mp hadt'
  have heq₀ := hd.unique hd₀
  have heq₁ := hd.unique hd₁
  subst T_d₀
  subst T_d₁
  have hk₀ : k < (T_d.ctor n).types.length := by
    simpa [TypeDecl.fieldTypes_eq_substDecl] using hk
  have hmemC : T_d.ctor n ∈ T_d.constructors := by
    simp only [TypeDecl.ctor] at hk₀ ⊢
    cases hn : T_d.constructors[n]? with
    | none => rw [hn] at hk₀; simp at hk₀
    | some C => simpa using List.mem_of_getElem? hn
  have hfield := hD.ctor_wellFormedLayout hd n (List.getElem_mem hk₀)
  simp only [TypeDecl.fieldTypes_eq_substDecl, List.getElem_map]
  exact Ty.compat_substDecl
    ⟨hD, hlenτ, hlenτ', fun v hv => (hargs v hv).toL,
      fun v hv => (hargs' v hv).toL, hshape, fun v hv => (hargs v hv).closed,
      fun v hv => (hargs' v hv).closed⟩ hfield

private theorem TypeDecl.ctor_mem_of_lt {T_d : TypeDecl} {n k : Nat}
    (hk : k < (T_d.ctor n).types.length) : T_d.ctor n ∈ T_d.constructors := by
  simp only [TypeDecl.ctor] at hk ⊢
  cases hn : T_d.constructors[n]? with
  | none => rw [hn] at hk; simp at hk
  | some C => simpa using List.mem_of_getElem? hn

/-- `TypeDecl.fieldTypes_wellFormed` for the lifetime-independent part of
    well-formedness. -/
theorem TypeDecl.fieldTypes_wellFormedL {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {T : String} {T_d : TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (hc : Tys.ClosedIn [] τs := by lcv_close) :
      (T_d.fieldTypes n αs τs)[k].WellFormedL D Δ := by
  obtain ⟨⟨T_d', hd', -, hlenτ⟩, hargs⟩ := Ty.WellFormedL.adt_iff.mp hadt
  obtain rfl := hd.unique hd'
  have hcl := Tys.LC_iff.mp hc
  exact (TypeDecl.fieldTypes_wellFormedLayout_of_args hD hd (by simpa using hlenτ)
    (fun v hv => (hargs v hv).toLayout (hcl v hv)) k hk).toL

/-- `TypeDecl.fieldTypes_compat` for the lifetime-independent part of
    well-formedness. -/
theorem TypeDecl.fieldTypes_compatRec {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hd : D.HasTypeDecl T T_d)
    (hadt : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hadt' : (Ty.adt T (αs'.map LftVar.ofOpt) τs').WellFormedL D Δ)
    (hshape : τs.map Ty.shape = τs'.map Ty.shape)
    (hc : ∀ τ ∈ τs, τ.Closed) (hc' : ∀ τ ∈ τs', τ.Closed)
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (hk' : k < (T_d.fieldTypes n αs' τs').length) :
    Compat D (T_d.fieldTypes n αs τs)[k]
      (T_d.fieldTypes n αs' τs')[k] := by
  have hk₀ : k < (T_d.ctor n).types.length := by
    simpa [TypeDecl.fieldTypes_eq_substDecl] using hk
  have hcf := TypeDecl.fieldTypes_closed hD hd (n := n) (αs := αs) hc _ (List.getElem_mem hk)
  have hcf' := TypeDecl.fieldTypes_closed hD hd (n := n) (αs := αs') hc' _ (List.getElem_mem hk')
  simp only [TypeDecl.fieldTypes_eq_substDecl, List.getElem_map] at hcf hcf' ⊢
  exact Compat.ofShapeRec
    (by simpa only [TypeDecl.fieldTypes_eq_substDecl, List.getElem_map] using
      TypeDecl.fieldTypes_wellFormedL (n := n) hD hd hadt k hk (Tys.LC_iff.mpr hc))
    (by simpa only [TypeDecl.fieldTypes_eq_substDecl, List.getElem_map] using
      TypeDecl.fieldTypes_wellFormedL (n := n) hD hd hadt' k hk' (Tys.LC_iff.mpr hc'))
    hcf hcf' (Ty.shape_substDecl hshape _)

/-- Between closed values satisfying the recursive part of well-formedness,
    compatibility is equality of shapes. -/
theorem Compat.iff_shape {D : DeclCtx} {Δ : TyVarCtx} {v w : Ty}
    (hv : v.WellFormedL D Δ) (hw : w.WellFormedL D Δ) (hcv : v.Closed) (hcw : w.Closed) :
    Compat D v w ↔ v.shape = w.shape :=
  ⟨Compat.toShape, Compat.ofShapeRec hv hw hcv hcw⟩

/-- The field condition of a constructor application only depends on the shapes
    of its arguments and fields, for closed arguments and fields. -/
theorem consFields_of_shape {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat} (hd : D.HasTypeDecl T T_d)
    {τs τs' υs υs' : List Ty}
    (hτ : τs.map Ty.shape = τs'.map Ty.shape)
    (hυ : υs.map Ty.shape = υs'.map Ty.shape)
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
  have hflen : ∀ ts ts' : List Ty,
      (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) ts).length =
        (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) ts').length := by
    intro ts ts'
    simp only [TypeDecl.fieldTypes_eq_substDecl, List.length_map]
  refine ⟨(hflen τs' τs).trans (h.1.trans hυlen), fun k hk hk' => ?_⟩
  have hadt : (Ty.adt T ((List.replicate T_d.lifetimes.length none).map LftVar.ofOpt)
      τs').WellFormedL D Δ :=
    Ty.WellFormedL.adt_iff.mpr ⟨⟨T_d, hd, by simp, hlen'⟩, hτw'⟩
  refine Compat.ofShapeRec (TypeDecl.fieldTypes_wellFormedL hD hd hadt k hk (Tys.LC_iff.mpr hτc'))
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
  simp only [TypeDecl.fieldTypes_eq_substDecl, List.getElem_map]
  exact Ty.shape_substDecl hτ.symm _

/-! ### Lifetime-insensitivity of `Ty.WellFormedL`, for closed values

Among *closed* values `Ty.WellFormedL` is `Ty.WellFormed`, which only
depends on the lifetime erasure (`Ty.WellFormed.of_eraseFree`). It is
therefore invariant under any map of the free lifetimes
(`Ty.WellFormedL.mapOptLifetimes_iff`) and under the choice of the lifetimes
used to open a binder (`Ty.WellFormedL.openLft_congr`); in particular the
existential choice of lifetimes in its function-pointer case can be replaced by
any other choice (`Ty.WellFormedL.fnPtr_iff_at`). None of this holds for
values with dangling bound lifetimes: compatibility only relates free lifetimes
(`Compat-Refl` aside), so whether two components with a dangling bound lifetime
are compatible may depend on a coincidence of free lifetimes, e.g.
`&⟨1,0⟩ mut (&⟨0,0⟩ u32 | …)` and `&⟨1,0⟩ mut (&ℓ u32 | …)` after opening the
binder `0` with `ℓ`. -/

/-- Erasing the lifetimes keeps the closedness. -/
theorem Ty.closedIn_eraseFree_iff (τ : Ty) :
    ∀ A : List Nat, τ.eraseFree.ClosedIn A ↔ τ.ClosedIn A := by
  have hl : ∀ (A : List Nat) (x : Option LftVar),
      LftVar.ClosedIn A (LftVar.mapFree (fun _ => none) x) ↔ LftVar.ClosedIn A x := by
    intro A x
    rcases x with _ | ⟨α⟩ | b
    · simp [LftVar.mapFree, LftVar.ofOpt, LftVar.ClosedIn]
    · simp [LftVar.mapFree, LftVar.ofOpt, LftVar.ClosedIn]
    · rfl
  have hlist : ∀ (τs : List Ty), (∀ τ ∈ τs, ∀ A, τ.eraseFree.ClosedIn A ↔ τ.ClosedIn A) →
      ∀ A, Tys.ClosedIn A (τs.map Ty.eraseFree) ↔ Tys.ClosedIn A τs := by
    intro τs ih A
    rw [Tys.LC_iff, Tys.LC_iff]
    simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact forall₂_congr (fun τ hτ => ih τ hτ A)
  induction τ using Ty.induct with
  | lit l => intro A; simp [Ty.eraseFree, Ty.mapOptLifetimes, Ty.ClosedIn]
  | var a => intro A; simp [Ty.eraseFree, Ty.mapOptLifetimes, Ty.ClosedIn]
  | symbolic s l => intro A; simp [Ty.eraseFree, Ty.mapOptLifetimes, Ty.ClosedIn]
  | tuple vs ih =>
      intro A
      simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.ClosedIn]
      exact hlist vs ih A
  | mutBorrow α p c ihp ihc =>
      intro A
      simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.ClosedIn] at ihp ihc ⊢
      rw [hl, ihp, ihc]
  | shrBorrow α τ ih =>
      intro A
      simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.ClosedIn] at ih ⊢
      rw [hl, ih]
  | mutLoan α τ ih =>
      intro A
      simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.ClosedIn] at ih ⊢
      rw [hl, ih]
  | shrLoan α τ ih =>
      intro A
      simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.ClosedIn] at ih ⊢
      rw [hl, ih]
  | resLoan α p c β f ihp ihc ihf =>
      intro A
      simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.ClosedIn] at ihp ihc ihf ⊢
      rw [hl, hl, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      intro A
      simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.ClosedIn] at ihp ihf ⊢
      rw [hl, hl, ihp, ihf]
  | box τ ih =>
      intro A
      simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.ClosedIn] at ih ⊢
      exact ih A
  | bot τ ih =>
      intro A
      simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.ClosedIn] at ih ⊢
      exact ih A
  | adt T αs vs ih =>
      intro A
      simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.ClosedIn]
      refine and_congr ?_ (hlist vs ih A)
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact forall₂_congr (fun x _ => hl A x)
  | cons T n vs us ihv ihu =>
      intro A
      simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.ClosedIn]
      exact and_congr (hlist vs ihv A) (hlist us ihu A)
  | fnPtr n C vs τ ihs ih =>
      intro A
      simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.ClosedIn,
        LftVarConstraint.mapFree] at ih ⊢
      refine and_congr ?_ (and_congr (hlist vs ihs (n :: A)) (ih (n :: A)))
      simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
      exact forall₂_congr (fun c _ => and_congr (hl _ _) (hl _ _))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro A
      simp only [Ty.eraseFree, Ty.mapOptLifetimes, Ty.ClosedIn] at ih₀ ih₁ ⊢
      rw [ih₀, ih₁]
  | variants T vs V ihv ihV =>
      intro A
      simp only [Ty.eraseFree, Ty.mapOptLifetimes_variants, Ty.ClosedIn]
      refine and_congr (hlist vs ihv A) ?_
      rw [Variants.closedIn_iff_tys, Variants.closedIn_iff_tys]
      constructor
      · intro h υs hυs
        exact (hlist υs (ihV υs hυs) A).mp
          (h _ (Variants.some_mem_map_optMap.mpr ⟨υs, hυs, rfl⟩))
      · intro h υs hυs
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.some_mem_map_optMap.mp hυs
        exact (hlist υs₀ (ihV υs₀ h₀) A).mpr (h υs₀ h₀)

/-- Values with the same erasure are closed together. -/
theorem Ty.closed_of_eraseFree_eq {τ τ' : Ty} (h : τ'.eraseFree = τ.eraseFree)
    (hc : τ.Closed) : τ'.Closed := by
  unfold Ty.Closed at hc ⊢
  rw [← Ty.closedIn_eraseFree_iff, h, Ty.closedIn_eraseFree_iff]
  exact hc

/-- Mapping the free lifetimes does not change the erasure. -/
theorem Ty.eraseFree_mapOptLifetimes (g : Option Lifetime → Option Lifetime) (τ : Ty) :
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
  induction τ using Ty.induct with
  | lit l => simp only [Ty.eraseFree, Ty.mapOptLifetimes]
  | var a => simp only [Ty.eraseFree, Ty.mapOptLifetimes]
  | symbolic s l => simp only [Ty.eraseFree, Ty.mapOptLifetimes]
  | tuple vs ih =>
      simp only [Ty.eraseFree, Ty.mapOptLifetimes, List.map_map, Function.comp_def]
      exact congrArg Ty.tuple (List.map_congr_left ih)
  | mutBorrow α p c ihp ihc =>
      simp only [Ty.eraseFree, Ty.mapOptLifetimes] at ihp ihc ⊢
      rw [hl, ihp, ihc]
  | shrBorrow α τ ih =>
      simp only [Ty.eraseFree, Ty.mapOptLifetimes] at ih ⊢
      rw [hl, ih]
  | mutLoan α τ ih =>
      simp only [Ty.eraseFree, Ty.mapOptLifetimes] at ih ⊢
      rw [hl, ih]
  | shrLoan α τ ih =>
      simp only [Ty.eraseFree, Ty.mapOptLifetimes] at ih ⊢
      rw [hl, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Ty.eraseFree, Ty.mapOptLifetimes] at ihp ihc ihf ⊢
      rw [hl, hl, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf =>
      simp only [Ty.eraseFree, Ty.mapOptLifetimes] at ihp ihf ⊢
      rw [hl, hl, ihp, ihf]
  | box τ ih =>
      simp only [Ty.eraseFree, Ty.mapOptLifetimes] at ih ⊢
      rw [ih]
  | bot τ ih =>
      simp only [Ty.eraseFree, Ty.mapOptLifetimes] at ih ⊢
      rw [ih]
  | adt T αs vs ih =>
      simp only [Ty.eraseFree, Ty.mapOptLifetimes, List.map_map, Function.comp_def, hl]
      exact congrArg _ (List.map_congr_left ih)
  | cons T n vs us ihv ihu =>
      simp only [Ty.eraseFree, Ty.mapOptLifetimes, List.map_map, Function.comp_def]
      rw [List.map_congr_left ihv, List.map_congr_left ihu]
  | fnPtr n C vs τ ihs ih =>
      simp only [Ty.eraseFree, Ty.mapOptLifetimes, List.map_map, Function.comp_def,
        LftVarConstraint.mapFree, hl] at ih ⊢
      rw [List.map_congr_left ihs, ih]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Ty.eraseFree, Ty.mapOptLifetimes] at ih₀ ih₁ ⊢
      rw [ih₀, ih₁]
  | variants T vs V ihv ihV =>
      simp only [Ty.eraseFree]
      rw [Ty.mapOptLifetimes_variants, Ty.mapOptLifetimes_variants, Ty.mapOptLifetimes_variants,
        List.map_map, Variants.map_optMap_map]
      congr 1
      · exact List.map_congr_left ihv
      · exact Variants.map_optMap_congr fun υs hυs => List.map_congr_left (ihV υs hυs)

/-- Two openings of the same binder at lists of the same length have the same
    erasure. -/
theorem Ty.eraseFree_openLft_congr (τ : Ty) (k : Nat) {a a' : List (Option Lifetime)}
    (hlen : a.length = a'.length) :
    (τ.open a' k).eraseFree = (τ.open a k).eraseFree := by
  simp only [Ty.eraseFree, Ty.mapOptLifetimes_openLft]
  congr 1
  apply List.ext_getElem (by simp [hlen])
  intro i _ _
  simp

/-- **`WellFormedL` does not depend on the lifetimes used to open a binder**, for
    a closed opening. -/
theorem Ty.WellFormedL.openLft_congr {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (τ : Ty) {k : Nat} {a a' : List (Option Lifetime)} (hlen : a.length = a'.length)
    (hc : (τ.open a k).Closed) :
    (τ.open a k).WellFormedL D Δ ↔ (τ.open a' k).WellFormedL D Δ := by
  have he := Ty.eraseFree_openLft_congr τ k hlen
  have hc' := Ty.closed_of_eraseFree_eq he hc
  exact ⟨fun h => ((h.toLayout hc).of_eraseFree hD he).toL,
    fun h => ((h.toLayout hc').of_eraseFree hD he.symm).toL⟩

/-- **`WellFormedL` does not depend on the free lifetimes**, for a closed value. -/
theorem Ty.WellFormedL.mapOptLifetimes_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (τ : Ty) (g : Option Lifetime → Option Lifetime) (hc : τ.Closed) :
    (τ.mapOptLifetimes g).WellFormedL D Δ ↔ τ.WellFormedL D Δ := by
  have he := Ty.eraseFree_mapOptLifetimes g τ
  have hc' := Ty.closed_of_eraseFree_eq he hc
  exact ⟨fun h => ((h.toLayout hc').of_eraseFree hD he.symm).toL,
    fun h => ((h.toLayout hc).of_eraseFree hD he).toL⟩

/-- The closedness of opened constraints does not depend on the opening
    lifetimes. -/
theorem LftVarConstraint.closed_openLft_congr {k : Nat} {a a' : List (Option Lifetime)}
    (hlen : a.length = a'.length) (C : List LftVarConstraint) :
    LftVarConstraint.Closed (LftVarConstraint.open a k C) ↔
      LftVarConstraint.Closed (LftVarConstraint.open a' k C) := by
  have h := LftVarConstraint.closed_map_congr
    (f := fun x => x.bind (LftVar.open a k))
    (f' := fun x => x.bind (LftVar.open a' k)) (LftVar.isBnd_openLft_congr hlen) C
  simpa only [LftVarConstraint.open] using h

/-- The function-pointer case of `WellFormedL` holds at every choice of opening
    lifetimes as soon as it holds at one, for a closed function pointer. -/
theorem Ty.WellFormedL.fnPtr_open {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty}
    (h : (Ty.fnPtr n C τs τ).WellFormedL D Δ) (hc : (Ty.fnPtr n C τs τ).Closed)
    (γs : List (Option Lifetime)) (hγ : γs.length = n) :
    LftVarConstraint.Closed (LftVarConstraint.open γs 0 C) ∧
      (∀ τ' ∈ τs, (τ'.open γs).WellFormedL D Δ) ∧ (τ.open γs).WellFormedL D Δ := by
  obtain ⟨βs, hlen, hC, hτs, hτ⟩ := Ty.WellFormedL.fnPtr_iff.mp h
  have hl : (βs.map some).length = γs.length := by simp [hlen, hγ]
  have hl' : (βs.map some).length = n := by simp [hlen]
  simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc
  exact ⟨(LftVarConstraint.closed_openLft_congr hl C).mp hC,
    fun τ' hτ' => (Ty.WellFormedL.openLft_congr hD τ' hl
      (Ty.LC_openLft hl' τ' [] (hc.2.1 τ' hτ'))).mp (hτs τ' hτ'),
    (Ty.WellFormedL.openLft_congr hD τ hl (Ty.LC_openLft hl' τ [] hc.2.2)).mp hτ⟩

/-- `Ty.WellFormedL.fnPtr_iff` at an arbitrary choice of opening lifetimes,
    for a closed function pointer. -/
theorem Ty.WellFormedL.fnPtr_iff_at {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {n : Nat} {C : List LftVarConstraint} {τs : List Ty} {τ : Ty}
    (βs : List Lifetime) (hβ : βs.length = n) (hc : (Ty.fnPtr n C τs τ).Closed) :
    (Ty.fnPtr n C τs τ).WellFormedL D Δ ↔
      LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C) ∧
        (∀ τ' ∈ τs, (τ'.open (βs.map some)).WellFormedL D Δ) ∧
        (τ.open (βs.map some)).WellFormedL D Δ :=
  ⟨fun h => h.fnPtr_open hD hc _ (by simp [hβ]),
    fun h => Ty.WellFormedL.fnPtr_iff.mpr ⟨βs, hβ, h⟩⟩


/-! ### Subtyping preserves the ADT arity invariant

With `Compat-Cons` gone, every rule that relates two constructor applications
relates their type-argument lists pointwise (directly, or through the field
types the declaration prescribes), so the arity invariant travels along a
derivation with no well-formedness premise at all. As for `Compat` the
statement has to be an equivalence, because `Subtype-Adt` compares its type
arguments at a *variance*. -/


/-- The forgettability motive of `subtypeBlock_arityOk_iff`: the current and
    promised types of every mutable borrow reachable through loans and
    conditionals have equivalent arity invariants. It is hereditary through
    loans so that it travels backwards along regular subtyping (the premise of
    Forgettable-Subtype). -/
private def arityForgetMotive (D : DeclCtx) : Ty → Prop
  | .mutBorrow _ τ_p τ_c => τ_c.ArityOk D ↔ τ_p.ArityOk D
  | .resBorrow _ τ_p _ τ_f => τ_p.ArityOk D ↔ τ_f.ArityOk D
  | .mutLoan _ τ => arityForgetMotive D τ
  | .shrLoan _ τ => arityForgetMotive D τ
  | .resLoan _ τ_p τ_c _ τ_f => (τ_c.ArityOk D ↔ τ_p.ArityOk D) ∧ arityForgetMotive D τ_f
  | .ifThenElse _ τ₀ τ₁ => arityForgetMotive D τ₀ ∧ arityForgetMotive D τ₁
  | _ => True

/-- In a singleton set of variants (only the variant `n` is present), every
    present variant is the variant `n`. -/
theorem Variants.eq_of_lookup_singleton {V : List (Option (List Ty))} {n n' : Nat}
    {υs υs' : List Ty} (hn : Variants.lookup V n = some υs)
    (hnone : ∀ n', n' ≠ n → Variants.lookup V n' = none)
    (h : Variants.lookup V n' = some υs') : n' = n ∧ υs' = υs := by
  by_cases hnn : n' = n
  · subst hnn
    rw [hn] at h
    cases h
    exact ⟨rfl, rfl⟩
  · rw [hnone n' hnn] at h
    cases h

/-- A property of all the present variants of a singleton set of variants is a
    property of its only variant. -/
theorem Variants.forall_singleton_iff {V : List (Option (List Ty))} {n : Nat}
    {υs : List Ty} (hn : Variants.lookup V n = some υs)
    (hnone : ∀ n', n' ≠ n → Variants.lookup V n' = none) (P : List Ty → Prop) :
    (∀ υs', some υs' ∈ V → P υs') ↔ P υs := by
  constructor
  · intro h
    exact h υs (Variants.lookup_mem hn)
  · intro h υs' hυs'
    obtain ⟨n', hn'⟩ := Variants.exists_lookup_of_mem hυs'
    obtain ⟨-, rfl⟩ := Variants.eq_of_lookup_singleton hn hnone hn'
    exact h

/-- Proven together: the two judgements are mutually defined. The second
    component of the subtyping motive transports `arityForgetMotive` backwards
    along regular subtyping. -/
private theorem subtypeBlock_arityOk_iffAux {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
      (h : SubtypeM D Δ Γ Α m v₀ v₁),
      (fun _ _ m v₀ v₁ _ => (v₀.ArityOk D ↔ v₁.ArityOk D) ∧
        (m = .regular → arityForgetMotive D v₁ → arityForgetMotive D v₀)) Γ Α m v₀ v₁ h := by
  refine @SubtypeM.recAll D Δ
      (fun _ _ m v₀ v₁ _ => (v₀.ArityOk D ↔ v₁.ArityOk D) ∧
        (m = .regular → arityForgetMotive D v₁ → arityForgetMotive D v₀))
      (fun _ _ _ τ τ' _ => τ.ArityOk D ↔ τ'.ArityOk D)
      (fun _ _ _ v _ => arityForgetMotive D v)
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants
      ?consVariants ?variantsCons ?variantsAdt ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse ?fVariants
  case literalValue =>
      intros; subst_vars
      exact ⟨by simp [Literal.Val.toType, Ty.ArityOk], fun _ _ => trivial⟩
  case symbolicElim => intros; subst_vars; exact ⟨Iff.rfl, fun _ _ => trivial⟩
  case symbolicSubtype => intros; subst_vars; exact ⟨Iff.rfl, fun _ _ => trivial⟩
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      subst he₀; subst he₁
      exact ⟨and_congr ih₀.1 ih₁.1, fun hm hM => ⟨ih₀.2 hm hM.1, ih₁.2 hm hM.2⟩⟩
  case fSymbolic => intros; subst_vars; trivial
  case fIfThenElse =>
      intros; rename_i hv _ _ ih₀ ih₁
      subst hv
      exact ⟨ih₀, ih₁⟩
  case refl =>
      intro _ _ _ _ _ he₀; subst he₀; exact ⟨Iff.rfl, fun _ hM => hM⟩
  case resLoan =>
      intros; rename_i he₀ he₁ _ _ _ _ _ ihp ihc ihf
      subst he₀; subst he₁
      exact ⟨and_congr ihp.1.symm (and_congr ihc.1 ihf.1),
        fun hm hM => ⟨ihc.1.trans (hM.1.trans ihp.1), ihf.2 hm hM.2⟩⟩
  case resBorrow =>
      intros; rename_i he₀ he₁ _ _ _ _ ihp ihf
      subst he₀; subst he₁
      exact ⟨and_congr ihp.1 ihf.1.symm, fun _ hM => ihp.1.trans (hM.trans ihf.1)⟩
  case resLoanActivate =>
      intros; rename_i he₀ he₁ _ hd hcf hf ih
      subst he₀; subst he₁
      refine ⟨⟨fun hw => hw.2.2, fun hw => ?_⟩, fun _ hM => ⟨ih, hM⟩⟩
      have hc := (Compat.arityOk_iff hD hcf).mpr hw
      exact ⟨ih.mp hc, hc, hw⟩
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ _ _
      subst he₀; subst he₁
      exact ⟨and_comm, fun _ hM => hM⟩
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ _ _ hpc hcf
      subst he₀; subst he₁
      have hp := Compat.arityOk_iff hD hpc
      have hc := Compat.arityOk_iff hD hcf
      exact ⟨⟨fun hf => ⟨hp.mpr (hc.mpr hf), hc.mpr hf, hf⟩, fun hr => hr.2.2⟩,
        fun _ hM => hM.2⟩
  case resBorrowRight =>
      intros; rename_i he₀ he₁
      subst he₀; subst he₁
      exact ⟨and_comm, fun _ hM => hM⟩
  case fResLoan =>
      intros; rename_i hv _ _ ihc ihf
      subst hv
      exact ⟨ihc, ihf⟩
  case fResBorrow =>
      intros; rename_i hv _ ih
      subst hv
      exact ih
  case transRule =>
      intro _ _ _ _ _ _ _ _ ih₀ ih₁
      exact ⟨ih₀.1.trans ih₁.1, fun hm hM => ih₀.2 hm (ih₁.2 hm hM)⟩
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ ihp ihc
      subst he0; subst he1
      simp only [Ty.ArityOk]
      exact ⟨and_congr ihp.1.symm ihc.1, fun _ hM => ihc.1.trans (hM.trans ihp.1)⟩
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Ty.ArityOk] using ih.1, fun _ _ => trivial⟩
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Ty.ArityOk] using ih.1, ih.2⟩
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Ty.ArityOk] using ih.1, ih.2⟩
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Ty.ArityOk] using ih.1, ih.2⟩
  case box =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Ty.ArityOk] using ih.1, fun _ _ => trivial⟩
  case tuple =>
      intro _ _ _ _ _ τs τs' he0 he1 hlen _ ih
      subst he0; subst he1
      simp only [Ty.ArityOk]
      refine ⟨⟨fun hw => ?_, fun hw => ?_⟩, fun _ _ => trivial⟩
      · refine Tys.ArityOk.of_forall (fun w hw' => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).1.mp (hw.get i (by omega))
      · refine Tys.ArityOk.of_forall (fun w hw' => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).1.mpr (hw.get i (by omega))
  case bot =>
      intro _ _ _ _ _ _ _ he0 he1 _ hc _ ihf
      subst he0; subst he1
      exact ⟨by simpa only [Ty.ArityOk] using (Compat.arityOk_iff hD hc).symm,
        fun _ _ => ihf⟩
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Ty.ArityOk] using ih.1, ih.2⟩
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Ty.ArityOk] using ih.1, ih.2⟩
  case mutLoanRightForget =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ ih ihf
      subst he0; subst he1
      exact ⟨by simpa only [Ty.ArityOk] using ih.1, fun _ _ => ihf⟩
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Ty.ArityOk] using ih.1, ih.2⟩
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      exact ⟨by simpa only [Ty.ArityOk] using ih.1, ih.2⟩
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ _ hc ihf
      subst he0; subst he1
      exact ⟨Compat.arityOk_iff hD hc, fun _ _ => ihf⟩
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ hc ihf
      subst he0; subst he1
      exact ⟨Compat.arityOk_iff hD hc, fun _ _ => ihf⟩
  case adt =>
      intros
      rename_i he0 he1 hd _ _ hlenτ _ ih
      subst he0; subst he1
      simp only [Ty.ArityOk]
      refine ⟨⟨?_, ?_⟩, fun _ _ => trivial⟩
      · rintro ⟨T_d, hd', harity, hargs⟩
        have heq := hd.unique hd'
        subst T_d
        refine ⟨_, hd, by omega, Tys.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j (by omega)).mp (hargs.get j (by omega))
      · rintro ⟨T_d, hd', harity, hargs⟩
        have heq := hd.unique hd'
        subst T_d
        refine ⟨_, hd, by omega, Tys.ArityOk.of_forall (fun w hw' => ?_)⟩
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih j hj).mpr (hargs.get j (by omega))
  case cons =>
      intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihf
      subst he0; subst he1
      have hargsIff := Tys.ArityOk.congr hlenτ
        (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Tys.ArityOk.congr hlenυ (fun k hk => (ihf k hk).1)
      simp only [Ty.ArityOk]
      refine ⟨⟨?_, ?_⟩, fun _ _ => trivial⟩
      · rintro ⟨T_d, hd, harity, hargs, hfields⟩
        exact ⟨T_d, hd, harity.trans hlenτ, hargsIff.mp hargs, hfieldsIff.mp hfields⟩
      · rintro ⟨T_d, hd, harity, hargs, hfields⟩
        exact ⟨T_d, hd, harity.trans hlenτ.symm, hargsIff.mpr hargs, hfieldsIff.mpr hfields⟩
  case consAdt =>
      intros
      rename_i he0 he1 hd _ hlenτ hargs _ hf hlenυ _ ihf _
      subst he0; subst he1; subst hf
      have hargsIff := Tys.ArityOk.congr hlenτ
        (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Tys.ArityOk.congr hlenυ (fun k hk => (ihf k hk).1)
      simp only [Ty.ArityOk]
      refine ⟨⟨?_, ?_⟩, fun _ _ => trivial⟩
      · rintro ⟨T_d, hd', harity, hargs, -⟩
        exact ⟨T_d, hd', harity.trans hlenτ, hargsIff.mp hargs⟩
      · rintro ⟨T_d, hd', harity, hargs'⟩
        have heq := hd.unique hd'
        subst T_d
        exact ⟨_, hd, harity.trans hlenτ.symm, hargsIff.mpr hargs',
          hfieldsIff.mpr (TypeDecl.fieldTypes_arityOk hD hd hargs')⟩
  case adtStruct =>
      intros
      rename_i he0 he1 hd _ _ hlenτ hargs hf hlenυ _ ihf _
      subst he0; subst he1; subst hf
      have hargsIff := Tys.ArityOk.congr hlenτ
        (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Tys.ArityOk.congr hlenυ (fun k hk => (ihf k hk).1)
      simp only [Ty.ArityOk]
      refine ⟨⟨?_, ?_⟩, fun _ _ => trivial⟩
      · rintro ⟨T_d, hd', harity, hargs⟩
        have heq := hd.unique hd'
        subst T_d
        exact ⟨_, hd, harity.trans hlenτ, hargsIff.mp hargs,
          hfieldsIff.mp (TypeDecl.fieldTypes_arityOk hD hd hargs)⟩
      · rintro ⟨T_d, hd', harity, hargs, -⟩
        exact ⟨T_d, hd', harity.trans hlenτ.symm, hargsIff.mpr hargs⟩
  case covariant => intro _ _ _ _ _ ih; exact ih.1
  case contravariant => intro _ _ _ _ _ ih; exact ih.1.symm
  case invariant => intro _ _ _ _ _ _ ih _; exact ih.1
  case fSubtype =>
      intros; rename_i _ _ ihs ihf
      exact ihs.2 rfl ihf
  case fVar => intros; subst_vars; trivial
  case fBox => intros; subst_vars; trivial
  case fTuple => intros; subst_vars; trivial
  case fLit => intros; subst_vars; trivial
  case fMutBorrow =>
      intros; rename_i hv _ _ ih _
      subst hv
      exact ih.1
  case fShrBorrow => intros; subst_vars; trivial
  case fMutLoan =>
      intros; rename_i hv _ _ ih
      subst hv
      exact ih
  case fShrLoan =>
      intros; rename_i hv _ _ ih
      subst hv
      exact ih
  case fAdt => intros; subst_vars; trivial
  case fCons => intros; subst_vars; trivial
  case fStruct => intros; subst_vars; trivial
  case fBot => intros; subst_vars; trivial
  case fnPtr =>
      intro Γ Γ_fb _ _ _ _ v₀ v₁ γ _ n _ C C' τs τs' τ τ' βs ιs _ hΓ_fb hv₀ hv₁ hlen _ _ _ _ _ _ _ _
        _ _ _ ihargs ihret
      subst hΓ_fb
      unfold Ty.replaceDead at hv₀ hv₁
      have hfn : arityForgetMotive D v₀ := by
        obtain ⟨_, _, _, rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes hv₀
        trivial
      refine ⟨?_, fun _ _ => hfn⟩
      rw [← Ty.ArityOk.mapOptLifetimes_iff (Γ.replaceDead γ) v₀,
        ← Ty.ArityOk.mapOptLifetimes_iff (Γ.replaceDead γ) v₁, hv₀, hv₁]
      have hop := fun (l : List (Option Lifetime)) (v : Ty) =>
        Ty.ArityOk.openLft_iff (D := D) l v 0
      simp only [Ty.ArityOk]
      refine and_congr (Tys.ArityOk.congr hlen fun i hi => ?_) ?_
      · have := (ihargs i hi).1
        simp only [hop] at this
        exact this.symm
      · simpa only [hop] using ihret.1
  case fFnPtr => intros; subst_vars; trivial
  case sharedResLoan =>
      intros; rename_i hsh he₀ he₁ _ _ hp _ _ ihc ihf
      subst he₀; subst he₁; subst hsh
      exact ⟨and_congr (Compat.arityOk_iff hD hp) (and_congr ihc.1 ihf.1), nofun⟩
  case sharedResLoanActivate =>
      intros; rename_i hsh he₀ he₁ hd hpc hcf
      subst he₀; subst he₁; subst hsh
      refine ⟨⟨fun hw => hw.2.2, fun hf => ?_⟩, nofun⟩
      have hc := (Compat.arityOk_iff hD hcf).mpr hf
      exact ⟨(Compat.arityOk_iff hD hpc).mpr hc, hc, hf⟩
  case sharedBot =>
      intro _ _ _ _ _ _ _ hsh he0 he1 hc
      subst he0; subst he1; subst hsh
      exact ⟨by simpa only [Ty.ArityOk] using Compat.arityOk_iff hD hc, nofun⟩
  case sharedMutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ _ hsh he0 he1 _ hc
      subst he0; subst he1; subst hsh
      exact ⟨Compat.arityOk_iff hD hc, nofun⟩
  case sharedShrBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ hsh he0 he1 _ hc
      subst he0; subst he1; subst hsh
      exact ⟨Compat.arityOk_iff hD hc, nofun⟩
  case sharedShrLoanLeft =>
      intro _ _ _ _ _ _ _ _ hsh he0 he1 _ ih
      subst he0; subst he1; subst hsh
      exact ⟨by simpa only [Ty.ArityOk] using ih.1, nofun⟩
  case sharedMutLoanRight =>
      intro _ _ _ _ _ _ _ _ hsh he0 he1 _ ih
      subst he0; subst he1; subst hsh
      exact ⟨by simpa only [Ty.ArityOk] using ih.1, nofun⟩
  case fVariants => intros; subst_vars; trivial
  case variants =>
      intro _ _ _ _ _ _ T_d τs τs' V V' _ he₀ he₁ hd hlenτ harity hτs _ _ _ hnone hlenυ _ hσ hlen
        hcomp ih
      subst he₀; subst he₁; subst hσ
      have hargsIff := Tys.ArityOk.congr hlenτ (fun j hj => Compat.arityOk_iff hD (hτs j hj))
      have hfIff : ∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
          (Tys.ArityOk D υs ↔ Tys.ArityOk D υs') := fun n υs υs' h h' =>
        Tys.ArityOk.congr (hlenυ n υs υs' ⟨h, h'⟩) (fun k hk =>
          (ih n υs υs' ⟨h, h'⟩ k hk (by have := hlenυ n υs υs' ⟨h, h'⟩; omega)).1)
      simp only [Ty.ArityOk]
      refine ⟨⟨?_, ?_⟩, fun _ _ => trivial⟩
      · rintro ⟨T_d', hd', harity', hargs, hVok⟩
        have heq := hd.unique hd'
        subst T_d'
        have hargs' := hargsIff.mp hargs
        refine ⟨_, hd, by omega, hargs', Variants.ArityOk_iff.mpr fun υs' hυs' => ?_⟩
        obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs'
        cases h₀ : Variants.lookup V n with
        | some υs =>
            exact (hfIff n υs υs' h₀ hn).mp
              (Variants.ArityOk_iff.mp hVok υs (Variants.lookup_mem h₀))
        | none =>
            refine Tys.ArityOk.of_forall (fun w hw => ?_)
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
            have hk' : k < (T_d.ctor n).fields.length := by have := hlen n υs' ⟨h₀, hn⟩; omega
            have hA := (TypeDecl.fieldTypes_arityOk (n := n) (αs := T_d.emptyLftArgs) hD hd
              hargs').get k (by simpa [TypeDecl.fieldTypes, Constructor.types] using hk')
            simp only [TypeDecl.fieldTypes, Constructor.types, List.getElem_map] at hA
            exact (Compat.arityOk_iff hD (hcomp n υs' ⟨h₀, hn⟩ k hk hk')).mp hA
      · rintro ⟨T_d', hd', harity', hargs', hVok'⟩
        refine ⟨T_d', hd', by omega, hargsIff.mpr hargs',
          Variants.ArityOk_iff.mpr fun υs hυs => ?_⟩
        obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
        cases hn' : Variants.lookup V' n with
        | none => exact absurd hn' (hnone n (by simp [hn]))
        | some υs' =>
            exact (hfIff n υs υs' hn hn').mpr
              (Variants.ArityOk_iff.mp hVok' υs' (Variants.lookup_mem hn'))
  case consVariants =>
      intro _ _ _ _ _ _ _ n τs υs V he₀ he₁ _ _ hn hnone
      subst he₀; subst he₁
      have hiff : Variants.ArityOk D V ↔ Tys.ArityOk D υs := by
        rw [Variants.ArityOk_iff]
        constructor
        · intro h
          exact h υs (Variants.lookup_mem hn)
        · intro h υs' hυs'
          obtain ⟨n', hn'⟩ := Variants.exists_lookup_of_mem hυs'
          by_cases hnn : n' = n
          · subst hnn
            rw [hn] at hn'
            cases hn'
            exact h
          · rw [hnone n' hnn] at hn'
            cases hn'
      refine ⟨?_, fun _ _ => trivial⟩
      simp only [Ty.ArityOk, hiff]
  case variantsCons =>
      intro _ _ _ _ _ _ _ n τs τs' υs υs' V he₀ he₁ _ _ hlenτ hargs hn hnone hlenυ _ ihf
      subst he₀; subst he₁
      have hargsIff := Tys.ArityOk.congr hlenτ (fun j hj => Compat.arityOk_iff hD (hargs j hj))
      have hfieldsIff := Tys.ArityOk.congr hlenυ (fun k hk => (ihf k hk).1)
      have hiff : Variants.ArityOk D V ↔ Tys.ArityOk D υs := by
        rw [Variants.ArityOk_iff]
        exact Variants.forall_singleton_iff hn hnone (Tys.ArityOk D)
      simp only [Ty.ArityOk]
      refine ⟨⟨?_, ?_⟩, fun _ _ => trivial⟩
      · rintro ⟨T_d, hd, harity, hargs, hV⟩
        exact ⟨T_d, hd, harity.trans hlenτ, hargsIff.mp hargs, hfieldsIff.mp (hiff.mp hV)⟩
      · rintro ⟨T_d, hd, harity, hargs, hfields⟩
        exact ⟨T_d, hd, harity.trans hlenτ.symm, hargsIff.mpr hargs,
          hiff.mpr (hfieldsIff.mpr hfields)⟩
  case variantsAdt =>
      intro _ _ _ _ _ _ T_d αs' τs τs' V _ he₀ he₁ hd _ hlenτ _ hτs _ _ hσ hlen _ ih
      subst he₀; subst he₁; subst hσ
      have hargsIff := Tys.ArityOk.congr hlenτ (fun j hj => Compat.arityOk_iff hD (hτs j hj))
      simp only [Ty.ArityOk]
      refine ⟨⟨?_, ?_⟩, fun _ _ => trivial⟩
      · rintro ⟨T_d', hd', harity', hargs, -⟩
        exact ⟨T_d', hd', harity'.trans hlenτ, hargsIff.mp hargs⟩
      · rintro ⟨T_d', hd', harity', hargs'⟩
        have heq := hd.unique hd'
        subst T_d'
        refine ⟨_, hd, harity'.trans hlenτ.symm, hargsIff.mpr hargs',
          Variants.ArityOk_iff.mpr fun υs hυs => ?_⟩
        obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
        refine Tys.ArityOk.of_forall (fun w hw => ?_)
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
        have hk' : k < (T_d.ctor n).fields.length := by have := hlen n υs hn; omega
        have hA := (TypeDecl.fieldTypes_arityOk (n := n) (αs := αs') hD hd hargs').get k
          (by simpa [TypeDecl.fieldTypes, Constructor.types] using hk')
        simp only [TypeDecl.fieldTypes, Constructor.types, List.getElem_map] at hA
        exact (ih n υs hn k hk hk').1.mpr hA

/-- Proven together: the two judgements are mutually defined. -/
private theorem subtypeBlock_arityOk_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
    (h : SubtypeM D Δ Γ Α m v₀ v₁) : v₀.ArityOk D ↔ v₁.ArityOk D :=
  (subtypeBlock_arityOk_iffAux hD h).1


/-- **Shared subtyping preserves the ADT arity invariant.** -/
private theorem SharedSubtype.arityOk_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Ty} (h : SharedSubtype D Δ Γ v₀ v₁) :
    v₀.ArityOk D ↔ v₁.ArityOk D := by
  exact subtypeBlock_arityOk_iff hD h

/-- **Subtyping preserves the ADT arity invariant.** -/
theorem Subtype.arityOk_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    (h : Subtype D Δ Γ Α v₀ v₁) :
    v₀.ArityOk D ↔ v₁.ArityOk D := by
  exact subtypeBlock_arityOk_iff hD h

/-- **The instantiated field types of a constructor are compatible across
    instantiations with pointwise compatible well-formed type arguments**, at
    arbitrary lifetime arguments: both are well formed
    (`TypeDecl.fieldTypes_wellFormed_of_args`) and have the same shape. -/
theorem TypeDecl.fieldTypes_compat_of_args {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat} (hd : D.HasTypeDecl T T_d)
    {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hlenτ : T_d.typeVars.length = τs.length) (hlen : τs.length = τs'.length)
    (hw : ∀ v ∈ τs, v.WellFormedLayout D Δ) (hw' : ∀ v ∈ τs', v.WellFormedLayout D Δ)
    (hargs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (k : Nat) (hk : k < (T_d.fieldTypes n αs τs).length)
    (hk' : k < (T_d.fieldTypes n αs' τs').length) :
    Compat D (T_d.fieldTypes n αs τs)[k] (T_d.fieldTypes n αs' τs')[k] := by
  have hshape : τs.map Ty.shape = τs'.map Ty.shape := by
    apply List.ext_getElem (by simpa using hlen)
    intro j hj hj'
    simpa only [List.getElem_map] using (hargs j (by simpa using hj)).toShape
  have h₀ := TypeDecl.fieldTypes_wellFormedLayout_of_args hD hd hlenτ hw k hk
  have h₁ := TypeDecl.fieldTypes_wellFormedLayout_of_args hD hd (hlenτ.trans hlen) hw' k hk'
  refine Compat.ofShapeRec h₀.toL h₁.toL (h₀.closed _) (h₁.closed _) ?_
  obtain ⟨hkf, hF⟩ := TypeDecl.fieldTypes_getElem' hk
  obtain ⟨_, hF'⟩ := TypeDecl.fieldTypes_getElem' hk'
  rw [hF, hF']
  exact Ty.shape_substDecl hshape _

/-! ### Closedness of compatible types -/

private theorem TypeDecl.ctor_mem' {T_d : TypeDecl} {n : Nat}
    (hn : n < T_d.constructors.length) : T_d.ctor n ∈ T_d.constructors := by
  simp only [TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
  exact List.getElem_mem hn

/-- Opening the binder of a function-pointer body at `n` free lifetimes
    characterizes its closedness under the binder. -/
theorem Ty.closedIn_iff_openBody {n : Nat} {γs : List Lifetime}
    (hγ : γs.length = n) (X : Ty) :
    X.ClosedIn [n] ↔ (X.open (γs.map some)).Closed :=
  ⟨fun h => Ty.LC_openBody (by simpa using hγ) h,
    fun h => Ty.closedIn_of_openLft (by simpa using hγ) X [] h⟩

/-- The constraints of a function pointer whose opening is closed are closed under
    its binder. -/
theorem LftVarConstraint.closedIn_of_openBody {n : Nat} {γs : List Lifetime}
    (hγ : γs.length = n) {C : List LftVarConstraint}
    (h : LftVarConstraint.Closed (LftVarConstraint.open (γs.map some) 0 C)) :
    ∀ c ∈ C, LftVar.ClosedIn [n] c.shorter ∧ LftVar.ClosedIn [n] c.longer := by
  intro c hc
  have hc' := h _ (List.mem_map_of_mem (f := fun γ : LftVarConstraint =>
    (⟨γ.shorter.bind (LftVar.open (γs.map some) 0),
      γ.longer.bind (LftVar.open (γs.map some) 0)⟩ : LftVarConstraint)) hc)
  exact ⟨LftVar.closedIn_of_openLft (A := []) (by simpa using hγ) hc'.1,
    LftVar.closedIn_of_openLft (A := []) (by simpa using hγ) hc'.2⟩

/-- **Compatible types are closed together**: compatibility only relates free
    lifetimes. -/
theorem Compat.closed_iff {D : DeclCtx} (hD : D.WellFormed) {τ τ' : Ty}
    (h : Compat D τ τ') : τ.Closed ↔ τ'.Closed := by
  induction h with
  | refl he => subst he; exact Iff.rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  | tuple hv₀ hv₁ hlen _ ih =>
      subst hv₀ hv₁
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff,
        List.forall_mem_iff_forall_getElem]
      constructor
      · intro hc i hi
        exact (ih i (by omega)).mp (hc i (by omega))
      · intro hc i hi
        exact (ih i hi).mpr (hc i (by omega))
  | literalValue hv₀ hv₁ =>
      subst hv₀ hv₁
      simp only [Ty.Closed, Ty.ClosedIn, Literal.Val.toType]
  | mutBorrow hv₀ hv₁ _ _ ih₁ ih₂ =>
      subst hv₀ hv₁
      simp only [Ty.Closed, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih₁ ih₂ ⊢
      exact and_congr ih₁ ih₂
  | shrBorrow hv₀ hv₁ _ ih =>
      subst hv₀ hv₁
      simp only [Ty.Closed, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | box hv₀ hv₁ _ ih =>
      subst hv₀ hv₁
      simp only [Ty.Closed, Ty.ClosedIn] at ih ⊢
      exact ih
  | mutLoan hv₀ _ ih =>
      subst hv₀
      simp only [Ty.Closed, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | shrLoan hv₀ _ ih =>
      subst hv₀
      simp only [Ty.Closed, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact ih
  | resBorrow hv₀ _ ih =>
      subst hv₀
      simp only [Ty.Closed, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ih ⊢
      exact and_comm.trans ih
  | resLoan hv₀ _ _ _ ihpc ihcf ihcτ =>
      subst hv₀
      simp only [Ty.Closed, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
        true_and] at ihpc ihcf ihcτ ⊢
      constructor
      · rintro ⟨_, hc, _⟩
        exact ihcτ.mp hc
      · intro hτ
        have hc := ihcτ.mpr hτ
        exact ⟨ihpc.mpr hc, hc, ihcf.mp hc⟩
  | bot hv₀ _ ih =>
      subst hv₀
      simp only [Ty.Closed, Ty.ClosedIn] at ih ⊢
      exact ih
  | adt hv₀ hv₁ _ hlen _ ih =>
      subst hv₀ hv₁
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff, List.forall_mem_map,
        LftVar.LC_ofOpt, implies_true, true_and, List.forall_mem_iff_forall_getElem]
      constructor
      · intro hc i hi
        exact (ih i (by omega)).mp (hc i (by omega))
      · intro hc i hi
        exact (ih i hi).mpr (hc i (by omega))
  | @consAdt v₀ v₁ T T_d n αs' τs τs' υs τf hv₀ hv₁ hd _ hlenτ _ hn hf hlenυ _ ihτ ihυ =>
      subst hv₀ hv₁
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff, List.forall_mem_map,
        LftVar.LC_ofOpt, implies_true, true_and, List.forall_mem_iff_forall_getElem]
      constructor
      · rintro ⟨hτs, _⟩ i hi
        exact (ihτ i (by omega)).mp (hτs i (by omega))
      · intro hτs'
        have hτs : ∀ i (hi : i < τs.length), τs[i].ClosedIn [] := fun i hi =>
          (ihτ i hi).mpr (hτs' i (by omega))
        refine ⟨hτs, fun k hk => (ihυ k hk).mpr ?_⟩
        have hk' : k < (T_d.ctor n).types.length := by
          have hkf : k < τf.length := by omega
          subst hf
          simpa [TypeDecl.fieldTypes_eq_substDecl] using hkf
        subst hf
        simp only [TypeDecl.fieldTypes_eq_substDecl, List.getElem_map]
        exact Ty.LC_substDecl _ [] _ _
          ((hD.wellFormedCtors hd).types (TypeDecl.ctor_mem' hn) k hk').closed
          (fun α hα => by
            obtain ⟨a, _, rfl⟩ := List.mem_map.mp hα
            exact LftVar.LC_ofOpt [] a)
          (Tys.LC_iff.mpr (List.forall_mem_iff_forall_getElem.mpr hτs'))
  | fnPtr hv₀ hv₁ hγ hγ' hlen hC hC' _ _ ihs ih =>
      subst hv₀ hv₁
      have hCn := LftVarConstraint.closedIn_of_openBody hγ hC
      have hCn' := LftVarConstraint.closedIn_of_openBody hγ' hC'
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff,
        List.forall_mem_iff_forall_getElem]
      constructor
      · rintro ⟨_, hτs, hτ⟩
        refine ⟨fun i hi => hCn' _ (List.getElem_mem hi), fun k hk => ?_,
          (Ty.closedIn_iff_openBody hγ' _).mpr (ih.mp ((Ty.closedIn_iff_openBody hγ _).mp hτ))⟩
        have := (ihs k (by omega)).mp ((Ty.closedIn_iff_openBody hγ _).mp (hτs k (by omega)))
        exact (Ty.closedIn_iff_openBody hγ' _).mpr this
      · rintro ⟨_, hτs', hτ'⟩
        refine ⟨fun i hi => hCn _ (List.getElem_mem hi), fun k hk => ?_,
          (Ty.closedIn_iff_openBody hγ _).mpr (ih.mpr ((Ty.closedIn_iff_openBody hγ' _).mp hτ'))⟩
        have := (ihs k hk).mpr ((Ty.closedIn_iff_openBody hγ' _).mp (hτs' k (by omega)))
        exact (Ty.closedIn_iff_openBody hγ _).mpr this
  | symbolic hv₀ _ ih =>
      subst hv₀
      simp only [Ty.Closed, Ty.ClosedIn, true_iff] at ih ⊢
      exact ih
  | ifThenElse hv₀ _ _ ih₀ ih₁ =>
      subst hv₀
      simp only [Ty.Closed, Ty.ClosedIn] at ih₀ ih₁ ⊢
      constructor
      · rintro ⟨h₀, _⟩
        exact ih₀.mp h₀
      · intro h
        exact ⟨ih₀.mpr h, ih₁.mpr h⟩
  | @variantsAdt v₀ v₁ T T_d αs' τs τs' V σ hv₀ hv₁ hd _ hlenτ _ _ _ _ hσ hlenυ _ ihτ ihυ =>
      subst hv₀ hv₁ hσ
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff, List.forall_mem_map,
        LftVar.LC_ofOpt, implies_true, true_and, List.forall_mem_iff_forall_getElem]
      rw [Variants.closedIn_iff_tys]
      constructor
      · rintro ⟨hτs, _⟩ i hi
        exact (ihτ i (by omega)).mp (hτs i (by omega))
      · intro hτs'
        have hτs : ∀ i (hi : i < τs.length), τs[i].ClosedIn [] := fun i hi =>
          (ihτ i hi).mpr (hτs' i (by omega))
        refine ⟨hτs, fun υs hυs => ?_⟩
        obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
        refine Tys.LC_iff.mpr (List.forall_mem_iff_forall_getElem.mpr fun k hk =>
          (ihυ n υs hn k hk (by have := hlenυ n υs hn; omega)).mpr ?_)
        exact TypeDecl.subst_field_closed hD hd (fun τ hτ => by
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hτ
          exact hτs' i hi) _

/-! ### Subtyping relates closed types to closed types

Every rule of the subtyping block relates free lifetimes, compares layout
annotations by compatibility (`Compat.closed_iff`), and relates the promise of a
forgettable mutable borrow to its current value by subtyping; so a derivation
relates closed types to closed types, in both directions. -/

private theorem Tys.closed_congr {τs τs' : List Ty} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), τs[i].Closed ↔ τs'[i].Closed) :
    Tys.ClosedIn [] τs ↔ Tys.ClosedIn [] τs' := by
  rw [Tys.LC_iff, Tys.LC_iff]
  constructor
  · intro hw w hw'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
    exact (h i (by omega)).mp (hw _ (List.getElem_mem (by omega)))
  · intro hw w hw'
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
    exact (h i hi).mpr (hw _ (List.getElem_mem (by omega)))

private theorem Tys.closed_congr_compat {D : DeclCtx} (hD : D.WellFormed)
    {τs τs' : List Ty} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), Compat D τs[i] τs'[i]) :
    Tys.ClosedIn [] τs ↔ Tys.ClosedIn [] τs' :=
  Tys.closed_congr hlen (fun i hi => Compat.closed_iff hD (h i hi))

/-- The forgettability motive of `subtypeBlock_closed_iff`. -/
private def closedForgetMotive : Ty → Prop
  | .mutBorrow _ τ_p τ_c => τ_c.Closed ↔ τ_p.Closed
  | .resBorrow _ τ_p _ τ_f => τ_p.Closed ↔ τ_f.Closed
  | .mutLoan _ τ => closedForgetMotive τ
  | .shrLoan _ τ => closedForgetMotive τ
  | .resLoan _ τ_p τ_c _ τ_f => (τ_c.Closed ↔ τ_p.Closed) ∧ closedForgetMotive τ_f
  | .ifThenElse _ τ₀ τ₁ => closedForgetMotive τ₀ ∧ closedForgetMotive τ₁
  | _ => True

set_option hygiene false in
/-- Unfold the closedness of rule endpoints, whose lifetimes are free. -/
local macro "unfold_closed" : tactic => `(tactic|
  simp only [Ty.Closed, Ty.ClosedIn, LftVar.monadLift_eq_ofOpt, LftVar.LC_ofOpt,
    true_and, and_true] at *)

/-- Proven together: the judgements are mutually defined. The second component
    of the subtyping motive transports `closedForgetMotive` backwards along
    regular subtyping. -/
private theorem subtypeBlock_closed_iffAux {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
      (h : SubtypeM D Δ Γ Α m v₀ v₁),
      (fun _ _ m v₀ v₁ _ => (v₀.Closed ↔ v₁.Closed) ∧
        (m = .regular → closedForgetMotive v₁ → closedForgetMotive v₀)) Γ Α m v₀ v₁ h := by
  refine @SubtypeM.recAll D Δ
      (fun _ _ m v₀ v₁ _ => (v₀.Closed ↔ v₁.Closed) ∧
        (m = .regular → closedForgetMotive v₁ → closedForgetMotive v₀))
      (fun _ _ _ τ τ' _ => τ.Closed ↔ τ'.Closed)
      (fun _ _ _ v _ => closedForgetMotive v)
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants
      ?consVariants ?variantsCons ?variantsAdt ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse ?fVariants
  case literalValue =>
      intros; subst_vars
      exact ⟨by simp [Literal.Val.toType, Ty.Closed, Ty.ClosedIn], fun _ _ => trivial⟩
  case symbolicElim =>
      intros; subst_vars
      exact ⟨by simp [Ty.Closed, Ty.ClosedIn], fun _ _ => trivial⟩
  case symbolicSubtype => intros; subst_vars; exact ⟨Iff.rfl, fun _ _ => trivial⟩
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      subst he₀; subst he₁
      obtain ⟨ih₀, ihM₀⟩ := ih₀
      obtain ⟨ih₁, ihM₁⟩ := ih₁
      refine ⟨?_, fun hm hM => ⟨ihM₀ hm hM.1, ihM₁ hm hM.2⟩⟩
      unfold_closed
      exact and_congr ih₀ ih₁
  case fSymbolic => intros; subst_vars; trivial
  case fIfThenElse =>
      intros; rename_i hv _ _ ih₀ ih₁
      subst hv
      exact ⟨ih₀, ih₁⟩
  case refl =>
      intro _ _ _ _ _ he₀; subst he₀; exact ⟨Iff.rfl, fun _ hM => hM⟩
  case resLoan =>
      intros; rename_i he₀ he₁ _ _ _ _ _ ihp ihc ihf
      subst he₀; subst he₁
      obtain ⟨ihp, -⟩ := ihp
      obtain ⟨ihc, -⟩ := ihc
      obtain ⟨ihf, ihMf⟩ := ihf
      refine ⟨?_, fun hm hM => ⟨ihc.trans (hM.1.trans ihp), ihMf hm hM.2⟩⟩
      unfold_closed
      exact and_congr ihp.symm (and_congr ihc ihf)
  case resBorrow =>
      intros; rename_i he₀ he₁ _ _ _ _ ihp ihf
      subst he₀; subst he₁
      obtain ⟨ihp, -⟩ := ihp
      obtain ⟨ihf, -⟩ := ihf
      refine ⟨?_, fun _ hM => ihp.trans (hM.trans ihf)⟩
      unfold_closed
      exact and_congr ihp ihf.symm
  case resLoanActivate =>
      intros; rename_i he₀ he₁ _ hd hcf hf ih
      subst he₀; subst he₁
      refine ⟨?_, fun _ hM => ⟨ih, hM⟩⟩
      have hcf' := Compat.closed_iff hD hcf
      unfold_closed
      exact ⟨fun hw => hw.2.2, fun hw => ⟨ih.mp (hcf'.mpr hw), hcf'.mpr hw, hw⟩⟩
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ _ _
      subst he₀; subst he₁
      refine ⟨?_, fun _ hM => hM⟩
      unfold_closed
      exact and_comm
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ _ _ hpc hcf
      subst he₀; subst he₁
      refine ⟨?_, fun _ hM => hM.2⟩
      have hp := Compat.closed_iff hD hpc
      have hc := Compat.closed_iff hD hcf
      unfold_closed
      exact ⟨fun hf => ⟨hp.mpr (hc.mpr hf), hc.mpr hf, hf⟩, fun hr => hr.2.2⟩
  case resBorrowRight =>
      intros; rename_i he₀ he₁
      subst he₀; subst he₁
      refine ⟨?_, fun _ hM => hM⟩
      unfold_closed
      exact and_comm
  case fResLoan =>
      intros; rename_i hv _ _ ihc ihf
      subst hv
      exact ⟨ihc, ihf⟩
  case fResBorrow =>
      intros; rename_i hv _ ih
      subst hv
      exact ih
  case transRule =>
      intro _ _ _ _ _ _ _ _ ih₀ ih₁
      exact ⟨ih₀.1.trans ih₁.1, fun hm hM => ih₀.2 hm (ih₁.2 hm hM)⟩
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ ihp ihc
      subst he0; subst he1
      obtain ⟨ihp, -⟩ := ihp
      obtain ⟨ihc, -⟩ := ihc
      refine ⟨?_, fun _ hM => ihc.trans (hM.trans ihp)⟩
      unfold_closed
      exact and_congr ihp.symm ihc
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      obtain ⟨ih, -⟩ := ih
      refine ⟨?_, fun _ _ => trivial⟩
      unfold_closed; exact ih
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      obtain ⟨ih, ihM⟩ := ih
      refine ⟨?_, ihM⟩
      unfold_closed; exact ih
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      obtain ⟨ih, ihM⟩ := ih
      refine ⟨?_, ihM⟩
      unfold_closed; exact ih
  case shrLoanSubsumed =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ _ ih
      subst he0; subst he1
      obtain ⟨ih, ihM⟩ := ih
      refine ⟨?_, ihM⟩
      unfold_closed; exact ih
  case box =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      obtain ⟨ih, -⟩ := ih
      refine ⟨?_, fun _ _ => trivial⟩
      unfold_closed; exact ih
  case tuple =>
      intro _ _ _ _ _ τs τs' he0 he1 hlen _ ih
      subst he0; subst he1
      refine ⟨?_, fun _ _ => trivial⟩
      have ih' := fun i hi => (ih i hi).1
      unfold_closed
      exact Tys.closed_congr hlen ih'
  case bot =>
      intro _ _ _ _ _ _ _ he0 he1 _ hc _ ihf
      subst he0; subst he1
      refine ⟨?_, fun _ _ => ihf⟩
      have hc' := Compat.closed_iff hD hc
      unfold_closed
      exact hc'.symm
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ ih
      subst he0; subst he1
      obtain ⟨ih, ihM⟩ := ih
      refine ⟨?_, ihM⟩
      unfold_closed; exact ih
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ ih
      subst he0; subst he1
      obtain ⟨ih, ihM⟩ := ih
      refine ⟨?_, ihM⟩
      unfold_closed; exact ih
  case mutLoanRightForget =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ ih ihf
      subst he0; subst he1
      obtain ⟨ih, -⟩ := ih
      refine ⟨?_, fun _ _ => ihf⟩
      unfold_closed; exact ih
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      obtain ⟨ih, ihM⟩ := ih
      refine ⟨?_, ihM⟩
      unfold_closed; exact ih
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      obtain ⟨ih, ihM⟩ := ih
      refine ⟨?_, ihM⟩
      unfold_closed; exact ih
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ _ hc ihf
      subst he0; subst he1
      exact ⟨Compat.closed_iff hD hc, fun _ _ => ihf⟩
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ hc ihf
      subst he0; subst he1
      exact ⟨Compat.closed_iff hD hc, fun _ _ => ihf⟩
  case adt =>
      intros
      rename_i he0 he1 _ _ _ hlenτ _ ih
      subst he0; subst he1
      refine ⟨?_, fun _ _ => trivial⟩
      have hc := Tys.closed_congr hlenτ ih
      unfold_closed
      exact and_congr (iff_of_true (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα)
        (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα)) hc
  case cons =>
      intros; rename_i he0 he1 hlenτ hargs hlenυ _ ihf
      subst he0; subst he1
      refine ⟨?_, fun _ _ => trivial⟩
      have hargsIff := Tys.closed_congr_compat hD hlenτ hargs
      have hfieldsIff := Tys.closed_congr hlenυ (fun k hk => (ihf k hk).1)
      unfold_closed
      exact and_congr hargsIff hfieldsIff
  case consAdt =>
      intros
      rename_i he0 he1 hd _ hlenτ hargs _ hf hlenυ _ ihf _
      subst he0; subst he1; subst hf
      refine ⟨?_, fun _ _ => trivial⟩
      have hargsIff := Tys.closed_congr_compat hD hlenτ hargs
      have hfieldsIff := Tys.closed_congr hlenυ (fun k hk => (ihf k hk).1)
      unfold_closed
      exact ⟨fun h => ⟨fun _ hα => LftVar.closed_of_mem_map_ofOpt hα, hargsIff.mp h.1⟩,
        fun h => ⟨hargsIff.mpr h.2, hfieldsIff.mpr
          (Tys.LC_iff.mpr (TypeDecl.fieldTypes_closed hD hd (Tys.LC_iff.mp h.2)))⟩⟩
  case adtStruct =>
      intros
      rename_i he0 he1 hd _ _ hlenτ hargs hf hlenυ _ ihf _
      subst he0; subst he1; subst hf
      refine ⟨?_, fun _ _ => trivial⟩
      have hargsIff := Tys.closed_congr_compat hD hlenτ hargs
      have hfieldsIff := Tys.closed_congr hlenυ (fun k hk => (ihf k hk).1)
      unfold_closed
      exact ⟨fun h => ⟨hargsIff.mp h.2, hfieldsIff.mp
          (Tys.LC_iff.mpr (TypeDecl.fieldTypes_closed hD hd (Tys.LC_iff.mp h.2)))⟩,
        fun h => ⟨fun _ hα => LftVar.closed_of_mem_map_ofOpt hα, hargsIff.mpr h.1⟩⟩
  case covariant => intro _ _ _ _ _ ih; exact ih.1
  case contravariant => intro _ _ _ _ _ ih; exact ih.1.symm
  case invariant => intro _ _ _ _ _ _ ih _; exact ih.1
  case fSubtype =>
      intros; rename_i _ _ ihs ihf
      exact ihs.2 rfl ihf
  case fVar => intros; subst_vars; trivial
  case fBox => intros; subst_vars; trivial
  case fTuple => intros; subst_vars; trivial
  case fLit => intros; subst_vars; trivial
  case fMutBorrow =>
      intros; rename_i hv _ _ ih _
      subst hv
      exact ih.1
  case fShrBorrow => intros; subst_vars; trivial
  case fMutLoan =>
      intros; rename_i hv _ _ ih
      subst hv
      exact ih
  case fShrLoan =>
      intros; rename_i hv _ _ ih
      subst hv
      exact ih
  case fAdt => intros; subst_vars; trivial
  case fCons => intros; subst_vars; trivial
  case fStruct => intros; subst_vars; trivial
  case fBot => intros; subst_vars; trivial
  case fnPtr =>
      intro _ Γ_fb _ _ _ _ τ_fn τ'_fn γ _ n n' C C' τs τs' τ τ' βs ιs _ hΓ_fb hv₀ hv₁ hlen hfr
        hC' _ _ _ hιlen _ hC _ _ _ ihargs ihret
      subst hΓ_fb
      unfold Ty.replaceDead at hv₀ hv₁
      have hfn : closedForgetMotive τ_fn := by
        obtain ⟨_, _, _, rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes hv₀
        trivial
      refine ⟨?_, fun _ _ => hfn⟩
      replace ihret := ihret.1
      simp only [Ty.Closed]
      rw [← Ty.closedIn_mapOptLifetimes_iff _ τ_fn, ← Ty.closedIn_mapOptLifetimes_iff _ τ'_fn,
        hv₀, hv₁]
      have hγ := hfr.1
      have hCn := LftVarConstraint.closedIn_of_openBody hιlen hC
      have hCn' := LftVarConstraint.closedIn_of_openBody hγ hC'
      have hargs : Tys.ClosedIn [n] τs ↔ Tys.ClosedIn [n'] τs' := by
        rw [Tys.LC_iff, Tys.LC_iff]
        constructor
        · intro hw w hw'
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (Ty.closedIn_iff_openBody hγ _).mpr ((ihargs i (by omega)).1.mpr
            ((Ty.closedIn_iff_openBody hιlen _).mp (hw _ (List.getElem_mem (by omega)))))
        · intro hw w hw'
          obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact (Ty.closedIn_iff_openBody hιlen _).mpr ((ihargs i hi).1.mp
            ((Ty.closedIn_iff_openBody hγ _).mp (hw _ (List.getElem_mem (by omega)))))
      have hret : τ.ClosedIn [n] ↔ τ'.ClosedIn [n'] :=
        (Ty.closedIn_iff_openBody hιlen _).trans
          (ihret.trans (Ty.closedIn_iff_openBody hγ _).symm)
      simp only [Ty.ClosedIn]
      exact ⟨fun h => ⟨hCn', hargs.mp h.2.1, hret.mp h.2.2⟩,
        fun h => ⟨hCn, hargs.mpr h.2.1, hret.mpr h.2.2⟩⟩
  case fFnPtr => intros; subst_vars; trivial
  case sharedResLoan =>
      intros; rename_i hsh he₀ he₁ _ _ hp _ _ ihc ihf
      subst he₀; subst he₁; subst hsh
      refine ⟨?_, nofun⟩
      replace ihc := ihc.1
      replace ihf := ihf.1
      have hp' := Compat.closed_iff hD hp
      unfold_closed
      exact and_congr hp' (and_congr ihc ihf)
  case sharedResLoanActivate =>
      intros; rename_i hsh he₀ he₁ hd hpc hcf
      subst he₀; subst he₁; subst hsh
      refine ⟨?_, nofun⟩
      have hpc' := Compat.closed_iff hD hpc
      have hcf' := Compat.closed_iff hD hcf
      unfold_closed
      exact ⟨fun hw => hw.2.2, fun hf => ⟨hpc'.mpr (hcf'.mpr hf), hcf'.mpr hf, hf⟩⟩
  case sharedBot =>
      intro _ _ _ _ _ _ _ hsh he0 he1 hc
      subst he0; subst he1; subst hsh
      refine ⟨?_, nofun⟩
      have hc' := Compat.closed_iff hD hc
      unfold_closed
      exact hc'
  case sharedMutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ _ hsh he0 he1 _ hc
      subst he0; subst he1; subst hsh
      exact ⟨Compat.closed_iff hD hc, nofun⟩
  case sharedShrBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ hsh he0 he1 _ hc
      subst he0; subst he1; subst hsh
      exact ⟨Compat.closed_iff hD hc, nofun⟩
  case sharedShrLoanLeft =>
      intro _ _ _ _ _ _ _ _ hsh he0 he1 _ ih
      subst he0; subst he1; subst hsh
      refine ⟨?_, nofun⟩
      replace ih := ih.1
      unfold_closed; exact ih
  case sharedMutLoanRight =>
      intro _ _ _ _ _ _ _ _ hsh he0 he1 _ ih
      subst he0; subst he1; subst hsh
      refine ⟨?_, nofun⟩
      replace ih := ih.1
      unfold_closed; exact ih
  case fVariants => intros; subst_vars; trivial
  case variants =>
      intro _ _ _ _ _ _ T_d τs τs' V V' _ he₀ he₁ hd hlenτ _ hτs _ _ _ hnone hlenυ _ hσ hlen
        hcomp ih
      subst he₀; subst he₁; subst hσ
      refine ⟨?_, fun _ _ => trivial⟩
      have hargsIff := Tys.closed_congr_compat hD hlenτ hτs
      have hfIff : ∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
          (Tys.ClosedIn [] υs ↔ Tys.ClosedIn [] υs') := fun n υs υs' h h' =>
        Tys.closed_congr (hlenυ n υs υs' ⟨h, h'⟩) (fun k hk =>
          (ih n υs υs' ⟨h, h'⟩ k hk (by have := hlenυ n υs υs' ⟨h, h'⟩; omega)).1)
      simp only [Ty.Closed, Ty.ClosedIn, Variants.closedIn_iff_tys]
      constructor
      · rintro ⟨hargs, hVc⟩
        have hargs' := hargsIff.mp hargs
        refine ⟨hargs', fun υs' hυs' => ?_⟩
        obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs'
        cases h₀ : Variants.lookup V n with
        | some υs => exact (hfIff n υs υs' h₀ hn).mp (hVc υs (Variants.lookup_mem h₀))
        | none =>
            refine Tys.LC_iff.mpr fun w hw => ?_
            obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
            have hk' : k < (T_d.ctor n).fields.length := by have := hlen n υs' ⟨h₀, hn⟩; omega
            exact (Compat.closed_iff hD (hcomp n υs' ⟨h₀, hn⟩ k hk hk')).mp
              (TypeDecl.subst_field_closed hD hd (Tys.LC_iff.mp hargs') hk')
      · rintro ⟨hargs', hVc'⟩
        refine ⟨hargsIff.mpr hargs', fun υs hυs => ?_⟩
        obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
        cases hn' : Variants.lookup V' n with
        | none => exact absurd hn' (hnone n (by simp [hn]))
        | some υs' => exact (hfIff n υs υs' hn hn').mpr (hVc' υs' (Variants.lookup_mem hn'))
  case consVariants =>
      intro _ _ _ _ _ _ _ n τs υs V he₀ he₁ _ _ hn hnone
      subst he₀; subst he₁
      refine ⟨?_, fun _ _ => trivial⟩
      have hiff : (∀ υs', some υs' ∈ V → Tys.ClosedIn [] υs') ↔ Tys.ClosedIn [] υs := by
        constructor
        · intro h
          exact h υs (Variants.lookup_mem hn)
        · intro h υs' hυs'
          obtain ⟨n', hn'⟩ := Variants.exists_lookup_of_mem hυs'
          by_cases hnn : n' = n
          · subst hnn
            rw [hn] at hn'
            cases hn'
            exact h
          · rw [hnone n' hnn] at hn'
            cases hn'
      simp only [Ty.Closed, Ty.ClosedIn, Variants.closedIn_iff_tys, hiff]
  case variantsCons =>
      intro _ _ _ _ _ _ _ _ τs τs' υs υs' _ he₀ he₁ _ _ hlenτ hτs hn hnone hlenυ _ ih
      subst he₀; subst he₁
      refine ⟨?_, fun _ _ => trivial⟩
      have hargsIff := Tys.closed_congr_compat hD hlenτ hτs
      have hfIff := Tys.closed_congr hlenυ (fun k hk => (ih k hk).1)
      simp only [Ty.Closed, Ty.ClosedIn, Variants.closedIn_iff_tys,
        Variants.forall_singleton_iff hn hnone (Tys.ClosedIn [])]
      exact and_congr hargsIff hfIff
  case variantsAdt =>
      intro _ _ _ _ _ _ T_d αs' τs τs' V _ he₀ he₁ hd _ hlenτ _ hτs _ _ hσ hlen _ ih
      subst he₀; subst he₁; subst hσ
      refine ⟨?_, fun _ _ => trivial⟩
      have hargsIff := Tys.closed_congr_compat hD hlenτ hτs
      simp only [Ty.Closed, Ty.ClosedIn, Variants.closedIn_iff_tys]
      constructor
      · rintro ⟨h₁, -⟩
        exact ⟨fun _ hα => LftVar.closed_of_mem_map_ofOpt hα, hargsIff.mp h₁⟩
      · rintro ⟨-, h₂⟩
        refine ⟨hargsIff.mpr h₂, fun υs hυs => ?_⟩
        obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
        refine Tys.LC_iff.mpr fun w hw => ?_
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw
        have hk' : k < (T_d.ctor n).fields.length := by have := hlen n υs hn; omega
        exact (ih n υs hn k hk hk').1.mpr
          (TypeDecl.subst_field_closed hD hd (Tys.LC_iff.mp h₂) hk')

/-- Proven together: the judgements are mutually defined. -/
private theorem subtypeBlock_closed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
    (h : SubtypeM D Δ Γ Α m v₀ v₁) : v₀.Closed ↔ v₁.Closed :=
  (subtypeBlock_closed_iffAux hD h).1


/-- **Subtyping (in both modes) relates closed types to closed types.** -/
theorem SubtypeM.closed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {τ τ' : Ty}
    (h : SubtypeM D Δ Γ Α m τ τ') : τ.Closed ↔ τ'.Closed :=
  subtypeBlock_closed_iff hD h

/-- **Shared subtyping relates closed types to closed types.** -/
theorem SharedSubtype.closed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {τ τ' : Ty} (h : SharedSubtype D Δ Γ τ τ') : τ.Closed ↔ τ'.Closed :=
  subtypeBlock_closed_iff hD h

/-- **Subtyping relates closed types to closed types.** -/
theorem Subtype.closed_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : LftSet} {τ τ' : Ty} (h : Subtype D Δ Γ Α τ τ') :
    τ.Closed ↔ τ'.Closed :=
  subtypeBlock_closed_iff hD h

/-! ### Compatibility preserves well-formedness

Compatibility is an equivalence relation whose ADT-shaped rules mirror the
subtyping ones, so it relates only values that agree on every condition
`Ty.WellFormed` records. The statement has to be an **equivalence**:
`Compat-Symm` is a primitive rule, and `Compat-Trans` says nothing about the
middle value, so a one-directional statement would not survive its own
induction. -/

/-- **`Compat` preserves well-formedness**, between closed values (a compatible
    value is closed too, `Compat.closed_iff`). For values with dangling bound
    lifetimes it fails: see the counterexample in the session-5 journal. -/
theorem Compat.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {τ τ' : Ty} (h : Compat D τ τ') (hc : τ.Closed := by lcv_close) :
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
      simpa only [Ty.WellFormedL.symbolic_iff, Ty.WellFormedL.lit_iff] using
        ih (by simp [Ty.Closed, Ty.ClosedIn])
  | ifThenElse hv h₀ h₁ ih₀ ih₁ =>
      subst hv
      intro hc
      simp only [Ty.Closed, Ty.ClosedIn] at hc
      rw [Ty.WellFormedL.ifThenElse_iff]
      exact ⟨fun h => (ih₀ hc.1).mp h.2.1,
        fun h => ⟨h₀.trans h₁.symm, (ih₀ hc.1).mpr h, (ih₁ hc.2).mpr h⟩⟩
  | @tuple _ _ τs τs' hv₀ hv₁ hlen _ ih =>
      subst hv₀; subst hv₁
      intro hc
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc
      simp only [Ty.WellFormedL.tuple_iff]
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
      simp only [Ty.Closed, Ty.ClosedIn] at hcl
      simp only [Ty.WellFormedL.mutBorrow_iff]
      constructor
      · exact fun hw => ⟨hp.symm.trans (hw.1.trans hc), (ihp hcl.2.1).mp hw.2.1,
          (ihc hcl.2.2).mp hw.2.2⟩
      · exact fun hw => ⟨hp.trans (hw.1.trans hc.symm), (ihp hcl.2.1).mpr hw.2.1,
          (ihc hcl.2.2).mpr hw.2.2⟩
  | shrBorrow hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁
      intro hcl
      simp only [Ty.Closed, Ty.ClosedIn] at hcl
      simpa only [Ty.WellFormedL.shrBorrow_iff] using ih hcl.2
  | box hv₀ hv₁ _ ih =>
      subst hv₀; subst hv₁
      intro hcl
      simpa only [Ty.WellFormedL.box_iff] using ih hcl
  | mutLoan hv₀ _ ih =>
      subst hv₀
      intro hcl
      simp only [Ty.Closed, Ty.ClosedIn] at hcl
      simpa only [Ty.WellFormedL.mutLoan_iff] using ih hcl.2
  | shrLoan hv₀ _ ih =>
      subst hv₀
      intro hcl
      simp only [Ty.Closed, Ty.ClosedIn] at hcl
      simpa only [Ty.WellFormedL.shrLoan_iff] using ih hcl.2
  | resLoan hv₀ hpc hcf _ ihpc ihcf ih =>
      subst hv₀
      intro hcl
      simp only [Ty.Closed, Ty.ClosedIn] at hcl
      constructor
      · intro hw
        exact (ih hcl.2.2.1).mp (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.1
      · intro hw
        have hwc := (ih hcl.2.2.1).mpr hw
        exact Ty.WellFormedL.resLoan_iff.mpr
          ⟨hpc, hpc.trans hcf, (ihpc hcl.2.1).mpr hwc, hwc, (ihcf hcl.2.2.1).mp hwc⟩
  | resBorrow hv₀ _ ih =>
      subst hv₀
      intro hcl
      simp only [Ty.Closed, Ty.ClosedIn] at hcl
      have ih' := ih ⟨hcl.2.2.1, hcl.2.2.2, hcl.2.1⟩
      rw [Ty.WellFormedL.resBorrow_iff]
      rw [Ty.WellFormedL.mutBorrow_iff] at ih'
      constructor
      · rintro ⟨hpf, hp, hf⟩
        exact ih'.mp ⟨hpf.symm, hf, hp⟩
      · intro hw
        obtain ⟨hfp, hf, hp⟩ := ih'.mpr hw
        exact ⟨hfp.symm, hp, hf⟩
  | bot hv₀ _ ih =>
      subst hv₀
      intro hcl
      simpa only [Ty.WellFormedL.bot_iff] using ih hcl
  | @fnPtr _ _ n n' C C' τs τs' τ τ' γs γs' hv₀ hv₁ hγ hγ' hlen hC hC' hcs hcr ihs ih =>
      subst hv₀; subst hv₁
      intro hcl
      have hcl' := (Compat.closed_iff hD (Compat.fnPtr rfl rfl hγ hγ' hlen hC hC' hcs hcr)).mp hcl
      have hγl : (γs.map some).length = n := by simp [hγ]
      have hγl' : (γs'.map some).length = n' := by simp [hγ']
      have hcl₀ := hcl
      have hcl₀' := hcl'
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hcl₀ hcl₀'
      rw [Ty.WellFormedL.fnPtr_iff_at hD γs hγ hcl, Ty.WellFormedL.fnPtr_iff_at hD γs' hγ' hcl']
      constructor
      · rintro ⟨_, hτs, hτ⟩
        refine ⟨hC', fun w hw => ?_, (ih (Ty.LC_openLft hγl τ [] hcl₀.2.2)).mp hτ⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihs i (by omega) (Ty.LC_openLft hγl _ [] (hcl₀.2.1 _ (List.getElem_mem (by omega))))).mp
          (hτs _ (List.getElem_mem (by omega)))
      · rintro ⟨_, hτs, hτ⟩
        refine ⟨hC, fun w hw => ?_, (ih (Ty.LC_openLft hγl τ [] hcl₀.2.2)).mpr hτ⟩
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihs i hi (Ty.LC_openLft hγl _ [] (hcl₀.2.1 _ (List.getElem_mem hi)))).mpr
          (hτs _ (List.getElem_mem (by omega)))
  | @adt _ _ T αs αs' τs τs' hv₀ hv₁ hlenα hlen _ ih =>
      subst hv₀; subst hv₁
      intro hcl
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hcl
      simp only [Ty.WellFormedL.adt_iff, List.length_map]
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
      hv₀ hv₁ hd hlenα hlenτ hcompat hn hf hlenυ hfields ihargs ihf harity =>
      subst hv₀; subst hv₁; subst hf
      intro hcl
      have hcl' := (Compat.closed_iff hD (Compat.consAdtOld rfl rfl hd hlenα hlenτ hcompat hn rfl
        hlenυ hfields harity)).mp hcl
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hcl hcl'
      have hτc : ∀ j (hj : j < τs.length), τs[j].Closed :=
        fun j hj => hcl.1 _ (List.getElem_mem hj)
      have hτc' : ∀ v ∈ τs', v.Closed := hcl'.2
      have hfc : ∀ v ∈ T_d.fieldTypes n αs' τs', v.Closed :=
        TypeDecl.fieldTypes_closed hD hd hτc'
      rw [Ty.WellFormedL.cons_iff]
      constructor
      · rintro ⟨hargs, ⟨T_d', hd', harity, -⟩, -⟩
        have heq := hd.unique hd'
        subst T_d'
        apply Ty.WellFormedL.adt_iff.mpr
        refine ⟨⟨T_d, hd, by simpa using hlenα.symm, by omega⟩, ?_⟩
        intro w hw
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihargs j (by omega) (hτc j (by omega))).mp (hargs τs[j] (List.getElem_mem (by omega)))
      · intro hw
        obtain ⟨⟨T_d', hd', harityα, harityτ⟩, hargs'⟩ := Ty.WellFormedL.adt_iff.mp hw
        have heq := hd.unique hd'
        subst T_d'
        have hargs : ∀ v ∈ τs, v.WellFormedL D Δ := by
          intro w hw
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
          exact (ihargs j hj (hτc j hj)).mpr (hargs' τs'[j] (List.getElem_mem (by omega)))
        have hlenf : (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length
            = (T_d.fieldTypes n αs' τs').length := by
          simp only [TypeDecl.fieldTypes_eq_substDecl, List.length_map]
        have hυwf : ∀ k (hk : k < υs.length), υs[k].WellFormedL D Δ := fun k hk =>
          (ihf k hk (hcl.2 _ (List.getElem_mem hk))).mpr
            (TypeDecl.fieldTypes_wellFormedL hD hd hw k (by omega) (Tys.LC_iff.mpr hτc'))
        refine ⟨hargs, ⟨T_d, hd, by omega, hn, by omega, fun k hk hk' => ?_⟩,
          fun w hw' => ?_⟩
        · exact (TypeDecl.fieldTypes_compat_of_args hD hd (by omega) hlenτ
            (fun v hv => (hargs v hv).toLayout (hcl.1 v hv))
            (fun v hv => (hargs' v hv).toLayout (hτc' v hv)) hcompat
            k hk (by omega)).trans (Compat.symm (hfields k hk'))
        · obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hw'
          exact hυwf k hk
  | @variantsAdt _ _ T T_d αs' τs τs' V σ
      hv₀ hv₁ hd hlenα hlenτ harity hcompat hV hne hσ hlenυ hfields ihargs ihf =>
      subst hv₀; subst hv₁; subst hσ
      intro hcl
      have hcl' := (Compat.closed_iff hD (Compat.variantsAdt rfl rfl hd hlenα hlenτ harity hcompat
        hV hne rfl hlenυ hfields)).mp hcl
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hcl hcl'
      rw [Variants.closedIn_iff_tys] at hcl
      have hτc : ∀ j (hj : j < τs.length), τs[j].Closed :=
        fun j hj => hcl.1 _ (List.getElem_mem hj)
      have hτc' : ∀ v ∈ τs', v.Closed := hcl'.2
      rw [Ty.WellFormedL.variants_iff]
      constructor
      · rintro ⟨hargs, ⟨T_d', hd', harity', -⟩, -⟩
        have heq := hd.unique hd'
        subst T_d'
        apply Ty.WellFormedL.adt_iff.mpr
        refine ⟨⟨T_d, hd, by simpa using hlenα.symm, by omega⟩, ?_⟩
        intro w hw
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (ihargs j (by omega) (hτc j (by omega))).mp
          (hargs τs[j] (List.getElem_mem (by omega)))
      · intro hw
        obtain ⟨⟨T_d', hd', -, -⟩, hargs'⟩ := Ty.WellFormedL.adt_iff.mp hw
        have heq := hd.unique hd'
        subst T_d'
        have hargs : ∀ v ∈ τs, v.WellFormedL D Δ := by
          intro w hw
          obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
          exact (ihargs j hj (hτc j hj)).mpr (hargs' τs'[j] (List.getElem_mem (by omega)))
        refine ⟨hargs, ⟨T_d, hd, by omega, hV.symm, hne, fun n υs hn => (hlenυ n υs hn).symm,
          fun n υs hn k hk hk' => ?_⟩, fun υs hυs υ hυ => ?_⟩
        · have hkf : k < (T_d.fieldTypes n T_d.emptyLftArgs τs).length := by
            simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
          have hkf' : k < (T_d.fieldTypes n αs' τs').length := by
            simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
          have hc := TypeDecl.fieldTypes_compat_of_args hD hd (by omega) hlenτ
            (fun v hv => (hargs v hv).toLayout (hcl.1 v hv))
            (fun v hv => (hargs' v hv).toLayout (hτc' v hv)) hcompat k hkf hkf'
          rw [TypeDecl.getElem_fieldTypes hkf hk', TypeDecl.getElem_fieldTypes hkf' hk'] at hc
          exact hc.trans (hfields n υs hn k hk hk').symm
        · obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
          obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
          have hk' : k < (T_d.ctor n).fields.length := by have := hlenυ n υs hn; omega
          have hkf' : k < (T_d.fieldTypes n αs' τs').length := by
            simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
          have hF := TypeDecl.fieldTypes_wellFormedL hD hd hw k hkf' (Tys.LC_iff.mpr hτc')
          rw [TypeDecl.getElem_fieldTypes hkf' hk'] at hF
          exact (ihf n υs hn k hk hk' (Tys.LC_iff.mp (hcl.2 υs hυs) _ (List.getElem_mem hk))).mpr hF

private theorem wellFormedL_compat_of_both {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {v w : Ty} (hcv : v.Closed)
    (hf : v.WellFormedL D Δ → Compat D v w)
    (hb : w.WellFormedL D Δ → Compat D v w) :
    (v.WellFormedL D Δ ↔ w.WellFormedL D Δ) ∧
      (v.WellFormedL D Δ → Compat D v w) :=
  ⟨⟨fun hw => (Compat.wellFormedL_iff hD (hf hw) hcv).mp hw,
    fun hw => (Compat.wellFormedL_iff hD (hb hw) hcv).mpr hw⟩, hf⟩

private theorem resBorrow_wellFormedL_iff {D : DeclCtx} {Δ : TyVarCtx}
    {α β : Option LftVar} {τ_p τ_f : Ty} :
    (Ty.resBorrow α τ_p β τ_f).WellFormedL D Δ ↔
      (Ty.mutBorrow β τ_f τ_p).WellFormedL D Δ := by
  simp only [Ty.WellFormedL.resBorrow_iff, Ty.WellFormedL.mutBorrow_iff]
  exact ⟨fun h => ⟨h.1.symm, h.2.2, h.2.1⟩,
    fun h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩

private theorem resLoan_wellFormedL_compat {D : DeclCtx}
    {Δ : TyVarCtx} {α α' β β' : Option Lifetime}
    {τ_p τ'_p τ_c τ'_c τ_f τ'_f : Ty}
    (hp : (τ_p.WellFormedL D Δ ↔ τ'_p.WellFormedL D Δ) ∧
      (τ_p.WellFormedL D Δ → Compat D τ_p τ'_p))
    (hc : (τ_c.WellFormedL D Δ ↔ τ'_c.WellFormedL D Δ) ∧
      (τ_c.WellFormedL D Δ → Compat D τ_c τ'_c))
    (hf : (τ_f.WellFormedL D Δ ↔ τ'_f.WellFormedL D Δ) ∧
      (τ_f.WellFormedL D Δ → Compat D τ_f τ'_f)) :
    ((Ty.resLoan α τ_p τ_c β τ_f).WellFormedL D Δ ↔
      (Ty.resLoan α' τ'_p τ'_c β' τ'_f).WellFormedL D Δ) ∧
    ((Ty.resLoan α τ_p τ_c β τ_f).WellFormedL D Δ →
      Compat D (.resLoan α τ_p τ_c β τ_f) (.resLoan α' τ'_p τ'_c β' τ'_f)) := by
  have forward : (Ty.resLoan α τ_p τ_c β τ_f).WellFormedL D Δ →
      (Ty.resLoan α' τ'_p τ'_c β' τ'_f).WellFormedL D Δ := by
    intro hw
    have h := Ty.WellFormedL.resLoan_iff.mp hw
    exact Ty.WellFormedL.resLoan_iff.mpr
      ⟨(hp.2 h.2.2.1).symm.trans (h.1.trans (hc.2 h.2.2.2.1)),
        (hp.2 h.2.2.1).symm.trans (h.2.1.trans (hf.2 h.2.2.2.2)),
        hp.1.mp h.2.2.1, hc.1.mp h.2.2.2.1, hf.1.mp h.2.2.2.2⟩
  refine ⟨⟨forward, ?_⟩, ?_⟩
  · intro hw
    have h := Ty.WellFormedL.resLoan_iff.mp hw
    exact Ty.WellFormedL.resLoan_iff.mpr
      ⟨(hp.2 (hp.1.mpr h.2.2.1)).trans (h.1.trans (hc.2 (hc.1.mpr h.2.2.2.1)).symm),
        (hp.2 (hp.1.mpr h.2.2.1)).trans (h.2.1.trans (hf.2 (hf.1.mpr h.2.2.2.2)).symm),
        hp.1.mpr h.2.2.1, hc.1.mpr h.2.2.2.1, hf.1.mpr h.2.2.2.2⟩
  · intro hw
    have h := Ty.WellFormedL.resLoan_iff.mp hw
    have h' := Ty.WellFormedL.resLoan_iff.mp (forward hw)
    exact .resLoan rfl h.1 (h.1.symm.trans h.2.1)
      ((hc.2 h.2.2.2.1).trans
        (.symm (.resLoan rfl h'.1 (h'.1.symm.trans h'.2.1) (.refl))))

private theorem resBorrow_wellFormedL_compat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {α α' β β' : Option Lifetime} {τ_p τ'_p τ_f τ'_f : Ty}
    (hcl : (Ty.resBorrow α τ_p β τ_f).Closed)
    (hp : (τ_p.WellFormedL D Δ ↔ τ'_p.WellFormedL D Δ) ∧
      (τ_p.WellFormedL D Δ → Compat D τ_p τ'_p))
    (hf : (τ_f.WellFormedL D Δ ↔ τ'_f.WellFormedL D Δ) ∧
      (τ_f.WellFormedL D Δ → Compat D τ_f τ'_f)) :
    ((Ty.resBorrow α τ_p β τ_f).WellFormedL D Δ ↔
      (Ty.resBorrow α' τ'_p β' τ'_f).WellFormedL D Δ) ∧
    ((Ty.resBorrow α τ_p β τ_f).WellFormedL D Δ →
      Compat D (.resBorrow α τ_p β τ_f) (.resBorrow α' τ'_p β' τ'_f)) := by
  apply wellFormedL_compat_of_both hD hcl
  · intro hw
    have hw' := Ty.WellFormedL.resBorrow_iff.mp hw
    exact .resBorrow rfl (.trans (.mutBorrow rfl rfl (hf.2 hw'.2.2) (hp.2 hw'.2.1))
      (.symm (.resBorrow rfl (.refl))))
  · intro hw
    have hw' := Ty.WellFormedL.resBorrow_iff.mp hw
    exact .resBorrow rfl (.trans
      (.mutBorrow rfl rfl (hf.2 (hf.1.mpr hw'.2.2)) (hp.2 (hp.1.mpr hw'.2.1)))
      (.symm (.resBorrow rfl (.refl))))

private theorem Compat.cons_of_wellFormedL {D : DeclCtx} {Δ : TyVarCtx}
    {T : String} {n : Nat} {τs τs' υs υs' : List Ty}
    (hw : (Ty.cons T n τs υs).WellFormedL D Δ)
    (hlenτ : τs.length = τs'.length)
    (hargs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j])
    (hlenυ : υs.length = υs'.length)
    (hfields : ∀ k (hk : k < υs.length), Compat D υs[k] υs'[k]) :
    Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
  obtain ⟨-, ⟨T_d, hd, harity, hn, hlenf, hlayout⟩, -⟩ :=
    Ty.WellFormedL.cons_iff.mp hw
  apply Compat.trans (τ'' := .adt T
    ((List.replicate T_d.lifetimes.length (none : Option Lifetime)).map LftVar.ofOpt) τs)
  · exact .consAdtOld rfl rfl hd (by simp) rfl (fun _ _ => .refl)
      hn rfl hlenf.symm (fun k hk => (hlayout k (by omega) hk).symm) harity.symm
  · apply Compat.symm
    refine .consAdtOld rfl rfl hd (by simp) hlenτ.symm
      (fun j hj => (hargs j (by omega)).symm) hn rfl (by omega) ?_ harity.symm
    intro k hk
    exact (hfields k (by omega)).symm.trans (hlayout k (by omega) (by omega)).symm

/-! ### Shared subtyping preserves well-formedness

`Ty.WellFormed` records, for a constructor application, that its fields are
compatible with the field types its declaration prescribes. Establishing that
for the *target* of a `SharedSubtype-Cons` step needs the compatibility of the
corresponding fields, i.e. `SharedSubtype.toCompat` at a strict sub-derivation —
so preservation and `toCompat` are proved by a single recursion. -/

private theorem ifThenElse_wellFormedL_compat {D : DeclCtx} {Δ : TyVarCtx}
    {s : SymbolicId} {τ₀ τ₁ τ'₀ τ'₁ : Ty}
    (ih₀ : (τ₀.WellFormedL D Δ ↔ τ'₀.WellFormedL D Δ) ∧
      (τ₀.WellFormedL D Δ → Compat D τ₀ τ'₀))
    (ih₁ : (τ₁.WellFormedL D Δ ↔ τ'₁.WellFormedL D Δ) ∧
      (τ₁.WellFormedL D Δ → Compat D τ₁ τ'₁)) :
    ((Ty.ifThenElse s τ₀ τ₁).WellFormedL D Δ ↔
      (Ty.ifThenElse s τ'₀ τ'₁).WellFormedL D Δ) ∧
    ((Ty.ifThenElse s τ₀ τ₁).WellFormedL D Δ →
      Compat D (.ifThenElse s τ₀ τ₁) (.ifThenElse s τ'₀ τ'₁)) := by
  have hw : (Ty.ifThenElse s τ₀ τ₁).WellFormedL D Δ ↔
      (Ty.ifThenElse s τ'₀ τ'₁).WellFormedL D Δ := by
    simp only [Ty.WellFormedL.ifThenElse_iff]
    constructor
    · intro h
      exact ⟨(ih₀.2 h.2.1).symm.trans (h.1.trans (ih₁.2 h.2.2)),
        ih₀.1.mp h.2.1, ih₁.1.mp h.2.2⟩
    · intro h
      exact ⟨(ih₀.2 (ih₀.1.mpr h.2.1)).trans
          (h.1.trans (ih₁.2 (ih₁.1.mpr h.2.2)).symm),
        ih₀.1.mpr h.2.1, ih₁.1.mpr h.2.2⟩
  refine ⟨hw, fun h => ?_⟩
  obtain ⟨h01, h0, h1⟩ := Ty.WellFormedL.ifThenElse_iff.mp h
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
    {Δ : TyVarCtx} {g : Option Lifetime → Option Lifetime} {v₀ v₁ : Ty}
    (hc₀ : v₀.Closed) (hc₁ : v₁.Closed)
    (h : ((v₀.mapOptLifetimes g).WellFormedL D Δ ↔ (v₁.mapOptLifetimes g).WellFormedL D Δ) ∧
      ((v₀.mapOptLifetimes g).WellFormedL D Δ →
        Compat D (v₀.mapOptLifetimes g) (v₁.mapOptLifetimes g))) :
    (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧ (v₀.WellFormedL D Δ → Compat D v₀ v₁) := by
  have hw₀ := Ty.WellFormedL.mapOptLifetimes_iff (Δ := Δ) hD v₀ g hc₀
  have hw₁ := Ty.WellFormedL.mapOptLifetimes_iff (Δ := Δ) hD v₁ g hc₁
  have hm₀ := Ty.LC_mapOptLifetimes g v₀ hc₀
  have hm₁ := Ty.LC_mapOptLifetimes g v₁ hc₁
  refine ⟨hw₀.symm.trans (h.1.trans hw₁), fun hw => ?_⟩
  have hw' := hw₀.mpr hw
  have hw₁' := h.1.mp hw'
  exact Compat.trans
    (Compat.ofShapeRec hw hw' hc₀ hm₀ (Ty.shape_mapOptLifetimes g v₀).symm)
    (Compat.trans (h.2 hw') (Compat.symm (Compat.ofShapeRec (hw₁.mp hw₁') hw₁' hc₁ hm₁
      (Ty.shape_mapOptLifetimes g v₁).symm)))

/-- The function-pointer step of `subtypeBlock_wellFormedL_compat`. -/
private theorem fnPtr_wellFormedL_compat {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {n n' : Nat} {C C' : List LftVarConstraint} {τs τs' : List Ty} {τ τ' : Ty}
    {βs ιs : List Lifetime} (hβ : βs.length = n') (hι : ιs.length = n)
    (hlen : τs.length = τs'.length)
    (hcl : (Ty.fnPtr n C τs τ).Closed) (hcl' : (Ty.fnPtr n' C' τs' τ').Closed)
    (hC : LftVarConstraint.Closed (LftVarConstraint.open (ιs.map some) 0 C))
    (hC' : LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C'))
    (ihargs : ∀ k (hk : k < τs.length),
      ((τs'[k].open (βs.map some)).WellFormedL D Δ ↔
        (τs[k].open (ιs.map some)).WellFormedL D Δ) ∧
      ((τs'[k].open (βs.map some)).WellFormedL D Δ →
        Compat D (τs'[k].open (βs.map some)) (τs[k].open (ιs.map some))))
    (ihret : ((τ.open (ιs.map some)).WellFormedL D Δ ↔
        (τ'.open (βs.map some)).WellFormedL D Δ) ∧
      ((τ.open (ιs.map some)).WellFormedL D Δ →
        Compat D (τ.open (ιs.map some)) (τ'.open (βs.map some)))) :
    ((Ty.fnPtr n C τs τ).WellFormedL D Δ ↔ (Ty.fnPtr n' C' τs' τ').WellFormedL D Δ) ∧
      ((Ty.fnPtr n C τs τ).WellFormedL D Δ →
        Compat D (Ty.fnPtr n C τs τ) (Ty.fnPtr n' C' τs' τ')) := by
  have hCiff : LftVarConstraint.Closed (LftVarConstraint.open (ιs.map some) 0 C) ↔
      LftVarConstraint.Closed (LftVarConstraint.open (βs.map some) 0 C') :=
    ⟨fun _ => hC', fun _ => hC⟩
  have hargs : (∀ v ∈ τs, (v.open (ιs.map some)).WellFormedL D Δ) ↔
      ∀ v ∈ τs', (v.open (βs.map some)).WellFormedL D Δ := by
    constructor
    · intro h w hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
      exact (ihargs i (by omega)).1.mpr (h _ (List.getElem_mem (by omega)))
    · intro h w hw
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw
      exact (ihargs i hi).1.mp (h _ (List.getElem_mem (by omega)))
  rw [Ty.WellFormedL.fnPtr_iff_at hD ιs hι hcl, Ty.WellFormedL.fnPtr_iff_at hD βs hβ hcl']
  refine ⟨and_congr hCiff (and_congr hargs ihret.1), ?_⟩
  rintro ⟨hC₀, hτs, hτ⟩
  refine .fnPtr rfl rfl hι hβ hlen hC₀ hC' (fun k hk => ?_) (ihret.2 hτ)
  have hw' := (ihargs k hk).1.mpr (hτs _ (List.getElem_mem hk))
  exact ((ihargs k hk).2 hw').symm

/-- The well-formedness relation carried by `subtypeBlock_wellFormedL_compat`
    between closed values. -/
private def wfRel (D : DeclCtx) (Δ : TyVarCtx) (a b : Ty) : Prop :=
  a.Closed → b.Closed →
    (a.WellFormedL D Δ ↔ b.WellFormedL D Δ) ∧ (a.WellFormedL D Δ → Compat D a b)

/-- `wfRel` between two constructor values, from compatible layout arguments and
    `wfRel`-related fields. -/
private theorem cons_wfRel {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {T : String}
    {n : Nat} {τs τs' υs υs' : List Ty} (hlenτ : τs.length = τs'.length)
    (hargs : ∀ j (hj : j < τs.length), Compat D τs[j] τs'[j]) (hlenυ : υs.length = υs'.length)
    (ihf : ∀ k (hk : k < υs.length), wfRel D Δ υs[k] υs'[k]) :
    wfRel D Δ (.cons T n τs υs) (.cons T n τs' υs') := by
  intro hc₀ hc₁
  have ihf := fun k hk => ihf k hk (by lcv_close) (by lcv_close)
  have fwd : (Ty.cons T n τs υs).WellFormedL D Δ →
      Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
    intro hw
    exact Compat.cons_of_wellFormedL hw hlenτ hargs hlenυ (fun k hk =>
      (ihf k hk).2 ((Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk)))
  have bwd : (Ty.cons T n τs' υs').WellFormedL D Δ →
      Compat D (.cons T n τs υs) (.cons T n τs' υs') := by
    intro hw
    apply Compat.symm
    refine Compat.cons_of_wellFormedL hw hlenτ.symm
      (fun j hj => (hargs j (by omega)).symm) hlenυ.symm ?_
    intro k hk
    have hwk := (ihf k (by omega)).1.mpr
      ((Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
    exact ((ihf k (by omega)).2 hwk).symm
  exact ⟨⟨fun hw => (Compat.wellFormedL_iff hD (fwd hw) (by lcv_close)).mp hw,
    fun hw => (Compat.wellFormedL_iff hD (bwd hw) (by lcv_close)).mpr hw⟩, fwd⟩

/-- A constructor value and the singleton set of variants made of it: equally
    well formed, and compatible. -/
private theorem consVariants_wfl {D : DeclCtx} {Δ : TyVarCtx} {T : String} {T_d : TypeDecl}
    {n : Nat} {τs υs : List Ty} {V : List (Option (List Ty))} (hd : D.HasTypeDecl T T_d)
    (hV : V.length = T_d.constructors.length) (hn : Variants.lookup V n = some υs)
    (hnone : ∀ n', n' ≠ n → Variants.lookup V n' = none) :
    ((Ty.cons T n τs υs).WellFormedL D Δ ↔ (Ty.variants T τs V).WellFormedL D Δ) ∧
      ((Ty.cons T n τs υs).WellFormedL D Δ → Compat D (.cons T n τs υs) (.variants T τs V)) := by
  have hlk : ∀ n' υs', Variants.lookup V n' = some υs' → n' = n ∧ υs' = υs :=
    fun _ _ h' => Variants.eq_of_lookup_singleton hn hnone h'
  have hnlt : n < T_d.constructors.length := hV ▸ Variants.lt_length_of_lookup hn
  have hlenF : (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) τs).length =
      (T_d.ctor n).fields.length := by
    simp [TypeDecl.fieldTypes, Constructor.types]
  have hiff : (Ty.cons T n τs υs).WellFormedL D Δ ↔ (Ty.variants T τs V).WellFormedL D Δ := by
    rw [Ty.WellFormedL.cons_iff, Ty.WellFormedL.variants_iff]
    constructor
    · rintro ⟨hτ, ⟨T_d', hd', har, -, hlen, hcomp⟩, hυ⟩
      have heq := hd.unique hd'
      subst T_d'
      refine ⟨hτ, ⟨T_d, hd, har, hV.symm, ⟨n, by simp [hn]⟩, fun n' υs' h' => ?_,
        fun n' υs' h' k hk hk' => ?_⟩, fun υs' h' υ hυ' => ?_⟩
      · obtain ⟨rfl, rfl⟩ := hlk n' υs' h'
        rw [← hlenF]
        exact hlen
      · obtain ⟨rfl, rfl⟩ := hlk n' υs' h'
        have hkf : k < (T_d.fieldTypes n' (List.replicate T_d.lifetimes.length none) τs).length :=
          by rw [hlenF]; exact hk'
        have hc := hcomp k hkf hk
        rw [TypeDecl.getElem_fieldTypes hkf hk'] at hc
        exact hc
      · obtain ⟨n', h''⟩ := Variants.exists_lookup_of_mem h'
        obtain ⟨-, rfl⟩ := hlk n' υs' h''
        exact hυ υ hυ'
    · rintro ⟨hτ, ⟨T_d', hd', har, -, hne, hlen, hcomp⟩, hυ⟩
      have heq := hd.unique hd'
      subst T_d'
      refine ⟨hτ, ⟨T_d, hd, har, hnlt, by rw [hlenF]; exact hlen n υs hn,
        fun k hk hk' => ?_⟩, hυ υs (Variants.lookup_mem hn)⟩
      have hkF : k < (T_d.ctor n).fields.length := by rw [← hlenF]; exact hk
      rw [TypeDecl.getElem_fieldTypes hk hkF]
      exact hcomp n υs hn k hk' hkF
  have hcompat : (Ty.cons T n τs υs).WellFormedL D Δ →
      Compat D (.cons T n τs υs) (.variants T τs V) := by
    intro hw
    obtain ⟨-, ⟨T_d', hd', har, -, hlen, hcomp⟩, -⟩ := Ty.WellFormedL.cons_iff.mp hw
    have heq := hd.unique hd'
    subst T_d'
    have hX : Compat D (.cons T n τs υs)
        (.adt T ((List.replicate T_d.lifetimes.length none).map LftVar.ofOpt) τs) :=
      .consAdtOld rfl rfl hd (by simp) rfl (fun _ _ => .refl) hnlt rfl hlen.symm
        (fun k hk => (hcomp k (by omega) hk).symm) har.symm
    have hY : Compat D (.variants T τs V)
        (.adt T ((List.replicate T_d.lifetimes.length none).map LftVar.ofOpt) τs) := by
      refine .variantsAdt rfl rfl hd (by simp) rfl har.symm (fun _ _ => .refl) hV
        ⟨n, by simp [hn]⟩ rfl ?_ ?_
      · intro n' υs' h'
        obtain ⟨rfl, rfl⟩ := hlk n' υs' h'
        rw [← hlenF]
        exact hlen.symm
      · intro n' υs' h' k hk hk'
        obtain ⟨rfl, rfl⟩ := hlk n' υs' h'
        have hkf : k < (T_d.fieldTypes n' (List.replicate T_d.lifetimes.length none) τs).length :=
          by rw [hlenF]; exact hk'
        have hc := hcomp k hkf hk
        rw [TypeDecl.getElem_fieldTypes hkf hk'] at hc
        exact hc.symm
    exact hX.trans hY.symm
  exact ⟨hiff, hcompat⟩

/-- `wfRel` composes along a chain of closed values. -/
private theorem wfRel.trans {D : DeclCtx} {Δ : TyVarCtx} {a b c : Ty}
    (hab : wfRel D Δ a b) (hbc : wfRel D Δ b c) (hb : b.Closed) : wfRel D Δ a c := by
  intro ha hc
  have h₁ := hab ha hb
  have h₂ := hbc hb hc
  exact ⟨h₁.1.trans h₂.1, fun hw => (h₁.2 hw).trans (h₂.2 (h₁.1.mp hw))⟩

/-- The forgettability motive of `subtypeBlock_wellFormedL_compat`: the current
    and promised types of every mutable borrow reachable through loans and
    conditionals are related by `wfRel`. It is hereditary through loans so that
    it travels backwards along regular subtyping (the premise of
    Forgettable-Subtype). -/
private def wfForgetMotive (D : DeclCtx) (Δ : TyVarCtx) : Ty → Prop
  | .mutBorrow _ τ_p τ_c => wfRel D Δ τ_c τ_p
  | .resBorrow _ τ_p _ τ_f => wfRel D Δ τ_p τ_f
  | .mutLoan _ τ => wfForgetMotive D Δ τ
  | .shrLoan _ τ => wfForgetMotive D Δ τ
  | .resLoan _ τ_p τ_c _ τ_f => wfRel D Δ τ_c τ_p ∧ wfForgetMotive D Δ τ_f
  | .ifThenElse _ τ₀ τ₁ => wfForgetMotive D Δ τ₀ ∧ wfForgetMotive D Δ τ₁
  | _ => True

/-- Proven together: the two judgements are mutually defined. The second
    component of the subtyping motive transports `wfForgetMotive` backwards
    along regular subtyping. -/
private theorem subtypeBlock_wellFormedL_compatAux {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} :
    ∀ {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
      (h : SubtypeM D Δ Γ Α m v₀ v₁),
      (fun _ _ m v₀ v₁ _ => wfRel D Δ v₀ v₁ ∧
        (m = .regular → wfForgetMotive D Δ v₁ → wfForgetMotive D Δ v₀)) Γ Α m v₀ v₁ h := by
  refine @SubtypeM.recAll D Δ
      (fun _ _ m v₀ v₁ _ => wfRel D Δ v₀ v₁ ∧
        (m = .regular → wfForgetMotive D Δ v₁ → wfForgetMotive D Δ v₀))
      (fun _ _ _ τ τ' _ => τ.Closed → τ'.Closed →
      (τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ) ∧
        (τ.WellFormedL D Δ → Compat D τ τ'))
      (fun _ _ _ v _ => wfForgetMotive D Δ v)
      ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight
      ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?variants
      ?consVariants ?variantsCons ?variantsAdt ?sharedShrLoanLeft ?sharedBot
      ?sharedMutBorrowDeadRight ?sharedShrBorrowDeadRight
      ?sharedMutLoanRight ?sharedResLoan ?sharedResLoanActivate
      ?covariant ?contravariant ?invariant ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse ?fVariants
  case literalValue =>
      intros; rename_i he₀ he₁
      have hc : Compat D _ _ := .literalValue he₀ he₁
      subst he₀
      refine ⟨fun hc₀ hc₁ => ?_, fun _ _ => trivial⟩
      exact ⟨hc.wellFormedL_iff hD (by lcv_close), fun _ => hc⟩
  case symbolicElim =>
      intros; subst_vars
      exact ⟨fun _ _ => ⟨by simp, fun _ => .symbolic rfl (.refl)⟩, fun _ _ => trivial⟩
  case symbolicSubtype =>
      intros; rename_i he₀ he₁ _ h ih
      subst he₀; subst he₁
      refine ⟨fun hc₀ hc₁ => ?_, fun _ _ => trivial⟩
      have ih := ih.1 (by lcv_close) (by lcv_close)
      exact ⟨by simp, fun _ => .symbolic rfl
        ((ih.2 (by simp)).trans (Compat.symbolic rfl (.refl)).symm)⟩
  case ifThenElse =>
      intros; rename_i he₀ he₁ h₀ h₁ ih₀ ih₁
      subst he₀; subst he₁
      refine ⟨fun hc₀ hc₁ => ?_, fun hm hM => ⟨ih₀.2 hm hM.1, ih₁.2 hm hM.2⟩⟩
      have ih₀ := ih₀.1 (by lcv_close) (by lcv_close)
      have ih₁ := ih₁.1 (by lcv_close) (by lcv_close)
      exact ifThenElse_wellFormedL_compat ih₀ ih₁
  case fSymbolic => intros; subst_vars; trivial
  case fIfThenElse =>
      intros; rename_i hv _ _ ih₀ ih₁
      subst hv
      exact ⟨ih₀, ih₁⟩
  case resLoan =>
      intros; rename_i he₀ he₁ _ _ hsp hsc hsf ihp ihc ihf
      subst he₀; subst he₁
      refine ⟨fun hc₀ hc₁ => ?_, fun hm hM => ⟨fun hc hp => ?_, ihf.2 hm hM.2⟩⟩
      rotate_right
      · have hc' := (SubtypeM.closed_iff hD hsc).mp hc
        have hp' := (SubtypeM.closed_iff hD hsp).mpr hp
        exact ((ihc.1.trans hM.1 hc').trans ihp.1 hp') hc hp
      have ihp := ihp.1 (by lcv_close) (by lcv_close)
      have ihc := ihc.1 (by lcv_close) (by lcv_close)
      have ihf := ihf.1 (by lcv_close) (by lcv_close)
      exact resLoan_wellFormedL_compat
        ⟨ihp.1.symm, fun hw => (ihp.2 (ihp.1.mpr hw)).symm⟩ ihc ihf
  case resBorrow =>
      intros; rename_i he₀ he₁ _ _ hsp hsf ihp ihf
      subst he₀; subst he₁
      refine ⟨fun hc₀ hc₁ => ?_, fun _ hM hp hf => ?_⟩
      rotate_right
      · have hp' := (SubtypeM.closed_iff hD hsp).mp hp
        have hf' := (SubtypeM.closed_iff hD hsf).mpr hf
        exact ((ihp.1.trans hM hp').trans ihf.1 hf') hp hf
      have ihp := ihp.1 (by lcv_close) (by lcv_close)
      have ihf := ihf.1 (by lcv_close) (by lcv_close)
      exact resBorrow_wellFormedL_compat hD (by lcv_close) ihp
        ⟨ihf.1.symm, fun hw => (ihf.2 (ihf.1.mpr hw)).symm⟩
  case resLoanActivate =>
      intros; rename_i he₀ he₁ _ hd hcf hf ih
      subst he₀; subst he₁
      refine ⟨fun hc₀ hc₁ => ?_, fun _ hM => ⟨ih, hM⟩⟩
      have ih := ih (by lcv_close) (by lcv_close)
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro hw
        exact Ty.WellFormedL.mutLoan_iff.mpr
          (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2
      · intro hw
        have hwf := Ty.WellFormedL.mutLoan_iff.mp hw
        have hwc := (Compat.wellFormedL_iff hD hcf (by lcv_close)).mpr hwf
        have hpc := (ih.2 hwc).symm
        exact Ty.WellFormedL.resLoan_iff.mpr
          ⟨hpc, hpc.trans hcf, ih.1.mp hwc, hwc, hwf⟩
      · intro hw
        have hr := Ty.WellFormedL.resLoan_iff.mp hw
        exact .resLoan rfl hr.1 hcf (.trans (hr.1.symm.trans hr.2.1)
          (.symm (.mutLoan rfl (.refl))))
  case resBorrowActivate =>
      intros; rename_i he₀ he₁ _ _
      subst he₀; subst he₁
      refine ⟨fun hc₀ hc₁ => ?_, fun _ hM => hM⟩
      exact ⟨resBorrow_wellFormedL_iff, fun _ => .resBorrow rfl (.refl)⟩
  case resLoanDeadRight =>
      intros; rename_i he₀ he₁ _ _ hpc hcf
      subst he₀; subst he₁
      refine ⟨fun hc₀ hc₁ => ?_, fun _ hM => hM.2⟩
      exact ⟨Compat.wellFormedL_iff hD (.mutLoan rfl (.symm (.resLoan rfl hpc hcf hcf))) (by lcv_close),
        fun _ => .mutLoan rfl (.symm (.resLoan rfl hpc hcf hcf))⟩
  case resBorrowRight =>
      intros; rename_i he₀ he₁
      subst he₀; subst he₁
      refine ⟨fun hc₀ hc₁ => ?_, fun _ hM => hM⟩
      exact ⟨resBorrow_wellFormedL_iff.symm, fun _ => .symm (.resBorrow rfl (.refl))⟩
  case fResLoan =>
      intros; rename_i hv _ _ ihc ihf
      subst hv
      exact ⟨ihc, ihf⟩
  case fResBorrow =>
      intros; rename_i hv _ ih
      subst hv
      exact ih
  case refl =>
      intro _ _ _ _ _ he₀; subst he₀
      exact ⟨fun _ _ => ⟨Iff.rfl, fun _ => .refl⟩, fun _ hM => hM⟩
  case transRule =>
      intro _ _ _ _ _ _ h₀ _ ih₀ ih₁
      refine ⟨fun hc₀ hc₁ => ?_, fun hm hM => ih₀.2 hm (ih₁.2 hm hM)⟩
      have hcm := (SubtypeM.closed_iff hD h₀).mp hc₀
      exact (ih₀.1.trans ih₁.1 hcm) hc₀ hc₁
  case mutBorrow =>
      intro _ _ _ _ _ _ _ _ _ _ _ he0 he1 _ hsp hsc ihp ihc
      subst he0; subst he1
      refine ⟨fun hc₀ hc₁ => ?_, fun _ hM hc hp => ?_⟩
      rotate_right
      · have hc' := (SubtypeM.closed_iff hD hsc).mp hc
        have hp' := (SubtypeM.closed_iff hD hsp).mpr hp
        exact ((ihc.1.trans hM hc').trans ihp.1 hp') hc hp
      have ihp := ihp.1 (by lcv_close) (by lcv_close)
      have ihc := ihc.1 (by lcv_close) (by lcv_close)
      refine ⟨?_, fun hw => ?_⟩
      · simp only [Ty.WellFormedL.mutBorrow_iff]
        constructor
        · intro hw
          have hp' := ihp.1.mpr hw.2.1
          exact ⟨(ihp.2 hp').trans (hw.1.trans (ihc.2 hw.2.2)), hp', ihc.1.mp hw.2.2⟩
        · intro hw
          have hpc := ihp.2 hw.2.1
          have hcc := ihc.2 (ihc.1.mpr hw.2.2)
          exact ⟨hpc.symm.trans (hw.1.trans hcc.symm), ihp.1.mp hw.2.1,
            ihc.1.mpr hw.2.2⟩
      · rw [Ty.WellFormedL.mutBorrow_iff] at hw
        exact .mutBorrow rfl rfl (ihp.2 (ihp.1.mpr hw.2.1)).symm (ihc.2 hw.2.2)
  case shrBorrow =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      refine ⟨fun hc₀ hc₁ => ?_, fun _ _ => trivial⟩
      have ih := ih.1 (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Ty.WellFormedL.shrBorrow_iff] using ih.1,
        fun hw => .shrBorrow rfl rfl (ih.2 (Ty.WellFormedL.shrBorrow_iff.mp hw))⟩
  case mutLoan =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      refine ⟨fun hc₀ hc₁ => ?_, ih.2⟩
      have ih := ih.1 (by lcv_close) (by lcv_close)
      refine ⟨by simpa only [Ty.WellFormedL.mutLoan_iff] using ih.1, fun hw => ?_⟩
      exact .mutLoan rfl ((ih.2 (Ty.WellFormedL.mutLoan_iff.mp hw)).trans
        (Compat.mutLoan rfl (.refl)).symm)
  case shrLoan =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ ih
      subst he0; subst he1
      refine ⟨fun hc₀ hc₁ => ?_, ih.2⟩
      have ih := ih.1 (by lcv_close) (by lcv_close)
      refine ⟨by simpa only [Ty.WellFormedL.shrLoan_iff] using ih.1, fun hw => ?_⟩
      exact .shrLoan rfl ((ih.2 (Ty.WellFormedL.shrLoan_iff.mp hw)).trans
        (Compat.shrLoan rfl .refl).symm)
  case shrLoanSubsumed =>
      /- The target is the inner type itself, so — exactly as in
         `Subtype-SharedLoan-Dead-Left` — the source's shared loan is simply
         dropped by `Compat-SharedLoan`. -/
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ _ ih
      subst he0; subst he1
      refine ⟨fun hc₀ hc₁ => ?_, ih.2⟩
      have ih := ih.1 (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Ty.WellFormedL.shrLoan_iff] using ih.1,
        fun hw => .shrLoan rfl (ih.2 (Ty.WellFormedL.shrLoan_iff.mp hw))⟩
  case box =>
      intro _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      refine ⟨fun hc₀ hc₁ => ?_, fun _ _ => trivial⟩
      have ih := ih.1 (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Ty.WellFormedL.box_iff] using ih.1,
        fun hw => .box rfl rfl (ih.2 (Ty.WellFormedL.box_iff.mp hw))⟩
  case tuple =>
      intro _ _ _ _ _ τs τs' he0 he1 hlen _ ih
      subst he0; subst he1
      refine ⟨fun hc₀ hc₁ => ?_, fun _ _ => trivial⟩
      have ih := fun k hk => (ih k hk).1 (by lcv_close) (by lcv_close)
      refine ⟨?_, fun hw => .tuple rfl rfl hlen (fun i hi =>
        (ih i hi).2 (Ty.WellFormedL.tuple_iff.mp hw τs[i] (List.getElem_mem hi)))⟩
      simp only [Ty.WellFormedL.tuple_iff]
      constructor
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i (by omega)).1.mp (hw τs[i] (List.getElem_mem (by omega)))
      · intro hw w hw'
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hw'
        exact (ih i hi).1.mpr (hw τs'[i] (List.getElem_mem (by omega)))
  case bot =>
      intro _ _ _ _ _ _ _ he0 he1 _ hc _ ihF
      subst he0; subst he1
      refine ⟨fun hc₀ hc₁ => ?_, fun _ _ => ihF⟩
      exact ⟨by simpa only [Ty.WellFormedL.bot_iff]
          using (Compat.wellFormedL_iff hD hc (by lcv_close)).symm,
        fun _ => (Compat.bot rfl hc).symm⟩
  case mutLoanDeadLeft =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ ih
      subst he0; subst he1
      refine ⟨fun hc₀ hc₁ => ?_, ih.2⟩
      have ih := ih.1 (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Ty.WellFormedL.mutLoan_iff] using ih.1,
        fun hw => .mutLoan rfl (ih.2 (Ty.WellFormedL.mutLoan_iff.mp hw))⟩
  case shrLoanDeadLeft =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ ih
      subst he0; subst he1
      refine ⟨fun hc₀ hc₁ => ?_, ih.2⟩
      have ih := ih.1 (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Ty.WellFormedL.shrLoan_iff] using ih.1,
        fun hw => .shrLoan rfl (ih.2 (Ty.WellFormedL.shrLoan_iff.mp hw))⟩
  case mutLoanRightForget =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ ih ihF
      subst he0; subst he1
      refine ⟨fun hc₀ hc₁ => ?_, fun _ _ => ihF⟩
      have ih := ih.1 (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Ty.WellFormedL.mutLoan_iff] using ih.1,
        fun hw => (Compat.mutLoan rfl (ih.2 hw).symm).symm⟩
  case mutLoanRight =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      refine ⟨fun hc₀ hc₁ => ?_, ih.2⟩
      have ih := ih.1 (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Ty.WellFormedL.mutLoan_iff] using ih.1,
        fun hw => (Compat.mutLoan rfl (ih.2 hw).symm).symm⟩
  case shrLoanRight =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ ih
      subst he0; subst he1
      refine ⟨fun hc₀ hc₁ => ?_, ih.2⟩
      have ih := ih.1 (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Ty.WellFormedL.shrLoan_iff] using ih.1,
        fun hw => (Compat.shrLoan rfl (ih.2 hw).symm).symm⟩
  case mutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ _ he0 he1 _ _ _ _ hc ihF
      subst he0; subst he1
      exact ⟨fun hc₀ _ => ⟨Compat.wellFormedL_iff hD hc hc₀, fun _ => hc⟩, fun _ _ => ihF⟩
  case shrBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ he0 he1 _ _ _ hc ihF
      subst he0; subst he1
      exact ⟨fun hc₀ _ => ⟨Compat.wellFormedL_iff hD hc hc₀, fun _ => hc⟩, fun _ _ => ihF⟩
  case adt =>
      intro _ _ _ _ _ T T_d αs αs' τs τs' he0 he1 hd hlenα _ hlenτ _ ih
      subst he0; subst he1
      refine ⟨fun hc₀ hc₁ => ?_, fun _ _ => trivial⟩
      have ih := fun k hk => ih k hk (by lcv_close) (by lcv_close)
      refine ⟨?_, fun hw => .adt rfl rfl hlenα hlenτ (fun j hj =>
        (ih j hj).2 ((Ty.WellFormedL.adt_iff.mp hw).2 _
          (List.getElem_mem hj)))⟩
      simp only [Ty.WellFormedL.adt_iff, List.length_map]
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
      intro _ _ _ _ _ T n τs τs' υs υs' he0 he1 hlenτ hargs hlenυ _ ihf
      subst he0; subst he1
      exact ⟨cons_wfRel hD hlenτ hargs hlenυ (fun k hk => (ihf k hk).1), fun _ _ => trivial⟩
  case consAdt =>
      intro _ _ _ _ _ T T_d n αs' τs τs' υs τf
        he0 he1 hd hlenα hlenτ hargs hn hf hlenυ _ ihf harity
      subst he0; subst he1; subst hf
      refine ⟨fun hc₀ hc₁ => ?_, fun _ _ => trivial⟩
      have hτc' : ∀ v ∈ τs', v.Closed := by
        have h := hc₁
        simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at h
        exact h.2
      have ihf := fun k (hk : k < υs.length) => (ihf k hk).1 (by lcv_close)
        (TypeDecl.fieldTypes_closed hD hd hτc' _ (List.getElem_mem (by omega)))
      have fwd : (Ty.cons T n τs υs).WellFormedL D Δ →
          Compat D (.cons T n τs υs) (.adt T (αs'.map LftVar.ofOpt) τs') := by
        intro hw
        exact .consAdtOld rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ (fun k hk =>
          (ihf k hk).2 ((Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))) harity
      have bwd : (Ty.adt T (αs'.map LftVar.ofOpt) τs').WellFormedL D Δ →
          Compat D (.cons T n τs υs) (.adt T (αs'.map LftVar.ofOpt) τs') := by
        intro hw
        exact .consAdtOld rfl rfl hd hlenα hlenτ hargs hn rfl hlenυ (fun k hk =>
          (ihf k hk).2 ((ihf k hk).1.mpr
            (TypeDecl.fieldTypes_wellFormedL hD hd hw k (by omega) (by lcv_close)))) harity
      exact ⟨⟨fun hw => (Compat.wellFormedL_iff hD (fwd hw) (by lcv_close)).mp hw,
        fun hw => (Compat.wellFormedL_iff hD (bwd hw) (by lcv_close)).mpr hw⟩, fwd⟩
  case adtStruct =>
      intro _ _ _ _ _ T T_d αs τs τs' υs τf
        he0 he1 hd hlenα hone hlenτ hargs hf hlenυ _ ihf harity
      subst he0; subst he1; subst hf
      refine ⟨fun hc₀ hc₁ => ?_, fun _ _ => trivial⟩
      have hτc : ∀ v ∈ τs, v.Closed := by
        have h := hc₀
        simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at h
        exact h.2
      have ihf := fun k (hk : k < (T_d.fieldTypes 0 αs τs).length) => (ihf k hk).1
        (TypeDecl.fieldTypes_closed hD hd hτc _ (List.getElem_mem hk)) (by lcv_close)
      have hn : 0 < T_d.constructors.length := by omega
      have fwd : (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ →
          Compat D (.adt T (αs.map LftVar.ofOpt) τs) (.cons T 0 τs' υs) := by
        intro hw
        apply Compat.symm
        exact .consAdtOld rfl rfl hd hlenα hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hn rfl hlenυ.symm (fun k hk =>
            ((ihf k (by omega)).2
              (TypeDecl.fieldTypes_wellFormedL hD hd hw k (by omega) (by lcv_close))).symm)
          (hlenτ.trans harity)
      have bwd : (Ty.cons T 0 τs' υs).WellFormedL D Δ →
          Compat D (.adt T (αs.map LftVar.ofOpt) τs) (.cons T 0 τs' υs) := by
        intro hw
        apply Compat.symm
        refine .consAdtOld rfl rfl hd hlenα hlenτ.symm
          (fun j hj => (hargs j (by omega)).symm) hn rfl hlenυ.symm ?_ (hlenτ.trans harity)
        intro k hk
        have hwk := (ihf k (by omega)).1.mpr
          ((Ty.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem hk))
        exact ((ihf k (by omega)).2 hwk).symm
      exact ⟨⟨fun hw => (Compat.wellFormedL_iff hD (fwd hw) (by lcv_close)).mp hw,
        fun hw => (Compat.wellFormedL_iff hD (bwd hw) (by lcv_close)).mpr hw⟩, fwd⟩
  case covariant => intro _ _ _ _ _ ih; exact ih.1
  case contravariant =>
      intro _ _ _ _ _ ih hc hc'
      have ih := ih.1 hc' hc
      exact ⟨ih.1.symm, fun hw => (ih.2 (ih.1.mpr hw)).symm⟩
  case invariant => intro _ _ _ _ _ _ ih _; exact ih.1
  case fSubtype =>
      intros; rename_i _ _ ihs ihf
      exact ihs.2 rfl ihf
  case fVar => intros; subst_vars; trivial
  case fBox => intros; subst_vars; trivial
  case fTuple => intros; subst_vars; trivial
  case fLit => intros; subst_vars; trivial
  case fMutBorrow =>
      intros; rename_i hv _ _ ih _
      subst hv
      exact ih.1
  case fShrBorrow => intros; subst_vars; trivial
  case fMutLoan =>
      intros; rename_i hv _ _ ih
      subst hv
      exact ih
  case fShrLoan =>
      intros; rename_i hv _ _ ih
      subst hv
      exact ih
  case fAdt => intros; subst_vars; trivial
  case fCons => intros; subst_vars; trivial
  case fStruct => intros; subst_vars; trivial
  case fBot => intros; subst_vars; trivial
  case fFnPtr => intros; subst_vars; trivial
  case fnPtr =>
      intro Γ Γ_fb _ _ _ _ τ_fn τ'_fn γ _ n n' C C' τs τs' τ τ' βs ιs _ hΓ_fb hv₀ hv₁ hlen hfr hC'
          hΓ'
        _ _ hιlen _ hC hsat _ _ ihargs ihret
      subst hΓ_fb
      unfold Ty.replaceDead at hv₀ hv₁
      have hfn : wfForgetMotive D Δ τ_fn := by
        obtain ⟨_, _, _, rfl⟩ := Ty.eq_fnPtr_of_mapOptLifetimes hv₀
        trivial
      refine ⟨fun hc₀ hc₁ => ?_, fun _ _ => hfn⟩
      refine wellFormedL_compat_of_mapOptLifetimes (g := Γ.replaceDead γ) hD hc₀ hc₁ ?_
      have hm₀ : (Ty.fnPtr n C τs τ).Closed := hv₀ ▸ Ty.LC_mapOptLifetimes _ _ hc₀
      have hm₁ : (Ty.fnPtr n' C' τs' τ').Closed := hv₁ ▸ Ty.LC_mapOptLifetimes _ _ hc₁
      rw [hv₀, hv₁]
      have hγl : (βs.map some).length = n' := by simp [hfr.1]
      have hιl : (ιs.map some).length = n := by simp [hιlen]
      have hc₀' := hm₀
      have hc₁' := hm₁
      simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at hc₀' hc₁'
      have ihargs := fun k (hk : k < τs.length) => (ihargs k hk).1
        (Ty.LC_openLft hγl _ [] (hc₁'.2.1 _ (List.getElem_mem (by omega))))
        (Ty.LC_openLft hιl _ [] (hc₀'.2.1 _ (List.getElem_mem hk)))
      have ihret := ihret.1 (Ty.LC_openLft hιl τ [] hc₀'.2.2) (Ty.LC_openLft hγl τ' [] hc₁'.2.2)
      exact fnPtr_wellFormedL_compat hD hfr.1 hιlen hlen hm₀ hm₁ hC hC' ihargs ihret
  case sharedResLoan =>
      intros; rename_i hsh he₀ he₁ _ _ hp _ _ ihc ihf
      subst he₀; subst he₁; subst hsh
      refine ⟨fun hc₀ hc₁ => ?_, nofun⟩
      have ihc := ihc.1 (by lcv_close) (by lcv_close)
      have ihf := ihf.1 (by lcv_close) (by lcv_close)
      exact resLoan_wellFormedL_compat ⟨Compat.wellFormedL_iff hD hp (by lcv_close), fun _ => hp⟩ ihc ihf
  case sharedResLoanActivate =>
      intros; rename_i hsh he₀ he₁ hd hpc hcf
      subst he₀; subst he₁; subst hsh
      refine ⟨fun hc₀ hc₁ => ?_, nofun⟩
      refine ⟨⟨?_, ?_⟩, ?_⟩
      · intro hw
        exact Ty.WellFormedL.mutLoan_iff.mpr
          (Ty.WellFormedL.resLoan_iff.mp hw).2.2.2.2
      · intro hw
        have hwf := Ty.WellFormedL.mutLoan_iff.mp hw
        have hwc := (Compat.wellFormedL_iff hD hcf (by lcv_close)).mpr hwf
        exact Ty.WellFormedL.resLoan_iff.mpr
          ⟨hpc, hpc.trans hcf, (Compat.wellFormedL_iff hD hpc (by lcv_close)).mpr hwc, hwc, hwf⟩
      · intro hw
        have hr := Ty.WellFormedL.resLoan_iff.mp hw
        exact .resLoan rfl hpc hcf (.trans (hr.1.symm.trans hr.2.1)
          (.symm (.mutLoan rfl (.refl))))
  case sharedBot =>
      intro _ _ _ _ _ _ _ hsh he0 he1 hc
      subst he0; subst he1; subst hsh
      refine ⟨fun hc₀ hc₁ => ?_, nofun⟩
      exact ⟨by simpa only [Ty.WellFormedL.bot_iff] using Compat.wellFormedL_iff hD hc (by lcv_close),
        fun _ => (Compat.bot rfl hc.symm).symm⟩
  case sharedMutBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ _ hsh he0 he1 _ hc
      subst he0; subst he1; subst hsh
      exact ⟨fun hc₀ _ => ⟨Compat.wellFormedL_iff hD hc hc₀, fun _ => hc⟩, nofun⟩
  case sharedShrBorrowDeadRight =>
      intro _ _ _ _ _ _ _ _ hsh he0 he1 _ hc
      subst he0; subst he1; subst hsh
      exact ⟨fun hc₀ _ => ⟨Compat.wellFormedL_iff hD hc hc₀, fun _ => hc⟩, nofun⟩
  case sharedShrLoanLeft =>
      intro _ _ _ _ _ _ _ _ hsh he0 he1 _ ih
      subst he0; subst he1; subst hsh
      refine ⟨fun hc₀ hc₁ => ?_, nofun⟩
      have ih := ih.1 (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Ty.WellFormedL.shrLoan_iff] using ih.1,
        fun hw => .shrLoan rfl (ih.2 (Ty.WellFormedL.shrLoan_iff.mp hw))⟩
  case sharedMutLoanRight =>
      intro _ _ _ _ _ _ _ _ hsh he0 he1 _ ih
      subst he0; subst he1; subst hsh
      refine ⟨fun hc₀ hc₁ => ?_, nofun⟩
      have ih := ih.1 (by lcv_close) (by lcv_close)
      exact ⟨by simpa only [Ty.WellFormedL.mutLoan_iff] using ih.1,
        fun hw => (Compat.mutLoan rfl (ih.2 hw).symm).symm⟩
  case fVariants => intros; subst_vars; trivial
  case variants =>
      intro _ _ _ _ _ T T_d τs τs' V V' _ he0 he1 hd hlenτ harity hτs hVV hV' hne hnone hlenυ _ hσ
        hlen hcomp ih
      subst he0; subst he1; subst hσ
      refine ⟨fun hc₀ hc₁ => ?_, fun _ _ => trivial⟩
      have hc₀' := hc₀
      have hc₁' := hc₁
      simp only [Ty.Closed, Ty.ClosedIn, Variants.closedIn_iff_tys, Tys.LC_iff] at hc₀' hc₁'
      have ih' : ∀ n υs υs', Variants.lookup V n = some υs → Variants.lookup V' n = some υs' →
          ∀ k (hk : k < υs.length) (hk' : k < υs'.length),
            (υs[k].WellFormedL D Δ ↔ υs'[k].WellFormedL D Δ) ∧
              (υs[k].WellFormedL D Δ → Compat D υs[k] υs'[k]) :=
        fun n υs υs' h h' k hk hk' => (ih n υs υs' ⟨h, h'⟩ k hk hk').1
          (hc₀'.2 υs (Variants.lookup_mem h) _ (List.getElem_mem hk))
          (hc₁'.2 υs' (Variants.lookup_mem h') _ (List.getElem_mem hk'))
      have hargsWF : (∀ v ∈ τs, v.WellFormedL D Δ) → ∀ v ∈ τs', v.WellFormedL D Δ := by
        intro h w hw
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hw
        exact (Compat.wellFormedL_iff hD (hτs j (by omega))
          (hc₀'.1 _ (List.getElem_mem (by omega)))).mp (h _ (List.getElem_mem (by omega)))
      have hFF : (∀ v ∈ τs, v.WellFormedL D Δ) → ∀ n k (hk' : k < (T_d.ctor n).fields.length),
          Compat D (Ty.subst (T_d.substParams T_d.emptyLftArgs τs) (T_d.ctor n).fields[k])
            (Ty.subst (T_d.substParams T_d.emptyLftArgs τs') (T_d.ctor n).fields[k]) := by
        intro hw n k hk'
        have hkf : k < (T_d.fieldTypes n T_d.emptyLftArgs τs).length := by
          simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
        have hkf' : k < (T_d.fieldTypes n T_d.emptyLftArgs τs').length := by
          simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
        have hc := TypeDecl.fieldTypes_compat_of_args hD hd (by omega) hlenτ
          (fun v hv => (hw v hv).toLayout (hc₀'.1 v hv))
          (fun v hv => (hargsWF hw v hv).toLayout (hc₁'.1 v hv)) hτs k hkf hkf'
        rwa [TypeDecl.getElem_fieldTypes hkf hk', TypeDecl.getElem_fieldTypes hkf' hk'] at hc
      have hneV' : ∃ n, Variants.lookup V' n ≠ none := by
        obtain ⟨n, hn⟩ := hne
        exact ⟨n, hnone n hn⟩
      have hX : (Ty.variants T τs V).WellFormedL D Δ →
          Compat D (.variants T τs V) (.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) τs') := by
        intro hw
        obtain ⟨hargs, ⟨T_d', hd', -, -, -, hlenF, hcompF⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hw
        have heq := hd.unique hd'
        subst T_d'
        exact .variantsAdt rfl rfl hd (by simp [TypeDecl.emptyLftArgs]) hlenτ harity hτs
          (hVV.trans hV') hne rfl (fun n υs hn => (hlenF n υs hn).symm)
          (fun n υs hn k hk hk' => (hcompF n υs hn k hk hk').symm.trans (hFF hargs n k hk'))
      have hY : (Ty.variants T τs' V').WellFormedL D Δ →
          Compat D (.variants T τs' V') (.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) τs') := by
        intro hw
        obtain ⟨-, ⟨T_d', hd', -, -, -, hlenF, hcompF⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hw
        have heq := hd.unique hd'
        subst T_d'
        exact .variantsAdt rfl rfl hd (by simp [TypeDecl.emptyLftArgs]) rfl harity
          (fun _ _ => .refl) hV' hneV' rfl (fun n υs hn => (hlenF n υs hn).symm)
          (fun n υs hn k hk hk' => (hcompF n υs hn k hk hk').symm)
      have hY₀ : (Ty.variants T τs V).WellFormedL D Δ →
          Compat D (.variants T τs' V') (.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) τs') := by
        intro hw
        obtain ⟨hargs, ⟨T_d', hd', -, -, -, hlenF, hcompF⟩, hυwf⟩ :=
          Ty.WellFormedL.variants_iff.mp hw
        have heq := hd.unique hd'
        subst T_d'
        refine .variantsAdt rfl rfl hd (by simp [TypeDecl.emptyLftArgs]) rfl harity
          (fun _ _ => .refl) hV' hneV' rfl ?_ ?_
        · intro n υs' hn'
          cases hn : Variants.lookup V n with
          | none => exact hlen n υs' ⟨hn, hn'⟩
          | some υs =>
              rw [← hlenυ n υs υs' ⟨hn, hn'⟩]
              exact (hlenF n υs hn).symm
        · intro n υs' hn' k hk hk'
          cases hn : Variants.lookup V n with
          | none => exact (hcomp n υs' ⟨hn, hn'⟩ k hk hk').symm
          | some υs =>
              have hk₀ : k < υs.length := by have := hlenυ n υs υs' ⟨hn, hn'⟩; omega
              have hwk := hυwf υs (Variants.lookup_mem hn) _ (List.getElem_mem hk₀)
              exact ((ih' n υs υs' hn hn' k hk₀ hk).2 hwk).symm.trans
                ((hcompF n υs hn k hk₀ hk').symm.trans (hFF hargs n k hk'))
      have hX₁ : (Ty.variants T τs' V').WellFormedL D Δ →
          Compat D (.variants T τs V) (.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) τs') := by
        intro hw
        obtain ⟨-, ⟨T_d', hd', -, -, -, hlenF, hcompF⟩, hυwf⟩ := Ty.WellFormedL.variants_iff.mp hw
        have heq := hd.unique hd'
        subst T_d'
        refine .variantsAdt rfl rfl hd (by simp [TypeDecl.emptyLftArgs]) hlenτ harity hτs
          (hVV.trans hV') hne rfl ?_ ?_
        · intro n υs hn
          cases hn' : Variants.lookup V' n with
          | none => exact absurd hn' (hnone n (by simp [hn]))
          | some υs' =>
              rw [hlenυ n υs υs' ⟨hn, hn'⟩]
              exact (hlenF n υs' hn').symm
        · intro n υs hn k hk hk'
          cases hn' : Variants.lookup V' n with
          | none => exact absurd hn' (hnone n (by simp [hn]))
          | some υs' =>
              have hk₁ : k < υs'.length := by have := hlenυ n υs υs' ⟨hn, hn'⟩; omega
              have hwk' := hυwf υs' (Variants.lookup_mem hn') _ (List.getElem_mem hk₁)
              have hih := ih' n υs υs' hn hn' k hk hk₁
              exact (hih.2 (hih.1.mpr hwk')).trans (hcompF n υs' hn' k hk₁ hk').symm
      have fwd : (Ty.variants T τs V).WellFormedL D Δ →
          Compat D (.variants T τs V) (.variants T τs' V') := fun hw => (hX hw).trans (hY₀ hw).symm
      exact ⟨⟨fun hw => (Compat.wellFormedL_iff hD (fwd hw) hc₀).mp hw,
        fun hw => (Compat.wellFormedL_iff hD ((hX₁ hw).trans (hY hw).symm) hc₀).mpr hw⟩, fwd⟩
  case consVariants =>
      intro _ _ _ _ _ T T_d n τs υs V he0 he1 hd hV hn hnone
      subst he0; subst he1
      refine ⟨fun hc₀ _ => ?_, fun _ _ => trivial⟩
      obtain ⟨hiff, hcompat⟩ := consVariants_wfl (Δ := Δ) hd hV hn hnone
      exact ⟨⟨fun hw => (Compat.wellFormedL_iff hD (hcompat hw) hc₀).mp hw,
        fun hw => (Compat.wellFormedL_iff hD (hcompat (hiff.mpr hw)) hc₀).mpr hw⟩, hcompat⟩
  case variantsCons =>
      intro _ _ _ _ _ T T_d n τs τs' υs υs' V he0 he1 hd hV hlenτ hargs hn hnone hlenυ _ ihf
      subst he0; subst he1
      refine ⟨fun hc₀ hc₁ => ?_, fun _ _ => trivial⟩
      obtain ⟨hiff, hcompat⟩ := consVariants_wfl (Δ := Δ) (τs := τs) hd hV hn hnone
      have hc₀' := hc₀
      simp only [Ty.Closed, Ty.ClosedIn, Variants.closedIn_iff_tys] at hc₀'
      have hcm : (Ty.cons T n τs υs).Closed := by
        simp only [Ty.Closed, Ty.ClosedIn]
        exact ⟨hc₀'.1, hc₀'.2 υs (Variants.lookup_mem hn)⟩
      have hr := cons_wfRel hD hlenτ hargs hlenυ (fun k hk => (ihf k hk).1) hcm hc₁
      exact ⟨hiff.symm.trans hr.1,
        fun hw => (hcompat (hiff.mpr hw)).symm.trans (hr.2 (hiff.mpr hw))⟩
  case variantsAdt =>
      intro _ _ _ _ _ T T_d αs' τs τs' V _ he0 he1 hd hlenα hlenτ harity hargs hV hne hσ hlenυ _ ihf
      subst he0; subst he1; subst hσ
      refine ⟨fun hc₀ hc₁ => ?_, fun _ _ => trivial⟩
      have hc₀' := hc₀
      simp only [Ty.Closed, Ty.ClosedIn, Variants.closedIn_iff_tys] at hc₀'
      have hτc' : ∀ v ∈ τs', v.Closed := by
        have h := hc₁
        simp only [Ty.Closed, Ty.ClosedIn, Tys.LC_iff] at h
        exact h.2
      have ihf := fun n υs (hn : Variants.lookup V n = some υs) k (hk : k < υs.length)
          (hk' : k < (T_d.ctor n).fields.length) =>
        (ihf n υs hn k hk hk').1
          (Tys.LC_iff.mp (hc₀'.2 υs (Variants.lookup_mem hn)) _ (List.getElem_mem hk))
          (TypeDecl.subst_field_closed hD hd hτc' hk')
      have fwd : (Ty.variants T τs V).WellFormedL D Δ →
          Compat D (.variants T τs V) (.adt T (αs'.map LftVar.ofOpt) τs') := by
        intro hw
        exact .variantsAdt rfl rfl hd hlenα hlenτ harity hargs hV hne rfl hlenυ
          (fun n υs hn k hk hk' => (ihf n υs hn k hk hk').2
            ((Ty.WellFormedL.variants_iff.mp hw).2.2 υs (Variants.lookup_mem hn) _
              (List.getElem_mem hk)))
      have bwd : (Ty.adt T (αs'.map LftVar.ofOpt) τs').WellFormedL D Δ →
          Compat D (.variants T τs V) (.adt T (αs'.map LftVar.ofOpt) τs') := by
        intro hw
        refine .variantsAdt rfl rfl hd hlenα hlenτ harity hargs hV hne rfl hlenυ
          (fun n υs hn k hk hk' => ?_)
        have hkf' : k < (T_d.fieldTypes n αs' τs').length := by
          simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
        have hF := TypeDecl.fieldTypes_wellFormedL hD hd hw k hkf' (Tys.LC_iff.mpr hτc')
        rw [TypeDecl.getElem_fieldTypes hkf' hk'] at hF
        exact (ihf n υs hn k hk hk').2 ((ihf n υs hn k hk hk').1.mpr hF)
      exact ⟨⟨fun hw => (Compat.wellFormedL_iff hD (fwd hw) hc₀).mp hw,
        fun hw => (Compat.wellFormedL_iff hD (bwd hw) hc₀).mpr hw⟩, fwd⟩

/-- Proven together: the two judgements are mutually defined. -/
private theorem subtypeBlock_wellFormedL_compat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
    (h : SubtypeM D Δ Γ Α m v₀ v₁) : v₀.Closed → v₁.Closed →
      (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧ (v₀.WellFormedL D Δ → Compat D v₀ v₁) :=
  (subtypeBlock_wellFormedL_compatAux hD h).1

/-- **Subtyping (in both modes) preserves well-formedness, and a subtyping derivation
between well-formed values is a compatibility** (closed world). -/
theorem SubtypeM.wellFormedL_compat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
    (h : SubtypeM D Δ Γ Α m v₀ v₁) (hc : v₀.Closed := by lcv_close) :
    (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧
      (v₀.WellFormedL D Δ → Compat D v₀ v₁) :=
  subtypeBlock_wellFormedL_compat hD h hc ((h.closed_iff hD).mp hc)

/-- **Subtyping (in both modes) preserves well-formedness** (closed world). -/
theorem SubtypeM.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
    (h : SubtypeM D Δ Γ Α m v₀ v₁) (hc : v₀.Closed := by lcv_close) :
    v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ :=
  (h.wellFormedL_compat hD hc).1

/-- **Shared subtyping preserves well-formedness, and a shared-subtyping
derivation between well-formed values is a compatibility** (closed world).

The preservation half is an equivalence because `SharedSubtype-Adt` compares its
type arguments at a *variance*, so a contravariant argument is related in the
opposite direction. Closedness of the source is needed: for a type with a
dangling bound lifetime, the rigid `Compat-Refl` borrows inside a function
pointer can make one side well formed and not the other. -/
theorem SharedSubtype.wellFormedL_compat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Ty} (h : SharedSubtype D Δ Γ v₀ v₁)
    (hc : v₀.Closed := by lcv_close) :
    (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧
      (v₀.WellFormedL D Δ → Compat D v₀ v₁) :=
  subtypeBlock_wellFormedL_compat hD h hc ((h.closed_iff hD).mp hc)

/-- **Subtyping preserves well-formedness, and a subtyping derivation between
well-formed values is a compatibility** (closed world). -/
theorem Subtype.wellFormedL_compat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    (h : Subtype D Δ Γ Α v₀ v₁) (hc : v₀.Closed := by lcv_close) :
    (v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ) ∧
      (v₀.WellFormedL D Δ → Compat D v₀ v₁) :=
  subtypeBlock_wellFormedL_compat hD h hc ((h.closed_iff hD).mp hc)

/-- **Shared subtyping preserves well-formedness** (closed world). -/
theorem SharedSubtype.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Ty} (h : SharedSubtype D Δ Γ v₀ v₁)
    (hc : v₀.Closed := by lcv_close) :
    v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ :=
  (h.wellFormedL_compat hD hc).1

/-- **Variance-indexed shared subtyping preserves well-formedness** (closed
    world). -/
theorem SharedSubtypeV.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Ty}
    (h : SharedSubtypeV D Δ Γ p τ τ') (hc : τ.Closed := by lcv_close) :
    τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ := by
  cases h with
  | covariant h => exact h.wellFormedL_iff hD hc
  | contravariant h => exact (h.wellFormedL_iff hD ((h.closed_iff hD).mpr hc)).symm
  | invariant h _ => exact h.wellFormedL_iff hD hc

/-- Subtyping implies compatibility. Only the *source* needs to be well formed
    (and closed): subtyping preserves well-formedness. -/
theorem SubtypeM.toCompatRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
    (h : SubtypeM D Δ Γ Α m v₀ v₁) (h₀ : v₀.WellFormedL D Δ)
    (hc : v₀.Closed := by lcv_close) : Compat D v₀ v₁ :=
  (h.wellFormedL_compat hD hc).2 h₀

/-- Shared subtyping implies compatibility. Only the *source* needs to be well
    formed (and closed): shared subtyping preserves well-formedness. -/
theorem SharedSubtype.toCompatRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Ty}
    (h : SharedSubtype D Δ Γ v₀ v₁) (h₀ : v₀.WellFormedL D Δ)
    (hc : v₀.Closed := by lcv_close) :
    Compat D v₀ v₁ :=
  (h.wellFormedL_compat hD hc).2 h₀

/-- `Subtype.toCompat` read from the *target*. -/
theorem SubtypeM.toCompatRec_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
    (h : SubtypeM D Δ Γ Α m v₀ v₁) (h₁ : v₁.WellFormedL D Δ)
    (hc : v₁.Closed := by lcv_close) : Compat D v₀ v₁ :=
  have hc₀ := (h.closed_iff hD).mpr hc
  (h.wellFormedL_compat hD hc₀).2 ((h.wellFormedL_compat hD hc₀).1.mpr h₁)

/-- `SharedSubtype.toCompat` read from the *target*: preservation is an
    equivalence, so either endpoint's well-formedness will do. -/
theorem SharedSubtype.toCompatRec_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Ty}
    (h : SharedSubtype D Δ Γ v₀ v₁) (h₁ : v₁.WellFormedL D Δ)
    (hc : v₁.Closed := by lcv_close) :
    Compat D v₀ v₁ :=
  have hc₀ := (h.closed_iff hD).mpr hc
  (h.wellFormedL_compat hD hc₀).2 ((h.wellFormedL_compat hD hc₀).1.mpr h₁)

/-- **Subtyping preserves well-formedness** (closed world). -/
theorem Subtype.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    (h : Subtype D Δ Γ Α v₀ v₁) (hc : v₀.Closed := by lcv_close) :
    v₀.WellFormedL D Δ ↔ v₁.WellFormedL D Δ :=
  (h.wellFormedL_compat hD hc).1

/-- **Variance-indexed subtyping preserves well-formedness** (closed world). -/
theorem SubtypeV.wellFormedL_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Ty}
    (h : SubtypeV D Δ Γ p τ τ') (hc : τ.Closed := by lcv_close) :
    τ.WellFormedL D Δ ↔ τ'.WellFormedL D Δ := by
  cases h with
  | covariant h => exact h.wellFormedL_iff hD hc
  | contravariant h => exact (h.wellFormedL_iff hD ((h.closed_iff hD).mpr hc)).symm
  | invariant h _ => exact h.wellFormedL_iff hD hc

/-- Subtyping implies compatibility. Only the *source* needs to be well formed
    (and closed): subtyping preserves well-formedness. -/
theorem Subtype.toCompatRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₀ : v₀.WellFormedL D Δ)
    (hc : v₀.Closed := by lcv_close) : Compat D v₀ v₁ :=
  (h.wellFormedL_compat hD hc).2 h₀

/-- `Subtype.toCompat` read from the *target*. -/
theorem Subtype.toCompatRec_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₁ : v₁.WellFormedL D Δ)
    (hc : v₁.Closed := by lcv_close) : Compat D v₀ v₁ :=
  have hc₀ := (h.closed_iff hD).mpr hc
  (h.wellFormedL_compat hD hc₀).2 ((h.wellFormedL_compat hD hc₀).1.mpr h₁)

/-! ### Well-formed layouts

`Ty.WellFormedLayout` is the closed part of `Ty.WellFormedL`. Compatibility and
(shared) subtyping relate closed types to closed types
(`Compat.closed_iff`, `SharedSubtype.closed_iff`, `Subtype.closed_iff`), so they
preserve well-formed layouts outright. -/

/-- **`Compat` preserves well-formed layouts.** -/
theorem Compat.wellFormedLayout_iff {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {τ τ' : Ty} (h : Compat D τ τ') :
    τ.WellFormedLayout D Δ ↔ τ'.WellFormedLayout D Δ := by
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have hc := hw.closed τ
    exact Ty.WellFormedLayout.iff_closed_L.mpr
      ⟨(h.closed_iff hD).mp hc, (h.wellFormedL_iff hD hc).mp hw.toL⟩
  · have hc := (h.closed_iff hD).mpr (hw.closed τ')
    exact Ty.WellFormedLayout.iff_closed_L.mpr ⟨hc, (h.wellFormedL_iff hD hc).mpr hw.toL⟩

/-- **Subtyping (in both modes) preserves well-formed layouts.** -/
theorem SubtypeM.wellFormedLayout_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
    (h : SubtypeM D Δ Γ Α m v₀ v₁) :
    v₀.WellFormedLayout D Δ ↔ v₁.WellFormedLayout D Δ := by
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have hc := hw.closed v₀
    exact Ty.WellFormedLayout.iff_closed_L.mpr
      ⟨(h.closed_iff hD).mp hc, (h.wellFormedL_iff hD hc).mp hw.toL⟩
  · have hc := (h.closed_iff hD).mpr (hw.closed v₁)
    exact Ty.WellFormedLayout.iff_closed_L.mpr ⟨hc, (h.wellFormedL_iff hD hc).mpr hw.toL⟩

/-- **Shared subtyping preserves well-formed layouts.** -/
theorem SharedSubtype.wellFormedLayout_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Ty} (h : SharedSubtype D Δ Γ v₀ v₁) :
    v₀.WellFormedLayout D Δ ↔ v₁.WellFormedLayout D Δ := by
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have hc := hw.closed v₀
    exact Ty.WellFormedLayout.iff_closed_L.mpr
      ⟨(h.closed_iff hD).mp hc, (h.wellFormedL_iff hD hc).mp hw.toL⟩
  · have hc := (h.closed_iff hD).mpr (hw.closed v₁)
    exact Ty.WellFormedLayout.iff_closed_L.mpr ⟨hc, (h.wellFormedL_iff hD hc).mpr hw.toL⟩

/-- **Subtyping preserves well-formed layouts.** -/
theorem Subtype.wellFormedLayout_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    (h : Subtype D Δ Γ Α v₀ v₁) :
    v₀.WellFormedLayout D Δ ↔ v₁.WellFormedLayout D Δ := by
  refine ⟨fun hw => ?_, fun hw => ?_⟩
  · have hc := hw.closed v₀
    exact Ty.WellFormedLayout.iff_closed_L.mpr
      ⟨(h.closed_iff hD).mp hc, (h.wellFormedL_iff hD hc).mp hw.toL⟩
  · have hc := (h.closed_iff hD).mpr (hw.closed v₁)
    exact Ty.WellFormedLayout.iff_closed_L.mpr ⟨hc, (h.wellFormedL_iff hD hc).mpr hw.toL⟩

/-- **Variance-indexed subtyping (in both modes) preserves well-formed layouts.** -/
theorem SubtypeMV.wellFormedLayout_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {m : SubtypeMode} {p : Variance} {τ τ' : Ty}
    (h : SubtypeMV D Δ Γ m p τ τ') :
    τ.WellFormedLayout D Δ ↔ τ'.WellFormedLayout D Δ := by
  cases h with
  | covariant h => exact h.wellFormedLayout_iff hD
  | contravariant h => exact (h.wellFormedLayout_iff hD).symm
  | invariant h _ => exact h.wellFormedLayout_iff hD

/-- **Variance-indexed shared subtyping preserves well-formed layouts.** -/
theorem SharedSubtypeV.wellFormedLayout_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Ty}
    (h : SharedSubtypeV D Δ Γ p τ τ') :
    τ.WellFormedLayout D Δ ↔ τ'.WellFormedLayout D Δ := by
  cases h with
  | covariant h => exact h.wellFormedLayout_iff hD
  | contravariant h => exact (h.wellFormedLayout_iff hD).symm
  | invariant h _ => exact h.wellFormedLayout_iff hD

/-- **Variance-indexed subtyping preserves well-formed layouts.** -/
theorem SubtypeV.wellFormedLayout_iff {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance} {τ τ' : Ty}
    (h : SubtypeV D Δ Γ p τ τ') :
    τ.WellFormedLayout D Δ ↔ τ'.WellFormedLayout D Δ := by
  cases h with
  | covariant h => exact h.wellFormedLayout_iff hD
  | contravariant h => exact (h.wellFormedLayout_iff hD).symm
  | invariant h _ => exact h.wellFormedLayout_iff hD

/-- Subtyping from a well-formed source is a compatibility. -/
theorem SubtypeM.toCompat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
    (h : SubtypeM D Δ Γ Α m v₀ v₁) (h₀ : v₀.WellFormed D Δ) : Compat D v₀ v₁ :=
  h.toCompatRec hD h₀.toL (h₀.closed v₀)

/-- Shared subtyping from a well-formed source is a compatibility. -/
theorem SharedSubtype.toCompat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Ty}
    (h : SharedSubtype D Δ Γ v₀ v₁) (h₀ : v₀.WellFormed D Δ) :
    Compat D v₀ v₁ :=
  h.toCompatRec hD h₀.toL (h₀.closed v₀)

/-- Subtyping to a well-formed target is a compatibility. -/
theorem SubtypeM.toCompat_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {m : SubtypeMode} {v₀ v₁ : Ty}
    (h : SubtypeM D Δ Γ Α m v₀ v₁) (h₁ : v₁.WellFormed D Δ) : Compat D v₀ v₁ :=
  h.toCompatRec_target hD h₁.toL (h₁.closed v₁)

/-- Shared subtyping to a well-formed target is a compatibility. -/
theorem SharedSubtype.toCompat_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {v₀ v₁ : Ty}
    (h : SharedSubtype D Δ Γ v₀ v₁) (h₁ : v₁.WellFormed D Δ) :
    Compat D v₀ v₁ :=
  h.toCompatRec_target hD h₁.toL (h₁.closed v₁)

/-- Subtyping from a well-formed source is a compatibility. -/
theorem Subtype.toCompat {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₀ : v₀.WellFormed D Δ) : Compat D v₀ v₁ :=
  h.toCompatRec hD h₀.toL (h₀.closed v₀)

/-- Subtyping to a well-formed target is a compatibility. -/
theorem Subtype.toCompat_target {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Ty}
    (h : Subtype D Δ Γ Α v₀ v₁) (h₁ : v₁.WellFormed D Δ) : Compat D v₀ v₁ :=
  h.toCompatRec_target hD h₁.toL (h₁.closed v₁)

end BorrowCheck.BC

end
