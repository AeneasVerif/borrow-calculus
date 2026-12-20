module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveArlCases
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveArlAdt
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.ViewUpdate.ViewUpdate
public import BorrowCheck.BC.Proofs.FieldPath
public import BorrowCheck.BC.Proofs.FillEmptyField
public import BorrowCheck.BC.Proofs.DeadRightAlongF

/-!
# `M`'s image through the loan types and ADT types of `u`'s future type (rounds 25–26, 30)

Walk branch (b) of `Env.exitLiveWalkNorm`, residue ARL-NS-LOAN (`reports/bc3-w3-r24.md` §3,
`reports/bc3-w3-r25.md`, `reports/bc3-w3-r26.md`): `M` sits at a structural path `R` of the
given-back value `v` of an activated reserved loan `u` whose future type `τ_f` has, at a prefix of
`M`'s image path, a node without a structural head. A structural source passes a mutable loan
type (Subtype-MutableLoan-Right, or -RightForget at a dead region, where `kill(Γ, ρ) = Γ`), a
shared loan type (Subtype-SharedLoan-Right, the index extended by the loan's region), a reserved
loan type (Subtype-ReservedLoan-Right, into the mutable loan type of its future type) or a
reserved-borrow type (Subtype-ReservedBorrow-Right, into the mutable borrow type it reverses)
without changing the context and without consuming a path element; and (round 30) an unfolded
constructor of the source passes an ADT type into its instantiated field types (Subtype-Cons-Adt,
same context and index). `BC.Ty.ArlPathAt` is the path through those transparent layers;
`BC.SubtypeTF.arlTop_inv` inverts the re-check
`mut_loan γ σ ≤ X` of `u` along `M`'s path through them (`BC.SubtypeTF.ArlTopRes`): `M`'s image
is a structural head, with the re-check rebuilt for any replacement of `M` below it; or the
source's node at a prefix ends the descent by a node judgement (`BC.SubtypeTF.ArlPreJ`:
Subtype-Bot, or RightForget at a region not dead), with the same rebuild and the index reached
(covered by the structural index unless a shared loan type was passed, `BC.Ty.ArlHasShr`); or
the whole loan does so after -Right layers (`BC.SubtypeTF.ArlLoanLevel`). The descent never
stops (round 30: the former ADT stop `ArlStop` continues into the field type). No rule,
invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- Proof-only: `τ` reads `u` at `P` through structural heads (as `Ty.StructAt`), through
    the loan types a structural source passes by a -Right rule without consuming a path element
    (mutable and shared loan types: their content; a reserved loan type: the mutable loan type of
    its future type; a reserved-borrow type: the mutable borrow type it reverses), and (round 30)
    through an ADT type into the instantiated field type of a constructor without existentials
    (Subtype-Cons-Adt: an unfolded constructor of the source below the ADT type). -/
inductive Ty.ArlPathAt (D : DeclCtx) : Ty → PathElems → Ty → Prop
  | nil {τ : Ty} : Ty.ArlPathAt D τ [] τ
  | box {τ u : Ty} {P : PathElems} :
      Ty.ArlPathAt D τ P u → Ty.ArlPathAt D (.box τ) (.deref :: P) u
  | tuple {τs : List Ty} {i : Nat} {τ u : Ty} {P : PathElems} :
      τs[i]? = some τ → Ty.ArlPathAt D τ P u → Ty.ArlPathAt D (.tuple τs) (.field i :: P) u
  | cons {T : String} {n : Nat} {τs υs : List Ty} {k : Nat} {υ u : Ty} {P : PathElems} :
      υs[k]? = some υ → Ty.ArlPathAt D υ P u →
      Ty.ArlPathAt D (.cons T n τs υs) (.field k :: P) u
  | mutBorrow {α : Option LftVar} {τ_p τ_c u : Ty} {P : PathElems} :
      Ty.ArlPathAt D τ_c P u → Ty.ArlPathAt D (.mutBorrow α τ_p τ_c) (.deref :: P) u
  | mutLoan {ρ : Option LftVar} {τ u : Ty} {P : PathElems} :
      Ty.ArlPathAt D τ P u → Ty.ArlPathAt D (.mutLoan ρ τ) P u
  | shrLoan {ρ : Option LftVar} {τ u : Ty} {P : PathElems} :
      Ty.ArlPathAt D τ P u → Ty.ArlPathAt D (.shrLoan ρ τ) P u
  | resLoan {α β : Option LftVar} {τ_p τ_c τ_f u : Ty} {P : PathElems} :
      Ty.ArlPathAt D (.mutLoan β τ_f) P u → Ty.ArlPathAt D (.resLoan α τ_p τ_c β τ_f) P u
  | resBorrow {α β : Option LftVar} {τ_p τ_f u : Ty} {P : PathElems} :
      Ty.ArlPathAt D (.mutBorrow β τ_f τ_p) P u → Ty.ArlPathAt D (.resBorrow α τ_p β τ_f) P u
  | consAdt {T : String} {T_d : TypeDecl} {n k : Nat} {αs : List (Option Lifetime)}
      {τs : List Ty} {F u : Ty} {P : PathElems} :
      D.HasTypeDecl T T_d → T_d.ctorExists n = [] → (T_d.fieldTypes n αs τs)[k]? = some F →
      Ty.ArlPathAt D F P u → Ty.ArlPathAt D (.adt T (αs.map LftVar.ofOpt) τs) (.field k :: P) u
  /-- Round m638B: a field of a present variant of a set of variants (Subtype-Cons-Variants: an
      unfolded constructor of the source below the set of variants). -/
  | variants {T : String} {τs : List Ty} {V : List (Option (List Ty))} {m k : Nat}
      {υs : List Ty} {υ u : Ty} {P : PathElems} :
      Variants.lookup V m = some υs → υs[k]? = some υ → Ty.ArlPathAt D υ P u →
      Ty.ArlPathAt D (.variants T τs V) (.field k :: P) u

namespace Ty.ArlPathAt

theorem of_structAt {D : DeclCtx} {τ u : Ty} {P : PathElems} (h : Ty.StructAt τ P u) :
    Ty.ArlPathAt D τ P u := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih => exact .tuple hget ih
  | cons hget _ ih => exact .cons hget ih
  | mutBorrow _ ih => exact .mutBorrow ih

theorem append {D : DeclCtx} {τ m u : Ty} {P₁ P₂ : PathElems}
    (h₁ : Ty.ArlPathAt D τ P₁ m) (h₂ : Ty.ArlPathAt D m P₂ u) :
    Ty.ArlPathAt D τ (P₁ ++ P₂) u := by
  induction h₁ with
  | nil => exact h₂
  | box _ ih => exact .box (ih h₂)
  | tuple hget _ ih => exact .tuple hget (ih h₂)
  | cons hget _ ih => exact .cons hget (ih h₂)
  | mutBorrow _ ih => exact .mutBorrow (ih h₂)
  | mutLoan _ ih => exact .mutLoan (ih h₂)
  | shrLoan _ ih => exact .shrLoan (ih h₂)
  | resLoan _ ih => exact .resLoan (ih h₂)
  | resBorrow _ ih => exact .resBorrow (ih h₂)
  | consAdt hd hex hF _ ih => exact .consAdt hd hex hF (ih h₂)
  | variants hl hk _ ih => exact .variants hl hk (ih h₂)

/-- One step after a transparent descent, then a transparent path. -/
theorem stepWith {D : DeclCtx} {τ τ₀ τu t : Ty} {e : PathElem} {P : PathElems}
    (h₀ : Ty.ArlPathAt D τ [] τ₀)
    (h₁ : ∀ {Q t'}, Ty.ArlPathAt D τu Q t' → Ty.ArlPathAt D τ₀ (e :: Q) t')
    (h₂ : Ty.ArlPathAt D τu P t) : Ty.ArlPathAt D τ (e :: P) t := by
  simpa only [List.nil_append] using h₀.append (h₁ h₂)

/-- One structural step after a transparent descent, then a transparent path. -/
theorem step {D : DeclCtx} {τ τ₀ τu t : Ty} {e : PathElem} {P : PathElems}
    (h₀ : Ty.ArlPathAt D τ [] τ₀) (h₁ : Ty.StructAt τ₀ [e] τu)
    (h₂ : Ty.ArlPathAt D τu P t) : Ty.ArlPathAt D τ (e :: P) t := by
  have h := h₀.append ((Ty.ArlPathAt.of_structAt (D := D) h₁).append h₂)
  simpa only [List.nil_append, List.singleton_append] using h

/-- An instantiated field type of a constructor without existentials names only lifetimes of
    the ADT type. -/
theorem fieldType_lifetimes_subset {T : String} {T_d : TypeDecl} {n k : Nat}
    {αs : List (Option Lifetime)} {τs : List Ty} {F : Ty}
    (hF : (T_d.fieldTypes n αs τs)[k]? = some F) :
    F.lifetimes ⊆ (Ty.adt T (αs.map LftVar.ofOpt) τs).lifetimes := by
  intro x hx
  apply LLBCA.BC.Ty.cons_fieldTypes_lifetimes_subset (T := T) (c := n)
  simp only [Ty.lifetimes]
  exact (mem_foldl_union _ _ _ _).mpr (.inr ⟨F, List.mem_of_getElem? hF, hx⟩)

theorem lifetimes_subset {D : DeclCtx} {τ u : Ty} {P : PathElems}
    (h : Ty.ArlPathAt D τ P u) : u.lifetimes ⊆ τ.lifetimes := by
  induction h with
  | nil => exact Finset.Subset.refl _
  | box _ ih => simpa only [Ty.lifetimes] using ih
  | @tuple τs i τ u P hget _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes]
      exact (mem_foldl_union _ _ _ _).mpr (.inr ⟨τ, List.mem_of_getElem? hget, hx⟩)
  | @cons T n τs υs k υ u P hget _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes]
      exact (mem_foldl_union _ _ _ _).mpr (.inr ⟨υ, List.mem_of_getElem? hget, hx⟩)
  | mutBorrow _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | mutLoan _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | shrLoan _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | resLoan _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
      rcases hx with hx | hx
      · exact .inl (.inr hx)
      · exact .inr hx
  | resBorrow _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
      tauto
  | consAdt _ _ hF _ ih => exact ih.trans (fieldType_lifetimes_subset hF)
  | @variants T τs V m k υs υ u P hl hk _ ih =>
      exact ih.trans fun x hx => Ty.mem_lifetimes_variants.mpr
        ⟨υs, Variants.lookup_mem hl, υ, List.mem_of_getElem? hk, hx⟩

theorem wellFormed {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed) {τ u : Ty}
    {P : PathElems} (h : Ty.ArlPathAt D τ P u) : τ.WellFormed D Δ → u.WellFormed D Δ := by
  induction h with
  | nil => exact id
  | box _ ih => exact fun hw => ih (Ty.WellFormed.box_iff.mp hw)
  | tuple hget _ ih =>
      exact fun hw => ih (Ty.WellFormed.tuple_iff.mp hw _ (List.mem_of_getElem? hget))
  | cons hget _ ih =>
      exact fun hw => ih ((Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.mem_of_getElem? hget))
  | mutBorrow _ ih => exact fun hw => ih (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1
  | mutLoan _ ih => exact fun hw => ih (Ty.WellFormed.mutLoan_iff.mp hw).1
  | shrLoan _ ih => exact fun hw => ih (Ty.WellFormed.shrLoan_iff.mp hw).1
  | resLoan _ ih =>
      intro hw
      obtain ⟨-, -, -, -, hf, -, hβ⟩ := Ty.WellFormed.resLoan_iff.mp hw
      exact ih (Ty.WellFormed.mutLoan_iff.mpr ⟨hf, hβ⟩)
  | resBorrow _ ih =>
      intro hw
      obtain ⟨hc, hp, hf, -, hβ⟩ := Ty.WellFormed.resBorrow_iff.mp hw
      exact ih (Ty.WellFormed.mutBorrow_iff.mpr ⟨hc.symm, hf, hp, hβ⟩)
  | consAdt hd _ hF _ ih =>
      intro hw
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hF
      exact ih (TypeDecl.fieldTypes_wellFormed hD hd hw _ hk)
  | variants hl hk _ ih =>
      intro hw
      obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hk
      exact ih ((Ty.WellFormed.variants_inv hw).2 _ _ hl _ hk')

end Ty.ArlPathAt

/-- Proof-only: the heads where the transparent descent of a structural source arrives and
    continues or finds `M`'s image: a structural head (a reserved-borrow type is passed into the
    mutable borrow type it reverses, Subtype-ReservedBorrow-Right). -/
def Ty.ArlHead (t : Ty) : Prop :=
  t.StructHead

/-- Proof-only: the node where the transparent descent of a structural source continues into an
    instantiated field type: an ADT type (Subtype-Cons-Adt); round m638B: or into a field of a
    present variant: a set of variants (Subtype-Cons-Variants). -/
def Ty.ArlStopNode (t : Ty) : Prop :=
  (∃ T αs τs, t = .adt T αs τs) ∨ ∃ T τs V, t = .variants T τs V

/-- Proof-only: the transparent path along a prefix of `P` passes a shared loan type (whose
    Subtype-SharedLoan-Right extends the index by the loan's region). -/
def Ty.ArlHasShr (D : DeclCtx) (τ : Ty) (P : PathElems) : Prop :=
  ∃ P₁ P₂ ρ τ', P = P₁ ++ P₂ ∧ Ty.ArlPathAt D τ P₁ (.shrLoan ρ τ')

/-- Proof-only: **the node judgements that end the descent at a prefix** (the source's node `u`
    against the target's node `t`): Subtype-Bot at a `⊥`, Subtype-MutableLoan-RightForget at a
    mutable loan type whose region is not dead (the content in `kill(Γ, ρ)`, `u` forgettable
    inside), or (round m4, #25 of `reports/bc3-inv-deadright.md`, unifying w1's
    `ArlPreJDR_fwv`) Subtype-MutableBorrow/SharedBorrow-Dead-Right: `t` a borrow type with a dead
    region, `u` forgettable and compatible with it. -/
def SubtypeTF.ArlPreJ (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (u t : Ty) :
    Prop :=
  (∃ A, t = .bot A ∧ SubtypeTF D Δ Γ Α u t) ∨
    (∃ (ρ : Option Lifetime) (τ' : Ty), t = .mutLoan (LftVar.ofOpt ρ) τ' ∧ ¬ LftDead Γ ρ ∧
      SubtypeTF D Δ (Γ.killOpt ρ) Α u τ' ∧ Forgettable D Δ Γ Α true u) ∨
    (((∃ (α : Option Lifetime) (τ_p τ_c : Ty), t = .mutBorrow α τ_p τ_c ∧ LftDead Γ α) ∨
      (∃ (α : Option Lifetime) (τ' : Ty), t = .shrBorrow α τ' ∧ LftDead Γ α)) ∧
      Forgettable D Δ Γ Α false u ∧ Compat D u t)

namespace Ty.ArlHasShr

theorem lift {D : DeclCtx} {τ X : Ty} {P : PathElems} (h : Ty.ArlHasShr D τ P)
    (hpath : ∀ {Q t}, Ty.ArlPathAt D τ Q t → Ty.ArlPathAt D X Q t) :
    Ty.ArlHasShr D X P := by
  obtain ⟨P₁, P₂, ρ, τ', hP, hp⟩ := h
  exact ⟨P₁, P₂, ρ, τ', hP, hpath hp⟩

theorem nil_any {D : DeclCtx} {τ : Ty} {P : PathElems} (h : Ty.ArlHasShr D τ []) :
    Ty.ArlHasShr D τ P := by
  obtain ⟨P₁, P₂, ρ, τ', hP, hp⟩ := h
  obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp hP.symm
  exact ⟨[], P, ρ, τ', rfl, hp⟩

theorem stepWith {D : DeclCtx} {τ τ₀ τu : Ty} {e : PathElem} {P : PathElems}
    (h₀ : Ty.ArlPathAt D τ [] τ₀)
    (h₁ : ∀ {Q t'}, Ty.ArlPathAt D τu Q t' → Ty.ArlPathAt D τ₀ (e :: Q) t')
    (h : Ty.ArlHasShr D τu P) : Ty.ArlHasShr D τ (e :: P) := by
  obtain ⟨P₁, P₂, ρ, τ', hP, hp⟩ := h
  exact ⟨e :: P₁, P₂, ρ, τ', by rw [hP]; rfl, h₀.stepWith h₁ hp⟩

theorem append {D : DeclCtx} {τ : Ty} {P₁ P₂ : PathElems} (h : Ty.ArlHasShr D τ P₁) :
    Ty.ArlHasShr D τ (P₁ ++ P₂) := by
  obtain ⟨Q₁, Q₂, ρ, τ', rfl, hp⟩ := h
  exact ⟨Q₁, Q₂ ++ P₂, ρ, τ', by rw [List.append_assoc], hp⟩

end Ty.ArlHasShr

/-- The cover preorder is transitive. -/
theorem AlphaRetarget.trans_arlLoan {Γ : LftCtx} {Α Α' Α'' : LftSet}
    (h : AlphaRetarget Γ Α Α') (h' : AlphaRetarget Γ Α' Α'') : AlphaRetarget Γ Α Α'' := by
  intro β hβ
  rcases h β hβ with hdead | ⟨γ, hγ, hβγ⟩
  · exact .inl hdead
  · rcases h' γ hγ with hdeadγ | ⟨δ, hδ, hγδ⟩
    · exact .inl (hdeadγ.leDead hβγ)
    · exact .inr ⟨δ, hδ, hβγ.trans hγδ⟩

/-- The structural index of one step then a path. -/
theorem Ty.alphaS_cons_arlLoan {Γ : LftCtx} {Α : LftSet} {σ σ₀ : Ty} {e : PathElem}
    {P : PathElems} (h₁ : Ty.StructAt σ [e] σ₀) :
    Ty.alphaS Γ Α σ (e :: P) = Ty.alphaS Γ (Ty.alphaS Γ Α σ [e]) σ₀ P := by
  cases h₁ with
  | box h =>
      cases h
      simp only [Ty.alphaS]
  | tuple hget h =>
      cases h
      simp only [Ty.alphaS, hget]
  | cons hget h =>
      cases h
      simp only [Ty.alphaS, hget]
  | mutBorrow h =>
      cases h
      simp only [Ty.alphaS]

/-- The structural index along a path is monotone in the cover preorder. -/
theorem AlphaRetarget.alphaS_arlLoan {Γ : LftCtx} {σ u : Ty} {P : PathElems}
    (h : Ty.StructAt σ P u) :
    ∀ {Α₀ Α : LftSet}, AlphaRetarget Γ Α₀ Α →
      AlphaRetarget Γ (Ty.alphaS Γ Α₀ σ P) (Ty.alphaS Γ Α σ P) := by
  induction h with
  | nil =>
      intro Α₀ Α hr
      simpa only [Ty.alphaS] using hr
  | box _ ih =>
      intro Α₀ Α hr
      simpa only [Ty.alphaS] using ih hr
  | tuple hget _ ih =>
      intro Α₀ Α hr
      simpa only [Ty.alphaS, hget] using ih hr
  | cons hget _ ih =>
      intro Α₀ Α hr
      simpa only [Ty.alphaS, hget] using ih hr
  | mutBorrow _ ih =>
      intro Α₀ Α hr
      simpa only [Ty.alphaS] using ih hr.filterLe

/-- Proof-only: the members of the index `Α'` reached by the descent are below a member of the
    start index `Α`, or below a lifetime of the target `τ` (the region of a shared loan type). -/
def LftSet.ArlBound (Γ : LftCtx) (Α : LftSet) (τ : Ty) (Α' : LftSet) : Prop :=
  ∀ γ ∈ Α', ∃ δ, LftLe Γ γ δ ∧ (δ ∈ Α ∨ ∀ z, δ = some z → z ∈ τ.lifetimes)

namespace LftSet.ArlBound

theorem refl {Γ : LftCtx} {Α : LftSet} {τ : Ty} : LftSet.ArlBound Γ Α τ Α :=
  fun γ hγ => ⟨γ, .reflOld rfl, .inl hγ⟩

theorem mono {Γ : LftCtx} {Α Α' : LftSet} {τ τ' : Ty} (h : LftSet.ArlBound Γ Α τ Α')
    (hs : τ.lifetimes ⊆ τ'.lifetimes) : LftSet.ArlBound Γ Α τ' Α' := by
  intro γ hγ
  obtain ⟨δ, hle, hδ⟩ := h γ hγ
  refine ⟨δ, hle, ?_⟩
  rcases hδ with hδ | hδ
  · exact .inl hδ
  · exact .inr fun z hz => hs (hδ z hz)

theorem trans {Γ : LftCtx} {Α Α₁ Α₂ : LftSet} {τ τ₁ : Ty} (h₁ : LftSet.ArlBound Γ Α τ Α₁)
    (h₂ : LftSet.ArlBound Γ Α₁ τ₁ Α₂) (hs : τ₁.lifetimes ⊆ τ.lifetimes) :
    LftSet.ArlBound Γ Α τ Α₂ := by
  intro γ hγ
  obtain ⟨δ₁, hle₁, hδ₁⟩ := h₂ γ hγ
  rcases hδ₁ with hδ₁ | hδ₁
  · obtain ⟨δ, hle, hδ⟩ := h₁ δ₁ hδ₁
    exact ⟨δ, .trans hle₁ hle, hδ⟩
  · exact ⟨δ₁, hle₁, .inr fun z hz => hs (hδ₁ z hz)⟩

theorem insert_shrLoan {Γ : LftCtx} {Α : LftSet} {ρ : Option Lifetime} {τ' : Ty} :
    LftSet.ArlBound Γ Α (.shrLoan (LftVar.ofOpt ρ) τ') (insert ρ Α) := by
  intro γ hγ
  rcases Finset.mem_insert.mp hγ with rfl | hγ
  · refine ⟨γ, .reflOld rfl, .inr fun z hz => ?_⟩
    subst hz
    simp [Ty.lifetimes]
  · exact ⟨γ, .reflOld rfl, .inl hγ⟩

theorem of_alphaS {Γ : LftCtx} {Α : LftSet} {τ σ : Ty} {Q : PathElems} :
    LftSet.ArlBound Γ Α τ (Ty.alphaS Γ Α σ Q) := by
  intro γ hγ
  obtain ⟨δ, hδ, hle⟩ := Ty.alphaS_le_arlCases Α σ Q γ hγ
  exact ⟨δ, hle, .inl hδ⟩

end LftSet.ArlBound

/-- Proof-only: the outcome of peeling a target `τ` for a structural source `σ` (no path element
    consumed): a head (`Ty.ArlHead`) or an ADT type (`Ty.ArlStopNode`, entered by
    Subtype-Cons-Adt), or a node judgement ending the descent (`SubtypeTF.ArlPreJ`), each with the
    index reached (bounded; covered by the start index unless a shared loan type was passed) and
    the rebuild for any replacement of `σ`. -/
def SubtypeTF.ArlPeelRes (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (σ τ : Ty) :
    Prop :=
  (∃ τ₀ Α₀, Ty.ArlPathAt D τ [] τ₀ ∧ (τ₀.ArlHead ∨ τ₀.ArlStopNode) ∧
      SubtypeTF D Δ Γ Α₀ σ τ₀ ∧ LftSet.ArlBound Γ Α τ Α₀ ∧
      (AlphaRetarget Γ Α₀ Α ∨ Ty.ArlHasShr D τ []) ∧
      ∀ σ', SubtypeTF D Δ Γ Α₀ σ' τ₀ → SubtypeTF D Δ Γ Α σ' τ) ∨
    ∃ τ₀ Α₀, Ty.ArlPathAt D τ [] τ₀ ∧ SubtypeTF.ArlPreJ D Δ Γ Α₀ σ τ₀ ∧
      (AlphaRetarget Γ Α₀ Α ∨ Ty.ArlHasShr D τ []) ∧
      ∀ σ', SubtypeTF D Δ Γ Α₀ σ' τ₀ → SubtypeTF D Δ Γ Α σ' τ

/-- `SubtypeTF.ArlPeelRes` through a -Right layer of the target. -/
theorem SubtypeTF.ArlPeelRes.lift {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α' : LftSet}
    {σ τ' : Ty} (h : SubtypeTF.ArlPeelRes D Δ Γ Α' σ τ') {Α : LftSet} {τ : Ty}
    (hpath : ∀ {Q t}, Ty.ArlPathAt D τ' Q t → Ty.ArlPathAt D τ Q t)
    (hbound : ∀ {B}, LftSet.ArlBound Γ Α' τ' B → LftSet.ArlBound Γ Α τ B)
    (hidx : ∀ {B}, (AlphaRetarget Γ B Α' ∨ Ty.ArlHasShr D τ' []) →
      (AlphaRetarget Γ B Α ∨ Ty.ArlHasShr D τ []))
    (hreb : ∀ {σ'}, SubtypeTF D Δ Γ Α' σ' τ' → SubtypeTF D Δ Γ Α σ' τ) :
    SubtypeTF.ArlPeelRes D Δ Γ Α σ τ := by
  rcases h with ⟨τ₀, Α₀, hp, hh, hs, hb, hi, hr⟩ | ⟨τ₀, Α₀, hp, hj, hi, hr⟩
  · exact .inl ⟨τ₀, Α₀, hpath hp, hh, hs, hbound hb, hidx hi, fun σ' h' => hreb (hr σ' h')⟩
  · exact .inr ⟨τ₀, Α₀, hpath hp, hj, hidx hi, fun σ' h' => hreb (hr σ' h')⟩

/-- A structural head is not shaped as a shared borrow. -/
theorem Ty.StructHead.shape_ne_shrBorrow_arl {σ : Ty} (h : σ.StructHead) {α : Option LftVar}
    {τ : Ty} : σ.shape ≠ (Ty.shrBorrow α τ).shape := by
  cases σ with
  | box | tuple | cons | mutBorrow => simp [Ty.shape]
  | _ => simp [Ty.StructHead] at h

/-- The transparent descent of a structural source `σ ≤ τ` to the first head or ADT type of `τ`
    (no path element consumed), with the rebuild of the subtyping for any replacement of `σ`; or a
    node judgement ending the descent (Subtype-Bot, RightForget at a region not dead). By recursion
    on the size of `τ`. -/
theorem SubtypeTF.arlPeel {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (n : Nat) {Α : LftSet} {σ τ : Ty}, τ.size < n → σ.StructHead →
      SubtypeTF D Δ Γ Α σ τ → SubtypeTF.ArlPeelRes D Δ Γ Α σ τ := by
  intro n
  induction n with
  | zero =>
      intro Α σ τ hn
      exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
      intro Α σ τ hn hσ h
      by_cases hτ : τ.ArlHead ∨ τ.ArlStopNode
      · exact .inl ⟨τ, Α, .nil, hτ, h, LftSet.ArlBound.refl, .inl AlphaRetarget.same,
          fun _ h' => h'⟩
      have hmono : ∀ {ρ : Option LftVar} {τ' : Ty} {B},
          LftSet.ArlBound Γ Α τ' B → LftSet.ArlBound Γ Α (.mutLoan ρ τ') B := fun hb =>
        hb.mono fun x hx => by
          simp only [Ty.lifetimes, Finset.mem_union]
          exact .inr hx
      cases h with
      | refl he =>
          subst he
          exact absurd (.inl hσ) hτ
      | literalValue h0 _ =>
          subst h0
          exact hσ.elim
      | symbolicElim h0 _ =>
          subst h0
          exact hσ.elim
      | symbolicSubtype h0 _ _ =>
          subst h0
          exact hσ.elim
      | ifThenElse h0 _ _ _ =>
          subst h0
          exact hσ.elim
      | symbolicLeft h0 _ =>
          subst h0
          exact hσ.elim
      | mutBorrow _ h1 =>
          subst h1
          exact absurd (.inl trivial) hτ
      | shrBorrow h0 =>
          subst h0
          exact hσ.elim
      | variants h0 | variantsAdt h0 | adtVariants h0 | variantsStruct h0 | variantsCons h0 =>
          subst h0
          exact hσ.elim
      | consVariants _ h1 =>
          subst h1
          exact absurd (.inr (.inr ⟨_, _, _, rfl⟩)) hτ
      | mutLoan h0 =>
          subst h0
          exact hσ.elim
      | shrLoan h0 =>
          subst h0
          exact hσ.elim
      | resLoan h0 =>
          subst h0
          exact hσ.elim
      | resBorrow h0 =>
          subst h0
          exact hσ.elim
      | resLoanLeft h0 =>
          subst h0
          exact hσ.elim
      | resBorrowLeft h0 =>
          subst h0
          exact hσ.elim
      | @resLoanRight _ _ _ _ α β τ_p τ_c τ_f h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
          subst h1
          simp only [LftVar.monadLift_eq_ofOpt] at hsub hn ⊢
          have hlt : Ty.size (.mutLoan (LftVar.ofOpt β) τ_f) < n := by
            simp only [Ty.size] at hn ⊢
            omega
          refine (ih hlt hσ hsub).lift .resLoan (fun hb => hb.mono fun x hx => ?_)
            (fun hi => hi.imp id fun hs => hs.lift .resLoan)
            (fun h' => .resLoanRight (α := α) (β := β)
              (by simp only [LftVar.monadLift_eq_ofOpt]) hd hc₁ hc₂
              (by simpa only [LftVar.monadLift_eq_ofOpt] using h') hw₁ hw₂)
          simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
          rcases hx with hx | hx
          · exact .inl (.inr hx)
          · exact .inr hx
      | @resBorrowRight _ _ _ _ α β τ_p τ_f h1 hsub hwτ =>
          subst h1
          exact .inl ⟨_, Α, .resBorrow .nil, .inl trivial, hsub, LftSet.ArlBound.refl,
            .inl AlphaRetarget.same, fun _ h' => .resBorrowRight rfl h' hwτ⟩
      | shrLoanSubsumed h0 =>
          subst h0
          exact hσ.elim
      | box _ h1 =>
          subst h1
          exact absurd (.inl trivial) hτ
      | tuple _ h1 =>
          subst h1
          exact absurd (.inl trivial) hτ
      | @bot _ _ _ _ _ A h0 h1 hf hc hwA =>
          subst h0 h1
          exact .inr ⟨_, Α, .nil, .inl ⟨A, rfl, .bot rfl rfl hf hc hwA⟩,
            .inl AlphaRetarget.same, fun _ h' => h'⟩
      | mutLoanDeadLeft h0 =>
          subst h0
          exact hσ.elim
      | shrLoanDeadLeft h0 =>
          subst h0
          exact hσ.elim
      | @mutLoanRightForget _ _ _ _ ρ _ τ' h0 h1 hsub hf =>
          subst h0 h1
          have hlt : τ'.size < n := by
            simp only [Ty.size] at hn
            omega
          by_cases hρ : LftDead Γ ρ
          · rw [LftCtx.kill_eq_of_dead hρ] at hsub
            exact (ih hlt hσ hsub).lift .mutLoan hmono
              (fun hi => hi.imp id fun hs => hs.lift .mutLoan) (.mutLoanRight rfl rfl)
          · exact .inr ⟨_, Α, .nil,
              .inr (.inl ⟨ρ, τ', by simp only [LftVar.monadLift_eq_ofOpt], hρ, hsub, hf⟩),
              .inl AlphaRetarget.same, fun _ h' => h'⟩
      | @mutLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
          subst h0 h1
          have hlt : τ'.size < n := by
            simp only [Ty.size] at hn
            omega
          exact (ih hlt hσ hsub).lift .mutLoan hmono
            (fun hi => hi.imp id fun hs => hs.lift .mutLoan) (.mutLoanRight rfl rfl)
      | @shrLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
          subst h0 h1
          have hlt : τ'.size < n := by
            simp only [Ty.size] at hn
            omega
          refine (ih hlt hσ hsub).lift .shrLoan (fun hb => ?_)
            (fun _ => .inr ⟨[], [], _, _, rfl, .nil⟩) (.shrLoanRight rfl rfl)
          refine LftSet.ArlBound.trans ?_ hb fun x hx => ?_
          · simpa only [LftVar.monadLift_eq_ofOpt] using
              (LftSet.ArlBound.insert_shrLoan (Γ := Γ) (Α := Α) (ρ := ρ) (τ' := τ'))
          · simp only [Ty.lifetimes, Finset.mem_union]
            exact .inr hx
      | adt h0 =>
          subst h0
          exact hσ.elim
      | cons _ h1 =>
          subst h1
          exact absurd (.inl trivial) hτ
      | consAdt _ _ h1 =>
          subst h1
          exact absurd (.inr (.inl ⟨_, _, _, rfl⟩)) hτ
      | adtStruct _ h0 =>
          subst h0
          exact hσ.elim
      | adtStructAdt _ h0 =>
          subst h0
          exact hσ.elim
      | mutBorrowDeadRight h1 =>
          subst h1
          exact absurd (.inl trivial) hτ
      | shrBorrowDeadRight h1 _ _ hc =>
          subst h1
          exact absurd hc.toShape (Ty.StructHead.shape_ne_shrBorrow_arl hσ)
      | fnPtr h0 =>
          subst h0
          exact hσ.elim

/-- Proof-only: the outcome of the transparent descent along a structural path `P` of the
    source: `M`'s image `t` (a head), the subtyping of `M`'s node below it at an index bounded by
    `Α` and `τ`, and the rebuild for any replacement below the image. -/
def SubtypeTF.ArlFound (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (σ τ : Ty)
    (P : PathElems) (u : Ty) : Prop :=
  ∃ t Α', Ty.ArlPathAt D τ P t ∧ t.ArlHead ∧ SubtypeTF D Δ Γ Α' u t ∧
    LftSet.ArlBound Γ Α τ Α' ∧
    ∀ w σ', Ty.ReplaceAt σ P u w σ' → SubtypeTF D Δ Γ Α' w t → SubtypeTF D Δ Γ Α σ' τ

/-- Proof-only: the descent along a structural path `P` of the source ends at a prefix `P₁` by a
    node judgement (`SubtypeTF.ArlPreJ`) of the source's node `u₁` there against the target's node
    `t`; the index reached is covered by the structural index of `P₁` unless a shared loan type was
    passed; and the rebuild for any replacement of `u₁`. -/
def SubtypeTF.ArlPre (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (σ τ : Ty)
    (P : PathElems) : Prop :=
  ∃ P₁ P₂ u₁ t Α', P = P₁ ++ P₂ ∧ Ty.StructAt σ P₁ u₁ ∧ Ty.ArlPathAt D τ P₁ t ∧
    SubtypeTF.ArlPreJ D Δ Γ Α' u₁ t ∧
    (AlphaRetarget Γ Α' (Ty.alphaS Γ Α σ P₁) ∨ Ty.ArlHasShr D τ P₁) ∧
    ∀ w σ', Ty.ReplaceAt σ P₁ u₁ w σ' → SubtypeTF D Δ Γ Α' w t → SubtypeTF D Δ Γ Α σ' τ

/-- A structural path one element at a time. -/
theorem Ty.StructAt.cons_arlLoan {σ σ₀ u : Ty} {e : PathElem} {P : PathElems}
    (h₁ : Ty.StructAt σ [e] σ₀) (h₂ : Ty.StructAt σ₀ P u) : Ty.StructAt σ (e :: P) u := by
  cases h₁ with
  | box h =>
      cases h
      exact .box h₂
  | tuple hget h =>
      cases h
      exact .tuple hget h₂
  | cons hget h =>
      cases h
      exact .cons hget h₂
  | mutBorrow h =>
      cases h
      exact .mutBorrow h₂

/-- The empty-path outcome of a peel as a descent outcome. -/
theorem SubtypeTF.ArlPre.of_peel {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α Α₀ : LftSet}
    {σ τ τ₀ : Ty} {P : PathElems} (hp : Ty.ArlPathAt D τ [] τ₀)
    (hj : SubtypeTF.ArlPreJ D Δ Γ Α₀ σ τ₀) (hi : AlphaRetarget Γ Α₀ Α ∨ Ty.ArlHasShr D τ [])
    (hr : ∀ σ', SubtypeTF D Δ Γ Α₀ σ' τ₀ → SubtypeTF D Δ Γ Α σ' τ) :
    SubtypeTF.ArlPre D Δ Γ Α σ τ P := by
  refine ⟨[], P, σ, τ₀, Α₀, rfl, .nil, hp, hj, ?_, fun w σ' hr' hw => ?_⟩
  · rcases hi with hi | hi
    · left
      simpa only [Ty.alphaS] using hi
    · exact .inr hi
  · cases hr'
    exact hr w hw

/-- **Inverting a structural source below an ADT type** (trans-free): only Subtype-Cons-Adt, so
    the source is an unfolded constructor without existentials whose fields are below the
    instantiated field types, and any fields below them rebuild the subtyping. -/
theorem SubtypeTF.structHead_adt_inv_arlLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {σ : Ty} {T' : String} {αs : List (Option LftVar)} {τs' : List Ty}
    (hσ : σ.StructHead) (h : SubtypeTF D Δ Γ Α σ (.adt T' αs τs')) :
    ∃ (n : Nat) (τs υs : List Ty) (T_d : TypeDecl) (αs' : List (Option Lifetime)),
      σ = .cons T' n τs υs ∧ D.HasTypeDecl T' T_d ∧ αs = αs'.map LftVar.ofOpt ∧
      T_d.ctorExists n = [] ∧
      (∀ (k : Nat) (υ F : Ty), υs[k]? = some υ → (T_d.fieldTypes n αs' τs')[k]? = some F →
        SubtypeTF D Δ Γ Α υ F) ∧
      (∀ (k : Nat) (υ : Ty), υs[k]? = some υ →
        ∃ F, (T_d.fieldTypes n αs' τs')[k]? = some F) ∧
      ∀ υs' : List Ty, υs'.length = υs.length →
        (∀ (k : Nat) (υ F : Ty), υs'[k]? = some υ →
          (T_d.fieldTypes n αs' τs')[k]? = some F → SubtypeTF D Δ Γ Α υ F) →
        SubtypeTF D Δ Γ Α (.cons T' n τs υs') (.adt T' αs τs') := by
  generalize ht : Ty.adt T' αs τs' = t at h
  cases h with
  | refl he =>
      subst he ht
      exact hσ.elim
  | consAdt hlτ h0 h1 hd hl hlenτ hc hw hn hex hf hlenυ hall =>
      subst h0 h1
      simp only [Ty.adt.injEq] at ht
      obtain ⟨rfl, rfl, rfl⟩ := ht
      refine ⟨_, _, _, _, _, rfl, hd, rfl, hex, fun k υ F hυ hF => ?_, fun k υ hυ => ?_,
        fun υs' hl' hall' => ?_⟩
      · obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hυ
        obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hF
        subst hf
        exact hall k hk
      · obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp hυ
        subst hf
        exact ⟨_, List.getElem?_eq_getElem (by omega)⟩
      · subst hf
        exact .consAdt hlτ rfl rfl hd hl hlenτ hc hw hn hex rfl (by omega) fun k hk =>
          hall' k _ _ (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem (by omega))
  | _ => simp_all [Ty.StructHead]

/-- Round m638B: **inverting a structural source below a set of variants** (trans-free): only
    Subtype-Cons-Variants, so the source is an unfolded constructor whose variant is present in
    the target, its fields below the variant's. -/
theorem SubtypeTF.structHead_variants_inv_arlLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {σ : Ty} {T' : String} {τs' : List Ty} {V' : List (Option (List Ty))}
    (hσ : σ.StructHead) (h : SubtypeTF D Δ Γ Α σ (.variants T' τs' V')) :
    ∃ (n : Nat) (τs υs υs' : List Ty), σ = .cons T' n τs υs ∧
      Subtype D Δ Γ Α σ (.variants T' τs' V') ∧ Variants.lookup V' n = some υs' ∧
      ∃ hlen : υs.length = υs'.length,
        ∀ k (hk : k < υs.length), SubtypeTF D Δ Γ Α υs[k] (υs'[k]'(hlen ▸ hk)) := by
  generalize ht : Ty.variants T' τs' V' = t at h
  cases h with
  | refl he =>
      subst he ht
      exact hσ.elim
  | consVariants h0 h1 hcore hlk hlen hall =>
      subst h0 h1
      simp only [Ty.variants.injEq] at ht
      obtain ⟨rfl, rfl, rfl⟩ := ht
      exact ⟨_, _, _, _, rfl, hcore, hlk, hlen, hall⟩
  | _ => simp_all [Ty.StructHead]

/-- The child of a structural source's step below a head or an ADT type of the target: its
    target node one step down (a structural child, or an instantiated field type), the subtyping
    at the structural index, and the rebuild of the step; or (round m4, #27 of
    `reports/bc3-inv-deadright.md`: the step is a mutable borrow related to the target only by
    Subtype-MutableBorrow-Dead-Right, whose contents are not compared) the node judgement
    `SubtypeTF.ArlPreJ` (Dead-Right) of the source node itself. Round m638B: below a set of
    variants (Subtype-Cons-Variants), the field of the constructor's variant; the rebuild needs
    the declarations' well-formedness (`BC.Subtype.cons_variants_fields`). -/
theorem SubtypeTF.arlChild_step {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {σ σ₀ τ₀ : Ty}
    {e : PathElem} {Α₀ : LftSet} (hD : D.WellFormed) (hσ : σ.StructHead)
    (hwf : σ.WellFormed D Δ)
    (h₁ : Ty.StructAt σ [e] σ₀) (hh : τ₀.ArlHead ∨ τ₀.ArlStopNode)
    (hs : SubtypeTF D Δ Γ Α₀ σ τ₀) :
    (∃ τu, (∀ {Q t}, Ty.ArlPathAt D τu Q t → Ty.ArlPathAt D τ₀ (e :: Q) t) ∧
      τu.lifetimes ⊆ τ₀.lifetimes ∧
      SubtypeTF D Δ Γ (Ty.alphaS Γ Α₀ σ [e]) σ₀ τu ∧
      ∀ σ₀' σ', Ty.ReplaceAt σ [e] σ₀ σ₀' σ' →
        SubtypeTF D Δ Γ (Ty.alphaS Γ Α₀ σ [e]) σ₀' τu → SubtypeTF D Δ Γ Α₀ σ' τ₀) ∨
      SubtypeTF.ArlPreJ D Δ Γ Α₀ σ τ₀ := by
  rcases hh with hh | ⟨T', αs, τs', rfl⟩ | ⟨T', τs', V', rfl⟩
  · rcases SubtypeTF.structPath_inv h₁ hwf hs with ⟨τu, hstu, hsu, hru⟩ |
        ⟨Q₁, e', Q₂, τ₁, hQ, hst₁, hn⟩ | hdr
    rotate_right
    · obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, hQ, hσ₁, hτ₁, hodr⟩ := hdr
      cases Q₁ with
      | cons x Q₁' =>
          simp only [List.cons_append, List.cons.injEq, List.nil_eq, List.append_eq_nil_iff,
            reduceCtorEq, and_false] at hQ
      | nil =>
          cases hσ₁
          cases hτ₁
          simp only [Ty.alphaS] at hodr
          obtain ⟨hf, hc⟩ := SubtypeTF.DeadRightAlongF.node hwf hs hodr
          exact .inr (.inr (.inr ⟨.inl ⟨β, τ'_p, τ'_c, rfl, hodr.1⟩, hf, hc⟩))
    · refine .inl ⟨τu, fun h => ?_, (Ty.ArlPathAt.of_structAt (D := D) hstu).lifetimes_subset,
        hsu, hru⟩
      simpa only [List.singleton_append] using (Ty.ArlPathAt.of_structAt (D := D) hstu).append h
    · exfalso
      cases Q₁ with
      | nil =>
          cases hst₁
          exact hn hh
      | cons x Q₁' =>
          simp only [List.cons_append, List.cons.injEq, List.nil_eq, List.append_eq_nil_iff,
            reduceCtorEq, and_false] at hQ
  · obtain ⟨n, τs, υs, T_d, αs', rfl, hd, rfl, hex, hall, hlen, hreb⟩ :=
      SubtypeTF.structHead_adt_inv_arlLoan hσ hs
    cases h₁ with
    | @cons _ _ _ _ k υ _ _ hget h₂ =>
        have hυ : σ₀ = υ := by
          cases h₂
          rfl
        subst hυ
        obtain ⟨F, hF⟩ := hlen k σ₀ hget
        have hα : Ty.alphaS Γ Α₀ (.cons T' n τs υs) [.field k] = Α₀ := by
          simp only [Ty.alphaS, hget]
        have hsu : SubtypeTF D Δ Γ (Ty.alphaS Γ Α₀ (.cons T' n τs υs) [.field k]) σ₀ F := by
          rw [hα]
          exact hall k σ₀ F hget hF
        refine .inl ⟨F, fun h => .consAdt hd hex hF h,
          Ty.ArlPathAt.fieldType_lifetimes_subset hF, hsu, fun σ₀' σ' hr hw => ?_⟩
        rw [hα] at hw
        cases hr with
        | cons hg hr' =>
            rw [hget] at hg
            cases hg
            cases hr'
            obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp hget
            refine hreb _ (List.length_set ..) fun k' υ' F' hυ' hF' => ?_
            by_cases hkk : k' = k
            · subst hkk
              rw [List.getElem?_set_self hk] at hυ'
              cases hυ'
              rw [hF] at hF'
              cases hF'
              exact hw
            · rw [List.getElem?_set_ne (Ne.symm hkk)] at hυ'
              exact hall k' υ' F' hυ' hF'
  · obtain ⟨n, τs, υs, υs', rfl, hcore, hlk, hlen, hall⟩ :=
      SubtypeTF.structHead_variants_inv_arlLoan hσ hs
    cases h₁ with
    | @cons _ _ _ _ k υ _ _ hget h₂ =>
        have hυ : σ₀ = υ := by
          cases h₂
          rfl
        subst hυ
        obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
        have hk' : k < υs'.length := hlen ▸ hk
        have hα : Ty.alphaS Γ Α₀ (.cons T' n τs υs) [.field k] = Α₀ := by
          simp only [Ty.alphaS, hget]
        refine .inl ⟨υs'[k], fun h => .variants hlk (List.getElem?_eq_getElem hk') h,
          fun x hx => Ty.mem_lifetimes_variants.mpr
            ⟨υs', Variants.lookup_mem hlk, υs'[k], List.getElem_mem hk', hx⟩, ?_,
          fun σ₀' σ' hr hw => ?_⟩
        · rw [hα, ← e₀]
          exact hall k hk
        · rw [hα] at hw
          cases hr with
          | cons hg hr' =>
              rw [hget] at hg
              cases hg
              cases hr'
              have hf : ∀ j (hj : j < (υs.set k σ₀').length),
                  SubtypeTF D Δ Γ Α₀ (υs.set k σ₀')[j] (υs'[j]'(by simpa [← hlen] using hj)) := by
                intro j hj
                have hj' : j < υs.length := by simpa using hj
                by_cases hjk : j = k
                · subst hjk
                  simp only [List.getElem_set_self]
                  exact hw
                · simp only [List.getElem_set_ne (Ne.symm hjk)]
                  exact hall j hj'
              exact .consVariants rfl rfl (Subtype.cons_variants_fields hD hcore hwf hlk
                (by simpa using hlen) fun j hj _ => (hf j hj).toSubtype) hlk (by simpa using hlen) hf

/-- One step of the descent: peel `τ` to a head or an ADT type, invert the structural congruence
    or Subtype-Cons-Adt (`SubtypeTF.arlChild_step`) at one element, continue with the child. -/
theorem SubtypeTF.arlPath_step {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {σ σ₀ u : Ty}
    {e : PathElem} {P : PathElems} (hD : D.WellFormed) (hσ : σ.StructHead)
    (hwf : σ.WellFormed D Δ)
    (h₁ : Ty.StructAt σ [e] σ₀)
    (hrep : ∀ P' u' w σ', Ty.ReplaceAt σ (e :: P') u' w σ' →
      ∃ σ₀', Ty.ReplaceAt σ₀ P' u' w σ₀' ∧ Ty.ReplaceAt σ [e] σ₀ σ₀' σ')
    (ih : ∀ {Α : LftSet} {τ : Ty}, SubtypeTF D Δ Γ Α σ₀ τ →
      SubtypeTF.ArlFound D Δ Γ Α σ₀ τ P u ∨ SubtypeTF.ArlPre D Δ Γ Α σ₀ τ P)
    {Α : LftSet} {τ : Ty} (h : SubtypeTF D Δ Γ Α σ τ) :
    SubtypeTF.ArlFound D Δ Γ Α σ τ (e :: P) u ∨ SubtypeTF.ArlPre D Δ Γ Α σ τ (e :: P) := by
  rcases SubtypeTF.arlPeel (τ.size + 1) (Nat.lt_succ_self _) hσ h with
    ⟨τ₀, Α₀, hp, hh, hs, hb, hi, hr⟩ | ⟨τ₀, Α₀, hp, hj, hi, hr⟩
  swap
  · exact .inr (SubtypeTF.ArlPre.of_peel hp hj hi hr)
  rcases SubtypeTF.arlChild_step hD hσ hwf h₁ hh hs with ⟨τu, hstep, hlu, hsu, hru⟩ | hjDR
  swap
  · exact .inr (SubtypeTF.ArlPre.of_peel hp hjDR hi hr)
  rcases ih hsu with ⟨t, Α', hpt, hht, hut, hbt, hrt⟩ |
      ⟨P₁, P₂, u₁, t, Α', hP, hst, hpt, hjt, hit, hrt⟩
  · refine .inl ⟨t, Α', hp.stepWith hstep hpt, hht, hut, ?_, fun w σ' hr' hw => ?_⟩
    · exact hb.trans (LftSet.ArlBound.of_alphaS.trans hbt hlu) hp.lifetimes_subset
    · obtain ⟨σ₀', hr₀, hr₁⟩ := hrep P u w σ' hr'
      exact hr σ' (hru σ₀' σ' hr₁ (hrt w σ₀' hr₀ hw))
  · refine .inr ⟨e :: P₁, P₂, u₁, t, Α', by rw [hP]; rfl, h₁.cons_arlLoan hst,
      hp.stepWith hstep hpt, hjt, ?_, fun w σ' hr' hw => ?_⟩
    · rcases hi with hi | hi
      · rcases hit with hit | hit
        · left
          rw [Ty.alphaS_cons_arlLoan h₁]
          exact hit.trans_arlLoan (AlphaRetarget.alphaS_arlLoan hst
            (AlphaRetarget.alphaS_arlLoan h₁ hi))
        · exact .inr (Ty.ArlHasShr.stepWith hp hstep hit)
      · exact .inr hi.nil_any
    · obtain ⟨σ₀', hr₀, hr₁⟩ := hrep P₁ u₁ w σ' hr'
      exact hr σ' (hru σ₀' σ' hr₁ (hrt w σ₀' hr₀ hw))

/-- **The transparent descent along a structural path of the source** (trans-free). `M`'s node
    `u` is a structural head other than a constructor (a constructor would stop below an ADT type
    of the target without an outcome). -/
theorem SubtypeTF.arlPath_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed) :
    ∀ {σ P u}, Ty.StructAt σ P u → u.StructHead →
      (∀ T n τs υs, u ≠ .cons T n τs υs) → ∀ {Α : LftSet} {τ : Ty},
      σ.WellFormed D Δ → SubtypeTF D Δ Γ Α σ τ →
      SubtypeTF.ArlFound D Δ Γ Α σ τ P u ∨ SubtypeTF.ArlPre D Δ Γ Α σ τ P := by
  intro σ P u hσ hu hnc
  induction hσ with
  | nil =>
      intro Α τ _ h
      rcases SubtypeTF.arlPeel (τ.size + 1) (Nat.lt_succ_self _) hu h with
        ⟨τ₀, Α₀, hp, hh, hs, hb, -, hr⟩ | ⟨τ₀, Α₀, hp, hj, hi, hr⟩
      · rcases hh with hh | ⟨T', αs, τs', rfl⟩ | ⟨T', τs', V', rfl⟩
        · refine .inl ⟨τ₀, Α₀, hp, hh, hs, hb, fun w σ' hrep hw => ?_⟩
          cases hrep
          exact hr w hw
        · obtain ⟨n, τs, υs, -, -, rfl, -⟩ := SubtypeTF.structHead_adt_inv_arlLoan hu hs
          exact absurd rfl (hnc _ n τs υs)
        · obtain ⟨n, τs, υs, -, rfl, -⟩ := SubtypeTF.structHead_variants_inv_arlLoan hu hs
          exact absurd rfl (hnc _ n τs υs)
      · exact .inr (SubtypeTF.ArlPre.of_peel hp hj hi hr)
  | @box σ₀ u P hσ₀ ih =>
      intro Α τ hwf h
      have hwf₀ := Ty.WellFormed.box_iff.mp hwf
      refine SubtypeTF.arlPath_step hD (show (Ty.box σ₀).StructHead from trivial) hwf
        (.box .nil) (fun P' u' w σ' hr => ?_) (fun h' => ih hu hnc hwf₀ h') h
      cases hr with
      | box hr' => exact ⟨_, hr', .box .nil⟩
  | @tuple σs i σ₀ u P hget hσ₀ ih =>
      intro Α τ hwf h
      have hwf₀ := Ty.WellFormed.tuple_iff.mp hwf _ (List.mem_of_getElem? hget)
      refine SubtypeTF.arlPath_step hD (show (Ty.tuple σs).StructHead from trivial) hwf
        (.tuple hget .nil) (fun P' u' w σ' hr => ?_) (fun h' => ih hu hnc hwf₀ h') h
      cases hr with
      | tuple hg hr' =>
          rw [hget] at hg
          cases hg
          exact ⟨_, hr', .tuple hget .nil⟩
  | @cons T n τs υs k υ u P hget hσ₀ ih =>
      intro Α τ hwf h
      have hwf₀ := (Ty.WellFormed.cons_iff.mp hwf).2.2 _ (List.mem_of_getElem? hget)
      refine SubtypeTF.arlPath_step hD (show (Ty.cons T n τs υs).StructHead from trivial) hwf
        (.cons hget .nil) (fun P' u' w σ' hr => ?_) (fun h' => ih hu hnc hwf₀ h') h
      cases hr with
      | cons hg hr' =>
          rw [hget] at hg
          cases hg
          exact ⟨_, hr', .cons hget .nil⟩
  | @mutBorrow α τ_p τ_c u P hσ₀ ih =>
      intro Α τ hwf h
      have hwf₀ := (Ty.WellFormed.mutBorrow_iff.mp hwf).2.2.1
      refine SubtypeTF.arlPath_step hD (show (Ty.mutBorrow α τ_p τ_c).StructHead from trivial)
        hwf (.mutBorrow .nil) (fun P' u' w σ' hr => ?_) (fun h' => ih hu hnc hwf₀ h') h
      cases hr with
      | mutBorrow hr' => exact ⟨_, hr', .mutBorrow .nil⟩

/-- Proof-only: the outcome of the descent from a mutable loan type `mut_loan γ σ ≤ X` (the
    re-check of an activated reserved loan): as `SubtypeTF.ArlFound`, with the rebuild of the
    loan-level subtyping. -/
def SubtypeTF.ArlFoundTop (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (γ : Option Lifetime) (σ X : Ty) (P : PathElems) (u : Ty) : Prop :=
  ∃ t Α', Ty.ArlPathAt D X P t ∧ t.ArlHead ∧ SubtypeTF D Δ Γ Α' u t ∧
    LftSet.ArlBound Γ Α X Α' ∧
    ∀ w σ', Ty.ReplaceAt σ P u w σ' → SubtypeTF D Δ Γ Α' w t →
      SubtypeTF D Δ Γ Α (.mutLoan (LftVar.ofOpt γ) σ') X

/-- Proof-only: `SubtypeTF.ArlPre` for the re-check `mut_loan γ σ ≤ X`, with the rebuild of the
    loan-level subtyping. -/
def SubtypeTF.ArlPreTop (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (γ : Option Lifetime) (σ X : Ty) (P : PathElems) : Prop :=
  ∃ P₁ P₂ u₁ t Α', P = P₁ ++ P₂ ∧ Ty.StructAt σ P₁ u₁ ∧ Ty.ArlPathAt D X P₁ t ∧
    SubtypeTF.ArlPreJ D Δ Γ Α' u₁ t ∧
    (AlphaRetarget Γ Α' (Ty.alphaS Γ Α σ P₁) ∨ Ty.ArlHasShr D X P₁) ∧
    ∀ w σ', Ty.ReplaceAt σ P₁ u₁ w σ' → SubtypeTF D Δ Γ Α' w t →
      SubtypeTF D Δ Γ Α (.mutLoan (LftVar.ofOpt γ) σ') X

/-- Proof-only: the descent of `mut_loan γ σ ≤ X` ends at the loan level: after transparent
    -Right layers of `X`, the whole loan passes a node `t` by a node judgement
    (`SubtypeTF.ArlPreJ`: Subtype-Bot, or RightForget at a region not dead); the index reached
    (covered by the start index unless a shared loan type was passed) and the rebuild through the
    layers, for any source (the -Right rules do not read the source). -/
def SubtypeTF.ArlLoanLevel (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (γ : Option Lifetime) (σ X : Ty) : Prop :=
  ∃ t Α', Ty.ArlPathAt D X [] t ∧
    SubtypeTF.ArlPreJ D Δ Γ Α' (.mutLoan (LftVar.ofOpt γ) σ) t ∧
    (AlphaRetarget Γ Α' Α ∨ Ty.ArlHasShr D X []) ∧
    ∀ s, SubtypeTF D Δ Γ Α' s t → SubtypeTF D Δ Γ Α s X

/-- Proof-only: the three outcomes of the descent of the re-check `mut_loan γ σ ≤ X` along a
    structural path `P` of `σ` to `u`. -/
def SubtypeTF.ArlTopRes (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (γ : Option Lifetime) (σ X : Ty) (P : PathElems) (u : Ty) : Prop :=
  SubtypeTF.ArlFoundTop D Δ Γ Α γ σ X P u ∨ SubtypeTF.ArlPreTop D Δ Γ Α γ σ X P ∨
    SubtypeTF.ArlLoanLevel D Δ Γ Α γ σ X

/-- A descent outcome of `σ ≤ τ` below a layer `mut_loan γ σ ≤ X` that keeps the index. -/
theorem SubtypeTF.ArlTopRes.of_path {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {γ : Option Lifetime} {σ τ X u : Ty} {P : PathElems}
    (h : SubtypeTF.ArlFound D Δ Γ Α σ τ P u ∨ SubtypeTF.ArlPre D Δ Γ Α σ τ P)
    (hpath : ∀ {Q t}, Ty.ArlPathAt D τ Q t → Ty.ArlPathAt D X Q t)
    (hbound : ∀ {B}, LftSet.ArlBound Γ Α τ B → LftSet.ArlBound Γ Α X B)
    (hreb : ∀ {σ'}, SubtypeTF D Δ Γ Α σ' τ →
      SubtypeTF D Δ Γ Α (.mutLoan (LftVar.ofOpt γ) σ') X) :
    SubtypeTF.ArlTopRes D Δ Γ Α γ σ X P u := by
  rcases h with ⟨t, Α', hp, hh, hs, hb, hr⟩ | ⟨P₁, P₂, u₁, t, Α', hP, hst, hp, hj, hi, hr⟩
  · exact .inl ⟨t, Α', hpath hp, hh, hs, hbound hb, fun w σ' hrep hw => hreb (hr w σ' hrep hw)⟩
  · exact .inr (.inl ⟨P₁, P₂, u₁, t, Α', hP, hst, hpath hp, hj,
      hi.imp id fun hs => hs.lift hpath, fun w σ' hrep hw => hreb (hr w σ' hrep hw)⟩)

/-- A descent outcome of the re-check through a -Right layer of the target. -/
theorem SubtypeTF.ArlTopRes.lift {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α' : LftSet}
    {γ : Option Lifetime} {σ X' u : Ty} {P : PathElems}
    (h : SubtypeTF.ArlTopRes D Δ Γ Α' γ σ X' P u) {Α : LftSet} {X : Ty}
    (hpath : ∀ {Q t}, Ty.ArlPathAt D X' Q t → Ty.ArlPathAt D X Q t)
    (hbound : ∀ {B}, LftSet.ArlBound Γ Α' X' B → LftSet.ArlBound Γ Α X B)
    (hidx : ∀ {B Q}, (AlphaRetarget Γ B (Ty.alphaS Γ Α' σ Q) ∨ Ty.ArlHasShr D X' Q) →
      (AlphaRetarget Γ B (Ty.alphaS Γ Α σ Q) ∨ Ty.ArlHasShr D X Q))
    (hidx₀ : ∀ {B}, (AlphaRetarget Γ B Α' ∨ Ty.ArlHasShr D X' []) →
      (AlphaRetarget Γ B Α ∨ Ty.ArlHasShr D X []))
    (hreb : ∀ {s}, SubtypeTF D Δ Γ Α' s X' → SubtypeTF D Δ Γ Α s X) :
    SubtypeTF.ArlTopRes D Δ Γ Α γ σ X P u := by
  rcases h with ⟨t, Β, hp, hh, hs, hb, hr⟩ | ⟨P₁, P₂, u₁, t, Β, hP, hst, hp, hj, hi, hr⟩ |
      ⟨t, Β, hp, hj, hi, hr⟩
  · exact .inl ⟨t, Β, hpath hp, hh, hs, hbound hb, fun w σ' hrep hw => hreb (hr w σ' hrep hw)⟩
  · exact .inr (.inl ⟨P₁, P₂, u₁, t, Β, hP, hst, hpath hp, hj, hidx hi,
      fun w σ' hrep hw => hreb (hr w σ' hrep hw)⟩)
  · exact .inr (.inr ⟨t, Β, hpath hp, hj, hidx₀ hi, fun s hs => hreb (hr s hs)⟩)

/-- Inversion of a mutable loan type below a mutable borrow type (trans-free): only
    Subtype-MutableLoan-Dead-Left. -/
theorem SubtypeTF.mutLoan_mutBorrow_inv_arlLoan {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {γ : Option Lifetime} {σ : Ty} {b : Option LftVar} {p c : Ty}
    (hD : D.WellFormed) (hwf : σ.WellFormed D Δ)
    (h : SubtypeTF D Δ Γ Α (.mutLoan (LftVar.ofOpt γ) σ) (.mutBorrow b p c)) :
    LftDead Γ γ ∧ SubtypeTF D Δ Γ Α σ (.mutBorrow b p c) := by
  cases h with
  | mutLoanDeadLeft h0 h1 hd hs =>
      simp only [LftVar.monadLift_eq_ofOpt, Ty.mutLoan.injEq, LftVar.ofOpt_inj] at h0
      obtain ⟨rfl, rfl⟩ := h0
      subst h1
      exact ⟨hd, hs⟩
  | mutBorrowDeadRight h1 hd hf hpc hc =>
      have hwfl : (Ty.mutLoan (LftVar.ofOpt γ) σ).WellFormed D Δ := by
        refine Ty.WellFormed.mutLoan_iff.mpr ⟨hwf, ?_⟩
        rcases γ with _ | g
        · simp [LftVar.ofOpt, LftVar.ClosedIn]
        · simp [LftVar.ofOpt, LftVar.ClosedIn]
      have hh := hf.forgetHead hD hwfl
      simp only [ForgetHead, LftVar.toFree?_ofOpt, Bool.false_eq_true, false_or] at hh
      exact ⟨hh.1, .mutBorrowDeadRight h1 hd hh.2.1 hpc
        (Compat.mutLoan_left (α := γ) (by simpa only [LftVar.monadLift_eq_ofOpt] using hc))⟩
  | _ => simp_all

/-- **The transparent descent of the re-check `mut_loan γ σ ≤ X`** along a structural path of
    `σ` (trans-free): the loan layers of `X` that the source loan passes
    (Subtype-MutableLoan-Right, -RightForget at a dead region, Subtype-SharedLoan-Right,
    Subtype-ReservedLoan-Right), then Subtype-MutableLoan or -Dead-Left into `σ`'s descent
    (`SubtypeTF.arlPath_inv`): `M`'s image found, a node judgement at a prefix, a node judgement
    of the whole loan (Subtype-Bot, RightForget at a live region). By recursion on the size of
    `X`. -/
theorem SubtypeTF.arlTop_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed) :
    ∀ (n : Nat) {Α : LftSet} {γ : Option Lifetime} {σ X : Ty} {P : PathElems} {u : Ty},
      X.size < n → Ty.StructAt σ P u → u.StructHead → (∀ T n τs υs, u ≠ .cons T n τs υs) →
      σ.WellFormed D Δ →
      SubtypeTF D Δ Γ Α (.mutLoan (LftVar.ofOpt γ) σ) X →
      SubtypeTF.ArlTopRes D Δ Γ Α γ σ X P u := by
  intro n
  induction n with
  | zero =>
      intro Α γ σ X P u hn
      exact absurd hn (Nat.not_lt_zero _)
  | succ n ih =>
      intro Α γ σ X P u hn hσ hu hnc hwf h
      have hmono : ∀ {ρ : Option LftVar} {τ' : Ty} {B},
          LftSet.ArlBound Γ Α τ' B → LftSet.ArlBound Γ Α (.mutLoan ρ τ') B := fun hb =>
        hb.mono fun x hx => by
          simp only [Ty.lifetimes, Finset.mem_union]
          exact .inr hx
      cases h with
      | refl he =>
          subst he
          exact SubtypeTF.ArlTopRes.of_path (SubtypeTF.arlPath_inv hD hσ hu hnc hwf (.refl rfl))
            .mutLoan hmono fun hw => .mutLoan (α := γ) (β := γ)
              (by simp only [LftVar.monadLift_eq_ofOpt])
              (by simp only [LftVar.monadLift_eq_ofOpt]) (.reflOld rfl) hw
      | @mutLoan _ _ _ _ α β τ₁ τ' h0 h1 hle hsub =>
          simp only [LftVar.monadLift_eq_ofOpt, Ty.mutLoan.injEq, LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          subst h1
          exact SubtypeTF.ArlTopRes.of_path (SubtypeTF.arlPath_inv hD hσ hu hnc hwf hsub) .mutLoan
            hmono fun hw => .mutLoan (by simp only [LftVar.monadLift_eq_ofOpt]) rfl hle hw
      | @mutLoanDeadLeft _ _ _ _ α τ₁ τ' h0 h1 hd hsub =>
          simp only [LftVar.monadLift_eq_ofOpt, Ty.mutLoan.injEq, LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          subst h1
          exact SubtypeTF.ArlTopRes.of_path (SubtypeTF.arlPath_inv hD hσ hu hnc hwf hsub) id id
            fun hw => .mutLoanDeadLeft (by simp only [LftVar.monadLift_eq_ofOpt]) rfl hd hw
      | @mutLoanRight _ _ _ _ ρ τ₁ τ' h0 h1 hsub =>
          subst h0 h1
          have hlt : τ'.size < n := by
            simp only [Ty.size] at hn
            omega
          exact (ih hlt hσ hu hnc hwf hsub).lift .mutLoan hmono
            (fun hi => hi.imp id fun hs => hs.lift .mutLoan)
            (fun hi => hi.imp id fun hs => hs.lift .mutLoan) (.mutLoanRight rfl rfl)
      | @mutLoanRightForget _ _ _ _ ρ τ₁ τ' h0 h1 hsub hf =>
          subst h0 h1
          have hlt : τ'.size < n := by
            simp only [Ty.size] at hn
            omega
          by_cases hρ : LftDead Γ ρ
          · rw [LftCtx.kill_eq_of_dead hρ] at hsub
            exact (ih hlt hσ hu hnc hwf hsub).lift .mutLoan hmono
              (fun hi => hi.imp id fun hs => hs.lift .mutLoan)
              (fun hi => hi.imp id fun hs => hs.lift .mutLoan) (.mutLoanRight rfl rfl)
          · exact .inr (.inr ⟨_, Α, .nil,
              .inr (.inl ⟨ρ, τ', by simp only [LftVar.monadLift_eq_ofOpt], hρ, hsub, hf⟩),
              .inl AlphaRetarget.same, fun _ hs => hs⟩)
      | @shrLoanRight _ _ _ _ ρ τ₁ τ' h0 h1 hsub =>
          subst h0 h1
          have hlt : τ'.size < n := by
            simp only [Ty.size] at hn
            omega
          refine (ih hlt hσ hu hnc hwf hsub).lift .shrLoan (fun hb => ?_)
            (fun {_ Q} _ => .inr ⟨[], Q, _, _, rfl, .nil⟩)
            (fun _ => .inr ⟨[], [], _, _, rfl, .nil⟩) (.shrLoanRight rfl rfl)
          refine LftSet.ArlBound.trans ?_ hb fun x hx => ?_
          · simpa only [LftVar.monadLift_eq_ofOpt] using
              (LftSet.ArlBound.insert_shrLoan (Γ := Γ) (Α := Α) (ρ := ρ) (τ' := τ'))
          · simp only [Ty.lifetimes, Finset.mem_union]
            exact .inr hx
      | @resLoanRight _ _ _ _ α β τ_p τ_c τ_f h1 hd hc₁ hc₂ hsub hw₁ hw₂ =>
          subst h1
          simp only [LftVar.monadLift_eq_ofOpt] at hsub hn ⊢
          have hlt : Ty.size (.mutLoan (LftVar.ofOpt β) τ_f) < n := by
            simp only [Ty.size] at hn ⊢
            omega
          refine (ih hlt hσ hu hnc hwf hsub).lift .resLoan (fun hb => hb.mono fun x hx => ?_)
            (fun hi => hi.imp id fun hs => hs.lift .resLoan)
            (fun hi => hi.imp id fun hs => hs.lift .resLoan)
            (fun hw => .resLoanRight (α := α) (β := β)
              (by simp only [LftVar.monadLift_eq_ofOpt]) hd hc₁ hc₂
              (by simpa only [LftVar.monadLift_eq_ofOpt] using hw) hw₁ hw₂)
          simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
          rcases hx with hx | hx
          · exact .inl (.inr hx)
          · exact .inr hx
      | @resBorrowRight _ _ _ _ α β τ_p τ_f h1 hsub hwτ =>
          subst h1
          obtain ⟨hd, hs⟩ := SubtypeTF.mutLoan_mutBorrow_inv_arlLoan hD hwf hsub
          refine SubtypeTF.ArlTopRes.of_path (SubtypeTF.arlPath_inv hD hσ hu hnc hwf hs) .resBorrow
            (fun hb => hb.mono fun x hx => ?_)
            fun hw => .resBorrowRight rfl
              (.mutLoanDeadLeft (by simp only [LftVar.monadLift_eq_ofOpt]) rfl hd hw) hwτ
          simp only [Ty.lifetimes, Finset.mem_union] at hx ⊢
          tauto
      | @bot _ _ _ _ _ A h0 h1 hf hc hwA =>
          subst h1
          exact .inr (.inr ⟨_, Α, .nil, .inl ⟨A, rfl, .bot h0 rfl hf hc hwA⟩,
            .inl AlphaRetarget.same, fun _ hs => hs⟩)
      | literalValue h0 => cases h0
      | symbolicElim h0 => cases h0
      | symbolicSubtype h0 => cases h0
      | ifThenElse h0 => cases h0
      | symbolicLeft h0 => cases h0
      | mutBorrow h0 => cases h0
      | shrBorrow h0 => cases h0
      | shrLoan h0 => cases h0
      | resLoan h0 => cases h0
      | resBorrow h0 => cases h0
      | resLoanLeft h0 => cases h0
      | resBorrowLeft h0 => cases h0
      | shrLoanSubsumed h0 => cases h0
      | box h0 => cases h0
      | variants h0 | consVariants h0 | variantsAdt h0 | adtVariants h0 | variantsStruct h0
      | variantsCons h0 => cases h0
      | tuple h0 => cases h0
      | shrLoanDeadLeft h0 => cases h0
      | adt h0 => cases h0
      | cons h0 => cases h0
      | consAdt _ h0 => cases h0
      | adtStruct _ h0 => cases h0
      | adtStructAdt _ h0 => cases h0
      | fnPtr h0 => cases h0
      | mutBorrowDeadRight h1 hd hf _ hc =>
          exact .inr (.inr ⟨_, Α, .nil, .inr (.inr ⟨.inl ⟨_, _, _, h1, hd⟩, hf, h1 ▸ hc⟩),
            .inl AlphaRetarget.same, fun _ hs => hs⟩)
      | shrBorrowDeadRight h1 hd hf hc =>
          exact .inr (.inr ⟨_, Α, .nil, .inr (.inr ⟨.inr ⟨_, _, h1, hd⟩, hf, h1 ▸ hc⟩),
            .inl AlphaRetarget.same, fun _ hs => hs⟩)

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- A split of the BC image of a path is the image of a split of the path. -/
theorem PathElems.toBCS_eq_append_arlLoan :
    ∀ {R : PathElems} {P₁ P₂ : BC.PathElems}, PathElems.toBCS R = P₁ ++ P₂ →
      ∃ R₁ R₂, R = R₁ ++ R₂ ∧ PathElems.toBCS R₁ = P₁ ∧ PathElems.toBCS R₂ = P₂
  | [], P₁, P₂, h => by
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp (by simpa [PathElems.toBCS] using h.symm)
      exact ⟨[], [], rfl, rfl, rfl⟩
  | e :: R, [], P₂, h => ⟨[], e :: R, rfl, rfl, by simpa using h⟩
  | e :: R, x :: P₁, P₂, h => by
      have h' : PathElems.toBCS (e :: R) = x :: (P₁ ++ P₂) := h
      cases e with
      | field i =>
          simp only [PathElems.toBCS, List.cons.injEq] at h'
          obtain ⟨rfl, h'⟩ := h'
          obtain ⟨R₁, R₂, rfl, h₁, h₂⟩ := PathElems.toBCS_eq_append_arlLoan h'
          exact ⟨.field i :: R₁, R₂, rfl, by simp [PathElems.toBCS, h₁], h₂⟩
      | var | loan | cycle | deref | bot | ifThenElse =>
          simp only [PathElems.toBCS, List.cons.injEq] at h'
          obtain ⟨rfl, h'⟩ := h'
          obtain ⟨R₁, R₂, rfl, h₁, h₂⟩ := PathElems.toBCS_eq_append_arlLoan h'
          exact ⟨_ :: R₁, R₂, rfl, by simp [PathElems.toBCS, h₁], h₂⟩

/-- **An index bounded by the index of a visible path of a named binding and by the stored
    future type of an activated reserved loan there is hidden-free** (`Env.alphaAt_visible_notHidden`;
    the stored type has no hidden lifetime, `Env.activated_region_visible`; in `Γ^Ω` the upper
    bounds of a hidden lifetime are hidden). -/
theorem Env.hiddenFree_of_arlBound {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    (hup : Env.UpWf Γ Ω) {p : Nat} {x : String} {root : Value} {Q : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c : Value}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c)) {Α' : BC.LftSet}
    (hb : BC.LftSet.ArlBound (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (.mutLoan (BC.LftVar.ofOpt β) τ_f) Α') :
    ∀ η, some η ∈ Α' → Env.NotHiddenOrUp Γ Ω η := by
  intro η hη
  by_contra hηn
  obtain ⟨δ, hle, hδ⟩ := hb _ hη
  have hdis := Env.activated_region_visible hhw hget hrK hvis
    (τ := .mutLoan (BC.LftVar.ofOpt β) τ_f) (by simp [Value.actStored])
  obtain ⟨z, hz, hzn⟩ := Env.not_notHiddenOrUp_up hhw hup hηn hle
  subst hz
  rcases hδ with hδ | hδ
  · exact hzn (Env.alphaAt_visible_notHidden hhw hup hget hvis z hδ)
  · have hzl : z ∈ (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).lifetimes := hδ z rfl
    refine hzn ⟨fun hzh => ?_, fun cu hcu hcz => ?_⟩
    · have hm : z ∈ Ω.hidden.toFinset ∩ (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).lifetimes :=
        Finset.mem_inter.mpr ⟨hzh, hzl⟩
      rw [hdis] at hm
      exact Finset.notMem_empty z hm
    · have hsub : (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).lifetimes ⊆
          (Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f c).toBC.lifetimes := by
        intro l hl
        simp only [Value.toBC, BC.Ty.lifetimes, BC.LftVar.monadLift_eq_ofOpt] at hl ⊢
        rcases Finset.mem_union.mp hl with hβ | hτ
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hβ)
        · exact Finset.mem_union_right _ hτ
      exact hup.2.1 cu hcu z hcz x root (List.mem_of_getElem? hget)
        (Read.toBC_lifetimes_subset hrK hvis (hsub hzl))

/-- `Env.arlRegion_dead_of_le` for an image read through the loan types of the stored future
    type (`BC.Ty.ArlPathAt`). -/
theorem Env.arlRegion_dead_of_le_arlPath {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω)
    {p : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime}
    {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c : Value}
    {R : BC.PathElems} {α : Lifetime} {b : Option Lifetime} {τ'_p τ'_c img : BC.Ty}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c))
    (hst : BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) R img)
    (himg : Env.ArlMBImg img b τ'_p τ'_c)
    (hle : BC.LftLe (Env.hctx Γ Ω) b (some α)) (hα : α ∈ Ω.hidden)
    (hαp : α ∉ Env.prot Γ Ω) : BC.LftDead (Env.hctx Γ Ω) b := by
  cases b with
  | none => exact .emptyDead rfl
  | some b₀ =>
      by_cases hb : b₀ ∈ (Env.hctx Γ Ω).live
      swap
      · exact .dead rfl hb
      exfalso
      rcases (Env.hctx_live_mem_iff Γ Ω b₀).mp hb with hg | hh
      · exact hαp (Env.prot_of_liveLe hhw hg hα hle)
      · have hdis := Env.activated_region_visible hhw hget hrK hvis
          (τ := .mutLoan (BC.LftVar.ofOpt β) τ_f) (by simp [Value.actStored])
        have hm : b₀ ∈ Ω.hidden.toFinset ∩ (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh,
            hst.lifetimes_subset (himg.region_mem rfl)⟩
        rw [hdis] at hm
        exact Finset.notMem_empty b₀ hm

/-- The parts of a mutable-borrow image: both content types are well formed and name only
    lifetimes of the image. -/
theorem Env.ArlMBImg.parts_arlPath {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {img : BC.Ty}
    {b : Option Lifetime} {τ'_p τ'_c : BC.Ty} (h : Env.ArlMBImg img b τ'_p τ'_c)
    (hw : img.WellFormed D Δ) :
    τ'_p.WellFormed D Δ ∧ τ'_c.WellFormed D Δ ∧ τ'_p.lifetimes ⊆ img.lifetimes ∧
      τ'_c.lifetimes ⊆ img.lifetimes := by
  rcases h with rfl | ⟨a', rfl⟩
  · obtain ⟨-, hp, hc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hw
    refine ⟨hp, hc, fun x hx => ?_, fun x hx => ?_⟩
    · simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inl (.inr hx)
    · simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  · obtain ⟨-, hc, hp, -, -⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hw
    refine ⟨hp, hc, fun x hx => ?_, fun x hx => ?_⟩
    · simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      tauto
    · simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      tauto

/-- **The kill-step of a mutable-borrow image below a forgettable node** (round 50; ARL-ADT-DEAD's
    pending case): the forgettability head (`BC.ForgetHead`) descends along every transparent layer
    of `BC.Ty.ArlPathAt` — the structural steps and loan contents by `Forgettable`'s recursion,
    a reserved loan type into the mutable loan type of its future type and a reserved-borrow type
    into the mutable borrow type it reverses (the heads coincide), an ADT type into its
    instantiated field types (`BC.ForgetHead`'s ADT clause) — and at the image gives
    Forgettable-MutableBorrow's (or -ReservedBorrow's) kill-step. -/
theorem Env.forgetHead_arlPath_kill {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {b : Option Lifetime} {τ'_p τ'_c : BC.Ty} :
    ∀ {u : BC.Ty} {P : BC.PathElems} {img : BC.Ty}, BC.Ty.ArlPathAt D u P img →
      Env.ArlMBImg img b τ'_p τ'_c → ∀ {Α : BC.LftSet} {ins : Bool}, u.WellFormed D Δ →
      BC.ForgetHead D Δ Γ ins Α u → BC.Subtype D Δ (Γ.killOpt b) ∅ τ'_c τ'_p := by
  intro u P img h himg
  induction h with
  | nil =>
      intro Α ins _ hh
      rcases himg with rfl | ⟨a', rfl⟩
      · simpa only [BC.ForgetHead, BC.LftVar.toFree?_ofOpt] using hh.1
      · simpa only [BC.ForgetHead, BC.LftVar.toFree?_ofOpt] using hh.1
  | box _ ih =>
      intro Α ins hw hh
      have hw' := BC.Ty.WellFormed.box_iff.mp hw
      exact ih himg hw' (BC.Forgettable.forgetHead hD hw' hh)
  | tuple hget _ ih =>
      intro Α ins hw hh
      have hm := List.mem_of_getElem? hget
      have hw' := BC.Ty.WellFormed.tuple_iff.mp hw _ hm
      exact ih himg hw' (BC.Forgettable.forgetHead hD hw' (hh _ hm))
  | cons hget _ ih =>
      intro Α ins hw hh
      have hm := List.mem_of_getElem? hget
      have hw' := (BC.Ty.WellFormed.cons_iff.mp hw).2.2 _ hm
      exact ih himg hw' (BC.Forgettable.forgetHead hD hw' (hh _ hm))
  | mutBorrow _ ih =>
      intro Α ins hw hh
      have hw' := (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1
      exact ih himg hw' (BC.Forgettable.forgetHead hD hw' hh.2)
  | mutLoan _ ih =>
      intro Α ins hw hh
      exact ih himg (BC.Ty.WellFormed.mutLoan_iff.mp hw).1 hh.2.2
  | shrLoan _ ih =>
      intro Α ins hw hh
      exact ih himg (BC.Ty.WellFormed.shrLoan_iff.mp hw).1 hh.2.2
  | resLoan _ ih =>
      intro Α ins hw hh
      obtain ⟨-, -, -, -, hfw, -, hβw⟩ := BC.Ty.WellFormed.resLoan_iff.mp hw
      exact ih himg (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hfw, hβw⟩) hh.2
  | resBorrow _ ih =>
      intro Α ins hw hh
      obtain ⟨hcw, hpw, hfw, -, hβw⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hw
      exact ih himg (Α := Α) (ins := ins)
        (BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hcw.symm, hfw, hpw, hβw⟩) hh
  | @consAdt T T_d n k αs τs F u P hd _ hF _ ih =>
      intro Α ins hw hh
      obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hF
      have hw' := BC.TypeDecl.fieldTypes_wellFormed hD hd hw _ hk
      refine ih himg hw' (BC.Forgettable.forgetHead hD hw' (hh _ hd n [] _ ?_))
      rw [show ([] : List (Option Lifetime)) = List.replicate 0 none from rfl,
        BC.TypeDecl.fieldTypesExists_replicate_none]
      simp only [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt, List.map_id']
      exact List.getElem_mem hk
  | variants hl hk _ ih =>
      intro Α ins hw hh
      obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hk
      have hw' := (BC.Ty.WellFormed.variants_inv hw).2 _ _ hl _ hk'
      exact ih himg hw' (BC.Forgettable.forgetHead hD hw'
        (hh _ (BC.Variants.lookup_mem hl) _ (List.getElem_mem hk')))

/-- An instantiated lifetime variable of a declared node, named by its declaration and not empty,
    is the image of a lifetime argument, hence not dead when no argument is. -/
theorem Env.substLftVar_ofOpt_notDead {Γ : BC.LftCtx} {B : BC.TypeDecl}
    {αs₀ : List (Option Lifetime)} (hnd : (B.lifetimes.map BC.LftBinder.name).Nodup)
    (hlen : B.lifetimes.length = αs₀.length) (hα : ∀ x ∈ αs₀, ¬ BC.LftDead Γ x)
    {β_d : Option BC.LftVar} (hne : β_d ≠ none)
    (hfree : ∀ a, β_d = some (.free a) → a ∈ B.boundLifetimes) {b : Option Lifetime}
    (hβ : BC.LftVar.ofOpt b = B.substLftVar (αs₀.map BC.LftVar.ofOpt) β_d)
    (hb : BC.LftDead Γ b) : False := by
  rcases β_d with _ | ⟨a | c⟩
  · exact hne rfl
  · have hmem := hfree a rfl
    simp only [BC.TypeDecl.boundLifetimes, List.mem_toFinset] at hmem
    obtain ⟨l, hl, hla⟩ := List.getElem_of_mem hmem
    simp only [List.getElem_map] at hla
    have hl' : l < B.lifetimes.length := by simpa using hl
    simp only [BC.TypeDecl.substLftVar] at hβ
    rw [← hla, BC.TypeDecl.lftArg_getElem hnd hl', List.getElem?_map,
      List.getElem?_eq_getElem (hlen ▸ hl')] at hβ
    simp only [Option.map_some, Option.getD_some, BC.LftVar.ofOpt_inj] at hβ
    subst hβ
    exact hα _ (List.getElem_mem _) hb
  · simp only [BC.TypeDecl.substLftVar] at hβ
    cases b with
    | none => simp [BC.LftVar.ofOpt] at hβ
    | some x => simp [BC.LftVar.ofOpt] at hβ

/-- Proof-only: **a declared node of an instantiated field type** (round 50, ARL-ADT-DEAD's
    non-pending case): well formed in the declaration's type-variable context, without empty
    lifetime, naming only lifetimes bound by `B`, with a forgettability head in the declaration's
    contexts (WfForgettable, carried down by `Forgettable`'s recursion). -/
def Env.ArlDeclAt (D : BC.DeclCtx) (Δ_d : BC.TyVarCtx) (Γ_d : BC.LftCtx) (B : BC.TypeDecl)
    (g : BC.Ty) : Prop :=
  g.WellFormed D Δ_d ∧ g.noEmptyLifetime ∧ (∀ a ∈ g.lifetimes, a ∈ B.boundLifetimes) ∧
    ∃ (Α : BC.LftSet) (ins : Bool), BC.ForgetHead D Δ_d Γ_d ins Α g

theorem Env.ArlDeclAt.of_forgettable {D : BC.DeclCtx} {Δ_d : BC.TyVarCtx} {Γ_d : BC.LftCtx}
    {B : BC.TypeDecl} {g : BC.Ty} (hD : D.WellFormed) (hw : g.WellFormed D Δ_d)
    (hne : g.noEmptyLifetime) (hl : ∀ a ∈ g.lifetimes, a ∈ B.boundLifetimes)
    {Α : BC.LftSet} {ins : Bool} (hf : BC.Forgettable D Δ_d Γ_d Α ins g) :
    Env.ArlDeclAt D Δ_d Γ_d B g :=
  ⟨hw, hne, hl, Α, ins, hf.forgetHead hD hw⟩

/-- The lifetimes of an instantiated field type of a declared ADT node are the node's. -/
theorem Env.fieldTypes_lifetimes_subset_arl {T_d : BC.TypeDecl} {n : Nat}
    {βs : List (Option Lifetime)} {τs : List BC.Ty} {F : BC.Ty}
    (hF : F ∈ T_d.fieldTypes n βs τs) {T : String} {a : Lifetime}
    (ha : a ∈ F.lifetimes) : a ∈ (BC.Ty.adt T (βs.map BC.LftVar.ofOpt) τs).lifetimes := by
  by_contra hna
  simp only [BC.Ty.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap,
    not_or, not_exists, not_and] at hna
  obtain ⟨hnα, hnτ⟩ := hna
  obtain ⟨f, -, rfl⟩ := List.mem_map.mp hF
  rw [BC.Ty.subst_substParams] at ha
  refine BC.Ty.not_mem_lifetimes_substDecl f (fun α hα hx => ?_) (fun v hv hx => ?_) ha
  · obtain ⟨x, hxβ, rfl⟩ := List.mem_map.mp hα
    refine hnα _ (List.mem_map_of_mem hxβ) ?_
    rcases x with _ | z
    · simp [BC.LftVar.ofOpt] at hx
    · simp [BC.LftVar.ofOpt] at hx
      subst hx
      simp [BC.LftVar.ofOpt, BC.LftVar.toFree?]
  · exact hnτ ((BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨v, hv, hx⟩))

/-- **The dead clause of an image below a declared node of a non-pending ADT's field type**
    (round 50, ARL-ADT-DEAD's non-pending case, through reserved types and nested ADT types): the
    path descends in `g.substDecl B αs₀ τs` with `g` a declared node (`Env.ArlDeclAt`). A type
    variable reached is forget-marked (its forgettability head), so its argument is handled by
    `hE`; a declared image has a region instantiated by a lifetime argument, not dead
    (`Env.substLftVar_ofOpt_notDead`); a nested declared ADT type passes into its instantiated
    field type, the instantiations composing (`BC.TypeDecl.fieldTypes_substDecl_nil`, atk-arl C6:
    the head of the nested field type is the declaration's own forgettability). -/
theorem Env.arlPath_deadClause_decl {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {b : Option Lifetime} {τ'_p τ'_c : BC.Ty} (hb : BC.LftDead Γ b)
    {B : BC.TypeDecl} {αs₀ : List (Option Lifetime)} {τs : List BC.Ty} {Δ_d : BC.TyVarCtx}
    {Γ_d : BC.LftCtx} (hnd : (B.lifetimes.map BC.LftBinder.name).Nodup)
    (hlen : B.lifetimes.length = αs₀.length) (hα : ∀ x ∈ αs₀, ¬ BC.LftDead Γ x) {N : Nat}
    (hE : ∀ a, BC.TyVarForget Δ_d a → ∀ {Q : BC.PathElems} {img : BC.Ty}, Q.length ≤ N →
      BC.Ty.ArlPathAt D ((B.tyArg τs a).getD (.var a)) Q img →
      Env.ArlMBImg img b τ'_p τ'_c → BC.Subtype D Δ Γ ∅ τ'_c τ'_p) :
    ∀ {u : BC.Ty} {P : BC.PathElems} {img : BC.Ty}, BC.Ty.ArlPathAt D u P img →
      Env.ArlMBImg img b τ'_p τ'_c → P.length ≤ N → ∀ {g : BC.Ty},
      u = g.substDecl B (αs₀.map BC.LftVar.ofOpt) τs → Env.ArlDeclAt D Δ_d Γ_d B g →
      BC.Subtype D Δ Γ ∅ τ'_c τ'_p := by
  intro u P img h himg
  induction h with
  | nil =>
      intro hP g hu hg
      obtain ⟨-, hne, hl, Α, ins, hh⟩ := hg
      cases g with
      | var a =>
          simp only [BC.Ty.substDecl] at hu
          exact hE a hh hP (by rw [← hu]; exact .nil) himg
      | mutBorrow β_d p c =>
          rcases himg with rfl | ⟨a', rfl⟩
          · simp only [BC.Ty.substDecl, BC.Ty.mutBorrow.injEq] at hu
            simp only [BC.Ty.noEmptyLifetime] at hne
            refine (Env.substLftVar_ofOpt_notDead hnd hlen hα hne.1 (fun a ha => hl a ?_)
              hu.1 hb).elim
            subst ha
            simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
          · simp only [BC.Ty.substDecl, reduceCtorEq] at hu
      | resBorrow α_d p β_d f =>
          rcases himg with rfl | ⟨a', rfl⟩
          · simp only [BC.Ty.substDecl, reduceCtorEq] at hu
          · simp only [BC.Ty.substDecl, BC.Ty.resBorrow.injEq] at hu
            simp only [BC.Ty.noEmptyLifetime] at hne
            refine (Env.substLftVar_ofOpt_notDead hnd hlen hα hne.2.1 (fun a ha => hl a ?_)
              hu.2.2.1 hb).elim
            subst ha
            simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
      | _ =>
          rcases himg with rfl | ⟨a', rfl⟩
          · simp [BC.Ty.substDecl] at hu
          · simp [BC.Ty.substDecl] at hu
  | box h' ih =>
      intro hP g hu hg
      have hP' := Nat.le_of_succ_le (by simpa only [List.length_cons] using hP)
      obtain ⟨hw, hne, hl, Α, ins, hh⟩ := hg
      cases g with
      | var a =>
          simp only [BC.Ty.substDecl] at hu
          exact hE a hh hP (by rw [← hu]; exact .box h') himg
      | box g' =>
          simp only [BC.Ty.substDecl, BC.Ty.box.injEq] at hu
          exact ih himg hP' hu (.of_forgettable hD (BC.Ty.WellFormed.box_iff.mp hw)
            (by simpa [BC.Ty.noEmptyLifetime] using hne)
            (fun a ha => hl a (by simpa [BC.Ty.lifetimes] using ha)) hh)
      | _ => simp [BC.Ty.substDecl] at hu
  | tuple hget h' ih =>
      intro hP g hu hg
      have hP' := Nat.le_of_succ_le (by simpa only [List.length_cons] using hP)
      obtain ⟨hw, hne, hl, Α, ins, hh⟩ := hg
      cases g with
      | var a =>
          simp only [BC.Ty.substDecl] at hu
          exact hE a hh hP (by rw [← hu]; exact .tuple hget h') himg
      | tuple gs =>
          simp only [BC.Ty.substDecl, BC.Ty.tuple.injEq] at hu
          subst hu
          rw [List.getElem?_map] at hget
          obtain ⟨g', hg', rfl⟩ := Option.map_eq_some_iff.mp hget
          have hm := List.mem_of_getElem? hg'
          simp only [BC.Ty.noEmptyLifetime] at hne
          exact ih himg hP' rfl (.of_forgettable hD (BC.Ty.WellFormed.tuple_iff.mp hw _ hm)
            (hne _ hm) (fun a ha => hl a (by
              simp only [BC.Ty.lifetimes]
              exact (BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨g', hm, ha⟩))) (hh _ hm))
      | _ => simp [BC.Ty.substDecl] at hu
  | cons hget h' ih =>
      intro hP g hu hg
      have hP' := Nat.le_of_succ_le (by simpa only [List.length_cons] using hP)
      obtain ⟨hw, hne, hl, Α, ins, hh⟩ := hg
      cases g with
      | var a =>
          simp only [BC.Ty.substDecl] at hu
          exact hE a hh hP (by rw [← hu]; exact .cons hget h') himg
      | cons T n gτs gs =>
          simp only [BC.Ty.substDecl, BC.Ty.cons.injEq] at hu
          obtain ⟨-, -, -, hu⟩ := hu
          subst hu
          rw [List.getElem?_map] at hget
          obtain ⟨g', hg', rfl⟩ := Option.map_eq_some_iff.mp hget
          have hm := List.mem_of_getElem? hg'
          simp only [BC.Ty.noEmptyLifetime] at hne
          exact ih himg hP' rfl (.of_forgettable hD
            ((BC.Ty.WellFormed.cons_iff.mp hw).2.2 _ hm) (hne.2 _ hm) (fun a ha => hl a (by
              simp only [BC.Ty.lifetimes]
              exact (BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨g', hm, ha⟩)))
            (hh _ hm))
      | _ => simp [BC.Ty.substDecl] at hu
  | mutBorrow h' ih =>
      intro hP g hu hg
      have hP' := Nat.le_of_succ_le (by simpa only [List.length_cons] using hP)
      obtain ⟨hw, hne, hl, Α, ins, hh⟩ := hg
      cases g with
      | var a =>
          simp only [BC.Ty.substDecl] at hu
          exact hE a hh hP (by rw [← hu]; exact .mutBorrow h') himg
      | mutBorrow β_d p c =>
          simp only [BC.Ty.substDecl, BC.Ty.mutBorrow.injEq] at hu
          simp only [BC.Ty.noEmptyLifetime] at hne
          exact ih himg hP' hu.2.2 (.of_forgettable hD
            (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1 hne.2.2
            (fun a ha => hl a (by simp [BC.Ty.lifetimes, ha])) hh.2)
      | _ => simp [BC.Ty.substDecl] at hu
  | mutLoan h' ih =>
      intro hP g hu hg
      obtain ⟨hw, hne, hl, Α, ins, hh⟩ := hg
      cases g with
      | var a =>
          simp only [BC.Ty.substDecl] at hu
          exact hE a hh hP (by rw [← hu]; exact .mutLoan h') himg
      | mutLoan β_d c =>
          simp only [BC.Ty.substDecl, BC.Ty.mutLoan.injEq] at hu
          simp only [BC.Ty.noEmptyLifetime] at hne
          exact ih himg hP hu.2 ⟨(BC.Ty.WellFormed.mutLoan_iff.mp hw).1, hne.2,
            fun a ha => hl a (by simp [BC.Ty.lifetimes, ha]), Α, ins, hh.2.2⟩
      | _ => simp [BC.Ty.substDecl] at hu
  | shrLoan h' ih =>
      intro hP g hu hg
      obtain ⟨hw, hne, hl, Α, ins, hh⟩ := hg
      cases g with
      | var a =>
          simp only [BC.Ty.substDecl] at hu
          exact hE a hh hP (by rw [← hu]; exact .shrLoan h') himg
      | shrLoan β_d c =>
          simp only [BC.Ty.substDecl, BC.Ty.shrLoan.injEq] at hu
          simp only [BC.Ty.noEmptyLifetime] at hne
          exact ih himg hP hu.2 ⟨(BC.Ty.WellFormed.shrLoan_iff.mp hw).1, hne.2,
            fun a ha => hl a (by simp [BC.Ty.lifetimes, ha]), _, ins, hh.2.2⟩
      | _ => simp [BC.Ty.substDecl] at hu
  | resLoan h' ih =>
      intro hP g hu hg
      obtain ⟨hw, hne, hl, Α, ins, hh⟩ := hg
      cases g with
      | var a =>
          simp only [BC.Ty.substDecl] at hu
          exact hE a hh hP (by rw [← hu]; exact .resLoan h') himg
      | resLoan α_d p_d c_d β_d f_d =>
          simp only [BC.Ty.substDecl, BC.Ty.resLoan.injEq] at hu
          obtain ⟨-, -, -, hβ, hf⟩ := hu
          simp only [BC.Ty.noEmptyLifetime] at hne
          obtain ⟨-, -, -, -, hfw, -, hβw⟩ := BC.Ty.WellFormed.resLoan_iff.mp hw
          refine ih himg hP (g := .mutLoan β_d f_d) (by simp [BC.Ty.substDecl, hβ, hf])
            ⟨BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hfw, hβw⟩,
              by simpa only [BC.Ty.noEmptyLifetime] using ⟨hne.2.1, hne.2.2.2.2⟩,
              fun a ha => hl a ?_, Α, ins, hh.2⟩
          simp only [BC.Ty.lifetimes, Finset.mem_union] at ha ⊢
          tauto
      | _ => simp [BC.Ty.substDecl] at hu
  | resBorrow h' ih =>
      intro hP g hu hg
      obtain ⟨hw, hne, hl, Α, ins, hh⟩ := hg
      cases g with
      | var a =>
          simp only [BC.Ty.substDecl] at hu
          exact hE a hh hP (by rw [← hu]; exact .resBorrow h') himg
      | resBorrow α_d p_d β_d f_d =>
          simp only [BC.Ty.substDecl, BC.Ty.resBorrow.injEq] at hu
          obtain ⟨-, hp, hβ, hf⟩ := hu
          simp only [BC.Ty.noEmptyLifetime] at hne
          obtain ⟨hcw, hpw, hfw, -, hβw⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hw
          refine ih himg hP (g := .mutBorrow β_d f_d p_d) (by simp [BC.Ty.substDecl, hβ, hf, hp])
            ⟨BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hcw.symm, hfw, hpw, hβw⟩,
              by simpa only [BC.Ty.noEmptyLifetime] using ⟨hne.2.1, hne.2.2.2, hne.2.2.1⟩,
              fun a ha => hl a ?_, Α, ins, hh⟩
          simp only [BC.Ty.lifetimes, Finset.mem_union] at ha ⊢
          tauto
      | _ => simp [BC.Ty.substDecl] at hu
  | @consAdt T T_d n k αs τs_u F u' P' hd hex hF h' ih =>
      intro hP g hu hg
      have hP' : P'.length ≤ N := by simp only [List.length_cons] at hP; omega
      obtain ⟨hw, hne, hl, Α, ins, hh⟩ := hg
      cases g with
      | var a =>
          simp only [BC.Ty.substDecl] at hu
          exact hE a hh hP (by rw [← hu]; exact .consAdt hd hex hF h') himg
      | adt T' αs_g τs_g =>
          simp only [BC.Ty.substDecl, BC.Ty.adt.injEq] at hu
          obtain ⟨rfl, hαu, rfl⟩ := hu
          have hαg : αs_g = (αs_g.map BC.LftVar.toFree?).map BC.LftVar.ofOpt := by
            rw [List.map_map]
            conv_lhs => rw [← List.map_id αs_g]
            refine List.map_congr_left fun x hx => ?_
            obtain ⟨y, -, hy⟩ := List.mem_map.mp
              (hαu ▸ List.mem_map_of_mem (f := B.substLftVar (αs₀.map BC.LftVar.ofOpt)) hx)
            rcases x with _ | ⟨a | c⟩
            · rfl
            · simp [BC.LftVar.ofOpt, BC.LftVar.toFree?]
            · simp only [BC.TypeDecl.substLftVar] at hy
              cases y with
              | none => simp [BC.LftVar.ofOpt] at hy
              | some z => simp [BC.LftVar.ofOpt] at hy
          set βs := αs_g.map BC.LftVar.toFree? with hβs
          rw [hαg, BC.TypeDecl.map_substLftVar_ofOpt] at hαu
          have hαs : αs = βs.map (fun x => x.bind (B.lftArg αs₀)) :=
            List.map_injective_iff.mpr (fun x y h => BC.LftVar.ofOpt_inj.mp h) hαu
          subst hαs
          rw [hαg] at hw hne hl
          obtain ⟨⟨T_d', hd', hlα, hlτ⟩, hargs, -⟩ := BC.Ty.WellFormed.adt_iff.mp hw
          obtain rfl := hd.unique hd'
          rw [← BC.TypeDecl.fieldTypes_substDecl hD hd (le_of_eq hlτ), List.getElem?_map]
            at hF
          obtain ⟨F_g, hFg, rfl⟩ := Option.map_eq_some_iff.mp hF
          have hmem := List.mem_of_getElem? hFg
          obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp hFg
          have hwF : F_g.WellFormed D Δ_d := by
            obtain ⟨-, rfl⟩ := List.getElem?_eq_some_iff.mp hFg
            exact BC.TypeDecl.fieldTypes_wellFormed hD hd hw _ hk
          simp only [BC.Ty.noEmptyLifetime] at hne
          have hhF : BC.Forgettable D Δ_d Γ_d Α ins F_g := by
            refine hh _ hd n [] _ ?_
            rw [show ([] : List (Option Lifetime)) = List.replicate 0 none from rfl,
              BC.TypeDecl.fieldTypesExists_replicate_none]
            simpa [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt] using hmem
          /- `∅` may remain in the layout annotations of the field type: fill them by a lifetime
             not bound by `B`, which changes neither the instantiation by `B` nor the lifetimes
             (`BC.TypeDecl.fieldTypes_fillEmpty_kit`). -/
          obtain ⟨η, hη⟩ := Infinite.exists_notMem_finset B.boundLifetimes
          obtain ⟨hneF, hwF', hlF, hfF⟩ := BC.TypeDecl.fieldTypes_fillEmpty_kit hD hd
            (by simpa using hlα) (fun β hβ hβn => hne.1 (BC.LftVar.ofOpt β)
              (List.mem_map_of_mem hβ) (by simp [hβn, BC.LftVar.ofOpt])) hne.2 hex hmem hwF η
          exact ih himg hP' (BC.Ty.substDecl_fillEmpty hη F_g _ _).symm
            (.of_forgettable hD hwF' hneF
              (fun a ha => hl a (Env.fieldTypes_lifetimes_subset_arl hmem (hlF ▸ ha)))
              (hfF Γ_d Α ins hhF))
      | _ => simp [BC.Ty.substDecl] at hu
  | @variants T τs_v V m k υs υ u' P' hlk hk h' ih =>
      intro hP g hu hg
      have hP' : P'.length ≤ N := by simp only [List.length_cons] at hP; omega
      obtain ⟨hw, hne, hl, Α, ins, hh⟩ := hg
      cases g with
      | var a =>
          simp only [BC.Ty.substDecl] at hu
          exact hE a hh hP (by rw [← hu]; exact .variants hlk hk h') himg
      | variants T' gτs gV =>
          rw [BC.Ty.substDecl_variants] at hu
          simp only [BC.Ty.variants.injEq] at hu
          obtain ⟨-, -, rfl⟩ := hu
          obtain ⟨gυs, hgl, rfl⟩ := BC.Variants.lookup_map_optMap_eq_some.mp hlk
          rw [List.getElem?_map] at hk
          obtain ⟨g', hg', rfl⟩ := Option.map_eq_some_iff.mp hk
          have hm := List.mem_of_getElem? hg'
          have hmV := BC.Variants.lookup_mem hgl
          simp only [BC.Ty.noEmptyLifetime] at hne
          have hwg : g'.WellFormed D Δ_d := by
            obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hg'
            exact (BC.Ty.WellFormed.variants_inv hw).2 _ _ hgl _ hk'
          exact ih himg hP' rfl (.of_forgettable hD hwg (hne.2 _ hmV _ hm)
            (fun a ha => hl a (BC.Ty.mem_lifetimes_variants.mpr ⟨gυs, hmV, g', hm, ha⟩))
            (hh _ hmV _ hm))
      | _ => simp [BC.Ty.substDecl] at hu

/-- **The dead clause of a mutable-borrow image inside an instantiated field type of an endable
    ADT type** (round 30; round 50: every case, the former residue ARL-ADT-DEAD closed;
    `reports/bc3-inv-arl.md` §2.2, §4, `reports/bc3-atk-arl.md` C5′–C7). Pending
    (Endable-Adt-Pending, `Forgettable(Γ, ∅, false, T<αs, τs>)`): the field type is forgettable
    (`BC.ForgetHead`'s ADT clause), and its kill-step at the dead region is the dead clause
    (`Env.forgetHead_arlPath_kill`, `kill(Γ, b) = Γ`). Non-pending: a declared node of the field
    type (`Env.arlPath_deadClause_decl`); a forget-marked type argument reached is endable
    (Endable-Adt), and the descent continues there (`hrec`, at a shorter path). -/
theorem Env.arlPath_deadClause_adtField {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} (hD : D.WellFormed) {T : String} {T_d : BC.TypeDecl} {n k : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {F : BC.Ty} {P : BC.PathElems}
    {img : BC.Ty} (hd : D.HasTypeDecl T T_d) (hex : T_d.ctorExists n = [])
    (hF : (T_d.fieldTypes n αs τs)[k]? = some F)
    (hwf : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ)
    (hend : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).Endable D Δ Γ)
    (hp : BC.Ty.ArlPathAt D F P img) {b : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (himg : Env.ArlMBImg img b τ'_p τ'_c) (hb : BC.LftDead Γ b)
    (hrec : ∀ {τ : BC.Ty} {Q : BC.PathElems} {img' : BC.Ty},
      BC.Ty.ArlPathAt D τ Q img' → Q.length ≤ P.length → Env.ArlMBImg img' b τ'_p τ'_c →
      τ.WellFormed D Δ → τ.Endable D Δ Γ → BC.Subtype D Δ Γ ∅ τ'_c τ'_p) :
    BC.Subtype D Δ Γ ∅ τ'_c τ'_p := by
  obtain ⟨T_d', hd', hcase⟩ := BC.Ty.Endable_adt.mp hend
  obtain rfl := hd.unique hd'
  obtain ⟨⟨T_d'', hd'', hlenα, hlenτ⟩, hargs, -⟩ := BC.Ty.WellFormed.adt_iff.mp hwf
  obtain rfl := hd.unique hd''
  simp only [List.length_map] at hlenα
  obtain ⟨hk, hFk⟩ := List.getElem?_eq_some_iff.mp hF
  have hwF : F.WellFormed D Δ := hFk ▸ BC.TypeDecl.fieldTypes_wellFormed hD hd hwf _ hk
  by_cases hpend : BC.AdtLftPending Γ αs
  · rw [if_pos hpend] at hcase
    have hh := hcase.forgetHead hD hwf
    have hFf : BC.Forgettable D Δ Γ ∅ false F := by
      refine hh _ hd n [] _ ?_
      rw [show ([] : List (Option Lifetime)) = List.replicate 0 none from rfl,
        BC.TypeDecl.fieldTypesExists_replicate_none]
      simpa [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt] using
        List.mem_of_getElem? hF
    have hk' := Env.forgetHead_arlPath_kill hD hp himg hwF (hFf.forgetHead hD hwF)
    rwa [BC.LftCtx.kill_eq_of_dead hb] at hk'
  rw [if_neg hpend] at hcase
  have hcons := (hD.typeDecl hd).1
  have hτf' := hF
  rw [← BC.TypeDecl.fieldTypes_of_ctorExists_nil hex αs τs []] at hτf'
  simp only [BC.TypeDecl.fieldTypesExists_eq_substDecl, List.getElem?_map] at hτf'
  obtain ⟨f, hf, hfτ⟩ := Option.map_eq_some_iff.mp hτf'
  have hn : n < T_d.constructors.length := by
    by_contra hn
    simp [BC.TypeDecl.ctor, List.getElem?_eq_none (show T_d.constructors.length ≤ n by omega),
      BC.Constructor.types] at hf
  have hctor : T_d.ctor n ∈ T_d.constructors := by
    simp only [BC.TypeDecl.ctor, List.getElem?_eq_getElem hn, Option.getD_some]
    exact List.getElem_mem hn
  have hfmem : f ∈ (T_d.ctor n).types := List.mem_of_getElem? hf
  have hfw : f.WellFormed D T_d.tyVarCtx := by
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hfmem
    exact (hD.wellFormedCtors hd).types hctor i hi
  have hdecl : BC.Forgettable D T_d.tyVarCtx (T_d.ctorLftCtx n hcons) ∅ false f :=
    (hD.typeDecl hd).2.2.2.2.2.1.types hn hfmem
  refine Env.arlPath_deadClause_decl hD hb (B := T_d.ctorBinders n)
    (αs₀ := T_d.lifetimes.mapIdx (fun i _ => αs[i]?.getD none) ++ []) (τs := τs)
    (BC.TypeDecl.ctorBinders_lifetimes_nodup hcons hn)
    (by simp [BC.TypeDecl.ctorBinders, hex]) (fun x hx hdx => ?_) (N := P.length)
    (fun a ha Q img' hQ hp' himg' => ?_) hp himg le_rfl hfτ.symm
    (.of_forgettable hD hfw (hcons.2.2.1 _ hctor f hfmem) (fun a ha => ?_) hdecl)
  · simp only [List.append_nil, List.mem_mapIdx] at hx
    obtain ⟨i, hi, rfl⟩ := hx
    have hiα : i < αs.length := by omega
    simp only [List.getElem?_eq_getElem hiα, Option.getD_some] at hdx
    exact hpend ⟨i, hiα, hdx⟩
  · have ha' := ha
    simp only [BC.TyVarForget, BC.TypeDecl.tyVarCtx, Set.mem_ofPred_eq] at ha'
    obtain ⟨j, hj, -, heq⟩ := ha'
    simp only [BC.TyVarConstraint.mk.injEq, and_true] at heq
    have hjτ : j < τs.length := by omega
    have harg : (T_d.tyArg τs a).getD (.var a) = τs[j] := by
      subst heq
      rw [BC.TypeDecl.tyArg_getElem hcons.2.2.2.2.2.1 hj, List.getElem?_eq_getElem hjτ,
        Option.getD_some]
    have hp'' : BC.Ty.ArlPathAt D τs[j] Q img' := by
      rw [← harg]
      exact hp'
    have hea := BC.Ty.Endable.tyArg hcons.2.2.2.2.2.1 hlenτ hcase ha
    rw [harg] at hea
    exact hrec hp'' hQ himg' (hargs _ (List.getElem_mem hjτ)) hea
  · have hall := (hcons.1 _ hctor f hfmem).1 ha
    simp only [BC.TypeDecl.ctorExists] at hex
    simp only [BC.TypeDecl.boundLifetimes, BC.TypeDecl.ctorBinders, BC.TypeDecl.ctorExists, hex,
      List.map_nil, List.append_nil] at hall ⊢
    simpa using hall

/-- `Env.arlPath_deadClause` by strong induction on the length of the path (an ADT layer consumes
    a field element; the descent below it continues at a shorter path). -/
theorem Env.arlPath_deadClause_len {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {b : Option Lifetime} {τ'_p τ'_c : BC.Ty} (hb : BC.LftDead Γ b)
    (N : Nat) : ∀ {τ : BC.Ty} {P : BC.PathElems} {img : BC.Ty},
      BC.Ty.ArlPathAt D τ P img → Env.ArlMBImg img b τ'_p τ'_c → P.length ≤ N →
      τ.WellFormed D Δ → τ.Endable D Δ Γ → BC.Subtype D Δ Γ ∅ τ'_c τ'_p := by
  induction N using Nat.strong_induction_on with
  | _ N IH =>
  intro τ P img h himg
  induction h with
  | nil => exact fun _ _ he => himg.endable_dead he hb
  | box _ ih =>
      intro hP hw he
      exact ih himg (by simp only [List.length_cons] at hP; omega)
        (BC.Ty.WellFormed.box_iff.mp hw) (BC.Ty.Endable_box.mp he)
  | tuple hget _ ih =>
      intro hP hw he
      exact ih himg (by simp only [List.length_cons] at hP; omega)
        (BC.Ty.WellFormed.tuple_iff.mp hw _ (List.mem_of_getElem? hget))
        (BC.Ty.Endable_tuple.mp he _ (List.mem_of_getElem? hget))
  | cons hget _ ih =>
      intro hP hw he
      exact ih himg (by simp only [List.length_cons] at hP; omega)
        ((BC.Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.mem_of_getElem? hget))
        (BC.Ty.Endable_cons.mp he _ (List.mem_of_getElem? hget))
  | mutBorrow _ ih =>
      intro hP hw he
      cases he with
      | mutBorrow hv _ hc =>
          simp only [BC.Ty.mutBorrow.injEq] at hv
          obtain ⟨-, -, rfl⟩ := hv
          exact ih himg (by simp only [List.length_cons] at hP; omega)
            (BC.Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1 hc
      | lit hv | var hv | box hv | tuple hv | shrBorrow hv | mutLoan hv | shrLoan hv
      | resBorrow hv | resLoan hv | bot hv | fnPtr hv | adtPending hv | adt hv | cons hv
      | symbolic hv | ifThenElse hv | variants hv => simp only [reduceCtorEq] at hv
  | mutLoan _ ih =>
      intro hP hw he
      cases he with
      | mutLoan hv hc =>
          simp only [BC.Ty.mutLoan.injEq] at hv
          obtain ⟨-, rfl⟩ := hv
          exact ih himg hP (BC.Ty.WellFormed.mutLoan_iff.mp hw).1 hc
      | lit hv | var hv | box hv | tuple hv | mutBorrow hv | shrBorrow hv | shrLoan hv
      | resBorrow hv | resLoan hv | bot hv | fnPtr hv | adtPending hv | adt hv | cons hv
      | symbolic hv | ifThenElse hv | variants hv => simp only [reduceCtorEq] at hv
  | shrLoan _ ih =>
      intro hP hw he
      cases he with
      | shrLoan hv hc =>
          simp only [BC.Ty.shrLoan.injEq] at hv
          obtain ⟨-, rfl⟩ := hv
          exact ih himg hP (BC.Ty.WellFormed.shrLoan_iff.mp hw).1 hc
      | lit hv | var hv | box hv | tuple hv | mutBorrow hv | shrBorrow hv | mutLoan hv
      | resBorrow hv | resLoan hv | bot hv | fnPtr hv | adtPending hv | adt hv | cons hv
      | symbolic hv | ifThenElse hv | variants hv => simp only [reduceCtorEq] at hv
  | resLoan _ ih =>
      intro hP hw he
      obtain ⟨-, -, -, -, hfw, -, hβw⟩ := BC.Ty.WellFormed.resLoan_iff.mp hw
      cases he with
      | resLoan hv _ hf _ =>
          simp only [BC.Ty.resLoan.injEq] at hv
          obtain ⟨-, -, -, rfl, rfl⟩ := hv
          exact ih himg hP (BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hfw, hβw⟩)
            (BC.Ty.Endable.mutLoan rfl hf)
      | lit hv | var hv | box hv | tuple hv | mutBorrow hv | shrBorrow hv | mutLoan hv
      | shrLoan hv | resBorrow hv | bot hv | fnPtr hv | adtPending hv | adt hv | cons hv
      | symbolic hv | ifThenElse hv | variants hv => simp only [reduceCtorEq] at hv
  | resBorrow _ ih =>
      intro hP hw he
      obtain ⟨hcw, hpw, hfw, -, hβw⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hw
      cases he with
      | resBorrow hv hp hd =>
          simp only [BC.Ty.resBorrow.injEq] at hv
          obtain ⟨-, rfl, rfl, rfl⟩ := hv
          exact ih himg hP (BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hcw.symm, hfw, hpw, hβw⟩)
            (BC.Ty.Endable.mutBorrow rfl hd hp)
      | lit hv | var hv | box hv | tuple hv | mutBorrow hv | shrBorrow hv | mutLoan hv
      | shrLoan hv | resLoan hv | bot hv | fnPtr hv | adtPending hv | adt hv | cons hv
      | symbolic hv | ifThenElse hv | variants hv => simp only [reduceCtorEq] at hv
  | @consAdt T T_d n k αs τs F u P' hd hex hF hp _ =>
      intro hP hw he
      have hlt : P'.length < N := by simp only [List.length_cons] at hP; omega
      exact Env.arlPath_deadClause_adtField hD hd hex hF hw he hp himg hb
        fun h' hQ himg' hw' he' => IH _ hlt h' himg' hQ hw' he'
  | variants hl hk _ ih =>
      intro hP hw he
      obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hk
      cases he with
      | variants hv hf =>
          simp only [BC.Ty.variants.injEq] at hv
          obtain ⟨-, -, rfl⟩ := hv
          exact ih himg (by simp only [List.length_cons] at hP; omega)
            ((BC.Ty.WellFormed.variants_inv hw).2 _ _ hl _ hk') (hf _ _ hl _ hk')
      | lit hv | var hv | box hv | tuple hv | mutBorrow hv | shrBorrow hv | mutLoan hv
      | shrLoan hv | resBorrow hv | resLoan hv | bot hv | fnPtr hv | adtPending hv | adt hv
      | cons hv | symbolic hv | ifThenElse hv => simp only [reduceCtorEq] at hv

/-- **The dead clause of a mutable-borrow image read through the transparent layers of an endable
    type** (round 30; replaces `BC.Ty.ArlPathAt.endable`): BC's `endable` descends along the
    structural clauses, Endable-MutableLoan, -SharedLoan, the future type of Endable-ReservedLoan
    and the mutable borrow type of Endable-ReservedBorrow to the image, whose dead clause is
    `Env.ArlMBImg.endable_dead`; an ADT layer (Subtype-Cons-Adt) is
    `Env.arlPath_deadClause_adtField` (round 50: proved). -/
theorem Env.arlPath_deadClause {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {b : Option Lifetime} {τ'_p τ'_c : BC.Ty} (hb : BC.LftDead Γ b)
    {τ : BC.Ty} {P : BC.PathElems} {img : BC.Ty} (h : BC.Ty.ArlPathAt D τ P img)
    (himg : Env.ArlMBImg img b τ'_p τ'_c) (hw : τ.WellFormed D Δ) (he : τ.Endable D Δ Γ) :
    BC.Subtype D Δ Γ ∅ τ'_c τ'_p :=
  Env.arlPath_deadClause_len hD hb _ h himg le_rfl hw he

/-- **(T) tie + the step's BC `endable` ⇒ `M`'s full form** (R27.35 §1;
    `reports/bc3-refute-r2735.md` §3; round 25: through loan types; round 30: through ADT types).
    `Env.arlDeadFull_of_endable` generalized to every mutable-borrow image (`Env.ArlMBImg`: the
    mutable borrow type, or the reserved-borrow type above it, refuter-wrapv §3.2 (c)) read
    through the transparent layers of the stored future type `⌊β mut τ_f⌋`
    (`BC.Ty.ArlPathAt`). For a current-frame root whose BC view is endable, `M` tied to its
    image in `Γ^Ω` (a hidden-free index), the image region dead: `endable` reaches `τ_f`
    (`Value.endable_arl_future_root`), its dead clause at the image holds in `Γ`
    (`Env.arlPath_deadClause`; the image region is dead in `Γ`, not being hidden), moves to `Γ^Ω`
    (hidden-free: `Env.activated_region_visible`, `BC.Subtype.hctx_of_not_mem`), and closes the
    tie (`HasType.full_of_deadClause`). -/
theorem Env.arlFull_of_tie_endable_arlPath {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hup : Env.UpWf Γ Ω)
    {p : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime}
    {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {R : BC.PathElems}
    {α : Lifetime} {τ_p : BC.Ty} {w : Value} {b : Option Lifetime} {τ'_p τ'_c img : BC.Ty}
    {Α' : BC.LftSet}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c))
    (hE : root.toBC.Endable D Δ.toBC Γ)
    (hst : BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) R img)
    (himg : Env.ArlMBImg img b τ'_p τ'_c)
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.mutBorrow (some α) τ_p w.toBC)
      (.mutBorrow b τ'_p τ'_c))
    (hfree : ∀ η, some η ∈ Α' → Env.NotHiddenOrUp Γ Ω η)
    (hα : α ∈ Ω.hidden) (hαp : α ∉ Env.prot Γ Ω) (hb : BC.LftDead (Env.hctx Γ Ω) b) :
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p ∨
      (BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false (.mutBorrow (some α) τ_p w.toBC) ∧
        BC.Compat D (.mutBorrow (some α) τ_p w.toBC) (.mutBorrow b τ'_p τ'_c)) := by
  have hD : D.WellFormed := hwf.declsWf
  have hQs : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ (List.mem_of_getElem? hget))
    hQs
  obtain ⟨-, hbcwf, -, -⟩ := hwfK
  have hτfwf : τ_f.WellFormed D Δ.toBC := (BC.Ty.WellFormed.resLoan_iff.mp hbcwf).2.2.2.2.1
  have hXwf : (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hτfwf, BC.LftVar.LC_ofOpt [] β⟩
  have hiwf : img.WellFormed D Δ.toBC := hst.wellFormed hD hXwf
  have hXe : (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).Endable D Δ.toBC Γ :=
    .mutLoan (α := β) (by simp only [BC.LftVar.monadLift_eq_ofOpt])
      (Value.endable_arl_future_root hE hvis hrK)
  have hdis := Env.activated_region_visible hhw hget hrK hvis
    (τ := .mutLoan (BC.LftVar.ofOpt β) τ_f) (by simp [Value.actStored])
  have hX : ∀ z ∈ Ω.hidden, z ∉ img.lifetimes := by
    intro z hz hzl
    have hm : z ∈ Ω.hidden.toFinset ∩ (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hz, hst.lifetimes_subset hzl⟩
    rw [hdis] at hm
    exact Finset.notMem_empty z hm
  have hbΓ : BC.LftDead Γ b := by
    cases b with
    | none => exact .emptyDead rfl
    | some b₀ =>
        cases hb with
        | dead hα_eq hn =>
            cases hα_eq
            exact .dead rfl fun hl => hn ((Env.hctx_live_mem_iff Γ Ω _).mpr (.inl hl))
        | emptyDead h => cases h
  obtain ⟨hpw, hcw, hpl, hcl⟩ := himg.parts_arlPath hiwf
  have hcp := Env.arlPath_deadClause hD hbΓ hst himg hXwf hXe
  have hcp' := BC.Subtype.hctx_of_not_mem (Ω := Ω) hD (fun z hz hzc => hX z hz (hcl hzc))
    (fun z hz hzp => hX z hz (hpl hzp)) hcw.toL (hcw.closed _) (hpw.closed _) hcp
  exact HasType.full_of_deadClause hsub (Env.filterLe_hiddenUnprot_dead hhw hup hα hαp hfree) hcp'

end BorrowCheck.LLBCA
