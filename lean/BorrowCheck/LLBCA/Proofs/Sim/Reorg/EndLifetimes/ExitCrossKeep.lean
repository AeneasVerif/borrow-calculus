module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveArlShapes
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveArlAdt
public import BorrowCheck.BC.Proofs.StructPathInv
public import BorrowCheck.BC.Proofs.ReplaceBotPre
public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.DeadRightReplace
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.StoredFullWrap

/-!
# The kill-steps of a borrow crossed by an End-exit WRAP (G-out′ inversion, round m12)

`reports/bc3-w4-m12.md` §1. A WRAP of the walk's violator `M` below a crossed mutable borrow `E`
replaces `M`'s node of `E`'s content by `⊥(toBC M)`. `E`'s forms at the source are typings
`toBC u₀ ≤ σ` of its old content. They survive the replacement unless the node of `σ` at `M`'s
position (or above it) is one the `⊥` cannot reach: a live mutable-borrow type whose region is
below `M`'s view, a non-structural node other than `⊥`, or a mutable borrow crossed on the way.

- `Env.FksAt.of_retyped`: the clauses of `frozen_kill_steps` at a kept position whose content
  was retyped in every killed context.
- The promise tie of an activated reserved loan at a crossed borrow (`BC.SubtypeTF.crossTie_cases`,
  `BC.SubtypeTF.mbTarget_src`, `Env.arlTie_open`, rounds m13–m14).

Round m15: the keep itself (formerly `BC.SubtypeTF.wrapMB_keep` / `normMB_keep` with the gaps
`Env.CrossKeepGap` / `Env.CrossNormGap`) is the derivation-induction keep of
`ExitCrossKeepRec.lean` (`BC.KeepCkr.keep`, `Env.wrapCross_retype_or_rec`,
`Env.normCross_retype_or_rec`).
-/

@[expose] public section

namespace BorrowCheck.BC

/-- A node with a structural head below a `⊥` (trans-free): Subtype-Bot, with its premises. -/
theorem _root_.BorrowCheck.LLBCA.BC.SubtypeTF.bot_inv_structHead_fw {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {v A : BC.Ty} (h : BC.SubtypeTF D Δ Γ Α v (.bot A))
    (hv : v.StructHead) :
    BC.Forgettable D Δ Γ Α false v ∧ BC.Compat D A v ∧ A.WellFormed D Δ := by
  cases h with
  | refl he =>
      subst he
      exact hv.elim
  | bot h0 h1 hf hc hwA =>
      subst h0
      simp only [BC.Ty.bot.injEq] at h1
      subst h1
      exact ⟨hf, hc, hwA⟩
  | _ => simp_all [BC.Ty.StructHead]

/-- **A structural head above a mutable borrow type: the promise tie or Dead-Right only**
    (round m14): the target is a mutable borrow type whose promise is below the source's
    (Subtype-Refl, Subtype-MutableBorrow, or Subtype-MutableBorrow-Dead-Right with the premises of
    Subtype-MutableBorrow), or the two are related only by Subtype-MutableBorrow-Dead-Right. -/
theorem SubtypeTF.mutBorrow_tie_or_onlyDR {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} {α : Option Lifetime} {p c t : Ty}
    (h : SubtypeTF D Δ Γ Α (.mutBorrow (LftVar.ofOpt α) p c) t) (ht : t.StructHead) :
    (∃ (b : Option LftVar) (A_f C_f : Ty), t = .mutBorrow b A_f C_f ∧
        SubtypeTF D Δ Γ ∅ A_f p) ∨
      ∃ (b : Option Lifetime) (p' c' : Ty), t = .mutBorrow (LftVar.ofOpt b) p' c' ∧
        SubtypeTF.OnlyDeadRight D Δ Γ Α α b p c p' c' := by
  cases h with
  | refl he => exact .inl ⟨_, p, c, he.symm, .refl rfl⟩
  | @mutBorrow _ _ _ _ α' β' _ _ _ _ h0 h1 _ hp =>
      simp only [Ty.mutBorrow.injEq] at h0
      obtain ⟨-, rfl, rfl⟩ := h0
      exact .inl ⟨_, _, _, h1, hp⟩
  | @mutBorrowDeadRight _ _ _ _ α' τ'_p τ'_c h1 hd _ _ _ =>
      by_cases hall : LftGe Γ α α' ∧ SubtypeTF D Δ Γ ∅ τ'_p p ∧
          SubtypeTF D Δ Γ (LftSet.filterLe Γ α Α) c τ'_c ∧ τ'_p.WellFormed D Δ
      · exact .inl ⟨_, _, _, h1, hall.2.1⟩
      · exact .inr ⟨α', τ'_p, τ'_c, by simpa only [LftVar.monadLift_eq_ofOpt] using h1, hd, hall⟩
  | literalValue | symbolicElim | symbolicSubtype | ifThenElse | shrBorrow | mutLoan | shrLoan
    | resLoan | resBorrow | resLoanRight | resBorrowRight | bot | mutLoanRightForget
    | mutLoanRight | shrLoanRight | adt | consAdt | adtStructAdt | fnPtr | shrBorrowDeadRight =>
      subst_vars
      exact (ht : False).elim
  | symbolicLeft | resLoanLeft | resBorrowLeft | shrLoanSubsumed | box | tuple | mutLoanDeadLeft
    | shrLoanDeadLeft | cons | adtStruct | variants | consVariants | variantsAdt | adtVariants
    | variantsStruct | variantsCons =>
      simp only [reduceCtorEq] at *

/-- **The future type's node at a crossed mutable borrow** (round m14, the activated reserved
    loan's re-check `σv ≤ τ_f` inverted at a mutable borrow `&β' mut (σ | c)` of `σv` at the
    structural path `R'`): `τ_f` has a non-structural node at a prefix of `R'` (or at `R'`), a
    mutable borrow crossed by `R'` (or the one at `R'`) is related only by
    Subtype-MutableBorrow-Dead-Right, or `τ_f` has a mutable borrow type `&b mut (A_f | C_f)` at
    `R'` with the promise tie `A_f ≤ σ` (index `∅`). -/
theorem SubtypeTF.crossTie_cases {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {σv τ_f : Ty} (hwf : σv.WellFormed D Δ) (hsub : SubtypeTF D Δ Γ Α σv τ_f)
    {R' : PathElems} {β' : Option Lifetime} {σ c : Ty}
    (hc : Ty.StructAt σv R' (.mutBorrow (LftVar.ofOpt β') σ c)) (S' : PathElems) :
    (∃ (Q₁ Q₂ : PathElems) (τ₁ : Ty), R' = Q₁ ++ Q₂ ∧ Ty.StructAt τ_f Q₁ τ₁ ∧
        ¬ τ₁.StructHead) ∨
      SubtypeTF.DeadRightAlong D Δ Γ Α σv τ_f (R' ++ .deref :: S') ∨
      ∃ (b : Option LftVar) (A_f C_f : Ty), Ty.StructAt τ_f R' (.mutBorrow b A_f C_f) ∧
        SubtypeTF D Δ Γ ∅ A_f σ := by
  rcases SubtypeTF.structPath_inv hc hwf hsub with ⟨τu, hstu, hsubu, -⟩ |
      ⟨Q₁, e, Q₂, τ₂, hQ, hst₂, hn₂⟩ | hdr
  · by_cases hsh : τu.StructHead
    · rcases SubtypeTF.mutBorrow_tie_or_onlyDR hsubu hsh with ⟨b, A_f, C_f, rfl, h⟩ |
          ⟨b, p', c', rfl, hodr⟩
      · exact .inr (.inr ⟨b, A_f, C_f, hstu, h⟩)
      · refine .inr (.inl ⟨R', S', β', b, σ, c, p', c', rfl, ?_, ?_, hodr⟩)
        · simpa only [LftVar.monadLift_eq_ofOpt] using hc
        · simpa only [LftVar.monadLift_eq_ofOpt] using hstu
    · exact .inl ⟨R', [], τu, by simp, hstu, hsh⟩
  · exact .inl ⟨Q₁, e :: Q₂, τ₂, hQ, hst₂, hn₂⟩
  · obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, rfl, h₁, h₂, h₃⟩ := hdr
    exact .inr (.inl ⟨Q₁, Q₂ ++ .deref :: S', α, β, τ_p, τ_c, τ'_p, τ'_c, by simp, h₁, h₂, h₃⟩)

/-- The outcome of `SubtypeTF.mbTarget_src`: a mutable-borrow type `&b mut` of the target at a
    structural path is bounded by a region of the source (the empty one, or a lifetime the
    source mentions), or `b` is dead, or the target has a dead mutable borrow above it. -/
def SubtypeTF.MbSrcOut (Γ : LftCtx) (s t : Ty) (Q : PathElems) (b : Lifetime) : Prop :=
  (∃ α : Option Lifetime, (α = none ∨ ∃ a, α = some a ∧ a ∈ s.lifetimes) ∧
      LftLe Γ (some b) α) ∨
    LftDead Γ (some b) ∨
    (∃ (Q₁ Q₂ : PathElems) (β : Option Lifetime) (p' c' : Ty), Q = Q₁ ++ .deref :: Q₂ ∧
      Ty.StructAt t Q₁ (.mutBorrow β p' c') ∧ LftDead Γ β)

namespace SubtypeTF.MbSrcOut

variable {Γ : LftCtx} {b : Lifetime}

theorem mono {s s' t : Ty} {Q : PathElems} (h : SubtypeTF.MbSrcOut Γ s' t Q b)
    (hs : s'.lifetimes ⊆ s.lifetimes) : SubtypeTF.MbSrcOut Γ s t Q b := by
  rcases h with ⟨α, hα, hle⟩ | hd | hdr
  · refine .inl ⟨α, ?_, hle⟩
    rcases hα with rfl | ⟨a, rfl, ha⟩
    · exact .inl rfl
    · exact .inr ⟨a, rfl, hs ha⟩
  · exact .inr (.inl hd)
  · exact .inr (.inr hdr)

theorem lift {s s' t t' : Ty} {e : PathElem} {Q : PathElems}
    (hs : s.lifetimes ⊆ s'.lifetimes)
    (ht : ∀ {P u}, Ty.StructAt t P u → Ty.StructAt t' (e :: P) u)
    (h : SubtypeTF.MbSrcOut Γ s t Q b) : SubtypeTF.MbSrcOut Γ s' t' (e :: Q) b := by
  rcases (h.mono hs) with hl | hd | ⟨Q₁, Q₂, β, p', c', hQ, hst, hd⟩
  · exact .inl hl
  · exact .inr (.inl hd)
  · exact .inr (.inr ⟨e :: Q₁, Q₂, β, p', c', by rw [hQ]; rfl, ht hst, hd⟩)

end SubtypeTF.MbSrcOut

/-- Proof-only (round m638B): **an immediate component of a type** (every argument, field, entry
    of a present variant, instantiated field type of a folded ADT at any constructor, borrow and
    loan parts, branches; not the components of a function pointer, which are under its
    binders). -/
inductive Ty.ChildV_m638B (D : DeclCtx) : Ty → Ty → Prop
  | box {τ : Ty} : Ty.ChildV_m638B D (.box τ) τ
  | tuple {τs : List Ty} {τ : Ty} : τ ∈ τs → Ty.ChildV_m638B D (.tuple τs) τ
  | consArg {T : String} {n : Nat} {τs υs : List Ty} {τ : Ty} :
      τ ∈ τs → Ty.ChildV_m638B D (.cons T n τs υs) τ
  | cons {T : String} {n : Nat} {τs υs : List Ty} {υ : Ty} :
      υ ∈ υs → Ty.ChildV_m638B D (.cons T n τs υs) υ
  | adtArg {T : String} {αs : List (Option LftVar)} {τs : List Ty} {τ : Ty} :
      τ ∈ τs → Ty.ChildV_m638B D (.adt T αs τs) τ
  | adt {T : String} {T_d : TypeDecl} {αs : List (Option LftVar)} {τs : List Ty} {m k : Nat}
      {φ : Ty} :
      D.HasTypeDecl T T_d → (T_d.fieldTypes m (αs.map LftVar.toFree?) τs)[k]? = some φ →
      Ty.ChildV_m638B D (.adt T αs τs) φ
  | variantsArg {T : String} {τs : List Ty} {V : List (Option (List Ty))} {τ : Ty} :
      τ ∈ τs → Ty.ChildV_m638B D (.variants T τs V) τ
  | variants {T : String} {τs : List Ty} {V : List (Option (List Ty))} {m : Nat} {υs : List Ty}
      {υ : Ty} :
      Variants.lookup V m = some υs → υ ∈ υs → Ty.ChildV_m638B D (.variants T τs V) υ
  | mutBorrowP {β : Option LftVar} {p c : Ty} : Ty.ChildV_m638B D (.mutBorrow β p c) p
  | mutBorrowC {β : Option LftVar} {p c : Ty} : Ty.ChildV_m638B D (.mutBorrow β p c) c
  | shrBorrow {β : Option LftVar} {τ : Ty} : Ty.ChildV_m638B D (.shrBorrow β τ) τ
  | mutLoan {β : Option LftVar} {τ : Ty} : Ty.ChildV_m638B D (.mutLoan β τ) τ
  | shrLoan {β : Option LftVar} {τ : Ty} : Ty.ChildV_m638B D (.shrLoan β τ) τ
  | resBorrowP {α β : Option LftVar} {τ_p τ_f : Ty} :
      Ty.ChildV_m638B D (.resBorrow α τ_p β τ_f) τ_p
  | resBorrowF {α β : Option LftVar} {τ_p τ_f : Ty} :
      Ty.ChildV_m638B D (.resBorrow α τ_p β τ_f) τ_f
  | resLoanP {α β : Option LftVar} {τ_p τ_c τ_f : Ty} :
      Ty.ChildV_m638B D (.resLoan α τ_p τ_c β τ_f) τ_p
  | resLoanC {α β : Option LftVar} {τ_p τ_c τ_f : Ty} :
      Ty.ChildV_m638B D (.resLoan α τ_p τ_c β τ_f) τ_c
  | resLoanF {α β : Option LftVar} {τ_p τ_c τ_f : Ty} :
      Ty.ChildV_m638B D (.resLoan α τ_p τ_c β τ_f) τ_f
  | bot {τ : Ty} : Ty.ChildV_m638B D (.bot τ) τ
  | ite0 {s : SymbolicId} {τ₀ τ₁ : Ty} : Ty.ChildV_m638B D (.ifThenElse s τ₀ τ₁) τ₀
  | ite1 {s : SymbolicId} {τ₀ τ₁ : Ty} : Ty.ChildV_m638B D (.ifThenElse s τ₀ τ₁) τ₁

/-- Proof-only (round m638B): the reflexive-transitive closure of `Ty.ChildV_m638B`. -/
inductive Ty.ReachV_m638B (D : DeclCtx) : Ty → Ty → Prop
  | refl {τ : Ty} : Ty.ReachV_m638B D τ τ
  | step {τ x u : Ty} : Ty.ChildV_m638B D τ x → Ty.ReachV_m638B D x u → Ty.ReachV_m638B D τ u

/-- Proof-only (round m638B): **every set of variants reachable in `τ` is inhabited**: it has the
    entry of some constructor, and (as WellFormed-Variants) one position per constructor of its
    declaration. The BC view of a well-formed LLBCα set of variants `v` has the entry of its actual
    constructor `n` (`n < |V|`, `Value.WellFormed`); the premise excludes the sets of variants that
    Subtype-Variants may empty, below which the trans-free cases `SubtypeTF.variantsStruct` /
    `SubtypeTF.variantsCons` relate an unconstrained constructor application. -/
def Ty.VariantsInhabited_m638B (D : DeclCtx) (τ : Ty) : Prop :=
  ∀ (T : String) (τs : List Ty) (V : List (Option (List Ty))),
    Ty.ReachV_m638B D τ (.variants T τs V) →
      (∃ (n : Nat) (υs : List Ty), Variants.lookup V n = some υs) ∧
      ∀ T_d : TypeDecl, D.HasTypeDecl T T_d → V.length = T_d.constructors.length

namespace Ty.VariantsInhabited_m638B

variable {D : DeclCtx}

/-- The predicate descends to a component. -/
theorem child {τ x : Ty} (h : Ty.VariantsInhabited_m638B D τ) (hc : Ty.ChildV_m638B D τ x) :
    Ty.VariantsInhabited_m638B D x :=
  fun T τs V hr => h T τs V (.step hc hr)

/-- The predicate at a set of variants itself. -/
theorem here {T : String} {τs : List Ty} {V : List (Option (List Ty))}
    (h : Ty.VariantsInhabited_m638B D (.variants T τs V)) :
    (∃ (n : Nat) (υs : List Ty), Variants.lookup V n = some υs) ∧
      ∀ T_d : TypeDecl, D.HasTypeDecl T T_d → V.length = T_d.constructors.length :=
  h T τs V .refl

/-- A literal type has no set of variants. -/
theorem lit (l : Literal.Ty) : Ty.VariantsInhabited_m638B D (.lit l) := by
  intro T τs V hr
  cases hr with
  | step hc _ => cases hc

/-- The mutable loan of a reserved loan's future type. -/
theorem resLoanFut {α β : Option LftVar} {τ_p τ_c τ_f : Ty}
    (h : Ty.VariantsInhabited_m638B D (.resLoan α τ_p τ_c β τ_f)) :
    Ty.VariantsInhabited_m638B D (.mutLoan β τ_f) := by
  intro T τs V hr
  cases hr with
  | step hc hr' =>
      cases hc
      exact h T τs V (.step .resLoanF hr')

/-- The mutable borrow a reserved borrow stands for. -/
theorem resBorrowRev {α β : Option LftVar} {τ_p τ_f : Ty}
    (h : Ty.VariantsInhabited_m638B D (.resBorrow α τ_p β τ_f)) :
    Ty.VariantsInhabited_m638B D (.mutBorrow β τ_f τ_p) := by
  intro T τs V hr
  cases hr with
  | step hc hr' =>
      cases hc with
      | mutBorrowP => exact h T τs V (.step .resBorrowF hr')
      | mutBorrowC => exact h T τs V (.step .resBorrowP hr')

/-- **The entry of the target's constructor in an inhabited source set of variants** below a
    constructor application `n` (`SubtypeTF.variantsCons`: no other entry). -/
theorem entry_cons {T : String} {τs : List Ty} {V : List (Option (List Ty))} {n : Nat}
    (h : Ty.VariantsInhabited_m638B D (.variants T τs V))
    (hnone : ∀ i, i ≠ n → Variants.lookup V i = none) :
    ∃ ws, Variants.lookup V n = some ws := by
  obtain ⟨⟨m, υs, hm⟩, -⟩ := h.here
  by_cases hmn : m = n
  · subst hmn
    exact ⟨υs, hm⟩
  · rw [hnone m hmn] at hm
    cases hm

/-- **The entry of the structure's constructor `0` in an inhabited source set of variants** of a
    one-constructor declaration (`SubtypeTF.variantsStruct`). -/
theorem entry_struct {T : String} {τs : List Ty} {V : List (Option (List Ty))} {T_d : TypeDecl}
    (h : Ty.VariantsInhabited_m638B D (.variants T τs V)) (hd : D.HasTypeDecl T T_d)
    (hone : T_d.constructors.length = 1) : ∃ ws, Variants.lookup V 0 = some ws := by
  obtain ⟨⟨m, υs, hm⟩, hlen⟩ := h.here
  have hlt := Variants.lt_length_of_lookup hm
  rw [hlen T_d hd, hone] at hlt
  obtain rfl : m = 0 := by omega
  exact ⟨υs, hm⟩

end Ty.VariantsInhabited_m638B

/-- **A mutable-borrow type of the target at a structural path is bounded by the source's
    lifetimes** (G-out′ last row, round m14; replaces round m13's `SubtypeTF.mbTarget_cases`,
    continued through the source's non-structural nodes): the left rules (Subtype-MutableLoan-Dead-Left,
    Subtype-SharedLoan-Dead-Left, Subtype-SharedLoan-Subsumed, the reserved left rules, the
    symbolic focus) continue with a part of the source, and Subtype-Adt-Struct with an
    instantiated field type, which mentions only the ADT's lifetimes. Round m638B: the source's
    sets of variants are inhabited (`Ty.VariantsInhabited_m638B`), so `SubtypeTF.variantsStruct` /
    `SubtypeTF.variantsCons` relate the target's fields to the fields of the source's entry. -/
theorem SubtypeTF.mbTarget_src {D : DeclCtx} {Δ : TyVarCtx} {b : Lifetime} {Γ : LftCtx}
    {Α : LftSet} {s t : Ty} (h : SubtypeTF D Δ Γ Α s t) :
    Ty.VariantsInhabited_m638B D s → ∀ {Q : PathElems} {n p c : Ty}, Ty.StructAt t Q n →
      n = .mutBorrow (some (LftVar.free b)) p c → SubtypeTF.MbSrcOut Γ s t Q b := by
  have hfold : ∀ {l : List Ty} {x : Ty}, x ∈ l →
      x.lifetimes ⊆ l.foldl (fun acc τ => acc ∪ τ.lifetimes) ∅ := fun hx _ ha =>
    (Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨_, hx, ha⟩)
  induction h using SubtypeTF.rec (motive_2 := fun _ _ _ _ _ => True) with
  | refl he =>
      intro _ Q n p c hQ hn
      subst he hn
      refine .inl ⟨some b, .inr ⟨b, rfl, hQ.lifetimes_subset ?_⟩, .refl⟩
      simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]
  | literalValue | symbolicElim | symbolicSubtype | ifThenElse | shrBorrow | mutLoan | shrLoan
    | resLoan | resBorrow | resLoanRight | resBorrowRight | bot | shrBorrowDeadRight
    | mutLoanRightForget | mutLoanRight | shrLoanRight | adt | consAdt | adtStructAdt | fnPtr
    | variants | consVariants | variantsAdt | adtVariants =>
      intro _ Q n p c hQ hn
      subst hn
      have hh := hQ.structHead trivial
      subst_vars
      simp [Ty.StructHead, Literal.Val.toType] at hh
  | symbolicLeft hs _ ih =>
      intro _ Q n p c hQ hn
      subst hs
      exact (ih (Ty.VariantsInhabited_m638B.lit _) hQ hn).mono (by simp [Ty.lifetimes])
  | mutLoanDeadLeft hs ho _ _ ih =>
      intro hsv Q n p c hQ hn
      subst hs ho
      refine (ih (hsv.child .mutLoan) hQ hn).mono fun a ha => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inr ha
  | shrLoanDeadLeft hs ho _ _ ih =>
      intro hsv Q n p c hQ hn
      subst hs ho
      refine (ih (hsv.child .shrLoan) hQ hn).mono fun a ha => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inr ha
  | shrLoanSubsumed hs ho _ _ _ ih =>
      intro hsv Q n p c hQ hn
      subst hs ho
      refine (ih (hsv.child .shrLoan) hQ hn).mono fun a ha => ?_
      simp only [Ty.lifetimes, Finset.mem_union]
      exact .inr ha
  | resLoanLeft hs _ _ _ _ _ _ _ ih =>
      intro hsv Q n p c hQ hn
      subst hs
      refine (ih hsv.resLoanFut hQ hn).mono fun a ha => ?_
      simp only [Ty.lifetimes, Finset.mem_union, LftVar.monadLift_eq_ofOpt] at ha ⊢
      tauto
  | resBorrowLeft hs _ _ ih =>
      intro hsv Q n p c hQ hn
      subst hs
      refine (ih hsv.resBorrowRev hQ hn).mono fun a ha => ?_
      simp only [Ty.lifetimes, Finset.mem_union, LftVar.monadLift_eq_ofOpt] at ha ⊢
      tauto
  | box hs ho _ ih =>
      intro hsv Q n p c hQ hn
      subst hs ho
      cases hQ with
      | nil => exact absurd hn (by simp)
      | box hQ' =>
          exact (ih (hsv.child .box) hQ' hn).lift (by simp [Ty.lifetimes]) fun h => .box h
  | @tuple Γ Α v₀ v₁ τs τs' hs ho hlen _ ih =>
      intro hsv Q n p c hQ hn
      subst hs ho
      cases hQ with
      | nil => exact absurd hn (by simp)
      | @tuple _ i τ' _ _ hget hQ' =>
          have hi' : i < τs'.length := (List.getElem?_eq_some_iff.mp hget).1
          have hi : i < τs.length := hlen ▸ hi'
          have e : τs'[i] = τ' := (List.getElem?_eq_some_iff.mp hget).2
          rw [← e] at hQ'
          exact (ih i hi (hsv.child (.tuple (List.getElem_mem hi))) hQ' hn).lift
            (fun a ha => by simp only [Ty.lifetimes]; exact hfold (List.getElem_mem hi) ha)
            fun h => .tuple (List.getElem?_eq_getElem hi') h
  | @cons Γ Α v₀ v₁ T n' τs τs' υs υs' hs ho _ _ hlen _ _ ih =>
      intro hsv Q n p c hQ hn
      subst hs ho
      cases hQ with
      | nil => exact absurd hn (by simp)
      | @cons _ _ _ _ k υ' _ _ hget hQ' =>
          have hk' : k < υs'.length := (List.getElem?_eq_some_iff.mp hget).1
          have hk : k < υs.length := hlen ▸ hk'
          have e : υs'[k] = υ' := (List.getElem?_eq_some_iff.mp hget).2
          rw [← e] at hQ'
          exact (ih k hk (hsv.child (.cons (List.getElem_mem hk))) hQ' hn).lift
            (fun a ha => by simp only [Ty.lifetimes]; exact hfold (List.getElem_mem hk) ha)
            fun h => .cons (List.getElem?_eq_getElem hk') h
  | @adtStruct Γ Α v₀ v₁ T T_d αs τs τs' υs τf _ hs ho hd _ _ _ _ _ hτf hlen _ _ _ ih =>
      intro hsv Q n p c hQ hn
      subst hs ho
      cases hQ with
      | nil => exact absurd hn (by simp)
      | @cons _ _ _ _ k υ' _ _ hget hQ' =>
          have hk' : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
          have hk : k < τf.length := hlen ▸ hk'
          have e : υs[k] = υ' := (List.getElem?_eq_some_iff.mp hget).2
          rw [← e] at hQ'
          have hcv : Ty.VariantsInhabited_m638B D τf[k] := by
            refine hsv.child (.adt (m := 0) (k := k) hd ?_)
            simp only [List.map_map, Function.comp_def, LftVar.toFree?_ofOpt, List.map_id']
            rw [hτf]
            exact List.getElem?_eq_getElem hk
          refine ((ih k hk hcv hQ' hn).lift (s' := Ty.adt T (αs.map LftVar.ofOpt) τs)
            (t' := Ty.cons T 0 τs' υs) (e := .field k) ?_ fun h =>
              .cons (List.getElem?_eq_getElem hk') h)
          intro a ha
          subst hτf
          obtain ⟨g, -, hg⟩ := List.mem_map.mp (List.getElem_mem hk)
          rw [← hg, Ty.subst_substParams] at ha
          simp only [Ty.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
          rcases Ty.mem_substDecl_lifetimes g ha with h | ⟨v, hv, hav⟩
          · left
            obtain ⟨o, ho, he⟩ := List.mem_map.mp h
            obtain rfl : o = some a := by
              cases o with
              | none => simp [LftVar.ofOpt] at he
              | some x => simp [LftVar.ofOpt] at he; rw [he]
            refine ⟨LftVar.ofOpt (some a), List.mem_map_of_mem ho, ?_⟩
            simp [LftVar.ofOpt, LftVar.toFree?]
          · exact .inr (hfold hv hav)
  | @variantsStruct Γ Α v₀ v₁ T T_d τs τs' υs' V hs ho _ hd hone _ hlen _ ih =>
      intro hsv Q n p c hQ hn
      subst hs ho
      cases hQ with
      | nil => exact absurd hn (by simp)
      | @cons _ _ _ _ k υ' _ _ hget hQ' =>
          obtain ⟨ws, hws⟩ := hsv.entry_struct hd hone
          have hk' : k < υs'.length := (List.getElem?_eq_some_iff.mp hget).1
          have hk : k < ws.length := (hlen ws hws) ▸ hk'
          have e : υs'[k] = υ' := (List.getElem?_eq_some_iff.mp hget).2
          rw [← e] at hQ'
          exact (ih ws hws k hk hk' (hsv.child (.variants hws (List.getElem_mem hk))) hQ'
            hn).lift (fun a ha => Ty.mem_lifetimes_variants.mpr
              ⟨ws, Variants.lookup_mem hws, ws[k], List.getElem_mem hk, ha⟩) fun h =>
                .cons (List.getElem?_eq_getElem hk') h
  | @variantsCons Γ Α v₀ v₁ T n' τs τs' υs' V hs ho _ hnone hlen _ ih =>
      intro hsv Q n p c hQ hn
      subst hs ho
      cases hQ with
      | nil => exact absurd hn (by simp)
      | @cons _ _ _ _ k υ' _ _ hget hQ' =>
          obtain ⟨ws, hws⟩ := hsv.entry_cons hnone
          have hk' : k < υs'.length := (List.getElem?_eq_some_iff.mp hget).1
          have hk : k < ws.length := (hlen ws hws) ▸ hk'
          have e : υs'[k] = υ' := (List.getElem?_eq_some_iff.mp hget).2
          rw [← e] at hQ'
          exact (ih ws hws k hk hk' (hsv.child (.variants hws (List.getElem_mem hk))) hQ'
            hn).lift (fun a ha => Ty.mem_lifetimes_variants.mpr
              ⟨ws, Variants.lookup_mem hws, ws[k], List.getElem_mem hk, ha⟩) fun h =>
                .cons (List.getElem?_eq_getElem hk') h
  | @mutBorrow Γ Α v₀ v₁ α β τ_p τ'_p τ_c τ'_c hs ho hge _ _ _ _ ihc =>
      intro hsv Q n p c hQ hn
      subst hs ho
      cases hQ with
      | nil =>
          have e := Ty.mutBorrow.inj hn
          have eb : β = some b := by
            have e1 := congrArg LftVar.toFree? e.1
            simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e1
            simpa [LftVar.toFree?] using e1
          subst eb
          refine .inl ⟨α, ?_, hge⟩
          rcases α with _ | a
          · exact .inl rfl
          · refine .inr ⟨a, rfl, ?_⟩
            simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]
      | mutBorrow hQ' =>
          have hsub : τ_c.lifetimes ⊆ (Ty.mutBorrow (↑α) τ_p τ_c).lifetimes := fun a ha => by
            simp only [Ty.lifetimes, Finset.mem_union]
            exact .inr ha
          exact (ihc (hsv.child .mutBorrowC) hQ' hn).lift hsub fun h => .mutBorrow h
  | @mutBorrowDeadRight Γ Α v₀ v₁ α τ_p τ_c ho hd _ _ _ =>
      intro _ Q n p c hQ hn
      subst ho
      cases hQ with
      | nil =>
          have e := Ty.mutBorrow.inj hn
          have eb : α = some b := by
            have e1 := congrArg LftVar.toFree? e.1
            simp only [LftVar.monadLift_eq_ofOpt, LftVar.toFree?_ofOpt] at e1
            simpa [LftVar.toFree?] using e1
          subst eb
          exact .inr (.inl hd)
      | mutBorrow hQ' => exact .inr (.inr ⟨[], _, α, τ_p, τ_c, rfl, .nil, hd⟩)
  | covariant | contravariant | invariant => trivial

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-- **The `frozen_kill_steps` clauses of a borrow whose content was retyped in place** (G-out′,
    round m12): a borrow at a position kept by the step (`Env.PosKept`), with the hidden
    lifetimes, the anchor pairs (hence `Γ^Ω`, protection and the chains) and the current frame
    kept, keeps its clauses when its new content has every typing (full or killed) the old one
    had. -/
theorem Env.FksAt.of_retyped {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {q : Path} {β₀ : Lifetime} {β' : Option Lifetime} {σ : BC.Ty} {u₀ u : Value}
    (hsrc : Env.FksAt D Δ Γ Ω q β₀ β' σ u₀) (hpk : Env.PosKept Ω Ω' q)
    (hh : Ω'.hidden = Ω.hidden) (hK : Env.hctx Γ Ω' = Env.hctx Γ Ω)
    (hP : Env.prot Γ Ω' = Env.prot Γ Ω)
    (hcur : Ω'.OutsideCurFrame q → Ω.OutsideCurFrame q)
    (hch : ∀ η ∈ Env.chain Ω β₀, η ∈ Env.chain Ω' β₀)
    (hty : ∀ c : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt c) ∅ u₀ σ →
      HasType D Δ ((Env.hctx Γ Ω).killOpt c) ∅ u σ) :
    Env.FksAt D Δ Γ Ω' q β₀ β' σ u := by
  obtain ⟨hvis, hhide, hnh, hrev⟩ := hpk
  obtain ⟨h1, h2⟩ := hsrc
  refine ⟨fun hnv hsub hnc => ?_, fun a ha hnv hout hnh' hfr => ?_⟩
  · have hsub₀ : Env.FksSubject Γ Ω q β₀ := by
      rcases hsub with hs | ⟨ho, hs⟩
      · rw [hh, hP] at hs
        exact .inl hs
      · rw [hh] at hs
        exact .inr ⟨hcur ho, hs⟩
    have hnc₀ : ¬ Ω.InsideFoldedHidingChain q β₀ := fun hi =>
      hnc (Env.InsideFoldedHidingChain.transport hch hhide hi)
    obtain ⟨hf, hk⟩ := h1 (hvis hnv) hsub₀ hnc₀
    refine ⟨fun hlp => ?_, fun hne => ?_⟩
    · have hlp₀ : β' = none ∨ Env.FksLivePremise 0 Ω q β₀ := by
        rcases hlp with hn | hi | hi | ⟨hb, hr | hr⟩
        · exact .inl hn
        · exact .inr (.inl (hnh β₀ hi))
        · exact absurd hi Env.not_insideFoldedNotHidingHeld_zero
        · rw [hh] at hb
          exact .inr (.inr (.inr ⟨hb, .inl (hrev hr)⟩))
        · exact absurd hr Env.not_revealablePathHeld_zero
      rw [hK]
      exact hty none (hf hlp₀)
    · rw [hK]
      exact hty (some β₀) (hk hne)
  · rw [hK]
    rw [hh] at hnh'
    exact hty (some a) (h2 a ha (hvis hnv) (hcur hout) hnh' hfr)

/-- The BC image of a path is taken element-wise. -/
theorem PathElems.toBCS_append_ck :
    ∀ (P R : PathElems), PathElems.toBCS (P ++ R) = PathElems.toBCS P ++ PathElems.toBCS R
  | [], _ => rfl
  | e :: P, R => by
      cases e with
      | field i => simp only [List.cons_append, PathElems.toBCS, PathElems.toBCS_append_ck P R]
      | var | deref | loan | cycle | bot | ifThenElse =>
          simp only [List.cons_append, PathElems.toBCS, PathElems.toBCS_append_ck P R]

/-- **A lifetime above a hidden one in `Γ^Ω` is hidden** (`Env.hidden_le_chain`; the
    `LoanSpineNorm` twin `Env.hidden_le_hidden` is not importable here). -/
theorem Env.hidden_le_hidden_ck {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {b : Lifetime} {z : Option Lifetime} (hb : b ∈ Ω.hidden)
    (hle : BC.LftLe (Env.hctx Γ Ω) (some b) z) : ∃ y, z = some y ∧ y ∈ Ω.hidden := by
  classical
  cases z with
  | none =>
      exact absurd hle (fun h => BC.LftLe.not_le_none
        ((Env.hctx_live_mem_iff Γ Ω b).mpr (.inr hb)) h)
  | some a =>
      refine ⟨a, rfl, ?_⟩
      rcases Env.hidden_le_chain hhw hb hle with rfl | hch
      · exact hb
      · unfold Env.chain at hch
        obtain ⟨-, htg⟩ := Finset.mem_filter.mp hch
        obtain ⟨η, -, hη⟩ := Relation.TransGen.tail'_iff.mp htg
        exact Env.mem_hidden_of_mem_anchors hη.1

/-- **A hidden lifetime is not dead in an activated reserved loan's re-check context**
    (`Γ^Ω`, or `kill(Γ^Ω, β)` with `β` not hidden: a lifetime killed there is below `β`, so
    hidden by `Env.hidden_le_hidden_ck`). -/
theorem Env.hidden_notDead_recheck {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {β : Option Lifetime} (hβ : ∀ b₀, β = some b₀ → b₀ ∉ Ω.hidden) {Γ' : BC.LftCtx}
    (hΓ' : Γ' = Env.hctx Γ Ω ∨ Γ' = (Env.hctx Γ Ω).killOpt β) {b : Lifetime}
    (hb : b ∈ Ω.hidden) : ¬ BC.LftDead Γ' (some b) := by
  classical
  have hl : b ∈ (Env.hctx Γ Ω).live := (Env.hctx_live_mem_iff Γ Ω b).mpr (.inr hb)
  intro hd
  cases hd with
  | emptyDead he => cases he
  | dead he hn =>
      cases he
      rcases hΓ' with rfl | rfl
      · exact hn hl
      · cases β with
        | none => exact hn hl
        | some β₀ =>
            apply hn
            change b ∈ ((Env.hctx Γ Ω).live.filter
              fun z => ¬ ∃ α ∈ ({β₀} : Finset Lifetime), BC.LftLe (Env.hctx Γ Ω) (some z) (some α))
            refine Finset.mem_filter.mpr ⟨hl, ?_⟩
            rintro ⟨α, hα, hle⟩
            rw [Finset.mem_singleton] at hα
            subst hα
            obtain ⟨y, hy, hyh⟩ := Env.hidden_le_hidden_ck hhw hb hle
            cases hy
            exact hβ _ rfl hyh

/-- Proof-only (G-out′ last row, round m14): **the surviving outcome of a promise tie
    `A_f ≤ σ` (context `Γ'`) at a mutable borrow type `&b mut` of `σ` with `b` hidden**: `σ` has
    a dead mutable borrow above it (Subtype-MutableBorrow-Dead-Right there). (Round m14, second
    session: the former first case, a non-structural node of `A_f` above `b`'s position, is
    closed by `BC.SubtypeTF.mbTarget_src`.) -/
def Env.ArlTieOpen (Γ' : BC.LftCtx) (σ : BC.Ty) (P : BC.PathElems) : Prop :=
  ∃ (Q₁ Q₂ : BC.PathElems) (β' : Option Lifetime) (p' c' : BC.Ty),
    P = Q₁ ++ .deref :: Q₂ ∧ BC.Ty.StructAt σ Q₁ (.mutBorrow β' p' c') ∧ BC.LftDead Γ' β'

/-- **A hidden region in a crossed borrow's promise against a hidden-free promise tie**
    (G-out′ last row, rounds m13/m14, `reports/bc3-atk-gout.md` §4): if `A_f ≤ σ` in the re-check
    context `Γ'` (`Γ^Ω`, or `kill(Γ^Ω, β)` with `β` not hidden), `A_f` mentions no hidden lifetime
    and `σ` has `&b mut` at `P` with `b` hidden, then only `Env.ArlTieOpen` remains:
    `BC.SubtypeTF.mbTarget_src` gives `b ≤ α` for the empty region (`BC.LftLe.not_le_none`: `b`
    is live) or a lifetime `a` of `A_f` (hidden by `Env.hidden_le_hidden_ck`, through
    `BC.LftLe.of_kill_arlCases` in the killed context), or `b` dead in `Γ'`
    (`Env.hidden_notDead_recheck`). Round m638B: `A_f`'s sets of variants are inhabited
    (`BC.Ty.VariantsInhabited_m638B`, the premise of `BC.SubtypeTF.mbTarget_src`). -/
theorem Env.arlTie_open {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) {β : Option Lifetime} (hβ : ∀ b₀, β = some b₀ → b₀ ∉ Ω.hidden)
    {Γ' : BC.LftCtx} (hΓ' : Γ' = Env.hctx Γ Ω ∨ Γ' = (Env.hctx Γ Ω).killOpt β)
    {A_f σ : BC.Ty} {Α : BC.LftSet} (hA : BC.SubtypeTF D Δ.toBC Γ' Α A_f σ)
    (hAv : BC.Ty.VariantsInhabited_m638B D A_f)
    (hAf : ∀ a ∈ A_f.lifetimes, a ∉ Ω.hidden) {P : BC.PathElems} {b : Lifetime} {p c : BC.Ty}
    (hst : BC.Ty.StructAt σ P (.mutBorrow (some (BC.LftVar.free b)) p c)) (hb : b ∈ Ω.hidden) :
    Env.ArlTieOpen Γ' σ P := by
  have hl : b ∈ (Env.hctx Γ Ω).live := (Env.hctx_live_mem_iff Γ Ω b).mpr (.inr hb)
  rcases BC.SubtypeTF.mbTarget_src hA hAv hst rfl with ⟨α, hα, hle⟩ | hd | hdr
  · exfalso
    have hle' : BC.LftLe (Env.hctx Γ Ω) (some b) α := by
      rcases hΓ' with rfl | rfl
      · exact hle
      · rcases BC.LftLe.of_kill_arlCases hle with hd | h
        · exact absurd hd (Env.hidden_notDead_recheck hhw hβ (.inr rfl) hb)
        · exact h
    rcases hα with rfl | ⟨a, rfl, ha⟩
    · exact BC.LftLe.not_le_none hl hle'
    · obtain ⟨y, hy, hyh⟩ := Env.hidden_le_hidden_ck hhw hb hle'
      cases hy
      exact hAf a ha hyh
  · exact absurd hd (Env.hidden_notDead_recheck hhw hβ hΓ' hb)
  · exact hdr

/-- Proof-only (G-out′ last row, round m14): **the outcomes left for a hidden region at `P` of a
    crossed borrow's promise `σ`, the crossed borrow at `P₀` of the given-back value's BC view
    `σv`**, from the activated reserved loan's re-check `σv ≤ τ_f` in a context `Γ'` (`Γ^Ω`, or
    `kill(Γ^Ω, β)`) at the index `Α`: `τ_f` has a non-structural node at a prefix of `P₀`, a
    mutable borrow crossed down to the hidden region is related only by
    Subtype-MutableBorrow-Dead-Right, or `τ_f`'s image `&b' mut (A_f | C_f)` at `P₀` has the tie
    `A_f ≤ σ` with one of `Env.ArlTieOpen`, or (round m638B) `A_f` has a set of variants that is
    not inhabited (`BC.Ty.VariantsInhabited_m638B`). -/
def Env.ArlPromiseOpen (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (β : Option Lifetime) (Α : BC.LftSet) (σv τ_f : BC.Ty) (P₀ : BC.PathElems) (σ : BC.Ty)
    (P : BC.PathElems) : Prop :=
  ∃ Γ' : BC.LftCtx, (Γ' = Env.hctx Γ Ω ∨ Γ' = (Env.hctx Γ Ω).killOpt β) ∧
    ((∃ (Q₁ Q₂ : BC.PathElems) (τ₁ : BC.Ty), P₀ = Q₁ ++ Q₂ ∧ BC.Ty.StructAt τ_f Q₁ τ₁ ∧
        ¬ τ₁.StructHead) ∨
      BC.SubtypeTF.DeadRightAlong D Δ.toBC Γ' Α σv τ_f (P₀ ++ .deref :: P) ∨
      ∃ (b' : Option BC.LftVar) (A_f C_f : BC.Ty),
        BC.Ty.StructAt τ_f P₀ (.mutBorrow b' A_f C_f) ∧ BC.SubtypeTF D Δ.toBC Γ' ∅ A_f σ ∧
        (Env.ArlTieOpen Γ' σ P ∨ ¬ BC.Ty.VariantsInhabited_m638B D A_f))

/-- **The hidden-region row from the re-check** (round m14): `BC.SubtypeTF.crossTie_cases`, then
    `Env.arlTie_open` on the tie. -/
theorem Env.arlPromise_open {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) {β : Option Lifetime} (hβ : ∀ b₀, β = some b₀ → b₀ ∉ Ω.hidden)
    {τ_f : BC.Ty} (hτf : ∀ a ∈ τ_f.lifetimes, a ∉ Ω.hidden) {Γ' : BC.LftCtx}
    (hΓ' : Γ' = Env.hctx Γ Ω ∨ Γ' = (Env.hctx Γ Ω).killOpt β) {Α : BC.LftSet} {σv : BC.Ty}
    (hwf : σv.WellFormed D Δ.toBC) (hsub : BC.SubtypeTF D Δ.toBC Γ' Α σv τ_f)
    {P₀ : BC.PathElems} {β'' : Option Lifetime} {σ c₀ : BC.Ty}
    (hc : BC.Ty.StructAt σv P₀ (.mutBorrow (BC.LftVar.ofOpt β'') σ c₀)) {P : BC.PathElems}
    {b : Lifetime} {p c : BC.Ty}
    (hst : BC.Ty.StructAt σ P (.mutBorrow (some (BC.LftVar.free b)) p c)) (hb : b ∈ Ω.hidden) :
    Env.ArlPromiseOpen D Δ Γ Ω β Α σv τ_f P₀ σ P := by
  refine ⟨Γ', hΓ', ?_⟩
  rcases BC.SubtypeTF.crossTie_cases hwf hsub hc P with h | h | ⟨b', A_f, C_f, hτ, hA⟩
  · exact .inl h
  · exact .inr (.inl h)
  · by_cases hAv : BC.Ty.VariantsInhabited_m638B D A_f
    swap
    · exact .inr (.inr ⟨b', A_f, C_f, hτ, hA, .inr hAv⟩)
    refine .inr (.inr ⟨b', A_f, C_f, hτ, hA,
      .inl (Env.arlTie_open hhw hβ hΓ' hA hAv (fun a ha => ?_) hst hb)⟩)
    apply hτf a
    apply hτ.lifetimes_subset
    simp only [BC.Ty.lifetimes]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)

end BorrowCheck.LLBCA
