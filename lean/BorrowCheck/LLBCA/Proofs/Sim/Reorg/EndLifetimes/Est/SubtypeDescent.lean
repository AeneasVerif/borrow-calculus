module

public import BorrowCheck.BC.Proofs.TransFree
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport

/-!
# Stage 8: a BC subtyping descended along a value path

The descent shared by `estBelow` (design v16 §6.6, (KS) relative) and NCD-pos (a)'s container
case (§6.5, proof step 2): given `p ≤ σ` (trans-free) and a child `q` of `p`, the bound of `q` is
a component of `σ` (`BC.Ty.BoundStep`, reflexive-transitive), unless a forgettability cover
lies at `p` (Subtype-Bot, Subtype-MutableLoan-RightForget) or `q` is the current of a reserved
loan activated on the left (ReservedLoan-Left).

* `BC.Ty.VisChild q p`: `q` is a child of `p` that LLBCα can read at a BC-visible position
  (tuple components, box, mutable-borrow current, loan contents, reserved-loan current,
  constructor fields, conditional branches).
* `BC.Ty.BoundStep σ' σ`: `σ'` is a component of `σ` (the same constructors, the field types
  of a nominal ADT, and the BC views of a reserved borrow / loan as a mutable borrow / loan).
* `BC.SubtypeTF.descend`: one step.

BC-only and body-independent.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- `q` is a child of `p` at a BC-visible LLBCα position. -/
inductive Ty.VisChild : Ty → Ty → Prop
  | tuple {τs : List Ty} {i : Nat} {τ : Ty} : τs[i]? = some τ → Ty.VisChild τ (.tuple τs)
  | box {τ : Ty} : Ty.VisChild τ (.box τ)
  | mutBorrowCur {β : Option LftVar} {τ_p τ_c : Ty} : Ty.VisChild τ_c (.mutBorrow β τ_p τ_c)
  | mutLoan {β : Option LftVar} {τ : Ty} : Ty.VisChild τ (.mutLoan β τ)
  | shrLoan {β : Option LftVar} {τ : Ty} : Ty.VisChild τ (.shrLoan β τ)
  | resLoanCur {α β : Option LftVar} {τ_p τ_c τ_f : Ty} :
      Ty.VisChild τ_c (.resLoan α τ_p τ_c β τ_f)
  | cons {T : String} {n : Nat} {τs υs : List Ty} {k : Nat} {υ : Ty} :
      υs[k]? = some υ → Ty.VisChild υ (.cons T n τs υs)
  | ite0 {s : SymbolicId} {τ₀ τ₁ : Ty} : Ty.VisChild τ₀ (.ifThenElse s τ₀ τ₁)
  | ite1 {s : SymbolicId} {τ₀ τ₁ : Ty} : Ty.VisChild τ₁ (.ifThenElse s τ₀ τ₁)
  /-- A field of a present variant of a set of variants (the actual constructor of an LLBCα
      set of variants is shown at its position). -/
  | variants {T : String} {τs : List Ty} {V : List (Option (List Ty))} {υs : List Ty} {υ : Ty} :
      some υs ∈ V → υ ∈ υs → Ty.VisChild υ (.variants T τs V)

/-- A BC-visible child of a well-formed type is well formed. -/
theorem Ty.VisChild.wellFormed {D : DeclCtx} {Δ : TyVarCtx} {q p : Ty} (h : Ty.VisChild q p)
    (hw : p.WellFormed D Δ) : q.WellFormed D Δ := by
  cases h with
  | tuple hi => exact Ty.WellFormed.tuple_iff.mp hw _ (List.mem_of_getElem? hi)
  | box => exact Ty.WellFormed.box_iff.mp hw
  | mutBorrowCur => exact (Ty.WellFormed.mutBorrow_iff.mp hw).2.2.1
  | mutLoan => exact (Ty.WellFormed.mutLoan_iff.mp hw).1
  | shrLoan => exact (Ty.WellFormed.shrLoan_iff.mp hw).1
  | resLoanCur => exact (Ty.WellFormed.resLoan_iff.mp hw).2.2.2.1
  | cons hk => exact (Ty.WellFormed.cons_iff.mp hw).2.2 _ (List.mem_of_getElem? hk)
  | ite0 => exact (Ty.WellFormed.ifThenElse_iff.mp hw).2.1
  | ite1 => exact (Ty.WellFormed.ifThenElse_iff.mp hw).2.2
  | variants hυs hυ =>
      obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
      obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hυ
      exact (Ty.WellFormed.variants_inv hw).2 n _ hn k hk

/-- `σ'` is an immediate component of the bound `σ`. -/
inductive Ty.BoundStep (D : DeclCtx) : Ty → Ty → Prop
  | vis {σ' σ : Ty} : Ty.VisChild σ' σ → Ty.BoundStep D σ' σ
  | resLoanFut {α β : Option LftVar} {τ_p τ_c τ_f : Ty} :
      Ty.BoundStep D τ_f (.resLoan α τ_p τ_c β τ_f)
  | resLoanML {α β : Option LftVar} {τ_p τ_c τ_f : Ty} :
      Ty.BoundStep D (.mutLoan β τ_f) (.resLoan α τ_p τ_c β τ_f)
  | resBorrowMB {α β : Option LftVar} {τ_p τ_f : Ty} :
      Ty.BoundStep D (.mutBorrow β τ_f τ_p) (.resBorrow α τ_p β τ_f)
  | adtField {T : String} {T_d : TypeDecl} {n k : Nat} {αs : List (Option Lifetime)}
      {τs : List Ty} {f : Ty} :
      D.HasTypeDecl T T_d → (T_d.fieldTypes n αs τs)[k]? = some f →
      Ty.BoundStep D f (.adt T (αs.map LftVar.ofOpt) τs)

/-- The outcome of descending one child: the child's bound below the parent's, or a cover. -/
def DescendResult (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p q σ : Ty) : Prop :=
  (∃ (Α' : LftSet) (σ' : Ty), SubtypeTF D Δ Γ Α' q σ' ∧
      Relation.ReflTransGen (Ty.BoundStep D) σ' σ) ∨
    (∃ (Α' : LftSet) (inside : Bool), Forgettable D Δ Γ Α' inside p) ∨
    (∃ (Α' : LftSet) (e τ_p : Ty), Subtype D Δ Γ Α' q e ∧
      Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e))

private theorem DescendResult.wrap {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p q τ σ : Ty}
    (h : DescendResult D Δ Γ p q τ) (hs : Ty.BoundStep D τ σ) : DescendResult D Δ Γ p q σ := by
  rcases h with ⟨Α', σ', h1, h2⟩ | h | h
  · exact .inl ⟨Α', σ', h1, h2.tail hs⟩
  · exact .inr (.inl h)
  · exact .inr (.inr h)

private theorem value_sizeOf_pos' (v : Ty) : 0 < sizeOf v := by
  cases v with
  | lit | var | mutBorrow | mutLoan | shrBorrow | shrLoan | resBorrow | resLoan | box | tuple
    | adt | cons | bot | fnPtr | symbolic | ifThenElse | variants =>
        simp
        omega

/-- **One step of the descent.** -/
theorem SubtypeTF.descend {D : DeclCtx} {Δ : TyVarCtx} {q : Ty} :
    ∀ (σ : Ty) {Γ : LftCtx} {Α : LftSet} {p : Ty}, Ty.VisChild q p → p.WellFormed D Δ →
      SubtypeTF D Δ Γ Α p σ → DescendResult D Δ Γ p q σ
  | σ, Γ, Α, p, hq, hwf, h => by
      cases h with
      | refl he =>
          subst he
          exact .inl ⟨Α, q, .refl rfl, .single (.vis hq)⟩
      | bot h0 _ hf _ _ =>
          subst h0
          exact .inr (.inl ⟨_, _, hf⟩)
      | mutBorrowDeadRight _ _ hf _ _ => exact .inr (.inl ⟨_, _, hf⟩)
      | shrBorrowDeadRight _ _ hf _ => exact .inr (.inl ⟨_, _, hf⟩)
      | mutLoanRightForget h0 _ _ hf =>
          subst h0
          exact .inr (.inl ⟨_, _, hf⟩)
      | @mutLoanRight _ _ _ _ κ _ τ' h0 h1 hs =>
          subst h0 h1
          exact (SubtypeTF.descend τ' hq hwf hs).wrap (.vis .mutLoan)
      | @shrLoanRight _ _ _ _ κ _ τ' h0 h1 hs =>
          subst h0 h1
          exact (SubtypeTF.descend τ' hq hwf hs).wrap (.vis .shrLoan)
      | @resLoanRight _ _ _ _ a b τ_p' τ_c' τ_f' h1 _ _ _ hs _ _ =>
          subst h1
          exact (SubtypeTF.descend _ hq hwf hs).wrap .resLoanML
      | @resBorrowRight _ _ _ _ a b τ_p' τ_f' h1 hs _ =>
          subst h1
          have hlt : sizeOf (Ty.mutBorrow (b : Option LftVar) τ_f' τ_p') <
              sizeOf (Ty.resBorrow (a : Option LftVar) τ_p' (b : Option LftVar) τ_f') := by
            cases a with | none | some => simp; omega
          exact (SubtypeTF.descend _ hq hwf hs).wrap .resBorrowMB
      | mutLoanDeadLeft h0 h1 _ hs =>
          subst h0 h1
          cases hq
          exact .inl ⟨_, _, hs, .refl⟩
      | shrLoanDeadLeft h0 h1 _ hs =>
          subst h0 h1
          cases hq
          exact .inl ⟨_, _, hs, .refl⟩
      | shrLoanSubsumed h0 h1 _ _ hs =>
          subst h0 h1
          cases hq
          exact .inl ⟨_, _, hs, .refl⟩
      | mutLoan h0 h1 _ hs =>
          subst h0 h1
          cases hq
          exact .inl ⟨_, _, hs, .single (.vis .mutLoan)⟩
      | shrLoan h0 h1 _ hs =>
          subst h0 h1
          cases hq
          exact .inl ⟨_, _, hs, .single (.vis .shrLoan)⟩
      | box h0 h1 hs =>
          subst h0 h1
          cases hq
          exact .inl ⟨_, _, hs, .single (.vis .box)⟩
      | mutBorrow h0 h1 _ _ hc _ =>
          subst h0 h1
          cases hq
          exact .inl ⟨_, _, hc, .single (.vis .mutBorrowCur)⟩
      | resLoan h0 h1 _ _ _ hc _ _ =>
          subst h0 h1
          cases hq
          exact .inl ⟨_, _, hc, .single (.vis .resLoanCur)⟩
      | resLoanLeft h0 _ _ hs _ hf _ _ =>
          subst h0
          cases hq
          exact .inr (.inr ⟨_, _, _, hs, hf⟩)
      | ifThenElse h0 h1 hs0 hs1 =>
          subst h0 h1
          cases hq with
          | ite0 => exact .inl ⟨_, _, hs0, .single (.vis .ite0)⟩
          | ite1 => exact .inl ⟨_, _, hs1, .single (.vis .ite1)⟩
      | tuple h0 h1 hlen hs =>
          subst h0 h1
          cases hq with
          | @tuple _ i _ hi =>
              obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hi
              refine .inl ⟨_, _, hs _ hlt, .single (.vis (.tuple (i := i) ?_))⟩
              exact List.getElem?_eq_some_iff.mpr ⟨hlen ▸ hlt, rfl⟩
      | cons h0 h1 _ _ hlen hs _ =>
          subst h0 h1
          cases hq with
          | @cons _ _ _ _ k _ hk =>
              obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
              refine .inl ⟨_, _, hs _ hlt, .single (.vis (.cons (k := k) ?_))⟩
              exact List.getElem?_eq_some_iff.mpr ⟨hlen ▸ hlt, rfl⟩
      | @consAdt _ _ _ _ _ _ n _ _ _ _ _ _ h0 h1 hT _ _ _ _ _ _ hf hlen hs =>
          subst h0 h1
          cases hq with
          | @cons _ _ _ _ k _ hk =>
              obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
              refine .inl ⟨_, _, hs _ hlt, .single (.adtField (n := n) (k := k) hT ?_)⟩
              rw [hf]
              exact List.getElem?_eq_some_iff.mpr ⟨hlen ▸ hlt, rfl⟩
      | @variants _ _ _ _ T τs τs' V V' h0 h1 _ hsome hlen hfields =>
          subst h0 h1
          cases hq with
          | variants hυs hq' =>
              obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
              obtain ⟨υs', hn'⟩ := Option.ne_none_iff_exists'.mp (hsome n (by simp [hn]))
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq'
              have hk' : k < υs'.length := hlen n _ υs' ⟨hn, hn'⟩ ▸ hk
              exact .inl ⟨_, _, hfields n _ υs' ⟨hn, hn'⟩ k hk hk',
                .single (.vis (.variants (Variants.lookup_mem hn') (List.getElem_mem hk')))⟩
      | @variantsAdt _ _ _ _ T T_d αs' τs τs' V h0 h1 _ hd _ hlen hfields =>
          subst h0 h1
          cases hq with
          | variants hυs hq' =>
              obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq'
              have hk' : k < (T_d.fieldTypes n αs' τs').length := hlen n _ hn ▸ hk
              exact .inl ⟨_, _, hfields n _ hn k hk hk',
                .single (.adtField (n := n) (k := k) hd (List.getElem?_eq_getElem hk'))⟩
      | @variantsStruct _ _ _ _ T T_d τs τs' υs' V h0 h1 _ hd hone _ hlen hfields =>
          subst h0 h1
          cases hq with
          | variants hυs hq' =>
              obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
              have hn0 : n = 0 := by
                obtain ⟨-, ⟨T_d', hd', -, hlenV, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hwf.toL
                obtain rfl := hd.unique hd'
                have := Variants.lt_length_of_lookup hn
                omega
              subst hn0
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq'
              have hk' : k < υs'.length := hlen _ hn ▸ hk
              exact .inl ⟨_, _, hfields _ hn k hk hk',
                .single (.vis (.cons (List.getElem?_eq_getElem hk')))⟩
      | @variantsCons _ _ _ _ T n₀ τs τs' υs' V h0 h1 _ hnone hlen hfields =>
          subst h0 h1
          cases hq with
          | variants hυs hq' =>
              obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs
              have hn0 : n = n₀ := by
                by_contra hne
                rw [hnone n hne] at hn
                cases hn
              subst hn0
              obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hq'
              have hk' : k < υs'.length := hlen _ hn ▸ hk
              exact .inl ⟨_, _, hfields _ hn k hk hk',
                .single (.vis (.cons (List.getElem?_eq_getElem hk')))⟩
      | @consVariants _ _ _ _ T n τs τs' υs υs' V' h0 h1 _ hlk hlenυ hfields =>
          subst h0 h1
          cases hq with
          | @cons _ _ _ _ k _ hk =>
              obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
              have hk' : k < υs'.length := hlenυ ▸ hlt
              exact .inl ⟨_, _, hfields k hlt,
                .single (.vis (.variants (Variants.lookup_mem hlk) (List.getElem_mem hk')))⟩
      | _ =>
          cases hq with
          | tuple | box | mutBorrowCur | mutLoan | shrLoan | resLoanCur | cons | ite0 | ite1
          | variants =>
            simp_all
termination_by σ => sizeOf σ
decreasing_by
  all_goals (subst_vars; simp_wf; first | omega | (have := value_sizeOf_pos' τ_c'; omega) | (simp at hlt ⊢; omega))

/-- **GIL at a mutable loan** (NCD-pos (a), step (2)): a live mutable loan below a bound is
    forgettable (Subtype-Bot, ML-RightForget), or a mutable-loan component `mut_loan(β, ·)` of the
    bound has `a ≤ β`. -/
theorem SubtypeTF.mutLoan_bound {D : DeclCtx} {Δ : TyVarCtx} {a : Option Lifetime} {τ : Ty} :
    ∀ (σ : Ty) {Γ : LftCtx} {Α : LftSet},
      SubtypeTF D Δ Γ Α (.mutLoan (a.bind fun x => pure (LftVar.free x)) τ) σ → ¬ LftDead Γ a →
      (∃ (Α' : LftSet) (inside : Bool),
          Forgettable D Δ Γ Α' inside (.mutLoan (a.bind fun x => pure (LftVar.free x)) τ)) ∨
        ∃ (β : Option Lifetime) (τ' : Ty),
          Relation.ReflTransGen (Ty.BoundStep D)
            (.mutLoan (β.bind fun x => pure (LftVar.free x)) τ') σ ∧ LftLe Γ a β
  | σ, Γ, Α, h, hlive => by
      cases h with
      | refl he =>
          subst he
          exact .inr ⟨a, τ, .refl, .reflOld rfl⟩
      | @mutLoan _ _ _ _ α β _ τ' h0 h1 hle _ =>
          subst h1
          injection h0 with ha _
          have ha' : α = a := by
            cases α with | none | some => cases a with | none | some => simp_all [Option.bind, pure]
          subst ha'
          exact .inr ⟨β, τ', .refl, hle⟩
      | @mutLoanDeadLeft _ _ _ _ α _ _ h0 _ hd _ =>
          injection h0 with ha _
          have ha' : α = a := by
            cases α with | none | some => cases a with | none | some => simp_all [Option.bind, pure]
          subst ha'
          exact absurd hd hlive
      | bot h0 _ hf _ _ =>
          subst h0
          exact .inl ⟨_, _, hf⟩
      | mutBorrowDeadRight _ _ hf _ _ => exact .inl ⟨_, _, hf⟩
      | shrBorrowDeadRight _ _ hf _ => exact .inl ⟨_, _, hf⟩
      | mutLoanRightForget h0 _ _ hf =>
          subst h0
          exact .inl ⟨_, _, hf⟩
      | @mutLoanRight _ _ _ _ κ _ τ' h0 h1 hs =>
          subst h0 h1
          rcases SubtypeTF.mutLoan_bound τ' hs hlive with h | ⟨β, τ'', hb, hle⟩
          · exact .inl h
          · exact .inr ⟨β, τ'', hb.tail (.vis .mutLoan), hle⟩
      | @shrLoanRight _ _ _ _ κ _ τ' h0 h1 hs =>
          subst h0 h1
          rcases SubtypeTF.mutLoan_bound τ' hs hlive with ⟨Α', i, hf⟩ | ⟨β, τ'', hb, hle⟩
          · exact .inl ⟨Α', i, hf⟩
          · exact .inr ⟨β, τ'', hb.tail (.vis .shrLoan), hle⟩
      | @resLoanRight _ _ _ _ a' b τ_p' τ_c' τ_f' h1 _ _ _ hs _ _ =>
          subst h1
          rcases SubtypeTF.mutLoan_bound _ hs hlive with h | ⟨β, τ'', hb, hle⟩
          · exact .inl h
          · exact .inr ⟨β, τ'', hb.tail .resLoanML, hle⟩
      | @resBorrowRight _ _ _ _ a' b τ_p' τ_f' h1 hs _ =>
          subst h1
          have hlt : sizeOf (Ty.mutBorrow (b : Option LftVar) τ_f' τ_p') <
              sizeOf (Ty.resBorrow (a' : Option LftVar) τ_p' (b : Option LftVar) τ_f') := by
            cases a' with | none | some => simp; omega
          rcases SubtypeTF.mutLoan_bound _ hs hlive with h | ⟨β, τ'', hb, hle⟩
          · exact .inl h
          · exact .inr ⟨β, τ'', hb.tail .resBorrowMB, hle⟩
      | _ => simp_all
termination_by σ => sizeOf σ
decreasing_by
  all_goals (subst_vars; simp_wf; first | omega | (have := value_sizeOf_pos' τ_c'; omega) |
    (simp at hlt ⊢; omega))

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (SubtypeTF)

/-- A visible LLBCα child is a BC-visible child of the BC view, or has the same BC view (the
    content of a shared loan BC no longer sees). -/
theorem Value.visChild_toBC {x c : Value} {e : PathElem} (h : x.visibleChildAt e = some c) :
    BC.Ty.VisChild c.toBC x.toBC ∨ c.toBC = x.toBC := by
  cases x with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.visibleChildAt] at h
          exact .inl (by simp only [Value.toBC]; exact .tuple (i := i) (by simp [h]))
      | _ => simp [Value.visibleChildAt] at h
  | mutBorrow =>
      cases e with
      | loan | bot | var | cycle | field | ifThenElse =>
          simp only [Value.visibleChildAt, reduceCtorEq] at h
      | deref => ?_
      simp only [Value.visibleChildAt, Option.some.injEq] at h
      subst h
      exact .inl (by simp only [Value.toBC]; exact .mutBorrowCur)
  | fakeMutLoan =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.visibleChildAt, reduceCtorEq] at h
      | loan => ?_
      simp only [Value.visibleChildAt, Option.some.injEq] at h
      subst h
      exact .inl (by simp only [Value.toBC]; exact .mutLoan)
  | shrLoan vis =>
      cases e with
      | deref | bot | var | cycle | field | ifThenElse =>
          simp only [Value.visibleChildAt, reduceCtorEq] at h
      | loan => ?_
      simp only [Value.visibleChildAt, Option.some.injEq] at h
      subst h
      cases vis
      · exact .inr (by simp only [Value.toBC])
      · exact .inl (by simp only [Value.toBC]; exact .shrLoan)
  | resLoan res =>
      cases res with
      | false =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
              simp only [Value.visibleChildAt, reduceCtorEq] at h
      | true =>
          cases e with
          | deref | bot | var | cycle | field | ifThenElse =>
              simp only [Value.visibleChildAt, reduceCtorEq] at h
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at h
              subst h
              exact .inl (by simp only [Value.toBC]; exact .resLoanCur)
  | box =>
      cases e with
      | loan | bot | var | cycle | field | ifThenElse =>
          simp only [Value.visibleChildAt, reduceCtorEq] at h
      | deref => ?_
      simp only [Value.visibleChildAt, Option.some.injEq] at h
      subst h
      exact .inl (by simp only [Value.toBC]; exact .box)
  | variants T n τs vs V =>
      cases e with
      | field i =>
          by_cases hn : n < V.length
          · simp only [Value.visibleChildAt, hn, ↓reduceIte] at h
            exact .inl (by
              simp only [Value.toBC]
              exact .variants (List.mem_of_getElem? (List.getElem?_set_self hn))
                (List.mem_map_of_mem (List.mem_of_getElem? h)))
          · simp [Value.visibleChildAt, hn] at h
      | _ => simp [Value.visibleChildAt] at h
  | adt T n cons =>
      cases cons with
      | false =>
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse =>
            simp [Value.visibleChildAt] at h
      | true =>
          cases e with
          | field k =>
              simp only [Value.visibleChildAt] at h
              exact .inl (by simp only [Value.toBC]; exact .cons (k := k) (by simp [h]))
          | _ => simp [Value.visibleChildAt] at h
  | ifThenElse s b =>
      cases e with
      | deref | loan | bot | var | cycle | field =>
          simp only [Value.visibleChildAt, reduceCtorEq] at h
      | ifThenElse => ?_
      simp only [Value.visibleChildAt, Option.some.injEq] at h
      subst h
      cases b
      · exact .inl (by simp only [Value.toBC]; exact .ite1)
      · exact .inl (by simp only [Value.toBC]; exact .ite0)
  | _ =>
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt] at h

/-- A cover met at a node `y` on a visible path: the forgettability of its BC view (a BC `⊥`
    or a RightForget wrapper of its bound), or the activation guard of its reserved-loan current. -/
def Value.DescendCover (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (y : Value) : Prop :=
  (∃ (Α' : BC.LftSet) (inside : Bool), BC.Forgettable D Δ Γ Α' inside y.toBC) ∨
    ∃ (e : PathElem) (c : Value) (Α' : BC.LftSet) (w τ_p : BC.Ty),
      y.visibleChildAt e = some c ∧ BC.Subtype D Δ Γ Α' c.toBC w ∧
        BC.Forgettable D Δ Γ ∅ false (BC.Ty.mutBorrow none τ_p w)

/-- **The descent along a visible LLBCα path**: the bound of the node read at `R` is a component
    of the bound of the root, unless a cover is met on the way. -/
theorem SubtypeTF.descendRead {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} :
    ∀ {R : PathElems} {x t : Value} {Α : BC.LftSet} {σ : BC.Ty},
      SubtypeTF D Δ Γ Α x.toBC σ → x.toBC.WellFormed D Δ → Read x R t → x.VisibleAlong R →
      (∃ (Α' : BC.LftSet) (σ' : BC.Ty), SubtypeTF D Δ Γ Α' t.toBC σ' ∧
          Relation.ReflTransGen (BC.Ty.BoundStep D) σ' σ) ∨
        ∃ R₁ y, Read x R₁ y ∧ Value.DescendCover D Δ Γ y
  | [], x, t, Α, σ, hs, _, hr, _ => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact .inl ⟨Α, σ, hs, .refl⟩
  | e :: R, x, t, Α, σ, hs, hwf, hr, hv => by
      obtain ⟨c, hc, hvR⟩ := Value.visibleAlong_cons.mp hv
      obtain ⟨c', hc', hcR⟩ := Read.cons_iff.mp hr
      have hcc : x.childAt e = some c := Value.childAt_of_visibleChildAt hc
      rw [hcc] at hc'
      obtain rfl := Option.some.inj hc'
      have hstep : (∃ (Α' : BC.LftSet) (σ' : BC.Ty), SubtypeTF D Δ Γ Α' c.toBC σ' ∧
            Relation.ReflTransGen (BC.Ty.BoundStep D) σ' σ) ∨ Value.DescendCover D Δ Γ x := by
        rcases Value.visChild_toBC hc with hq | heq
        · rcases SubtypeTF.descend σ hq hwf hs with h | h | ⟨Α', w, τ_p, hsw, hf⟩
          · exact .inl h
          · exact .inr (.inl h)
          · exact .inr (.inr ⟨e, c, Α', w, τ_p, hc, hsw, hf⟩)
        · exact .inl ⟨Α, σ, heq ▸ hs, .refl⟩
      have hwfc : c.toBC.WellFormed D Δ := by
        rcases Value.visChild_toBC hc with hq | heq
        · exact hq.wellFormed hwf
        · exact heq ▸ hwf
      rcases hstep with ⟨Α', σ', hs', hb⟩ | hcov
      · rcases SubtypeTF.descendRead hs' hwfc hcR hvR with ⟨Α'', σ'', h1, h2⟩ | ⟨R₁, y, hy, hcy⟩
        · exact .inl ⟨Α'', σ'', h1, h2.trans hb⟩
        · exact .inr ⟨e :: R₁, y, Read.cons_iff.mpr ⟨c, hcc, hy⟩, hcy⟩
      · exact .inr ⟨[], x, .base rfl rfl, hcov⟩

end BorrowCheck.LLBCA

end
