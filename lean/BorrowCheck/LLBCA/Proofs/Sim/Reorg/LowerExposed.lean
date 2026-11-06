module

public import BorrowCheck.BC.Proofs.SubtypeLower
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubtypeInside

/-!
# Lowering a live exposed borrow before its pin (G1)

A live mutable borrow with a hidden initial lifetime `g`, inside a folded value `F` not hiding
`g` (the live-form position of `frozen_kill_steps`), is pinned in two steps by policy P:
its current lifetime is first lowered from `g` to `∅` inside `F` (a Reorg-Subtype keeping
`F`'s header, `Env.SimInvariant.subtypeInsideFolded`), then the now dead borrow is pinned
(Reorg-PinDeadMutableBorrow).

The lowering keeps the declared field typing of `F` (Subtype-Adt, folded to folded): the BC
view of the lowered field is a `BC.Value.LowerCur g` of the old one (`Write.toBC_lowerCur`),
and `BC.Subtype.lowerCur` keeps the field below its declared type, since `g` is hidden, hence
unconstrained, and the declared type does not mention it (`Value.lowerField_hasType`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The path `Π` goes, from `v`, through the edges `toBC` converts into the BC constructors
    `BC.Value.LowerCur` descends into outside borrow currents: tuple and constructor-application
    fields, boxes, fake mutable loans, shared loans and conditionals (neither through a
    mutable borrow, whose kill-step would read the lowered content, nor through an active
    reserved loan, whose current BC compares through its reservation). -/
def Value.LowerAlong : Value → PathElems → Prop
  | _, [] => True
  | .tuple vs, .field i :: Pi => ∃ v, vs[i]? = some v ∧ v.LowerAlong Pi
  | .fakeMutLoan _ v, .loan :: Pi => v.LowerAlong Pi
  | .shrLoan _ _ _ v, .loan :: Pi => v.LowerAlong Pi
  | .box v, .deref :: Pi => v.LowerAlong Pi
  | .adt _ _ true _ _ vs _ _ _, .field i :: Pi => ∃ v, vs[i]? = some v ∧ v.LowerAlong Pi
  | .ifThenElse _ _ v _ _, .ifThenElse :: Pi => v.LowerAlong Pi
  | _, _ :: _ => False

/-- **Lowering a mutable borrow's current lifetime lowers the BC view** of every value it is
    written in along a `Value.LowerAlong` path. -/
theorem Write.toBC_lowerCur {v out : Value} {P : PathElems} {ℓ : LoanId} {α₀ g : Lifetime}
    {τ_p_0 τ_p : BC.Value} {v_c : Value} {L : BC.Value → BC.Value → Prop}
    (hr : Read v P (.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c))
    (hw : Write v P (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) out) (hl : v.LowerAlong P)
    (hL : L τ_p v_c.toBC) :
    BC.Value.LowerCur g L false v.toBC out.toBC := by
  generalize hn : Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c = n at hw
  induction hw with
  | base hp hout =>
      subst hp hout hn
      have he := Read.det hr (.base rfl rfl)
      subst he
      simp only [Value.toBC]
      exact .lower rfl rfl rfl hL (.refl rfl)
  | var hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | derefBox hv hp hout _ ih =>
      subst hv hp hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC]
      exact .box rfl rfl (ih hrc hl hn)
  | derefMutBorrow hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | cyclicMutBorrow hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | pinnedMutBorrow hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | virtualMutLoan hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | fakeMutLoan hv hp hout _ ih =>
      subst hv hp hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (ih hrc hl hn)
  | bot hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | @shrLoan v₀ v_n out₀ v_inner out' vis ℓ' α projs Pi hv hp hout _ ih =>
      subst hv hp hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases vis with
      | true =>
          simp only [Value.toBC]
          exact .shrLoan rfl rfl (ih hrc hl hn)
      | false =>
          simp only [Value.toBC]
          exact ih hrc hl hn
  | activatedResBorrow hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | resLoan hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | activatedResLoan hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | cyclicResLoan hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | @fieldTuple v₀ v_n out₀ v_i v_i' vs i projs Pi hv hget hp hout _ ih =>
      subst hv hp hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      obtain ⟨u, hu, hlu⟩ := hl
      rw [hget, Option.some.injEq] at hu
      subst hu
      obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
      simp only [Value.toBC]
      refine .tuple rfl rfl (by simp) fun j hj => ?_
      simp only [List.getElem_map, List.getElem_set]
      split
      · rename_i hji
        subst hji
        rw [hvi]
        exact ih hrc hlu hn
      · exact .refl rfl
  | @fieldAdt v₀ v_n out₀ υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hget hp hout _ ih =>
      subst hv hp hout
      cases cons with
      | false => simp [Value.LowerAlong] at hl
      | true =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, hget, Option.some.injEq] at hc
          subst hc
          obtain ⟨u, hu, hlu⟩ := hl
          rw [hget, Option.some.injEq] at hu
          subst hu
          obtain ⟨hi, hvi⟩ := List.getElem?_eq_some_iff.mp hget
          simp only [Value.toBC]
          refine .cons rfl rfl (by simp) fun j hj => ?_
          simp only [List.getElem_map, List.getElem_set]
          split
          · rename_i hji
            subst hji
            rw [hvi]
            exact ih hrc hlu hn
          · exact .refl rfl
  | @ifThenElse source v_n target v₀ v₀' s b τ_i_0 τ projs Pi hv hp hout _ ih =>
      subst hv hp hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases b with
      | true =>
          simp only [Value.toBC, if_true]
          exact .ifThenElse rfl rfl (ih hrc hl hn) (.refl rfl)
      | false =>
          simp only [Value.toBC, Bool.false_eq_true, if_false]
          exact .ifThenElse rfl rfl (.refl rfl) (ih hrc hl hn)

/-- A lifetime not live in `Γ` occurs in none of its constraints, nor in those of `Γ`
    extended with lifetimes and no constraint (the hidden lifetimes of `Γ ∪ {hidden(Ω), ∅}`). -/
theorem _root_.BorrowCheck.BC.LftCtx.Unconstrained.extend_nil {Γ : BC.LftCtx} {g : Lifetime}
    (hg : g ∉ Γ.live) (X : List Lifetime) : (Γ.extend X []).Unconstrained g := by
  classical
  intro c hc
  have hc' : c ∈ Γ.constraints := by
    simp only [BC.LftCtx.extend, BC.LftCtx.killSet, Finset.mem_filter, Finset.mem_union,
      List.filterMap_nil, List.toFinset_nil, Finset.filter_empty, Finset.notMem_empty,
      or_false] at hc
    exact hc.1
  exact ⟨fun h => hg (h ▸ (Γ.liveValid c hc').1), fun h => hg (h ▸ (Γ.liveValid c hc').2)⟩

/-- **The declared field typing survives the lowering** (Subtype-Adt, folded to folded): a
    field whose BC view lowers, outside borrow currents, the current lifetime `g` of borrows
    whose content is below their promise (live form) stays below its declared type `τ` when
    `g` is live and unconstrained in the field context, is not an enclosing target shared
    loan, and `τ` does not mention it (`BC.Subtype.lowerCur_top`). -/
theorem HasType.lowerCur {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ Γ₁ Γ₂ : BC.LftCtx} {Α Α₂ : BC.LftSet} {ad : Bool} {υ υ' : Value} {τ : BC.Value}
    {g : Lifetime}
    (hty : HasType D Δ Γ Α υ τ) (hwf : υ.WellFormed D Δ Γ₂ Α₂ ad)
    (hlow : BC.Value.LowerCur g (fun p c => BC.Subtype D Δ.toBC Γ ∅ c p) false υ.toBC υ'.toBC)
    (hg : g ∈ Γ.live) (hu : Γ.Unconstrained g) (hΑ : some g ∉ Α)
    (hτ : τ.AllValidLifetimes Γ₁) (hg₁ : g ∉ Γ₁.live) :
    HasType D Δ Γ Α υ' τ :=
  BC.Subtype.lowerCur_top hD hg₁ hty hwf.bcWellFormed.toBC_layout.toWF hg hu hΑ hτ hlow

/-- **A node subtyping lifted along a `Value.LowerAlong` path** (`WriteRead.subtype_write`
    without its BC-view premise, which no node of such a path reads: there is no folded value,
    reserved loan or bottom on it). -/
theorem Write.subtype_lowerAlong {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v out old new : Value} {P : PathElems}
    (hr : Read v P old) (hw : Write v P new out) (hl : v.LowerAlong P) :
    ∀ {Α : BC.LftSet} {Λ : Finset LoanId} {ad : Bool}, v.WellFormed D Δ Γ Α ad →
      v.loanSet ⊆ Λ → Subtype D Δ Γ (Value.alphaAt Γ Α v P) Λ old new →
      Subtype D Δ Γ Α Λ v out := by
  induction hw with
  | base hp hout =>
      intro Α Λ ad _ _ hsub
      subst hp hout
      have he := Read.det hr (.base rfl rfl)
      subst he
      exact hsub
  | var hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | derefMutBorrow hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | cyclicMutBorrow hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | pinnedMutBorrow hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | virtualMutLoan hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | bot hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | activatedResBorrow hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | resLoan hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | activatedResLoan hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | cyclicResLoan hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | derefBox hv hp hout _ ih =>
      intro Α Λ ad hwf hvalid hsub
      subst hv hp hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .box rfl rfl (ih hrc hl hwf (by simpa [Value.loanSet, Value.loans] using hvalid)
        (by simpa only [Value.alphaAt] using hsub))
  | fakeMutLoan hv hp hout _ ih =>
      intro Α Λ ad hwf hvalid hsub
      subst hv hp hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .fakeMutLoan rfl rfl (.refl rfl) (ih hrc hl hwf
        (by simpa [Value.loanSet, Value.loans] using hvalid)
        (by simpa only [Value.alphaAt] using hsub))
  | @shrLoan v₀ v_n out₀ v_inner out' vis ℓ α projs Pi hv hp hout _ ih =>
      intro Α Λ ad hwf hvalid hsub
      subst hv hp hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have hid : ℓ ∈ Λ := hvalid (by simp [Value.loanSet, Value.loans])
      have hinnerRead : Read (.shrLoan vis ℓ α v_inner) [.loan] v_inner :=
        .shrLoan rfl rfl (.base rfl rfl)
      have hs := ih hrc hl hwf.2 (hinnerRead.loanSet_subset.trans hvalid)
        (by simpa only [Value.alphaAt] using hsub)
      refine .shrLoan rfl rfl (.refl rfl) ?_ ?_
      · intro hhidden
        rcases hwf.1 hhidden with ⟨-, hdead⟩ | ⟨β, hβ, hle, -⟩
        · exact .inl hdead
        · exact .inr ⟨β, hβ, hle⟩
      · simpa only [Finset.insert_eq_of_mem hid] using hs
  | @fieldTuple v₀ v_n out₀ v_i v_i' vs i projs Pi hv hget hp hout _ ih =>
      intro Α Λ ad hwf hvalid hsub
      subst hv hp hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      obtain ⟨u, hu, hlu⟩ := hl
      rw [hget, Option.some.injEq] at hu
      subst hu
      obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
      have hwf_i : v_i.WellFormed D Δ Γ Α ad := hvalue ▸ Values.WellFormed.get hwf i hi
      have hinnerRead : Read (.tuple vs) [.field i] v_i :=
        .fieldTuple rfl hget rfl (.base rfl rfl)
      have hs := ih hrc hlu hwf_i (hinnerRead.loanSet_subset.trans hvalid)
        (by simpa only [Value.alphaAt, hget] using hsub)
      exact .tuple rfl rfl (by simp) (subtype_set_fields hget hvalid hs)
  | @fieldAdt v₀ v_n out₀ υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hget hp hout _ ih =>
      intro Α Λ ad hwf hvalid hsub
      subst hv hp hout
      cases cons with
      | false => simp [Value.LowerAlong] at hl
      | true =>
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, hget, Option.some.injEq] at hc
          subst hc
          obtain ⟨u, hu, hlu⟩ := hl
          rw [hget, Option.some.injEq] at hu
          subst hu
          obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
          have hwf_i : υ_f.WellFormed D Δ Γ Α ad :=
            hvalue ▸ Values.WellFormed.get hwf.adt_values f hi
          have hinnerRead : Read (.adt T n true αs? τs υs ηs ζ φ) [.field f] υ_f :=
            .fieldAdt rfl hget rfl (.base rfl rfl)
          have hs := ih hrc hlu hwf_i (hinnerRead.loanSet_subset.trans hvalid)
            (by simpa only [Value.alphaAt, hget] using hsub)
          have hvalid' : (Value.tuple υs).loanSet ⊆ Λ := by
            simpa only [Value.loanSet, Value.loans] using hvalid
          obtain ⟨T_d, -, hshape, -, -, -, hcons, -⟩ := hwf
          obtain ⟨hη, hζ, hφ⟩ := hcons rfl
          subst hη hζ hφ
          refine .adt rfl rfl hshape hshape rfl (fun _ _ => .refl rfl) ?_ (fun h => absurd rfl h)
            (by simp) (by simp) (fun h => absurd rfl h) (by simp)
            (subtype_set_fields hget hvalid' hs) (fun h => absurd h (by simp))
          intro xs ys hx _
          have hnone := hshape.mp rfl
          rw [hnone] at hx
          cases hx
  | @ifThenElse source v_n target v₀ v₀' s b τ_i_0 τ projs Pi hv hp hout _ ih =>
      intro Α Λ ad hwf hvalid hsub
      subst hv hp hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .ifThenElse rfl rfl (ih hrc hl hwf.1
        (by simpa only [Value.loanSet, Value.loans] using hvalid)
        (by simpa only [Value.alphaAt] using hsub)) (.refl rfl)

/-- **The lowering as a Subtype-Adt step, folded to folded**: lowering, along a
    `Value.LowerAlong` path of the field `k` of a folded value, the current lifetime of a
    mutable borrow from `g` to `∅` (Subtype-MutableBorrow, `g ≥ ∅`) is an LLBCα subtyping of the
    folded value, keeping its header: the declared typing of the changed field holds by
    `HasType.lowerCur`, from the live form of the borrow, when `g` is live and unconstrained in
    the field context, is not an enclosing shared loan, and the declared field types do not
    mention it. -/
theorem Subtype.lowerFolded {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ Γ₁ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {ad : Bool}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {τs : List BC.Value}
    {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    {υ υ' : Value} {S : PathElems} {ℓ : LoanId} {α₀ g : Lifetime} {τ_p_0 τ_p : BC.Value}
    {v_c : Value}
    (hwf : (Value.adt T n false (some αs) τs υs ηs ζ φ).WellFormed D Δ Γ Α ad)
    (hvalid : (Value.adt T n false (some αs) τs υs ηs ζ φ).loanSet ⊆ Λ)
    (hk : υs[k]? = some υ)
    (hr : Read υ S (.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c))
    (hw : Write υ S (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) υ') (hl : υ.LowerAlong S)
    (hlive : BC.Subtype D Δ.toBC (Γ.kill ζ) ∅ v_c.toBC τ_p)
    (hg : g ∈ (Γ.kill ζ).live) (hu : (Γ.kill ζ).Unconstrained g) (hΑ : some g ∉ Α)
    (hτf : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ τ ∈ T_d.fieldTypes n αs τs (ηs.map some), τ.AllValidLifetimes Γ₁)
    (hg₁ : g ∉ Γ₁.live) :
    Subtype D Δ Γ Α Λ (.adt T n false (some αs) τs υs ηs ζ φ)
      (.adt T n false (some αs) τs (υs.set k υ') ηs ζ φ) := by
  obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hk
  have hwfs := hwf.adt_values
  have hwf_k : υ.WellFormed D Δ Γ Α ad := hvalue ▸ Values.WellFormed.get hwfs k hi
  have hinnerRead : Read (.adt T n false (some αs) τs υs ηs ζ φ) [.field k] υ :=
    .fieldAdt rfl hk rfl (.base rfl rfl)
  have hnode : Subtype D Δ Γ (Value.alphaAt Γ Α υ S) Λ
      (.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c) (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) :=
    .mutBorrow rfl rfl (.deadLe .empty) (.refl rfl) (.refl rfl)
  have hυsub : Subtype D Δ Γ Α Λ υ υ' :=
    Write.subtype_lowerAlong hr hw hl hwf_k (hinnerRead.loanSet_subset.trans hvalid) hnode
  have hvalid' : (Value.tuple υs).loanSet ⊆ Λ := by
    simpa only [Value.loanSet, Value.loans] using hvalid
  obtain ⟨T_d, hT, hshape, hαs, -, hn, -, hnc, -, -, hhas, -, -⟩ := hwf
  simp only [Bool.false_eq_true, ↓reduceIte, Option.getD_some, forall_const] at hhas
  have hlow : BC.Value.LowerCur g (fun p c => BC.Subtype D Δ.toBC (Γ.kill ζ) ∅ c p) false
      υ.toBC υ'.toBC := Write.toBC_lowerCur hr hw hl hlive
  refine .adt rfl rfl hshape hshape rfl (fun _ _ => .refl rfl) ?_ (fun _ => ⟨rfl, rfl⟩)
    (by simp) (by simp) (fun h => absurd rfl h) (by simp)
    (subtype_set_fields hk hvalid' hυsub) ?_
  · intro xs ys hx hy
    have he := Option.some.inj (hx.symm.trans hy)
    subst he
    exact .refl rfl
  · intro _
    refine ⟨T_d, αs, rfl, hT, hαs αs rfl, hn, (hnc rfl).1, ?_⟩
    intro τf hτf j hj hj'
    subst hτf
    have hj₀ : j < υs.length := by simpa using hj
    by_cases hjk : j = k
    · subst hjk
      have hty := hhas j hj₀ hj'
      rw [hvalue] at hty
      have h := HasType.lowerCur hD hty hwf_k hlow hg hu hΑ
        (hτf T_d hT _ (List.getElem_mem hj')) hg₁
      simpa only [HasType, List.getElem_set_self] using h
    · have h := hhas j hj₀ hj'
      simpa only [HasType, List.getElem_set, if_neg (Ne.symm hjk)] using h

end BorrowCheck.LLBCA

end
