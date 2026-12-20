module

public import BorrowCheck.LLBCA.Proofs.ProtWP2
public import BorrowCheck.BC.Proofs.SubtypeLower
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.SubtypeInside
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RetargetOne
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynSame354
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterMbSynSame367B

/-!
# Lowering a live exposed borrow before its pin (G1)

A live mutable borrow with a hidden initial lifetime `g`, inside a folded value `F` not hiding
`g` (the live-form position of `frozen_kill_steps`), is pinned in two steps by policy P:
its current lifetime is first lowered from `g` to `∅` inside `F` (a Reorg-Subtype keeping
`F`'s header, `Env.SimInvariant.subtypeInsideFolded`), then the now dead borrow is pinned
(Reorg-PinDeadMutableBorrow).

The lowering keeps the declared field typing of `F` (Subtype-Adt, folded to folded): the BC
view of the lowered field is a `BC.Ty.LowerCur g` of the old one (`Write.toBC_lowerCur`),
and `BC.Subtype.lowerCur` keeps the field below its declared type, since `g` is hidden, hence
unconstrained, and the declared type does not mention it (`Value.lowerField_hasType`).
-/


@[expose] public section

namespace BorrowCheck.LLBCA

/-- The path `Π` goes, from `v`, through the edges `toBC` converts into the BC constructors
    `BC.Ty.LowerCur` descends into outside borrow currents: tuple and constructor-application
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
    {τ_p_0 τ_p : BC.Ty} {v_c : Value} {L : BC.Ty → BC.Ty → Prop}
    (hr : Read v P (.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c))
    (hw : Write v P (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) out) (hl : v.LowerAlong P)
    (hL : L τ_p v_c.toBC) :
    BC.Ty.LowerCur g L false v.toBC out.toBC := by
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
  | deadMutBorrow hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | deadShrBorrow hv hp => subst hv hp; simp [Value.LowerAlong] at hl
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
  | fieldVariants hv _ hp => subst hv hp; simp [Value.LowerAlong] at hl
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
    simp only [BC.LftCtx.extend, BC.LftCtx.kill, Finset.mem_filter, Finset.mem_union,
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
    {Γ Γ₁ Γ₂ : BC.LftCtx} {Α Α₂ : BC.LftSet} {ad : Bool} {υ υ' : Value} {τ : BC.Ty}
    {g : Lifetime}
    (hty : HasType D Δ Γ Α υ τ) (hwf : υ.WellFormed D Δ Γ₂ Α₂ ad)
    (hlow : BC.Ty.LowerCur g (fun p c => BC.Subtype D Δ.toBC Γ ∅ c p) false υ.toBC υ'.toBC)
    (hg : g ∈ Γ.live) (hu : Γ.Unconstrained g) (hΑ : some g ∉ Α)
    (hτ : τ.ValidLifetimes Γ₁) (hg₁ : g ∉ Γ₁.live) :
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
  | deadMutBorrow hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | deadShrBorrow hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | activatedResBorrow hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | resLoan hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | activatedResLoan hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | cyclicResLoan hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | fieldVariants hv _ hp => subst hv hp; simp [Value.LowerAlong] at hl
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
      exact .fakeMutLoan rfl rfl (.reflOld rfl) (ih hrc hl hwf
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
      refine .shrLoan rfl rfl (.reflOld rfl) ?_ ?_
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
          refine .adt rfl rfl hshape hshape rfl (fun _ _ => .reflOld rfl) ?_ (fun h => absurd rfl h)
            (by simp) (by simp) (fun h => absurd rfl h) (by simp)
            (subtype_set_fields hget hvalid' hs) (fun h => absurd h (by simp))
          intro xs θx ys θy hx _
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
        (by simpa only [Value.alphaAt] using hsub)) (.reflOld rfl)

/-- **The lowering as a Subtype-Adt step, folded to folded**: lowering, along a
    `Value.LowerAlong` path of the field `k` of a folded value, the current lifetime of a
    mutable borrow from `g` to `∅` (Subtype-MutableBorrow, `g ≥ ∅`) is an LLBCα subtyping of the
    folded value, keeping its header: the declared typing of the changed field holds by
    `HasType.lowerCur`, from the live form of the borrow, when `g` is live and unconstrained in
    the field context, is not an enclosing shared loan, and the declared field types do not
    mention it. -/
theorem Subtype.lowerFolded {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ Γ₁ : BC.LftCtx} {Α : BC.LftSet} {Λ : Finset LoanId} {ad : Bool}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty}
    {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    {υ υ' : Value} {S : PathElems} {ℓ : LoanId} {α₀ g : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {v_c : Value}
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs υs ηs ζ φ).WellFormed D Δ Γ Α ad)
    (hvalid : (Value.adt T n false (some (αs, θ₀)) τs υs ηs ζ φ).loanSet ⊆ Λ)
    (hk : υs[k]? = some υ)
    (hr : Read υ S (.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c))
    (hw : Write υ S (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) υ') (hl : υ.LowerAlong S)
    (hlive : BC.Subtype D Δ.toBC (Γ.killOpt ζ) ∅ v_c.toBC τ_p)
    (hg : g ∈ (Γ.killOpt ζ).live) (hu : (Γ.killOpt ζ).Unconstrained g) (hΑ : some g ∉ Α)
    (hτf : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ τ ∈ T_d.fieldTypesExists n αs τs (ηs.map some), τ.ValidLifetimes Γ₁)
    (hg₁ : g ∉ Γ₁.live) :
    Subtype D Δ Γ Α Λ (.adt T n false (some (αs, θ₀)) τs υs ηs ζ φ)
      (.adt T n false (some (αs, θ₀)) τs (υs.set k υ') ηs ζ φ) := by
  obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hk
  have hwfs := hwf.adt_values
  have hwf_k : υ.WellFormed D Δ Γ Α ad := hvalue ▸ Values.WellFormed.get hwfs k hi
  have hinnerRead : Read (.adt T n false (some (αs, θ₀)) τs υs ηs ζ φ) [.field k] υ :=
    .fieldAdt rfl hk rfl (.base rfl rfl)
  have hnode : Subtype D Δ Γ (Value.alphaAt Γ Α υ S) Λ
      (.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c) (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) :=
    .mutBorrow rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl) (.refl rfl)
  have hυsub : Subtype D Δ Γ Α Λ υ υ' :=
    Write.subtype_lowerAlong hr hw hl hwf_k (hinnerRead.loanSet_subset.trans hvalid) hnode
  have hvalid' : (Value.tuple υs).loanSet ⊆ Λ := by
    simpa only [Value.loanSet, Value.loans] using hvalid
  obtain ⟨T_d, hT, hshape, hαs, -, hn, -, hnc, -, -, hhas, -, -⟩ := hwf
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some,
    forall_const] at hhas
  have hlow : BC.Ty.LowerCur g (fun p c => BC.Subtype D Δ.toBC (Γ.killOpt ζ) ∅ c p) false
      υ.toBC υ'.toBC := Write.toBC_lowerCur hr hw hl hlive
  refine .adt rfl rfl hshape hshape rfl (fun _ _ => .reflOld rfl) ?_ (fun _ => ⟨rfl, rfl⟩)
    (by simp) (by simp) (fun h => absurd rfl h) (by simp)
    (subtype_set_fields hk hvalid' hυsub) ?_
  · intro xs θx ys θy hx hy
    have he := Option.some.inj (hx.symm.trans hy)
    injection he with hxy hθ
    subst hxy hθ
    exact ⟨rfl, .reflOld rfl⟩
  · intro _
    refine ⟨T_d, αs, θ₀, rfl, fun h => absurd h (by decide), hT, (hαs αs θ₀ rfl).1, hn,
      (hnc rfl).1, fieldsσ_of_fieldTypesExists ?_⟩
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

/-! ### Well-formedness of the lowered fold -/

/-- A lowering along a `Value.LowerAlong` path keeps the layout of the value it is written in:
    the BC views have the same shape (`BC.Ty.LowerCur.shape_eq`). -/
theorem Write.compatType_lowerAlong {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {v out : Value} {P : PathElems} {ℓ : LoanId} {α₀ g : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v_c : Value} {τ : BC.Ty}
    (hr : Read v P (.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c))
    (hw : Write v P (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) out) (hl : v.LowerAlong P)
    (hwf : v.WellFormed D Δ Γ Α ad) (hc : CompatType D v τ) : CompatType D out τ := by
  have hlow : BC.Ty.LowerCur g (fun _ _ => True) false v.toBC out.toBC :=
    Write.toBC_lowerCur hr hw hl trivial
  have hbc : BC.Ty.WellFormed D Δ.toBC v.toBC := hwf.bcWellFormed.toBC_layout.toWF
  unfold CompatType at hc ⊢
  exact (BC.Compat.ofShape (hlow.wellFormed hbc) hbc hlow.shape_eq).trans hc

/-- **Lowering keeps well-formedness along a `Value.LowerAlong` path**, at every index and
    mode: a mutable borrow's clause asks `α ≤ α₀`, which `∅` satisfies, and the containers on
    the path only read the layout of what changes. -/
theorem Write.wellFormed_lowerAlong {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {v out : Value} {P : PathElems} {ℓ : LoanId} {α₀ g : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hr : Read v P (.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c))
    (hw : Write v P (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) out) (hl : v.LowerAlong P) :
    ∀ {Α : BC.LftSet} {ad : Bool}, v.WellFormed D Δ Γ Α ad → out.WellFormed D Δ Γ Α ad := by
  generalize hn : Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c = n at hw
  induction hw with
  | base hp hout =>
      intro Α ad hwf
      subst hp hout hn
      have he := Read.det hr (.base rfl rfl)
      subst he
      obtain ⟨-, h2, h3, h4, h5⟩ := hwf
      exact ⟨.deadLe (.emptyDead rfl), h2, h3, h4, h5⟩
  | var hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | derefMutBorrow hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | cyclicMutBorrow hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | pinnedMutBorrow hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | virtualMutLoan hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | bot hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | deadMutBorrow hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | deadShrBorrow hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | activatedResBorrow hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | resLoan hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | activatedResLoan hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | cyclicResLoan hv hp => subst hv hp; simp [Value.LowerAlong] at hl
  | fieldVariants hv _ hp => subst hv hp; simp [Value.LowerAlong] at hl
  | derefBox hv hp hout _ ih =>
      intro Α ad hwf
      subst hv hp hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact ih hrc hl hn hwf
  | fakeMutLoan hv hp hout _ ih =>
      intro Α ad hwf
      subst hv hp hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact ih hrc hl hn hwf
  | shrLoan hv hp hout _ ih =>
      intro Α ad hwf
      subst hv hp hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact ⟨hwf.1, ih hrc hl hn hwf.2⟩
  | @fieldTuple v₀ v_n out₀ v_i v_i' vs i projs Pi hv hget hp hout _ ih =>
      intro Α ad hwf
      subst hv hp hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, hget, Option.some.injEq] at hc
      subst hc
      obtain ⟨u, hu, hlu⟩ := hl
      rw [hget, Option.some.injEq] at hu
      subst hu
      obtain ⟨hi, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
      have hwf_i := Values.WellFormed.get hwf i hi
      rw [hvalue] at hwf_i
      exact Values.WellFormed.set hwf hi (ih hrc hlu hn hwf_i)
  | @fieldAdt v₀ v_n out₀ υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hget hp hout hinner
      ih =>
      intro Α ad hwf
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
          obtain ⟨hf, hvalue⟩ := List.getElem?_eq_some_iff.mp hget
          obtain ⟨T_d, hd, h1, h2, h3, h4, h5, h6, hlenυ, hcompat, hhas, hwfυs, hwfa⟩ := hwf
          have hwf_f := Values.WellFormed.get hwfυs f hf
          rw [hvalue] at hwf_f
          refine ⟨T_d, hd, h1, h2, h3, h4, h5, h6, ?_, ?_, fun h => absurd h (by simp),
            Values.WellFormed.set hwfυs hf (ih hrc hlu hn hwf_f), hwfa⟩
          · simpa using hlenυ
          · intro k hk hk'
            by_cases hkf : k = f
            · subst hkf
              have h := hcompat k (by simpa using hk) hk'
              rw [hvalue] at h
              rw [List.getElem_set_self]
              exact Write.compatType_lowerAlong hrc (hn ▸ hinner) hlu hwf_f h
            · rw [List.getElem_set_ne (Ne.symm hkf)]
              exact hcompat k (by simpa using hk) hk'
  | @ifThenElse source v_n target v₀ v₀' s b τ_i_0 τ projs Pi hv hp hout hinner ih =>
      intro Α ad hwf
      subst hv hp hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      obtain ⟨hcw, h2, hcompat, h4, h5⟩ := hwf
      exact ⟨ih hrc hl hn hcw, h2, Write.compatType_lowerAlong hrc (hn ▸ hinner) hl hcw hcompat,
        h4, h5⟩

/-- **The lowered fold is well formed**, at an index `Α` that is not an enclosing shared loan
    of lifetime `g`: the field `k` by `Write.wellFormed_lowerAlong`, its layout by
    `Write.compatType_lowerAlong`, its declared typing by `HasType.lowerCur`. -/
theorem Value.WellFormed.lowerFolded {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {Γ Γ₁ : BC.LftCtx} {Α : BC.LftSet} {ad : Bool}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty}
    {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    {υ υ' : Value} {S : PathElems} {ℓ : LoanId} {α₀ g : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {v_c : Value}
    (hwf : (Value.adt T n false (some (αs, θ₀)) τs υs ηs ζ φ).WellFormed D Δ Γ Α ad)
    (hk : υs[k]? = some υ)
    (hr : Read υ S (.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c))
    (hw : Write υ S (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) υ') (hl : υ.LowerAlong S)
    (hlive : BC.Subtype D Δ.toBC (Γ.killOpt ζ) ∅ v_c.toBC τ_p)
    (hg : g ∈ (Γ.killOpt ζ).live) (hu : (Γ.killOpt ζ).Unconstrained g) (hΑ : some g ∉ Α)
    (hτf : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ τ ∈ T_d.fieldTypesExists n αs τs (ηs.map some), τ.ValidLifetimes Γ₁)
    (hg₁ : g ∉ Γ₁.live) :
    (Value.adt T n false (some (αs, θ₀)) τs (υs.set k υ') ηs ζ φ).WellFormed D Δ Γ Α ad := by
  obtain ⟨hf, hvalue⟩ := List.getElem?_eq_some_iff.mp hk
  obtain ⟨T_d, hd, h1, h2, h3, h4, h5, h6, hlenυ, hcompat, hhas, hwfυs, hwfa⟩ := hwf
  have hwf_k := Values.WellFormed.get hwfυs k hf
  rw [hvalue] at hwf_k
  have hlow : BC.Ty.LowerCur g (fun p c => BC.Subtype D Δ.toBC (Γ.killOpt ζ) ∅ c p) false
      υ.toBC υ'.toBC := Write.toBC_lowerCur hr hw hl hlive
  refine ⟨T_d, hd, h1, h2, h3, h4, h5, h6, ?_, ?_, ?_,
    Values.WellFormed.set hwfυs hf (Write.wellFormed_lowerAlong hr hw hl hwf_k), hwfa⟩
  · simpa using hlenυ
  · intro j hj hj'
    by_cases hjk : j = k
    · subst hjk
      have h := hcompat j (by simpa using hj) hj'
      rw [hvalue] at h
      rw [List.getElem_set_self]
      exact Write.compatType_lowerAlong hr hw hl hwf_k h
    · rw [List.getElem_set_ne (Ne.symm hjk)]
      exact hcompat j (by simpa using hj) hj'
  · intro hcons j hj hj'
    by_cases hjk : j = k
    · subst hjk
      have h := hhas hcons j (by simpa using hj) hj'
      rw [hvalue] at h
      rw [List.getElem_set_self]
      simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at h ⊢
      exact HasType.lowerCur hD h hwf_k hlow hg hu hΑ
        (hτf T_d hd _ (List.getElem_mem _)) hg₁
    · rw [List.getElem_set_ne (Ne.symm hjk)]
      exact hhas hcons j (by simpa using hj) hj'

/-- A lowering path crosses no mutable borrow or reserved loan. -/
theorem Value.LowerAlong.plainAlong {v : Value} {S : PathElems} (h : v.LowerAlong S) :
    v.PlainAlong S := by
  induction S generalizing v with
  | nil => trivial
  | cons e S ih =>
      cases v <;> cases e <;> simp only [Value.LowerAlong, Value.PlainAlong] at h ⊢
      all_goals first
        | exact ih h
        | (obtain ⟨w, hw, hw'⟩ := h; exact ⟨w, hw, ih hw'⟩)
        | (rename_i c _ _ _ _ _ _ _; cases c <;> simp only [Value.LowerAlong] at h
           obtain ⟨w, hw, hw'⟩ := h; exact ⟨w, hw, ih hw'⟩)

/-- A read along a pin path is a read along a writable path. -/
theorem Value.PinAlong.writeRead {v r : Value} {P : PathElems} (hpa : v.PinAlong P)
    (hr : Read v P r) : WriteRead v P r := by
  induction P generalizing v with
  | nil =>
      have he := Read.det hr (.base rfl rfl)
      subst he
      exact .base rfl rfl
  | cons e P ih =>
      obtain ⟨c, hc, hpc⟩ := Value.pinAlong_cons.mp hpa
      obtain ⟨c', hc', hrc⟩ := Read.cons_iff.mp hr
      rw [Value.pinChildAt_childAt hc] at hc'
      cases hc'
      have hw := ih hpc hrc
      unfold Value.pinChildAt at hc
      split at hc
      next vs i => exact .fieldTuple rfl hc rfl hw
      next => cases hc; exact .derefMutBorrow rfl rfl hw
      next => cases hc; exact .fakeMutLoan rfl rfl hw
      next => cases hc; exact .shrLoan rfl rfl hw
      next => cases hc; exact .resLoan rfl rfl hw
      next => cases hc; exact .derefBox rfl rfl hw
      next => exact .fieldAdt rfl hc rfl hw
      next => exact .fieldVariants rfl hc rfl hw
      next => cases hc; exact .ifThenElse rfl rfl hw
      next => cases hc; exact .activatedResBorrow rfl rfl hw
      next => cases hc; exact .activatedResLoan rfl rfl hw
      next => cases hc

/-! ### The kill-steps of the lowered environment -/

/-- **`frozen_kill_steps` across the lowering of a borrow's current lifetime** along a pin path:
    the lowered borrow is dead and asks for the live form (`hlive`); every other borrow is read
    unchanged, with the same visibility and folded ancestors (the lowered borrow keeps its
    children and its kind), except a strict ancestor borrow, whose content keeps its BC view
    (`hanc`: the lowering happens inside a folded value below it). -/
theorem Env.FrozenKillStepsV1.lowerAt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hfks : Env.FrozenKillStepsV1 D Δ Γ Ω) {π : Path} {root : Value}
    {ℓ : LoanId} {α₀ g : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hl : Ω.lookup π.pos = some root)
    (hm : Read root π.projs (.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c))
    (hpa : root.PinAlong π.projs)
    (hw : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) Ω')
    (hlive : HasType D Δ (Env.hctx Γ Ω) ∅ v_c τ_p)
    (hanc : ∀ (R S : PathElems) (ℓ' : LoanId) (a₀ : Lifetime) (a : Option Lifetime)
      (p₀ p : BC.Ty) (w₀ w : Value), π.projs = R ++ .deref :: S →
      Read root R (.mutBorrow ℓ' a₀ a p₀ p w₀) →
      Write w₀ S (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) w → w.toBC = w₀.toBC) :
    Env.FrozenKillStepsV1 D Δ Γ Ω' := by
  have hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c) := .base hl hm
  have hrnew : EnvRead Ω' π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := hw.read_written
  have hc : ∀ e, (Value.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c).childAt e =
      (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).childAt e := by
    intro e
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  have hvc : ∀ e, (Value.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c).visibleChildAt e =
      (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).visibleChildAt e := by
    intro e
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  have huc : ∀ e, (Value.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c).upToFoldedChildAt e =
      (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).upToFoldedChildAt e := by
    intro e
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  have hout' : ∀ ρ : Path, (Ω'.OutsideCurFrame ρ ↔ Ω.OutsideCurFrame ρ) := by
    intro ρ
    obtain ⟨-, -, hΩ'⟩ := hw
    unfold Env.OutsideCurFrame
    rw [hΩ', Env.curFrame_bindings_length_update]
  have hπself : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S he
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
    simp at h'
  have hbelowVis : ∀ (e : PathElem) (S : PathElems),
      Ω.VisiblePath (π ++ (e :: S)) → Ω'.VisiblePath (π ++ (e :: S)) := by
    intro e S h
    obtain ⟨hπv, hv⟩ := (hr.visiblePath_append (e :: S)).mp h
    refine (hrnew.visiblePath_append (e :: S)).mpr ⟨(hw.visiblePath_iff π hπself).mpr hπv, ?_⟩
    obtain ⟨c, hce, hcv⟩ := Value.visibleAlong_cons.mp hv
    exact Value.visibleAlong_cons.mpr ⟨c, (hvc e) ▸ hce, hcv⟩
  have hbelowIFH : ∀ (e : PathElem) (S : PathElems) (a₀ : Lifetime),
      Ω.InsideFoldedHiding (π ++ (e :: S)) a₀ → Ω'.InsideFoldedHiding (π ++ (e :: S)) a₀ := by
    intro e S a₀ h
    rcases Env.InsideFoldedHiding.append_cases hr h with hi | ⟨b, e', S', r, hT, hrb, hf⟩
    · exact ((hw.insideFoldedHiding_iff π hπself).mpr hi).append (e :: S)
    · cases b with
      | nil =>
          obtain ⟨_, _, _, _, _, _, _, _, he, _⟩ := hf
          rw [Read.det hrb (.base rfl rfl)] at he
          cases he
      | cons e₀ b' =>
          obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hrb
          have hrb' : Read (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) (e₀ :: b') r :=
            Read.cons_iff.mpr ⟨c, (hc e₀) ▸ hce, hcs⟩
          rw [hT]
          exact Env.InsideFoldedHiding.of_read hrnew hrb' hf
  have hbelowIFNH : ∀ (e : PathElem) (S : PathElems) (a₀ : Lifetime),
      Ω'.InsideFoldedNotHiding (π ++ (e :: S)) a₀ →
        Ω.InsideFoldedNotHiding (π ++ (e :: S)) a₀ := by
    intro e S a₀ h
    obtain ⟨⟨ρp, Q⟩, k, S', T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrQ, hη, hυ, hvυ⟩ := h
    have hw₁ := hw
    obtain ⟨hl₁, hwv, hΩ'⟩ := hw₁
    rename_i root₁ out
    have hroot : root₁ = root := Option.some.inj (hl₁.symm.trans hl)
    subst hroot
    obtain ⟨πp, πP⟩ := π
    change ρp = πp at hpos
    change πP ++ e :: S = Q ++ PathElem.field k :: S' at hQ
    subst hpos
    rcases List.append_eq_append_iff.mp hQ with ⟨a', hQa, hrest⟩ | ⟨c', hπc, hc'⟩
    · cases a' with
      | nil =>
          simp only [List.append_nil] at hQa
          subst hQa
          have he := EnvRead.det hrQ hrnew
          cases he
      | cons a₁ a'' =>
          simp only [List.cons_append, List.cons.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          subst hQa
          rcases EnvWrite.keepPin_read_back hl hm hpa hw hc hrQ with
            ⟨hρ, -⟩ | hrQ₀ | ⟨e₁, S₁, y, -, hS₁, -⟩
          · have h := congrArg (fun ρ : Path => ρ.projs.length) hρ
            simp at h
          · refine ⟨⟨ρp, πP ++ e :: a''⟩, k, S', T, n, αs, τs, υs, ηs, ζ, φ, υ, rfl,
              by simp, ?_, hrQ₀, hη, hυ, hvυ⟩
            have hvf' : Ω'.VisiblePathUpToFolded ((⟨ρp, πP⟩ : Path) ++ (e :: a'')) := hvf
            obtain ⟨hπv, hnv'⟩ := (hrnew.visiblePathUpToFolded_append (e :: a'')).mp hvf'
            refine (hr.visiblePathUpToFolded_append (e :: a'')).mpr
              ⟨(hw.visiblePathUpToFolded_iff _ hπself).mp hπv, ?_⟩
            obtain ⟨c, hce, hcv⟩ := Value.visibleAlongUpToFolded_cons.mp hnv'
            exact Value.visibleAlongUpToFolded_cons.mpr ⟨c, (huc e).trans hce, hcv⟩
          · have h := congrArg List.length hS₁
            simp at h
    · cases c' with
      | nil =>
          simp only [List.append_nil, List.nil_append] at hπc hc'
          subst hπc
          have he := EnvRead.det hrQ hrnew
          cases he
      | cons c₀ c'' =>
          simp only [List.cons_append, List.cons.injEq] at hc'
          obtain ⟨rfl, rfl⟩ := hc'
          subst hπc
          obtain ⟨y, y', hry, hwy, hwQ⟩ :=
            Write.split (π₀ := Q) (π₁ := PathElem.field k :: c'') hwv
          have hy' : y' = .adt T n false αs τs υs ηs ζ φ := by
            cases hrQ with
            | base hlx hrx =>
                subst hΩ'
                rw [Env.lookup_update_self hl] at hlx
                cases hlx
                exact Read.det hwQ.readback hrx
          subst hy'
          cases hwy with
          | @fieldAdt _ _ _ υ_f υ' T' n' cons' αs' τs' υs₀ ηs' ζ' φ' f projs Pi hv hget hp hout
              hinner =>
              injection hp with hf hPi
              injection hf with hf
              subst hf hPi hv
              injection hout with hT hn hcons hαs hτs hυs hηs hζ hφ
              subst hT hn hcons hαs hτs hηs hζ hφ hυs
              obtain ⟨hk, -⟩ := List.getElem?_eq_some_iff.mp hget
              have hυe : υ = υ' := by
                rw [List.getElem?_set_self hk] at hυ
                exact (Option.some.inj hυ).symm
              subst hυe
              have hrov : Read υ_f c'' (.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c) := by
                obtain ⟨m, hm₁, hm₂⟩ := hm.split
                have := hm₁.det hry
                subst this
                obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hm₂
                simp only [Value.childAt, hget, Option.some.injEq] at hce
                subst hce
                exact hcs
              have hq : ∀ (e' : PathElem) (S'' : PathElems),
                  (⟨ρp, Q⟩ : Path) ≠ (⟨ρp, Q ++ PathElem.field k :: c''⟩ : Path) ++ (e' :: S'') := by
                intro e' S'' he'
                have h := congrArg (fun ρ : Path => ρ.projs.length) he'
                simp at h
              obtain ⟨hvc'', hvnv⟩ := (Read.visibleAlong_append hinner.readback (e :: S)).mp hvυ
              have hvc₀ := (Write.visibleAlong_iff hinner c'' (fun e' S'' h => by
                have := congrArg List.length h
                simp at this)).mp hvc''
              obtain ⟨c, hce, hcv⟩ := Value.visibleAlong_cons.mp hvnv
              have hvov : (Value.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c).VisibleAlong (e :: S) :=
                Value.visibleAlong_cons.mpr ⟨c, (hvc e).trans hce, hcv⟩
              exact ⟨⟨ρp, Q⟩, k, c'' ++ e :: S, T, n, αs, τs, υs₀, ηs, ζ, φ, υ_f, rfl, by simp,
                (hw.visiblePathUpToFolded_iff _ hq).mp hvf, .base hl hry, hη, hget,
                (Read.visibleAlong_append hrov (e :: S)).mpr ⟨hvc₀, hvov⟩⟩
          | base hp => cases hp
          | var _ hp | derefBox _ hp | derefMutBorrow _ hp | cyclicMutBorrow _ hp
          | pinnedMutBorrow _ hp | virtualMutLoan _ hp | fakeMutLoan _ hp | bot _ hp
          | deadMutBorrow _ hp | deadShrBorrow _ hp
          | shrLoan _ hp | activatedResBorrow _ hp | resLoan _ hp | activatedResLoan _ hp
          | cyclicResLoan _ hp | ifThenElse _ hp => cases hp
          | fieldTuple _ _ _ hout => cases hout
          | fieldVariants _ _ _ hout => cases hout
  have hhid : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
  have hE : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    id (EnvWrite.hctx_eq hw hr (by simp [Value.folds]))
  have hA := hw.anchors_iff_of_folds hr (by simp [Value.folds])
  have hPeq : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl hA
  have hch := fun a₀ => Env.chain_mono (fun x hx => hhid ▸ hx) (fun p hp => (hA p).mpr hp) a₀
  unfold Env.FrozenKillStepsV1
  rw [hE, hPeq, hhid]
  rintro π_b ℓ' a₀ a p₀ p w ⟨hx, hnv, hcond, hfold⟩
  have hcond₀ : a₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∨
      (Ω.OutsideCurFrame π_b ∧ a₀ ∉ Γ.frozen ∪ Ω.hidden.toFinset) :=
    hcond.imp_right fun h => ⟨(hout' _).mp h.1, h.2⟩
  rcases EnvWrite.keepPin_read_back hl hm hpa hw hc hx with
    ⟨_, he⟩ | hx₀ | ⟨e, S, y, hpos, hS, hy, hwy, _⟩
  · injection he with _ _ ha _ hp hw'
    subst ha hp hw'
    exact ⟨fun _ => hlive, fun h => absurd rfl h⟩
  · by_cases hbelow : ∃ (e : PathElem) (S : PathElems), π_b = π ++ (e :: S)
    · obtain ⟨e, S, rfl⟩ := hbelow
      obtain ⟨hn, hs⟩ := hfks _ ℓ' a₀ a p₀ p w ⟨hx₀, fun h => hnv (hbelowVis e S h), hcond₀,
        fun hi => hfold (Env.InsideFoldedHidingChain.transport (hch a₀)
          (fun β hi => hbelowIFH e S β hi) hi)⟩
      exact ⟨fun hα => hn (hα.imp_right (hbelowIFNH e S a₀)), hs⟩
    · simp only [not_exists] at hbelow
      obtain ⟨hn, hs⟩ := hfks _ ℓ' a₀ a p₀ p w ⟨hx₀,
        fun h => hnv ((hw.visiblePath_iff _ hbelow).mpr h), hcond₀,
        fun hi => hfold (Env.InsideFoldedHidingChain.transport (hch a₀)
          (fun _ hi => (hw.insideFoldedHiding_iff _ hbelow).mpr hi) hi)⟩
      exact ⟨fun hα => hn (hα.imp_right (hw.insideFoldedNotHiding_iff _ hbelow).mp), hs⟩
  · obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
    have hρ : ∀ (e' : PathElem) (S' : PathElems), π_b ≠ π ++ (e' :: S') := by
      intro e' S' he'
      have h := congrArg Path.projs he'
      simp only [Path.append_projs] at h
      rw [h] at hS
      have := congrArg List.length hS
      simp at this
    have hread₀ : Read root π_b.projs (.mutBorrow ℓ' a₀ a p₀ p w₀) := by
      cases hy with
      | base hly hry =>
          rw [hpos, hl] at hly
          cases hly
          exact hry
    have hto₀ : w.toBC = w₀.toBC := hanc _ S ℓ' a₀ a p₀ p w₀ w hS hread₀ hw₀
    obtain ⟨hn₀, hs₀⟩ := hfks _ ℓ' a₀ a p₀ p w₀ ⟨hy, fun h => hnv ((hw.visiblePath_iff _ hρ).mpr h),
      hcond₀, fun hi => hfold (Env.InsideFoldedHidingChain.transport (hch a₀)
        (fun _ hi => (hw.insideFoldedHiding_iff _ hρ).mpr hi) hi)⟩
    refine ⟨fun ha => ?_, fun ha => ?_⟩
    · unfold HasType
      rw [hto₀]
      exact hn₀ (ha.imp_right (hw.insideFoldedNotHiding_iff _ hρ).mp)
    · unfold HasType
      rw [hto₀]
      exact hs₀ ha

/-- **The outer-view conjunct of FKS v2 across the lowering write** of `Env.FrozenKillStepsV1.lowerAt`:
    the lowered borrow has no current lifetime, the borrows below it are read unchanged, and
    the contents of those above it keep their BC view (`hanc`). -/
theorem Env.FrozenKillStepsV1.lowerAt_outerView {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hO : ∀ (π_b : Path) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω π_b (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧ ¬ Ω.VisiblePath π_b ∧
      Ω.OutsideCurFrame π_b ∧ α₀ ∉ Ω.hidden.toFinset ∧ α ∉ Ω.hidden.toFinset ∧
      (α ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
      HasType D Δ ((Env.hctx Γ Ω).killOpt (some α)) ∅ w τ_p)
    {π : Path} {root : Value}
    {ℓ : LoanId} {α₀ g : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hl : Ω.lookup π.pos = some root)
    (hm : Read root π.projs (.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c))
    (hpa : root.PinAlong π.projs)
    (hw : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) Ω')
    (hanc : ∀ (R S : PathElems) (ℓ' : LoanId) (a₀ : Lifetime) (a : Option Lifetime)
      (p₀ p : BC.Ty) (w₀ w : Value), π.projs = R ++ .deref :: S →
      Read root R (.mutBorrow ℓ' a₀ a p₀ p w₀) →
      Write w₀ S (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) w → w.toBC = w₀.toBC) :
    ∀ (π_b : Path) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead Ω' π_b (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧ ¬ Ω'.VisiblePath π_b ∧
      Ω'.OutsideCurFrame π_b ∧ α₀ ∉ Ω'.hidden.toFinset ∧ α ∉ Ω'.hidden.toFinset ∧
      (α ∉ Γ.frozen ∨ α₀ ∉ Γ.frozen) →
      HasType D Δ ((Env.hctx Γ Ω').killOpt (some α)) ∅ w τ_p := by
  have hr : EnvRead Ω π (.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c) := .base hl hm
  have hrnew : EnvRead Ω' π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := hw.read_written
  have hc : ∀ e, (Value.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c).childAt e =
      (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).childAt e := by
    intro e
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  have hvc : ∀ e, (Value.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c).visibleChildAt e =
      (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).visibleChildAt e := by
    intro e
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  have hout' : ∀ ρ : Path, (Ω'.OutsideCurFrame ρ ↔ Ω.OutsideCurFrame ρ) := by
    intro ρ
    obtain ⟨-, -, hΩ'⟩ := hw
    unfold Env.OutsideCurFrame
    rw [hΩ', Env.curFrame_bindings_length_update]
  have hπself : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S he
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
    simp at h'
  have hbelowVis : ∀ (e : PathElem) (S : PathElems),
      Ω.VisiblePath (π ++ (e :: S)) → Ω'.VisiblePath (π ++ (e :: S)) := by
    intro e S h
    obtain ⟨hπv, hv⟩ := (hr.visiblePath_append (e :: S)).mp h
    refine (hrnew.visiblePath_append (e :: S)).mpr ⟨(hw.visiblePath_iff π hπself).mpr hπv, ?_⟩
    obtain ⟨c, hce, hcv⟩ := Value.visibleAlong_cons.mp hv
    exact Value.visibleAlong_cons.mpr ⟨c, (hvc e) ▸ hce, hcv⟩
  have hhid : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
  have hE : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    id (EnvWrite.hctx_eq hw hr (by simp [Value.folds]))
  rw [hE, hhid]
  rintro π_b ℓ' a₀ a p₀ p w ⟨hx, hnv, hoc, ha₀, ha, haf⟩
  have hoc₀ := (hout' _).mp hoc
  rcases EnvWrite.keepPin_read_back hl hm hpa hw hc hx with
    ⟨_, he⟩ | hx₀ | ⟨e, S, y, hpos, hS, hy, hwy, _⟩
  · injection he with _ _ ha
    cases ha
  · by_cases hbelow : ∃ (e : PathElem) (S : PathElems), π_b = π ++ (e :: S)
    · obtain ⟨e, S, rfl⟩ := hbelow
      exact hO _ ℓ' a₀ a p₀ p w ⟨hx₀, fun h => hnv (hbelowVis e S h), hoc₀, ha₀, ha, haf⟩
    · simp only [not_exists] at hbelow
      exact hO _ ℓ' a₀ a p₀ p w
        ⟨hx₀, fun h => hnv ((hw.visiblePath_iff _ hbelow).mpr h), hoc₀, ha₀, ha, haf⟩
  · obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
    have hρ : ∀ (e' : PathElem) (S' : PathElems), π_b ≠ π ++ (e' :: S') := by
      intro e' S' he'
      have h := congrArg Path.projs he'
      simp only [Path.append_projs] at h
      rw [h] at hS
      have := congrArg List.length hS
      simp at this
    have hread₀ : Read root π_b.projs (.mutBorrow ℓ' a₀ (some a) p₀ p w₀) := by
      cases hy with
      | base hly hry =>
          rw [hpos, hl] at hly
          cases hly
          exact hry
    have hto₀ : w.toBC = w₀.toBC := hanc _ S ℓ' a₀ (some a) p₀ p w₀ w hS hread₀ hw₀
    have h₀ := hO _ ℓ' a₀ a p₀ p w₀
      ⟨hy, fun h => hnv ((hw.visiblePath_iff _ hρ).mpr h), hoc₀, ha₀, ha, haf⟩
    unfold HasType at h₀ ⊢
    rw [hto₀]
    exact h₀

/-! ### The lowering step -/

theorem Value.LowerAlong.child {v c : Value} {e : PathElem} {P : PathElems}
    (h : v.LowerAlong (e :: P)) (hc : v.childAt e = some c) : c.LowerAlong P := by
  unfold Value.LowerAlong at h
  split at h
  next heq => cases heq
  next heq =>
      injection heq with he hP
      subst he hP
      obtain ⟨u, hu, hl⟩ := h
      simp only [Value.childAt, hu, Option.some.injEq] at hc
      exact hc ▸ hl
  next heq =>
      injection heq with he hP
      subst he hP
      simp only [Value.childAt, Option.some.injEq] at hc
      exact hc ▸ h
  next heq =>
      injection heq with he hP
      subst he hP
      simp only [Value.childAt, Option.some.injEq] at hc
      exact hc ▸ h
  next heq =>
      injection heq with he hP
      subst he hP
      simp only [Value.childAt, Option.some.injEq] at hc
      exact hc ▸ h
  next heq =>
      injection heq with he hP
      subst he hP
      obtain ⟨u, hu, hl⟩ := h
      simp only [Value.childAt, hu, Option.some.injEq] at hc
      exact hc ▸ hl
  next heq =>
      injection heq with he hP
      subst he hP
      simp only [Value.childAt, Option.some.injEq] at hc
      exact hc ▸ h
  next => exact h.elim

/-- A `Value.LowerAlong` path continues below a node it reads. -/
theorem Value.LowerAlong.of_read {v w : Value} {A B : PathElems} (h : v.LowerAlong (A ++ B))
    (hr : Read v A w) : w.LowerAlong B := by
  induction A generalizing v with
  | nil =>
      obtain rfl : w = v := Read.det hr (.base rfl rfl)
      simpa using h
  | cons e A ih =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact ih (Value.LowerAlong.child h hc) hrc

/-- No mutable borrow is crossed by a `Value.LowerAlong` path. -/
theorem Value.LowerAlong.not_mutBorrow {v : Value} {A B : PathElems} {e : PathElem}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hl : v.LowerAlong (A ++ e :: B)) (hr : Read v A (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    False := by
  induction A generalizing v with
  | nil =>
      have he := Read.det hr (.base rfl rfl)
      subst he
      simp [Value.LowerAlong] at hl
  | cons a A ih =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact ih (Value.LowerAlong.child hl hc) hrc

/-- A prefix of a pin path is a pin path. -/
theorem Value.PinAlong.prefix {v : Value} {A B : PathElems} (h : v.PinAlong (A ++ B)) :
    v.PinAlong A := by
  induction A generalizing v with
  | nil => trivial
  | cons a A ih =>
      obtain ⟨c, hc, hp⟩ := Value.pinAlong_cons.mp h
      exact Value.pinAlong_cons.mpr ⟨c, hc, ih hp⟩

/-- **The lowering of a live borrow inside a folded field reads back** (`Value.OuterBackF`,
    `reports/bc3-w2-r21.md` Part 2): the lowered borrow is the only new dead borrow, with its form
    `hlive`; a dead borrow below it is unchanged; a dead borrow above it is above the fold at `Q`
    (`Value.LowerAlong` crosses no borrow current), so its content keeps its BC view. -/
theorem Value.OuterBackF.lowerLive {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx} {x : String}
    {root out : Value} {Q S : PathElems} {k : Nat} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {υs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {υ : Value} {ℓ : LoanId}
    {α₀ g : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hF : Read root Q (.adt T n false (some (αs, θ₀)) τs υs ηs ζ φ)) (hk : υs[k]? = some υ)
    (hrS : Read υ S (.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c)) (hlS : υ.LowerAlong S)
    (hw : Write root (Q ++ .field k :: S) (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) out)
    (hlive : BC.Subtype D Δ.toBC K ∅ v_c.toBC τ_p) :
    Value.OuterBackF D Δ K (.named x) root out := by
  have hm : Read root (Q ++ .field k :: S) (.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c) :=
    hF.append (.fieldAdt rfl hk rfl hrS)
  have hch : ∀ e, (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).childAt e =
      (Value.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c).childAt e := fun e => by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  have hfwd := fun {a₀ : Lifetime} {P : PathElems} =>
    Write.insideFoldedHidingIn_fwd_node (α₀ := a₀) (P := P) hw hm hch
      (fun _ _ _ _ _ _ _ _ he => by cases he)
  intro P ℓ' a₀ p₀ p w' hr _
  by_cases hS : ∀ T', P ≠ (Q ++ .field k :: S) ++ T'
  · have hvis : root.VisibleAlong P → out.VisibleAlong P := fun hv =>
      (Write.visibleAlong_iff hw P fun e S' he => hS (e :: S') he).mpr hv
    obtain ⟨r, hrd, hrel⟩ := hw.read_back_nonext hm hS hr
    rcases hrel with rfl | ⟨T', hPw, hwT, -⟩
    · exact .inr ⟨P, w', hrd, fun _ _ => hvis, fun ch => hfwd ch, id⟩
    · cases T' with
      | nil => exact absurd (by simpa using hPw.symm) (hS [])
      | cons e T'' =>
          obtain ⟨w, rfl, hwT', rfl⟩ := Write.cons_inv_mutBorrow hwT
          refine .inr ⟨P, w, hrd, fun _ _ => hvis, fun ch => hfwd ch, fun ht => ?_⟩
          unfold HasType at ht ⊢
          rcases List.append_eq_append_iff.mp hPw with ⟨c', hP, hrest⟩ | ⟨a', hQ, hrest⟩
          · cases c' with
            | nil =>
                simp only [List.append_nil] at hP
                subst hP
                cases Read.det hrd hF
            | cons c₀ c'' =>
                simp only [List.cons_append, List.cons.injEq] at hrest
                obtain ⟨rfl, rfl⟩ := hrest
                rw [hP] at hrd
                obtain ⟨m, hm₁, hm₂⟩ := hrd.split
                obtain rfl := Read.det hm₁ hF
                obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hm₂
                simp only [Value.childAt, hk, Option.some.injEq] at hce
                subst hce
                have h := Value.LowerAlong.of_read hlS hcs
                simp [Value.LowerAlong] at h
          · cases a' with
            | nil =>
                simp only [List.nil_append, List.cons.injEq] at hrest
                exact absurd hrest.1 (by simp)
            | cons a₁ a'' =>
                simp only [List.cons_append, List.cons.injEq] at hrest
                obtain ⟨rfl, rfl⟩ := hrest
                rw [hQ] at hF
                obtain ⟨m, hm₁, hm₂⟩ := hF.split
                obtain rfl := Read.det hm₁ hrd
                obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hm₂
                simp only [Value.childAt, Option.some.injEq] at hce
                subst hce
                obtain ⟨F₁, F₁', hrF₁, hwF₁, hw₁⟩ := Write.split hwT'
                obtain rfl := Read.det hrF₁ hcs
                obtain ⟨vs', rfl⟩ := Write.adt_fwd hwF₁ (by simp)
                rw [hw₁.toBC_congr hcs (by simp only [Value.toBC])]
                exact ht
  · push Not at hS
    obtain ⟨T', rfl⟩ := hS
    cases T' with
    | nil =>
        rw [List.append_nil] at hr
        cases Read.det hr hw.readback
        exact .inl hlive
    | cons e T'' =>
        obtain ⟨m, hm₁, hm₂⟩ := Read.split hr
        obtain rfl := Read.det hm₁ hw.readback
        obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hm₂
        refine .inr ⟨_, w', hm.append (Read.cons_iff.mpr ⟨c, (hch e).symm.trans hc, hcT⟩),
          fun _ _ hv => ?_, fun ch => hfwd ch, id⟩
        exact (Value.VisibleAlong.not_cross_folded (c := S ++ e :: T'')
          (by simpa using hv) hF).elim

/-- **Lowering a live borrow's current lifetime inside a folded value** (policy P before the pin
    of an exposed borrow, G1): at the pin path `π = Q ++ [field k] ++ S` of a named binding, the
    borrow `MB(ℓ, α₀, g, …)` sits in the field `k` of the folded value at `Q`, along a
    `Value.LowerAlong` path; `g` is hidden, distinct from the anchor, not an enclosing shared
    loan, and absent from the declared field types; the borrow's content is below its promise
    (live form). Rewriting the current lifetime to `∅` is a Reorg-Subtype keeping `sim_inv` and
    the BC view. -/
theorem Env.SimInvariant.lowerLive {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₁ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    {π : Path} {x : String} {root : Value} {Q S : PathElems} {k : Nat}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty}
    {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {υ : Value}
    {ℓ : LoanId} {α₀ g : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hπ : π.projs = Q ++ .field k :: S)
    (hF : Read root Q (.adt T n false (some (αs, θ₀)) τs υs ηs ζ φ))
    (hk : υs[k]? = some υ)
    (hrS : Read υ S (.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c)) (hlS : υ.LowerAlong S)
    (hpa : root.PinAlong π.projs)
    (hg : g ∈ Ω.hidden) (hζ : ζ ≠ some g)
    (hfree : ∀ p ∈ Ω.anchors, p.1 ≠ g ∧ p.2 ≠ g)
    (hupfree : ∀ c ∈ Ω.upConstraints, c.shorter ≠ g ∧ c.longer ≠ g)
    (hΑ : some g ∉ Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
    (hτf : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ τ ∈ T_d.fieldTypesExists n αs τs (ηs.map some), τ.ValidLifetimes Γ₁)
    (hg₁ : g ∉ Γ₁.live)
    (hlive : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC τ_p) :
    ∃ out, Write root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) out ∧
      Reorg D Δ Γ Ω Γ (Ω.update π.pos out) ∧
      Env.SimInvariant D Δ Γ [] (Ω.update π.pos out) ∧
      (Ω.update π.pos out).toBC = Ω.toBC ∧ (Ω.update π.pos out).hidden = Ω.hidden := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  set Γe := Env.hctx Γ Ω with hΓe
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hmem₀ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hrwf : root.WellFormed D Δ Γe ∅ := hwf.bindingsWf _ hmem₀
  have hrval : root.AllValidLifetimes Γe :=
    Value.AllValidLifetimes.hctx_iff.mpr <| Value.AllValidLifetimes.hctx_iff.mp <| hwf.allLive _ hmem₀
  have hrvalid : root.loanSet ⊆ Ω.loanSet := Env.loanSet_subset_of_mem_bindings hmem₀
  -- the borrow and the writes
  have hm : Read root π.projs (.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c) := by
    rw [hπ]
    exact hF.append (.fieldAdt rfl hk rfl hrS)
  obtain ⟨υ', hwS⟩ := read_write_exists hrS (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c)
  obtain ⟨out, hwfull⟩ := read_write_exists hm (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c)
  have hwF' : Write (.adt T n false (some (αs, θ₀)) τs υs ηs ζ φ) (.field k :: S)
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c)
      (.adt T n false (some (αs, θ₀)) τs (υs.set k υ') ηs ζ φ) :=
    .fieldAdt rfl hk rfl rfl hwS
  have hwQ : Write root Q (.adt T n false (some (αs, θ₀)) τs (υs.set k υ') ηs ζ φ) out := by
    have h := hwfull
    rw [hπ] at h
    obtain ⟨F₀, F₀', hrF₀, hwF₀, hwQ₀⟩ := Write.split h
    have := hrF₀.det hF
    subst this
    rw [Write.det hwF₀ hwF'] at hwQ₀
    exact hwQ₀
  have hto' : (Value.adt T n false (some (αs, θ₀)) τs (υs.set k υ') ηs ζ φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs υs ηs ζ φ).toBC := by
    simp only [Value.toBC]
  -- the lowering context
  have hgΓ : g ∉ Γ.live := hinv.hiddenWf.not_live g hg
  have hgΓe : g ∈ Γe.live := (Env.hctx_live_mem_iff Γ Ω g).mpr (.inr hg)
  have hu₀ : Γe.Unconstrained g := Env.hctx_unconstrained_of_anchorFree hgΓ hfree hupfree
  have hgk : g ∈ (Γe.killOpt ζ).live := hu₀.live_kill hgΓe hζ
  have huk : (Γe.killOpt ζ).Unconstrained g := hu₀.kill ζ
  have hlivek : BC.Subtype D Δ.toBC (Γe.killOpt ζ) ∅ v_c.toBC τ_p :=
    BC.Subtype.mono (BC.Ctx.Le.kill_self Γe ζ) hlive
  -- the node subtyping, its well-formedness and validity
  have hFwf := hrwf.read_at hF hD
  have hFvalid : (Value.adt T n false (some (αs, θ₀)) τs υs ηs ζ φ).loanSet ⊆ Ω.loanSet :=
    hF.loanSet_subset.trans hrvalid
  have hsubF := Subtype.lowerFolded hD hFwf hFvalid hk hrS hwS hlS hlivek hgk huk hΑ hτf hg₁
  have hmval : (Value.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c).AllValidLifetimes Γe :=
    hrval.read hm
  have hnval : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).AllValidLifetimes Γe := by
    obtain ⟨h1, -, h3, h4, h5⟩ := hmval
    exact ⟨h1, Or.inl rfl, h3, h4, h5⟩
  have hFval := hrval.read hF
  have hnv :
      (Value.adt T n false (some (αs, θ₀)) τs (υs.set k υ') ηs ζ φ).AllValidLifetimes Γe :=
    hFval.write hwF' hnval
  have hpaQ : root.PinAlong Q := Value.PinAlong.prefix (hπ ▸ hpa)
  have hwr : WriteRead root Q (.adt T n false (some (αs, θ₀)) τs υs ηs ζ φ) :=
    hpaQ.writeRead hF
  have hkept : (Value.adt T n false (some (αs, θ₀)) τs υs ηs ζ φ).ForgetKept D Δ Γe
      (Value.alphaAt Γe ∅ root Q) (.adt T n false (some (αs, θ₀)) τs (υs.set k υ') ηs ζ φ) := by
    have hwrm := hpa.writeRead hm
    rw [hπ] at hwrm
    obtain ⟨F₁, hF₁, hFS⟩ := WriteRead.split hwrm
    obtain rfl := Read.det hF₁.toRead hF
    refine hFS.forgetKept hwF' ?_ (Or.inl ⟨υ, hk, hlS.plainAlong⟩) (hFwf.weak hD)
      (fun η hη => Env.hiddenLive_of_lookup_hctx hl Γ η (hF.hidden_subset η hη))
    intro Γe' Αe inside hle _ _ _ hf
    cases hf with
    | mutBorrow hs _ hi =>
        injection hs with h1 h2 h3 h4 h5 h6
        subst h1 h2 h3 h4 h5 h6
        exact .mutBorrow rfl (BC.Subtype.mono hle hlive) hi.change_alpha_inside
    | _ => simp_all only [reduceCtorEq]
  have hrsub : Subtype D Δ Γe ∅ Ω.loanSet root out :=
    hwr.subtype_write hD hnv hwQ hrwf hrvalid hsubF hkept
      (fun _ _ => by rw [hto']; exact .reflOld rfl) hrval
      (Env.hiddenLive_of_lookup_hctx hl Γ)
  have hread : EnvRead Ω ⟨π.pos, []⟩ root := .base hl (.base rfl rfl)
  obtain ⟨hmb, hsb⟩ := hrsub.linked (hwf.mutBorrowLinked_hctx_of_envRead hread)
    (hwf.sharedBorrowLinked_hctx_of_envRead hread)
  have hrto : out.toBC = root.toBC := hwQ.toBC_congr hF hto'
  have hinit : out.initLfts ⊆ root.initLfts := fun a ha => by
    rcases Finset.mem_union.mp (hwQ.initLfts_subset_new ha) with h | h
    · exact h
    · simp [Value.initLfts] at h
  have hwfOut : out.WellFormed D Δ Γe ∅ :=
    Value.WellFormed.write_pinAlong_at hwQ hto'
      (fun h => Value.WellFormed.lowerFolded hD h hk hrS hwS hlS hlivek hgk huk hΑ hτf hg₁)
      hrwf hF hpaQ
  -- the kill-steps of the lowered environment
  have hew : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) (Ω.update π.pos out) :=
    .base hl hwfull rfl
  have hhid : (Ω.update π.pos out).hidden = Ω.hidden :=
    EnvWrite.hidden_eq hew (.base hl hm) (by simp only [Value.hidden])
  have hanc : ∀ (R S' : PathElems) (ℓ' : LoanId) (a₀ : Lifetime) (a : Option Lifetime)
      (p₀ p : BC.Ty) (w₀ w : Value), π.projs = R ++ .deref :: S' →
      Read root R (.mutBorrow ℓ' a₀ a p₀ p w₀) →
      Write w₀ S' (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) w → w.toBC = w₀.toBC := by
    intro R S' ℓ' a₀ a p₀ p w₀ w hRS hrR hw₀
    rw [hπ] at hRS
    rcases List.append_eq_append_iff.mp hRS with ⟨a', hRa, hrest⟩ | ⟨c', hQc, hc'⟩
    · cases a' with
      | nil => simp at hrest
      | cons a₁ a'' =>
          simp only [List.cons_append, List.cons.injEq] at hrest
          obtain ⟨rfl, rfl⟩ := hrest
          exfalso
          rw [hRa] at hrR
          obtain ⟨m, hm₁, hm₂⟩ := hrR.split
          have := hm₁.det hF
          subst this
          obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hm₂
          simp only [Value.childAt, hk, Option.some.injEq] at hce
          subst hce
          exact Value.LowerAlong.not_mutBorrow hlS hcs
    · cases c' with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at hc'
          exact absurd hc'.1 (by simp)
      | cons c₀ c'' =>
          simp only [List.cons_append, List.cons.injEq] at hc'
          obtain ⟨rfl, rfl⟩ := hc'
          rw [hQc] at hF
          obtain ⟨m, hm₁, hm₂⟩ := hF.split
          have := hm₁.det hrR
          subst this
          obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hm₂
          simp only [Value.childAt, Option.some.injEq] at hce
          subst hce
          obtain ⟨F₁, F₁', hrF₁, hwF₁, hw₁⟩ := Write.split (π₀ := c'') hw₀
          have := hrF₁.det hcs
          subst this
          rw [Write.det hwF₁ hwF'] at hw₁
          exact hw₁.toBC_congr hcs hto'
  have hfks : Env.FrozenKillStepsV1 D Δ Γ (Ω.update π.pos out) :=
    Env.FrozenKillStepsV1.lowerAt hinv.frozenKillSteps.1 hl hm hpa hew hlive hanc
  -- the outer class of the updated binding: FKS v1 and the outer-view conjunct of FKS v2
  have houtcls : RetargetedBindings.OuterClassKillStepsOn D Δ Γ Ω (Ω.update π.pos out)
      {π.pos} := by
    have hv2 : Env.FrozenKillStepsV2 D Δ Γ Ω := by
      have h := hinv.frozenKillSteps2.real
      simpa only [Env.consAnonList_nil] using h.1
    have hov := Env.FrozenKillStepsV1.lowerAt_outerView hv2.2 hl hm hpa hew hanc
    intro π' ℓ' a₀ a p₀ p w' _ hout hr hnv ha₀ _
    refine ⟨fun hfr hex => hfks π' ℓ' a₀ a p₀ p w'
      ⟨hr, hnv, .inr ⟨hout, fun hm' => (Finset.mem_union.mp hm').elim hfr ha₀⟩, hex⟩,
      fun b hb hbn hbf => ?_⟩
    subst hb
    exact hov π' ℓ' a₀ b p₀ p w' ⟨hr, hnv, hout, ha₀, hbn, hbf⟩
  -- `outer_revealed_covered`: the lowered borrow sits in a field of the folded value at `Q`, at
  -- a path BC does not see; a cover above it keeps its forgettability (`BC.Forgettable.lowerCur`)
  have hFwrite : ∀ (R c' : PathElems) (x x' : Value), Q = R ++ c' → Read root R x →
      Write x (c' ++ .field k :: S) (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) x' →
      x'.toBC = x.toBC := by
    intro R c' x x' hQ hx hwx
    rw [hQ] at hF
    obtain ⟨x₀, hx₀, hx₀F⟩ := hF.split
    obtain rfl : x₀ = x := Read.det hx₀ hx
    obtain ⟨F₁, F₁', hF₁, hwF₁, hwc'⟩ := Write.split hwx
    obtain rfl : F₁ = _ := Read.det hF₁ hx₀F
    rw [Write.det hwF₁ hwF'] at hwc'
    exact hwc'.toBC_congr hx₀F hto'
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update π.pos out) := by
    have h₀ : Env.OuterRevealedCovered D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.outerRevealedCovered
    refine h₀.swap_of_hctx hl hm hwfull (.inl ?_) (fun e => by cases e <;> rfl)
      (fun e _ => by cases e <;> rfl) (by simp [Value.hardInitLfts]) ?_ (fun a => by rw [hhid])
      (id (EnvWrite.hctx_eq hew (.base hl hm) (by simp [Value.folds])))
    · intro hv
      rw [hπ] at hv
      have h' := Value.visibleAlong_append_read hv hF
      simp [Value.VisibleAlong] at h'
    · intro R T x x' Α inside hRT hx hwx hf
      rw [hπ] at hRT
      rcases List.append_eq_append_iff.mp hRT with ⟨a', hRa, hrest⟩ | ⟨c', hQc, hT⟩
      · cases a' with
        | nil =>
            simp only [List.nil_append] at hrest
            subst hrest
            rw [hFwrite R [] x x' (by simpa using hRa.symm) hx (by simpa using hwx)]
            exact hf
        | cons a₁ a'' =>
            simp only [List.cons_append, List.cons.injEq] at hrest
            obtain ⟨rfl, rfl⟩ := hrest
            rw [hRa] at hx
            obtain ⟨F₂, hF₂, hF₂x⟩ := hx.split
            obtain rfl : F₂ = _ := Read.det hF₂ hF
            obtain ⟨c, hc, hcx⟩ := Read.cons_iff.mp hF₂x
            simp only [Value.childAt, hk, Option.some.injEq] at hc
            subst hc
            obtain ⟨x₁, hx₁, hx₁T⟩ := hrS.split
            obtain rfl : x₁ = x := Read.det hx₁ hcx
            have hlow := Write.toBC_lowerCur
              (L := fun p c => BC.Subtype D Δ.toBC Γe ∅ c p) hx₁T hwx
              (Value.LowerAlong.of_read hlS hx₁) hlive
            have hxw : x₁.toBC.WellFormed D Δ.toBC :=
              ((hrwf.read_at hx hD).weak hD).toBCWF
            exact BC.Forgettable.lowerCur hD hlow hxw (BC.Ctx.Le.refl _) hf
      · subst hT
        rw [hFwrite R c' x x' hQc hx hwx]
        exact hf
  -- `outer_prot_forms`: the lowered borrow's form is `hlive`, the others read back
  have hdo : Env.OuterProtForms D Δ Γ (Ω.update π.pos out) := by
    have hdo₀ : Env.OuterProtForms D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hinv.outerProtForms
    have hwP : Write root (Q ++ .field k :: S) (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) out := by
      rw [← hπ]
      exact hwfull
    exact hdo₀.update_of_backFH hget hhid
      (hew.anchors_mem_iff (.base hl hm) (by simp [Value.anchorList, Value.folds]))
      (Value.OuterBackF.lowerLive hF hk hrS hlS hwP hlive)
  /- round m203A (plan K4): the stored landing clauses across the lowering (a same-shape write at
     a borrow whose view becomes `∅`): `Env.LoansLandedOuter.update_same_m98I` and its promise twin
     `Env.PromiseLandedOuter.update_same_m203A`; no row `Env.SimKitOpen.subtypeRetarget` -/
  have hAnc : ∀ p, p ∈ (Ω.update π.pos out).anchors ↔ p ∈ Ω.anchors :=
    hew.anchors_mem_iff (.base hl hm) (by simp [Value.anchorList, Value.folds])
  have hnl : ∀ a, (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).HardLoanAt [] a →
      (Value.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c).HardLoanAt [] a := fun _ hl' =>
    absurd hl' (Value.not_hardLoanAt_tuD
      (Value.not_loanAt_tuD (fun _ _ _ _ _ _ he => by cases he)
        (fun _ _ _ _ _ he => by cases he)) (by exact fun h => h) _)
  have hlpo : Env.LoansLandedOuter D Γ (Env.consAnonList [] (Ω.update π.pos out)) ∧
      Env.PromiseLandedOuter D Γ (Env.consAnonList [] (Ω.update π.pos out)) := by
    refine ⟨?_, ?_⟩
    · simpa [Env.consAnonList] using Env.LoansLandedOuter.update_same_m98I
        (by simpa [Env.consAnonList] using hinv.loansLandedOuter) hget hwfull hm
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD hnl
        (fun _ h => by simp [Value.SoftNode] at h) (fun a => by rw [hhid]) hAnc
    · simpa [Env.consAnonList] using Env.PromiseLandedOuter.update_same_m203A
        (by simpa [Env.consAnonList] using hinv.promiseLandedOuter) hget hwfull hm
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        Value.walkHeadEq_mutBorrow_tuD Value.anchorHeadEq_mutBorrow_tuD
        (fun _ _ _ _ _ _ he => by
          cases he
          exact ⟨some g, rfl, .inr rfl⟩) hnl
        (fun _ h => by simp [Value.SoftNode] at h) (fun a => by rw [hhid]) hAnc
  /- round m223A: the kill-step kit (no row `Env.SimKitOpen.subtypeRetargetKS`): every borrow of
     the binding but the lowered one is kept — off the written path from itself, below it by the
     same-shape write (`Value.SameShape.mutBorrowView`), above it with the same BC content
     (`hanc`); the lowered one has no view (`Env.PassRowsKS_m193C` vacuous) -/
  have hbq : ∀ {q : Path}, q.pos = π.pos → ∃ b v v', Ω.bindings[q.pos]? = some (b, v) ∧
      (Ω.update π.pos out).bindings[q.pos]? = some (b, v') := fun hq =>
    ⟨.named x, root, out, by rw [hq]; exact hget, by
      rw [hq, Env.bindings_update Ω π.pos out hget]
      exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1⟩
  have hkept : ∀ (π' : Path) (ℓ' : LoanId) (β₀ : Lifetime) (β : Option Lifetime)
      (σ₀ σ : BC.Ty) (w' : Value), π'.pos = π.pos → ¬ π'.projs = π.projs →
      (Ω.update π.pos out).OutsideCurFrame π' →
      EnvRead (Ω.update π.pos out) π' (.mutBorrow ℓ' β₀ β σ₀ σ w') →
      ¬ (Ω.update π.pos out).VisiblePath π' →
      Env.KeptFrom Ω (Ω.update π.pos out) π' ⟨ℓ', β₀, β, σ₀, σ, w'.toBC⟩ := by
    intro π' ℓ' β₀ β σ₀ σ w' hpi hC _ hr hnv
    rcases EnvWrite.read_cases hew hr with ⟨hd, hq₀⟩ | ⟨S', hqe, -⟩ |
        ⟨S', hpe, hS'ne, old, hold, hwo⟩
    · exact hew.keptFrom_off (fun e T h => hd.1 (by subst h; exact ⟨rfl, List.prefix_append _ _⟩))
        (hbq hpi) hq₀ hnv
    · subst hqe
      cases S' with
      | nil => exact absurd (List.append_nil _) hC
      | cons e S'' =>
          refine hew.keptFrom_belowSameShape (.base hl hm)
            (Value.SameShape.mutBorrowView ℓ α₀ (some g) none τ_p_0 τ_p v_c) (hbq rfl) hr ?_
          rintro ⟨y, u, hu, hvu⟩
          change Ω.bindings[π.pos]? = _ at hu
          rw [hget] at hu
          cases hu
          change root.VisibleAlong (π.projs ++ e :: S'') at hvu
          rw [hπ] at hvu
          exact Value.VisibleAlong.not_cross_folded (c := S ++ e :: S'') (by simpa using hvu) hF
    · cases S' with
      | nil => exact absurd rfl hS'ne
      | cons e S'' =>
          obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwo
          have hq : ∀ (e' : PathElem) (T : PathElems), π' ≠ π ++ (e' :: T) := fun e' T h => by
            have hl' := congrArg (fun p : Path => p.projs.length) hpe
            rw [h] at hl'
            change (π.projs).length = (π.projs ++ e' :: T ++ .deref :: S'').length at hl'
            simp at hl'
          have hr0 : Read root π'.projs (.mutBorrow ℓ' β₀ β σ₀ σ w₀) := by
            cases hold with
            | base hl' hrd =>
                rw [hpi, hl] at hl'
                cases hl'
                exact hrd
          have hwBC := hanc π'.projs S'' ℓ' β₀ β σ₀ σ w₀ w'
            (congrArg Path.projs hpe) hr0 hw₀
          exact Env.KeptFrom.of_env rfl (hbq hpi) hold
            (fun h => hnv ((hew.visiblePath_iff π' hq).mpr h)) hwBC.symm
            (fun _ h => (hew.insideFoldedHiding_iff π' hq).mpr h)
            (fun h => .inr ((hew.insideFoldedNotHiding_iff π' hq).mp h))
  have hks : RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings (Ω.update π.pos out).bindings →
      Env.SimKitKS D Δ Γ [] (Ω.update π.pos out) := fun hb =>
    Env.SimKitKS.of_keptOne_m197A hinv hb.anchors_eq hhid hb.hctx_eq
      (Env.curFrame_bindings_length_update Ω π.pos out) (i := π.pos)
      (fun j hj => by
        rw [Env.bindings_update Ω π.pos out hget]
        exact List.getElem?_set_ne fun h => hj h.symm)
      (fun P => P = π.projs) hkept
      (fun π' ℓ' β₀ a σ₀ σ w' hpi hC _ hr _ => by
        have he : π' = π := by
          cases π'
          simp only at hpi hC
          subst hpi hC
          rfl
        rw [he] at hr
        have h := EnvRead.det hr hew.read_written
        simp at h)
  have hvk : root.ViewKept (Env.hctx Γ Ω) out := by
    have hinOpenS : ∀ {v₁ v₂ : Value} {S₀ : PathElems},
        Write v₁ S₀ (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) v₂ →
        Read v₁ S₀ (.mutBorrow ℓ α₀ (some g) τ_p_0 τ_p v_c) →
        v₁.LowerAlong S₀ → ∀ a P', v₁.InOpenBC a P' → v₂.InOpenBC a P' := by
      intro v₁ v₂ S₀ hw₀
      generalize hnew : Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c = nv at hw₀
      induction hw₀ with
      | base hp hout =>
          intro hr₀ _ a P' ho
          subst hp hout hnew
          cases Read.det hr₀ (.base rfl rfl)
          cases P' with
          | nil => trivial
          | cons e R =>
              cases e with
              | deref => exact ho
              | var | loan | cycle | bot | field | ifThenElse => exact ho
      | var hv hp => intro _ hl; subst hv hp; simp [Value.LowerAlong] at hl
      | derefMutBorrow hv hp => intro _ hl; subst hv hp; simp [Value.LowerAlong] at hl
      | cyclicMutBorrow hv hp => intro _ hl; subst hv hp; simp [Value.LowerAlong] at hl
      | pinnedMutBorrow hv hp => intro _ hl; subst hv hp; simp [Value.LowerAlong] at hl
      | virtualMutLoan hv hp => intro _ hl; subst hv hp; simp [Value.LowerAlong] at hl
      | bot hv hp => intro _ hl; subst hv hp; simp [Value.LowerAlong] at hl
      | deadMutBorrow hv hp => intro _ hl; subst hv hp; simp [Value.LowerAlong] at hl
      | deadShrBorrow hv hp => intro _ hl; subst hv hp; simp [Value.LowerAlong] at hl
      | activatedResBorrow hv hp => intro _ hl; subst hv hp; simp [Value.LowerAlong] at hl
      | resLoan hv hp => intro _ hl; subst hv hp; simp [Value.LowerAlong] at hl
      | activatedResLoan hv hp => intro _ hl; subst hv hp; simp [Value.LowerAlong] at hl
      | cyclicResLoan hv hp => intro _ hl; subst hv hp; simp [Value.LowerAlong] at hl
      | fieldVariants hv _ hp => intro _ hl; subst hv hp; simp [Value.LowerAlong] at hl
      | derefBox hv hp hout _ ih =>
          intro hr₀ hl a P' ho
          subst hv hp hout
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr₀
          simp only [Value.childAt, Option.some.injEq] at hc; subst hc
          cases P' with
          | nil => trivial
          | cons e R =>
              cases e with
              | deref => exact ih hnew hrc hl a R ho
              | var | loan | cycle | bot | field | ifThenElse => exact ho
      | fakeMutLoan hv hp hout _ ih =>
          intro hr₀ hl a P' ho
          subst hv hp hout
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr₀
          simp only [Value.childAt, Option.some.injEq] at hc; subst hc
          cases P' with
          | nil => trivial
          | cons e R =>
              cases e with
              | loan => exact ih hnew hrc hl a R ho
              | var | deref | cycle | bot | field | ifThenElse => exact ho
      | shrLoan hv hp hout _ ih =>
          intro hr₀ hl a P' ho
          subst hv hp hout
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr₀
          simp only [Value.childAt, Option.some.injEq] at hc; subst hc
          cases P' with
          | nil => trivial
          | cons e R =>
              cases e with
              | loan => exact ih hnew hrc hl a R ho
              | var | deref | cycle | bot | field | ifThenElse => exact ho
      | ifThenElse hv hp hout _ ih =>
          intro hr₀ hl a P' ho
          subst hv hp hout
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr₀
          simp only [Value.childAt, Option.some.injEq] at hc; subst hc
          cases P' with
          | nil => trivial
          | cons e R =>
              cases e with
              | ifThenElse => exact ih hnew hrc hl a R ho
              | var | deref | loan | cycle | bot | field => exact ho
      | @fieldTuple v₀ v_n out₀ v_i v_i' vs f projs Pi hv hget hp hout _ ih =>
          intro hr₀ hl a P' ho
          subst hv hp hout
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr₀
          simp only [Value.childAt, hget, Option.some.injEq] at hc; subst hc
          obtain ⟨u, hu, hlu⟩ := hl
          rw [hget, Option.some.injEq] at hu; subst hu
          cases P' with
          | nil => trivial
          | cons e R =>
              cases e with
              | field j =>
                  simp only [Value.InOpenBC] at ho ⊢
                  by_cases hfj : f = j
                  · subst hfj
                    have hlt : f < vs.length := (List.getElem?_eq_some_iff.mp hget).1
                    rw [hget] at ho
                    rw [List.getElem?_set_self hlt]
                    exact ih hnew hrc hlu a R ho
                  · rwa [List.getElem?_set_ne hfj]
              | var | deref | loan | cycle | bot | ifThenElse => exact ho
      | @fieldAdt v₀ v_n out₀ υ_f υ'' T' n' cons αs? τs' vs ηs' ζ' φ' f projs Pi hv hget hp hout _ ih =>
          intro hr₀ hl a P' ho
          subst hv hp hout
          cases cons with
          | false => simp [Value.LowerAlong] at hl
          | true =>
              obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr₀
              simp only [Value.childAt, hget, Option.some.injEq] at hc; subst hc
              obtain ⟨u, hu, hlu⟩ := hl
              rw [hget, Option.some.injEq] at hu; subst hu
              cases P' with
              | nil => trivial
              | cons e R =>
                  cases e with
                  | field j =>
                      simp only [Value.InOpenBC] at ho ⊢
                      by_cases hfj : f = j
                      · subst hfj
                        have hlt : f < vs.length := (List.getElem?_eq_some_iff.mp hget).1
                        rw [hget] at ho
                        rw [List.getElem?_set_self hlt]
                        exact ih hnew hrc hlu a R ho
                      · rwa [List.getElem?_set_ne hfj]
                  | var | deref | loan | cycle | bot | ifThenElse => exact ho
    have hinOpenF : ∀ a P',
        (Value.adt T n false (some (αs, θ₀)) τs υs ηs ζ φ).InOpenBC a P' →
        (Value.adt T n false (some (αs, θ₀)) τs (υs.set k υ') ηs ζ φ).InOpenBC a P' := by
      intro a P' ho
      cases P' with
      | nil => trivial
      | cons e R =>
          cases e with
          | field j =>
              cases ηs with
              | cons => simp [Value.InOpenBC] at ho
              | nil =>
                  cases ζ with
                  | some => simp [Value.InOpenBC] at ho
                  | none =>
                      simp only [Value.InOpenBC] at ho ⊢
                      refine ⟨by rw [hto']; exact ho.1, ?_⟩
                      by_cases hkj : k = j
                      · subst hkj
                        have hlt : k < υs.length := (List.getElem?_eq_some_iff.mp hk).1
                        rw [hk] at ho
                        rw [List.getElem?_set_self hlt]
                        exact hinOpenS hwS hrS hlS a R ho.2
                      · rw [List.getElem?_set_ne hkj]
                        exact ho.2
          | var | deref | loan | cycle | bot | ifThenElse =>
              cases ηs with
              | cons => simp [Value.InOpenBC] at ho
              | nil =>
                  cases ζ with
                  | some => simp [Value.InOpenBC] at ho
                  | none => simp [Value.InOpenBC] at ho
    have hinOpenQ : ∀ {v₁ v₂ oldF newF : Value} {Q₀ : PathElems},
        Write v₁ Q₀ newF v₂ → Read v₁ Q₀ oldF → newF.toBC = oldF.toBC →
        (∀ a P', oldF.InOpenBC a P' → newF.InOpenBC a P') →
        ∀ a P', v₁.InOpenBC a P' → v₂.InOpenBC a P' := by
      intro v₁ v₂ oldF newF Q₀ hw₀
      induction hw₀ with
      | base hp hout =>
          intro hr₀ _ hop₀ a P' ho
          subst hp hout
          cases Read.det hr₀ (.base rfl rfl)
          exact hop₀ a P' ho
      | var hv hp hout _ _ | pinnedMutBorrow hv hp hout _ _ | cyclicMutBorrow hv hp hout _ _
      | bot hv hp hout _ _ | deadMutBorrow hv hp hout _ _ | deadShrBorrow hv hp hout _ _
      | virtualMutLoan hv hp hout _ _ | cyclicResLoan hv hp hout _ _ =>
          intro _ _ _ a P' ho; subst hv hp hout
          cases P' with
          | nil => trivial
          | cons e R => simp [Value.InOpenBC] at ho
      | derefBox hv hp hout _ ih =>
          intro hr₀ hto₀ hop₀ a P' ho; subst hv hp hout
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr₀
          simp only [Value.childAt, Option.some.injEq] at hc; subst hc
          cases P' with
          | nil => trivial
          | cons e R =>
              cases e with
              | deref => exact ih hrc hto₀ hop₀ a R ho
              | var | loan | cycle | bot | field | ifThenElse => exact ho
      | derefMutBorrow hv hp hout _ ih =>
          intro hr₀ hto₀ hop₀ a P' ho; subst hv hp hout
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr₀
          simp only [Value.childAt, Option.some.injEq] at hc; subst hc
          cases P' with
          | nil => trivial
          | cons e R =>
              cases e with
              | deref => exact ih hrc hto₀ hop₀ a R ho
              | var | loan | cycle | bot | field | ifThenElse => exact ho
      | fakeMutLoan hv hp hout _ ih =>
          intro hr₀ hto₀ hop₀ a P' ho; subst hv hp hout
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr₀
          simp only [Value.childAt, Option.some.injEq] at hc; subst hc
          cases P' with
          | nil => trivial
          | cons e R =>
              cases e with
              | loan => exact ih hrc hto₀ hop₀ a R ho
              | var | deref | cycle | bot | field | ifThenElse => exact ho
      | shrLoan hv hp hout _ ih =>
          intro hr₀ hto₀ hop₀ a P' ho; subst hv hp hout
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr₀
          simp only [Value.childAt, Option.some.injEq] at hc; subst hc
          cases P' with
          | nil => trivial
          | cons e R =>
              cases e with
              | loan => exact ih hrc hto₀ hop₀ a R ho
              | var | deref | cycle | bot | field | ifThenElse => exact ho
      | ifThenElse hv hp hout _ ih =>
          intro hr₀ hto₀ hop₀ a P' ho; subst hv hp hout
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr₀
          simp only [Value.childAt, Option.some.injEq] at hc; subst hc
          cases P' with
          | nil => trivial
          | cons e R =>
              cases e with
              | ifThenElse => exact ih hrc hto₀ hop₀ a R ho
              | var | deref | loan | cycle | bot | field => exact ho
      | @resLoan v₀ v_n out₀ v_c₁ v'_c₁ res vis ℓ' α₀' β₀' α' β' τ_p' τ_f' τs' projs Pi hv hp hout _ ih =>
          intro hr₀ hto₀ hop₀ a P' ho; subst hv hp hout
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr₀
          simp only [Value.childAt, Option.some.injEq] at hc; subst hc
          cases res with
          | false =>
              cases P' with
              | nil => trivial
              | cons e R => simp [Value.InOpenBC] at ho
          | true =>
              cases P' with
              | nil => trivial
              | cons e R =>
                  cases e with
                  | loan => exact ih hrc hto₀ hop₀ a R ho
                  | var | deref | cycle | bot | field | ifThenElse => exact ho
      | activatedResBorrow hv hp hout hw' ih =>
          intro hr₀ hto₀ hop₀ a P' ho; subst hv hp hout
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr₀
          simp only [Value.childAt, Option.some.injEq] at hc; subst hc
          cases P' with
          | nil => trivial
          | cons e R =>
              cases e with
              | loan =>
                  simp only [Value.InOpenBC] at ho ⊢
                  exact ⟨by simpa only [Value.toBC, hw'.toBC_congr hrc hto₀] using ho.1,
                    ih hrc hto₀ hop₀ a R ho.2⟩
              | var | deref | cycle | bot | field | ifThenElse => exact ho
      | activatedResLoan hv hp hout hw' ih =>
          intro hr₀ hto₀ hop₀ a P' ho; subst hv hp hout
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr₀
          simp only [Value.childAt, Option.some.injEq] at hc; subst hc
          cases P' with
          | nil => trivial
          | cons e R =>
              cases e with
              | loan =>
                  simp only [Value.InOpenBC] at ho ⊢
                  exact ⟨by simpa only [Value.toBC, hw'.toBC_congr hrc hto₀] using ho.1,
                    ih hrc hto₀ hop₀ a R ho.2⟩
              | var | deref | cycle | bot | field | ifThenElse => exact ho
      | @fieldTuple v₀ v_n out₀ v_i v_i' vs f projs Pi hv hget hp hout _ ih =>
          intro hr₀ hto₀ hop₀ a P' ho; subst hv hp hout
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr₀
          simp only [Value.childAt, hget, Option.some.injEq] at hc; subst hc
          cases P' with
          | nil => trivial
          | cons e R =>
              cases e with
              | field j =>
                  simp only [Value.InOpenBC] at ho ⊢
                  by_cases hfj : f = j
                  · subst hfj
                    have hlt : f < vs.length := (List.getElem?_eq_some_iff.mp hget).1
                    rw [hget] at ho
                    rw [List.getElem?_set_self hlt]
                    exact ih hrc hto₀ hop₀ a R ho
                  · rwa [List.getElem?_set_ne hfj]
              | var | deref | loan | cycle | bot | ifThenElse => exact ho
      | @fieldVariants v₀ v_n out₀ υ_f υ'' T' n' τs' vs V f projs Pi hv hget hp hout _ ih =>
          intro hr₀ hto₀ hop₀ a P' ho; subst hv hp hout
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr₀
          simp only [Value.childAt, hget, Option.some.injEq] at hc; subst hc
          cases P' with
          | nil => trivial
          | cons e R =>
              cases e with
              | field j =>
                  simp only [Value.InOpenBC] at ho ⊢
                  split at ho
                  next hltV =>
                      rw [if_pos hltV]
                      by_cases hfj : f = j
                      · subst hfj
                        have hlt : f < vs.length := (List.getElem?_eq_some_iff.mp hget).1
                        rw [hget] at ho
                        rw [List.getElem?_set_self hlt]
                        exact ih hrc hto₀ hop₀ a R ho
                      · rwa [List.getElem?_set_ne hfj]
                  next => exact ho.elim
              | var | deref | loan | cycle | bot | ifThenElse => exact ho
      | @fieldAdt v₀ v_n out₀ υ_f υ'' T' n' cons αs? τs' vs ηs' ζ' φ' f projs Pi hv hget hp hout hw' ih =>
          intro hr₀ hto₀ hop₀ a P' ho; subst hv hp hout
          obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr₀
          simp only [Value.childAt, hget, Option.some.injEq] at hc; subst hc
          cases cons with
          | true =>
              cases P' with
              | nil => trivial
              | cons e R =>
                  cases e with
                  | field j =>
                      simp only [Value.InOpenBC] at ho ⊢
                      by_cases hfj : f = j
                      · subst hfj
                        have hlt : f < vs.length := (List.getElem?_eq_some_iff.mp hget).1
                        rw [hget] at ho
                        rw [List.getElem?_set_self hlt]
                        exact ih hrc hto₀ hop₀ a R ho
                      · rwa [List.getElem?_set_ne hfj]
                  | var | deref | loan | cycle | bot | ifThenElse => exact ho
          | false =>
              cases ηs' with
              | cons =>
                  cases P' with
                  | nil => trivial
                  | cons e R => simp [Value.InOpenBC] at ho
              | nil =>
                  cases ζ' with
                  | some =>
                      cases P' with
                      | nil => trivial
                      | cons e R => simp [Value.InOpenBC] at ho
                  | none =>
                      cases P' with
                      | nil => trivial
                      | cons e R =>
                          cases e with
                          | field j =>
                              simp only [Value.InOpenBC] at ho ⊢
                              have htoAdt : (Value.adt T' n' false αs? τs' (vs.set f υ'') [] none φ').toBC =
                                  (Value.adt T' n' false αs? τs' vs [] none φ').toBC :=
                                Write.toBC_congr (.fieldAdt rfl hget rfl rfl hw') hr₀ hto₀
                              refine ⟨by rw [htoAdt]; exact ho.1, ?_⟩
                              by_cases hfj : f = j
                              · subst hfj
                                have hlt : f < vs.length := (List.getElem?_eq_some_iff.mp hget).1
                                rw [hget] at ho
                                rw [List.getElem?_set_self hlt]
                                exact ih hrc hto₀ hop₀ a R ho.2
                              · rw [List.getElem?_set_ne hfj]
                                exact ho.2
                          | var | deref | loan | cycle | bot | ifThenElse => exact ho
    intro _ P' ℓ' α₀' a τ₀' τ' w' hr'
    have hwr := Write.reverse_tuD hwfull hm
    obtain ⟨m', hrm', hk'⟩ := Write.read_same_tuD hwr hwfull.readback Value.walkHeadEq_mutBorrow_tuD.1 hr'
    have hm₀ : ∃ w₀, Read root P' (.mutBorrow ℓ' α₀' (some a) τ₀' τ' w₀) ∧ w₀.toBC = w'.toBC := by
      rcases hk' with ⟨-, hmx, -⟩ | hmm | ⟨Z, hZeq, hneZ, hwZ⟩
      · cases hmx
      · rw [hmm] at hrm'; exact ⟨w', hrm', rfl⟩
      · obtain ⟨eZ, ZS, rfl⟩ := List.exists_cons_of_ne_nil hneZ
        cases hwZ with
        | derefMutBorrow hv heZ hu' hwInner =>
            cases hv
            cases heZ
            subst hu'
            have hrw' : Read w' ZS (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := by
              have h1 := Read.down_m18 hr' (hZeq ▸ hwfull.readback)
              obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp h1
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc; exact hcr
            have hwInner' : Write _ ZS (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) w' :=
              Write.reverse_tuD hwInner hrw'
            exact ⟨_, hrm', (hanc P' ZS ℓ' α₀' (some a) τ₀' τ' _ w' hZeq hrm' hwInner').symm⟩
        | base h₁ => cases h₁
        | var hv | derefBox hv | cyclicMutBorrow hv | pinnedMutBorrow hv | virtualMutLoan hv
        | fakeMutLoan hv | bot hv | deadMutBorrow hv | deadShrBorrow hv | shrLoan hv
        | activatedResBorrow hv | resLoan hv | activatedResLoan hv | cyclicResLoan hv
        | fieldTuple hv | fieldAdt hv | fieldVariants hv | ifThenElse hv => cases hv
    obtain ⟨w₀, hrm₀, hto₀⟩ := hm₀
    have hhead : ∀ {u u' : Value} {Q₁ : PathElems},
        Read root Q₁ u → Read out Q₁ u' →
        (u.IsForgetBlocker → u'.IsForgetBlocker) ∧
        (∀ r, u.resLoanFlag = some (r, false) → u'.resLoanFlag = some (r, false)) := by
      intro u u' Q₁ hru hru'
      obtain ⟨u'', hru'', hku⟩ := Write.read_same_tuD hwfull hm Value.walkHeadEq_mutBorrow_tuD.1 hru
      obtain rfl := Read.det hru'' hru'
      rcases hku with ⟨-, rfl, rfl⟩ | rfl | ⟨Z, _, hneZ, hwZ⟩
      · exact ⟨id, fun _ h => h⟩
      · exact ⟨id, fun _ h => h⟩
      · cases hwZ with
        | base h₁ => exact absurd h₁ hneZ
        | resLoan hv _ hu' _ =>
            subst hv hu'
            exact ⟨id, fun _ h => h⟩
        | fieldAdt hv _ _ hu' _ | fieldTuple hv _ _ hu' _ | fieldVariants hv _ _ hu' _ =>
            subst hv hu'
            exact ⟨id, fun _ h => h⟩
        | bot hv _ hu' _ | deadMutBorrow hv _ hu' _ | deadShrBorrow hv _ hu' _
        | pinnedMutBorrow hv _ hu' _ | cyclicMutBorrow hv _ hu' _ | cyclicResLoan hv _ hu' _
        | virtualMutLoan hv _ hu' _ | var hv _ hu' _ | derefBox hv _ hu' _
        | derefMutBorrow hv _ hu' _ | fakeMutLoan hv _ hu' _ | shrLoan hv _ hu' _
        | activatedResBorrow hv _ hu' _ | activatedResLoan hv _ hu' _ | ifThenElse hv _ hu' _ =>
            subst hv hu'
            exact ⟨id, fun _ h => h⟩
    refine .inl ⟨P', w₀, hrm₀, hto₀, ?_, ?_, ?_, fun ho => .inr (.inr (hinOpenQ hwQ hF hto' hinOpenF a P' ho))⟩
    · intro b ⟨Q₁, e, R, Tau, n', αs', τs', υs', ηs', ζ', φ', hP', hru, hb⟩
      obtain ⟨u', hru', hku⟩ := Write.read_same_tuD hwfull hm Value.walkHeadEq_mutBorrow_tuD.1 hru
      rcases hku with ⟨-, hmu, -⟩ | rfl | ⟨Z, _, hneZ, hwZ⟩
      · cases hmu
      · exact ⟨Q₁, e, R, Tau, n', αs', τs', υs', ηs', ζ', φ', hP', hru', hb⟩
      · cases hwZ with
        | base h₁ => exact absurd h₁ hneZ
        | fieldAdt hv _ _ hu' _ =>
            cases hv
            subst hu'
            exact ⟨Q₁, e, R, Tau, n', αs', τs', _, ηs', ζ', φ', hP', hru', hb⟩
        | var hv | derefBox hv | derefMutBorrow hv | cyclicMutBorrow hv | pinnedMutBorrow hv
        | virtualMutLoan hv | fakeMutLoan hv | bot hv | deadMutBorrow hv | deadShrBorrow hv
        | shrLoan hv | activatedResBorrow hv | resLoan hv | activatedResLoan hv
        | cyclicResLoan hv | fieldTuple hv | fieldVariants hv | ifThenElse hv => cases hv
    · rintro ⟨Q₁, e, R, u, hP', hru, hf⟩
      obtain ⟨u', hru', -⟩ := Write.read_same_tuD hwfull hm Value.walkHeadEq_mutBorrow_tuD.1 hru
      exact ⟨Q₁, e, R, u', hP', hru', (hhead hru hru').1 hf⟩
    · rintro ⟨Q₁, e, R, u, r, hP', hru, hf⟩
      obtain ⟨u', hru', -⟩ := Write.read_same_tuD hwfull hm Value.walkHeadEq_mutBorrow_tuD.1 hru
      exact ⟨Q₁, e, R, u', r, hP', hru', (hhead hru hru').2 r hf⟩
  obtain ⟨hr₁, hinv₁, hto₁⟩ :=
    hinv.subtypeNamed_resOnO hget hrsub (hrval.write hwQ hnv) hwfOut hmb hsb hrto hinit
      (fun _ => Value.AnchStep_m155I.fold_m158I hF hwQ) hfks horc
      (hwfull.resKept fun r hr => by
        obtain rfl := Read.det hr hm
        exact List.Perm.refl _) (Value.ACKept.of_anchors (hwfull.anchors_of_anchors hm ⟨id, id⟩))
      hvk houtcls hdo (hlpo := fun _ => hlpo) (hksf := fun _ hb => hks hb)
      /- round m258B: `outer_unexposed` (the view lowered to `none`: NORM's member transport) -/
      (houo := fun _ => by
        rw [Env.consAnonList_nil]
        have hou₀ := hinv.outerUnexposed
        rw [Env.consAnonList_nil] at hou₀
        exact hou₀.mbNone_m248B hget hm hwfull hAnc)
      /- round m354A: `outer_nf_syn` (NORM, a same-shape rewrite) -/
      (hnfo := fun _ => by
        simpa [Env.consAnonList] using Env.OuterNFSyn_m349I.update_same_m354A
          (by simpa [Env.consAnonList] using hinv.outerNFSyn) hget hwfull hm
          Value.walkHeadEq_mutBorrow_tuD Value.walkHeadEq_mutBorrow_tuD hnl
          (fun _ h => by simp [Value.SoftNode] at h) (fun _ h => absurd h (Value.noRbNe_of_m402A rfl _))
          (Env.frz_sub_of_iff_m367B subset_rfl hAnc)
          (Env.chain_sub_of_iff_m354A (fun a => by rw [hhid]) hAnc))
      /- round m367B: `outer_mb_syn` (NORM, a same-shape rewrite keeping the initial lifetime) -/
      (hmbo := fun _ => by
        simpa [Env.consAnonList] using Env.OuterMbSyn_m353I.update_same_m367B
          (by simpa [Env.consAnonList] using hinv.outerMbSyn) hget hwfull hm
          Value.walkHeadEq_mutBorrow_tuD Value.walkHeadEq_mutBorrow_tuD
          (fun _ _ _ _ _ _ he => by
            simp only [Value.mutBorrow.injEq] at he
            obtain ⟨-, rfl, rfl, -⟩ := he
            exact ⟨_, _, _, _, _, rfl, fun _ h => by cases h⟩)
          (Env.frz_sub_of_iff_m367B subset_rfl hAnc)
          (Env.chain_sub_of_iff_m354A (fun a => by rw [hhid]) hAnc))
  exact ⟨out, hwfull, hr₁, hinv₁, hto₁, hhid⟩

/-! ### Policy P's loop: the weight of the mutable borrows -/

mutual
/-- The mutable borrows of a value, a live one counting twice: a lowering and a pin each
    decrease it. -/
def Value.mbWeight : Value → Nat
  | .mutBorrow _ _ α _ _ v => v.mbWeight + (if α = none then 1 else 2)
  | .lit _ _ | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan ..
  | .shrBorrow .. | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow ..
  | .bot none _ | .fnPtr .. => 0
  | .ifThenElse _ _ v _ _ | .var _ v | .pinnedMutBorrow _ _ _ _ _ _ v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .activatedResLoan _ _ _ _ _ v | .resLoan _ _ _ _ _ v _ _ _ _ _
  | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .box v
  | .bot (some v) _ | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) =>
      v.mbWeight
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ | .variants _ _ _ vs _ => Values.mbWeight vs

def Values.mbWeight : List Value → Nat
  | [] => 0
  | v :: vs => v.mbWeight + Values.mbWeight vs
end

theorem Values.mbWeight_set :
    ∀ {vs : List Value} {i : Nat} {x y : Value}, vs[i]? = some y →
      Values.mbWeight (vs.set i x) + y.mbWeight = Values.mbWeight vs + x.mbWeight
  | [], _, _, _, h => by simp at h
  | v :: vs, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, Values.mbWeight]
      omega
  | v :: vs, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := Values.mbWeight_set (x := x) h
      simp only [List.set_cons_succ, Values.mbWeight]
      omega

/-- A write replaces the weight of the node it overwrites. -/
theorem Write.mbWeight_eq {w w' nv ov : Value} {P : PathElems} (hw : Write w P nv w') :
    Read w P ov → w'.mbWeight + ov.mbWeight = w.mbWeight + nv.mbWeight := by
  induction hw with
  | base hP hout =>
      intro hr
      subst hP hout
      have h := hr.det (.base rfl rfl)
      subst h
      omega
  | var hv hP hout hinner ih | derefBox hv hP hout hinner ih
  | pinnedMutBorrow hv hP hout hinner ih | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih | fakeMutLoan hv hP hout hinner ih
  | bot hv hP hout hinner ih | shrLoan hv hP hout hinner ih
  | deadMutBorrow hv hP hout hinner ih | deadShrBorrow hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih | resLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih | cyclicResLoan hv hP hout hinner ih
  | ifThenElse hv hP hout hinner ih =>
      intro hr
      subst hv hP hout
      have h := ih (hr.after_child rfl)
      simp only [Value.mbWeight]
      omega
  | derefMutBorrow hv hP hout hinner ih =>
      intro hr
      subst hv hP hout
      have h := ih (hr.after_child rfl)
      simp only [Value.mbWeight]
      omega
  | @fieldTuple v v_n out v_i v_i' vs i projs Pi hv hlookup hP hout hinner ih =>
      intro hr
      subst hv hP hout
      have h := ih (hr.after_child hlookup)
      have hs := Values.mbWeight_set (x := v_i') hlookup
      simp only [Value.mbWeight]
      omega
  | @fieldAdt v v_n out υ_f υ' T n cons αs τs υs ηs ζ φ f projs Pi hv hlookup hP hout hinner
      ih =>
      intro hr
      subst hv hP hout
      have h := ih (hr.after_child hlookup)
      have hs := Values.mbWeight_set (x := υ') hlookup
      simp only [Value.mbWeight]
      omega
  | @fieldVariants v v_n out υ_f υ' T n τs υs V f projs Pi hv hlookup hP hout hinner ih =>
      intro hr
      subst hv hP hout
      have h := ih (hr.after_child hlookup)
      have hs := Values.mbWeight_set (x := υ') hlookup
      simp only [Value.mbWeight]
      omega

/-- The weight of the mutable borrows of an environment. -/
def Env.mbWeight (Ω : Env) : Nat :=
  (Ω.bindings.map fun q => q.2.mbWeight).sum

private theorem sum_map_set' {f : BC.Binder × Value → Nat} :
    ∀ {l : List (BC.Binder × Value)} {i : Nat} {x y : BC.Binder × Value}, l[i]? = some y →
      ((l.set i x).map f).sum + f y = (l.map f).sum + f x
  | [], _, _, _, h => by simp at h
  | a :: l, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
  | a :: l, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := sum_map_set' (f := f) (x := x) h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

/-- A write lowering the weight of the overwritten node lowers the environment's. -/
theorem Env.mbWeight_update_lt {Ω : Env} {π : Path} {b : BC.Binder} {root out ov nv : Value}
    (hget : Ω.bindings[π.pos]? = some (b, root)) (hr : Read root π.projs ov)
    (hw : Write root π.projs nv out) (hlt : nv.mbWeight < ov.mbWeight) :
    (Ω.update π.pos out).mbWeight < Ω.mbWeight := by
  have hc := hw.mbWeight_eq hr
  unfold Env.mbWeight
  rw [Env.bindings_update Ω π.pos out hget]
  have hs : ((Ω.bindings.set π.pos (b, out)).map fun q => q.2.mbWeight).sum +
      root.mbWeight = (Ω.bindings.map fun q => q.2.mbWeight).sum + out.mbWeight :=
    sum_map_set' hget
  omega

/-- A write keeps the pin path it is written along. -/
theorem Write.pinAlong {v nv out : Value} {P : PathElems} (hw : Write v P nv out)
    (hpa : v.PinAlong P) : out.PinAlong P := by
  induction hw with
  | base hp => subst hp; trivial
  | var hv hp | pinnedMutBorrow hv hp | cyclicMutBorrow hv hp | virtualMutLoan hv hp
  | bot hv hp | deadMutBorrow hv hp | deadShrBorrow hv hp | cyclicResLoan hv hp =>
      subst hv hp
      exact (hpa.not_none rfl).elim
  | derefBox hv hp hout _ ih | derefMutBorrow hv hp hout _ ih | fakeMutLoan hv hp hout _ ih
  | shrLoan hv hp hout _ ih | ifThenElse hv hp hout _ ih | activatedResBorrow hv hp hout _ ih
  | activatedResLoan hv hp hout _ ih =>
      subst hv hp hout
      obtain ⟨c, hc, hpc⟩ := Value.pinAlong_cons.mp hpa
      simp only [Value.pinChildAt, Option.some.injEq] at hc
      subst hc
      exact Value.pinAlong_cons.mpr ⟨_, rfl, ih hpc⟩
  | @resLoan v₀ v_n out₀ v_c v'_c res vis ℓ α₀ β₀ α β τ_p τ_f τs projs Pi hv hp hout _ ih =>
      subst hv hp hout
      cases res with
      | false => exact (hpa.not_none rfl).elim
      | true =>
          obtain ⟨c, hc, hpc⟩ := Value.pinAlong_cons.mp hpa
          simp only [Value.pinChildAt, Option.some.injEq] at hc
          subst hc
          exact Value.pinAlong_cons.mpr ⟨_, rfl, ih hpc⟩
  | fieldTuple hv hget hp hout _ ih =>
      subst hv hp hout
      obtain ⟨c, hc, hpc⟩ := Value.pinAlong_cons.mp hpa
      simp only [Value.pinChildAt, hget, Option.some.injEq] at hc
      subst hc
      obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hget
      exact Value.pinAlong_cons.mpr ⟨_, by simp [Value.pinChildAt, hi], ih hpc⟩
  | fieldAdt hv hget hp hout _ ih =>
      subst hv hp hout
      obtain ⟨c, hc, hpc⟩ := Value.pinAlong_cons.mp hpa
      simp only [Value.pinChildAt, hget, Option.some.injEq] at hc
      subst hc
      obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hget
      exact Value.pinAlong_cons.mpr ⟨_, by simp [Value.pinChildAt, hi], ih hpc⟩
  | fieldVariants hv hget hp hout _ ih =>
      subst hv hp hout
      obtain ⟨c, hc, hpc⟩ := Value.pinAlong_cons.mp hpa
      simp only [Value.pinChildAt, hget, Option.some.injEq] at hc
      subst hc
      obtain ⟨hi, -⟩ := List.getElem?_eq_some_iff.mp hget
      exact Value.pinAlong_cons.mpr ⟨_, by simp [Value.pinChildAt, hi], ih hpc⟩

/-! ### Side conditions of the lowering from the state -/

/-- A live unconstrained lifetime that no lifetime of the BC view mentions is not an enclosing
    shared loan along a visible path. -/
theorem Value.alphaAt_not_mem {Γ : BC.LftCtx} {g : Lifetime} (hu : Γ.Unconstrained g)
    (hg : g ∈ Γ.live) :
    ∀ (P : PathElems) (v : Value) (Α : BC.LftSet), v.VisibleAlong P →
      (∀ b ∈ v.toBC.lifetimes, b ≠ g) → some g ∉ Α → some g ∉ Value.alphaAt Γ Α v P := by
  intro P
  induction P with
  | nil => intro v Α _ _ hΑ; simpa [Value.alphaAt] using hΑ
  | cons e P ih =>
      intro v Α hv hlt hΑ
      obtain ⟨c, hc, hvc⟩ := Value.visibleAlong_cons.mp hv
      have hrc : Read v [e] c :=
        Read.cons_iff.mpr ⟨c, Value.visibleChildAt_childAt hc, .base rfl rfl⟩
      have hsub := Read.toBC_lifetimes_subset hrc
        (Value.visibleAlong_cons.mpr ⟨c, hc, Value.visibleAlong_nil c⟩)
      have hltc : ∀ b ∈ c.toBC.lifetimes, b ≠ g := fun b hb => hlt b (hsub hb)
      unfold Value.visibleChildAt at hc
      split at hc
      next vs i =>
          simp only [Value.alphaAt, hc]
          exact ih c Α hvc hltc hΑ
      next =>
          cases hc
          exact ih c _ hvc hltc (hu.not_mem_filterLe hg hΑ _)
      next =>
          cases hc
          exact ih c Α hvc hltc hΑ
      next vis ℓ α _ =>
          cases hc
          simp only [Value.alphaAt]
          refine ih c _ hvc hltc ?_
          cases vis with
          | false => simpa using hΑ
          | true =>
              simp only [if_true, Finset.mem_insert, not_or]
              refine ⟨fun he => ?_, hΑ⟩
              subst he
              exact hlt g (by simp [Value.toBC, BC.Ty.lifetimes]) rfl
      next =>
          cases hc
          exact ih c _ hvc hltc (hu.not_mem_filterLe hg hΑ _)
      next =>
          cases hc
          exact ih c Α hvc hltc hΑ
      next vs i =>
          simp only [Value.alphaAt, hc]
          exact ih c Α hvc hltc hΑ
      next =>
          split at hc
          next =>
              simp only [Value.alphaAt, hc]
              exact ih c Α hvc hltc hΑ
          next => cases hc
      next =>
          cases hc
          exact ih c Α hvc hltc hΑ
      next => cases hc

/-- A live mutable borrow with a hidden initial lifetime, at a pin path `π` of a named binding,
    in a field of an unanchored folded value at a visible position, not hiding the initial
    lifetime, along a `Value.LowerAlong` path, and in the scope of the live form of
    `frozen_kill_steps`: policy P lowers then pins it (`Env.LowerableLiveAt.lowerLive`).
    Lean-only filter: the initial lifetime is in no anchor pair of `Ω`, so it is unconstrained
    in `Env.hctx Γ Ω` (`Env.hctx_unconstrained_of_anchorFree`); under `Γ^Ω` an anchored one
    may be the target of `ζ ≤ α₀` (`reports/bc3-assess-lowerexposed.md`, CE-LE1). The borrows
    filtered out are protected at exposure by K1 (`RetargetedBindings.exposed_prot`, L7.2). -/
def Env.LowerableLiveAt (Ω : Env) (π : Path) : Prop :=
  ∃ (x : String) (root : Value) (Q S : PathElems) (k : Nat) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (υs : List Value)
    (ηs : List Lifetime)
    (φ : Bool) (υ : Value) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (v_c : Value),
    Ω.bindings[π.pos]? = some (.named x, root) ∧ π.projs = Q ++ .field k :: S ∧
    root.VisibleAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs υs ηs none φ) ∧
    υs[k]? = some υ ∧ Read υ S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p v_c) ∧ υ.LowerAlong S ∧
    root.PinAlong π.projs ∧ α₀ ∈ Ω.hidden ∧ α₀ ∉ ηs ∧
    ¬ Ω.VisiblePath π ∧ ¬ Ω.InsideFoldedHiding π α₀ ∧ Ω.InsideFoldedNotHiding π α₀ ∧
    (∀ p ∈ Ω.anchors, p.1 ≠ α₀ ∧ p.2 ≠ α₀) ∧
    (∀ c ∈ Ω.upConstraints, c.shorter ≠ α₀ ∧ c.longer ≠ α₀)

/-- Some live mutable borrow is `Env.LowerableLiveAt`. -/
def Env.LowerableLive (Ω : Env) : Prop := ∃ π, Ω.LowerableLiveAt π

/-- **Policy P's lowering of a lowerable live borrow**, its side conditions derived from
    `sim_inv`: the current lifetime is the hidden initial one (local well-formedness `a ≤ α₀`,
    `α₀` unconstrained, `a` live); the header of the fold and the enclosing shared loans are in
    the BC view of a named binding, hence avoid the hidden lifetimes (`hidden_wf`), so the
    declared field types are valid in `Γ ∪ {η⃗, ∅}`; the fold is unanchored; the live form is
    `frozen_kill_steps`'. Returns the lowered environment, the borrow now dead at the same path. -/
theorem Env.LowerableLiveAt.lowerLive {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {π : Path} (hinv : Env.SimInvariant D Δ Γ [] Ω) (hlow : Ω.LowerableLiveAt π) :
    ∃ (x : String) (root out : Value) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty)
      (v_c : Value),
      Ω.bindings[π.pos]? = some (.named x, root) ∧
      Read root π.projs (.mutBorrow ℓ α₀ (some α₀) τ_p_0 τ_p v_c) ∧ root.PinAlong π.projs ∧
      Write root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) out ∧
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC τ_p ∧
      Reorg D Δ Γ Ω Γ (Ω.update π.pos out) ∧
      Env.SimInvariant D Δ Γ [] (Ω.update π.pos out) ∧
      (Ω.update π.pos out).toBC = Ω.toBC ∧ (Ω.update π.pos out).hidden = Ω.hidden := by
  obtain ⟨x, root, Q, S, k, T, n, αs, θ₀, τs, υs, ηs, φ, υ, ℓ, α₀, a, τ_p_0, τ_p, v_c, hget, hπ,
    hQv, hF, hk, hrS, hlS, hpa, hα₀, hηs, hnv, hnIFH, hIFNH, hfree, hupfree⟩ := hlow
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hmem₀ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hrwf : root.WellFormed D Δ (Env.hctx Γ Ω) ∅ := hwf.bindingsWf _ hmem₀
  have hrval : root.AllValidLifetimes (Env.hctx Γ Ω) :=
    Value.AllValidLifetimes.hctx_iff.mpr <| Value.AllValidLifetimes.hctx_iff.mp <| hwf.allLive _ hmem₀
  have hm : Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p v_c) := by
    rw [hπ]
    exact hF.append (.fieldAdt rfl hk rfl hrS)
  -- the current lifetime is the initial one
  have hα₀Γ : α₀ ∉ Γ.live := hhw.not_live α₀ hα₀
  have hu : (Env.hctx Γ Ω).Unconstrained α₀ := Env.hctx_unconstrained_of_anchorFree hα₀Γ hfree hupfree
  have hα₀e : α₀ ∈ (Env.hctx Γ Ω).live := (Env.hctx_live_mem_iff Γ Ω α₀).mpr (.inr hα₀)
  have ha : a = α₀ := by
    obtain ⟨hle, -⟩ := hrwf.read_at hm hD
    obtain ⟨-, halive, -⟩ := hrval.read hm
    rcases BC.LftLe.of_le_unconstrained hu hle with h | h
    · exact Option.some.inj h
    · cases h with
      | dead hdeq hn => cases hdeq; exact absurd (BC.LftValid_some.mp halive) hn
      | emptyDead hdeq => cases hdeq
  subst ha
  -- the BC view of the fold avoids the hidden lifetimes
  have hnh : ∀ b ∈ (Value.adt T n false (some (αs, θ₀)) τs υs ηs none φ).toBC.lifetimes,
      b ∉ Ω.hidden := fun b hb =>
    hhw.not_mem_named hmem₀ b (Read.toBC_lifetimes_subset hF hQv hb)
  have hΑ : some a ∉ Value.alphaAt (Env.hctx Γ Ω) ∅ root Q :=
    Value.alphaAt_not_mem hu hα₀e Q root ∅ hQv
      (fun b hb he => hhw.not_mem_named hmem₀ b hb (he ▸ hα₀)) (by simp)
  have hFbc : (Value.adt T n false (some (αs, θ₀)) τs υs ηs none φ).toBC.ValidLifetimes
      (Γ.extend ηs []) := by
    have h := toBC_allLive ((hrwf.read_at hF hD).weak hD) (hrval.read hF) rfl
    exact h.mono_on fun b hb hlive =>
      (BC.LftCtx.extend_nil_live Γ ηs b).mpr (.inl
        (((Env.hctx_live_mem_iff Γ Ω b).mp hlive).resolve_right (hnh b hb)))
  have hτf : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ τ ∈ T_d.fieldTypesExists n αs τs (ηs.map some), τ.ValidLifetimes (Γ.extend ηs []) := by
    intro T_d hT τ hτ
    simp only [Value.toBC] at hFbc
    obtain ⟨hαs, hτs⟩ := BC.Ty.ValidLifetimes_adt.mp hFbc
    refine BC.TypeDecl.fieldTypesExists_allLive (fun α hα => ?_) hτs n (fun γ hγ => ?_) hτ
    · exact BC.LftValidV_ofOpt.mp
        (hαs _ (List.mem_flatMap.mpr ⟨α, hα, List.mem_singleton_self _⟩))
    · obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
      exact BC.LftValid_some.mpr ((BC.LftCtx.extend_nil_live Γ ηs η).mpr (.inr hη))
  have hg₁ : a ∉ (Γ.extend ηs []).live := fun h =>
    ((BC.LftCtx.extend_nil_live Γ ηs a).mp h).elim hα₀Γ hηs
  have hlive : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC τ_p :=
    (hinv.frozenKillSteps.1 π ℓ a (some a) τ_p_0 τ_p v_c
      ⟨.base hl hm, hnv,
        .inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hα₀,
          Env.notMem_prot_of_not_target fun p hp => (hfree p hp).2⟩),
        fun hi => (Env.InsideFoldedHidingChain.iff_exists.mp hi).elim hnIFH
          fun ⟨η, hc, _⟩ => Env.notMem_chain_of_not_target (fun p hp => (hfree p hp).2) η hc⟩).1
      (.inr hIFNH)
  obtain ⟨out, hw, hr₁, hinv₁, hto₁, hhid₁⟩ :=
    hinv.lowerLive hget hπ hF hk hrS hlS hpa hα₀ (by simp) hfree hupfree hΑ hτf hg₁ hlive
  exact ⟨x, root, out, ℓ, a, τ_p_0, τ_p, v_c, hget, hm, hpa, hw, hlive, hr₁, hinv₁, hto₁, hhid₁⟩

end BorrowCheck.LLBCA

end
