module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNRaise335
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass

/-!
# NUNFOLD: unfolding a nested fold in place (round m468A, R7a of `reports/bc3-wI-m464.md`)

`reports/bc3-wI-m464.md` cp. 3 / cp. 6 and `reports/bc3-wC-m467.md` (crate S1NI): a folded value
`K₁` nested at a loan spine of the field `k` of a folded value `K`, whose constructor has no
existential (so its hidden list is empty) and which has no anchor, may be UNFOLDED in place:
`adt T₁ n₁ false (some h₁) τs₁ vs₁ [] none φ₁ ↦ adt T₁ n₁ true none τs₁ vs₁ [] none false`. It is
one LLBCα Subtype-Adt step (`Subtype.nunfold_m464I`: `cons false → true`, type arguments and
fields Refl), the unfolded node is well formed at the same index (`Value.WellFormed.unfoldNode`),
the fields, hidden lists and anchors are kept. **NUNFOLD** (`Env.NestedUnfoldStep_m468A`) is the
exit cascade's tenth kind: in the CURRENT frame (as NRAISE, `Env.NestedRaiseStep_m334I`), the new
field re-checks against `K`'s field type, (CF) at the written position, the nodes on the loan spine
with a hard initial lifetime have it frozen or hidden. It is m467C's corrected CTR-SUB restricted to
its one new instance (the exact NUNFOLD shape; no node insertion, no Dead-Right, no deep rewrite).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **The local well-formedness of the unfolded value**, from that of the folded one: the fields
    keep their layout, whose declared types do not depend on the lifetime arguments. (Moved from
    `Reorg/Unfold.lean` in round m468A, name kept: NUNFOLD needs it below `Reorg/Unfold`.) -/
theorem Value.WellFormed.unfoldNode {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat} {τs : List BC.Ty}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {υs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (hD : D.WellFormed)
    (hold : (Value.adt T n false (some (αs, θ₀)) τs υs ηs ζ φ).WellFormed D Δ Γ Α ad) :
    (Value.adt T n true none τs υs [] none false).WellFormed D Δ Γ Α ad := by
  obtain ⟨T_d, hT, -, -, hτl, hn, -, -, hlen, hcomp, -, hvs, hτs⟩ := hold
  refine ⟨T_d, hT, ?_, ?_, hτl, hn, ?_, ?_, ?_⟩
  · simp
  · intro a θ ha
    cases ha
  · intro _
    exact ⟨rfl, rfl, rfl⟩
  · intro h
    cases h
  simp only [↓reduceIte, Bool.false_eq_true, Option.map_some, Option.getD_some] at hlen hcomp ⊢
  have hlen' : υs.length = (T_d.fieldTypesExists n (List.replicate T_d.lifetimes.length none) τs
      (List.replicate (T_d.ctorExists n).length none)).length := by
    rw [hlen, BC.TypeDecl.length_fieldTypesExists, BC.TypeDecl.length_fieldTypesExists]
  refine ⟨hlen', fun k hk hk' => ?_, nofun, hvs, hτs⟩
  have hk₀ : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
  refine CompatType.compat (hcomp k hk hk₀) ?_
  exact BC.TypeDecl.fieldTypesExists_compat hD hT hτl.symm
    (fun τ hτ => (hτs τ hτ).toLayout) k hk₀ hk'

/-- **NUNFOLD is one LLBCα subtyping step** (m464I, moved from the scratch
    `Tests/M464IChainScratch.lean`): a folded ADT value whose constructor has no existential (so
    its hidden list is empty) is below its unfolded twin by Subtype-Adt (`cons false → true`: type
    arguments refl, fields refl, no header comparison, anchor and flag reset). -/
theorem Subtype.nunfold_m464I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {T : String} {T_d : BC.TypeDecl} {n : Nat} {h : AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {φ : Bool}
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists n = []) :
    Subtype D Δ Γ Α Λ (.adt T n false (some h) τs vs [] none φ)
      (.adt T n true none τs vs [] none false) := by
  refine .adt rfl rfl (by simp) (by simp) rfl (fun j hj => .refl) ?_ (fun hne => absurd rfl hne)
    (by simp) (by simp) (fun _ => ⟨T_d, hT, hex⟩) rfl (fun k hk => .refl rfl) (fun hc => by cases hc)
  intro αs θ₀ αs' θ'₀ _ h'
  cases h'

/-- The BC view of the unfolded node: the constructor application of the fields' views (m464I). -/
theorem Value.toBC_unfolded_m464I {T : String} {n : Nat} {τs : List BC.Ty} {vs : List Value} :
    (Value.adt T n true none τs vs [] none false).toBC = .cons T n τs (vs.map Value.toBC) := by
  simp [Value.toBC]

/-- The children of an ADT value depend on its fields only. -/
theorem Value.childAt_adt_any_m468A {T : String} {n : Nat} {cons cons' : Bool}
    {h h' : Option AdtHeader} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs ηs' : List Lifetime} {ζ ζ' : Option Lifetime} {φ φ' : Bool} (e : PathElem) :
    (Value.adt T n cons' h' τs' vs ηs' ζ' φ').childAt e =
      (Value.adt T n cons h τs vs ηs ζ φ).childAt e := by
  cases e with
  | deref | loan | bot | var | cycle | field | ifThenElse => rfl

/-- An ADT value rewritten with the same fields keeps the mutable-borrow links. -/
theorem Value.mutBorrowLinked_adt_any_m468A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {T : String} {n : Nat} {cons cons' : Bool}
    {h h' : Option AdtHeader} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs ηs' : List Lifetime} {ζ ζ' : Option Lifetime} {φ φ' : Bool}
    (hl : (Value.adt T n cons h τs vs ηs ζ φ).MutBorrowLinked D Δ Γ Ω) :
    (Value.adt T n cons' h' τs' vs ηs' ζ' φ').MutBorrowLinked D Δ Γ Ω := by
  intro Q ℓ' α_b₀ α_b τ_p_0' τ_p' v_c hr
  cases Q with
  | nil => cases hr.det (.base rfl rfl)
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact hl (Read.cons_iff.mpr ⟨c, (Value.childAt_adt_any_m468A e) ▸ hc, hrc⟩)

/-- An ADT value rewritten with the same fields keeps the shared-borrow links. -/
theorem Value.sharedBorrowLinked_adt_any_m468A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {T : String} {n : Nat} {cons cons' : Bool}
    {h h' : Option AdtHeader} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs ηs' : List Lifetime} {ζ ζ' : Option Lifetime} {φ φ' : Bool}
    (hl : (Value.adt T n cons h τs vs ηs ζ φ).SharedBorrowLinked D Δ Γ Ω) :
    (Value.adt T n cons' h' τs' vs ηs' ζ' φ').SharedBorrowLinked D Δ Γ Ω := by
  intro Q ℓ' β₀ τ₀ β τ hr
  cases Q with
  | nil => cases hr.det (.base rfl rfl)
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact hl (Read.cons_iff.mpr ⟨c, (Value.childAt_adt_any_m468A e) ▸ hc, hrc⟩)

/-- **NUNFOLD below a folded value** (round m468A, R7a of `reports/bc3-wI-m464.md` as corrected by
    `reports/bc3-wC-m467.md`): in the named binding `i` of the CURRENT frame, the folded value `K`
    is read at `Q` along a folded spine; inside its field `k`, the unanchored folded value `K₁` at
    the loan spine `P`, whose constructor has no existential (hidden list `[]`), is unfolded in
    place (`adt T₁ n₁ true none τs₁ vs₁ [] none false`, its type arguments and fields kept); the
    nodes on `P` with a hard initial lifetime have it frozen or hidden IN AN OUTER FRAME (round
    m525B, H0 of `reports/bc3-wI-m523.md`: vacuous, the step being current-frame only; it had no
    reader — `Env.RetargetFacts.nestedUnfoldStep_m468A` is `Env.RetargetFacts.updateCur`); the new
    field re-checks against `K`'s field type; and (CF) holds at the written position. -/
def Env.NestedUnfoldStep_m468A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (i : Nat)
    (Ω Ω' : Env) : Prop :=
  ∃ (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (hk : k < vs.length)
    (P : PathElems) (T₁ : String) (n₁ : Nat) (h₁ : AdtHeader) (τs₁ : List BC.Ty)
    (vs₁ : List Value) (φ₁ : Bool) (T_d₁ : BC.TypeDecl) (f' : Value),
    Ω.bindings[i]? = some (.named x, root) ∧
    root.FoldedSpineAlong Q ∧ Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    vs[k].LoanSpineAlong false P ∧
    Read vs[k] P (.adt T₁ n₁ false (some h₁) τs₁ vs₁ [] none φ₁) ∧
    Write vs[k] P (.adt T₁ n₁ true none τs₁ vs₁ [] none false) f' ∧
    D.HasTypeDecl T₁ T_d₁ ∧ T_d₁.ctorExists n₁ = [] ∧
    (Ω.curFrame.bindings.length ≤ i → ∀ P' S x, P = P' ++ S → Read vs[k] P' x →
      vs[k].ForgetFreeAlong P' → ∀ a ∈ x.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden) ∧
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    i < Ω.curFrame.bindings.length ∧
    Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .field k :: P⟩ ∧
    Ω' = Ω.update i out

private theorem nunfold_vav_getElem {Γ : BC.LftCtx} :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs →
      ∀ k (hk : k < vs.length), vs[k].AllValidLifetimes Γ
  | [], _, k, hk => by simp at hk
  | _ :: _, h, 0, _ => h.1
  | _ :: _, h, k + 1, hk => nunfold_vav_getElem h.2 k (by simpa using hk)

private theorem nunfold_vav_set {Γ : BC.LftCtx} {w : Value} (hw : w.AllValidLifetimes Γ) :
    ∀ {vs : List Value}, Values.AllValidLifetimes Γ vs → ∀ k,
      Values.AllValidLifetimes Γ (vs.set k w)
  | [], _, _ => by simp [Values.AllValidLifetimes]
  | _ :: _, h, 0 => ⟨hw, h.2⟩
  | _ :: _, h, k + 1 => ⟨h.1, nunfold_vav_set hw h.2 k⟩

/-- **One NUNFOLD is a `Reorg-Subtype`** keeping the structural invariants and the BC view (as
    `Env.NestedRaiseStep_m334I.reorg`, the leaf by `Subtype.nunfold_m464I`, the new node well
    formed by `Value.WellFormed.unfoldNode`). -/
theorem Env.NestedUnfoldStep_m468A.reorg {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {i : Nat} {Ω Ω' : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hcc : Ω.ClosedCycles)
    (h : Env.NestedUnfoldStep_m468A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧
      Ω'.ClosedCycles ∧ Ω'.toBC = Ω.toBC ∧
      RetargetedBindings D Δ Γ Ω Ω.loanSet Ω.bindings Ω'.bindings ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, h₁, τs₁, vs₁, φ₁,
    T_d₁, f', hget, hQ, hrK, hwK, hwfK, hP, hrc, hwP, hT₁, hex, -, hre, -, -, rfl⟩ := h
  have hD : D.WellFormed := hwf.declsWf
  set Γh := Env.hctx Γ Ω
  set ΑK := Value.alphaAt Γh ∅ root Q
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead Ω ⟨i, []⟩ root := .base hl (.base rfl rfl)
  have hwfRoot := hwf.bindingsWf _ hmem
  have halRoot : root.AllValidLifetimes Γh := hwf.allLive_read_hctx hrootRead
  have hHL : root.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrootRead.hidden_subset η hη))
  have hrf : EnvRead Ω ⟨i, Q ++ [.field k]⟩ vs[k] :=
    EnvRead.append (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
      (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hHLf : vs[k].HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hrf.hidden_subset η hη))
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  have hleafWf₀ := Value.WellFormed.read_at_spine hrc hwff (Value.LoanSpineAlong.foldedSpine P hP)
  obtain ⟨αs₁, θ₁⟩ := h₁
  have hleafWf := Value.WellFormed.unfoldNode hD hleafWf₀
  have hsubf : ∀ Λ', Ω.loanSet ⊆ Λ' → Subtype D Δ Γh ΑK Λ' vs[k] f' := fun Λ' hΛ' =>
    Subtype.write_spine hD P hP (fun h _ => by cases h) hwff hrc hwP
      (hrf.loanSet_subset.trans hΛ') fun _ _ => Subtype.nunfold_m464I hT₁ hex
  have hwff' : f'.WellFormed D Δ Γh ΑK :=
    hwP.wellFormed_strict hwff (hwff.subtype (hHL := hHLf) hD (hsubf _ subset_rfl)) hleafWf
  have hfty : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Compat D f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∧
        BC.Subtype D Δ.toBC (Γh.killOpt ζ) ΑK f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro T_d hT hk'
    obtain ⟨hcf, -⟩ := hfield T_d hT hk'
    exact ⟨.trans (BC.Compat.symm
      (Subtype.weak_compat (hsubf _ subset_rfl) hD (hwff.weak hD)).2) hcf, hre T_d hT hk'⟩
  obtain ⟨hwfK', -⟩ := Value.WellFormed.replaceFoldedField (Λ := Ω.loanSet) hwfK hk hfty
    hwff' hsubf
  have hto : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).toBC =
      (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).toBC := Value.toBC_wrapFoldedField k _
  have hs : Subtype D Δ Γh ∅ Ω.loanSet root out :=
    Subtype.congr_of_toBC_eq hD Q hQ hrK hwK hto hwfRoot.to_allowDead (fun Λ' hΛ' =>
      (Value.WellFormed.replaceFoldedField (Λ := Λ') hwfK hk hfty hwff'
        fun Λ'' h => hsubf Λ'' (hΛ'.trans h)).2) _ subset_rfl
  have hwfOut := hwK.wellFormed_strict hwfRoot (hwfRoot.subtype (hHL := hHL) hD hs) hwfK'
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).AllValidLifetimes Γh :=
    halRoot.read hrK
  obtain ⟨ha₁, ha₂, ha₃, ha₄, ha₅⟩ := halK
  have half : vs[k].AllValidLifetimes Γh := nunfold_vav_getElem ha₅ k hk
  have half' : f'.AllValidLifetimes Γh := half.write hwP (by
    obtain ⟨-, -, -, h4, h5⟩ := half.read hrc
    exact ⟨h4, h5⟩)
  have halOut := halRoot.write hwK
    (show (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).AllValidLifetimes Γh from
      ⟨ha₁, ha₂, ha₃, ha₄, nunfold_vav_set half' ha₅ k⟩)
  have hmbK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).MutBorrowLinked D Δ Γh Ω :=
    hwf.mutBorrowLinked_hctx_of_envRead (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hsbK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).SharedBorrowLinked D Δ Γh Ω :=
    hwf.sharedBorrowLinked_hctx_of_envRead (EnvRead.base (π := ⟨i, Q⟩) hl hrK)
  have hmbf : vs[k].MutBorrowLinked D Δ Γh Ω := hwf.mutBorrowLinked_hctx_of_envRead hrf
  have hsbf : vs[k].SharedBorrowLinked D Δ Γh Ω := hwf.sharedBorrowLinked_hctx_of_envRead hrf
  have hrcE : EnvRead Ω ⟨i, (Q ++ [.field k]) ++ P⟩
      (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ [] none φ₁) :=
    EnvRead.append hrf hrc
  have hmbf' : f'.MutBorrowLinked D Δ Γh Ω := hwP.mutBorrowLinked hmbf
    (Value.mutBorrowLinked_adt_any_m468A (hwf.mutBorrowLinked_hctx_of_envRead hrcE))
  have hsbf' : f'.SharedBorrowLinked D Δ Γh Ω := hwP.sharedBorrowLinked hsbf
    (Value.sharedBorrowLinked_adt_any_m468A (hwf.sharedBorrowLinked_hctx_of_envRead hrcE))
  have hmbK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).MutBorrowLinked
      D Δ Γh Ω := fun hr => by
    rcases Read.of_replaceFoldedField hk hr (fun _ _ _ _ _ _ _ _ _ h => by cases h) with
      ⟨Q', hQ'⟩ | ⟨R, hR⟩
    · exact hmbK hQ'
    · exact hmbf' hR
  have hsbK' : (Value.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ).SharedBorrowLinked
      D Δ Γh Ω := fun hr => by
    rcases Read.of_replaceFoldedField hk hr (fun _ _ _ _ _ _ _ _ _ h => by cases h) with
      ⟨Q', hQ'⟩ | ⟨R, hR⟩
    · exact hsbK hQ'
    · exact hsbf' hR
  have hmbOut : out.MutBorrowLinked D Δ Γh Ω :=
    hwK.mutBorrowLinked (hwf.mutBorrowLinked_hctx_of_envRead hrootRead) hmbK'
  have hsbOut : out.SharedBorrowLinked D Δ Γh Ω :=
    hwK.sharedBorrowLinked (hwf.sharedBorrowLinked_hctx_of_envRead hrootRead) hsbK'
  have hb := RetargetedBindings.updateNamed hwf hget rfl hs halOut hwfOut hmbOut hsbOut
    (Value.ACKept.of_anchors (hwK.anchors_of_anchors hrK
      (Value.anchors_setField hk (hwP.anchors_of_anchors hrc ⟨id, id⟩))))
  have hwf' := hb.wellFormedAndLive_of_hidden_eq hD (hwf.mono_allowDead)
  have hvv := Env.VariantsValid.update_of_hiddenWf_m637 hwf'.allLive hhw hget hb.hidden_eq
    (hwK.toBC_congr hrK hto)
  exact ⟨Reorg.single (DirectReorg.subtype rfl (hb.envSubtype (Env.frames_update _ _ _).symm)
      hwf'.allLive hvv),
    hwf', hb.borrowDepAcyclic hD hwf.toWellFormed hwf'.toWellFormed hacyc,
    hcc.update_subtype hl hs, Env.toBC_update_of_toBC hl (hwK.toBC_congr hrK hto),
    hb, hb.hidden_eq, hb.anchors_eq⟩

/-- A NUNFOLD inside the field `k` of a folded value read at `Q` keeps the unreserved loans. -/
theorem Write.resKept_nunfold_m468A {root out f' : Value} {Q P : PathElems} {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
    {T₁ : String} {n₁ : Nat} {cons₁ cons'₁ : Bool} {h₁ h'₁ : Option AdtHeader}
    {τs₁ : List BC.Ty} {vs₁ : List Value} {ηs₁ ηs'₁ : List Lifetime}
    {ζ₁ ζ'₁ : Option Lifetime} {φ₁ φ'₁ : Bool} (hk : k < vs.length)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hrc : Read vs[k] P (.adt T₁ n₁ cons₁ h₁ τs₁ vs₁ ηs₁ ζ₁ φ₁))
    (hwP : Write vs[k] P (.adt T₁ n₁ cons'₁ h'₁ τs₁ vs₁ ηs'₁ ζ'₁ φ'₁) f') :
    root.ResKept out := by
  have hget : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hwK' : Write (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P)
      (.adt T₁ n₁ cons'₁ h'₁ τs₁ vs₁ ηs'₁ ζ'₁ φ'₁)
      (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
    .fieldAdt rfl hget rfl rfl hwP
  have hrK' : Read (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P)
      (.adt T₁ n₁ cons₁ h₁ τs₁ vs₁ ηs₁ ζ₁ φ₁) := .fieldAdt rfl hget rfl hrc
  exact hwK.resKept_of fun r hr => by
    obtain rfl := hr.det hrK
    exact hwK'.resKept_of fun r' hr' x hx => by
      obtain rfl := hr'.det hrK'
      simpa [Value.resFalseLoans] using hx

/-- **NUNFOLD, retarget data**: a current-frame update (`Env.RetargetFacts.updateCur`). -/
theorem Env.RetargetFacts.nestedUnfoldStep_m468A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.NestedUnfoldStep_m468A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.RetargetFacts D Δ Γ Ω Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.anchors = Ω.anchors := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨hr, -, -, -, hto, hb, hh, ha⟩ :=
    h.reorg hwf hinv.hiddenWf hinv.borrowDepAcyclic hinv.closedCycles
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, h₁, τs₁, vs₁, φ₁,
    T_d₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, hcur, -, rfl⟩ := h
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := by
    simp [Value.IsContentContainer]
  have hwe : Write root (Q ++ [.field k]) f' out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl (.base rfl rfl)) hwK
  have hto' : out.toBC = root.toBC := Write.toBC_through hwe hrK hctK
  exact ⟨hr, Env.RetargetFacts.updateCur hinv.hiddenWf hinv.outerRevealedCovered hget hcur hb hh
    hto' (Write.resKept_nunfold_m468A hk hrK hwK hrc hwP), hto, ha⟩

/-- **NUNFOLD keeps the FKS-free part of `sim_inv`** (as
    `Env.NestedRaiseStep_m334I.simInvariantCore`). -/
theorem Env.NestedUnfoldStep_m468A.simInvariantCore {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {i : Nat} {Ω Ω' : Env} (hinv : Env.SimInvariantCore D Δ Γ Ω)
    (h : Env.NestedUnfoldStep_m468A D Δ Γ i Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantCore D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  obtain ⟨hr, hf, hto, ha⟩ := Env.RetargetFacts.nestedUnfoldStep_m468A hinv h
  exact ⟨hr, hf.simInvariantCore hinv, hto, hf.hidden, ha⟩

end BorrowCheck.LLBCA

end
