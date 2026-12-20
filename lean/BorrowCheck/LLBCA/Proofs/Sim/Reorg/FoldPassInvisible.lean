module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldHval
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF500
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassNorm
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldRelax
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.PathInversion
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Preservation.Preserve
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadRight
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF529d
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF533d

/-!
# #15 (b′): the invisible fold, P-RELAX then NORM (proof layer)

`reports/bc3-w2-kc2.md` (Task B), `reports/bc3-inv-fp1326-residues.md` §1.3. The pass's borrow lies,
along a structural path, in a field of a folded value `K`, itself in a field of a BC-visible
folded value `K₀` along a structural path. P-RELAX re-types `K`'s header to the instance `K'` of
`K₀`'s field type at `K` (data from `Env.pathInversion`, at `K₀`'s own index), after which NORM of
the borrow applies at `K'`'s own index (`Value.normReadyAlong_of_normOK`). No index-`∅` typing is
used. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Helpers -/

/-- Validity descends along a structural path of a BC type. -/
theorem _root_.BorrowCheck.BC.Ty.StructAt.allValid_foldPass {Γ : BC.LftCtx} {τ u : BC.Ty} {R : BC.PathElems}
    (h : BC.Ty.StructAt τ R u) (hv : BC.Ty.ValidLifetimes Γ τ) :
    BC.Ty.ValidLifetimes Γ u := by
  induction h with
  | nil => exact hv
  | box _ ih => exact ih (BC.Ty.ValidLifetimes_box.mp hv)
  | tuple hget _ ih =>
      exact ih (BC.Ty.ValidLifetimes_tuple.mp hv _ (List.mem_of_getElem? hget))
  | cons hget _ ih =>
      exact ih (BC.Ty.ValidLifetimes_cons.mp hv _ (List.mem_of_getElem? hget))
  | mutBorrow _ ih => exact ih (BC.Ty.ValidLifetimes_mutBorrow.mp hv).2.2

/-- A structural path is made of fields and dereferences. -/
theorem Value.StructAlong.fieldDeref_foldPass : ∀ {v : Value} {R : PathElems}, v.StructAlong R →
    ∀ e ∈ R, e = .deref ∨ ∃ i, e = .field i
  | _, [], _ => by simp
  | v, e :: R, h => by
      intro e' he'
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, -, hw⟩ := h
              rcases List.mem_cons.mp he' with rfl | hm
              · exact .inr ⟨i, rfl⟩
              · exact Value.StructAlong.fieldDeref_foldPass hw e' hm
          | _ => exact h.elim
      | box w =>
          cases e with
          | deref =>
              rcases List.mem_cons.mp he' with rfl | hm
              · exact .inl rfl
              · exact Value.StructAlong.fieldDeref_foldPass (v := w) h e' hm
          | _ => exact h.elim
      | mutBorrow _ _ _ _ _ w =>
          cases e with
          | deref =>
              rcases List.mem_cons.mp he' with rfl | hm
              · exact .inl rfl
              · exact Value.StructAlong.fieldDeref_foldPass (v := w) h e' hm
          | _ => exact h.elim
      | adt T n cons h' τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨w, -, hw⟩ := h
                  rcases List.mem_cons.mp he' with rfl | hm
                  · exact .inr ⟨i, rfl⟩
                  · exact Value.StructAlong.fieldDeref_foldPass hw e' hm
              | _ => exact h.elim
          | false =>
              cases e with
              | _ => exact h.elim
      | _ =>
          cases e with
          | _ => exact h.elim

/-- `NormIdxOK` is kept by the index along a path of fields and dereferences (fields keep the
    index, borrow dereferences filter it). -/
theorem Value.alphaAt_normIdxOK_fieldDeref_foldPass {Θ₀ : BC.LftCtx} {a : Lifetime} :
    ∀ (R : PathElems) {v : Value} {Α : BC.LftSet}, (∀ e ∈ R, e = .deref ∨ ∃ i, e = .field i) →
      BC.NormIdxOK Θ₀ a Α → BC.NormIdxOK Θ₀ a (Value.alphaAt Θ₀ Α v R)
  | [], v, Α, _, h => by
      cases v with
      | _ => simpa only [Value.alphaAt] using h
  | e :: R, v, Α, hR, h => by
      have hR' : ∀ e ∈ R, e = .deref ∨ ∃ i, e = .field i := fun e he => hR e (List.mem_cons_of_mem _ he)
      rcases hR e List.mem_cons_self with rfl | ⟨i, rfl⟩
      · cases v with
        | box w => simpa only [Value.alphaAt] using Value.alphaAt_normIdxOK_fieldDeref_foldPass R hR' h
        | mutBorrow _ α₀ _ _ _ w =>
            simpa only [Value.alphaAt] using Value.alphaAt_normIdxOK_fieldDeref_foldPass R hR'
              (h.filterLe (BC.CtxBelow.refl Θ₀) (some α₀))
        | pinnedMutBorrow _ α₀ _ _ _ _ w =>
            simpa only [Value.alphaAt] using Value.alphaAt_normIdxOK_fieldDeref_foldPass R hR'
              (h.filterLe (BC.CtxBelow.refl Θ₀) (some α₀))
        | _ => simpa only [Value.alphaAt] using h
      · cases v with
        | tuple vs =>
            simp only [Value.alphaAt]
            split
            · exact Value.alphaAt_normIdxOK_fieldDeref_foldPass R hR' h
            · exact h
        | adt T n cons h' τs vs ηs ζ φ =>
            simp only [Value.alphaAt]
            split
            · exact Value.alphaAt_normIdxOK_fieldDeref_foldPass R hR' h
            · exact h
        | variants T n τs vs V =>
            simp only [Value.alphaAt]
            split
            · exact Value.alphaAt_normIdxOK_fieldDeref_foldPass R hR' h
            · exact h
        | _ => simpa only [Value.alphaAt] using h

/-- `LftVar.ofOpt` is injective. -/
theorem BC.LftVar.ofOpt_injective_foldPass : Function.Injective BC.LftVar.ofOpt := by
  intro a b h
  simpa only [BC.LftVar.toFree?_ofOpt] using congrArg BC.LftVar.toFree? h

/-- **The data of P-RELAX from a trans-free subtyping between two headers of the same ADT**
    (Subtype-Refl or Subtype-Adt): the premises of `Env.RelaxStepAtDepthF`; or the proof-only
    structure round trip (`adtStructAdt`: one constructor, no existential), which gives none. -/
theorem BC.SubtypeTF.relaxData_foldPass {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {T : String} {T_d : BC.TypeDecl} {αs αs' : List (Option Lifetime)}
    {τs τs' : List BC.Ty} (hT : D.HasTypeDecl T T_d) (hτwf : ∀ v ∈ τs, v.WellFormed D Δ)
    (h : BC.SubtypeTF D Δ Γ Α (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs'.map BC.LftVar.ofOpt) τs')) :
    (∃ (hlen : αs.length = αs'.length) (hlenτ : τs.length = τs'.length),
      (∀ j (hj : j < αs.length), BC.LftComp Γ (T_d.lftVariance j) αs[j] (αs'[j]'(hlen ▸ hj))) ∧
      (∀ j (hj : j < τs.length), BC.SubtypeMV D Δ Γ (T_d.adtMode j .regular)
        (T_d.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
      (∀ v ∈ τs', v.WellFormed D Δ)) ∨
    (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = [] ∧ αs.length = αs'.length ∧
      ∃ (hlenτ : τs.length = τs'.length),
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
      (∀ v ∈ τs', v.WellFormed D Δ) ∧
      ∀ k (hk : k < (T_d.fieldTypes 0 αs τs).length),
        BC.SubtypeTF D Δ Γ Α (T_d.fieldTypes 0 αs τs)[k]
          ((T_d.fieldTypes 0 αs' τs')[k]'(by
            simpa only [BC.TypeDecl.fieldTypes_eq_substDecl, BC.TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] using hk))) := by
  have hinj := List.map_injective_iff.mpr BC.LftVar.ofOpt_injective_foldPass
  cases h with
  | refl he =>
      simp only [BC.Ty.adt.injEq, true_and] at he
      obtain ⟨hα, rfl⟩ := he
      obtain rfl := hinj hα
      exact .inl ⟨rfl, rfl, fun _ _ => BC.LftComp.refl_self, fun _ _ => BC.SubtypeMV.refl_self,
        fun _ _ => BC.Compat.reflOld rfl, hτwf⟩
  | adt h0 h1 hd hlenα hα hlenτ hτ hfn hwf' hwf =>
      simp only [BC.Ty.adt.injEq] at h0 h1
      obtain ⟨rfl, hα0, rfl⟩ := h0
      obtain ⟨-, hα1, rfl⟩ := h1
      obtain rfl := hinj hα0
      obtain rfl := hinj hα1
      cases hT.unique hd
      have hMV : ∀ j (hj : j < τs.length), BC.SubtypeMV D Δ Γ (T_d.adtMode j .regular)
          (T_d.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj)) := by
        intro j hj
        unfold BC.TypeDecl.adtMode
        split
        · exact hfn j hj ‹_›
        · exact (hτ j hj).toSubtypeV
      refine .inl ⟨hlenα, hlenτ, hα, hMV, fun j hj => ?_, fun v hv => ?_⟩
      · have hw := hwf j hj
        have hw' := hwf' j (hlenτ ▸ hj)
        exact (BC.Compat.iff_shape hw.toL hw'.toL hw.closed hw'.closed).mpr (hMV j hj).toShape
      · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
        exact hwf' j hj
  | adtStructAdt _ h0 h1 hd hone hex hlα hlα' hlenτ hcτ hwf' hfs =>
      simp only [BC.Ty.adt.injEq] at h0 h1
      obtain ⟨rfl, hα0, rfl⟩ := h0
      obtain ⟨-, hα1, rfl⟩ := h1
      obtain rfl := hinj hα0
      obtain rfl := hinj hα1
      cases hT.unique hd
      refine .inr ⟨hone, hex, hlα.trans hlα'.symm, hlenτ, hcτ, fun v hv => ?_, hfs⟩
      obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hv
      exact hwf' j hj
  | _ => simp_all

/-! ### The frame of a header rewrite -/

/-- A rewrite of a node keeping its children keeps the reads strictly below it. -/
theorem Write.read_below_foldPass {root out K K' x : Value} {P S : PathElems}
    (hr : Read root P K) (hw : Write root P K' out) (hch : ∀ e, K'.childAt e = K.childAt e)
    (hS : S ≠ []) (hx : Read root (P ++ S) x) : Read out (P ++ S) x := by
  obtain ⟨y, hy, hyx⟩ := Read.split hx
  cases Read.det hy hr
  obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hS
  obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hyx
  exact Read.append hw.readback (Read.cons_iff.mpr ⟨c, (hch e).trans hc, hcr⟩)

/-- A rewrite of a node keeping its children and its pin blocking keeps the pinnable paths. -/
theorem Write.pinnableAlong_header_foldPass {H : Lifetime → Prop} {root out K K' : Value}
    {P S₀ : PathElems} (hr : Read root P K) (hw : Write root P K' out)
    (hch : ∀ e, K'.childAt e = K.childAt e) (hpb : K'.PinBlocks H → K.PinBlocks H)
    (hp : root.PinnableAlong H (P ++ S₀)) : out.PinnableAlong H (P ++ S₀) := by
  intro P₁ e P₂ y hsplit hy hb
  rcases Write.read_cases hw hy with ⟨-, h⟩ | ⟨S, rfl, hn⟩ | ⟨S, -, hS, old, hold, hwo⟩
  · exact hp P₁ e P₂ y hsplit h hb
  · cases S with
    | nil =>
        cases Read.det hn (.base rfl rfl)
        rw [List.append_nil] at hsplit
        exact hp P e P₂ K hsplit hr (hpb hb)
    | cons e' S' =>
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hn
        exact hp _ e P₂ y hsplit
          (Read.append hr (Read.cons_iff.mpr ⟨c, (hch e').symm.trans hc, hcr⟩)) hb
  · obtain ⟨e', S', rfl⟩ := List.exists_cons_of_ne_nil hS
    exact hp P₁ e P₂ old hsplit hold ((Write.pinBlocks_iff hwo).mp hb)

/-- **No lifetime of a folded value's declared field type is bad** for the pass's NORM, when
    none of the folded value's BC lifetimes is and it is unanchored: a lifetime of the field type
    is a header lifetime, a type-argument lifetime (both BC lifetimes of the header) or an
    existential (`Env.foldPass_existential_not_normBad`). -/
theorem Env.foldPass_fieldType_not_normBad {Γ : BC.LftCtx} {γs : List Lifetime} {Ω : Env}
    (hh : HideCtx Γ γs) (hhw : Env.HiddenWf (hideBase Γ γs) Ω)
    (hup : Env.UpWf (hideBase Γ γs) Ω) (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    {α₀ a : Lifetime}
    (hAr : α₀ ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ α₀)
    (hnp : ¬ Ω.ProtAfterHide Γ γs α₀)
    (haα : BC.LftLe (Env.hctx (hideBase Γ γs) Ω) (some a) (some α₀))
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} (hfolds : (ηs, none) ∈ Ω.folds)
    (hK : ∀ y ∈ (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).toBC.lifetimes,
      ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y))
    {T_d : BC.TypeDecl} {k : Nat} (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) :
    ∀ y ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes,
      ¬ BC.NormBad (Env.hctx (hideBase Γ γs) Ω) a (some y) := by
  intro y hy
  rcases BC.TypeDecl.mem_fieldTypes_lifetimes (List.getElem?_eq_getElem hk) hy with
    hαs | hηs | ⟨v, hv, hyv⟩
  · refine hK y ?_
    simp only [Value.toBC, BC.Ty.lifetimes]
    refine Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ?_))
    exact ⟨_, List.mem_flatMap.mpr ⟨some y, hαs, List.mem_singleton_self _⟩,
      by simp [BC.LftVar.toFree?]⟩
  · obtain ⟨y', hy', he⟩ := List.mem_map.mp hηs
    cases he
    exact Env.foldPass_existential_not_normBad hh hhw hup hγ_up hAr hnp haα hfolds hy'
  · refine hK y ?_
    simp only [Value.toBC, BC.Ty.lifetimes]
    exact Finset.mem_union_right _ (BC.List.mem_foldl_union_lifetimes hv _ hyv)

/-! ### The residue -/

/-- Proof-only: **the shape of #15 (b′)** (the invisible fold, current frame, structural): the
    pass's borrow at `π_b` lies, along a structural path `Q`, in the field `k` of a folded value
    `K` which is itself invisible: it lies, along a structural path `R`, in the field `k₀` of a
    BC-visible folded value `K₀` (read at `Q₀`, `root` visible along `Q₀`). The binding is in the
    current frame and is not the one the Reorg-Fold writes; `K₀`'s declared field type has, at `R`,
    an instance `K'` of `K`'s ADT (`K'` is `K` with its header `(αs, τs)` replaced by
    `(αs', τs')`), and the field type of `K'` has, at `Q`, a mutable borrow. -/
def Env.FoldPassInvisibleFold (D : BC.DeclCtx) (Ω : Env) (π : BC.Path) (x : String) (root : Value)
    (π_b : Path) : Prop :=
  π_b.pos < Ω.curFrame.bindings.length ∧ (∀ τ₀, Ω.toBC.bindings[π.pos]? ≠ some (x, τ₀)) ∧
  ∃ (Q₀ R Q : PathElems) (k₀ k : Nat) (T₀ : String) (n₀ : Nat) (αs₀ : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs₀ : List BC.Ty) (vs₀ : List Value) (ηs₀ : List Lifetime) (φ₀ : Bool)
    (f₀ : Value) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (f : Value),
    π_b.projs = Q₀ ++ .field k₀ :: (R ++ .field k :: Q) ∧
    Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀) ∧ root.VisibleAlong Q₀ ∧
    vs₀[k₀]? = some f₀ ∧ f₀.StructAlong R ∧
    Read f₀ R (.adt T n false (some (αs, θ)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
    f.StructAlong Q ∧
    ∀ T_d₀, D.HasTypeDecl T₀ T_d₀ →
      ∀ (hk₀ : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        ∃ (αs' : List (Option Lifetime)) (τs' : List BC.Ty),
          BC.Ty.StructAt (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] (PathElems.toBCS R)
            (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).toBC ∧
          ∀ T_d, D.HasTypeDecl T T_d →
            ∀ (hk : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length),
              ∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
                BC.Ty.StructAt (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k]
                  (PathElems.toBCS Q) (.mutBorrow β τ'_p τ'_c)

/-- **#15 (b′), the invisible fold, current frame**: in the shape
    `Env.FoldPassInvisibleFold`, P-RELAX of `K`'s header to the instance `K'` of `K₀`'s field type
    is a step after which NORM of the pass's borrow applies directly — the premise of the `hrn`
    branch of `fold_pass_residual`. No index-`∅` typing is used (`Env.pathInversion` at `K₀`'s own
    index; NORM at `K'`'s own index, `Value.normReadyAlong_of_normOK`).
    1. *Relax data*: `Env.pathInversion` gives `K.toBC ≤ K'.toBC` (trans-free); Subtype-Refl /
       Subtype-Adt give the variance premises (`BC.SubtypeTF.relaxData_foldPass`); `αs'`, `τs'` are
       valid (`BC.TypeDecl.fieldTypes_allLive`, `BC.Ty.StructAt.allValid_foldPass`); the field
       re-check is the inversion's congruence at `Refl`.
    2. *NORM after relax*: the header write keeps the reads below `K`, pinnability and the hidden
       context (`Write.read_below_foldPass`, `Write.pinnableAlong_header_foldPass`); the index at
       `K'` is safe (`Value.alphaAt_normIdxOK_visible` on `K₀`, kept along `R`,
       `Value.alphaAt_normIdxOK_fieldDeref_foldPass`); the region of `K'`'s field type is a
       lifetime of `K₀`'s BC view, or an existential of `K₀` or `K`: not bad.
    3. *Structure round trip* (`BC.SubtypeTF.adtStructAdt`: one constructor, no existential): the
       relax uses the header subtyping and the field-wise subtyping directly
       (`Env.RelaxHeaderData`, second disjunct; `Subtype.relaxFoldedHeaderStruct`), lifted from the
       BC index to `K`'s own (`Value.alphaS_le_alphaAt_foldPass`: views are below initial
       lifetimes).
    Round m4 (#29 of `reports/bc3-inv-deadright.md`, FALSE as stated): when `K₀`'s field typing
    crosses, along `R`, a mutable borrow related only by Subtype-MutableBorrow-Dead-Right, there is
    no relax data (the field below the crossing is unconstrained); that borrow is rewritten into a
    dead borrow instead (DEAD-RIGHT-F, second outcome). Likewise, after the relax, NORM is replaced
    by DEAD-RIGHT-F when `K'`'s field typing crosses or reaches the pass's borrow only by
    Dead-Right (`Value.normReadyAlong_of_normOK`'s second outcome). -/
theorem fold_pass_invisibleFold_relax {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {γs : List Lifetime} (hh : HideCtx Γ γs) {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hγ_up : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs)
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    (hAr : ∀ a, A a → a ∈ γs ∨ ∃ γ ∈ γs, Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a)
    {π : BC.Path} {τ' : BC.Ty} {σ : SymbolicId → SymbolicId} (hval : Env.FoldHval Γ γs π τ' σ Ω)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hnv : ¬ Ω.VisiblePath π_b)
    (hpin : Ω.PinnablePath α₀ π_b) (hα : α ≠ none)
    (hshape : Env.FoldPassInvisibleFold D Ω π x root π_b) :
    (∃ i Ω₁, i < Ω.curFrame.bindings.length ∧
      Env.RelaxStepAtDepthF D Δ (hideBase Γ γs) i Ω Ω₁ ∧
      (Env.RelaxStepGoodS_m529B D Δ (hideBase Γ γs) π_b Ω Ω₁ ∨ Env.UnfoldCand_m533B D Ω) ∧
      ∃ x₁ root₁, Ω₁.bindings[π_b.pos]? = some (.named x₁, root₁) ∧
        Read root₁ π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ root₁.PinAlong π_b.projs ∧
        ¬ Ω₁.VisiblePath π_b ∧ Ω₁.PinnablePath α₀ π_b ∧
        (root₁.NormReadyAlong D Δ (Env.hctx (hideBase Γ γs) Ω₁)
          (fun a => Ω₁.curFrame.bindings.length ≤ π_b.pos → a ∈ (hideBase Γ γs).frozen ∨
            a ∈ Ω₁.hidden) π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∨
          ∃ Ω₂, Env.FoldDeadRightStep D Δ (hideBase Γ γs) Ω₁ Ω₂ ∧
            (Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω₁ →
              Env.DRAtEmptyAt_m500A D Δ (hideBase Γ γs) Ω₁ π_b.pos))) ∨
      ∃ Ω₁, Env.FoldDeadRightStep D Δ (hideBase Γ γs) Ω Ω₁ ∧
        (Env.FoldedFieldsAtEmpty D Δ (hideBase Γ γs) [] Ω →
          Env.DRAtEmptyAt_m500A D Δ (hideBase Γ γs) Ω π_b.pos) := by
  obtain ⟨hcur, hnw, Q₀, R, Q, k₀, k, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, f₀, T, n, αs, θ, τs,
    vs, ηs, φ, f, hP, hK₀, hvQ₀, hf₀, hR, hK, hf, hQ, hτ⟩ := hshape
  obtain ⟨a, rfl⟩ := Option.ne_none_iff_exists'.mp hα
  obtain ⟨hk₀, rfl⟩ := List.getElem?_eq_some_iff.mp hf₀
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hwfR := hwf.bindingsWf _ hmemΩ
  have hP' : π_b.projs = (Q₀ ++ .field k₀ :: R) ++ (.field k :: Q) := by simp [hP]
  have hrK : Read root (Q₀ ++ .field k₀ :: R) (.adt T n false (some (αs, θ)) τs vs ηs none φ) :=
    hK₀.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl hK)
  have hpa' := hpa
  rw [hP'] at hpa'
  have hspK := Value.PinAlong.foldedSpine _ (Value.PinAlong.prefix_of_append _ hpa')
  have hspK₀ : root.FoldedSpineAlong Q₀ := by
    rw [hP] at hpa
    exact Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa)
  have hbot : PathElem.bot ∉ Q₀ := by
    rw [hP] at hpa
    exact fun hb => hpa.bot_not_mem (List.mem_append_left _ hb)
  -- the declarations and well-formedness of `K₀` and `K`
  have hwfK₀ := Value.WellFormed.read_at_spine hK₀ hwfR hspK₀
  have hwfK := Value.WellFormed.read_at_spine hrK hwfR hspK
  obtain ⟨T_d₀, hT₀, -, -, -, -, -, -, hlen₀, -, -, -, -⟩ := id hwfK₀
  obtain ⟨T_d, hT, -, -, -, hnK, -, hc2K, -, -, -, -, hτwf⟩ := id hwfK
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some] at hlen₀
  have hk₀' : k₀ < (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length := hlen₀ ▸ hk₀
  obtain ⟨αs', τs', hst', hτQ'⟩ := hτ T_d₀ hT₀ hk₀'
  obtain ⟨-, -, -, hinvp⟩ := Env.pathInversion hD hhw hget hwfR hbot hK₀ hT₀ hk₀ hk₀' hR hK
  rcases hinvp with ⟨τu, hst, hsub, hc⟩ | ⟨Q₁, e, Q₂, τ₁, hQe, hst, hn⟩ | hdr
  rotate_left
  · rw [hQe] at hst'
    exact absurd (hst'.prefix_structHead hst) hn
  · obtain ⟨o, hdrs⟩ := Env.FoldDeadRightStep.of_deadRightAlong hwf hhw hcur hget hspK₀ hK₀ hk₀ hR
      hT₀ hk₀' hdr
    /- round m509B: the crossing is a Dead-Right crossing at `∅` too (the R10.3 alternative) -/
    refine .inr ⟨_, hdrs, fun _ => ⟨x, root, Q₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, k₀, hk₀, R,
      T_d₀, hT₀, hk₀', hget, hspK₀, hK₀, hR, ?_⟩⟩
    obtain ⟨Q₁, Q₂, α', β, τ_p', τ_c', τ'_p, τ'_c, hQ, hσ₁, hτ₁, hd, hn⟩ := hdr
    refine ⟨Q₁, Q₂, α', β, τ_p', τ_c', τ'_p, τ'_c, hQ, hσ₁, hτ₁, ?_⟩
    rw [BC.Ty.alphaS_empty]
    refine ⟨hd, fun ⟨hge, hp, hc, hw⟩ => hn ⟨hge, hp, ?_, hw⟩⟩
    rw [BC.LftSet.filterLe_empty] at hc
    exact hc.of_empty_alpha
  cases hst.det hst'
  simp only [Value.toBC, List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap] at hsub
  set Γh := Env.hctx (hideBase Γ γs) Ω with hΓh
  have hdata : Env.RelaxHeaderData D Δ Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs₀[k₀] R)
      T T_d n αs αs' τs τs' ηs := by
    rcases BC.SubtypeTF.relaxData_foldPass hT hτwf hsub with
      ⟨hlen, hlenτ, hαc, hMV, hcτ, hτ'wf⟩ | ⟨hone, hex, hlen, hlenτ, hcτ, hτ'wf, hfs⟩
    · exact .inl ⟨hlen, hlenτ, hαc, hMV, hcτ, hτ'wf⟩
    · -- the structure round trip: `n = 0`, no existential; lift the index to `K`'s own
      obtain rfl : n = 0 := by omega
      obtain ⟨hηl, -, -⟩ := hc2K rfl
      rw [hex] at hηl
      obtain rfl : ηs = [] := List.length_eq_zero_iff.mp hηl
      have hview : ∀ R₁ R₂ ℓ' α₀' α' τ_p_0' τ_p' w', R = R₁ ++ .deref :: R₂ →
          Read vs₀[k₀] R₁ (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w') → BC.LftLe Γh α' (some α₀') :=
        fun R₁ _ ℓ' α₀' α' τ_p_0' τ_p' w' _ hr₁ => hwf.toWellFormed.view_le_init
          (EnvRead.base (π := ⟨π_b.pos, Q₀ ++ .field k₀ :: R₁⟩) hl
            (hK₀.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl hr₁)))
      have hle := Value.alphaS_le_alphaAt_foldPass (Α := Value.alphaAt Γh ∅ root Q₀)
        (Α' := Value.alphaAt Γh ∅ root Q₀) R hR hview (fun β hβ => ⟨β, hβ, .reflOld rfl⟩)
      refine .inr ⟨hlen, hlenτ, hcτ, hτ'wf,
        hsub.toSubtype.retarget_alpha fun β hβ => .inr (hle β hβ),
        fun k' hk' => by
          have he := BC.TypeDecl.fieldTypesExists_replicate_none T_d 0 αs τs 0
          have he' := BC.TypeDecl.fieldTypesExists_replicate_none T_d 0 αs' τs' 0
          simp only [List.replicate_zero] at he he'
          simp only [List.map_nil, he, he']
          exact (hfs k' (he ▸ hk')).toSubtype.retarget_alpha fun β hβ => .inr (hle β hβ)⟩
  -- the writes
  obtain ⟨f₀', hwP⟩ := read_write_exists hK (.adt T n false (some (αs', θ)) τs' vs ηs none φ)
  obtain ⟨out, hwK⟩ := read_write_exists hK₀
    (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀)
  have hwAll : Write root (Q₀ ++ .field k₀ :: R)
      (.adt T n false (some (αs', θ)) τs' vs ηs none φ) out :=
    Write.append hK₀ (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl rfl hwP) hwK
  -- validity of the new header
  have hal₀ : Value.AllValidLifetimes Γh (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀) :=
    hwf.allLive_read_hctx (.base (π := ⟨π_b.pos, Q₀⟩) hl hK₀)
  obtain ⟨hαs₀, hτs₀, -, -, -⟩ := hal₀
  have hηs₀ : ∀ γ ∈ ηs₀.map some, BC.LftLiveOpt Γh γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨π_b.pos, Q₀⟩) hl hK₀).hidden_subset η (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs₀ hτs₀ n₀
    (fun γ hγ => (hηs₀ γ hγ).valid) (List.getElem_mem hk₀')
  have hK'v := hst'.allValid_foldPass hτf
  simp only [Value.toBC, List.bind_eq_flatMap, List.pure_def, ← List.map_eq_flatMap] at hK'v
  obtain ⟨hα'v, hτ'v⟩ := BC.Ty.ValidLifetimes_adt.mp hK'v
  have hlive' : ∀ a ∈ αs', BC.LftValid Γh a := by
    intro a' ha'
    exact BC.LftValidV_ofOpt.mp (hα'v _ (List.mem_map_of_mem ha'))
  have hcwfK : (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).WellFormed D Δ Γh
      (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) vs₀[k₀] R) := by
    have h := hwfK
    rw [Value.alphaAt_append hK₀] at h
    simpa only [Value.alphaAt, List.getElem?_eq_getElem hk₀] using h
  have hreK : ∀ T_d', D.HasTypeDecl T₀ T_d' →
      ∀ (hk' : k₀ < (T_d'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        BC.Subtype D Δ.toBC (Γh.killOpt none) (Value.alphaAt Γh ∅ root Q₀) f₀'.toBC
          (T_d'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] := by
    intro T_d' hT' hk'
    cases hT'.unique hT₀
    have hrep := Write.toBC_replaceAt_struct R hR hK hwP
    have hkill : Γh.killOpt none = Γh := BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
    rw [hkill]
    exact (hc _ _ hrep (.refl rfl)).toSubtype
  have hrelax : Env.RelaxStepAtDepthF D Δ (hideBase Γ γs) π_b.pos Ω (Ω.update π_b.pos out) :=
    ⟨x, root, out, Q₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, none, φ₀, k₀, hk₀, R, T, n, αs, αs',
      θ, τs, τs', vs, ηs, φ, T_d, f₀', hget, hspK₀, hK₀, hwK, hwfK₀,
      hR.loanSpine, hK, hwP, hT, hdata, hlive', hτ'v,
      fun h => absurd h (Nat.not_le.mpr hcur), hcwfK, hreK, rfl⟩
  /- round m529B: the data of a carried P-RELAX, or (round m533B) a NUNFOLD candidate -/
  have hgood : Env.RelaxStepGoodS_m529B D Δ (hideBase Γ γs) π_b Ω (Ω.update π_b.pos out) ∨
      Env.UnfoldCand_m533B D Ω := by
    by_cases hns : T_d.NonStruct_m529B
    · exact .inl ⟨x, root, out, Q₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, none, φ₀, k₀, hk₀, R,
        .field k :: Q, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, T_d, f₀', hget, hspK₀, hK₀, hwK, hR,
        hP, hK, hwP, hT, hns, hdata, hcwfK, hreK, rfl⟩
    · /- round m533B: the struct shape is a NUNFOLD candidate (vacuous under R10.3 for the pass) -/
      exact .inr (Env.UnfoldCand_m533B.of_struct hhw hk₀ hcur hget hspK₀ hK₀ hR.loanSpine hK hcwfK
        hT hns)
  -- the relaxed environment
  obtain ⟨-, hinv₁, -, hhid₁, hanc₁⟩ := (hrelax.toLeaf hD).simInvariant_cur hinv hcur
  obtain ⟨hKeq, hchain⟩ := Env.FoldPassCarry.hctx_chain_eq (Γ₀ := hideBase Γ γs) hhid₁
    (fun q => by rw [hanc₁])
  have hcons₁ : Env.consAnonList [] (Ω.update π_b.pos out) = Ω.update π_b.pos out := by
    simp [Env.consAnonList]
  have hwf₁ : Env.WellFormedAndLive D Δ (hideBase Γ γs) (Ω.update π_b.pos out) :=
    hcons₁ ▸ hinv₁.core.wellFormedAndLive
  have hget₁ : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π_b.pos out hget]
    simp [(List.getElem?_eq_some_iff.mp hget).1]
  have hch : ∀ e, (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).childAt e =
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).childAt e := fun e => by
    cases e with
    | _ => rfl
  have hrr₁ : Read out π_b.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
    rw [hP'] at hrr ⊢
    exact Write.read_below_foldPass hrK hwAll hch (by simp) hrr
  have hpin₁ : (Ω.update π_b.pos out).PinnablePath α₀ π_b := by
    obtain ⟨x', root', hget', hpa₀⟩ := hpin
    rw [hget] at hget'
    cases hget'
    refine ⟨x, out, hget₁, ?_⟩
    have hpa₀' : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π_b.projs := hpa₀
    rw [hP'] at hpa₀' ⊢
    have h := Write.pinnableAlong_header_foldPass hrK hwAll hch id hpa₀'
    intro P₁ e P₂ y hs hy hb
    refine h P₁ e P₂ y hs hy ?_
    simpa only [hchain] using hb
  have hpa₁ : out.PinAlong π_b.projs := by
    obtain ⟨_, _, hg, hpp⟩ := hpin₁
    rw [hget₁] at hg
    cases hg
    exact Value.PinnableAlong.pinAlong hrr₁ hpp hpa.var_not_mem
  have hrK₀₁ : Read out Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀) :=
    hwK.readback
  have hnv₁ : ¬ (Ω.update π_b.pos out).VisiblePath π_b := by
    have hl₁ : (Ω.update π_b.pos out).lookup π_b.pos = some out := Env.lookup_update_self hl
    have h := Call.Env.not_visiblePath_field (E := Ω.update π_b.pos out) (p := π_b.pos) (Q := Q₀)
      (.base hl₁ hrK₀₁) k₀ (R ++ .field k :: Q)
    obtain ⟨pos, projs⟩ := π_b
    simp only at hP
    subst hP
    exact h
  refine .inl ⟨π_b.pos, _, hcur, hrelax, hgood, x, out, hget₁, hrr₁, hpa₁, hnv₁, hpin₁, ?_⟩
  rw [hKeq]
  -- NORM at `K'`'s own index
  have hup : Env.UpWf (hideBase Γ γs) Ω := hcons ▸ hinv.upWf
  have hα₀ : Env.FoldHidden γs Ω α₀ := hAh α₀ hA
  have haα : BC.LftLe Γh (some a) (some α₀) := hwf.toWellFormed.view_le_init (.base hl hrr)
  have hroot : ∀ y ∈ root.toBC.lifetimes, y ∈ (Γ.kill γs.toFinset).live := by
    have hmem : (BC.Binder.named x, root) ∈ Ω.curFrame.bindings :=
      List.mem_of_getElem? (by rw [Env.curFrame_bindings_getElem? hcur]; exact hget)
    exact fun y hy => BC.Ty.ValidLifetimes.live_of_mem _
      (hval.allValid_of_mem (Env.mem_toBC_of_mem_curFrame hmem) hnw) hy
  let Ξ_root : BC.LftCtx :=
    { live := root.toBC.lifetimes, frozen := ∅, constraints := ∅,
      frozenLive := fun _ h => (Finset.notMem_empty _ h).elim,
      liveValid := fun _ h => (Finset.notMem_empty _ h).elim }
  have hlive : ∀ y ∈ Ξ_root.live, ¬ BC.NormBad Γh a (some y) := by
    intro y hy
    obtain ⟨hyΓ, hyγ⟩ := hh.mem_kill_live.mp (hroot y hy)
    refine Env.foldPass_not_normBad_of_le hh hhw hup hγ_up hα₀ hnp haα
      ⟨some y, .reflOld rfl, ?_⟩
    rintro y' hy' (hγ' | hh' | ⟨c, hc, hle⟩)
    · cases hy'
      exact hyγ hγ'
    · cases hy'
      exact hhw.not_live y hh' (hh.base_live.mpr hyΓ)
    · cases hy'
      rcases Finset.mem_union.mp hc with hc | hc
      · exact hup.2.1 c hc y hle x root hmemΩ hy
      · exact hU_vis c hc y hle x root hmemΩ hy
  have hfolds₀ : (ηs₀, none) ∈ Ω.folds := EnvRead.mem_folds (π := ⟨π_b.pos, Q₀⟩) (.base hl hK₀)
  have hfoldsK : (ηs, none) ∈ Ω.folds :=
    EnvRead.mem_folds (π := ⟨π_b.pos, Q₀ ++ .field k₀ :: R⟩) (.base hl hrK)
  have hK₀lf : ∀ y ∈ (Value.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀).toBC.lifetimes,
      ¬ BC.NormBad Γh a (some y) := fun y hy =>
    hlive y (Read.toBC_lifetimes_subset hK₀ hvQ₀ hy)
  have hupper : ∀ y ∈ (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).toBC.lifetimes,
      ¬ BC.NormBad Γh a (some y) := fun y hy =>
    Env.foldPass_fieldType_not_normBad hh hhw hup hγ_up (hAr α₀ hA) hnp haα hfolds₀ hK₀lf hk₀'
      y (BC.Ty.StructAt.lifetimes_subset hst' hy)
  have hΑ : BC.NormIdxOK Γh a (Value.alphaAt Γh ∅ out (Q₀ ++ .field k₀ :: R)) := by
    rw [Value.alphaAt_append hrK₀₁]
    simp only [Value.alphaAt, List.getElem?_set_self hk₀]
    refine Value.alphaAt_normIdxOK_fieldDeref_foldPass R hR.fieldDeref_foldPass ?_
    have hnp' : ¬ (Q₀ ++ .field k₀ :: R) <+: Q₀ := fun h => by
      have := h.length_le
      simp only [List.length_append, List.length_cons] at this
      omega
    rw [Value.alphaAt_write hwAll hnp']
    exact Value.alphaAt_normIdxOK_visible (Ξ := Ξ_root) hlive Q₀ hvQ₀ (fun _ h => h)
      BC.NormIdxOK.empty
  have hwfR₁ : out.WellFormed D Δ Γh ∅ := by
    have h := hwf₁.bindingsWf _ (List.mem_of_getElem? hget₁)
    rw [hKeq] at h
    exact h
  refine (Value.normReadyAlong_of_normOK hD hwfR₁ hpa₁ hrr₁ hP' hwAll.readback hf hQ hΑ ?_).imp
    id fun ⟨hQd, T_d', hT', hk', hdr'⟩ => ?_
  rotate_left
  · obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
    have hhw₁ : Env.HiddenWf (hideBase Γ γs) (Ω.update π_b.pos out) := hcons₁ ▸ hinv₁.hiddenWf
    have hcur₁ : π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length := by
      rw [Env.curFrame_bindings_length_update]
      exact hcur
    have hpa₁' := hpa₁
    rw [hP'] at hpa₁'
    have hkill : Γh.killOpt none = Γh := BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
    rw [hkill, hΓh, ← hKeq] at hdr'
    have hQs₁ := Value.PinAlong.foldedSpine _ (Value.PinAlong.prefix_of_append _ hpa₁')
    obtain ⟨o, hdrs⟩ := Env.FoldDeadRightStep.of_deadRightAlong hwf₁ hhw₁ hcur₁ hget₁ hQs₁
      hwAll.readback hk hQd hT' hk' hdr'
    /- round m529B: the crossing is a Dead-Right crossing at `∅` too (an R10.3 alternative) -/
    refine ⟨_, hdrs, fun _ => ⟨x, out, Q₀ ++ .field k₀ :: R, T, n, αs', θ, τs', vs, ηs, φ, k, hk, _,
      T_d', hT', hk', hget₁, hQs₁, hwAll.readback, hQd, ?_⟩⟩
    obtain ⟨Q₁, Q₂, α', β, τ_p', τ_c', τ'_p, τ'_c, hQ, hσ₁, hτ₁, hd, hn⟩ := hdr'
    refine ⟨Q₁, Q₂, α', β, τ_p', τ_c', τ'_p, τ'_c, hQ, hσ₁, hτ₁, ?_⟩
    rw [BC.Ty.alphaS_empty]
    refine ⟨hd, fun ⟨hge, hp, hc, hw⟩ => hn ⟨hge, hp, ?_, hw⟩⟩
    rw [BC.LftSet.filterLe_empty] at hc
    exact hc.of_empty_alpha
  intro T_d' hT' hk'
  obtain ⟨β, τ'_p, τ'_c, hstβ⟩ := hτQ' T_d' hT' hk'
  refine ⟨β, τ'_p, τ'_c, hstβ, fun y hy => ?_⟩
  subst hy
  refine Env.foldPass_fieldType_not_normBad hh hhw hup hγ_up (hAr α₀ hA) hnp haα hfoldsK hupper hk' y ?_
  refine BC.Ty.StructAt.lifetimes_subset hstβ ?_
  simp only [BC.Ty.lifetimes]
  exact Finset.mem_union_left _ (Finset.mem_union_left _ BC.mem_freeLifetimes_some)

end BorrowCheck.LLBCA

end
