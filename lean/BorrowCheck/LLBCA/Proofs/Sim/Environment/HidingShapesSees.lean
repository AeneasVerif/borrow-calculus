module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesValue
public import BorrowCheck.LLBCA.Proofs.Anchors

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

/-! # A reflected hidden lifetime is hidden on the path (round m67D)

`reports/bc3-wD-m67.md`, task 3. Proves the m62 hypothesis `Env.SeesHiddenLanded_m62D` from
`Env.HiddenWf` alone (`Env.seesHiddenLanded_m67D`).

The argument (that of `reports/bc3-wD-m62.md`, checkpoint 4, made precise):
* the structural walk kills only lifetimes of type-level loan layers it passes; each is a lifetime
  of the walked view or an existential instantiation `γs` of a `field` step of the type path
  (`walkTo_dead_m67D`; the lifetimes of an instantiated field type are those of the instance's
  arguments and of `γs`, `Ty.mem_substDecl_lifetimes`);
* a killed lifetime `ℓ` kills `a` only if `a ≤ ℓ`; in `Γ^Ω` a hidden `a` occurs in no constraint
  of `Γ` (`Env.HiddenWf`), so `a ≤ ℓ` is `ℓ = a` or ends with an anchor pair `ζ ≤ ℓ`
  (`hctx_le_hidden_m67D`);
* the view of a named binding holds no hidden lifetime (`Env.HiddenWf`), so `ℓ` is in the
  existential instantiation of a fold on the spine path, which has no anchor
  (`SpineTo_m62D.exFold_m67D`); `hidden(Ω)` is duplicate-free, so no anchor pair ends at `ℓ`;
  hence `ℓ = a`, and that fold hides `a`. -/

/-- The existential instantiations a type path carries (those of its `field` steps). -/
def hstepEx_m67D : HStep_m61D → List (Option Lifetime)
  | .field _ γs _ => γs
  | _ => []

/-- The existential instantiations of a type path. -/
def pathEx_m67D (π : List HStep_m61D) : List (Option Lifetime) := π.flatMap hstepEx_m67D

@[simp] theorem pathEx_m67D_nil : pathEx_m67D [] = [] := rfl

@[simp] theorem pathEx_m67D_cons (s : HStep_m61D) (π : List HStep_m61D) :
    pathEx_m67D (s :: π) = hstepEx_m67D s ++ pathEx_m67D π := rfl

/-! ## Killing a lifetime -/

/-- A constraint in a killed context holds in the original one, or its left side is below the
    killed lifetime there. -/
theorem lftLe_killOpt_m67D {Γ : BC.LftCtx} {o : Option Lifetime} {α β : Option Lifetime}
    (h : BC.LftLe (Γ.killOpt o) α β) :
    BC.LftLe Γ α β ∨ ∃ ℓ, o = some ℓ ∧ BC.LftLe Γ α (some ℓ) := by
  cases o with
  | none => exact .inl h
  | some ℓ =>
      induction h with
      | refl heq =>
          subst heq
          exact .inl .refl
      | assum hc =>
          simp only [BC.LftCtx.killOpt, BC.LftCtx.kill, Finset.mem_filter] at hc
          exact .inl (.assum hc.1)
      | trans _ _ ih₁ ih₂ =>
          rcases ih₁ with h₁ | ⟨ℓ₁, he₁, h₁⟩
          · rcases ih₂ with h₂ | ⟨ℓ₂, he₂, h₂⟩
            · exact .inl (h₁.trans h₂)
            · exact .inr ⟨ℓ₂, he₂, h₁.trans h₂⟩
          · exact .inr ⟨ℓ₁, he₁, h₁⟩
      | deadLe hd =>
          cases hd with
          | @dead x' he hn =>
              subst he
              simp only [BC.LftCtx.killOpt, BC.LftCtx.kill, Finset.mem_filter, not_and,
                not_not] at hn
              by_cases hl : x' ∈ Γ.live
              · obtain ⟨ℓ', hℓ', hle⟩ := hn hl
                rw [Finset.mem_singleton] at hℓ'
                subst hℓ'
                exact .inr ⟨_, rfl, hle⟩
              · exact .inl (.deadLe (.dead rfl hl))
          | emptyDead he => exact .inl (.deadLe (.emptyDead he))

/-- A lifetime dead in a killed context is dead in the original one or below the killed
    lifetime there. -/
theorem lftDead_killOpt_m67D {Γ : BC.LftCtx} {o : Option Lifetime} {x : Lifetime}
    (h : BC.LftDead (Γ.killOpt o) (some x)) :
    BC.LftDead Γ (some x) ∨ ∃ ℓ, o = some ℓ ∧ BC.LftLe Γ (some x) (some ℓ) := by
  cases o with
  | none => exact .inl h
  | some ℓ =>
      cases h with
      | dead he hn =>
          cases he
          simp only [BC.LftCtx.killOpt, BC.LftCtx.kill, Finset.mem_filter, not_and,
            not_not] at hn
          by_cases hl : x ∈ Γ.live
          · obtain ⟨ℓ', hℓ', hle⟩ := hn hl
            rw [Finset.mem_singleton] at hℓ'
            subst hℓ'
            exact .inr ⟨_, rfl, hle⟩
          · exact .inl (.dead rfl hl)
      | emptyDead he => cases he

/-! ## The lifetimes the walk kills -/

/-- **The walk kills only lifetimes of the view or of the path's existential instantiations.**
    A lifetime dead at the end of a structural walk is dead at its start, or below (at its
    start) a lifetime of the walked type or of an existential instantiation of the path. -/
theorem walkTo_dead_m67D {D : BC.DeclCtx} {Γ Γe : BC.LftCtx} {τ τe : BC.Ty}
    {π : List HStep_m61D} (h : WalkTo_m61D D Γ τ π Γe τe) {x : Lifetime}
    (hd : BC.LftDead Γe (some x)) :
    BC.LftDead Γ (some x) ∨ ∃ ℓ, BC.LftLe Γ (some x) (some ℓ) ∧
      (ℓ ∈ τ.lifetimes ∨ some ℓ ∈ pathEx_m67D π) := by
  induction h with
  | nil => exact .inl hd
  | resCur _ _ _ ih =>
      rcases ih hd with h | ⟨ℓ, hle, hm | hm⟩
      · exact .inl h
      · refine .inr ⟨ℓ, hle, .inl ?_⟩
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inl (.inl (.inr hm))
      · exact .inr ⟨ℓ, hle, .inr (by simpa [hstepEx_m67D] using hm)⟩
  | box _ ih =>
      rcases ih hd with h | ⟨ℓ, hle, hm | hm⟩
      · exact .inl h
      · exact .inr ⟨ℓ, hle, .inl (by simpa [BC.Ty.lifetimes] using hm)⟩
      · exact .inr ⟨ℓ, hle, .inr (by simpa [hstepEx_m67D] using hm)⟩
  | mutBorrow _ ih =>
      rcases ih hd with h | ⟨ℓ, hle, hm | hm⟩
      · exact .inl h
      · refine .inr ⟨ℓ, hle, .inl ?_⟩
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inr hm
      · exact .inr ⟨ℓ, hle, .inr (by simpa [hstepEx_m67D] using hm)⟩
  | resBorrow _ ih =>
      rcases ih hd with h | ⟨ℓ, hle, hm | hm⟩
      · exact .inl h
      · refine .inr ⟨ℓ, hle, .inl ?_⟩
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inl (.inl (.inr hm))
      · exact .inr ⟨ℓ, hle, .inr (by simpa [hstepEx_m67D] using hm)⟩
  | tuple hk _ ih =>
      rcases ih hd with h | ⟨ℓ, hle, hm | hm⟩
      · exact .inl h
      · refine .inr ⟨ℓ, hle, .inl ?_⟩
        simp only [BC.Ty.lifetimes]
        exact BC.Tys.mem_foldl_lifetimes (List.mem_of_getElem? hk) hm
      · exact .inr ⟨ℓ, hle, .inr (by simp [hstepEx_m67D, hm])⟩
  | cons hk _ ih =>
      rcases ih hd with h | ⟨ℓ, hle, hm | hm⟩
      · exact .inl h
      · refine .inr ⟨ℓ, hle, .inl ?_⟩
        simp only [BC.Ty.lifetimes]
        exact BC.Tys.mem_foldl_lifetimes (List.mem_of_getElem? hk) hm
      · exact .inr ⟨ℓ, hle, .inr (by simp [hstepEx_m67D, hm])⟩
  | variants hn hk _ ih =>
      rcases ih hd with h | ⟨ℓ, hle, hm | hm⟩
      · exact .inl h
      · exact .inr ⟨ℓ, hle, .inl (BC.Ty.mem_lifetimes_variants.mpr
          ⟨_, BC.Variants.lookup_mem hn, _, List.mem_of_getElem? hk, hm⟩)⟩
      · exact .inr ⟨ℓ, hle, .inr (by simp [hstepEx_m67D, hm])⟩
  | @adt Γ₀ Γe₀ T T_d αvs αs τs n γs k τ₀ τe₀ π₀ hαv _ hk _ ih =>
      rcases ih hd with h | ⟨ℓ, hle, hm | hm⟩
      · exact .inl h
      · refine .inr ⟨ℓ, hle, ?_⟩
        rw [BC.TypeDecl.fieldTypesExists_eq_substDecl, List.getElem?_map] at hk
        obtain ⟨σ, -, rfl⟩ := Option.map_eq_some_iff.mp hk
        rcases BC.Ty.mem_substDecl_lifetimes σ hm with hα | ⟨v, hv, hlv⟩
        · obtain ⟨o, ho, hoe⟩ := List.mem_map.mp hα
          cases o with
          | none => simp [BC.LftVar.ofOpt] at hoe
          | some ℓ' =>
              simp only [BC.LftVar.ofOpt, Option.map_some, Option.some.injEq,
                BC.LftVar.free.injEq] at hoe
              subst ℓ'
              rcases List.mem_append.mp ho with hl | hl
              · obtain ⟨i, -, hi⟩ := List.mem_mapIdx.mp hl
                left
                subst hαv
                simp only [BC.Ty.lifetimes, Finset.mem_union]
                left
                refine List.mem_toFinset.mpr (List.mem_flatMap.mpr ⟨BC.LftVar.ofOpt (some ℓ),
                  List.mem_map.mpr ⟨some ℓ, ?_, rfl⟩, by simp [BC.LftVar.ofOpt, BC.LftVar.toFree?]⟩)
                cases hαi : αs[i]? with
                | none => simp [hαi] at hi
                | some o' =>
                    simp only [hαi, Option.getD_some] at hi
                    subst hi
                    exact List.mem_of_getElem? hαi
              · exact .inr (by simp [hstepEx_m67D, hl])
        · left
          simp only [BC.Ty.lifetimes, Finset.mem_union]
          exact .inr (BC.Tys.mem_foldl_lifetimes hv hlv)
      · exact .inr ⟨ℓ, hle, .inr (by simp [hstepEx_m67D, hm])⟩
  | @ite Γ₀ Γe₀ s b τ₀ τ₁ τe₀ π₀ _ ih =>
      rcases ih hd with h | ⟨ℓ, hle, hm | hm⟩
      · exact .inl h
      · refine .inr ⟨ℓ, hle, .inl ?_⟩
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        cases b with
        | true => exact .inl hm
        | false => exact .inr hm
      · exact .inr ⟨ℓ, hle, .inr (by simpa [hstepEx_m67D] using hm)⟩
  | @mutLoanL Γ₀ Γe₀ α a₀ τ₀ τe₀ π₀ hα _ ih =>
      have hla : ∀ ℓ, a₀ = some ℓ → ℓ ∈ (BC.Ty.mutLoan α τ₀).lifetimes := by
        intro ℓ he
        subst he
        subst hα
        simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.ofOpt, BC.LftVar.toFree?]
      rcases ih hd with h | ⟨ℓ, hle, hm⟩
      · rcases lftDead_killOpt_m67D h with h' | ⟨ℓ', he, hle'⟩
        · exact .inl h'
        · exact .inr ⟨ℓ', hle', .inl (hla ℓ' he)⟩
      · have hm' : ℓ ∈ (BC.Ty.mutLoan α τ₀).lifetimes ∨ some ℓ ∈ pathEx_m67D π₀ := by
          rcases hm with hm | hm
          · left
            simp only [BC.Ty.lifetimes, Finset.mem_union]
            exact .inr hm
          · exact .inr hm
        rcases lftLe_killOpt_m67D hle with hle' | ⟨ℓ', he, hle'⟩
        · exact .inr ⟨ℓ, hle', hm'⟩
        · exact .inr ⟨ℓ', hle', .inl (hla ℓ' he)⟩
  | shrLoanL _ ih =>
      rcases ih hd with h | ⟨ℓ, hle, hm | hm⟩
      · exact .inl h
      · refine .inr ⟨ℓ, hle, .inl ?_⟩
        simp only [BC.Ty.lifetimes, Finset.mem_union]
        exact .inr hm
      · exact .inr ⟨ℓ, hle, .inr hm⟩
  | @resLoanF Γ₀ Γe₀ α β b₀ τp τc τf τe₀ π₀ hβ _ ih =>
      have hlb : ∀ ℓ, b₀ = some ℓ → ℓ ∈ (BC.Ty.resLoan α τp τc β τf).lifetimes := by
        intro ℓ he
        subst he
        subst hβ
        simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.ofOpt, BC.LftVar.toFree?]
      rcases ih hd with h | ⟨ℓ, hle, hm⟩
      · rcases lftDead_killOpt_m67D h with h' | ⟨ℓ', he, hle'⟩
        · exact .inl h'
        · exact .inr ⟨ℓ', hle', .inl (hlb ℓ' he)⟩
      · have hm' : ℓ ∈ (BC.Ty.resLoan α τp τc β τf).lifetimes ∨ some ℓ ∈ pathEx_m67D π₀ := by
          rcases hm with hm | hm
          · left
            simp only [BC.Ty.lifetimes, Finset.mem_union]
            exact .inr hm
          · exact .inr hm
        rcases lftLe_killOpt_m67D hle with hle' | ⟨ℓ', he, hle'⟩
        · exact .inr ⟨ℓ, hle', hm'⟩
        · exact .inr ⟨ℓ', hle', .inl (hlb ℓ' he)⟩

/-! ## Constraints of a hidden lifetime in `Γ^Ω` -/

/-- **Above a hidden lifetime in `Γ^Ω`**: a lifetime above a hidden `a` is hidden, and it is `a`
    or the target of an anchor pair. -/
theorem hctx_le_hidden_m67D {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {α β : Option Lifetime} (h : BC.LftLe (Env.hctx Γ Ω) α β) :
    ∀ a, α = some a → a ∈ Ω.hidden →
      ∃ b, β = some b ∧ b ∈ Ω.hidden ∧ (b = a ∨ ∃ ζ, (ζ, b) ∈ Ω.anchors) := by
  induction h with
  | refl heq =>
      intro a he ha
      subst heq
      exact ⟨a, he, ha, .inl rfl⟩
  | @assum x y hc =>
      intro a he ha
      cases he
      simp only [Env.hctx, Finset.mem_union] at hc
      rcases hc with hc | hc
      · exfalso
        have hl : x ∈ Γ.lifetimes := by
          simp only [BC.LftCtx.lifetimes, Finset.mem_union]
          exact .inl (Γ.liveValid _ hc).1
        have hi : x ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
          Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, hl⟩
        rw [hhw.2.1] at hi
        simp at hi
      · simp only [Env.hctxAnchors, Finset.mem_filter, List.mem_toFinset, List.mem_map,
          List.mem_filter] at hc
        obtain ⟨⟨p, ⟨hp, -⟩, hpe⟩, -⟩ := hc
        simp only [BC.LftConstraint.mk.injEq] at hpe
        obtain ⟨rfl, rfl⟩ := hpe
        exact ⟨p.2, rfl, Env.mem_hidden_of_mem_anchors hp, .inr ⟨p.1, hp⟩⟩
  | trans _ _ ih₁ ih₂ =>
      intro a he ha
      obtain ⟨b, hb, hbh, hba⟩ := ih₁ a he ha
      obtain ⟨c, hc, hch, hcb⟩ := ih₂ b hb hbh
      refine ⟨c, hc, hch, ?_⟩
      rcases hcb with rfl | hζ
      · exact hba
      · exact .inr hζ
  | deadLe hd =>
      intro a he ha
      exfalso
      cases hd with
      | dead he' hn =>
          rw [he] at he'
          cases he'
          exact hn (by simp only [Env.hctx, Finset.mem_union]; exact .inr (List.mem_toFinset.mpr ha))
      | emptyDead he' => rw [he] at he'; cases he'

/-! ## Folds on a spine path -/

/-- A fold of a member of a value list is a fold of the list. -/
theorem Values.mem_folds_of_get_m67D {vs : List Value} {k : Nat} {w : Value}
    (hk : vs[k]? = some w) {f : List Lifetime × Option Lifetime} (hf : f ∈ w.folds) :
    f ∈ Values.folds vs := by
  induction vs generalizing k with
  | nil => simp at hk
  | cons v vs ih =>
      cases k with
      | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
          subst hk
          simp only [Values.folds, List.mem_append]
          exact .inl hf
      | succ k =>
          simp only [List.getElem?_cons_succ] at hk
          simp only [Values.folds, List.mem_append]
          exact .inr (ih hk)

/-- **An existential instantiation of a spine path is the hidden list of a fold on the path**,
    which has no anchor and is a fold of the value. -/
theorem SpineTo_m62D.exFold_m67D {v u : Value} {R : PathElems} {π : List HStep_m61D}
    (h : SpineTo_m62D v R π u) {ℓ : Lifetime} (hℓ : some ℓ ∈ pathEx_m67D π) :
    ∃ (Q : PathElems) (e : PathElem) (S : PathElems) (T : String) (n : Nat)
      (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime)
      (φ : Bool), R = Q ++ e :: S ∧ Read v Q (.adt T n false hd τs vs ηs none φ) ∧ ℓ ∈ ηs ∧
      (ηs, none) ∈ v.folds := by
  induction h with
  | nil => simp at hℓ
  | @box w u R π _ ih =>
      obtain ⟨Q, e, S, T, n, hd, τs, vs, ηs, φ, hR, hr, hm, hf⟩ :=
        ih (by simpa [hstepEx_m67D] using hℓ)
      exact ⟨.deref :: Q, e, S, T, n, hd, τs, vs, ηs, φ, by simp [hR],
        Read.cons_iff.mpr ⟨w, by simp [Value.childAt], hr⟩, hm, by simpa [Value.folds] using hf⟩
  | @mutBorrow ℓb α₀ α τp0 τp w u R π _ ih =>
      obtain ⟨Q, e, S, T, n, hd, τs, vs, ηs, φ, hR, hr, hm, hf⟩ :=
        ih (by simpa [hstepEx_m67D] using hℓ)
      exact ⟨.deref :: Q, e, S, T, n, hd, τs, vs, ηs, φ, by simp [hR],
        Read.cons_iff.mpr ⟨w, by simp [Value.childAt], hr⟩, hm, by simpa [Value.folds] using hf⟩
  | @tuple ws i w u R π hget _ ih =>
      obtain ⟨Q, e, S, T, n, hd, τs, vs, ηs, φ, hR, hr, hm, hf⟩ :=
        ih (by simpa [hstepEx_m67D] using hℓ)
      exact ⟨.field i :: Q, e, S, T, n, hd, τs, vs, ηs, φ, by simp [hR],
        Read.cons_iff.mpr ⟨w, by simp [Value.childAt, hget], hr⟩, hm,
        by simpa [Value.folds] using Values.mem_folds_of_get_m67D hget hf⟩
  | @variants T₀ n₀ τs₀ ws V k w u R π hget _ ih =>
      obtain ⟨Q, e, S, T, n, hd, τs, vs, ηs, φ, hR, hr, hm, hf⟩ :=
        ih (by simpa [hstepEx_m67D] using hℓ)
      exact ⟨.field k :: Q, e, S, T, n, hd, τs, vs, ηs, φ, by simp [hR],
        Read.cons_iff.mpr ⟨w, by simp [Value.childAt, hget], hr⟩, hm,
        by simpa [Value.folds] using Or.inr (Values.mem_folds_of_get_m67D hget hf)⟩
  | @adt T n c hd τs vs ηs φ k w u R π hget _ ih =>
      simp only [pathEx_m67D_cons, hstepEx_m67D, List.mem_append] at hℓ
      rcases hℓ with hh | ht
      · cases c with
        | true => simp at hh
        | false =>
            simp only [Bool.false_eq_true, if_false, List.mem_map, Option.some.injEq] at hh
            obtain ⟨ℓ', hℓ', rfl⟩ := hh
            exact ⟨[], .field k, R, T, n, hd, τs, vs, ηs, φ, rfl, .base rfl rfl, hℓ',
              by simp [Value.folds]⟩
      · obtain ⟨Q, e, S, T', n', hd', τs', vs', ηs', φ', hR, hr, hm, hf⟩ := ih ht
        exact ⟨.field k :: Q, e, S, T', n', hd', τs', vs', ηs', φ', by simp [hR],
          Read.cons_iff.mpr ⟨w, by simp [Value.childAt, hget], hr⟩, hm,
          by simpa [Value.folds] using Or.inr (Values.mem_folds_of_get_m67D hget hf)⟩
  | @fakeMutLoan a w u R π _ ih =>
      obtain ⟨Q, e, S, T, n, hd, τs, vs, ηs, φ, hR, hr, hm, hf⟩ := ih hℓ
      exact ⟨.loan :: Q, e, S, T, n, hd, τs, vs, ηs, φ, by simp [hR],
        Read.cons_iff.mpr ⟨w, by simp [Value.childAt], hr⟩, hm, by simpa [Value.folds] using hf⟩
  | @shrLoan vis ℓs a w u R π _ ih =>
      obtain ⟨Q, e, S, T, n, hd, τs, vs, ηs, φ, hR, hr, hm, hf⟩ := ih hℓ
      exact ⟨.loan :: Q, e, S, T, n, hd, τs, vs, ηs, φ, by simp [hR],
        Read.cons_iff.mpr ⟨w, by simp [Value.childAt], hr⟩, hm, by simpa [Value.folds] using hf⟩
  | @resLoan ℓr α₀ α τp w vis β₀ β τf τs₀ u R π _ ih =>
      obtain ⟨Q, e, S, T, n, hd, τs, vs, ηs, φ, hR, hr, hm, hf⟩ :=
        ih (by simpa [hstepEx_m67D] using hℓ)
      exact ⟨.loan :: Q, e, S, T, n, hd, τs, vs, ηs, φ, by simp [hR],
        Read.cons_iff.mpr ⟨w, by simp [Value.childAt], hr⟩, hm, by simpa [Value.folds] using hf⟩
  | @ite s b w τ₀ τ u R π _ ih =>
      obtain ⟨Q, e, S, T, n, hd, τs, vs, ηs, φ, hR, hr, hm, hf⟩ :=
        ih (by simpa [hstepEx_m67D] using hℓ)
      exact ⟨.ifThenElse :: Q, e, S, T, n, hd, τs, vs, ηs, φ, by simp [hR],
        Read.cons_iff.mpr ⟨w, by simp [Value.childAt], hr⟩, hm, by simpa [Value.folds] using hf⟩

/-- In a duplicate-free concatenation of hidden lists, two distinct folds share no lifetime. -/
theorem folds_disjoint_m67D {L : List (List Lifetime × Option Lifetime)}
    (h : (L.flatMap (·.1)).Nodup) {F G : List Lifetime × Option Lifetime} (hF : F ∈ L)
    (hG : G ∈ L) (hne : F ≠ G) {x : Lifetime} (hxF : x ∈ F.1) (hxG : x ∈ G.1) : False := by
  induction L with
  | nil => simp at hF
  | cons c L ih =>
      simp only [List.flatMap_cons, List.nodup_append] at h
      obtain ⟨-, hL, hdis⟩ := h
      rcases List.mem_cons.mp hF with rfl | hF'
      · rcases List.mem_cons.mp hG with rfl | hG'
        · exact hne rfl
        · exact hdis x hxF x (List.mem_flatMap.mpr ⟨G, hG', hxG⟩) rfl
      · rcases List.mem_cons.mp hG with rfl | hG'
        · exact hdis x hxG x (List.mem_flatMap.mpr ⟨F, hF', hxF⟩) rfl
        · exact ih hL hF' hG'

/-! ## The theorem -/

/-- **`Env.SeesHiddenLanded_m62D` holds** (round m67D; it was a named hypothesis of the m62 /
    m65 lemmas, verdict TRUE-argued). Only `Env.HiddenWf` is used: the duplicate-free hidden
    list, hidden lifetimes outside `Γ`, and named views without hidden lifetimes. -/
theorem Env.seesHiddenLanded_m67D {D : BC.DeclCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) : Env.SeesHiddenLanded_m62D D Γ Ω := by
  intro i x root u P π a hb hsp _ ha hs
  obtain ⟨Γe, τe, hwk, hd⟩ := hs
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  rcases walkTo_dead_m67D hwk hd with hd₀ | ⟨ℓ, hle, hm⟩
  · exfalso
    cases hd₀ with
    | dead he hn =>
        cases he
        exact hn (by simp only [Env.hctx, Finset.mem_union]; exact .inr (List.mem_toFinset.mpr ha))
    | emptyDead he => cases he
  · obtain ⟨b, hbe, hbh, hba⟩ := hctx_le_hidden_m67D hhw hle a rfl ha
    cases hbe
    rcases hm with hm | hm
    · exfalso
      have hi : ℓ ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hbh, hm⟩
      rw [hhw.2.2.1 x root hmem] at hi
      simp at hi
    · obtain ⟨Q, e, S, T, n, hdr, τs, vs, ηs, φ, hR, hr, hℓ, hf⟩ := hsp.exFold_m67D hm
      rcases hba with rfl | ⟨ζ, hζ⟩
      · exact ⟨Q, e, S, T, n, hdr, τs, vs, ηs, none, φ, hR, hr, .inl hℓ⟩
      · exfalso
        obtain ⟨ηs', hG, hℓ'⟩ := Env.mem_anchors.mp hζ
        have hF : (ηs, (none : Option Lifetime)) ∈ Ω.folds :=
          List.mem_flatMap.mpr ⟨_, hmem, hf⟩
        have hnd : (Ω.folds.flatMap (·.1)).Nodup := Env.hidden_eq_folds Ω ▸ hhw.1
        exact folds_disjoint_m67D hnd hF hG (by simp) hℓ hℓ'

/-- **The hidden clause of `loans_landed`, with the hiding-shape disjunct, follows from
    well-formedness** (round m62D; since round m67D without hypothesis: `AdtFieldsMono_m61D` is
    discharged and `Env.SeesHiddenLanded_m62D` is `Env.seesHiddenLanded_m67D`). -/
theorem Env.loansLandedHidden_m62D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {P : PathElems} {a : Lifetime}
    (hb : Ω.bindings[i]? = some (.named x, root)) (hsub : root.LandSubjectAt P a)
    (ha : a ∈ Ω.hidden) :
    root.LandedAtHS_m62D D (Env.hctx Γ Ω) Ω P a := by
  by_cases hl : root.LandedAt D Ω P a
  · exact .inl hl
  · obtain ⟨π, u, hπ, hn, hs | hh⟩ := Env.landSubject_seesOrHid_m62D hwf hhw hb hsub hl
    · exact .inl (.inr (.inr (.inr
        (Env.seesHiddenLanded_m67D (D := D) hhw i x root u P π a hb hπ hn ha hs))))
    · exact .inr ⟨π, u, hπ, hh⟩

end BorrowCheck.LLBCA

end
