module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesResIn

@[expose] public section

/-! # `congIn`: the descent inside a live reservation's content (round m82A, task 2)

`reports/bc3-wA-m82.md`. Round m78A left the sub-case `congIn` of the reservation mode open
(`Env.ResOpenIn_m78A`): the relation at a live reservation `RL(true, …, v_c, …)` on the subject's
path is Subtype-ReservedLoan (congruence) and the subject lies inside the content `v_c`
(`Rrest = loan :: R₁`). This file

* settles **content entry** (`Env.contentEntry_m82A`): the content's view reflects the subject
  along the rest of the type path (`Sees Γw (toBC v_c) π₁ a`, same walk context) **or** there is an
  innermost fold drop strictly inside the content (`Value.FoldDropIn_m76D`, in the same walk
  context). The walk witness at the reservation may pass the future (`WalkTo.resLoanF`), so the
  first disjunct is not read off it; it comes from `SpineTo_m62D.seesOrDropIn_m76D` on the content.
  The negative half `¬ Sees Γw τ'_c π₁ a` is the target's through `WalkTo.resCur`;
* seeds the descent of kind `true` (`HidingShapesDescent.lean`) at the content
  (`Env.contentState_m82A`: loan path `R ++ [loan]` entering the reservation, target `τ'_c`, index
  `filterLe α Αn`, rebuild by ReservedLoan congruence);
* proves `congIn` (**`Env.congInOf_m82A`**) from the open cases of the content descent
  (`Env.DropOpenB_m82A true`) and the deeper-drop case (`hdeep`). -/

namespace BorrowCheck.LLBCA

open BorrowCheck.LLBCA.HidingShapes

variable {D : BC.DeclCtx}

/-! ## Generic facts -/

/-- Hidden fold anchors descend to every child except the content of a `⊥` / dead borrow
    (`.bot`). -/
theorem Value.AnchorsHidden.child_m82A {v c : Value} {e : PathElem} (h : v.AnchorsHidden)
    (hc : v.childAt e = some c) (he : e ≠ .bot) : c.AnchorsHidden := by
  cases v with
  | lit | mutLoan | cyclicMutLoan | shrBorrow | resBorrow | cyclicResBorrow | fnPtr =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | var x w =>
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | box w =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | mutBorrow ℓ α₀ α τp0 τp w =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | pinnedMutBorrow ℓ α₀ β τp0 τp τc w =>
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicMutBorrow ℓ Αc α₀ α τp0 τp τc w =>
      cases e with
      | cycle =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | deref | loan | bot | field | ifThenElse => simp [Value.childAt] at hc
  | virtualMutLoan α₀ α w τf τs =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | fakeMutLoan α w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | resLoan res ℓ α₀ α τp w vis β₀ β τf τs =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResLoan α τp τc β τf w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | activatedResBorrow α τp β τf w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | cyclicResLoan vis ℓ Αc β₀ β τf τs w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | shrLoan vis ℓ α w =>
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | ifThenElse s bb w τ₀ τ =>
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          simpa only [Value.AnchorsHidden] using h
      | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc
  | bot o τ =>
      cases e with
      | bot => exact absurd rfl he
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | deadMutBorrow α τp0 τp τc0 τc o =>
      cases e with
      | bot => exact absurd rfl he
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | deadShrBorrow α τ0 τ o =>
      cases e with
      | bot => exact absurd rfl he
      | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc
  | tuple vs =>
      cases e with
      | field j =>
          simp only [Value.childAt] at hc
          obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact Values.AnchorsHidden.get h j hj
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | adt T n cs hd τs vs ηs ζ φ =>
      cases e with
      | field j =>
          simp only [Value.childAt] at hc
          obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact Values.AnchorsHidden.get h.2 j hj
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | variants T n τs vs V =>
      cases e with
      | field j =>
          simp only [Value.childAt] at hc
          obtain ⟨hj, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact Values.AnchorsHidden.get h j hj
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- Hidden fold anchors descend along a read crossing no `.bot`. -/
theorem Value.AnchorsHidden.read_m82A : ∀ {R : PathElems} {v y : Value}, v.AnchorsHidden →
    PathElem.bot ∉ R → Read v R y → y.AnchorsHidden
  | [], _, _, h, _, hr => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact h
  | e :: R, _, _, h, hb, hr => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      simp only [List.mem_cons, not_or] at hb
      exact Value.AnchorsHidden.read_m82A (Value.AnchorsHidden.child_m82A h hc fun he => hb.1 he.symm)
        hb.2 hcr

/-- A spine path is a folded spine. -/
theorem SpineTo_m62D.foldedSpine_m82A {v u : Value} {R : PathElems} {π : List HStep_m61D}
    (h : SpineTo_m62D v R π u) : v.FoldedSpineAlong R := by
  induction h with
  | nil => trivial
  | box _ ih => exact ih
  | mutBorrow _ ih => exact ih
  | tuple hget _ ih => exact ⟨_, hget, ih⟩
  | adt hget _ ih => exact ⟨_, hget, ih⟩
  | fakeMutLoan _ ih => exact ih
  | shrLoan _ ih => exact ih
  | resLoan _ ih => exact ih
  | ite _ ih => exact ih
  | variants hget _ ih => exact ⟨_, hget, ih⟩

/-- An innermost fold drop below a read node is one below the reading value. -/
theorem Value.FoldDropIn_m76D.read_m82A {Δ : TyVarCtx} {Γ Γw : BC.LftCtx} {u : Value}
    {a : Lifetime} : ∀ {Q : PathElems} {v w : Value} {R : PathElems}, Read v Q w →
    Value.FoldDropIn_m76D D Δ Γ Γw w R u a → Value.FoldDropIn_m76D D Δ Γ Γw v (Q ++ R) u a
  | [], _, _, _, hr, h => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact h
  | _ :: _, _, _, _, hr, h => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      exact Value.FoldDropIn_m76D.cons hc (Value.FoldDropIn_m76D.read_m82A hcr h)

/-! ## Content entry -/

/-- **Content entry** (round m82A): at a live reservation `RL(true, …, v_c, …)` of a
    reservation-mode state whose rest of the path enters the content (`loan :: R₁`, type path
    `.res β :: π₁`), the content's view reflects the subject along `π₁` in the state's walk
    context (and no fold on the content's path drops it), **or** there is an innermost fold drop
    strictly inside the content, in the same walk context. (The walk witness at the reservation
    may pass the reservation's future, `WalkTo.resLoanF`; the statement does not read it.) -/
theorem Env.contentEntry_m82A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) {F : Env.FoldSite_m73D D Ω i} {P : PathElems}
    {a : Lifetime} {u : Value} {R : PathElems} {R' : BC.PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool}
    {R₁ : PathElems} {π₁ : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) (.loan :: R₁) (.res β :: π₁) t Αn Γw)
    (hsp : SpineTo_m62D v_c R₁ π₁ u) (hun : u.LandNode_m62D a) :
    (Sees_m61D D Γw v_c.toBC π₁ (some a) ∧ Value.NoDropBelow_m76D D Γw v_c R₁ u a) ∨
      Value.FoldDropIn_m76D D Δ (Env.hctx Γ Ω) Γw v_c R₁ u a := by
  have hD : D.WellFormed := hs.1.declsWf
  obtain ⟨hwfN, -⟩ := hst.nodeWf hs
  obtain ⟨-, -, -, hwfc, -⟩ := hwfN
  obtain ⟨hpath, hread, -, -, -, -, -, -, hle, -⟩ := hst
  have hmem : (BC.Binder.named F.x, F.root) ∈ Ω.bindings := List.mem_of_getElem? F.hget
  have hah : F.root.AnchorsHidden := hs.2.1.2.2.2 _ F.root hmem
  have hrd : Read F.root (F.Q₀ ++ .field F.k :: (R ++ [.loan])) v_c :=
    F.hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem F.hk) rfl
      (hread.append (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)))
  have hbR : PathElem.bot ∉ R :=
    (Value.LoanSpineAlong.foldedSpine R hpath.loanSpine).var_bot_not_mem.2
  have hb : PathElem.bot ∉ F.Q₀ ++ .field F.k :: (R ++ [.loan]) := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨F.hQ.var_bot_not_mem.2, hbR, List.not_mem_nil⟩
  exact hsp.seesOrDropIn_m76D hD hun hwfc (hah.read_m82A hb hrd) hle

/-! ## The content state -/

/-- **The descent of kind `true` starts at the content** (round m82A): from a reservation-mode
    state at `RL(true, …, v_c, …)` related by Subtype-ReservedLoan to
    `&α' res(τ'_p, τ'_c, β') τ'_f`, with the content's view reflecting the subject
    (`Env.contentEntry_m82A`), the content is a state of kind `true` at the loan path
    `R ++ [loan]`, target `τ'_c`, index `filterLe α Αn`, same walk context; the field is rebuilt
    by ReservedLoan congruence (the other premises of the rule are the reservation's own). -/
theorem Env.contentState_m82A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {F : Env.FoldSite_m73D D Ω i} {P : PathElems} {a : Lifetime} {u : Value} {R : PathElems}
    {R' : BC.PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs_l : List BC.Ty} {v_c : Value} {vis : Bool} {R₁ : PathElems}
    {π₁ : List HStep_m61D} {t : BC.Ty} {Αn : BC.LftSet} {Γw : BC.LftCtx}
    {α' β' : Option Lifetime} {τ'_p τ'_c τ'_f : BC.Ty}
    (hst : Env.ResState_m78A D Δ Γ Ω i F P a u R R'
      (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) (.loan :: R₁) (.res β :: π₁) t Αn Γw)
    (hsp : SpineTo_m62D v_c R₁ π₁ u) (ht : t = .resLoan α' τ'_p τ'_c β' τ'_f)
    (hge : BC.LftGe (Env.hctx Γ Ω) α α') (hle' : BC.LftLe (Env.hctx Γ Ω) β β')
    (hp : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ τ'_p τ_p)
    (hc : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn)
      v_c.toBC τ'_c)
    (hf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (latestFuture τ_f τs_l) τ'_f)
    (hwp : τ'_p.WellFormed D Δ.toBC) (hse : Sees_m61D D Γw v_c.toBC π₁ (some a)) :
    Env.DescStateB_m82A true D Δ Γ Ω i F P a u (R ++ [.loan]) (R' ++ [.loan]) v_c R₁ π₁ τ'_c
      (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) Γw := by
  obtain ⟨hpath, hread, hP, -, -, hreb, htw, htv, hle, -, hns⟩ := hst
  subst ht
  obtain ⟨-, -, -, hwc, -, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp htw
  obtain ⟨-, -, -, hcv, -⟩ := BC.Ty.ValidLifetimes_resLoan.mp htv
  refine ⟨Value.SLPathR_m82A.append (Value.SLPathR_m82A.ofFP hpath) hread (.resLoan .nil),
    hread.append (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩), by rw [hP]; simp, hsp, hc,
    fun w σ' hr hw => ?_, hwc, hcv, hle, hse,
    fun ⟨Γe, τe, hwk, hd⟩ => hns ⟨Γe, τe,
      .resCur (BC.LftVar.monadLift_eq_ofOpt β') (hle.lftLe hle') hwk, hd⟩, trivial⟩
  obtain ⟨σ₁, hr₁, hr₂⟩ := BC.Ty.LoanReplaceR_m82A.split
    (Value.SLPathR_m82A.read_toBC (Value.SLPathR_m82A.ofFP hpath) hread) hr
  have hr₂' := BC.Ty.LoanReplaceR_m82A.toFP (hpath.read_toBC hread) hr₂
  simp only [Value.toBC] at hr₁
  cases hr₁ with
  | resCur hr₁' =>
      rw [hr₁'.nil_inv] at hr₂'
      exact hreb _ σ' hr₂' (.resLoan rfl rfl hge hle' hp hw hf hwp)

/-! ## `congIn` -/

/-- **`congIn` from the content descent** (round m82A): the field `congIn` of
    `Env.ResOpenIn_m78A`, for any goal `G` reached by the rows of both kinds, given
    * `hopenT` — the open cases of the descent of kind `true` (inside reserved content) at the fold
      site (`Env.DropOpenB_m82A true`: nested folded ADT, nested live reservation, the VML subject,
      Dead-Right at a conditional, Subtype-Bot);
    * `hdeep` — an innermost fold drop strictly inside the field (below the reservation) has the
      goal (the selection's re-seed at a deeper fold site).
    Content entry (`Env.contentEntry_m82A`) gives either the content state
    (`Env.contentState_m82A`, then `Env.descendB_m82A` of kind `true`) or a deeper drop. -/
theorem Env.congInOf_m82A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    (hs : Env.RealState_m68D D Δ Γ Ω) (F : Env.FoldSite_m73D D Ω i) {P : PathElems}
    {a : Lifetime} {u : Value} {G : Prop} (hG : Env.RowAt_m73D D Δ Γ Ω → G)
    (hGR : Env.RowAtR_m82A D Δ Γ Ω → G) (hla : ¬ F.root.LandedAt D Ω P a)
    (hun : u.LandNode_m62D a) (hopenT : Env.DropOpenB_m82A true D Δ Γ Ω i F P a u)
    (hdeep : ∀ (Γw : BC.LftCtx) (Rc R₁ : PathElems) (v_c : Value), Read F.fld Rc v_c →
      P = F.Q₀ ++ .field F.k :: (Rc ++ R₁) →
      Value.FoldDropIn_m76D D Δ (Env.hctx Γ Ω) Γw v_c R₁ u a → G) :
    ∀ (R : PathElems) (R' : BC.PathElems) (R₁ : PathElems) (π₁ : List HStep_m61D)
      (t : BC.Ty) (Αn : BC.LftSet) (Γw : BC.LftCtx) (ℓ : LoanId) (α₀ : Lifetime)
      (α : Option Lifetime) (τ_p : BC.Ty) (v_c : Value) (vis : Bool) (β₀ : Lifetime)
      (β : Option Lifetime) (τ_f : BC.Ty) (τs_l : List BC.Ty) (α' β' : Option Lifetime)
      (τ'_p τ'_c τ'_f : BC.Ty),
      Env.ResState_m78A D Δ Γ Ω i F P a u R R' (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)
        (.loan :: R₁) (.res β :: π₁) t Αn Γw →
      SpineTo_m62D v_c R₁ π₁ u →
      t = .resLoan α' τ'_p τ'_c β' τ'_f →
      BC.LftGe (Env.hctx Γ Ω) α α' → BC.LftLe (Env.hctx Γ Ω) β β' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ τ'_p τ_p →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Αn) v_c.toBC
        τ'_c →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Αn (latestFuture τ_f τs_l) τ'_f →
      τ'_p.WellFormed D Δ.toBC → G := by
  intro R R' R₁ π₁ t Αn Γw ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l α' β' τ'_p τ'_c τ'_f hst hsp ht hge
    hle' hp hc hf hwp
  have hread : Read F.fld (R ++ [.loan]) v_c :=
    hst.2.1.append (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)
  have hP : P = F.Q₀ ++ .field F.k :: ((R ++ [.loan]) ++ R₁) := by
    rw [hst.2.2.1]
    simp
  rcases Env.contentEntry_m82A hs hst hsp hun with ⟨hse, -⟩ | hdrop
  · have hwfc : v_c.WellFormed D Δ (Env.hctx Γ Ω)
        (BC.LftSet.filterLe (Env.hctx Γ Ω) (some α₀)
          (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ F.root F.Q₀) F.fld R)) := by
      obtain ⟨hwfN, -⟩ := hst.nodeWf hs
      obtain ⟨-, -, -, hwfc, -⟩ := hwfN
      exact hwfc
    have hwfu := Value.WellFormed.read_at_spine hsp.read_m73D hwfc hsp.foldedSpine_m82A
    have hcs := Env.contentState_m82A hst hsp ht hge hle' hp hc hf hwp hse
    rcases Env.descendB_m82A (b := true) hs F hopenT hla hun
        (fun hnr => Value.endNode_m73D hwfu hun hnr) _ R₁ rfl _ τ'_c rfl (R ++ [.loan])
        (R' ++ [.loan]) v_c π₁ _ Γw hcs with h | h
    · exact hG h
    · exact hGR h
  · exact hdeep Γw (R ++ [.loan]) R₁ v_c hread hP hdrop

end BorrowCheck.LLBCA

end
