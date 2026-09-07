module

public import BorrowCheck.LLBCA.Proofs.WellFormed
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.StrongEnd.Transport

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

structure SharedEndCtx (Γ Γ' : LftCtx)
    (Alpha : Finset Lifetime) : Prop where
  endCtx : BC.EndCtx Γ Γ' Alpha
  endedDead : ∀ α ∈ Alpha, BC.LftDead Γ' (some α)
private theorem SharedEndCtx.ofGroup
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    (hgroup : BC.IsEndableLftGroup Γ Alpha) :
    SharedEndCtx Γ (Γ.killSet Alpha) Alpha where
  endCtx := BC.EndCtx.of_group hgroup
  endedDead := by
    intro α hα
    exact BC.LftDead.mem (by
      simp [BC.LftLive, BC.LftCtx.killSet, hα])

private theorem SharedEndCtx.kill
    {Γ Γ' : LftCtx} {Alpha : Finset Lifetime}
    (hctx : SharedEndCtx Γ Γ' Alpha) (α : Option Lifetime) :
    SharedEndCtx (Γ.kill α)
      (Γ'.kill (BC.endLifetime Alpha α)) Alpha where
  endCtx := hctx.endCtx.kill α
  endedDead := by
    intro β hβ
    exact (hctx.endedDead β hβ).kill_mono _
private theorem SharedEndCtx.lftLeLeft
    {Γ Γ' : LftCtx} {Alpha : Finset Lifetime}
    (hctx : SharedEndCtx Γ Γ' Alpha)
    {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    BC.LftLe Γ' (BC.endLifetime Alpha α) β := by
  cases β with
  | none => exact hctx.endCtx.lftLe h
  | some β =>
      by_cases hβ : β ∈ Alpha
      · have hmapped := hctx.endCtx.lftLe h
        have hdead :
            BC.LftDead Γ' (BC.endLifetime Alpha α) := by
          exact BC.LftDead.leDead BC.LftDead.empty (by
            simpa [BC.endLifetime, BC.LftMem, hβ] using hmapped)
        exact BC.LftLe.deadLe hdead
      · simpa [BC.endLifetime, BC.LftMem, hβ] using
          hctx.endCtx.lftLe h
private theorem SharedEndCtx.lftLeRight
    {Γ Γ' : LftCtx} {Alpha : Finset Lifetime}
    (hctx : SharedEndCtx Γ Γ' Alpha)
    {α β : Option Lifetime} (h : BC.LftLe Γ α β) :
    BC.LftLe Γ' α (BC.endLifetime Alpha β) := by
  cases α with
  | none => exact BC.LftLe.deadLe BC.LftDead.empty
  | some α =>
      by_cases hα : α ∈ Alpha
      · exact BC.LftLe.deadLe (hctx.endedDead α hα)
      · simpa [BC.endLifetime, BC.LftMem, hα] using
          hctx.endCtx.lftLe h
private theorem List.Forall₂.exists_of_mem_left
    {R : α → β → Prop} {xs : List α} {ys : List β}
    (h : List.Forall₂ R xs ys) {x : α} (hx : x ∈ xs) :
    ∃ y ∈ ys, R x y := by
  induction h with
  | nil => simp at hx
  | cons hxy hrest ih =>
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hx
      · exact ⟨_, by simp, hxy⟩
      · obtain ⟨y, hy, hrel⟩ := ih hx
        exact ⟨y, by simp [hy], hrel⟩

private theorem List.exists_of_mem_left_indexed
    {R : α → β → Prop} {xs : List α} {ys : List β}
    (hlen : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length), R xs[i] ys[i])
    {x : α} (hx : x ∈ xs) :
    ∃ y ∈ ys, R x y := by
  obtain ⟨i, hi, hget⟩ := List.getElem_of_mem hx
  subst hget
  exact ⟨ys[i], List.getElem_mem (by grind), h i hi⟩

private theorem latestFuture_shape_end
    {Alpha : Finset Lifetime} {τ_f τ'_f : BC.Value}
    {τs τs' : List BC.Value}
    (hf : τ_f.EndLifetimes D Alpha τ'_f)
    (hlen : τs.length = τs'.length)
    (hs : ∀ i (hi : i < τs.length),
      BC.Value.EndLifetimes D Alpha τs[i] τs'[i]) :
    (latestFuture τ_f τs).shape = (latestFuture τ'_f τs').shape := by
  induction τs generalizing τs' τ_f τ'_f with
  | nil =>
      cases τs' with
      | nil => exact hf.shape.symm
      | cons τ τs => simp at hlen
  | cons τ τs ih =>
      cases τs' with
      | nil => simp at hlen
      | cons τ' τs' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          apply ih (hs 0 (by simp)) hlen
          intro i hi
          have h := hs (Nat.succ i) (by simp; omega)
          change BC.Value.EndLifetimes D Alpha τs[i] τs'[i] at h
          exact h

private theorem Value.EndLifetimes.toBCShape
    {Alpha : Finset Lifetime} :
    ∀ {v v' : Value}, v.EndLifetimes D Alpha v' →
      v.toBC.shape = v'.toBC.shape := by
  intro v v' h
  induction h with
  | lit hsource hout =>
      subst_vars
      rfl
  | var hsource hout hinner ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
  | tuple hsource hout hlen hends ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape, BC.Shape.tuple.injEq]
      apply List.ext_getElem
      · simpa using hlen
      · intro i hi hi'
        simpa only [List.getElem_map] using ih i (by simpa using hi)
  | mutLoan hsource hout hf hlen hs =>
      subst_vars
      rename_i vis _ _ _ _ _ _ _
      /- EndValue-MutLoan preserves the visibility flag, so both values take the same
         ToBc-MutLoan rule; BC value shapes erase the loan wrapper, so both branches
         reduce to the shape of the latest future view. -/
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact latestFuture_shape_end hf hlen hs
      | true =>
          simp only [Value.toBC, BC.Value.shape]
          exact latestFuture_shape_end hf hlen hs
  | mutBorrow hsource hout hp hc ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hp.shape.symm ih
  | cyclicMutLoan hsource hout hf hlen hs =>
      subst_vars
      rename_i vis _ _ _ _ _ _
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact latestFuture_shape_end hf hlen hs
      | true =>
          simp only [Value.toBC, BC.Value.shape]
          exact latestFuture_shape_end hf hlen hs
  | cyclicMutBorrow hsource hout hp hc _ _ =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hp.shape.symm hc.shape.symm
  | deadMutBorrowNone hsource hout hp hc
  | deadMutBorrowSome hsource hout hp hc _ _ =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg₂ BC.Shape.mutBorrow hp.shape.symm hc.shape.symm
  | virtualMutLoan hsource hout _ hf hlen hs _ =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact latestFuture_shape_end hf hlen hs
  | fakeMutLoan hsource hout _ ih =>
      subst_vars
      simpa only [Value.toBC, BC.Value.shape] using ih
  | shrLoan hsource hout _ ih =>
      subst_vars
      rename_i vis _ _ _
      /- As for a mutable loan: the flag is preserved, and both ToBc rules give a
         BC value whose shape is the payload's. -/
      cases vis with
      | false =>
          simp only [Value.toBC]
          exact ih
      | true =>
          simp only [Value.toBC, BC.Value.shape]
          exact ih
  | shrBorrow hsource hout _ hb
  | deadShrBorrowNone hsource hout hb
  | deadShrBorrowSome hsource hout hb _ _ =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg BC.Shape.shrBorrow hb.shape.symm
  | box hsource hout _ ih =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact congrArg BC.Shape.box ih
  | botNone hsource hout hc
  | botSome hsource hout _ hc =>
      subst_vars
      simp only [Value.toBC, BC.Value.shape]
      exact hc.toShape
  | adt hsource hout hlenτ hendsτ hlenυ hendsυ ih =>
      rename_i T n? cons αs τs ρs υs υs'
      subst_vars
      -- `End-Adt` preserves both `n?` and `cons`, so both conversions take the
      -- same branch of `Value.toBC`; the type arguments and the fields
      -- keep their shapes.
      have hτ' : τs.map BC.Value.shape = ρs.map BC.Value.shape := by
        refine List.ext_getElem (by simpa using hlenτ) ?_
        intro j hj hj'
        simp only [List.length_map] at hj hj'
        simpa only [List.getElem_map] using (hendsτ j hj).shape.symm
      -- both branches of `Value.toBC` produce `BC.Shape.adt` over the type
      -- arguments, so the fields play no role
      match hn : n?, hc : cons with
      | some n, true =>
          subst hn; subst hc
          simp only [Value.toBC, BC.Value.shape]
          rw [hτ']
      | some n, false =>
          subst hn; subst hc
          simp only [Value.toBC, BC.Value.shape]
          rw [hτ']
      | none, _ =>
          subst hn
          simp only [Value.toBC, BC.Value.shape]
          rw [hτ']

/-- The BC-level companion of `latestFuture_shape_end`: the selected future of
the ended sequence is an ending of the selected future of the source. -/
private theorem latestFuture_end
    {Alpha : Finset Lifetime} {τ_f τ'_f : BC.Value}
    {τs τs' : List BC.Value}
    (hf : τ_f.EndLifetimes D Alpha τ'_f)
    (hlen : τs.length = τs'.length)
    (hs : ∀ i (hi : i < τs.length),
      BC.Value.EndLifetimes D Alpha τs[i] τs'[i]) :
    (latestFuture τ_f τs).EndLifetimes D Alpha (latestFuture τ'_f τs') := by
  induction τs generalizing τs' τ_f τ'_f with
  | nil =>
      cases τs' with
      | nil => exact hf
      | cons τ τs => simp at hlen
  | cons τ τs ih =>
      cases τs' with
      | nil => simp at hlen
      | cons τ' τs' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          apply ih (hs 0 (by simp)) hlen
          intro i hi
          have h := hs (Nat.succ i) (by simp; omega)
          change BC.Value.EndLifetimes D Alpha τs[i] τs'[i] at h
          exact h

/-- **Ending a lifetime group preserves well-formedness of the BC conversion.**

`Value.WellFormed.toBC` says the conversion of a well-formed LLBCα value is a
well-formed BC type; this says that property survives `EndValue`. Together they
let the `CompatType` transport lemmas below assume only that the *source* LLBCα
value is well formed, rather than taking BC well-formedness of the ended value
and the ended type as extra hypotheses. -/
private theorem Value.EndLifetimes.toBC_wellFormed (hD : D.WellFormed) {Δ : TyVarCtx}
    {Alpha : Finset Lifetime} :
    ∀ {v v' : Value}, v.EndLifetimes D Alpha v' →
      BC.Value.WellFormed D Δ.toBC v.toBC →
      BC.Value.WellFormed D Δ.toBC v'.toBC := by
  intro v v' h
  induction h with
  | lit hsource hout => subst_vars; exact fun hwf => hwf
  | var hsource hout hinner ih =>
      subst_vars
      intro hwf
      simpa only [Value.toBC] using hwf
  | tuple hsource hout hlen hends ih =>
      rename_i vs vs'
      subst_vars
      intro hwf
      simp only [Value.toBC, BC.Value.WellFormed.tuple_iff] at hwf ⊢
      intro τ hτ
      obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hτ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hw
      exact ih i (by omega) (hwf _ (List.mem_map.mpr
        ⟨vs[i], List.getElem_mem (by omega), rfl⟩))
  | mutLoan hsource hout hf hlen hs =>
      subst_vars
      rename_i vis _ _ _ _ _ _ _
      intro hwf
      /- ToBc-MutLoan-Visible keeps the BC mutable-loan wrapper, which carries no
         well-formedness obligation of its own; ToBc-MutLoan-Hidden drops it. -/
      cases vis with
      | false =>
          simp only [Value.toBC] at hwf ⊢
          exact ((latestFuture_end hf hlen hs).wellFormed_compat hD).1.mp hwf
      | true =>
          simp only [Value.toBC, BC.Value.WellFormed.mutLoan_iff] at hwf ⊢
          exact ((latestFuture_end hf hlen hs).wellFormed_compat hD).1.mp hwf
  | mutBorrow hsource hout hp hc ih =>
      subst_vars
      intro hwf
      simp only [Value.toBC, BC.Value.WellFormed.mutBorrow_iff] at hwf ⊢
      obtain ⟨hcompat, hwfp, hwfc⟩ := hwf
      have hwfp' := (hp.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfp
      have hwfc' := ih hwfc
      exact ⟨BC.Compat.ofShape hwfp' hwfc'
          (hp.shape.trans (hcompat.toShape.trans (Value.EndLifetimes.toBCShape hc))),
        hwfp', hwfc'⟩
  | deadMutBorrowNone hsource hout hp hc =>
      subst_vars
      intro hwf
      simp only [Value.toBC, BC.Value.WellFormed.mutBorrow_iff] at hwf ⊢
      obtain ⟨hcompat, hwfp, hwfc⟩ := hwf
      have hwfp' := (hp.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfp
      have hwfc' := (hc.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfc
      exact ⟨BC.Compat.ofShape hwfp' hwfc'
          (hp.shape.trans (hcompat.toShape.trans hc.shape.symm)),
        hwfp', hwfc'⟩
  | deadMutBorrowSome hsource hout hp hc hinner ih =>
      subst_vars
      intro hwf
      simp only [Value.toBC, BC.Value.WellFormed.mutBorrow_iff] at hwf ⊢
      obtain ⟨hcompat, hwfp, hwfc⟩ := hwf
      have hwfp' := (hp.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfp
      have hwfc' := (hc.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfc
      exact ⟨BC.Compat.ofShape hwfp' hwfc'
          (hp.shape.trans (hcompat.toShape.trans hc.shape.symm)),
        hwfp', hwfc'⟩
  | cyclicMutLoan hsource hout hf hlen hs =>
      subst_vars
      rename_i vis _ _ _ _ _ _
      intro hwf
      cases vis with
      | false =>
          simp only [Value.toBC] at hwf ⊢
          exact ((latestFuture_end hf hlen hs).wellFormed_compat hD).1.mp hwf
      | true =>
          simp only [Value.toBC, BC.Value.WellFormed.mutLoan_iff] at hwf ⊢
          exact ((latestFuture_end hf hlen hs).wellFormed_compat hD).1.mp hwf
  | cyclicMutBorrow hsource hout hp hc hinner ih =>
      subst_vars
      intro hwf
      simp only [Value.toBC, BC.Value.WellFormed.mutBorrow_iff] at hwf ⊢
      obtain ⟨hcompat, hwfp, hwfc⟩ := hwf
      have hwfp' := (hp.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfp
      have hwfc' := (hc.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfc
      exact ⟨BC.Compat.ofShape hwfp' hwfc'
          (hp.shape.trans (hcompat.toShape.trans hc.shape.symm)),
        hwfp', hwfc'⟩
  | virtualMutLoan hsource hout hinner hf hlen hs ih =>
      subst_vars
      intro hwf
      simp only [Value.toBC, BC.Value.WellFormed.mutLoan_iff] at hwf ⊢
      exact ((latestFuture_end hf hlen hs).wellFormed_compat hD).1.mp hwf
  | fakeMutLoan hsource hout hinner ih =>
      subst_vars
      intro hwf
      simp only [Value.toBC, BC.Value.WellFormed.mutLoan_iff] at hwf ⊢
      exact ih hwf
  | shrLoan hsource hout hinner ih =>
      subst_vars
      rename_i vis _ _
      intro hwf
      cases vis with
      | false =>
          simp only [Value.toBC] at hwf ⊢
          exact ih hwf
      | true =>
          simp only [Value.toBC, BC.Value.WellFormed.shrLoan_iff] at hwf ⊢
          exact ih hwf
  | shrBorrow hsource hout h₀ hb =>
      subst_vars
      intro hwf
      simp only [Value.toBC, BC.Value.WellFormed.shrBorrow_iff] at hwf ⊢
      exact (hb.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwf
  | deadShrBorrowNone hsource hout hb =>
      subst_vars
      intro hwf
      simp only [Value.toBC, BC.Value.WellFormed.shrBorrow_iff] at hwf ⊢
      exact (hb.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwf
  | deadShrBorrowSome hsource hout hb hinner ih =>
      subst_vars
      intro hwf
      simp only [Value.toBC, BC.Value.WellFormed.shrBorrow_iff] at hwf ⊢
      exact (hb.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwf
  | box hsource hout hinner ih =>
      subst_vars
      intro hwf
      simp only [Value.toBC, BC.Value.WellFormed.box_iff] at hwf ⊢
      exact ih hwf
  | botNone hsource hout hc =>
      subst_vars
      intro hwf
      simp only [Value.toBC, BC.Value.WellFormed.bot_iff] at hwf ⊢
      exact (BC.Compat.wellFormed_iff hD hc).mp hwf
  | botSome hsource hout hinner hc ih =>
      subst_vars
      intro hwf
      simp only [Value.toBC, BC.Value.WellFormed.bot_iff] at hwf ⊢
      exact (BC.Compat.wellFormed_iff hD hc).mp hwf
  | adt hsource hout hlenτ hendsτ hlenυ hendsυ ih =>
      rename_i T n? cons αs τs ρs υs υs'
      subst_vars
      intro hwf
      /- The folded ADT at the arguments is what both branches of
         `Value.toBC` read; `End-Adt` ends those arguments pointwise. -/
      have hadtEnd : (BC.Value.adt T αs τs).EndLifetimes D Alpha
          (.adt T (BC.endLftArgs Alpha αs) ρs) :=
        .adt rfl rfl hlenτ hendsτ
      match hn : n?, hc : cons with
      | some n, true =>
          subst hn; subst hc
          simp only [Value.toBC, BC.Value.WellFormed.cons_iff] at hwf ⊢
          obtain ⟨hwfAdt, ⟨T_d, hd, hn', hlenf, hcompatf⟩, hwfυs⟩ := hwf
          have hwfAdt' := (hadtEnd.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfAdt
          obtain ⟨⟨T_d₀, hd₀, hlenβ, hlenT⟩, hwfτs⟩ :=
            BC.Value.WellFormed.adt_iff.mp hwfAdt
          obtain rfl := hd.unique hd₀
          obtain ⟨⟨T_d₁, hd₁, hlenβ', hlenT'⟩, hwfρs⟩ :=
            BC.Value.WellFormed.adt_iff.mp hwfAdt'
          obtain rfl := hd.unique hd₁
          -- the declared field types are ended alongside the arguments
          obtain ⟨hlenFields, hendsFields⟩ :=
            BC.TypeDecl.fieldTypes_endLifetimes (Δ := Δ.toBC)
              (T_d := T_d) (n := n) (αs := αs)
              (hD.wellFormedCtors hd)
              ⟨hD, hlenT, hlenT'.trans hlenτ.symm ▸ hlenT', hwfτs, hwfρs,
                by
                  refine List.ext_getElem (by simpa using hlenτ) ?_
                  intro j hj hj'
                  simp only [List.length_map] at hj hj'
                  simpa only [List.getElem_map] using (hendsτ j hj).shape.symm⟩
              hlenτ hendsτ rfl
          refine ⟨hwfAdt', ⟨T_d, hd, hn', ?_, ?_⟩, ?_⟩
          · simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlenf ⊢
            omega
          · intro k hk hk'
            simp only [List.getElem_map]
            simp only [BC.TypeDecl.fieldTypes, List.length_map] at hk
            have hkυ : k < υs.length := by
              simp only [List.length_map] at hk'; omega
            have hsrc := hcompatf k (by
                simp only [BC.TypeDecl.fieldTypes, List.length_map]; omega)
              (by simp only [List.length_map]; omega)
            simp only [List.getElem_map] at hsrc
            have hwfSrcField :=
              BC.TypeDecl.fieldTypes_wellFormed hD (Δ := Δ.toBC) hd hwfAdt
                (n := n) k (by
                  simp only [BC.TypeDecl.fieldTypes, List.length_map]; omega)
            have hwfTgtField :=
              BC.TypeDecl.fieldTypes_wellFormed hD (Δ := Δ.toBC) hd hwfAdt'
                (n := n) k (by
                  simp only [BC.TypeDecl.fieldTypes, List.length_map]; omega)
            refine BC.Compat.ofShape hwfTgtField
              (ih k hkυ (hwfυs _ (List.mem_map.mpr
                ⟨υs[k], List.getElem_mem hkυ, rfl⟩))) ?_
            refine Eq.trans ?_ (hsrc.toShape.trans
              (Value.EndLifetimes.toBCShape (hendsυ k hkυ)))
            exact (hendsFields k (by
              simp only [BC.TypeDecl.fieldTypes, List.length_map]; omega)).shape
          · intro υ hυ
            obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hυ
            obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hw
            exact ih k (by omega) (hwfυs _ (List.mem_map.mpr
              ⟨υs[k], List.getElem_mem (by omega), rfl⟩))
      | some n, false =>
          subst hn; subst hc
          simp only [Value.toBC] at hwf ⊢
          exact (hadtEnd.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwf
      | none, _ =>
          subst hn
          simp only [Value.toBC] at hwf ⊢
          exact (hadtEnd.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwf

theorem CompatType.endLifetimes {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Alpha : Finset Lifetime} {v v' : Value} {τ τ' : BC.Value}
    (hcompat : CompatType D v τ)
    (hwfv : v.BCWellFormed D Δ)
    (hendv : v.EndLifetimes D Alpha v')
    (hend : τ.EndLifetimes D Alpha τ') :
    CompatType D v' τ' := by
  rcases hcompat with ⟨τ_v, hto, hcompat⟩
  /- Everything is derived from well-formedness of the source: `Value.toBC`
     preserves it, `Compat` transports it to `τ`, and both endings preserve
     it — on the LLBCα side by `Value.EndLifetimes.toBC_wellFormed` and on the
     BC side by `BC.Value.EndLifetimes.wellFormed_compat`. -/
  have hwfsrc : BC.Value.WellFormed D Δ.toBC v.toBC :=
    Value.BCWellFormed.toBC hwfv
  have hwfv' : BC.Value.WellFormed D Δ.toBC v'.toBC :=
    Value.EndLifetimes.toBC_wellFormed hD hendv hwfsrc
  have hwfτ : BC.Value.WellFormed D Δ.toBC τ :=
    (BC.Compat.wellFormed_iff hD hcompat).mp (hto.toBC_eq ▸ hwfsrc)
  have hwfτ' : BC.Value.WellFormed D Δ.toBC τ' :=
    (hend.wellFormed_compat hD (Δ := Δ.toBC)).1.mp hwfτ
  refine ⟨v'.toBC, ToBC.total (hendv.consIndexed hto.consIndexed),
    BC.Compat.ofShape hwfv' hwfτ' ?_⟩
  exact hendv.toBCShape.symm.trans
    ((congrArg BC.Value.shape hto.toBC_eq).trans
      (hcompat.toShape.trans hend.shape.symm))

private theorem CompatType.endValue {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Alpha : Finset Lifetime} {v v' : Value} {τ : BC.Value}
    (hcompat : CompatType D v τ)
    (hwfv : v.BCWellFormed D Δ)
    (hendv : v.EndLifetimes D Alpha v') :
    CompatType D v' τ := by
  rcases hcompat with ⟨τ_v, hto, hcompat⟩
  have hwfsrc : BC.Value.WellFormed D Δ.toBC v.toBC :=
    Value.BCWellFormed.toBC hwfv
  have hwfv' : BC.Value.WellFormed D Δ.toBC v'.toBC :=
    Value.EndLifetimes.toBC_wellFormed hD hendv hwfsrc
  have hwfτ : BC.Value.WellFormed D Δ.toBC τ :=
    (BC.Compat.wellFormed_iff hD hcompat).mp (hto.toBC_eq ▸ hwfsrc)
  refine ⟨v'.toBC, ToBC.total (hendv.consIndexed hto.consIndexed),
    BC.Compat.ofShape hwfv' hwfτ ?_⟩
  exact hendv.toBCShape.symm.trans
    ((congrArg BC.Value.shape hto.toBC_eq).trans hcompat.toShape)

private theorem Value.EndLifetimes.deadMutBorrowNone_inv
    {Alpha : Finset Lifetime} {α : Option Lifetime}
    {τ_p τ_c : BC.Value} {out : Value}
    (h : Value.EndLifetimes D Alpha
      (.deadMutBorrow α τ_p τ_c none) out) :
    ∃ τ'_p τ'_c,
      out = .deadMutBorrow α τ'_p τ'_c none ∧
      τ_p.EndLifetimes D Alpha τ'_p ∧
      τ_c.EndLifetimes D Alpha τ'_c := by
  cases h with
  | deadMutBorrowNone hsource hout hp hc =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, hp, hc⟩
  | _ => simp at *

private theorem Value.EndLifetimes.deadMutBorrowSome_inv
    {Alpha : Finset Lifetime} {α : Option Lifetime}
    {τ_p τ_c : BC.Value} {v out : Value}
    (h : Value.EndLifetimes D Alpha
      (.deadMutBorrow α τ_p τ_c (some v)) out) :
    ∃ τ'_p τ'_c v',
      out = .deadMutBorrow α τ'_p τ'_c (some v') ∧
      τ_p.EndLifetimes D Alpha τ'_p ∧
      τ_c.EndLifetimes D Alpha τ'_c ∧
      v.EndLifetimes D Alpha v' := by
  cases h with
  | deadMutBorrowSome hsource hout hp hc hv =>
      injection hsource with _ _ _ hopt
      injection hopt with hvalue
      subst hvalue
      subst_vars
      exact ⟨_, _, _, rfl, hp, hc, hv⟩
  | _ => simp at *

private theorem Value.EndLifetimes.shrBorrow_inv
    {Alpha : Finset Lifetime} {ℓ : LoanId} {P : Projs}
    {α₀ : Lifetime} {τ₀ τ : BC.Value} {α : Option Lifetime}
    {out : Value}
    (h : Value.EndLifetimes D Alpha
      (.shrBorrow ℓ P α₀ τ₀ α τ) out) :
    ∃ τ'₀ τ',
      out = .shrBorrow ℓ P α₀ τ'₀ α τ' ∧
      τ₀.EndLifetimes D Alpha τ'₀ ∧ τ.EndLifetimes D Alpha τ' := by
  cases h with
  | shrBorrow hsource hout h₀ hb =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, h₀, hb⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.deadShrBorrowNone_inv
    {Alpha : Finset Lifetime} {α : Option Lifetime}
    {τ : BC.Value} {out : Value}
    (h : Value.EndLifetimes D Alpha (.deadShrBorrow α τ none) out) :
    ∃ τ', out = .deadShrBorrow α τ' none ∧
      τ.EndLifetimes D Alpha τ' := by
  cases h with
  | deadShrBorrowNone hsource hout hb =>
      injection hsource
      subst_vars
      exact ⟨_, rfl, hb⟩
  | _ => simp at *

private theorem Value.EndLifetimes.deadShrBorrowSome_inv
    {Alpha : Finset Lifetime} {α : Option Lifetime}
    {τ : BC.Value} {v out : Value}
    (h : Value.EndLifetimes D Alpha (.deadShrBorrow α τ (some v)) out) :
    ∃ τ' v', out = .deadShrBorrow α τ' (some v') ∧
      τ.EndLifetimes D Alpha τ' ∧ v.EndLifetimes D Alpha v' := by
  cases h with
  | deadShrBorrowSome hsource hout hb hv =>
      injection hsource with _ _ hopt
      injection hopt with hvalue
      subst hvalue
      subst_vars
      exact ⟨_, _, rfl, hb, hv⟩
  | _ => simp at *

private theorem Value.EndLifetimes.fakeMutLoan_inv
    {Alpha : Finset Lifetime} {α : Option Lifetime}
    {v out : Value}
    (h : Value.EndLifetimes D Alpha (.fakeMutLoan α v) out) :
    ∃ v', out = .fakeMutLoan α v' ∧ v.EndLifetimes D Alpha v' := by
  cases h with
  | fakeMutLoan hsource hout hv =>
      injection hsource with _ hvalue
      subst hvalue
      subst_vars
      exact ⟨_, rfl, hv⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.mutLoan_inv
    {Alpha : Finset Lifetime} {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {out : Value}
    (h : Value.EndLifetimes D Alpha (.mutLoan vis ℓ α₀ α τ_f τs) out) :
    ∃ τ'_f τs', out = .mutLoan vis ℓ α₀ α τ'_f τs' ∧
      τ_f.EndLifetimes D Alpha τ'_f ∧
      ∃ hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length),
          BC.Value.EndLifetimes D Alpha τs[i] τs'[i] := by
  cases h with
  | mutLoan hsource hout hf hlen hs =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, hf, hlen, hs⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.cyclicMutLoan_inv
    {Alpha : Finset Lifetime} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {τ_f : BC.Value} {τs : List BC.Value} {out : Value}
    (h : Value.EndLifetimes D Alpha (.cyclicMutLoan vis ℓ α τ_f τs) out) :
    ∃ τ'_f τs', out = .cyclicMutLoan vis ℓ α τ'_f τs' ∧
      τ_f.EndLifetimes D Alpha τ'_f ∧
      ∃ hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length),
          BC.Value.EndLifetimes D Alpha τs[i] τs'[i] := by
  cases h with
  | cyclicMutLoan hsource hout hf hlen hs =>
      injection hsource
      subst_vars
      exact ⟨_, _, rfl, hf, hlen, hs⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.cyclicMutBorrow_inv
    {Alpha : Finset Lifetime} {ℓ : LoanId} {β : Option Lifetime}
    {τ_p τ_c : BC.Value} {v out : Value}
    (h : Value.EndLifetimes D Alpha (.cyclicMutBorrow ℓ β τ_p τ_c v) out) :
    ∃ τ'_p τ'_c v',
      out = .cyclicMutBorrow ℓ β τ'_p τ'_c v' ∧
      τ_p.EndLifetimes D Alpha τ'_p ∧
      τ_c.EndLifetimes D Alpha τ'_c ∧
      v.EndLifetimes D Alpha v' := by
  cases h with
  | cyclicMutBorrow hsource hout hp hc hv =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, rfl, hp, hc, hv⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.virtualMutLoan_inv
    {Alpha : Finset Lifetime} {α₀ α : Lifetime}
    {v : Value} {τ_f : BC.Value} {τs : List BC.Value} {out : Value}
    (h : Value.EndLifetimes D Alpha
      (.virtualMutLoan α₀ α v τ_f τs) out) :
    ∃ v' τ'_f τs',
      out = .virtualMutLoan α₀ α v' τ'_f τs' ∧
      v.EndLifetimes D Alpha v' ∧
      τ_f.EndLifetimes D Alpha τ'_f ∧
      ∃ hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length),
          BC.Value.EndLifetimes D Alpha τs[i] τs'[i] := by
  cases h with
  | virtualMutLoan hsource hout hv hf hlen hs =>
      injection hsource
      subst_vars
      exact ⟨_, _, _, rfl, hv, hf, hlen, hs⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.shrLoan_inv
    {Alpha : Finset Lifetime} {vis : Bool} {ℓ : LoanId} {α : Option Lifetime}
    {v out : Value}
    (h : Value.EndLifetimes D Alpha (.shrLoan vis ℓ α v) out) :
    ∃ v', out = .shrLoan vis ℓ α v' ∧ v.EndLifetimes D Alpha v' := by
  cases h with
  | shrLoan hsource hout hv =>
      injection hsource
      subst_vars
      refine ⟨_, rfl, ?_⟩
      simpa using hv
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.box_inv
    {Alpha : Finset Lifetime} {v out : Value}
    (h : Value.EndLifetimes D Alpha (.box v) out) :
    ∃ v', out = .box v' ∧ v.EndLifetimes D Alpha v' := by
  cases h with
  | box hsource hout hv =>
      injection hsource
      subst_vars
      exact ⟨_, rfl, hv⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.botNone_inv
    {Alpha : Finset Lifetime} {τ : BC.Value} {out : Value}
    (h : Value.EndLifetimes D Alpha (.bot none τ) out) :
    ∃ τ', out = .bot none τ' ∧ BC.Compat D τ τ' := by
  cases h with
  | botNone hsource hout hc =>
      injection hsource with _ hτ
      subst hτ
      subst hout
      exact ⟨_, rfl, hc⟩
  | _ => simp at *

private theorem Value.EndLifetimes.botSome_inv
    {Alpha : Finset Lifetime} {v : Value} {τ : BC.Value}
    {out : Value}
    (h : Value.EndLifetimes D Alpha (.bot (some v) τ) out) :
    ∃ v' τ', out = .bot (some v') τ' ∧ v.EndLifetimes D Alpha v' ∧
      BC.Compat D τ τ' := by
  cases h with
  | botSome hsource hout hv hc =>
      injection hsource with hopt hτ
      injection hopt with hvalue
      subst hvalue
      subst hτ
      subst hout
      exact ⟨_, _, rfl, hv, hc⟩
  | _ => simp at *

/-- LLBCα shared typing is preserved when an endable lifetime group is ended
    in the observed BC type. -/
theorem SharedSubtypeVT.endLifetimesCtx {Δ : TyVarCtx}
    (hD : D.WellFormed)
    {Γ Γ' : LftCtx} {Alpha : Finset Lifetime}
    (hctx : SharedEndCtx Γ Γ' Alpha)
    {v v' : Value} {τ τ' : BC.Value}
    (hty : SharedSubtypeVT D Δ Γ v τ)
    (hwfv : v.BCWellFormed D Δ)
    (hwfτ : BC.Value.WellFormed D Δ.toBC τ)
    (hendv : v.EndLifetimes D Alpha v')
    (hend : τ.EndLifetimes D Alpha τ') :
    SharedSubtypeVT D Δ Γ' v' τ' := by
  revert hwfτ
  revert v' τ'
  induction hty generalizing Γ' with
  | lit hv hτ =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      cases hendv with
      | lit hsource hout =>
        injection hsource
        subst_vars
        cases hend with
        | lit hsource hout =>
          simp only [BC.Literal.Val.toType] at hsource
          injection hsource
          subst_vars
          exact .lit rfl (by simp only [BC.Literal.Val.toType])
        | _ => simp_all [BC.Literal.Val.toType]
      | _ => simp only [reduceCtorEq] at *
  | var hv hτ hcontains =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      cases hendv with
      | var hsource hout hinner =>
        injection hsource
        subst_vars
        cases hend with
        | var hsourceBC houtBC =>
          injection hsourceBC
          subst_vars
          exact .var rfl rfl hcontains
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | tuple hv hτ hlenType htypes ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      cases hendv with
      | tuple hsource hout hlenV hendsV =>
        injection hsource
        subst_vars
        cases hend with
        | tuple hsource hout hlenT hendsT =>
          injection hsource
          subst_vars
          exact .tuple rfl rfl
            (hlenV.symm.trans (hlenType.trans hlenT))
            (fun i hi =>
              ih i (by grind) hctx
                (Values.BCWellFormed.get hwfv i (by grind))
                (hendsV i (by grind)) (hendsT i (by grind))
                (BC.Value.WellFormed.tuple_iff.mp hwfτ _ (List.getElem_mem _)))
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | mutBorrow hv hτ hα hpromise hcurrent ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      cases hendv with
      | mutBorrow hsource hout hendp hendc =>
        injection hsource
        subst_vars
        obtain ⟨τ'''_p, τ'_c, houtT, hendp', hendc'⟩ :=
          hend.mutBorrow_inv
        rw [houtT]
        exact .mutBorrow rfl rfl
          (hctx.lftLeLeft hα)
          (hpromise.endLifetimes hD hwfv.2.1 hendp hendp')
          (ih hctx hwfv.2.2 hendc hendc'
            (BC.Value.WellFormed.mutBorrow_iff.mp hwfτ).2.2)
      | _ => simp only [reduceCtorEq] at *
  | @deadMutBorrow Γ₀ v₀ τ₀ α β τ_p τ'_p τ_c τ'_c
      v_inner hv hτ hα hpromise hcurrent =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      obtain ⟨τ'''_p, τ'_c, rfl, hendp', hendc'⟩ :=
        hend.mutBorrow_inv
      cases v_inner with
      | none =>
          obtain ⟨τ''_p, τ''_c, rfl, hendp, hendc⟩ :=
            hendv.deadMutBorrowNone_inv
          exact .deadMutBorrow rfl rfl
            (hctx.lftLeLeft hα)
            (hpromise.endLifetimes hD hwfv.2.1 hendp hendp')
            (hcurrent.endLifetimes hD hctx.endCtx hwfv.2.2 hendc hendc')
      | some v_inner =>
          obtain ⟨τ''_p, τ''_c, v'_inner, rfl,
            hendp, hendc, hendInner⟩ := hendv.deadMutBorrowSome_inv
          exact .deadMutBorrow rfl rfl
            (hctx.lftLeLeft hα)
            (hpromise.endLifetimes hD hwfv.2.1 hendp hendp')
            (hcurrent.endLifetimes hD hctx.endCtx hwfv.2.2.1 hendc hendc')
  | deadMutBorrowSkip hv hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      obtain ⟨τ'_p, τ'_c, v'_inner, rfl,
        hendp, hendc, hendInner⟩ := hendv.deadMutBorrowSome_inv
      exact .deadMutBorrowSkip rfl (ih hctx hwfv.2.2.2 hendInner hend hwfτ)
  | @cyclicMutBorrow Γ₀ v₀ τ₀ ℓ α β τ_p τ_c τ'_p τ'_c v_c
      hv hτ hα hpromise hcurrent =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      obtain ⟨τ'''_p, τ'''_c, rfl, hendp', hendc'⟩ :=
        hend.mutBorrow_inv
      obtain ⟨τ''_p, τ''_c, v'_c, rfl, hendp, hendc, hendInner⟩ :=
        hendv.cyclicMutBorrow_inv
      exact .cyclicMutBorrow rfl rfl
        (hctx.lftLeLeft hα)
        (hpromise.endLifetimes hD hwfv.2.1 hendp hendp')
        (hcurrent.endLifetimes hD hctx.endCtx hwfv.2.2.1 hendc hendc')
  | shrBorrow hv hτ hα hshared =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      obtain ⟨τ'₀, τ'_b, rfl, hend₀, hendb⟩ :=
        hendv.shrBorrow_inv
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrBorrow_inv
      exact .shrBorrow rfl rfl
        (hctx.lftLeLeft hα)
        (hshared.endLifetimes hD hctx.endCtx hwfv.1 hend₀ hend')
  | @deadShrBorrow Γ₀ v₀ τ₀ α β τ_b τ_inner
      v_inner hv hτ hα hshared =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrBorrow_inv
      cases v_inner with
      | none =>
          obtain ⟨τ'_b, rfl, hendb⟩ :=
            hendv.deadShrBorrowNone_inv
          exact .deadShrBorrow rfl rfl
            (hctx.lftLeLeft hα)
            (hshared.endLifetimes hD hctx.endCtx hwfv hendb hend')
      | some v_inner =>
          obtain ⟨τ'_b, v'_inner, rfl, hendb, hendInner⟩ :=
            hendv.deadShrBorrowSome_inv
          exact .deadShrBorrow rfl rfl
            (hctx.lftLeLeft hα)
            (hshared.endLifetimes hD hctx.endCtx hwfv.1 hendb hend')
  | deadShrBorrowSkip hv hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      obtain ⟨τ'_b, v'_inner, rfl, hendb, hendInner⟩ :=
        hendv.deadShrBorrowSome_inv
      exact .deadShrBorrowSkip rfl (ih hctx hwfv.2 hendInner hend hwfτ)
  | @mutLoan Γ₀ v₀ τ₀ vis ℓ α₀ α β τ_f τ_view τ_seq
      hv hα hmem hshared =>
      intro v' τ' hendv hend hwfτ
      subst hv
      obtain ⟨τ'_f, τ'_seq, rfl, hendf, hlen, hendseq⟩ :=
        hendv.mutLoan_inv
      obtain ⟨τ'_view, hmem', hendview⟩ :=
        List.exists_of_mem_left_indexed
          (xs := τ_f :: τ_seq) (ys := τ'_f :: τ'_seq)
          (by simp [hlen])
          (fun i hi => by
            cases i with
            | zero => exact hendf
            | succ i =>
                simpa only [List.getElem_cons_succ] using
                  hendseq i (by simpa using hi))
          hmem
      have hsource :
          (BC.Value.mutLoan β τ_view).EndLifetimes D Alpha
            (.mutLoan (BC.endLifetime Alpha β) τ'_view) := by
        by_cases hβ : BC.LftMem β Alpha
        · simpa [BC.endLifetime, hβ] using
            (BC.Value.EndLifetimes.mutLoanDead
              (Alpha := Alpha) rfl rfl hβ hendview)
        · simpa [BC.endLifetime, hβ] using
            (BC.Value.EndLifetimes.mutLoanLive
              (Alpha := Alpha) rfl rfl hβ hendview)
      have hwfview : BC.Value.WellFormed D Δ.toBC τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hwfv.1
        · exact hwfv.2 _ hmem'
      exact .mutLoan rfl
        (hctx.lftLeRight hα) hmem'
        (hshared.endLifetimes hD hctx.endCtx
          (BC.Value.WellFormed.mutLoan_iff.mpr hwfview) hsource hend)
  | @cyclicMutLoan Γ₀ v₀ τ₀ vis ℓ α β τ_f τ_view τ_seq
      hv hmem hshared =>
      intro v' τ' hendv hend hwfτ
      subst hv
      obtain ⟨τ'_f, τ'_seq, rfl, hendf, hlen, hendseq⟩ :=
        hendv.cyclicMutLoan_inv
      obtain ⟨τ'_view, hmem', hendview⟩ :=
        List.exists_of_mem_left_indexed
          (xs := τ_f :: τ_seq) (ys := τ'_f :: τ'_seq)
          (by simp [hlen])
          (fun i hi => by
            cases i with
            | zero => exact hendf
            | succ i =>
                simpa only [List.getElem_cons_succ] using
                  hendseq i (by simpa using hi))
          hmem
      have hsource :
          (BC.Value.mutLoan β τ_view).EndLifetimes D Alpha
            (.mutLoan (BC.endLifetime Alpha β) τ'_view) := by
        by_cases hβ : BC.LftMem β Alpha
        · simpa [BC.endLifetime, hβ] using
            (BC.Value.EndLifetimes.mutLoanDead
              (Alpha := Alpha) rfl rfl hβ hendview)
        · simpa [BC.endLifetime, hβ] using
            (BC.Value.EndLifetimes.mutLoanLive
              (Alpha := Alpha) rfl rfl hβ hendview)
      have hwfview : BC.Value.WellFormed D Δ.toBC τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hwfv.1
        · exact hwfv.2 _ hmem'
      exact .cyclicMutLoan rfl hmem'
        (hshared.endLifetimes hD hctx.endCtx
          (BC.Value.WellFormed.mutLoan_iff.mpr hwfview) hsource hend)
  | @virtualMutLoan Γ₀ v₀ τ₀ α₀ α β v_inner
      τ_f τ_view τ_seq hv hα hmem hshared =>
      intro v' τ' hendv hend hwfτ
      subst hv
      obtain ⟨v'_inner, τ'_f, τ'_seq, rfl,
        hendInner, hendf, hlen, hendseq⟩ :=
        hendv.virtualMutLoan_inv
      obtain ⟨τ'_view, hmem', hendview⟩ :=
        List.exists_of_mem_left_indexed
          (xs := τ_f :: τ_seq) (ys := τ'_f :: τ'_seq)
          (by simp [hlen])
          (fun i hi => by
            cases i with
            | zero => exact hendf
            | succ i =>
                simpa only [List.getElem_cons_succ] using
                  hendseq i (by simpa using hi))
          hmem
      have hsource :
          (BC.Value.mutLoan β τ_view).EndLifetimes D Alpha
            (.mutLoan (BC.endLifetime Alpha β) τ'_view) := by
        by_cases hβ : BC.LftMem β Alpha
        · simpa [BC.endLifetime, hβ] using
            (BC.Value.EndLifetimes.mutLoanDead
              (Alpha := Alpha) rfl rfl hβ hendview)
        · simpa [BC.endLifetime, hβ] using
            (BC.Value.EndLifetimes.mutLoanLive
              (Alpha := Alpha) rfl rfl hβ hendview)
      have hwfview : BC.Value.WellFormed D Δ.toBC τ_view := by
        rcases List.mem_cons.mp hmem with rfl | hmem'
        · exact hwfv.2.1
        · exact hwfv.2.2 _ hmem'
      exact .virtualMutLoan rfl
        (hctx.lftLeRight hα) hmem'
        (hshared.endLifetimes hD hctx.endCtx
          (BC.Value.WellFormed.mutLoan_iff.mpr hwfview) hsource hend)
  | fakeMutLoan hv hτ hα hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.fakeMutLoan_inv
      obtain ⟨τ'', rfl, hend'⟩ := hend.mutLoan_inv
      exact .fakeMutLoan rfl rfl
        (hctx.lftLeRight hα)
        (ih hctx hwfv hendInner hend'
          (BC.Value.WellFormed.mutLoan_iff.mp hwfτ))
  | virtualMutLoanSkip hv hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      obtain ⟨v'_inner, τ'_f, τ'_seq, rfl,
        hendInner, hendf, hlen, hendseq⟩ :=
        hendv.virtualMutLoan_inv
      exact .virtualMutLoanSkip rfl (ih hctx hwfv.1 hendInner hend hwfτ)
  | fakeMutLoanSkip hv hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.fakeMutLoan_inv
      exact .fakeMutLoanSkip rfl (ih hctx hwfv hendInner hend hwfτ)
  | shrLoan hv hτ hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.shrLoan_inv
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrLoan_inv
      exact .shrLoan rfl rfl
        (ih hctx hwfv hendInner hend'
          (BC.Value.WellFormed.shrLoan_iff.mp hwfτ))
  | box hv hτ hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.box_inv
      cases hend with
      | box hsource hout hend' =>
        injection hsource
        subst_vars
        exact .box rfl rfl (ih hctx hwfv hendInner hend'
          (BC.Value.WellFormed.box_iff.mp hwfτ))
      | _ => simp only [reduceCtorEq] at *
  | @botBot Γ₀ v₀ τ₀ v_inner τ_stored τ_b hv hτ hcompat =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      cases hend with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        /- The stored annotation is well formed, and both `End-Bottom` and the
           rule's own `Compat` premise transport that along. -/
        cases v_inner with
        | none =>
            obtain ⟨τ'_s, rfl, hcs⟩ := hendv.botNone_inv
            exact .botBot rfl rfl
              (BC.Compat.ofShape
                ((BC.Compat.wellFormed_iff hD hcs).mp hwfv)
                ((BC.Compat.wellFormed_iff hD hcb).mp
                  ((BC.Compat.wellFormed_iff hD hcompat).mp hwfv))
                (hcs.toShape.symm.trans (hcompat.toShape.trans hcb.toShape)))
        | some v_inner =>
            obtain ⟨v'_inner, τ'_s, rfl, hendInner, hcs⟩ := hendv.botSome_inv
            exact .botBot rfl rfl
              (BC.Compat.ofShape
                ((BC.Compat.wellFormed_iff hD hcs).mp hwfv.1)
                ((BC.Compat.wellFormed_iff hD hcb).mp
                  ((BC.Compat.wellFormed_iff hD hcompat).mp hwfv.1))
                (hcs.toShape.symm.trans (hcompat.toShape.trans hcb.toShape)))
      | _ => simp only [reduceCtorEq] at *
  | botEnter hv hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      obtain ⟨v'_inner, _, rfl, hendInner, _⟩ := hendv.botSome_inv
      exact .botEnter rfl (ih hctx hwfv.2 hendInner hend hwfτ)
  | bot hτ hcompat =>
      intro v' τ' hendv hend hwfτ
      subst hτ
      cases hend with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        /- `End-Bottom` relates the stored annotations by `Compat` rather than
           by `EndLifetimes`, so we end the value and then compose with `hcb`. -/
        obtain ⟨μ, hto, hc⟩ := hcompat.endValue hD hwfv hendv
        have hwfμ : BC.Value.WellFormed D Δ.toBC μ :=
          hto.toBC_eq ▸ Value.EndLifetimes.toBC_wellFormed hD hendv
            (Value.BCWellFormed.toBC hwfv)
        exact .bot rfl ⟨μ, hto,
          BC.Compat.ofShape hwfμ
            ((BC.Compat.wellFormed_iff hD hcb).mp
              ((BC.Compat.wellFormed_iff hD hc).mp hwfμ))
            (hc.toShape.trans hcb.toShape)⟩
      | _ => simp only [reduceCtorEq] at *
  | shrLoanLeft hv hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      obtain ⟨v'_inner, rfl, hendInner⟩ := hendv.shrLoan_inv
      exact .shrLoanLeft rfl (ih hctx hwfv hendInner hend hwfτ)
  | @mutLoanRight Γ₀ v₀ τ₀ α τ_inner hτ hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hτ
      obtain ⟨τ'', rfl, hend'⟩ := hend.mutLoan_inv
      exact .mutLoanRight rfl
        (ih (hctx.kill α) hwfv hendv hend'
          (BC.Value.WellFormed.mutLoan_iff.mp hwfτ))
  | shrLoanRight hτ hinner ih =>
      intro v' τ' hendv hend hwfτ
      subst hτ
      obtain ⟨τ'', rfl, hend'⟩ := hend.shrLoan_inv
      exact .shrLoanRight rfl
        (ih hctx hwfv hendv hend'
          (BC.Value.WellFormed.shrLoan_iff.mp hwfτ))
  | mutBorrowDeadRight hτ hdead hcompat =>
      intro v' τ' hendv hend hwfτ
      subst hτ
      obtain ⟨τ'_p, τ'_c, rfl, hendp, hendc⟩ :=
        hend.mutBorrow_inv
      exact .mutBorrowDeadRight rfl
        (hctx.endCtx.lftDead hdead)
        (hcompat.endLifetimes hD hwfv hendv hend)
  | shrBorrowDeadRight hτ hdead hcompat =>
      intro v' τ' hendv hend hwfτ
      subst hτ
      obtain ⟨τ'_b, rfl, hendb⟩ := hend.shrBorrow_inv
      exact .shrBorrowDeadRight rfl
        (hctx.endCtx.lftDead hdead)
        (hcompat.endLifetimes hD hwfv hendv hend)
  | adt hv hτ hd hcompat hidx hm hfieldTypes hlen hfields ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      cases hendv with
      | adt hsource hout hlenτ hendsτ hlenυ hendsυ =>
        injection hsource
        subst_vars
        cases hend with
        | adt hsourceBC houtBC hlenBC hendsBC =>
          injection hsourceBC
          subst_vars
          rename_i T₀ αs₀ τs₀ τs'₀
          /- Ending lifetimes on the *target* field types `(fieldTypes m αs₀ τs₀)`
             requires a `SubstWfOk`, hence the well-formedness of the BC target
             `.adt T₀ αs₀ τs₀`. That fact is one-sided and is supplied by the
             theorem's `hwfτ` hypothesis. -/
          have hwfTgt : BC.Value.WellFormed D Δ.toBC (.adt T₀ αs₀ τs₀) := hwfτ
          have hwfTgt' :=
            ((BC.Value.EndLifetimes.adt rfl rfl hlenBC hendsBC).wellFormed_compat
              hD (Δ := Δ.toBC)).1.mp hwfTgt
          obtain ⟨⟨T_d₀, hd₀, _, hlenTT⟩, hwfτsT⟩ := BC.Value.WellFormed.adt_iff.mp hwfTgt
          obtain rfl := hd.unique hd₀
          obtain ⟨⟨T_d₁, hd₁, _, hlenTT'⟩, hwfτs'T⟩ := BC.Value.WellFormed.adt_iff.mp hwfTgt'
          obtain rfl := hd.unique hd₁
          /- `SharedSubtype-Adt`'s compatibility premise is transported along the
             two `EndValue` derivations by `BC.Compat.endLifetimes`. -/
          have hcompat' :=
            BC.Compat.endLifetimes hD hcompat hwfv.2.1
              (BC.Value.EndLifetimes.adt rfl rfl hlenτ hendsτ)
              (BC.Value.EndLifetimes.adt rfl rfl hlenBC hendsBC)
          refine .adt rfl rfl hd hcompat'
            rfl hm rfl ?_ ?_
          · simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen ⊢
            omega
          · intro k hk hk'
            exact ih k (by omega)
              (by simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen ⊢
                  omega)
              hctx
              (Values.BCWellFormed.get hwfv.2.2 k (by omega))
              (hendsυ k (by omega))
              ((BC.TypeDecl.fieldTypes_endLifetimes (Δ := Δ.toBC)
                  (hD.wellFormedCtors hd)
                  ⟨hD, hlenTT, hlenTT', hwfτsT, hwfτs'T,
                    by
                      refine List.ext_getElem (by simpa using hlenBC) ?_
                      intro j hj hj'
                      simp only [List.length_map] at hj hj'
                      simpa only [List.getElem_map] using (hendsBC j hj).shape.symm⟩
                  hlenBC hendsBC rfl).2 k
                (by simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen ⊢
                    omega))
              (BC.TypeDecl.fieldTypes_wellFormed hD hd hwfTgt k
                (by simp only [BC.TypeDecl.fieldTypes, List.length_map] at hlen ⊢
                    omega))
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  | cons hv hτ hcompat hlen hfields ih =>
      intro v' τ' hendv hend hwfτ
      subst hv
      subst hτ
      cases hendv with
      | adt hsource hout hlenτ hendsτ hlenυ hendsυ =>
        injection hsource
        subst_vars
        cases hend with
        | cons hsourceBC houtBC hlenBC hendsBC hlenμ hendsμ =>
          injection hsourceBC
          subst_vars
          /- `SharedSubtype-Cons`'s compatibility premise is transported along the
             two `EndValue` derivations by `BC.Compat.endLifetimes`, exactly as in
             the `SharedSubtype-Adt` case; being a compatibility rather than a
             subtyping header, it needs no `EndCtx`. -/
          exact .cons rfl rfl
            (BC.Compat.endLifetimes hD hcompat hwfv.2.1
              (BC.Value.EndLifetimes.adt rfl rfl hlenτ hendsτ)
              (BC.Value.EndLifetimes.adt rfl rfl hlenBC hendsBC))
            (hlenυ.symm.trans (hlen.trans hlenμ))
            (fun k hk =>
              ih k (by grind) hctx
                (Values.BCWellFormed.get hwfv.2.2 k (by grind))
                (hendsυ k (by grind)) (hendsμ k (by grind))
                ((BC.Value.WellFormed.cons_iff.mp hwfτ).2.2 _
                  (List.getElem_mem _)))
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *

private theorem SharedSubtypeVT.endLifetimes {Δ : TyVarCtx} {Γ : LftCtx}
    (hD : D.WellFormed)
    {Alpha : Finset Lifetime}
    (hgroup : BC.IsEndableLftGroup Γ Alpha)
    {v v' : Value} {τ τ' : BC.Value}
    (hty : SharedSubtypeVT D Δ Γ v τ)
    (hwfv : v.BCWellFormed D Δ)
    (hwfτ : BC.Value.WellFormed D Δ.toBC τ)
    (hendv : v.EndLifetimes D Alpha v')
    (hend : τ.EndLifetimes D Alpha τ') :
    SharedSubtypeVT D Δ (Γ.killSet Alpha) v' τ' :=
  hty.endLifetimesCtx hD (SharedEndCtx.ofGroup hgroup) hwfv hwfτ hendv hend

end BorrowCheck.LLBCA

end
