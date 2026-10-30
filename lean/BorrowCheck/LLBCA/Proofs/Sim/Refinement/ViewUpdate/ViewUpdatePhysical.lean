/- Physical constructor unfolding at the enclosing-loan index. -/
module

public import BorrowCheck.LLBCA.Proofs.RetargetComplete
public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.LLBCA.Proofs.Sim.Paths.BCUnfold
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Fresh

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

private theorem Values.AllValidLifetimes.of_get {Γ : LftCtx}
    {vs : List Value}
    (h : ∀ i (hi : i < vs.length), Value.AllValidLifetimes Γ vs[i]) :
    Values.AllValidLifetimes Γ vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => by
        convert h (Nat.succ i) (by simpa using Nat.succ_lt_succ hi) using 1
        simp only [List.getElem_cons_succ])⟩

private theorem Values.WellFormed.of_get {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Α : BC.LftSet} {vs : List Value}
    (h : ∀ i (hi : i < vs.length), Value.WellFormed D Δ Γ Α vs[i]) :
    Values.WellFormed D Δ Γ Α vs := by
  induction vs with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨h 0 (by simp), ih (fun i hi => by
        convert h (Nat.succ i) (by simpa using Nat.succ_lt_succ hi) using 1
        simp only [List.getElem_cons_succ])⟩

private theorem BC.Values.AllValidLifetimes.of_mem {Γ : LftCtx}
    {τs : List BC.Value} (h : ∀ τ ∈ τs, BC.Value.AllValidLifetimes Γ τ) :
    BC.Values.AllValidLifetimes Γ τs := by
  induction τs with
  | nil => exact BC.Values.AllValidLifetimes.ofUnfoldStep trivial
  | cons τ τs ih =>
      exact (BC.Values.AllValidLifetimes.ofUnfoldStep ⟨h τ (by simp), ih (fun σ hσ => h σ (by simp [hσ]))⟩)

/-- Replacing the fields of an ADT value field by field, each replacement keeping the retained
    values of the cyclic families, keeps them for the whole value. -/
theorem Value.CyclicContentsKept.adtFields {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T T' : String} {c c' : Nat} {cons cons' : Bool}
    {αs αs' : Option (List (Option Lifetime))} {τs τs' : List BC.Value}
    {vs outs : List Value} {ηs ηs' : List Lifetime}
    (hlen : outs.length = vs.length)
    (hkeep : ∀ i (hi : i < outs.length) (hi' : i < vs.length),
      Value.CyclicContentsKept D Δ Γ vs[i] outs[i]) :
    Value.CyclicContentsKept D Δ Γ (.adt T c cons αs τs vs ηs)
      (.adt T' c' cons' αs' τs' outs ηs') := by
  constructor
  case left =>
    intro R ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c c₁ hr
    cases R with
    | nil =>
        have heq := hr.det (.base rfl rfl)
        cases heq
    | cons e R' =>
        obtain ⟨ch, hce, hrc⟩ := Read.cons_iff.mp hr
        cases e with
        | field i =>
            simp only [Value.childAt] at hce
            obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hce
            subst hget
            have hi' : i < vs.length := hlen ▸ hi
            obtain ⟨R₀, β₀, σ_p_0, σ_p, σ_c_0, σ_c, c₀, hR₀, htr⟩ := (hkeep i hi hi').1 hrc
            exact ⟨.field i :: R₀, β₀, σ_p_0, σ_p, σ_c_0, σ_c, c₀,
              .fieldAdt rfl (List.getElem?_eq_getElem hi') rfl hR₀, htr⟩
        | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hce
  case right =>
    intro R vis ℓ Α_c β₀ β τ_f τs₁ c₁ hr
    cases R with
    | nil =>
        have heq := hr.det (.base rfl rfl)
        cases heq
    | cons e R' =>
        obtain ⟨ch, hce, hrc⟩ := Read.cons_iff.mp hr
        cases e with
        | field i =>
            simp only [Value.childAt] at hce
            obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hce
            subst hget
            have hi' : i < vs.length := hlen ▸ hi
            obtain ⟨R₀, vis₀, β', σ_f, σs, c₀, hR₀, htr⟩ := (hkeep i hi hi').2 hrc
            exact ⟨.field i :: R₀, vis₀, β', σ_f, σs, c₀,
              .fieldAdt rfl (List.getElem?_eq_getElem hi') rfl hR₀, htr⟩
        | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hce

/-- A physically reached folded ADT can be unfolded to its declared constructor
    at exactly the index supplied by its local well-formedness proof.

    Each field is retargeted from its ordinary `HasType` witness. Freshness
    includes the whole source environment and all previously produced fields.
    The result retains local well-formedness, lifetime validity, and linkage
    to the original environment; no shared-typing-to-ordinary-subtyping
    implication is assumed. -/
theorem Value.retargetFoldedAdt {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {Ω : Env} {Α : BC.LftSet} {π : Path}
    {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime}
    (hD : D.WellFormed) (hΩ : Env.WellFormedAndLive D Δ Γ Ω) (hhw : HiddenWf D Γ Ω)
    (hT : D.HasTypeDecl T T_d)
    (hr : EnvRead Ω π (.adt T c false αs τs vs ηs))
    (hfree : ∀ x ∈ (Value.adt T c false αs τs vs ηs).toBC.lifetimes, x ∉ Γ.hidden)
    (hwf : Value.WellFormed D Δ Γ Α (.adt T c false αs τs vs ηs)) :
    ∃ target : Value,
      Subtype D Δ (.ext Γ) Α Ω.loanSet (.adt T c false αs τs vs ηs) target ∧
      target.toBC = .cons T c τs (T_d.fieldTypes c αs τs (ηs.map some)) ∧
      Value.AllValidLifetimes Γ target ∧
      Value.WellFormed D Δ Γ Α target ∧
      target.MutLoanLinked D Δ Γ ∧
      target.MutBorrowLinked D Δ Γ Ω ∧
      target.SharedBorrowLinked D Δ Γ Ω ∧
      Value.CyclicContentsKept D Δ Γ (.adt T c false αs τs vs ηs) target ∧
      target.retained = (Value.adt T c false αs τs vs ηs).retained := by
  have hal := hΩ.allLive_of_envRead hr
  obtain ⟨⟨T_d', hT', hshape, hαs, hτs, hclt, -, hfields⟩, hwfs, hhead⟩ := hwf
  have hdecl : T_d' = T_d := Option.some.inj (hT'.symm.trans hT)
  subst T_d'
  simp only [Option.getD_some] at hfields
  obtain ⟨hlen, hcompat, htyped⟩ := hfields (T_d.fieldTypes c αs τs (ηs.map some)) rfl
  let targetTypes := T_d.fieldTypes c αs τs (ηs.map some)
  have hlenT : vs.length = targetTypes.length := hlen
  let Good := fun (outs : List Value) (i : Nat)
      (hi : i < vs.length) (hiTarget : i < targetTypes.length)
      (hiOut : i < outs.length) =>
    Subtype D Δ (.ext Γ) Α
        ((Ω.loanSet ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
          (Value.tuple (outs.take i)).loanSet) vs[i] outs[i] ∧
      outs[i].toBC = targetTypes[i] ∧
      Value.AllValidLifetimes Γ outs[i] ∧
      Value.WellFormed D Δ Γ Α outs[i] ∧
      outs[i].MutBorrowLinked D Δ Γ Ω ∧
      outs[i].SharedBorrowLinked D Δ Γ Ω ∧
      Value.CyclicContentsKept D Δ Γ vs[i] outs[i] ∧
      outs[i].retained = vs[i].retained
  have build : ∀ i (hi : i ≤ vs.length),
      ∃ outs : List Value, outs.length = i ∧
        ∀ j (hj : j < i) (hjSource : j < vs.length)
          (hjTarget : j < targetTypes.length) (hjOut : j < outs.length),
          Good outs j hjSource hjTarget hjOut := by
    intro i hi
    induction i with
    | zero => exact ⟨[], rfl, fun _ hj => by omega⟩
    | succ i ih =>
        have hiSource : i < vs.length := by omega
        have hiTarget : i < targetTypes.length := by omega
        obtain ⟨outs, hlenOut, hgood⟩ := ih (by omega)
        have hr_i := hr.append
          (Read.fieldAdt rfl (List.getElem?_eq_getElem hiSource) rfl
            (Read.base rfl rfl))
        have hvalid_i : vs[i].loanSet ⊆
            (Ω.loanSet ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
              (Value.tuple (outs.take i)).loanSet := by
          intro ℓ hℓ
          exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr
            (Or.inl (hr_i.loanSet_subset hℓ))))
        have hal_i : BC.Value.AllValidLifetimes Γ targetTypes[i] :=
          BC.TypeDecl.fieldTypes_allLive hD hT (fun α hα => hal.1 α hα)
            (fun γ hγ => by
              obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
              exact hal.2.2.2 η hη)
            (BC.Values.AllValidLifetimes.of_mem hal.2.1) c (List.getElem_mem hiTarget)
        have hside : Disjoint targetTypes[i].lifetimes vs[i].hiddenAdt ∧ vs[i].HiddenDistinct ∧
            (∀ a ∈ vs[i].hiddenOf, a ∈ Γ.hidden) := by
          have hdisj : Disjoint targetTypes[i].lifetimes vs[i].hiddenAdt := by
            -- The field types are instantiated at the parent's `αs`, `τs` (free of
            -- `Γ.hidden`, which contains the field's hidden lists) and hidden lifetimes `ηs`
            -- (disjoint from the field's hidden lists by `HiddenDistinct` of the parent).
            rw [Finset.disjoint_left]
            intro x hxT hxH
            have hxΓ : x ∈ Γ.hidden := hhw.hiddenOf_hidden hr_i x
              (Multiset.mem_add.mpr (Or.inl (Finset.mem_val.mpr hxH)))
            have hxη : x ∉ ηs := by
              intro hxη
              have hnd : (Value.adt T c false αs τs vs ηs).HiddenDistinct :=
                hhw.hiddenDistinct hr
              have hmemSum : ∀ (l : List Value), ∀ w ∈ l, x ∈ w.hiddenAdtM →
                  x ∈ (l.map fun v => v.hiddenAdtM).sum := by
                intro l
                induction l with
                | nil => intro w hw; simp at hw
                | cons a l ih =>
                    intro w hw hx
                    rw [List.map_cons, List.sum_cons, Multiset.mem_add]
                    rcases List.mem_cons.mp hw with rfl | hw
                    · exact Or.inl hx
                    · exact Or.inr (ih w hw hx)
              have hdisj := (Multiset.nodup_add.mp (by simpa only [Value.HiddenDistinct,
                Value.hiddenAdtM] using hnd)).2.2
              exact Multiset.disjoint_left.mp hdisj
                (hmemSum vs vs[i] (List.getElem_mem hiSource) ((Value.mem_hiddenAdtM _).mpr hxH))
                (by simpa only [Multiset.mem_coe] using hxη)
            exact BC.Value.not_mem_fieldTypes_lifetimes rfl
              (fun hx => hfree x (by simpa [Value.toBC, List.map_eq_flatMap] using hx) hxΓ)
              (fun γ hγ hγx => by
                obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
                exact hxη (Option.some.inj hγx ▸ hη))
              i hiTarget hxT
          exact ⟨hdisj, hhw.hiddenDistinct hr_i, hhw.hiddenOf_hidden hr_i⟩
        have hwf_i := Values.WellFormed.get hwfs i hiSource
        obtain ⟨w, hsu, heu, hw, -, hvalH, -, -, -, hcyc, hretw⟩ :=
          transportTypedBackward hD (Γ' := Γ) (Γh := Γ) (fun _ h => h)
            ((htyped trivial).2.2 i hiSource hiTarget) rfl rfl hvalid_i (hwf_i.mono_allowDead hD)
            (Value.AllValidLifetimesH.of_valid (Values.AllValidLifetimes.get hal.2.2.1 i hiSource))
            hal_i (.refl rfl) hside.1 hside.2.1 hside.2.2
        obtain ⟨hstrict, hcleanup⟩ :=
          w.strictify hD hw hvalH.valid (hsu.strictIslands hD hwf_i.strictIslands)
        have hsubTarget := Subtype.transRule hsu (hcleanup
          ((Ω.loanSet ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet ∪
            (Value.tuple (outs.take i)).loanSet) ∪ vs[i].loanSet))
        obtain ⟨hmutTarget, hsharedTarget⟩ := hsubTarget.linked
          (hΩ.mutBorrowLinked_of_envRead hr_i) (hΩ.sharedBorrowLinked_of_envRead hr_i)
        set target := w.strictView with htarget
        have htoTarget : target.toBC = targetTypes[i] := w.strictView_toBC.trans heu
        have halTarget : Value.AllValidLifetimes Γ target := Value.strictView_allLive hvalH.valid
        have hwfTarget : Value.WellFormed D Δ Γ Α target := hstrict
        have hkeepTarget : Value.CyclicContentsKept D Δ Γ vs[i] target :=
          (Value.CyclicContentsKept.of_cyclicSet hcyc).strictView
        have hretTarget : target.retained = vs[i].retained :=
          (Value.strictView_retained w).trans hretw
        refine ⟨outs ++ [target], by simp [hlenOut], ?_⟩
        intro j hj hjSource hjTarget hjOut
        by_cases hji : j < i
        · have hold := hgood j hji hjSource hjTarget (by omega)
          simpa [Good,
            List.take_append_of_le_length (show j ≤ outs.length by omega),
            List.getElem_append_left (show j < outs.length by omega)] using hold
        · have hjiEq : j = i := by omega
          subst j
          have htakeOut : outs.take i = outs :=
            (List.take_eq_self_iff outs).mpr (by omega)
          simpa [Good, hlenOut, htakeOut,
            List.take_append_of_le_length (show i ≤ outs.length by omega)] using
            (show Subtype D Δ (.ext Γ) Α
                ((Ω.loanSet ∪ (Value.tuple (vs.take i ++ vs.drop (i + 1))).loanSet) ∪
                  (Value.tuple (outs.take i)).loanSet) vs[i] target ∧
              target.toBC = targetTypes[i] ∧
              Value.AllValidLifetimes Γ target ∧
              Value.WellFormed D Δ Γ Α target ∧
              target.MutBorrowLinked D Δ Γ Ω ∧
              target.SharedBorrowLinked D Δ Γ Ω ∧
              Value.CyclicContentsKept D Δ Γ vs[i] target ∧
              target.retained = vs[i].retained from
              ⟨hsubTarget, htoTarget, halTarget, hwfTarget, hmutTarget, hsharedTarget,
                hkeepTarget, hretTarget⟩)
  obtain ⟨outs, hlenOut, hgood⟩ := build vs.length le_rfl
  have hlenTarget : outs.length = targetTypes.length := by omega
  have hto_out : (Value.adt T c true none τs outs ηs).toBC =
      .cons T c τs targetTypes := by
    simp only [Value.toBC]
    exact congrArg (BC.Value.cons T c τs)
      (Values.toBC_map_eq hlenTarget (fun i hi =>
        (hgood i (by omega) (by omega) (by omega) hi).2.1))
  have hheader : (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormedL D Δ.toBC :=
    BC.Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hT, by simp [hαs αs rfl], hτs.symm⟩, (fun _x _hx => (hhead _x _hx).toL)⟩
  have hlayout :
      (BC.Value.adt T ((List.replicate T_d.lifetimes.length none).map BC.LftVar.ofOpt) τs).WellFormedL
        D Δ.toBC :=
    BC.Value.WellFormedL.adt_iff.mpr ⟨⟨T_d, hT, by simp, hτs.symm⟩, (fun _x _hx => (hhead _x _hx).toL)⟩
  have hlenLayout : targetTypes.length =
      (T_d.fieldTypes c (List.replicate T_d.lifetimes.length none) τs (ηs.map some)).length := by
    simp only [targetTypes, BC.TypeDecl.fieldTypes, List.length_map]
  have hwf_out : Value.WellFormed D Δ Γ Α (.adt T c true none τs outs ηs) := by
    refine ⟨⟨T_d, hT, by simp, by simp, hτs, hclt, fun _ => Or.inr (htyped trivial).2.1, ?_⟩,
      Values.WellFormed.of_get (fun i hi =>
        (hgood i (by omega) (by omega) (by omega) hi).2.2.2.1), hhead⟩
    dsimp only
    intro τf hτf
    subst τf
    simp only [Option.getD_none]
    refine ⟨hlenTarget.trans hlenLayout, ?_, by simp⟩
    intro k hk hk'
    show BC.Compat D outs[k].toBC
      (T_d.fieldTypes c (List.replicate T_d.lifetimes.length none) τs (ηs.map some))[k]
    rw [(hgood k (by omega) (by omega) (by omega) hk).2.1]
    have hcl : ∀ τ ∈ τs, τ.Closed := fun τ hτ => (hhead τ hτ).closed _
    exact BC.TypeDecl.fieldTypes_compatRec hD hT hheader hlayout rfl hcl hcl k (by
      change k < targetTypes.length
      omega) hk'
  refine ⟨.adt T c true none τs outs ηs,
    .adt rfl rfl (by simp) (by simp) rfl (fun _ _ => .refl rfl)
      (by simp) hlenOut.symm
      (fun i hi => (hgood i hi hi (by omega) (by omega)).1)
      (by simp), hto_out,
    ⟨Values.AllValidLifetimes.of_get (fun i hi =>
      (hgood i (by omega) (by omega) (by omega) hi).2.2.1), hal.2.2.2⟩,
    hwf_out, hwf_out.mutLoanLinked, ?_, ?_, ?_, ?_⟩
  · intro Q ℓ α₀ α τ_p_0 τ_p v_c hread
    cases hread with
    | fieldAdt hv hlookup hQ hread =>
        injection hv
        subst_vars
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
        rw [← hget] at hread
        exact (hgood _ (by omega) (by omega) (by omega) hi).2.2.2.2.1 hread
    | _ => simp only [reduceCtorEq] at *
  · intro Q ℓ α₀ τ₀ α τ hread
    cases hread with
    | fieldAdt hv hlookup hQ hread =>
        injection hv
        subst_vars
        obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
        rw [← hget] at hread
        exact (hgood _ (by omega) (by omega) (by omega) hi).2.2.2.2.2.1 hread
    | _ => simp only [reduceCtorEq] at *
  · exact Value.CyclicContentsKept.adtFields (by omega)
      (fun i hi hi' => (hgood i hi' hi' (by omega) hi).2.2.2.2.2.2.1)
  · have hmap : outs.map Value.retained = vs.map Value.retained :=
      List.ext_getElem (by simp only [List.length_map]; omega) (fun i h₁ h₂ => by
        simp only [List.length_map] at h₁ h₂
        simp only [List.getElem_map]
        exact (hgood i h₂ h₂ (by omega) h₁).2.2.2.2.2.2.2)
    have key : ∀ l : List Value, l.foldl (fun acc v => acc + v.retained) 0 =
        (l.map Value.retained).foldl (fun acc m => acc + m) 0 :=
      fun l => (List.foldl_map ..).symm
    simp only [Value.retained]
    rw [key outs, key vs, hmap]

end BorrowCheck.LLBCA

end
