module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ForgetMBWf
public import BorrowCheck.LLBCA.Proofs.Sim.Overwritable
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenCtx
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # Reorg-Forget-MutableBorrow: the values of the fold sequence

The fold sequence of LLBCα Reorg-Forget-MutableBorrow keeps a value well formed, valid and
forgettable (inside a borrow): each fold reads a constructor application along a fold path and
writes back the folded value, whose fields are typed in `kill(Γ, β)` by Fold-Value. -/

/-- The fold sequence in the indexed form of the rule. -/
theorem ForgetSteps.indexed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {β : Lifetime}
    {v₀ vN : Value} {n : Nat} {Pis : List PathElems} {γss : List (List Lifetime)}
    {vs us us' : List Value} (h : ForgetSteps D Δ Γ β v₀ vN n Pis γss vs us us') :
    ∃ (hlenPi : Pis.length = γss.length) (hlenγ : γss.length = n) (hlenv : vs.length = n + 1)
      (hlenu : us.length = n) (hlenu' : us'.length = n),
      vs[0] = v₀ ∧ vs[n] = vN ∧
      (∀ k (hk : k < n),
        vs[k].FoldPath Pis[k] ∧
        Read vs[k] Pis[k] us[k] ∧
        FoldValue D Δ Γ (some β) γss[k] us[k] us'[k] ∧
        Write vs[k] Pis[k] us'[k] vs[k + 1]) ∧
      (∀ k (hk : k < n), γss[k] ≠ []) := by
  obtain ⟨hlP, hlγ, hlv, hlu, hlu', h0, hN, hst, hne⟩ := h
  refine ⟨by omega, hlγ, hlv, hlu, hlu', ?_, ?_, fun k hk => ?_, fun k hk => ?_⟩
  · rw [List.getElem?_eq_getElem (by omega)] at h0
    exact Option.some.inj h0
  · rw [List.getElem?_eq_getElem (by omega)] at hN
    exact Option.some.inj hN
  · exact hst k _ _ _ _ _ _ (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
      (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _) (List.getElem?_eq_getElem _)
      (List.getElem?_eq_getElem _)
  · exact hne k _ (List.getElem?_eq_getElem _)

/-- A fold path is a mutable path. -/
theorem Value.FoldPath.mutRead : ∀ {v : Value} {P : PathElems} {u : Value}, v.FoldPath P →
    Read v P u → MutRead v P u
  | _, [], _, _, h => .base rfl (Read.det h (.base rfl rfl))
  | .box w, .deref :: _, _, hf, h => by
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp h
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      exact .derefBox rfl rfl (Value.FoldPath.mutRead (v := w) hf hr)
  | .tuple _, .field _ :: _, _, hf, h => by
      obtain ⟨w, hw, hfw⟩ := hf
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp h
      simp only [Value.childAt] at hc
      rw [hw] at hc
      cases hc
      exact .fieldTuple rfl hw rfl (Value.FoldPath.mutRead hfw hr)
  | .adt _ _ true _ _ _ _ _ _, .field _ :: _, _, hf, h => by
      obtain ⟨w, hw, hfw⟩ := hf
      obtain ⟨c, hc, hr⟩ := Read.cons_iff.mp h
      simp only [Value.childAt] at hc
      rw [hw] at hc
      cases hc
      exact .fieldAdt rfl hw rfl (Value.FoldPath.mutRead hfw hr)

/-- A fold path selects no field of a folded value. -/
theorem Value.FoldPath.unfoldedPath : ∀ {v : Value} {P : PathElems}, v.FoldPath P →
    v.UnfoldedPath P
  | _, [], _ => .nil rfl
  | .box w, .deref :: _, hf =>
      .step rfl rfl (fun hv _ => by cases hv) (Value.FoldPath.unfoldedPath (v := w) hf)
  | .tuple _, .field _ :: _, hf => by
      obtain ⟨w, hw, hfw⟩ := hf
      exact .step rfl (by simpa [Value.childAt] using hw) (fun hv _ => by cases hv)
        (Value.FoldPath.unfoldedPath hfw)
  | .adt _ _ true _ _ _ _ _ _, .field _ :: _, hf => by
      obtain ⟨w, hw, hfw⟩ := hf
      exact .step rfl (by simpa [Value.childAt] using hw)
        (fun hv _ => by
          injection hv with _ _ hc
          exact hc.symm)
        (Value.FoldPath.unfoldedPath hfw)

/-- A fold path crosses no bottom. -/
theorem Value.FoldPath.bot_not_mem : ∀ {v : Value} {P : PathElems}, v.FoldPath P →
    PathElem.bot ∉ P
  | _, [], _ => by simp
  | .box _, .deref :: _, h => by
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.FoldPath.bot_not_mem (v := _) h
  | .tuple _, .field _ :: _, h => by
      obtain ⟨w, -, hw⟩ := h
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.FoldPath.bot_not_mem hw
  | .adt _ _ true _ _ _ _ _ _, .field _ :: _, h => by
      obtain ⟨w, -, hw⟩ := h
      simp only [List.mem_cons, reduceCtorEq, false_or]
      exact Value.FoldPath.bot_not_mem hw

/-- A fold path is visible. -/
theorem Value.FoldPath.visibleAlong : ∀ {v : Value} {P : PathElems}, v.FoldPath P →
    v.VisibleAlong P
  | _, [], _ => trivial
  | .box w, .deref :: _, hf => Value.FoldPath.visibleAlong (v := w) hf
  | .tuple _, .field _ :: _, hf => by
      obtain ⟨w, hw, hfw⟩ := hf
      exact ⟨w, hw, Value.FoldPath.visibleAlong hfw⟩
  | .adt _ _ true _ _ _ _ _ _, .field _ :: _, hf => by
      obtain ⟨w, hw, hfw⟩ := hf
      exact ⟨w, hw, Value.FoldPath.visibleAlong hfw⟩

/-- `Value.WellFormed.foldNode` at a fold anchor `ζ`: the fields are typed in `kill(Γ, ζ)`. -/
theorem Value.WellFormed.foldNodeAt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat} {τs τs' : List BC.Value}
    {αs' : List (Option Lifetime)} {υs : List Value} {γs : List Lifetime} {T_d : BC.TypeDecl}
    {ζ : Option Lifetime} {φ : Bool}
    (hD : D.WellFormed)
    (hold : (Value.adt T n true none τs υs [] none false).WellFormed D Δ Γ Α ad)
    (hT : D.HasTypeDecl T T_d) (hlenα : αs'.length = T_d.lifetimes.length)
    (hlenτ : τs.length = τs'.length)
    (hγ : γs.length = (T_d.ctorExists n).length) (hnd : γs.Nodup) (hne : ζ ≠ none → γs ≠ [])
    (hτs' : ∀ τ ∈ τs', BC.Value.WellFormed D Δ.toBC τ)
    (hty : ∀ k (hk : k < υs.length) (hk' : k < (T_d.fieldTypes n αs' τs' (γs.map some)).length),
      HasType D Δ (Γ.kill ζ) Α υs[k] (T_d.fieldTypes n αs' τs' (γs.map some))[k]) :
    (Value.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs ζ
      φ).WellFormed D Δ Γ Α ad := by
  obtain ⟨T_d', hT', -, -, hτl, hn, -, -, hlen, -, -, hvs, -⟩ := hold
  obtain rfl := hT.unique hT'
  refine ⟨T_d, hT, ?_, ?_, ?_, hn, ?_, ?_, ?_⟩
  · simp
  · intro a t ha
    simp only [Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    have hτl' : τs'.length = T_d.typeVars.length := hlenτ ▸ hτl
    exact ⟨hlenα, ⟨αs', τs', rfl, hlenα, hτl'⟩, adtHeader_wellFormed hT hlenα hτl' hτs',
      BC.SubtypeM.refl rfl⟩
  · rw [← hlenτ]
    exact hτl
  · intro h
    cases h
  · intro _
    exact ⟨hγ, hnd, hne⟩
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
  have hlen' : υs.length = (T_d.fieldTypes n αs' τs' (γs.map some)).length := by
    rw [hlen]
    simp [BC.TypeDecl.length_fieldTypes]
  refine ⟨hlen', fun k hk hk' => ?_, fun _ k hk hk' => hty k hk hk', hvs, hτs'⟩
  have hw := Values.WellFormed.getElem hvs k hk
  exact BC.SubtypeM.toCompat hD (hty k hk hk') ((hw.weak hD).toBCWF)

/-- A BC type compatible with a well-formed one is well formed. -/
theorem BC.Value.WellFormed.of_compat {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {τ τ' : BC.Value} (hc : BC.Compat D τ τ') (h : τ.WellFormed D Δ) : τ'.WellFormed D Δ := by
  have hcl : τ'.Closed := (BC.Compat.closed_iff hD hc).mp h.toV.closed
  exact (show τ'.WellFormedV D Δ from
    ⟨hcl, (BC.Compat.wellFormedL_iff hD hc h.toV.closed).mp h.toV.toL⟩).toWF

/-- **A fold at the anchor `β` is well formed** in a context `Γw` into which the field typings of
    Fold-Value move (`hlift`, for types avoiding `X`), and keeps the BC shape. -/
theorem FoldValue.wellFormedAt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γw : BC.LftCtx}
    {β : Lifetime} {γs : List Lifetime} {u u' : Value} {X : List Lifetime}
    (hD : D.WellFormed) (hfv : FoldValue D Δ Γ (some β) γs u u') (hne : γs ≠ [])
    (huW : u.WellFormed D Δ Γw ∅) (huX : ∀ a ∈ u.toBC.lifetimes, a ∉ X)
    (hX : ∀ a ∈ Γ.live, a ∉ X) (hγ : ∀ a ∈ γs, a ∈ Γ.live)
    (hu'v : u'.toBC.AllValidLifetimes Γ)
    (hlift : ∀ τ₀ τ₁ : BC.Value, (∀ a ∈ τ₀.lifetimes, a ∉ X) → (∀ a ∈ τ₁.lifetimes, a ∉ X) →
      τ₀.WellFormedL D Δ.toBC → τ₀.Closed → τ₁.Closed →
      BC.Subtype D Δ.toBC (Γ.kill (some β)) ∅ τ₀ τ₁ →
      BC.Subtype D Δ.toBC (Γw.kill (some β)) ∅ τ₀ τ₁) :
    u'.WellFormed D Δ Γw ∅ ∧ u'.toBC.shape = u.toBC.shape := by
  cases hfv with
  | @value T T_d n αs' τs τs' τf υs φ hv₀ hv₁ hT hn hlenα hlenτ hcomp hγl hnd hτf hlenυ hty
      hφ =>
  subst hv₀ hv₁ hτf
  have hτsW : ∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, h⟩ := huW
    exact h
  have hvs : Values.WellFormed D Δ Γw ∅ υs := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, h, _⟩ := huW
    exact h
  have hτs' : ∀ τ ∈ τs', BC.Value.WellFormed D Δ.toBC τ := by
    intro τ hτ
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
    exact BC.Value.WellFormed.of_compat hD (hcomp j (hlenτ ▸ hj))
      (hτsW _ (List.getElem_mem _))
  have hv' : (BC.Value.adt T (αs'.map BC.LftVar.ofOpt) τs').AllValidLifetimes Γ := by
    have h := hu'v
    simp only [Value.toBC] at h
    rw [bind_pure_ofOpt] at h
    exact h
  obtain ⟨hαv, hτv⟩ := BC.Value.AllValidLifetimes_adt.mp hv'
  have hτf_valid : ∀ τ ∈ T_d.fieldTypes n αs' τs' (γs.map some), τ.AllValidLifetimes Γ :=
    fun τ hτ => BC.TypeDecl.fieldTypes_allLive hD hT
      (fun α hα => BC.LftLiveOptV_ofOpt.mp (hαv _ (List.mem_map_of_mem hα))) hτv n
      (fun γ hγ' => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hγ'
        exact hγ a ha) hτ
  refine ⟨Value.WellFormed.foldNodeAt hD huW hT hlenα hlenτ hγl hnd (fun _ => hne) hτs'
    fun k hk hk' => ?_, ?_⟩
  · have hwk := Values.WellFormed.getElem hvs k hk
    unfold HasType
    refine hlift _ _ (fun a ha => huX a ?_) (fun a ha => hX a (BC.Value.lifetimes_allLive
      (hτf_valid _ (List.getElem_mem _)) a ha)) (hwk.weak hD).toBC (hwk.weak hD).toBC_closed
      (BC.TypeDecl.fieldTypes_getElem_closed hD hT
        (BC.Values.LC_iff.mpr fun τ hτ => BC.Value.WellFormed.closed τ (hτs' τ hτ)) k hk')
      (hty k hk hk')
    simp only [Value.toBC, BC.Value.lifetimes]
    exact mem_foldl_union_lifetimes.mpr (.inr ⟨_, List.mem_map_of_mem (List.getElem_mem hk), ha⟩)
  · simp only [Value.toBC, BC.Value.shape]
    congr 1
    refine List.ext_getElem (by simp [hlenτ]) fun j h₁ h₂ => ?_
    simp only [List.getElem_map]
    exact ((hcomp j (by simpa using h₂)).toShape).symm

/-- **The fold sequence keeps validity** in `Γv`, where the anchor `β` is live and the folded
    headers are valid. -/
theorem ForgetSteps.allValid {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γv : BC.LftCtx}
    {β : Lifetime} {v₀ vN : Value} {n : Nat} {Pis : List PathElems}
    {γss : List (List Lifetime)} {vs us us' : List Value}
    (h : ForgetSteps D Δ Γ β v₀ vN n Pis γss vs us us')
    (hv₀ : v₀.AllValidLifetimes Γv) (hβ : β ∈ Γv.live)
    (hhd : ∀ u' ∈ us', u'.toBC.AllValidLifetimes Γv) :
    vN.AllValidLifetimes Γv := by
  obtain ⟨hlP, hlγ, hlv, hlu, hlu', h0, hN, hst, -⟩ := h.indexed
  suffices key : ∀ k (hk : k ≤ n), (vs[k]'(by omega)).AllValidLifetimes Γv by
    rw [← hN]
    exact key n le_rfl
  intro k
  induction k with
  | zero =>
      intro _
      rw [h0]
      exact hv₀
  | succ k ih =>
      intro hk
      obtain ⟨-, hrd, hfv, hwr⟩ := hst k (by omega)
      have hu := (ih (by omega)).read hrd
      have hu'v := hhd (us'[k]'(by omega)) (List.getElem_mem _)
      refine (ih (by omega)).write hwr ?_
      cases hfv with
      | value hv₀' hv₁' =>
          rw [hv₀'] at hu
          rw [hv₁'] at hu'v ⊢
          simp only [Value.toBC] at hu'v
          rw [bind_pure_ofOpt] at hu'v
          obtain ⟨hαv, hτv⟩ := BC.Value.AllValidLifetimes_adt.mp hu'v
          exact ⟨fun α hα => BC.LftLiveOptV_ofOpt.mp (hαv _ (List.mem_map_of_mem hα)), hτv,
            hu'v, hβ, hu.2⟩


/-- Forgettability of a box is that of its content, inside a borrow. -/
theorem Forgettable.inv_box {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {v : Value}
    (h : Forgettable D Δ Γ Α inside (.box v)) : Forgettable D Δ Γ Α true v := by
  cases h with
  | box htarget hinner =>
      injection htarget with hv
      subst hv
      exact hinner
  | _ => contradiction

/-- Forgettability of a tuple gives that of its components. -/
theorem Forgettable.inv_tuple {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {vs : List Value}
    (h : Forgettable D Δ Γ Α inside (.tuple vs)) :
    ∀ i (hi : i < vs.length), Forgettable D Δ Γ Α inside vs[i] := by
  cases h with
  | tuple htarget hcomponents =>
      injection htarget with hvs
      subst hvs
      exact hcomponents
  | _ => contradiction

/-- Forgettability of an ADT value: the premises of Forgettable-Adt. -/
theorem Forgettable.inv_adt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {inside : Bool} {T : String} {n : Nat} {cons : Bool}
    {αs? : Option AdtHeader} {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool}
    (h : Forgettable D Δ Γ Α inside (.adt T n cons αs? τs vs ηs ζ φ)) :
    ∃ T_d, D.HasTypeDecl T T_d ∧ (cons = true ↔ αs? = none) ∧
      T_d.typeVars.length = τs.length ∧ n < T_d.constructors.length ∧
      vs.length = (T_d.ctor n).fields.length ∧
      (cons = false ∧ φ = false →
        ∃ αs θ₀, αs? = some (αs, θ₀) ∧ T_d.lifetimes.length = αs.length ∧
          BC.Forgettable D Δ.toBC Γ Α inside (.adt T (αs.map BC.LftVar.ofOpt) τs)) ∧
      ∀ k (hk : k < vs.length), Forgettable D Δ (Γ.extend ηs
        (ζ.toList.flatMap fun ζ => ηs.map fun η => (⟨some ζ, some η⟩ : BC.LftOptConstraint)))
        Α inside vs[k] := by
  cases h with
  | adt htarget hd hshape hlenτ hn hlenvs hclause hΓh hfields =>
      injection htarget with hT hn' hc ha hτ hvs hη hζ hφ
      subst hT hn' hc ha hτ hvs hη hζ hφ hΓh
      exact ⟨_, hd, hshape, hlenτ, hn, hlenvs, hclause, hfields⟩
  | _ => contradiction

/-- Forgettability inside a borrow moves along a write at a fold path of a well-formed value. -/
theorem Forgettable.foldPath_write {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γw : BC.LftCtx}
    {Α Αw : BC.LftSet} {ad : Bool} {v : Value} {P : PathElems} {u' v' : Value}
    (hf : v.FoldPath P) (hwf : v.WellFormed D Δ Γw Αw ad) (h : Forgettable D Δ Γ Α true v)
    (hw : Write v P u' v') (hu' : Forgettable D Δ Γ Α true u') :
    Forgettable D Δ Γ Α true v' := by
  induction hw generalizing Αw with
  | base _ hout =>
      rw [hout]
      exact hu'
  | derefBox hv hp hout _ ih =>
      subst hv hp hout
      exact .box rfl (ih hf hwf h.inv_box hu')
  | @fieldTuple _ _ _ w _ ws i _ _ hv hg hp hout hw' ih =>
      subst hv hp hout
      have hi := (List.getElem?_eq_some_iff.mp hg).1
      have hwi : ws[i] = w := (List.getElem?_eq_some_iff.mp hg).2
      have hc := h.inv_tuple
      obtain ⟨w', hw', hfw⟩ := hf
      rw [hg] at hw'
      cases hw'
      have hnew : Forgettable D Δ Γ Α true _ :=
        ih hfw (hwi ▸ Values.WellFormed.getElem hwf i hi) (hwi ▸ hc i hi) hu'
      refine .tuple rfl fun j hj => ?_
      rw [List.getElem_set]
      split
      · exact hnew
      · exact hc j (by simpa using hj)
  | @fieldAdt _ _ _ w _ T n cons a τs ws ηs ζ φ i _ _ hv hg hp hout hw' ih =>
      subst hv hp hout
      cases cons
      · simp [Value.FoldPath] at hf
      have hi := (List.getElem?_eq_some_iff.mp hg).1
      have hwi : ws[i] = w := (List.getElem?_eq_some_iff.mp hg).2
      obtain ⟨T_d, hT, -, -, -, -, hct, -, -, -, -, hvs, -⟩ := hwf
      obtain ⟨T_d', hT', hshape, hlenτ, hn, hlenvs, hclause, hfields⟩ := h.inv_adt
      obtain ⟨rfl, rfl, -⟩ := hct rfl
      have hΓ : Γ.extend [] ((none : Option Lifetime).toList.flatMap fun ζ =>
          ([] : List Lifetime).map fun η => (⟨some ζ, some η⟩ : BC.LftOptConstraint)) = Γ := by
        simpa using BC.LftCtx.extend_nil_nil Γ
      rw [hΓ] at hfields
      obtain ⟨w', hw', hfw⟩ := hf
      rw [hg] at hw'
      cases hw'
      have hnew : Forgettable D Δ Γ Α true _ :=
        ih hfw (hwi ▸ Values.WellFormed.getElem hvs i hi)
          (hwi ▸ hfields i hi) hu'
      refine .adt rfl hT' hshape hlenτ hn (by simpa using hlenvs) hclause rfl fun j hj => ?_
      rw [hΓ, List.getElem_set]
      split
      · exact hnew
      · exact hfields j (by simpa using hj)
  | _ =>
      subst_vars
      simp [Value.FoldPath] at hf

/-- **A fold at the anchor `β` keeps forgettability inside a borrow**, when its existential
    lifetimes are live. -/
theorem FoldValue.forgettable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ₀ : BC.LftCtx}
    {Α : BC.LftSet} {β : Lifetime} {γs : List Lifetime} {u u' : Value}
    (hfv : FoldValue D Δ Γ₀ (some β) γs u u') (hγ : ∀ a ∈ γs, a ∈ Γ.live)
    (hu : Forgettable D Δ Γ Α true u) : Forgettable D Δ Γ Α true u' := by
  cases hfv with
  | value hv₀ hv₁ hT hn hlenα hlenτ hcomp hγl hnd hτf hlenυ hty hφ =>
  subst hv₀ hv₁
  obtain ⟨T_d', hT', -, hlenτ', hn', hlenvs, -, hfields⟩ := hu.inv_adt
  have hΓ : Γ.extend [] ((none : Option Lifetime).toList.flatMap fun ζ =>
      ([] : List Lifetime).map fun η => (⟨some ζ, some η⟩ : BC.LftOptConstraint)) = Γ := by
    simpa using BC.LftCtx.extend_nil_nil Γ
  rw [hΓ] at hfields
  have hC := BC.anchorConstraints_longer (some β) γs
  refine .adt rfl hT' (by simp) (hlenτ'.trans hlenτ) hn' hlenvs (fun h => ?_) rfl
    fun k hk => ?_
  · exact absurd (hφ.mpr (by simp)) (by simp [h.2])
  · exact (hfields k hk).mono (BC.Ctx.Le.extend_anchor_of_live (BC.Ctx.Le.refl Γ) hγ)
      fun η _ hη => (BC.LftCtx.mem_extend_live_iff_of_longer hC).mpr (.inl hη)

/-- Forgettability inside a borrow moves to a value read at a fold path of a well-formed
    value. -/
theorem Forgettable.foldPath_read {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γw : BC.LftCtx}
    {Α Αw : BC.LftSet} {ad : Bool} {v : Value} {P : PathElems} {u : Value}
    (hf : v.FoldPath P) (hwf : v.WellFormed D Δ Γw Αw ad) (h : Forgettable D Δ Γ Α true v)
    (hr : MutRead v P u) : Forgettable D Δ Γ Α true u := by
  induction hr generalizing Αw with
  | base _ hv =>
      rw [hv]
      exact h
  | derefBox hv hp _ ih =>
      subst hv hp
      exact ih hf hwf h.inv_box
  | fieldTuple hv hg hp _ ih =>
      subst hv hp
      have hi := (List.getElem?_eq_some_iff.mp hg).1
      have hwi := (List.getElem?_eq_some_iff.mp hg).2
      obtain ⟨w', hw', hfw⟩ := hf
      rw [hg] at hw'
      cases hw'
      exact ih hfw (hwi ▸ Values.WellFormed.getElem hwf _ hi) (hwi ▸ h.inv_tuple _ hi)
  | @fieldAdt _ _ _ T n cons a τs ws i _ _ ηs ζ φ hv hg hp _ ih =>
      subst hv hp
      cases cons
      · simp [Value.FoldPath] at hf
      have hi := (List.getElem?_eq_some_iff.mp hg).1
      have hwi := (List.getElem?_eq_some_iff.mp hg).2
      obtain ⟨T_d, hT, -, -, -, -, hct, -, -, -, -, hvs, -⟩ := hwf
      obtain ⟨-, -, -, -, -, -, -, hfields⟩ := h.inv_adt
      obtain ⟨rfl, rfl, -⟩ := hct rfl
      have hΓ : Γ.extend [] ((none : Option Lifetime).toList.flatMap fun ζ =>
          ([] : List Lifetime).map fun η => (⟨some ζ, some η⟩ : BC.LftOptConstraint)) = Γ := by
        simpa using BC.LftCtx.extend_nil_nil Γ
      rw [hΓ] at hfields
      obtain ⟨w', hw', hfw⟩ := hf
      rw [hg] at hw'
      cases hw'
      exact ih hfw (hwi ▸ Values.WellFormed.getElem hvs _ hi) (hwi ▸ hfields _ hi)
  | _ =>
      subst_vars
      simp [Value.FoldPath] at hf

/-- **The fold sequence keeps well-formedness** in a context `Γw` into which the field typings of
    Fold-Value move (`hlift`, for types avoiding `X`), and the BC view keeps avoiding `X`: the
    folded headers are valid in `Γ`, whose live lifetimes avoid `X`. -/
theorem ForgetSteps.wellFormed {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γw : BC.LftCtx}
    {β : Lifetime} {v₀ vN : Value} {n : Nat} {Pis : List PathElems}
    {γss : List (List Lifetime)} {vs us us' : List Value} {X : List Lifetime}
    (hD : D.WellFormed) (h : ForgetSteps D Δ Γ β v₀ vN n Pis γss vs us us')
    (hv₀ : v₀.WellFormed D Δ Γw ∅) (hX₀ : ∀ a ∈ v₀.toBC.lifetimes, a ∉ X)
    (hX : ∀ a ∈ Γ.live, a ∉ X) (hγ : ∀ a ∈ γss.flatten, a ∈ Γ.live)
    (hhd : ∀ u' ∈ us', u'.toBC.AllValidLifetimes Γ)
    (hlift : ∀ τ₀ τ₁ : BC.Value, (∀ a ∈ τ₀.lifetimes, a ∉ X) → (∀ a ∈ τ₁.lifetimes, a ∉ X) →
      τ₀.WellFormedL D Δ.toBC → τ₀.Closed → τ₁.Closed →
      BC.Subtype D Δ.toBC (Γ.kill (some β)) ∅ τ₀ τ₁ →
      BC.Subtype D Δ.toBC (Γw.kill (some β)) ∅ τ₀ τ₁)
    {Γf : BC.LftCtx} (hf₀ : Forgettable D Δ Γf ∅ true v₀)
    (hγf : ∀ a ∈ γss.flatten, a ∈ Γf.live) :
    vN.WellFormed D Δ Γw ∅ ∧ (∀ a ∈ vN.toBC.lifetimes, a ∉ X) ∧
      Forgettable D Δ Γf ∅ true vN := by
  obtain ⟨hlP, hlγ, hlv, hlu, hlu', h0, hN, hst, hne⟩ := h.indexed
  suffices key : ∀ k (hk : k ≤ n), (vs[k]'(by omega)).WellFormed D Δ Γw ∅ ∧
      (∀ a ∈ (vs[k]'(by omega)).toBC.lifetimes, a ∉ X) ∧
      Forgettable D Δ Γf ∅ true (vs[k]'(by omega)) by
    rw [← hN]
    exact key n le_rfl
  intro k
  induction k with
  | zero =>
      intro _
      rw [h0]
      exact ⟨hv₀, hX₀, hf₀⟩
  | succ k ih =>
      intro hk
      obtain ⟨hfp, hrd, hfv, hwr⟩ := hst k (by omega)
      obtain ⟨ihW, ihX, ihF⟩ := ih (by omega)
      have hmr := hfp.mutRead hrd
      have huW := ihW.mutRead hmr
      have huX : ∀ a ∈ us[k].toBC.lifetimes, a ∉ X := fun a ha =>
        ihX a (Read.toBC_lifetimes_subset hrd hfp.visibleAlong ha)
      have hu'v := hhd (us'[k]'(by omega)) (List.getElem_mem _)
      have hγk : ∀ a ∈ γss[k], a ∈ Γ.live := fun a ha =>
        hγ a (List.mem_flatten.mpr ⟨γss[k]'(by omega), List.getElem_mem _, ha⟩)
      obtain ⟨hnewW, hshape⟩ : us'[k].WellFormed D Δ Γw ∅ ∧
          us'[k].toBC.shape = us[k].toBC.shape :=
        hfv.wellFormedAt hD (hne k (by omega)) huW huX hX hγk hu'v hlift
      have hγkf : ∀ a ∈ γss[k], a ∈ Γf.live := fun a ha =>
        hγf a (List.mem_flatten.mpr ⟨γss[k]'(by omega), List.getElem_mem _, ha⟩)
      have huF : Forgettable D Δ Γf ∅ true us[k] := ihF.foldPath_read hfp ihW hmr
      refine ⟨ihW.write_pres hwr hmr hnewW hshape hfp.bot_not_mem hfp.unfoldedPath hD,
        fun a ha => ?_, Forgettable.foldPath_write hfp ihW ihF hwr (hfv.forgettable hγkf huF)⟩
      rcases Finset.mem_union.mp (hwr.toBC_lifetimes_subset ha) with ha | ha
      · exact ihX a ha
      · exact hX a (BC.Value.lifetimes_allLive hu'v a ha)

/-! ### Positions across the forget, for `frozen_kill_steps` -/

theorem Values.mem_initLfts_of_get {a : Lifetime} :
    ∀ {vs : List Value} {i : Nat} {w : Value}, vs[i]? = some w → a ∈ w.initLfts →
      a ∈ Values.initLfts vs
  | [], _, _, h, _ => by simp at h
  | v :: vs, 0, w, h, ha => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      exact Finset.mem_union_left _ ha
  | v :: vs, i + 1, w, h, ha => by
      simp only [List.getElem?_cons_succ] at h
      exact Finset.mem_union_right _ (Values.mem_initLfts_of_get h ha)

/-- The initial lifetime of a mutable borrow at a visible position is an initial lifetime of the
    value. -/
theorem Read.initLfts_of_visible {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ₀ τ : BC.Value} {w : Value} : ∀ {v : Value} {P : PathElems},
    Read v P (.mutBorrow ℓ α₀ α τ₀ τ w) → v.VisibleAlong P → α₀ ∈ v.initLfts
  | v, [], hr, _ => by
      cases Read.det hr (.base rfl rfl)
      simp [Value.initLfts]
  | v, e :: P, hr, hv => by
      obtain ⟨c, hc, hcP⟩ := Read.cons_iff.mp hr
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨u, hu, huP⟩ := hv
              simp only [Value.childAt] at hc
              rw [hc] at hu
              cases hu
              exact Values.mem_initLfts_of_get hc (Read.initLfts_of_visible hcP huP)
          | _ => simp [Value.VisibleAlong] at hv
      | mutBorrow =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              exact Finset.mem_union_right _ (Read.initLfts_of_visible hcP hv)
          | _ => simp [Value.VisibleAlong] at hv
      | fakeMutLoan =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.initLfts]
              exact Read.initLfts_of_visible hcP hv
          | _ => simp [Value.VisibleAlong] at hv
      | shrLoan =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.initLfts]
              exact Read.initLfts_of_visible hcP hv
          | _ => simp [Value.VisibleAlong] at hv
      | resLoan res =>
          cases res with
          | true =>
              cases e with
              | loan =>
                  simp only [Value.childAt, Option.some.injEq] at hc
                  subst hc
                  simp only [Value.initLfts, if_true]
                  exact Finset.mem_union_right _ (Read.initLfts_of_visible hcP hv)
              | _ => simp [Value.VisibleAlong] at hv
          | false =>
              cases e with
              | _ => simp [Value.VisibleAlong] at hv
      | box =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.initLfts]
              exact Read.initLfts_of_visible hcP hv
          | _ => simp [Value.VisibleAlong] at hv
      | adt T n cons =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨u, hu, huP⟩ := hv
                  simp only [Value.childAt] at hc
                  rw [hc] at hu
                  cases hu
                  exact Values.mem_initLfts_of_get hc (Read.initLfts_of_visible hcP huP)
              | _ => simp [Value.VisibleAlong] at hv
          | false =>
              cases e with
              | _ => simp [Value.VisibleAlong] at hv
      | ifThenElse =>
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.initLfts]
              exact Read.initLfts_of_visible hcP hv
          | _ => simp [Value.VisibleAlong] at hv
      | _ =>
          cases e with
          | _ => simp [Value.VisibleAlong] at hv

/-- An unfolded path selects no field of a folded value it crosses. -/
theorem Value.UnfoldedPath.not_folded {T : String} {n : Nat} {a : Option AdtHeader}
    {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {e : PathElem} {S : PathElems} : ∀ {v : Value} {Q : PathElems},
    v.UnfoldedPath (Q ++ e :: S) → Read v Q (.adt T n false a τs vs ηs ζ φ) → False
  | v, [], hu, hr => by
      cases Read.det hr (.base rfl rfl)
      cases hu with
      | nil h => simp at h
      | step hP hc hadt _ =>
          injection hP with he _
          subst he
          cases e with
          | field f => exact absurd (hadt rfl rfl) (by simp)
          | _ => simp [Value.childAt] at hc
  | v, q :: Q, hu, hr => by
      obtain ⟨c, hc, hcQ⟩ := Read.cons_iff.mp hr
      exact Value.UnfoldedPath.not_folded (Value.UnfoldedPath.tail (by simpa using hu) hc) hcQ

/-- **One fold write keeps the folded values, read forward.** -/
theorem Write.foldPath_read_fwd_folded {v v' u u' : Value} {P R : PathElems}
    {T : String} {n : Nat} {a : Option AdtHeader} {τs : List BC.Value} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hfp : v.FoldPath P) (hr : Read v P u) (hw : Write v P u' v')
    (hc : ∀ e, u.childAt e = u'.childAt e)
    (hu : ∃ T' n' τs' vs', u = .adt T' n' true none τs' vs' [] none false)
    (hR : Read v R (.adt T n false a τs vs ηs ζ φ)) :
    Read v' R (.adt T n false a τs vs ηs ζ φ) := by
  by_cases hpre : P <+: R
  · obtain ⟨S, rfl⟩ := hpre
    obtain ⟨mid, hmid, hS⟩ := Read.split hR
    cases Read.det hmid hr
    cases S with
    | nil =>
        cases Read.det hS (.base rfl rfl)
        obtain ⟨T', n', τs', vs', hu⟩ := hu
        cases hu
    | cons e S =>
        obtain ⟨c, hce, hcS⟩ := Read.cons_iff.mp hS
        rw [hc e] at hce
        exact (Write.readback hw).append (Read.cons_iff.mpr ⟨c, hce, hcS⟩)
  · by_cases hpre' : R <+: P
    · obtain ⟨S, rfl⟩ := hpre'
      cases S with
      | nil => exact absurd (by simp) hpre
      | cons e S =>
          have h := Value.FoldPath.read_append R hfp hR
          cases e with
          | field => simp [Value.FoldPath] at h
          | _ => simp [Value.FoldPath] at h
    · exact (Write.read_disjoint_value hw ⟨hpre, hpre'⟩).mpr hR

/-- **The fold sequence keeps the folded values** of the borrow's current value, at the same
    path. -/
theorem ForgetSteps.read_folded {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {β : Lifetime}
    {v₀ vN : Value} {n : Nat} {Pis : List PathElems} {γss : List (List Lifetime)}
    {vs us us' : List Value} (h : ForgetSteps D Δ Γ β v₀ vN n Pis γss vs us us')
    {R : PathElems} {T : String} {k : Nat} {a : Option AdtHeader} {τs : List BC.Value}
    {fs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hR : Read v₀ R (.adt T k false a τs fs ηs ζ φ)) :
    Read vN R (.adt T k false a τs fs ηs ζ φ) := by
  obtain ⟨hlP, hlγ, hlv, hlu, hlu', h0, hN, hst, -⟩ := h.indexed
  suffices key : ∀ m (hm : m ≤ n), Read (vs[m]'(by omega)) R (.adt T k false a τs fs ηs ζ φ) by
    rw [← hN]
    exact key n le_rfl
  intro m
  induction m with
  | zero =>
      intro _
      rw [h0]
      exact hR
  | succ m ih =>
      intro hm
      obtain ⟨hfp, hr, hfv, hw⟩ := hst m (by omega)
      cases hfv with
      | value hv₀ hv₁ =>
          refine hw.foldPath_read_fwd_folded hfp hr (fun e => ?_) ⟨_, _, _, _, hv₀⟩ (ih (by omega))
          rw [hv₀, hv₁]
          cases e with
          | var | deref | loan | cycle | bot | field | ifThenElse => rfl

theorem Path.underBot_pos (π ρ : Path) : (π.underBot ρ).pos = ρ.pos := by
  unfold Path.underBot
  split
  · rfl
  · rfl

/-- A write strictly below a folded value keeps it folded. -/
theorem Write.folded_of_cons {old nv : Value} {e : PathElem} {S : PathElems} {T : String}
    {n : Nat} {a : Option AdtHeader} {τs : List BC.Value} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool}
    (hw : Write old (e :: S) nv (.adt T n false a τs vs ηs ζ φ)) :
    ∃ a' τs' vs' ηs' ζ' φ', old = .adt T n false a' τs' vs' ηs' ζ' φ' := by
  cases hw with
  | fieldAdt hv _ _ hout _ =>
      subst hv
      injection hout with hT hn hc
      subst hT hn hc
      exact ⟨_, _, _, _, _, _, rfl⟩
  | _ => contradiction

end BorrowCheck.LLBCA

end
