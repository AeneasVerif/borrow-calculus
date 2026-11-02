module

public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.LLBCA.Compatibility
public import BorrowCheck.BC.Proofs.SubstDecl
public import BorrowCheck.BC.Proofs.SubtypingBase
public import BorrowCheck.BC.Proofs.WellFormed
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.BC.Proofs.SigWellFormed

/-!
# Layout irrelevance of `relabel(σ, ·)`

`relabel(σ, τ)` (`relabelTy`) maps `σ` over the free lifetimes of the layout positions of a
BC type only. It keeps the type up to its free lifetimes (`eraseFree`), hence its shape,
well-formedness and compatibility class. The LLBCα lifting `relabel(σ, v)`
(`Value.relabelLayout`) commutes with `toBC` and keeps the value structure.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- `relabel(σ, τ)` agrees with `τ` up to free lifetimes. -/
theorem relabelTy_eraseFree (σ : Lifetime → Lifetime) (τ : BC.Value) :
    (relabelTy σ τ).eraseFree = τ.eraseFree := by
  have hs : ∀ τ : BC.Value, (τ.substLifetimes σ).eraseFree = τ.eraseFree := fun τ => by
    rw [BC.Value.substLifetimes_eq_mapOpt]
    exact BC.Value.eraseFree_mapOptLifetimes _ τ
  induction τ using BC.Value.induct with
  | lit l => simp only [relabelTy]
  | var a => simp only [relabelTy]
  | symbolic s l => simp only [relabelTy]
  | mutBorrow α p c ihp ihc =>
      simp only [relabelTy, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at ihp ihc ⊢
      rw [ihp, ihc]
  | shrBorrow α t ih | mutLoan α t ih | shrLoan α t ih | box t ih =>
      simp only [relabelTy, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at ih ⊢
      rw [ih]
  | resBorrow α p β f ihp ihf =>
      simp only [relabelTy, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at ihp ihf ⊢
      rw [ihp, ihf]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [relabelTy, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at ihp ihc ihf ⊢
      rw [ihp, ihc, ihf]
  | ifThenElse s t f iht ihf =>
      simp only [relabelTy, BC.Value.eraseFree, BC.Value.mapOptLifetimes] at iht ihf ⊢
      rw [iht, ihf]
  | bot t ih =>
      simp only [relabelTy, BC.Value.eraseFree, BC.Value.mapOptLifetimes]
      exact congrArg BC.Value.bot (hs t)
  | tuple τs ih =>
      simp only [relabelTy, BC.Value.eraseFree, BC.Value.mapOptLifetimes, List.map_map, Function.comp_def]
      exact congrArg BC.Value.tuple (List.map_congr_left ih)
  | adt T αs τs ih =>
      simp only [relabelTy, BC.Value.eraseFree, BC.Value.mapOptLifetimes, List.map_map, Function.comp_def]
      exact congrArg _ (List.map_congr_left ih)
  | cons T n τs υs ihτ ihυ =>
      simp only [relabelTy, BC.Value.eraseFree, BC.Value.mapOptLifetimes, List.map_map, Function.comp_def]
      rw [List.map_congr_left (fun τ _ => hs τ), List.map_congr_left ihυ]
  | fnPtr n C τs t ihs ih =>
      simp only [relabelTy, BC.Value.eraseFree, BC.Value.mapOptLifetimes, List.map_map, Function.comp_def] at ih ⊢
      rw [List.map_congr_left ihs, ih]

/-- `relabel(σ, τ)` has the shape of `τ`. -/
theorem relabelTy_shape (σ : Lifetime → Lifetime) (τ : BC.Value) :
    (relabelTy σ τ).shape = τ.shape := by
  rw [← BC.Value.shape_mapOptLifetimes (fun _ => none) (relabelTy σ τ),
    ← BC.Value.shape_mapOptLifetimes (fun _ => none) τ]
  exact congrArg BC.Value.shape (relabelTy_eraseFree σ τ)

theorem relabelTy_wellFormedLayout {D : BC.DeclCtx} (hD : D.WellFormed) {δ : BC.TyVarCtx}
    (σ : Lifetime → Lifetime) {τ : BC.Value} (h : τ.WellFormedLayout D δ) :
    (relabelTy σ τ).WellFormedLayout D δ :=
  h.of_eraseFree hD (relabelTy_eraseFree σ τ)

theorem relabelTy_wellFormed {D : BC.DeclCtx} (hD : D.WellFormed) {δ : BC.TyVarCtx}
    (σ : Lifetime → Lifetime) {τ : BC.Value} (h : τ.WellFormed D δ) :
    (relabelTy σ τ).WellFormed D δ :=
  (relabelTy_wellFormedLayout hD σ h.toLayout).toWF

theorem relabelTy_wellFormedL {D : BC.DeclCtx} (hD : D.WellFormed) {δ : BC.TyVarCtx}
    (σ : Lifetime → Lifetime) {τ : BC.Value} (h : τ.WellFormedL D δ) (hc : τ.Closed) :
    (relabelTy σ τ).WellFormedL D δ :=
  (relabelTy_wellFormedLayout hD σ (h.toLayout hc)).toL

theorem relabelTy_closed (σ : Lifetime → Lifetime) {τ : BC.Value} (hc : τ.Closed) :
    (relabelTy σ τ).Closed :=
  BC.Value.closed_of_eraseFree_eq (relabelTy_eraseFree σ τ) hc

/-- A relabeled type is compatible with the original one. -/
theorem relabelTy_compat {D : BC.DeclCtx} (hD : D.WellFormed) {δ : BC.TyVarCtx}
    (σ : Lifetime → Lifetime) {τ : BC.Value} (h : τ.WellFormedL D δ) (hc : τ.Closed) :
    BC.Compat D (relabelTy σ τ) τ :=
  BC.Compat.ofShapeRec (relabelTy_wellFormedL hD σ h hc) h (relabelTy_closed σ hc) hc
    (relabelTy_shape σ τ)

/-- Relabeling both sides keeps compatibility (of well-formed types). -/
theorem compat_relabelTy {D : BC.DeclCtx} (hD : D.WellFormed) {δ : BC.TyVarCtx}
    (σ : Lifetime → Lifetime) {τ τ' : BC.Value} (h : BC.Compat D τ τ')
    (hw : τ.WellFormedL D δ) (hc : τ.Closed) (hw' : τ'.WellFormedL D δ) (hc' : τ'.Closed) :
    BC.Compat D (relabelTy σ τ) (relabelTy σ τ') :=
  BC.Compat.ofShapeRec (relabelTy_wellFormedL hD σ hw hc) (relabelTy_wellFormedL hD σ hw' hc')
    (relabelTy_closed σ hc) (relabelTy_closed σ hc')
    (by rw [relabelTy_shape, relabelTy_shape]; exact h.toShape)

/-- `compat_relabelTy` for well-formed types. -/
theorem compat_relabelTy_wf {D : BC.DeclCtx} (hD : D.WellFormed) {δ : BC.TyVarCtx}
    (σ : Lifetime → Lifetime) {τ τ' : BC.Value} (h : BC.Compat D τ τ')
    (hw : τ.WellFormed D δ) (hw' : τ'.WellFormed D δ) :
    BC.Compat D (relabelTy σ τ) (relabelTy σ τ') :=
  compat_relabelTy hD σ h hw.toL hw.closed hw'.toL hw'.closed

theorem relabelTy_latestFuture (σ : Lifetime → Lifetime) (τ : BC.Value) (ts : List BC.Value) :
    relabelTy σ (latestFuture τ ts) = latestFuture (relabelTy σ τ) (ts.map (relabelTy σ)) := by
  induction ts generalizing τ with
  | nil => rfl
  | cons t ts ih => exact ih t

/-- `toBC(relabel(σ, v)) = relabel(σ, toBC(v))`. -/
theorem Value.toBC_relabelLayout (σ : Lifetime → Lifetime) (v : Value) :
    (v.relabelLayout σ).toBC = relabelTy σ v.toBC := by
  cases v with
  | resBorrow res =>
      cases res with
      | false => simp [Value.relabelLayout, Value.toBC, relabelTy, relabelTy_latestFuture]
      | true => simp [Value.relabelLayout, Value.toBC, relabelTy, relabelTy_latestFuture]
  | cyclicResBorrow =>
      simp [Value.relabelLayout, Value.toBC, relabelTy, relabelTy_latestFuture]
  | activatedResBorrow | activatedResLoan =>
      simp [Value.relabelLayout, Value.toBC, relabelTy]
  | resLoan res ℓ α₀ α p vc vis β₀ β f ts =>
      cases res with
      | false =>
          cases vis with
          | false => simp [Value.relabelLayout, Value.toBC, relabelTy_latestFuture]
          | true => simp [Value.relabelLayout, Value.toBC, relabelTy, relabelTy_latestFuture]
      | true =>
          simp [Value.relabelLayout, Value.toBC, relabelTy, relabelTy_latestFuture,
            Value.toBC_relabelLayout σ vc]
  | cyclicResLoan vis ℓ Α_c β₀ β f ts vc =>
      cases vis with
      | false => simp [Value.relabelLayout, Value.toBC, relabelTy_latestFuture]
      | true => simp [Value.relabelLayout, Value.toBC, relabelTy, relabelTy_latestFuture]
  | fnPtr f τs τ_fn τ_fn_0 => simp only [Value.relabelLayout, Value.toBC]
  | lit tag l =>
      cases tag with
      | none => simp only [Value.relabelLayout, Value.toBC, relabelTy]
      | some tag =>
          obtain ⟨s, b⟩ := tag
          cases b with
          | false => simp only [Value.relabelLayout, Value.toBC, relabelTy]
          | true => simp only [Value.relabelLayout, Value.toBC, relabelTy]
  | ifThenElse s b v τ_i_0 τ =>
      cases b with
      | false =>
          simp [Value.relabelLayout, Value.toBC, relabelTy, Value.toBC_relabelLayout σ v]
      | true =>
          simp [Value.relabelLayout, Value.toBC, relabelTy, Value.toBC_relabelLayout σ v]
  | var a v => simp [Value.relabelLayout, Value.toBC, relabelTy]
  | tuple vs =>
      simp only [Value.relabelLayout, Value.toBC, relabelTy, List.map_map, Function.comp_def]
      apply congrArg BC.Value.tuple
      apply List.map_congr_left
      intro u hu
      exact Value.toBC_relabelLayout σ u
  | mutLoan vis ℓ α₀ α τ ts =>
      cases vis with
      | false => simp [Value.relabelLayout, Value.toBC, relabelTy_latestFuture]
      | true => simp [Value.relabelLayout, Value.toBC, relabelTy, relabelTy_latestFuture]
  | mutBorrow ℓ α₀ α τ_0 τ v =>
      simp only [Value.relabelLayout, Value.toBC, relabelTy, Value.toBC_relabelLayout σ v]
  | deadMutBorrow α τ_p_0 p τ_c_0 c => simp [Value.relabelLayout, Value.toBC, relabelTy]
  | cyclicMutLoan vis ℓ Α_c α τ ts =>
      cases vis with
      | false => simp [Value.relabelLayout, Value.toBC, relabelTy_latestFuture]
      | true => simp [Value.relabelLayout, Value.toBC, relabelTy, relabelTy_latestFuture]
  | cyclicMutBorrow ℓ Α_c β τ_p_0 p τ_c_0 c v =>
      simp [Value.relabelLayout, Value.toBC, relabelTy]
  | virtualMutLoan α₀ α v τ ts =>
      simp [Value.relabelLayout, Value.toBC, relabelTy, relabelTy_latestFuture]
  | fakeMutLoan α v =>
      simp only [Value.relabelLayout, Value.toBC, relabelTy, Value.toBC_relabelLayout σ v]
  | shrLoan vis ℓ α v =>
      cases vis with
      | false => simpa only [Value.relabelLayout, Value.toBC] using Value.toBC_relabelLayout σ v
      | true =>
          simp only [Value.relabelLayout, Value.toBC, relabelTy, Value.toBC_relabelLayout σ v]
  | shrBorrow ℓ α₀ τ₀ α τ => simp [Value.relabelLayout, Value.toBC, relabelTy]
  | deadShrBorrow α τ₀ τ => simp [Value.relabelLayout, Value.toBC, relabelTy]
  | box v =>
      simp only [Value.relabelLayout, Value.toBC, relabelTy, Value.toBC_relabelLayout σ v]
  | adt T tag cons αs ts vs =>
      cases cons with
      | false =>
          cases αs with
          | none => simp [Value.relabelLayout, Value.toBC, relabelTy]
          | some as => simp [Value.relabelLayout, Value.toBC, relabelTy]
      | true =>
          simp only [Value.relabelLayout, Value.toBC, relabelTy, List.map_map, Function.comp_def,
            if_true]
          apply congrArg (BC.Value.cons T tag (ts.map (BC.Value.substLifetimes σ)))
          apply List.map_congr_left
          intro u hu
          exact Value.toBC_relabelLayout σ u
  | bot ov τ =>
      cases ov with
      | none => simp [Value.relabelLayout, Value.toBC, relabelTy]
      | some v => simp [Value.relabelLayout, Value.toBC, relabelTy]
termination_by sizeOf v

/-- Relabeling both sides keeps compatibility; the right side is well formed by
    compatibility. -/
theorem compat_relabelTy_left {D : BC.DeclCtx} (hD : D.WellFormed) {δ : BC.TyVarCtx}
    (σ : Lifetime → Lifetime) {τ τ' : BC.Value} (h : BC.Compat D τ τ')
    (hw : τ.WellFormedL D δ) (hc : τ.Closed) :
    BC.Compat D (relabelTy σ τ) (relabelTy σ τ') :=
  compat_relabelTy hD σ h hw hc ((BC.Compat.wellFormedL_iff hD h hc).mp hw)
    ((BC.Compat.closed_iff hD h).mp hc)

/-- Relabeling keeps the compatibility of a weakly well-formed value with a type. -/
theorem CompatType.relabelLayout {D : BC.DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    (σ : Lifetime → Lifetime) {v : Value} {τ : BC.Value} (hv : v.WeakWellFormed D Δ)
    (h : CompatType D v τ) : CompatType D (v.relabelLayout σ) (relabelTy σ τ) := by
  unfold CompatType at h ⊢
  rw [Value.toBC_relabelLayout]
  exact compat_relabelTy_left hD σ h hv.toBC hv.toBC_closed

theorem Value.childAt_relabelLayout (σ : Lifetime → Lifetime) (v : Value) (e : PathElem) :
    (v.relabelLayout σ).childAt e = (v.childAt e).map (Value.relabelLayout σ) := by
  cases v with
  | ifThenElse =>
      cases e with
      | var | deref | bot | cycle | field | loan | ifThenElse =>
          simp [Value.relabelLayout, Value.childAt]
  | resBorrow | cyclicResBorrow =>
      simp [Value.relabelLayout, Value.childAt]
  | activatedResBorrow | activatedResLoan | resLoan | cyclicResLoan | fnPtr =>
      cases e with
      | var | deref | bot | cycle | field | loan | ifThenElse =>
          simp [Value.relabelLayout, Value.childAt]
  | lit | mutLoan | cyclicMutLoan | shrBorrow | deadMutBorrow | deadShrBorrow =>
      simp [Value.relabelLayout, Value.childAt]
  | var | mutBorrow | cyclicMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | box =>
      cases e with
      | var | deref | bot | cycle | field | loan | ifThenElse =>
          simp [Value.relabelLayout, Value.childAt]
  | bot ov τ =>
      cases ov with
      | none => simp [Value.relabelLayout, Value.childAt]
      | some v =>
          cases e with
          | var | deref | bot | cycle | field | loan | ifThenElse =>
              simp [Value.relabelLayout, Value.childAt]
  | tuple vs =>
      cases e with
      | var | deref | bot | cycle | loan | ifThenElse =>
          simp [Value.relabelLayout, Value.childAt]
      | field i => simp [Value.relabelLayout, Value.childAt, List.getElem?_map]
  | adt T tag cons αs ts vs =>
      cases e with
      | var | deref | bot | cycle | loan | ifThenElse =>
          simp [Value.relabelLayout, Value.childAt]
      | field i => simp [Value.relabelLayout, Value.childAt, List.getElem?_map]

theorem Read.relabelLayout (σ : Lifetime → Lifetime) {v u : Value} {P : PathElems}
    (hr : Read v P u) : Read (v.relabelLayout σ) P (u.relabelLayout σ) := by
  induction P generalizing v with
  | nil =>
      have he := hr.det (.base rfl rfl)
      subst u
      exact .base rfl rfl
  | cons e P ih =>
      obtain ⟨c, hg, hrest⟩ := Read.cons_iff.mp hr
      refine Read.cons_iff.mpr ⟨c.relabelLayout σ, ?_, ih hrest⟩
      rw [Value.childAt_relabelLayout, hg]
      rfl

theorem Read.relabelLayout_inv (σ : Lifetime → Lifetime) {v u' : Value} {P : PathElems}
    (hr : Read (v.relabelLayout σ) P u') : ∃ u, Read v P u ∧ u.relabelLayout σ = u' := by
  induction P generalizing v with
  | nil =>
      have he := hr.det (.base rfl rfl)
      exact ⟨v, .base rfl rfl, he.symm⟩
  | cons e P ih =>
      obtain ⟨child', hg, hrest⟩ := Read.cons_iff.mp hr
      rw [Value.childAt_relabelLayout] at hg
      obtain ⟨child, hchild, he⟩ := Option.map_eq_some_iff.mp hg
      subst child'
      obtain ⟨u, hu, he_u⟩ := ih hrest
      exact ⟨u, Read.cons_iff.mpr ⟨child, hchild, hu⟩, he_u⟩

theorem Env.bindings_relabelLayout (σ : Lifetime → Lifetime) (Ω : Env) :
    (Ω.relabelLayout σ).bindings = Ω.bindings.map (fun p => (p.1, p.2.relabelLayout σ)) := by
  obtain ⟨es⟩ := Ω
  induction es with
  | nil => rfl
  | cons e es ih =>
      cases e with
      | frame => simpa [Env.relabelLayout, Env.bindings] using ih
      | binding b v =>
          simpa [Env.relabelLayout, Env.bindings] using
            congrArg (List.cons (b, v.relabelLayout σ)) ih

theorem Env.lookup_relabelLayout (σ : Lifetime → Lifetime) (Ω : Env) (i : Nat) :
    (Ω.relabelLayout σ).lookup i = (Ω.lookup i).map (Value.relabelLayout σ) := by
  unfold Env.lookup
  rw [Env.bindings_relabelLayout]
  simp [List.getElem?_map, Function.comp_def]

theorem EnvRead.relabelLayout (σ : Lifetime → Lifetime) {Ω : Env} {π : Path} {v : Value}
    (h : EnvRead Ω π v) : EnvRead (Ω.relabelLayout σ) π (v.relabelLayout σ) := by
  cases h with
  | base hlook hread =>
      exact .base (by rw [Env.lookup_relabelLayout, hlook]; rfl) (Read.relabelLayout σ hread)

theorem EnvRead.relabelLayout_inv (σ : Lifetime → Lifetime) {Ω : Env} {π : Path} {v : Value}
    (h : EnvRead (Ω.relabelLayout σ) π v) : ∃ v₀, EnvRead Ω π v₀ ∧ v₀.relabelLayout σ = v := by
  cases h with
  | base hlook hread =>
      rw [Env.lookup_relabelLayout] at hlook
      obtain ⟨u₀, hlook₀, rfl⟩ := Option.map_eq_some_iff.mp hlook
      obtain ⟨w₀, hread₀, hw⟩ := Read.relabelLayout_inv σ hread
      exact ⟨w₀, .base hlook₀ hread₀, hw⟩

theorem Value.loanId_relabelLayout (σ : Lifetime → Lifetime) (v : Value) :
    (v.relabelLayout σ).loanId = v.loanId := by
  cases v with
  | bot inner _ =>
      cases inner with
      | none => simp [Value.relabelLayout, Value.loanId]
      | some v => simp [Value.relabelLayout, Value.loanId]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box
  | adt | fnPtr | ifThenElse =>
      simp [Value.relabelLayout, Value.loanId]

theorem Value.mutBorrowId_relabelLayout (σ : Lifetime → Lifetime) (v : Value) :
    (v.relabelLayout σ).mutBorrowId = v.mutBorrowId := by
  cases v with
  | bot inner _ =>
      cases inner with
      | none => simp [Value.relabelLayout, Value.mutBorrowId]
      | some v => simp [Value.relabelLayout, Value.mutBorrowId]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box
  | adt | fnPtr | ifThenElse =>
      simp [Value.relabelLayout, Value.mutBorrowId]

theorem shape_of_eraseFree {τ τ' : BC.Value} (he : τ'.eraseFree = τ.eraseFree) :
    τ'.shape = τ.shape := by
  rw [← BC.Value.shape_mapOptLifetimes (fun _ => none) τ',
    ← BC.Value.shape_mapOptLifetimes (fun _ => none) τ]
  exact congrArg BC.Value.shape he

/-- Two types equal up to free lifetimes: well-formedness transfers, and they are
    compatible. -/
theorem wf_compat_of_eraseFree {D : BC.DeclCtx} (hD : D.WellFormed) {δ : BC.TyVarCtx}
    {τ τ' : BC.Value} (h : τ.WellFormed D δ) (he : τ'.eraseFree = τ.eraseFree) :
    τ'.WellFormed D δ ∧ BC.Compat D τ τ' :=
  have h' := (h.toLayout.of_eraseFree hD he).toWF
  ⟨h', BC.Compat.ofShapeRec h.toL h'.toL h.closed h'.closed (shape_of_eraseFree he).symm⟩

theorem substLifetimes_eraseFree (σ : Lifetime → Lifetime) (τ : BC.Value) :
    (τ.substLifetimes σ).eraseFree = τ.eraseFree := by
  rw [BC.Value.substLifetimes_eq_mapOpt]
  exact BC.Value.eraseFree_mapOptLifetimes _ τ

/-- The type arguments of a relabeled ADT value agree with the original ones up to free
    lifetimes. -/
theorem relabelArgs_eraseFree (σ : Lifetime → Lifetime) (cons : Bool) (τs : List BC.Value) :
    (if cons then τs.map (BC.Value.substLifetimes σ) else τs.map (relabelTy σ)).map
      BC.Value.eraseFree = τs.map BC.Value.eraseFree := by
  cases cons with
  | true =>
      simp only [if_true, List.map_map, Function.comp_def, substLifetimes_eraseFree]
  | false =>
      simp only [Bool.false_eq_true, if_false, List.map_map, Function.comp_def,
        relabelTy_eraseFree]

theorem list_wf_compat_of_eraseFree {D : BC.DeclCtx} (hD : D.WellFormed) {δ : BC.TyVarCtx}
    {τs τs' : List BC.Value} (h : ∀ τ ∈ τs, τ.WellFormed D δ)
    (he : τs'.map BC.Value.eraseFree = τs.map BC.Value.eraseFree) :
    τs'.length = τs.length ∧ (∀ τ ∈ τs', τ.WellFormed D δ) ∧
      ∀ j (hj : j < τs.length) (hj' : j < τs'.length), BC.Compat D τs[j] τs'[j] := by
  have hlen : τs'.length = τs.length := by
    simpa only [List.length_map] using congrArg List.length he
  have hget : ∀ j (hj : j < τs.length) (hj' : j < τs'.length),
      τs'[j].eraseFree = τs[j].eraseFree := by
    intro j hj hj'
    have := congrArg (fun l => l[j]?) he
    simpa [List.getElem?_map, hj, hj'] using this
  refine ⟨hlen, fun τ hτ => ?_, fun j hj hj' =>
    (wf_compat_of_eraseFree hD (h _ (List.getElem_mem hj)) (hget j hj hj')).2⟩
  obtain ⟨j, hj', rfl⟩ := List.getElem_of_mem hτ
  have hj : j < τs.length := hlen ▸ hj'
  exact (wf_compat_of_eraseFree hD (h _ (List.getElem_mem hj)) (hget j hj hj')).1

mutual

theorem Value.WeakWellFormed.relabelLayout {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {v : Value}
    (hw : v.WeakWellFormed D Δ) : (v.relabelLayout σ).WeakWellFormed D Δ := by
  have W : ∀ {τ : BC.Value}, τ.WellFormed D Δ.toBC → (relabelTy σ τ).WellFormed D Δ.toBC :=
    fun h => relabelTy_wellFormed hD σ h
  have C : ∀ {τ τ' : BC.Value}, BC.Compat D τ τ' → τ.WellFormed D Δ.toBC →
      BC.Compat D (relabelTy σ τ) (relabelTy σ τ') :=
    fun h hw => compat_relabelTy_left hD σ h hw.toL hw.closed
  have Ls : ∀ {τ_f : BC.Value} {τs : List BC.Value},
      (∀ τ ∈ τs, BC.Value.WellFormed D Δ.toBC τ ∧ BC.Compat D τ_f τ) →
      τ_f.WellFormed D Δ.toBC →
      ∀ τ ∈ τs.map (relabelTy σ), BC.Value.WellFormed D Δ.toBC τ ∧
        BC.Compat D (relabelTy σ τ_f) τ := by
    intro τ_f τs h hf τ hτ
    obtain ⟨τ₀, hm, rfl⟩ := List.mem_map.mp hτ
    exact ⟨W (h τ₀ hm).1, C (h τ₀ hm).2 hf⟩
  cases v with
  | ifThenElse s b inner τ_i_0 τ =>
      simp only [Value.relabelLayout, Value.WeakWellFormed] at hw ⊢
      exact ⟨Value.WeakWellFormed.relabelLayout hD σ hw.1, W hw.2.1,
        CompatType.relabelLayout hD σ hw.1 hw.2.2.1, C hw.2.2.2.1 hw.2.2.2.2, W hw.2.2.2.2⟩
  | resLoan res ℓ α₀ α p c vis β₀ β f ts =>
      simp only [Value.relabelLayout, Value.WeakWellFormed] at hw ⊢
      exact ⟨Value.WeakWellFormed.relabelLayout hD σ hw.1,
        CompatType.relabelLayout hD σ hw.1 hw.2.1, C hw.2.2.1 hw.2.2.2.1,
        W hw.2.2.2.1, W hw.2.2.2.2.1, Ls hw.2.2.2.2.2 hw.2.2.2.2.1⟩
  | resBorrow res_b ℓ α₀ α p ts β₀ β f₀ f =>
      simp only [Value.relabelLayout, Value.WeakWellFormed] at hw ⊢
      exact ⟨C hw.1 hw.2.1, W hw.2.1, W hw.2.2.1, C hw.2.2.2.1 hw.2.2.1,
        W hw.2.2.2.2.1, Ls hw.2.2.2.2.2 hw.2.1⟩
  | cyclicResBorrow ℓ Α_c β₀ β f₀ f p ts =>
      simp only [Value.relabelLayout, Value.WeakWellFormed] at hw ⊢
      exact ⟨C hw.1 hw.2.1, W hw.2.1, C hw.2.2.1 hw.2.1, W hw.2.2.2.1,
        W hw.2.2.2.2.1, Ls hw.2.2.2.2.2 hw.2.2.2.2.1⟩
  | cyclicResLoan vis ℓ Α_c β₀ β f ts c =>
      simp only [Value.relabelLayout, Value.WeakWellFormed] at hw ⊢
      exact ⟨Value.WeakWellFormed.relabelLayout hD σ hw.1, W hw.2.1, Ls hw.2.2 hw.2.1⟩
  | activatedResLoan α p c β f l =>
      simp only [Value.relabelLayout, Value.WeakWellFormed] at hw ⊢
      refine ⟨by simpa only [relabelTy] using W hw.1,
        Value.WeakWellFormed.relabelLayout hD σ hw.2.1, ?_⟩
      simpa only [relabelTy] using CompatType.relabelLayout hD σ hw.2.1 hw.2.2
  | activatedResBorrow α p β f l =>
      simp only [Value.relabelLayout, Value.WeakWellFormed] at hw ⊢
      refine ⟨by simpa only [relabelTy] using W hw.1,
        Value.WeakWellFormed.relabelLayout hD σ hw.2.1, ?_⟩
      simpa only [relabelTy] using CompatType.relabelLayout hD σ hw.2.1 hw.2.2
  | lit lv => simp [Value.relabelLayout, Value.WeakWellFormed]
  | fnPtr f τs τ_fn τ_fn_0 =>
      simp only [Value.relabelLayout, Value.WeakWellFormed] at hw ⊢
      obtain ⟨hwτs, hwfn, f_d, hf, ⟨βs, κs, hκ, hsig⟩, hlτ, hfn₀, hwfn₀⟩ := hw
      have hwτs' : ∀ τ ∈ τs.map (relabelTy σ), BC.Value.WellFormed D Δ.toBC τ := by
        intro τ hτ
        obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ
        exact W (hwτs τ₀ hτ₀)
      have hshape : (τs.map (relabelTy σ)).map BC.Value.shape = τs.map BC.Value.shape := by
        simp only [List.map_map, Function.comp_def, relabelTy_shape]
      refine ⟨hwτs', W hwfn, f_d, hf, ⟨βs, κs, hκ, ?_⟩,
        by simpa only [List.length_map] using hlτ, C hfn₀ hwfn₀, W hwfn₀⟩
      refine BC.FunDecl.sig_compat_of_shape hD hf βs κs
        (by simpa only [List.length_map] using hlτ) (fun τ hτ => (hwτs' τ hτ).toLayout)
        (W hwfn) ?_
      rw [f_d.sig_shape βs βs κs κs hshape, BC.Compat.toShape hsig, relabelTy_shape]
  | var a v =>
      simp only [Value.relabelLayout, Value.WeakWellFormed]
      obtain ⟨τ, hl, ht, hc, hv⟩ := hw
      refine ⟨τ, hl, ht, ?_, Value.WeakWellFormed.relabelLayout hD σ hv⟩
      unfold CompatType at hc ⊢
      rw [Value.toBC_relabelLayout]
      exact (relabelTy_compat hD σ hv.toBC hv.toBC_closed).trans hc
  | tuple vs =>
      simp only [Value.relabelLayout, Value.WeakWellFormed]
      exact Values.WeakWellFormed.relabelLayout hD σ hw
  | box v | fakeMutLoan α v | shrLoan vis ℓ α v =>
      simp only [Value.relabelLayout, Value.WeakWellFormed]
      exact Value.WeakWellFormed.relabelLayout hD σ (v := v) hw
  | mutLoan vis ℓ α₀ α τ ts | cyclicMutLoan vis ℓ Α_c α τ ts =>
      simp only [Value.relabelLayout, Value.WeakWellFormed] at hw ⊢
      exact ⟨W hw.1, Ls hw.2 hw.1⟩
  | mutBorrow ℓ α₀ α τ_0 τ v =>
      simp only [Value.relabelLayout, Value.WeakWellFormed] at hw ⊢
      exact ⟨CompatType.relabelLayout hD σ hw.2.1 hw.1,
        Value.WeakWellFormed.relabelLayout hD σ hw.2.1, W hw.2.2.1, C hw.2.2.2.1 hw.2.2.1,
        W hw.2.2.2.2⟩
  | cyclicMutBorrow ℓ Α_c α τ_p_0 tp τ_c_0 tc v =>
      simp only [Value.relabelLayout, Value.WeakWellFormed] at hw ⊢
      exact ⟨C hw.1 hw.2.2.2.1, CompatType.relabelLayout hD σ hw.2.2.1 hw.2.1,
        Value.WeakWellFormed.relabelLayout hD σ hw.2.2.1, W hw.2.2.2.1, W hw.2.2.2.2.1,
        C hw.2.2.2.2.2.1 hw.2.2.2.1, W hw.2.2.2.2.2.2.1,
        C hw.2.2.2.2.2.2.2.1 hw.2.2.2.2.2.2.2.2, W hw.2.2.2.2.2.2.2.2⟩
  | virtualMutLoan α₀ α v τ ts =>
      simp only [Value.relabelLayout, Value.WeakWellFormed] at hw ⊢
      exact ⟨Value.WeakWellFormed.relabelLayout hD σ hw.1,
        CompatType.relabelLayout hD σ hw.1 hw.2.1, W hw.2.2.1, Ls hw.2.2.2 hw.2.2.1⟩
  | deadMutBorrow α τ_p_0 tp τ_c_0 tc =>
      simp only [Value.relabelLayout, Value.WeakWellFormed] at hw ⊢
      exact ⟨C hw.1 hw.2.1, W hw.2.1, W hw.2.2.1, C hw.2.2.2.1 hw.2.1, W hw.2.2.2.2.1,
        C hw.2.2.2.2.2.1 hw.2.2.2.2.2.2, W hw.2.2.2.2.2.2⟩
  | deadShrBorrow α τ₀ τ =>
      simp only [Value.relabelLayout, Value.WeakWellFormed] at hw ⊢
      exact ⟨W hw.1, C hw.2.1 hw.2.2, W hw.2.2⟩
  | bot ov τ =>
      cases ov with
      | none =>
          simp only [Value.relabelLayout, Value.WeakWellFormed] at hw ⊢
          exact BC.Value.WellFormed.substLifetimes σ hw
      | some v =>
          simp only [Value.relabelLayout, Value.WeakWellFormed] at hw ⊢
          obtain ⟨hc, hv, ht⟩ := hw
          refine ⟨?_, Value.WeakWellFormed.relabelLayout hD σ hv,
            BC.Value.WellFormed.substLifetimes σ ht⟩
          unfold CompatType at hc ⊢
          rw [Value.toBC_relabelLayout]
          exact (relabelTy_compat hD σ hv.toBC hv.toBC_closed).trans
            (hc.trans (wf_compat_of_eraseFree hD ht (substLifetimes_eraseFree σ τ)).2)
  | shrBorrow ℓ α₀ τ₀ α τ =>
      simp only [Value.relabelLayout, Value.WeakWellFormed] at hw ⊢
      exact ⟨C hw.1 hw.2.1, W hw.2.1, W hw.2.2⟩
  | adt T n cons αs ts vs ηs τ_h_0? =>
      simp only [Value.relabelLayout, Value.WeakWellFormed] at hw ⊢
      obtain ⟨⟨Td, hd, hshape, hα, ht, hn, hf⟩, hvs, hargs, hpinWf, hpinNone⟩ := hw
      obtain ⟨hlen', hargs', hcargs⟩ :=
        list_wf_compat_of_eraseFree hD hargs (relabelArgs_eraseFree σ cons ts)
      refine ⟨⟨Td, hd, hshape, hα, hlen'.trans ht, hn, ?_⟩,
        Values.WeakWellFormed.relabelLayout hD σ hvs, hargs', ?_, ?_⟩
      · intro fields he
        subst fields
        obtain ⟨hlen, hfields⟩ :=
          hf (Td.fieldTypes n (αs.getD (List.replicate Td.lifetimes.length none)) ts
            (Td.emptyExistsArgs n)) rfl
        have hlf : ∀ (τs : List BC.Value) γs,
            (Td.fieldTypes n (αs.getD (List.replicate Td.lifetimes.length none)) τs γs).length =
              (Td.fieldTypes n (αs.getD (List.replicate Td.lifetimes.length none)) ts
                (Td.emptyExistsArgs n)).length := by
          intro τs γs
          simp only [BC.TypeDecl.fieldTypes, List.length_map]
        refine ⟨by simpa only [List.length_map, hlf] using hlen, ?_⟩
        intro k hk hk'
        have hkv : k < vs.length := by simpa only [List.length_map] using hk
        have hkf : k < (Td.fieldTypes n (αs.getD (List.replicate Td.lifetimes.length none)) ts
            (Td.emptyExistsArgs n)).length := by rw [← hlf]; exact hk'
        have hc := hfields k hkv hkf
        have hvk := hvs.get (List.getElem?_eq_getElem hkv)
        have hft := BC.TypeDecl.fieldTypes_compat_of_args hD hd ht.symm hlen'.symm
          (fun τ hτ => (hargs τ hτ).toLayout) (fun τ hτ => (hargs' τ hτ).toLayout)
          (fun j hj => hcargs j hj (by omega)) k hkf hk'
        unfold CompatType at hc ⊢
        simp only [List.getElem_map]
        rw [Value.toBC_relabelLayout]
        exact (relabelTy_compat hD σ hvk.toBC hvk.toBC_closed).trans (hc.trans hft)
      · intro lfts hlc τ_h hτ_h
        obtain ⟨τ₀, hτ₀, rfl⟩ := Option.map_eq_some_iff.mp hτ_h
        exact W (hpinWf lfts hlc τ₀ hτ₀)
      · intro hc
        rw [hpinNone hc]
        rfl
termination_by sizeOf v

theorem Values.WeakWellFormed.relabelLayout {D : BC.DeclCtx} {Δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Lifetime → Lifetime) {vs : List Value}
    (hw : Values.WeakWellFormed D Δ vs) :
    Values.WeakWellFormed D Δ (vs.map (Value.relabelLayout σ)) := by
  cases vs with
  | nil => trivial
  | cons v vs =>
      exact ⟨Value.WeakWellFormed.relabelLayout hD σ hw.1,
        Values.WeakWellFormed.relabelLayout hD σ hw.2⟩
termination_by sizeOf vs

end

/-! ### Inverting a relabeled value -/

theorem Value.relabelLayout_eq_mutLoan {σ : Lifetime → Lifetime} {v : Value}
    {vis : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : v.relabelLayout σ = .mutLoan vis ℓ α₀ α τ_f τs) :
    ∃ τ_f₀ τs₀, v = .mutLoan vis ℓ α₀ α τ_f₀ τs₀ ∧ relabelTy σ τ_f₀ = τ_f ∧
      τs₀.map (relabelTy σ) = τs := by
  cases v with
  | mutLoan vis₀ ℓ₀ a₀ a f ts =>
      simp only [Value.relabelLayout, Value.mutLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨f, ts, rfl, rfl, rfl⟩
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box
  | adt | fnPtr | ifThenElse =>
      simp [Value.relabelLayout] at h
  | bot ov τ =>
      cases ov with
      | none => simp [Value.relabelLayout] at h
      | some v => simp [Value.relabelLayout] at h

theorem Value.relabelLayout_eq_mutBorrow {σ : Lifetime → Lifetime} {v : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (h : v.relabelLayout σ = .mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) :
    ∃ τ_p_00 τ_p₀ v_c₀, v = .mutBorrow ℓ α₀ α τ_p_00 τ_p₀ v_c₀ ∧ relabelTy σ τ_p_00 = τ_p_0 ∧
      relabelTy σ τ_p₀ = τ_p ∧ v_c₀.relabelLayout σ = v_c := by
  cases v with
  | mutBorrow ℓ₀ a₀ a p₀ p c =>
      simp only [Value.relabelLayout, Value.mutBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨p₀, p, c, rfl, rfl, rfl, rfl⟩
  | lit | var | tuple | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box
  | adt | fnPtr | ifThenElse =>
      simp [Value.relabelLayout] at h
  | bot ov τ =>
      cases ov with
      | none => simp [Value.relabelLayout] at h
      | some v => simp [Value.relabelLayout] at h

theorem Value.relabelLayout_eq_cyclicMutLoan {σ : Lifetime → Lifetime} {v : Value}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {α : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value}
    (h : v.relabelLayout σ = .cyclicMutLoan vis ℓ Α_c α τ_f τs) :
    ∃ τ_f₀ τs₀, v = .cyclicMutLoan vis ℓ Α_c α τ_f₀ τs₀ ∧ relabelTy σ τ_f₀ = τ_f ∧
      τs₀.map (relabelTy σ) = τs := by
  cases v with
  | cyclicMutLoan vis₀ ℓ₀ A a f ts =>
      simp only [Value.relabelLayout, Value.cyclicMutLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨f, ts, rfl, rfl, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box
  | adt | fnPtr | ifThenElse =>
      simp [Value.relabelLayout] at h
  | bot ov τ =>
      cases ov with
      | none => simp [Value.relabelLayout] at h
      | some v => simp [Value.relabelLayout] at h

theorem Value.relabelLayout_eq_cyclicMutBorrow {σ : Lifetime → Lifetime} {v : Value}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value}
    {v_c : Value}
    (h : v.relabelLayout σ = .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) :
    ∃ τ_p_00 τ_p₀ τ_c_00 τ_c₀ v_c₀, v = .cyclicMutBorrow ℓ Α_c β τ_p_00 τ_p₀ τ_c_00 τ_c₀ v_c₀ ∧
      relabelTy σ τ_p₀ = τ_p ∧ relabelTy σ τ_c₀ = τ_c ∧ v_c₀.relabelLayout σ = v_c := by
  cases v with
  | cyclicMutBorrow ℓ₀ A b p₀ p c₀ c w =>
      simp only [Value.relabelLayout, Value.cyclicMutBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨p₀, p, c₀, c, w, rfl, rfl, rfl, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | virtualMutLoan
  | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr
  | ifThenElse =>
      simp [Value.relabelLayout] at h
  | bot ov τ =>
      cases ov with
      | none => simp [Value.relabelLayout] at h
      | some v => simp [Value.relabelLayout] at h

theorem Value.relabelLayout_eq_resLoan {σ : Lifetime → Lifetime} {v : Value}
    {res : Bool} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value}
    {v_c : Value} {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value}
    (h : v.relabelLayout σ = .resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) :
    ∃ τ_p₀ v_c₀ τ_f₀ τs₀, v = .resLoan res ℓ α₀ α τ_p₀ v_c₀ vis β₀ β τ_f₀ τs₀ ∧
      relabelTy σ τ_f₀ = τ_f := by
  cases v with
  | resLoan res₀ ℓ₀ a₀ a p c vis₀ b₀ b f ts =>
      simp only [Value.relabelLayout, Value.resLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨p, c, f, ts, rfl, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | adt
  | fnPtr | ifThenElse =>
      simp [Value.relabelLayout] at h
  | bot ov τ =>
      cases ov with
      | none => simp [Value.relabelLayout] at h
      | some v => simp [Value.relabelLayout] at h

theorem Value.relabelLayout_eq_resBorrow {σ : Lifetime → Lifetime} {v : Value}
    {res : Bool} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p : BC.Value} {τs : List BC.Value}
    {β₀ : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f : BC.Value}
    (h : v.relabelLayout σ = .resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f) :
    ∃ τ_p₀ τs₀ τ_f_00 τ_f₀, v = .resBorrow res ℓ α₀ α τ_p₀ τs₀ β₀ β τ_f_00 τ_f₀ ∧
      relabelTy σ τ_f₀ = τ_f := by
  cases v with
  | resBorrow res₀ ℓ₀ a₀ a p ts b₀ b f₀ f =>
      simp only [Value.relabelLayout, Value.resBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨p, ts, f₀, f, rfl, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow
  | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr
  | ifThenElse =>
      simp [Value.relabelLayout] at h
  | bot ov τ =>
      cases ov with
      | none => simp [Value.relabelLayout] at h
      | some v => simp [Value.relabelLayout] at h

theorem Value.relabelLayout_eq_cyclicResLoan {σ : Lifetime → Lifetime} {v : Value}
    {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value} {v_c : Value}
    (h : v.relabelLayout σ = .cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) :
    ∃ τ_f₀ τs₀ v_c₀, v = .cyclicResLoan vis ℓ Α_c β₀ β τ_f₀ τs₀ v_c₀ ∧ relabelTy σ τ_f₀ = τ_f := by
  cases v with
  | cyclicResLoan vis₀ ℓ₀ A b₀ b f ts c =>
      simp only [Value.relabelLayout, Value.cyclicResLoan.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨f, ts, c, rfl, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | box | adt | fnPtr
  | ifThenElse =>
      simp [Value.relabelLayout] at h
  | bot ov τ =>
      cases ov with
      | none => simp [Value.relabelLayout] at h
      | some v => simp [Value.relabelLayout] at h

theorem Value.relabelLayout_eq_cyclicResBorrow {σ : Lifetime → Lifetime} {v : Value}
    {ℓ : LoanId} {Α_c : BC.LftSet} {β₀ : Lifetime} {β : Option Lifetime}
    {τ_f_0 τ_f τ_p : BC.Value} {τs : List BC.Value}
    (h : v.relabelLayout σ = .cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs) :
    ∃ τ_f_00 τ_f₀ τ_p₀ τs₀, v = .cyclicResBorrow ℓ Α_c β₀ β τ_f_00 τ_f₀ τ_p₀ τs₀ ∧
      relabelTy σ τ_f₀ = τ_f := by
  cases v with
  | cyclicResBorrow ℓ₀ A b₀ b f₀ f p ts =>
      simp only [Value.relabelLayout, Value.cyclicResBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := h
      exact ⟨f₀, f, p, ts, rfl, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | adt | fnPtr
  | ifThenElse =>
      simp [Value.relabelLayout] at h
  | bot ov τ =>
      cases ov with
      | none => simp [Value.relabelLayout] at h
      | some v => simp [Value.relabelLayout] at h

theorem Value.relabelLayout_eq_adt {σ : Lifetime → Lifetime} {v : Value}
    {T : String} {n : Nat}
    {cons : Bool} {αs? : Option (List (Option Lifetime))} {τs : List BC.Value}
    {vs : List Value} {ηs : List Lifetime} {τ_h_0? : Option BC.Value}
    (h : v.relabelLayout σ = .adt T n cons αs? τs vs ηs τ_h_0?) :
    ∃ τs₀ vs₀ τ_h_0?₀, v = .adt T n cons αs? τs₀ vs₀ ηs τ_h_0?₀ ∧
      vs₀.map (Value.relabelLayout σ) = vs ∧ τ_h_0?₀.map (relabelTy σ) = τ_h_0? := by
  cases v with
  | adt T₀ n₀ cons₀ αs₀ ts ws ηs₀ pin =>
      simp only [Value.relabelLayout, Value.adt.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, -, rfl, rfl, rfl⟩ := h
      exact ⟨ts, ws, pin, rfl, rfl, rfl⟩
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box
  | fnPtr | ifThenElse =>
      simp [Value.relabelLayout] at h
  | bot ov τ =>
      cases ov with
      | none => simp [Value.relabelLayout] at h
      | some v => simp [Value.relabelLayout] at h

/-! ### Environments -/

theorem Env.WeakWellFormed.relabelLayout {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (σ : Lifetime → Lifetime) (h : Env.WeakWellFormed D Δ Γ Ω) :
    Env.WeakWellFormed D Δ Γ (Ω.relabelLayout σ) := by
  have hD := h.declsWf
  have C : ∀ {τ τ' : BC.Value}, BC.Compat D τ τ' → τ.WellFormed D Δ.toBC →
      BC.Compat D (relabelTy σ τ) (relabelTy σ τ') :=
    fun hc hw => compat_relabelTy_left hD σ hc hw.toL hw.closed
  refine ⟨hD, h.tyVarsWf, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro p hp
    rw [Env.bindings_relabelLayout] at hp
    obtain ⟨⟨b, v⟩, hv, rfl⟩ := List.mem_map.mp hp
    exact Value.WeakWellFormed.relabelLayout hD σ (h.bindingsWf (b, v) hv)
  · intro π v hr
    obtain ⟨v₀, h₀, rfl⟩ := EnvRead.relabelLayout_inv σ hr
    intro T n cons αs? τs vs ηs τ_h_0? hv
    obtain ⟨τs₀, ws₀, τ_h_0?₀, rfl, -, hpin⟩ := Value.relabelLayout_eq_adt hv
    have hsa := h.strongAdt h₀ T n cons αs? τs₀ ws₀ ηs τ_h_0?₀ rfl
    have hw₀ := h.read h₀
    refine ⟨fun hne => ?_, fun hc T_d hd hex => ?_, fun αs τ_h hαs hc hne hτ_h => ?_⟩
    · exact hsa.1 hne
    · exact hsa.2.1 hc T_d hd hex
    · subst hpin
      obtain ⟨τ₀, hτ₀, rfl⟩ := Option.map_eq_some_iff.mp hτ_h
      have hpinWf : τ₀.WellFormed D Δ.toBC := by
        simp only [Value.WeakWellFormed] at hw₀
        exact hw₀.2.2.2.1 αs ⟨hαs, hc, hne⟩ τ₀ hτ₀
      rw [Value.toBC_relabelLayout]
      exact C (hsa.2.2 αs τ₀ hαs hc hne hτ₀) hpinWf
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, rfl⟩ := EnvRead.relabelLayout_inv σ hr
    obtain ⟨v₁, h₁, rfl⟩ := EnvRead.relabelLayout_inv σ hr'
    rw [Value.loanId_relabelLayout] at hid hid'
    exact h.loanUnique h₀ h₁ hid hid'
  · intro π π' ℓ v v' hr hr' hid hid'
    obtain ⟨v₀, h₀, rfl⟩ := EnvRead.relabelLayout_inv σ hr
    obtain ⟨v₁, h₁, rfl⟩ := EnvRead.relabelLayout_inv σ hr'
    rw [Value.mutBorrowId_relabelLayout] at hid hid'
    exact h.borrowUnique h₀ h₁ hid hid'
  · intro π vis ℓ α₀ α tf ts hr
    obtain ⟨v₀, h₀, hv⟩ := EnvRead.relabelLayout_inv σ hr
    obtain ⟨tf₀, ts₀, rfl, rfl, rfl⟩ := Value.relabelLayout_eq_mutLoan hv
    obtain ⟨π_b, β₀, β, tp₀, tp, vc, hb, hc⟩ := h.mlToMb h₀
    have hwl := h.read h₀
    simp only [Value.WeakWellFormed] at hwl
    exact ⟨π_b, β₀, β, relabelTy σ tp₀, relabelTy σ tp, vc.relabelLayout σ,
      (by simpa only [Value.relabelLayout] using EnvRead.relabelLayout σ hb), C hc hwl.1⟩
  · intro π ℓ β₀ β tp₀ tp vc hr
    obtain ⟨v₀, h₀, hv⟩ := EnvRead.relabelLayout_inv σ hr
    obtain ⟨tp_0, tp', vc', rfl, rfl, rfl, rfl⟩ := Value.relabelLayout_eq_mutBorrow hv
    obtain ⟨π_l, vis, α₀, α, tf, ts, hl, hc⟩ := h.mbToMl h₀
    have hwl := h.read hl
    simp only [Value.WeakWellFormed] at hwl
    exact ⟨π_l, vis, α₀, α, relabelTy σ tf, ts.map (relabelTy σ),
      (by simpa only [Value.relabelLayout] using EnvRead.relabelLayout σ hl), C hc hwl.1⟩
  · intro π vis ℓ A α tf ts hr
    obtain ⟨v₀, h₀, hv⟩ := EnvRead.relabelLayout_inv σ hr
    obtain ⟨tf₀, ts₀, rfl, rfl, rfl⟩ := Value.relabelLayout_eq_cyclicMutLoan hv
    obtain ⟨π_b, β, tp₀, tp, tc₀, tc, vc, hb, hc⟩ := h.cmlToCmb h₀
    have hwb := h.read hb
    simp only [Value.WeakWellFormed] at hwb
    exact ⟨π_b, β, relabelTy σ tp₀, relabelTy σ tp, relabelTy σ tc₀, relabelTy σ tc,
      vc.relabelLayout σ, (by simpa only [Value.relabelLayout] using EnvRead.relabelLayout σ hb),
      CompatType.relabelLayout hD σ hwb.2.2.1 hc⟩
  · intro π ℓ A β tp₀ tp tc₀ tc vc hr
    obtain ⟨v₀, h₀, hv⟩ := EnvRead.relabelLayout_inv σ hr
    obtain ⟨tp_0, tp', tc_0, tc', vc', rfl, -, -, rfl⟩ :=
      Value.relabelLayout_eq_cyclicMutBorrow hv
    obtain ⟨π_l, vis, α, tf, ts, hl, hc⟩ := h.cmbToCml h₀
    have hwb := h.read h₀
    simp only [Value.WeakWellFormed] at hwb
    exact ⟨π_l, vis, α, relabelTy σ tf, ts.map (relabelTy σ),
      (by simpa only [Value.relabelLayout] using EnvRead.relabelLayout σ hl), CompatType.relabelLayout hD σ hwb.2.2.1 hc⟩
  · intro π_l π_b res res_b vis ℓ α_l₀ α_b₀ α_b β_l₀ β_b₀ α_l β_b β_l
      p_l p_b f_l f_b₀ f_b ts_l ts_b vc hl hb
    obtain ⟨vl, hl₀, hvl⟩ := EnvRead.relabelLayout_inv σ hl
    obtain ⟨vb, hb₀, hvb⟩ := EnvRead.relabelLayout_inv σ hb
    obtain ⟨p, c, f, ts, rfl, rfl⟩ := Value.relabelLayout_eq_resLoan hvl
    obtain ⟨p', ts', f₀', f', rfl, rfl⟩ := Value.relabelLayout_eq_resBorrow hvb
    have hwl := h.read hl₀
    simp only [Value.WeakWellFormed] at hwl
    exact C (h.rlRbCompat hl₀ hb₀) hwl.2.2.2.2.1
  · intro π_l π_b vis ℓ A β_l₀ β_b₀ β_l β_b f_l f_b₀ f_b p ts_l ts_b vc hl hb
    obtain ⟨vl, hl₀, hvl⟩ := EnvRead.relabelLayout_inv σ hl
    obtain ⟨vb, hb₀, hvb⟩ := EnvRead.relabelLayout_inv σ hb
    obtain ⟨f, ts, c, rfl, rfl⟩ := Value.relabelLayout_eq_cyclicResLoan hvl
    obtain ⟨f₀', f', p', ts', rfl, rfl⟩ := Value.relabelLayout_eq_cyclicResBorrow hvb
    have hwl := h.read hl₀
    simp only [Value.WeakWellFormed] at hwl
    exact C (h.crlCrbCompat hl₀ hb₀) hwl.2.1

theorem Env.ClosedCycles.relabelLayout (σ : Lifetime → Lifetime) {Ω : Env}
    (h : Ω.ClosedCycles) : (Ω.relabelLayout σ).ClosedCycles := by
  refine ⟨fun hr => ?_, fun hr => ?_⟩
  · obtain ⟨v₀, h₀, hv⟩ := EnvRead.relabelLayout_inv σ hr
    obtain ⟨tf₀, ts₀, rfl, -, -⟩ := Value.relabelLayout_eq_cyclicMutLoan hv
    obtain ⟨π_b, β, tp₀, tp, tc₀, tc, vc, hb, hp⟩ := h.1 h₀
    exact ⟨π_b, β, relabelTy σ tp₀, relabelTy σ tp, relabelTy σ tc₀, relabelTy σ tc,
      vc.relabelLayout σ, (by simpa only [Value.relabelLayout] using EnvRead.relabelLayout σ hb), hp⟩
  · obtain ⟨v₀, h₀, hv⟩ := EnvRead.relabelLayout_inv σ hr
    obtain ⟨f₀, f, p, ts, rfl, -⟩ := Value.relabelLayout_eq_cyclicResBorrow hv
    obtain ⟨π_l, vis, β, tf, ts', vc, hl, hp⟩ := h.2 h₀
    exact ⟨π_l, vis, β, relabelTy σ tf, ts'.map (relabelTy σ), vc.relabelLayout σ, (by simpa only [Value.relabelLayout] using EnvRead.relabelLayout σ hl), hp⟩

end BorrowCheck.LLBCA

end
