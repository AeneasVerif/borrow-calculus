module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.LayoutMapExt

@[expose] public section

/-! # Shared views along a layout map

`L_φ` (LayoutMap.lean) renames the lifetimes of the layout annotations only. The shared view
`v ⊑^& τ` of a well-formed value is kept along `L_φ`, at every closed structurally
well-formed target layout equivalent to `τ` (in particular at `L_φ(τ)`): the BC premises live in
`ext(Γ)`, where extended subtyping is closed under layout equivalence of its endpoints
(`ExtSubtype.of_layout` and ExtSubtype-Trans), and the stored types of the value are layout
equivalent to their images. The relational form is needed by SharedSubtype-Adt, whose field
types at the renamed arguments are only layout equivalent to the renamed field types. -/

namespace BorrowCheck.LLBCA

local notation "BCL" => BCValue.layoutMap

variable {D : BC.DeclCtx}

/-- **Extended subtyping in `ext(Γ)` is closed under layout equivalence of its endpoints.** -/
theorem BC.ExtSubtype.ext_layout (hD : D.WellFormed) {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b a' b' : BC.Value}
    (h : BC.ExtSubtype D Δ (.ext Γ) Α m a b)
    (ha : BC.Value.LayoutEquivalent D a' a) (hb : BC.Value.LayoutEquivalent D b' b)
    (hwa : a.WellFormedL D Δ) (hca : a.Closed) (hwa' : a'.WellFormedL D Δ) (hca' : a'.Closed)
    (hwb' : b'.WellFormedL D Δ) (hcb' : b'.Closed) :
    BC.ExtSubtype D Δ (.ext Γ) Α m a' b' := by
  have hseal : (BC.ExtLftCtx.ext Γ).seal = .ext Γ := by
    simp [BC.ExtLftCtx.seal, BC.ExtLftCtx.ext, BC.ExtLftCtx.forbidden]
  have hnf : ∀ τ : BC.Value, (BC.ExtLftCtx.ext Γ).NoForbidden τ := fun τ => by
    simp [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext]
  have hwb := (h.wellFormedL_iff hD hca).mp hwa
  have hcb := (h.closed_iff hD).mp hca
  have h₁ := (BC.ExtSubtype.of_layout hD ha hca' hca hwa' hwa Α m rfl (hnf _) (hnf _)).1
  have h₂ := (BC.ExtSubtype.of_layout hD hb hcb' hcb hwb' hwb Α m rfl (hnf _) (hnf _)).2
  have h₃ : BC.ExtSubtype D Δ (.ext Γ) Α m a b' :=
    .transRule (by rw [hseal]; exact h) (by rw [hseal]; exact h₂)
  exact .transRule (by rw [hseal]; exact h₁) (by rw [hseal]; exact h₃)

/-- The left endpoint of an extended subtyping is closed and structurally well formed when the
    right one is. -/
theorem BC.ExtSubtype.left_wf (hD : D.WellFormed) {Δ : BC.TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {a b : BC.Value} (h : BC.ExtSubtype D Δ Γ Α m a b)
    (hwb : b.WellFormedL D Δ) (hcb : b.Closed) : a.WellFormedL D Δ ∧ a.Closed := by
  have hca := (h.closed_iff hD).mpr hcb
  exact ⟨(h.wellFormedL_iff hD hca).mpr hwb, hca⟩

/-- The end of a pin from a closed structurally well-formed type is closed and structurally
    well formed. -/
theorem Pin.end_wellFormedL_closed (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {τ τ' : BC.Value} (h : Pin D Δ Γ Α m τ τ')
    (hw : τ.WellFormedL D Δ.toBC) (hc : τ.Closed) : τ'.WellFormedL D Δ.toBC ∧ τ'.Closed :=
  h.induction (fun c => c.WellFormedL D Δ.toBC ∧ c.Closed) ⟨hw, hc⟩
    (fun _ _ _ _ _ _ _ _ hst ih =>
      ⟨(hst.wellFormedL_iff hD ih.2).mp ih.1, (hst.closed_iff hD).mp ih.2⟩)

/-- **A pin in `ext(Γ)` between layout-equivalent endpoints.** -/
theorem Pin.ext_layout (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {m : BC.ExtSubtypeMode} {a b a' b' : BC.Value} (h : Pin D Δ (.ext Γ) ∅ m a b)
    (ha : BC.Value.LayoutEquivalent D a' a) (hb : BC.Value.LayoutEquivalent D b' b)
    (hwa : a.WellFormedL D Δ.toBC) (hca : a.Closed) (hwa' : a'.WellFormedL D Δ.toBC)
    (hca' : a'.Closed) (hwb' : b'.WellFormedL D Δ.toBC) (hcb' : b'.Closed) :
    Pin D Δ (.ext Γ) ∅ m a' b' := by
  have hX : ((BC.ExtLftCtx.ext Γ).withExists ((BC.ExtLftCtx.ext Γ).exists ∪ ∅)).exists = ∅ := by
    simp [BC.ExtLftCtx.withExists, BC.ExtLftCtx.ext]
  have hnf : ∀ τ : BC.Value,
      ((BC.ExtLftCtx.ext Γ).withExists ((BC.ExtLftCtx.ext Γ).exists ∪ ∅)).NoForbidden τ :=
    fun τ => by
      simp [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext,
        BC.ExtLftCtx.withExists]
  have hwb := (Pin.end_wellFormedL_closed hD h hwa hca)
  have h₁ := (BC.ExtSubtype.of_layout hD ha hca' hca hwa' hwa ∅ m hX (hnf _) (hnf _)).1
  have h₂ := (BC.ExtSubtype.of_layout hD hb hcb' hwb.2 hwb' hwb.1 ∅ m hX (hnf _) (hnf _)).2
  rw [Chain.empty_ctx] at h₁ h₂
  exact Pin.cons hD (hwa'.toWF hca') h₁ (Pin.snoc hD (hwb.1.toWF hwb.2) h h₂)

/-- **A bounded pin in `ext(Γ)` between layout-equivalent endpoints.** -/
theorem PinB.ext_layout (hD : D.WellFormed) {U : List (Option Lifetime)} {Δ : TyVarCtx}
    {Γ : BC.LftCtx}
    {m : BC.ExtSubtypeMode} {a b a' b' : BC.Value} (h : PinB U D Δ (.ext Γ) ∅ m a b)
    (ha : BC.Value.LayoutEquivalent D a' a) (hb : BC.Value.LayoutEquivalent D b' b)
    (hwa : a.WellFormedL D Δ.toBC) (hca : a.Closed) (hwa' : a'.WellFormedL D Δ.toBC)
    (hca' : a'.Closed) (hwb' : b'.WellFormedL D Δ.toBC) (hcb' : b'.Closed) :
    PinB U D Δ (.ext Γ) ∅ m a' b' := by
  have hX : ((BC.ExtLftCtx.ext Γ).withExists ((BC.ExtLftCtx.ext Γ).exists ∪ ∅)).exists = ∅ := by
    simp [BC.ExtLftCtx.withExists, BC.ExtLftCtx.ext]
  have hnf : ∀ τ : BC.Value,
      ((BC.ExtLftCtx.ext Γ).withExists ((BC.ExtLftCtx.ext Γ).exists ∪ ∅)).NoForbidden τ :=
    fun τ => by
      simp [BC.ExtLftCtx.NoForbidden, BC.ExtLftCtx.forbidden, BC.ExtLftCtx.ext,
        BC.ExtLftCtx.withExists]
  have hwb := (Pin.end_wellFormedL_closed hD h.toPin hwa hca)
  have h₁ := (BC.ExtSubtype.of_layout hD ha hca' hca hwa' hwa ∅ m hX (hnf _) (hnf _)).1
  have h₂ := (BC.ExtSubtype.of_layout hD hb hcb' hwb.2 hwb' hwb.1 ∅ m hX (hnf _) (hnf _)).2
  rw [Chain.empty_ctx] at h₁ h₂
  exact Pin.AliasRel.cons hD (PinB.StepMode.stable U Γ m) (Or.inl rfl) (hwa'.toWF hca') h₁
    (Pin.AliasRel.snoc hD (PinB.StepMode.stable U Γ m) (Or.inl rfl) (hwb.1.toWF hwb.2) h h₂)

/-- The image of a closed structurally well-formed type is layout equivalent to it. -/
theorem BCValue.layoutMap_le (hD : D.WellFormed) (φ : Lifetime → Lifetime) {Δ : BC.TyVarCtx}
    {τ : BC.Value} (hw : τ.WellFormedL D Δ) (hc : τ.Closed) :
    BC.Value.LayoutEquivalent D (BCL φ τ) τ :=
  (BCValue.layoutEquivalent_layoutMap hD τ φ hw hc).symm

/-- Layout-equivalent closed structurally well-formed types are compatible. -/
theorem layoutEquivalent_compatL {Δ : BC.TyVarCtx} {a b : BC.Value}
    (h : BC.Value.LayoutEquivalent D a b) (hwa : a.WellFormedL D Δ) (hca : a.Closed)
    (hwb : b.WellFormedL D Δ) (hcb : b.Closed) : BC.Compat D a b :=
  BC.Compat.ofShapeRec hwa hwb hca hcb h.shape_eq

/-- Field types at pointwise layout-equivalent closed structurally well-formed arguments are
    layout equivalent. -/
theorem TypeDecl.fieldTypes_layoutEquivalent_of_args (hD : D.WellFormed) {Δ : BC.TyVarCtx}
    {T : String} {T_d : BC.TypeDecl} (hd : D.HasTypeDecl T T_d) (n : Nat)
    (αs γs : List (Option Lifetime)) {ts us : List BC.Value}
    (hlen : T_d.typeVars.length = ts.length) (hlen' : T_d.typeVars.length = us.length)
    (hwt : ∀ v ∈ ts, v.WellFormedL D Δ) (hct : ∀ v ∈ ts, v.Closed)
    (hwu : ∀ v ∈ us, v.WellFormedL D Δ) (hcu : ∀ v ∈ us, v.Closed)
    (hr : ∀ i (hi : i < ts.length) (hi' : i < us.length),
      BC.Value.LayoutEquivalent D ts[i] us[i])
    (k : Nat) (hk : k < (T_d.fieldTypes n αs ts γs).length)
    (hk' : k < (T_d.fieldTypes n αs us γs).length) :
    BC.Value.LayoutEquivalent D (T_d.fieldTypes n αs ts γs)[k]
      (T_d.fieldTypes n αs us γs)[k] := by
  have hkf : k < (T_d.ctor n).fields.length := by
    simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk
  have hw := hD.ctor_wellFormedLayout hd n (List.getElem_mem hkf)
  have hok : BC.SubstWfOk D (T_d.ctorBinders n) Δ ts us :=
    { decls := hD
      len := hlen
      len' := hlen'
      args := hwt
      args' := hwu
      shape := List.ext_getElem (by simp [← hlen, ← hlen']) fun i hi hi' => by
        simp only [List.getElem_map]
        exact (hr i (by simpa using hi) (by simpa using hi')).shape_eq
      closed := hct
      closed' := hcu }
  simpa only [BC.TypeDecl.fieldTypes, List.getElem_map] using
    BC.Value.substDecl_layoutEquivalent hok hr hw.toL (BC.Value.WellFormedLayout.closed _ hw)

/-- `L_φ` keeps the view of a stored type: the image of a closed structurally well-formed type
    is closed, structurally well formed and layout equivalent to it. -/
private theorem lm_facts (hD : D.WellFormed) (φ : Lifetime → Lifetime) {Δ : BC.TyVarCtx}
    {τ : BC.Value} (hw : τ.WellFormedL D Δ) (hc : τ.Closed) :
    BC.Value.LayoutEquivalent D (BCL φ τ) τ ∧ (BCL φ τ).WellFormedL D Δ ∧ (BCL φ τ).Closed :=
  ⟨BCValue.layoutMap_le hD φ hw hc, BC.wfL_lm' φ hD hw hc, BCValue.closed_layoutMap φ hc⟩

/-- The start of a pin to a closed structurally well-formed type is closed and structurally
    well formed. -/
theorem Pin.start_wellFormedL_closed (hD : D.WellFormed) {Δ : TyVarCtx} {Γ : BC.ExtLftCtx}
    {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {τ τ' : BC.Value} (h : Pin D Δ Γ Α m τ τ') :
    τ'.WellFormedL D Δ.toBC → τ'.Closed → τ.WellFormedL D Δ.toBC ∧ τ.Closed := fun hw hc =>
  h.induction_back (fun c => c.WellFormedL D Δ.toBC ∧ c.Closed) ⟨hw, hc⟩
    (fun _ _ _ _ _ _ _ _ hst ih => BC.ExtSubtype.left_wf hD hst ih.1 ih.2)

/-- The start of a bounded pin to a closed structurally well-formed type is closed and
    structurally well formed. -/
theorem PinB.start_wellFormedL_closed (hD : D.WellFormed) {U : List (Option Lifetime)}
    {Δ : TyVarCtx} {Γ : BC.ExtLftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {τ τ' : BC.Value}
    (h : PinB U D Δ Γ Α m τ τ') :
    τ'.WellFormedL D Δ.toBC → τ'.Closed → τ.WellFormedL D Δ.toBC ∧ τ.Closed :=
  Pin.start_wellFormedL_closed hD h.toPin

/-- An extended subtyping in `ext(Γ)` from a closed structurally well-formed type `X` to a
    closed structurally well-formed `Y` gives one from `L_φ(X)` to every closed structurally
    well-formed type layout equivalent to `Y`. -/
private theorem ext_sandL (hD : D.WellFormed) (φ : Lifetime → Lifetime) {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {X Y Y₁ : BC.Value}
    (hs : BC.ExtSubtype D Δ (.ext Γ) Α m X Y) (hwY : Y.WellFormedL D Δ) (hcY : Y.Closed)
    (hle : BC.Value.LayoutEquivalent D Y₁ Y) (hw₁ : Y₁.WellFormedL D Δ) (hc₁ : Y₁.Closed) :
    BC.ExtSubtype D Δ (.ext Γ) Α m (BCL φ X) Y₁ := by
  obtain ⟨hwX, hcX⟩ := BC.ExtSubtype.left_wf hD hs hwY hcY
  obtain ⟨hl, hwl, hcl⟩ := lm_facts hD φ hwX hcX
  exact BC.ExtSubtype.ext_layout hD hs hl hle hwX hcX hwl hcl hw₁ hc₁

/-- An extended subtyping in `ext(Γ)` from `X` to a closed structurally well-formed `Y` gives
    one between their images. -/
private theorem ext_sandLR (hD : D.WellFormed) (φ : Lifetime → Lifetime) {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {m : BC.ExtSubtypeMode} {X Y : BC.Value}
    (hs : BC.ExtSubtype D Δ (.ext Γ) Α m X Y) (hwY : Y.WellFormedL D Δ) (hcY : Y.Closed) :
    BC.ExtSubtype D Δ (.ext Γ) Α m (BCL φ X) (BCL φ Y) := by
  obtain ⟨hl, hwl, hcl⟩ := lm_facts hD φ hwY hcY
  exact ext_sandL hD φ hs hwY hcY hl hwl hcl

/-- A member of a list of closed well-formed types, and its image in the mapped list. -/
private theorem view_facts (φ : Lifetime → Lifetime) {τ_f τ_view : BC.Value}
    {τs : List BC.Value} (hmem : τ_view ∈ τ_f :: τs) :
    BCL φ τ_view ∈ BCL φ τ_f :: τs.map (BCL φ) := by
  rw [← List.map_cons]
  exact List.mem_map_of_mem hmem

private theorem cl_mb {α : Option BC.LftVar} {p c : BC.Value}
    (h : (BC.Value.mutBorrow α p c).Closed) : p.Closed ∧ c.Closed := ⟨h.2.1, h.2.2⟩

private theorem cl_one_shrBorrow {α : Option BC.LftVar} {τ : BC.Value}
    (h : (BC.Value.shrBorrow α τ).Closed) : τ.Closed := h.2

private theorem cl_one_mutLoan {α : Option BC.LftVar} {τ : BC.Value}
    (h : (BC.Value.mutLoan α τ).Closed) : τ.Closed := h.2

private theorem cl_one_shrLoan {α : Option BC.LftVar} {τ : BC.Value}
    (h : (BC.Value.shrLoan α τ).Closed) : τ.Closed := h.2

private theorem cl_rb {α β : Option BC.LftVar} {p f : BC.Value}
    (h : (BC.Value.resBorrow α p β f).Closed) : p.Closed ∧ f.Closed := ⟨h.2.1, h.2.2.2⟩

private theorem cl_rl {α β : Option BC.LftVar} {p c f : BC.Value}
    (h : (BC.Value.resLoan α p c β f).Closed) : p.Closed ∧ c.Closed ∧ f.Closed :=
  ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩

private theorem cl_ite {s : SymbolId} {a b : BC.Value}
    (h : (BC.Value.ifThenElse s a b).Closed) : a.Closed ∧ b.Closed := h

private theorem cl_mb_mk {α : Option BC.LftVar} {p c : BC.Value} (hα : BC.LftVar.ClosedIn [] α)
    (hp : p.Closed) (hc : c.Closed) : (BC.Value.mutBorrow α p c).Closed := ⟨hα, hp, hc⟩

private theorem cl_ml_mk {α : Option BC.LftVar} {τ : BC.Value} (hα : BC.LftVar.ClosedIn [] α)
    (hτ : τ.Closed) : (BC.Value.mutLoan α τ).Closed := ⟨hα, hτ⟩

/-- **Bounded shared views along `L_φ`**, at every closed structurally well-formed target layout
    equivalent to the original one. -/
theorem SharedSubtypeVTB.layoutMapRel (hD : D.WellFormed) (φ : Lifetime → Lifetime)
    {U : List (Option Lifetime)} {Δ : TyVarCtx} {Γ : LftCtx} {m : BC.ExtSubtypeMode} {v : Value}
    {τ : BC.Value}
    (h : SharedSubtypeVTB D Δ U Γ m v τ) :
    ∀ {Γ₀ : LftCtx} {Α₀ : BC.LftSet} {ad : Bool}, v.WellFormed D Δ Γ₀ Α₀ ad →
      τ.WellFormedL D Δ.toBC → τ.Closed →
      ∀ τ₁, BC.Value.LayoutEquivalent D τ₁ τ → τ₁.WellFormedL D Δ.toBC → τ₁.Closed →
        SharedSubtypeVTB D Δ U Γ m (v.layoutMap φ) τ₁ := by
  induction h with
  | lit hv hτ hs =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hle hw₁ hc₁
      subst hv hτ
      rw [BC.Value.LayoutEquivalent.inv_lit hle]
      simp only [Value.layoutMap]
      exact .lit rfl rfl hs
  | var hv hτ hc =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hle hw₁ hc₁
      subst hv hτ
      rw [BC.Value.LayoutEquivalent.inv_var hle]
      simp only [Value.layoutMap]
      exact .var rfl rfl hc
  | mutBorrow hv hτ hge hs hvc ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hle hw₁ hc₁
      subst hv hτ
      obtain ⟨p₁, c₁, rfl, hp, hc⟩ := BC.Value.LayoutEquivalent.inv_mutBorrow hle
      obtain ⟨-, -, hpp, hwv, hwp⟩ := hwf
      have hc0 := (hpp.closed_iff hD).mp hwp.closed
      have hw0 := (hpp.wellFormedL_iff hD hwp.closed).mp hwp.toL
      obtain ⟨hl0, hwl0, hcl0⟩ := lm_facts hD φ hw0 hc0
      simp only [BC.Value.WellFormedL.mutBorrow_iff] at hwτ hw₁
      simp only [BC.Value.Closed, BC.Value.ClosedIn] at hcτ hc₁
      simp only [Value.layoutMap]
      exact .mutBorrow rfl rfl hge
        (BC.ExtSubtype.ext_layout hD hs hp hl0 hwτ.2.1 hcτ.2.1 hw₁.2.1 hc₁.2.1 hwl0 hcl0)
        (ih hwv hwτ.2.2 hcτ.2.2 c₁ hc hw₁.2.2 hc₁.2.2)
  | mutBorrowExists hv hτ hm hge hge' hcomp hvc hs ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      obtain ⟨p₁, c₁, rfl, -, -⟩ := BC.Value.LayoutEquivalent.inv_mutBorrow hL
      obtain ⟨-, -, hpp, hwv, hwp⟩ := hwf
      have hc0 := (hpp.closed_iff hD).mp hwp.closed
      have hw0 := (hpp.wellFormedL_iff hD hwp.closed).mp hwp.toL
      obtain ⟨hwX, hcX⟩ := BC.ExtSubtype.left_wf hD hs hwτ hcτ
      have hwc := (BC.Value.WellFormedL.mutBorrow_iff.mp hwX).2.2
      have hcc := (cl_mb hcX).2
      simp only [Value.layoutMap]
      exact .mutBorrowExists rfl rfl hm hge hge'
        ((BC.Compat.self_layoutMap φ hD hw0 hc0).symm.trans hcomp)
        (ih hwv hwc hcc _ (.refl rfl) hwc hcc)
        (BC.ExtSubtype.ext_layout hD hs (.refl rfl) hL hwX hcX hwX hcX hw₁ hc₁)
  | cyclicMutBorrow hv hτ hge hs hpin =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      obtain ⟨p₁, c₁, rfl, hp, hc⟩ := BC.Value.LayoutEquivalent.inv_mutBorrow hL
      obtain ⟨-, -, -, -, hwp, -, hpp, -, hwc0⟩ := hwf
      have hc0 := (hpp.closed_iff hD).mp hwp.closed
      have hw0 := (hpp.wellFormedL_iff hD hwp.closed).mp hwp.toL
      obtain ⟨hl0, hwl0, hcl0⟩ := lm_facts hD φ hw0 hc0
      obtain ⟨hlc, hwlc, hclc⟩ := lm_facts hD φ hwc0.toL hwc0.closed
      have hwτ' := BC.Value.WellFormedL.mutBorrow_iff.mp hwτ
      have hw₁' := BC.Value.WellFormedL.mutBorrow_iff.mp hw₁
      simp only [Value.layoutMap]
      exact .cyclicMutBorrow rfl rfl hge
        (BC.ExtSubtype.ext_layout hD hs hp hl0 hwτ'.2.1 (cl_mb hcτ).1 hw₁'.2.1 (cl_mb hc₁).1
          hwl0 hcl0)
        (Pin.ext_layout hD hpin hlc hc hwc0.toL hwc0.closed hwlc hclc hw₁'.2.2 (cl_mb hc₁).2)
  | cyclicMutBorrowExists hv hτ hm hge hcomp hpin =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      obtain ⟨p₁, c₁, rfl, hp, -⟩ := BC.Value.LayoutEquivalent.inv_mutBorrow hL
      obtain ⟨-, -, -, -, hwp, -, hpp, -, -⟩ := hwf
      have hc0 := (hpp.closed_iff hD).mp hwp.closed
      have hw0 := (hpp.wellFormedL_iff hD hwp.closed).mp hwp.toL
      obtain ⟨hwS, hcS⟩ := PinB.start_wellFormedL_closed hD hpin hwτ hcτ
      obtain ⟨hlS, hwlS, hclS⟩ := lm_facts hD φ hwS hcS
      have hwτ' := BC.Value.WellFormedL.mutBorrow_iff.mp hwτ
      have hw₁' := BC.Value.WellFormedL.mutBorrow_iff.mp hw₁
      simp only [BCValue.layoutMap] at hlS hwlS hclS
      simp only [Value.layoutMap]
      exact .cyclicMutBorrowExists rfl rfl hm hge
        ((BC.Compat.self_layoutMap φ hD hw0 hc0).symm.trans (hcomp.trans
          (layoutEquivalent_compatL hp hw₁'.2.1 (cl_mb hc₁).1 hwτ'.2.1 (cl_mb hcτ).1).symm))
        (PinB.ext_layout hD hpin hlS hL hwS hcS hwlS hclS hw₁ hc₁)
  | deadMutBorrow hv hτ hge hs hpin =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      obtain ⟨p₁, c₁, rfl, hp, hc⟩ := BC.Value.LayoutEquivalent.inv_mutBorrow hL
      obtain ⟨-, -, hwp, -, hpp, -, hwc0⟩ := hwf
      have hc0 := (hpp.closed_iff hD).mp hwp.closed
      have hw0 := (hpp.wellFormedL_iff hD hwp.closed).mp hwp.toL
      obtain ⟨hl0, hwl0, hcl0⟩ := lm_facts hD φ hw0 hc0
      obtain ⟨hlc, hwlc, hclc⟩ := lm_facts hD φ hwc0.toL hwc0.closed
      have hwτ' := BC.Value.WellFormedL.mutBorrow_iff.mp hwτ
      have hw₁' := BC.Value.WellFormedL.mutBorrow_iff.mp hw₁
      simp only [Value.layoutMap]
      exact .deadMutBorrow rfl rfl hge
        (BC.ExtSubtype.ext_layout hD hs hp hl0 hwτ'.2.1 (cl_mb hcτ).1 hw₁'.2.1 (cl_mb hc₁).1
          hwl0 hcl0)
        (Pin.ext_layout hD hpin hlc hc hwc0.toL hwc0.closed hwlc hclc hw₁'.2.2 (cl_mb hc₁).2)
  | deadMutBorrowExists hv hτ hm hge hcomp hpin =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      obtain ⟨p₁, c₁, rfl, hp, -⟩ := BC.Value.LayoutEquivalent.inv_mutBorrow hL
      obtain ⟨-, -, hwp, -, hpp, -, -⟩ := hwf
      have hc0 := (hpp.closed_iff hD).mp hwp.closed
      have hw0 := (hpp.wellFormedL_iff hD hwp.closed).mp hwp.toL
      obtain ⟨hwS, hcS⟩ := PinB.start_wellFormedL_closed hD hpin hwτ hcτ
      obtain ⟨hlS, hwlS, hclS⟩ := lm_facts hD φ hwS hcS
      have hwτ' := BC.Value.WellFormedL.mutBorrow_iff.mp hwτ
      have hw₁' := BC.Value.WellFormedL.mutBorrow_iff.mp hw₁
      simp only [BCValue.layoutMap] at hlS hwlS hclS
      simp only [Value.layoutMap]
      exact .deadMutBorrowExists rfl rfl hm hge
        ((BC.Compat.self_layoutMap φ hD hw0 hc0).symm.trans (hcomp.trans
          (layoutEquivalent_compatL hp hw₁'.2.1 (cl_mb hc₁).1 hwτ'.2.1 (cl_mb hcτ).1).symm))
        (PinB.ext_layout hD hpin hlS hL hwS hcS hwlS hclS hw₁ hc₁)
  | shrBorrow hv hτ hge hs =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      obtain ⟨x, rfl, -⟩ := BC.Value.LayoutEquivalent.inv_shrBorrow hL
      have h' := ext_sandL hD φ hs hwτ hcτ hL hw₁ hc₁
      simp only [BCValue.layoutMap] at h'
      simp only [Value.layoutMap]
      exact .shrBorrow rfl rfl hge h'
  | deadShrBorrow hv hτ hge hs =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      obtain ⟨x, rfl, -⟩ := BC.Value.LayoutEquivalent.inv_shrBorrow hL
      have h' := ext_sandL hD φ hs hwτ hcτ hL hw₁ hc₁
      simp only [BCValue.layoutMap] at h'
      simp only [Value.layoutMap]
      exact .deadShrBorrow rfl rfl hge h'
  | mutLoan hv hle hmem hs =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv
      have h' := ext_sandL hD φ hs hwτ hcτ hL hw₁ hc₁
      simp only [BCValue.layoutMap] at h'
      simp only [Value.layoutMap]
      exact .mutLoan rfl hle (view_facts φ hmem) h'
  | mutLoanExists hv hm hle hmem hs =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv
      have h' := ext_sandL hD φ hs hwτ hcτ hL hw₁ hc₁
      simp only [BCValue.layoutMap] at h'
      simp only [Value.layoutMap]
      exact .mutLoanExists rfl hm hle (view_facts φ hmem) h'
  | virtualMutLoan hv hle hmem hs =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv
      have h' := ext_sandL hD φ hs hwτ hcτ hL hw₁ hc₁
      simp only [BCValue.layoutMap] at h'
      simp only [Value.layoutMap]
      exact .virtualMutLoan rfl hle (view_facts φ hmem) h'
  | virtualMutLoanExists hv hm hle hmem hs =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv
      have h' := ext_sandL hD φ hs hwτ hcτ hL hw₁ hc₁
      simp only [BCValue.layoutMap] at h'
      simp only [Value.layoutMap]
      exact .virtualMutLoanExists rfl hm hle (view_facts φ hmem) h'
  | cyclicMutLoan hv hmem hs =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv
      obtain ⟨hwS, hcS⟩ := Pin.start_wellFormedL_closed hD hs hwτ hcτ
      obtain ⟨hlS, hwlS, hclS⟩ := lm_facts hD φ hwS hcS
      simp only [BCValue.layoutMap] at hlS hwlS hclS
      simp only [Value.layoutMap]
      exact .cyclicMutLoan rfl (view_facts φ hmem)
        (Pin.ext_layout hD hs hlS hL hwS hcS hwlS hclS hw₁ hc₁)
  | fakeMutLoan hv hτ hle hvi ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      obtain ⟨x, rfl, hx⟩ := BC.Value.LayoutEquivalent.inv_mutLoan hL
      simp only [Value.layoutMap]
      exact .fakeMutLoan rfl rfl hle
        (ih hwf (BC.Value.WellFormedL.mutLoan_iff.mp hwτ) (cl_one_mutLoan hcτ) x hx
          (BC.Value.WellFormedL.mutLoan_iff.mp hw₁) (cl_one_mutLoan hc₁))
  | fakeMutLoanExists hv hτ hm hle hvi ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      obtain ⟨x, rfl, hx⟩ := BC.Value.LayoutEquivalent.inv_mutLoan hL
      simp only [Value.layoutMap]
      exact .fakeMutLoanExists rfl rfl hm hle
        (ih hwf (BC.Value.WellFormedL.mutLoan_iff.mp hwτ) (cl_one_mutLoan hcτ) x hx
          (BC.Value.WellFormedL.mutLoan_iff.mp hw₁) (cl_one_mutLoan hc₁))
  | virtualMutLoanSkip hv hvi ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv
      simp only [Value.layoutMap]
      exact .virtualMutLoanSkip rfl (ih hwf.1 hwτ hcτ τ₁ hL hw₁ hc₁)
  | fakeMutLoanSkip hv hvi ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv
      simp only [Value.layoutMap]
      exact .fakeMutLoanSkip rfl (ih hwf hwτ hcτ τ₁ hL hw₁ hc₁)
  | shrLoan hv hτ hvi ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      obtain ⟨x, rfl, hx⟩ := BC.Value.LayoutEquivalent.inv_shrLoan hL
      simp only [Value.layoutMap]
      exact .shrLoan rfl rfl
        (ih hwf.2 (BC.Value.WellFormedL.shrLoan_iff.mp hwτ) (cl_one_shrLoan hcτ) x hx
          (BC.Value.WellFormedL.shrLoan_iff.mp hw₁) (cl_one_shrLoan hc₁))
  | resBorrow hv hle hge hmem hs₁ hs₂ =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv
      obtain ⟨-, -, -, -, -, -, hff, -, hwf_f, -⟩ := hwf
      have hc0 := (hff.closed_iff hD).mp hwf_f.closed
      have hw0 := (hff.wellFormedL_iff hD hwf_f.closed).mp hwf_f.toL
      have h₂ := ext_sandL hD φ hs₂ hwτ hcτ hL hw₁ hc₁
      simp only [BCValue.layoutMap] at h₂
      simp only [Value.layoutMap]
      exact .resBorrow rfl hle hge (view_facts φ hmem) (ext_sandLR hD φ hs₁ hw0 hc0) h₂
  | resBorrowExists hv hm hle hge hmem hcomp hs =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv
      obtain ⟨-, -, -, -, -, -, hff, -, hwf_f, -⟩ := hwf
      have hc0 := (hff.closed_iff hD).mp hwf_f.closed
      have hw0 := (hff.wellFormedL_iff hD hwf_f.closed).mp hwf_f.toL
      obtain ⟨hwX, hcX⟩ := BC.ExtSubtype.left_wf hD hs hwτ hcτ
      have hwf' := (BC.Value.WellFormedL.resBorrow_iff.mp hwX).2.2
      have hcf' := (cl_rb hcX).2
      have h' := ext_sandL hD φ hs hwτ hcτ hL hw₁ hc₁
      simp only [BCValue.layoutMap] at h'
      simp only [Value.layoutMap]
      exact .resBorrowExists rfl hm hle hge (view_facts φ hmem)
        ((BC.Compat.self_layoutMap φ hD hw0 hc0).symm.trans
          (hcomp.trans (BC.Compat.self_layoutMap φ hD hwf' hcf'))) h'
  | cyclicResBorrow hv hτ hge hmem hs₁ hs₂ =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      obtain ⟨f₁, c₁, rfl, hf, hc⟩ := BC.Value.LayoutEquivalent.inv_mutBorrow hL
      obtain ⟨-, -, -, hff, -, hwf_f, -, -⟩ := hwf
      have hc0 := (hff.closed_iff hD).mp hwf_f.closed
      have hw0 := (hff.wellFormedL_iff hD hwf_f.closed).mp hwf_f.toL
      obtain ⟨hl0, hwl0, hcl0⟩ := lm_facts hD φ hw0 hc0
      have hwτ' := BC.Value.WellFormedL.mutBorrow_iff.mp hwτ
      have hw₁' := BC.Value.WellFormedL.mutBorrow_iff.mp hw₁
      simp only [Value.layoutMap]
      exact .cyclicResBorrow rfl rfl hge (view_facts φ hmem)
        (BC.ExtSubtype.ext_layout hD hs₁ hf hl0 hwτ'.2.1 (cl_mb hcτ).1 hw₁'.2.1 (cl_mb hc₁).1
          hwl0 hcl0)
        (ext_sandL hD φ hs₂ hwτ'.2.2 (cl_mb hcτ).2 hc hw₁'.2.2 (cl_mb hc₁).2)
  | cyclicResBorrowExists hv hτ hm hge hmem hcomp hs =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      obtain ⟨f₁, c₁, rfl, hf, -⟩ := BC.Value.LayoutEquivalent.inv_mutBorrow hL
      obtain ⟨-, -, -, hff, -, hwf_f, -, -⟩ := hwf
      have hc0 := (hff.closed_iff hD).mp hwf_f.closed
      have hw0 := (hff.wellFormedL_iff hD hwf_f.closed).mp hwf_f.toL
      have hwτ' := BC.Value.WellFormedL.mutBorrow_iff.mp hwτ
      have hw₁' := BC.Value.WellFormedL.mutBorrow_iff.mp hw₁
      obtain ⟨hwS, hcS⟩ := PinB.start_wellFormedL_closed hD hs hwτ hcτ
      obtain ⟨hlS, hwlS, hclS⟩ := lm_facts hD φ hwS hcS
      simp only [BCValue.layoutMap] at hlS hwlS hclS
      simp only [Value.layoutMap]
      exact .cyclicResBorrowExists rfl rfl hm hge (view_facts φ hmem)
        ((BC.Compat.self_layoutMap φ hD hw0 hc0).symm.trans (hcomp.trans
          (layoutEquivalent_compatL hf hw₁'.2.1 (cl_mb hc₁).1 hwτ'.2.1 (cl_mb hcτ).1).symm))
        (PinB.ext_layout hD hs hlS hL hwS hcS hwlS hclS hw₁ hc₁)
  | activatedResBorrow hv hτ hvb ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      obtain ⟨p₁, f₁, rfl, hp, hf⟩ := BC.Value.LayoutEquivalent.inv_resBorrow hL
      obtain ⟨-, hwvb, -⟩ := hwf
      have hwτ' := BC.Value.WellFormedL.resBorrow_iff.mp hwτ
      have hw₁' := BC.Value.WellFormedL.resBorrow_iff.mp hw₁
      have hcp := layoutEquivalent_compatL hp hw₁'.2.1 (cl_rb hc₁).1 hwτ'.2.1 (cl_rb hcτ).1
      have hcf := layoutEquivalent_compatL hf hw₁'.2.2 (cl_rb hc₁).2 hwτ'.2.2 (cl_rb hcτ).2
      simp only [Value.layoutMap]
      exact .activatedResBorrow rfl rfl
        (ih hwvb (BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hwτ'.1.symm, hwτ'.2.2, hwτ'.2.1⟩)
          (cl_mb_mk hcτ.2.2.1 (cl_rb hcτ).2 (cl_rb hcτ).1) _ (.mutBorrow rfl rfl hf hp)
          (BC.Value.WellFormedL.mutBorrow_iff.mpr
            ⟨hcf.trans (hwτ'.1.symm.trans hcp.symm), hw₁'.2.2, hw₁'.2.1⟩)
          (cl_mb_mk hc₁.2.2.1 (cl_rb hc₁).2 (cl_rb hc₁).1))
  | activatedResBorrowSkip hv hvb ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv
      simp only [Value.layoutMap]
      exact .activatedResBorrowSkip rfl (ih hwf.2.1 hwτ hcτ τ₁ hL hw₁ hc₁)
  | resBorrowRight hτ hvb ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hτ
      obtain ⟨p₁, f₁, rfl, hp, hf⟩ := BC.Value.LayoutEquivalent.inv_resBorrow hL
      have hwτ' := BC.Value.WellFormedL.resBorrow_iff.mp hwτ
      have hw₁' := BC.Value.WellFormedL.resBorrow_iff.mp hw₁
      have hcp := layoutEquivalent_compatL hp hw₁'.2.1 (cl_rb hc₁).1 hwτ'.2.1 (cl_rb hcτ).1
      have hcf := layoutEquivalent_compatL hf hw₁'.2.2 (cl_rb hc₁).2 hwτ'.2.2 (cl_rb hcτ).2
      exact .resBorrowRight rfl
        (ih hwf (BC.Value.WellFormedL.mutBorrow_iff.mpr ⟨hwτ'.1.symm, hwτ'.2.2, hwτ'.2.1⟩)
          (cl_mb_mk hcτ.2.2.1 (cl_rb hcτ).2 (cl_rb hcτ).1) _ (.mutBorrow rfl rfl hf hp)
          (BC.Value.WellFormedL.mutBorrow_iff.mpr
            ⟨hcf.trans (hwτ'.1.symm.trans hcp.symm), hw₁'.2.2, hw₁'.2.1⟩)
          (cl_mb_mk hc₁.2.2.1 (cl_rb hc₁).2 (cl_rb hc₁).1))
  | resLoan hv hge hle hcomp hvc hmem hs ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv
      obtain ⟨-, -, -, hwvc, -, -, -, -, -, hwp, -, -⟩ := hwf
      obtain ⟨hwX, hcX⟩ := BC.ExtSubtype.left_wf hD hs hwτ hcτ
      have hwX' := BC.Value.WellFormedL.resLoan_iff.mp hwX
      have hcX' := cl_rl hcX
      obtain ⟨hlc, hwlc, hclc⟩ := lm_facts hD φ hwX'.2.2.2.1 hcX'.2.1
      have h' := ext_sandL hD φ hs hwτ hcτ hL hw₁ hc₁
      simp only [BCValue.layoutMap] at h'
      simp only [Value.layoutMap]
      exact .resLoan rfl hge hle
        ((BC.Compat.self_layoutMap φ hD hwp.toL hwp.closed).symm.trans (hcomp.trans
          (BC.Compat.self_layoutMap φ hD hwX'.2.2.1 hcX'.1)))
        (ih hwvc hwX'.2.2.2.1 hcX'.2.1 _ hlc hwlc hclc) (view_facts φ hmem) h'
  | resLoanExists hv hm hμ hμU hge hle hcomp hvc hmem hs ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv
      obtain ⟨-, -, -, hwvc, -, -, -, -, -, hwp, -, -⟩ := hwf
      obtain ⟨hwX, hcX⟩ := BC.ExtSubtype.left_wf hD hs hwτ hcτ
      have hwX' := BC.Value.WellFormedL.resLoan_iff.mp hwX
      have hcX' := cl_rl hcX
      obtain ⟨hlc, hwlc, hclc⟩ := lm_facts hD φ hwX'.2.2.2.1 hcX'.2.1
      have h' := ext_sandL hD φ hs hwτ hcτ hL hw₁ hc₁
      simp only [BCValue.layoutMap] at h'
      simp only [Value.layoutMap]
      exact .resLoanExists rfl hm hμ hμU hge hle
        ((BC.Compat.self_layoutMap φ hD hwp.toL hwp.closed).symm.trans (hcomp.trans
          (BC.Compat.self_layoutMap φ hD hwX'.2.2.1 hcX'.1)))
        (ih hwvc hwX'.2.2.2.1 hcX'.2.1 _ hlc hwlc hclc) (view_facts φ hmem) h'
  | cyclicResLoan hv hle hmem hs =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv
      have h' := ext_sandL hD φ hs hwτ hcτ hL hw₁ hc₁
      simp only [BCValue.layoutMap] at h'
      simp only [Value.layoutMap]
      exact .cyclicResLoan rfl hle (view_facts φ hmem) h'
  | cyclicResLoanExists hv hm hle hmem hs =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv
      have h' := ext_sandL hD φ hs hwτ hcτ hL hw₁ hc₁
      simp only [BCValue.layoutMap] at h'
      simp only [Value.layoutMap]
      exact .cyclicResLoanExists rfl hm hle (view_facts φ hmem) h'
  | activatedResLoan hv hτ hdead hcomp hs hvl ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      obtain ⟨p₁, c₁, f₁, rfl, hp, hc, hf⟩ := BC.Value.LayoutEquivalent.inv_resLoan hL
      obtain ⟨-, hwrl, hwvl, -⟩ := hwf
      have hwrl' := BC.Value.WellFormedL.resLoan_iff.mp hwrl.toL
      have hcrl' := cl_rl hwrl.closed
      have hwτ' := BC.Value.WellFormedL.resLoan_iff.mp hwτ
      have hw₁' := BC.Value.WellFormedL.resLoan_iff.mp hw₁
      simp only [Value.layoutMap]
      exact .activatedResLoan rfl rfl hdead
        ((BC.Compat.self_layoutMap φ hD hwrl'.2.2.1 hcrl'.1).symm.trans (hcomp.trans
          (layoutEquivalent_compatL hp hw₁'.2.2.1 (cl_rl hc₁).1 hwτ'.2.2.1 (cl_rl hcτ).1).symm))
        (ext_sandL hD φ hs hwτ'.2.2.2.1 (cl_rl hcτ).2.1 hc hw₁'.2.2.2.1 (cl_rl hc₁).2.1)
        (ih hwvl (BC.Value.WellFormedL.mutLoan_iff.mpr hwτ'.2.2.2.2)
          (cl_ml_mk hcτ.2.2.2.1 (cl_rl hcτ).2.2) _ (.mutLoan rfl rfl hf)
          (BC.Value.WellFormedL.mutLoan_iff.mpr hw₁'.2.2.2.2)
          (cl_ml_mk hc₁.2.2.2.1 (cl_rl hc₁).2.2))
  | activatedResLoanSkip hv hvl ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv
      simp only [Value.layoutMap]
      exact .activatedResLoanSkip rfl (ih hwf.2.2.1 hwτ hcτ τ₁ hL hw₁ hc₁)
  | ghost hv hv0 ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv
      simp only [Value.layoutMap]
      exact .ghost rfl (ih hwf hwτ hcτ τ₁ hL hw₁ hc₁)
  | resLoanDeadRight hτ hdead hcpc hccf hvl ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hτ
      obtain ⟨p₁, c₁, f₁, rfl, hp, hc, hf⟩ := BC.Value.LayoutEquivalent.inv_resLoan hL
      have hwτ' := BC.Value.WellFormedL.resLoan_iff.mp hwτ
      have hw₁' := BC.Value.WellFormedL.resLoan_iff.mp hw₁
      have cp := layoutEquivalent_compatL hp hw₁'.2.2.1 (cl_rl hc₁).1 hwτ'.2.2.1 (cl_rl hcτ).1
      have cc := layoutEquivalent_compatL hc hw₁'.2.2.2.1 (cl_rl hc₁).2.1 hwτ'.2.2.2.1
        (cl_rl hcτ).2.1
      have cf := layoutEquivalent_compatL hf hw₁'.2.2.2.2 (cl_rl hc₁).2.2 hwτ'.2.2.2.2
        (cl_rl hcτ).2.2
      exact .resLoanDeadRight rfl hdead (cp.trans (hcpc.trans cc.symm))
        (cc.trans (hccf.trans cf.symm))
        (ih hwf (BC.Value.WellFormedL.mutLoan_iff.mpr hwτ'.2.2.2.2)
          (cl_ml_mk hcτ.2.2.2.1 (cl_rl hcτ).2.2) _ (.mutLoan rfl rfl hf)
          (BC.Value.WellFormedL.mutLoan_iff.mpr hw₁'.2.2.2.2)
          (cl_ml_mk hc₁.2.2.2.1 (cl_rl hc₁).2.2))
  | box hv hτ hvi ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      obtain ⟨x, rfl, hx⟩ := BC.Value.LayoutEquivalent.inv_box hL
      simp only [Value.layoutMap]
      exact .box rfl rfl (ih hwf (BC.Value.WellFormedL.box_iff.mp hwτ) hcτ x hx
        (BC.Value.WellFormedL.box_iff.mp hw₁) hc₁)
  | @tuple _ _ _ _ _ vs τs hv hτ hlen hall ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      obtain ⟨τs₁, rfl, hlen₁, hle⟩ := BC.Value.LayoutEquivalent.inv_tuple hL
      have hwτs := BC.Value.WellFormedL.tuple_iff.mp hwτ
      have hw₁s := BC.Value.WellFormedL.tuple_iff.mp hw₁
      have hcτs := BC.Values.LC_iff.mp hcτ
      have hc₁s := BC.Values.LC_iff.mp hc₁
      simp only [Value.layoutMap]
      refine .tuple rfl rfl (by simp [hlen, hlen₁]) fun i hi => ?_
      have hi' : i < vs.length := by simpa using hi
      simp only [List.getElem_map]
      exact ih i hi' (Values.WellFormed.get hwf i hi') (hwτs _ (List.getElem_mem _))
        (hcτs _ (List.getElem_mem _)) _ (hle i (by omega)) (hw₁s _ (List.getElem_mem _))
        (hc₁s _ (List.getElem_mem _))
  | fnPtr hv hτ hs =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      obtain ⟨a, b, rfl⟩ := BC.Value.LayoutEquivalent.inv_fnPtr hL
      simp only [Value.layoutMap]
      exact .fnPtr rfl rfl (ext_sandL hD φ hs hwτ hcτ hL hw₁ hc₁)
  | @botBot _ _ _ _ _ v_inner τ₀ τ_b hv hτ hcomp =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      obtain ⟨b₁, rfl, hb⟩ := BC.Value.LayoutEquivalent.inv_bot hL
      cases v_inner with
      | none =>
          simp only [Value.layoutMap]
          exact .botBot rfl rfl ((BC.Compat.self_substLifetimes φ hD hwf.toL hwf.closed).symm.trans
            (hcomp.trans hb.symm))
      | some w =>
          simp only [Value.layoutMap]
          exact .botBot rfl rfl ((BC.Compat.self_substLifetimes φ hD hwf.2.2.2.toL
            hwf.2.2.2.closed).symm.trans (hcomp.trans hb.symm))
  | botEnter hv hvi ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv
      simp only [Value.layoutMap]
      exact .botEnter rfl (ih hwf.2.2.1 hwτ hcτ τ₁ hL hw₁ hc₁)
  | bot hτ hct =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hτ
      obtain ⟨b₁, rfl, hb⟩ := BC.Value.LayoutEquivalent.inv_bot hL
      refine .bot rfl ?_
      unfold CompatType at hct ⊢
      rw [Value.toBC_layoutMap]
      have hwv := Value.WellFormed.toBC_wf hD hwf
      exact (BC.Compat.self_layoutMap φ hD hwv.toL hwv.closed).symm.trans (hct.trans hb.symm)
  | shrLoanLeft hv hvi ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv
      simp only [Value.layoutMap]
      exact .shrLoanLeft rfl (ih hwf.2 hwτ hcτ τ₁ hL hw₁ hc₁)
  | mutLoanRight hτ hvi ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hτ
      obtain ⟨x, rfl, hx⟩ := BC.Value.LayoutEquivalent.inv_mutLoan hL
      exact .mutLoanRight rfl
        (ih hwf (BC.Value.WellFormedL.mutLoan_iff.mp hwτ) (cl_one_mutLoan hcτ) x hx
          (BC.Value.WellFormedL.mutLoan_iff.mp hw₁) (cl_one_mutLoan hc₁))
  | shrLoanRight hτ hvi ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hτ
      obtain ⟨x, rfl, hx⟩ := BC.Value.LayoutEquivalent.inv_shrLoan hL
      exact .shrLoanRight rfl
        (ih hwf (BC.Value.WellFormedL.shrLoan_iff.mp hwτ) (cl_one_shrLoan hcτ) x hx
          (BC.Value.WellFormedL.shrLoan_iff.mp hw₁) (cl_one_shrLoan hc₁))
  | mutLoanRightExists hτ hm hvi hs ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hτ
      obtain ⟨x, rfl, -⟩ := BC.Value.LayoutEquivalent.inv_mutLoan hL
      obtain ⟨hwX, hcX⟩ := BC.ExtSubtype.left_wf hD hs hwτ hcτ
      exact .mutLoanRightExists rfl hm (ih hwf hwX hcX _ (.refl rfl) hwX hcX)
        (BC.ExtSubtype.ext_layout hD hs (.refl rfl) hL hwX hcX hwX hcX hw₁ hc₁)
  | resBorrowRightExists hτ hm hvi hs ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hτ
      obtain ⟨p, f, rfl, -, -⟩ := BC.Value.LayoutEquivalent.inv_resBorrow hL
      obtain ⟨hwX, hcX⟩ := BC.ExtSubtype.left_wf hD hs hwτ hcτ
      exact .resBorrowRightExists rfl hm (ih hwf hwX hcX _ (.refl rfl) hwX hcX)
        (BC.ExtSubtype.ext_layout hD hs (.refl rfl) hL hwX hcX hwX hcX hw₁ hc₁)
  | lower hm hle hU hvi ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      exact .lower hm hle hU (ih hwf hwτ hcτ τ₁ hL hw₁ hc₁)
  | symbolicElim hv hτ hs ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      rw [BC.Value.LayoutEquivalent.inv_lit hL]
      simp only [Value.layoutMap]
      exact .symbolicElim rfl rfl hs
  | symbolicSubtype hv hτ hs ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      rw [BC.Value.LayoutEquivalent.inv_symbolic hL]
      simp only [Value.layoutMap]
      exact .symbolicSubtype rfl rfl hs
  | ifThenElseTrue hv hτ hi hp ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      obtain ⟨a₁, b₁, rfl, ha, hb⟩ := BC.Value.LayoutEquivalent.inv_ifThenElse hL
      obtain ⟨hwv, -, -, -, hw0⟩ := hwf
      obtain ⟨hl0, hwl0, hcl0⟩ := lm_facts hD φ hw0.toL hw0.closed
      have hwτ' := BC.Value.WellFormedL.ifThenElse_iff.mp hwτ
      have hw₁' := BC.Value.WellFormedL.ifThenElse_iff.mp hw₁
      simp only [Value.layoutMap]
      exact .ifThenElseTrue rfl rfl (ih hwv hwτ'.2.1 (cl_ite hcτ).1 a₁ ha hw₁'.2.1 (cl_ite hc₁).1)
        (PinB.ext_layout hD hp hl0 hb hw0.toL hw0.closed hwl0 hcl0 hw₁'.2.2 (cl_ite hc₁).2)
  | ifThenElseFalse hv hτ hp hi ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      obtain ⟨a₁, b₁, rfl, ha, hb⟩ := BC.Value.LayoutEquivalent.inv_ifThenElse hL
      obtain ⟨hwv, -, -, -, hw0⟩ := hwf
      obtain ⟨hl0, hwl0, hcl0⟩ := lm_facts hD φ hw0.toL hw0.closed
      have hwτ' := BC.Value.WellFormedL.ifThenElse_iff.mp hwτ
      have hw₁' := BC.Value.WellFormedL.ifThenElse_iff.mp hw₁
      simp only [Value.layoutMap]
      exact .ifThenElseFalse rfl rfl
        (PinB.ext_layout hD hp hl0 ha hw0.toL hw0.closed hwl0 hcl0 hw₁'.2.1 (cl_ite hc₁).1)
        (ih hwv hwτ'.2.2 (cl_ite hcτ).2 b₁ hb hw₁'.2.2 (cl_ite hc₁).2)
  | @adt Uc Γc mc _ _ T T_d n cons αs? τs αs' τs' τf vs ηs hv hτ hd hαlen hlenτ hcomp hn hηlen hge
      hτf hlen hfields ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ hτf
      obtain ⟨τs₁, rfl, hlen₁, hle⟩ := BC.Value.LayoutEquivalent.inv_adt hL
      obtain ⟨-, hwvs, hwτs⟩ := hwf
      obtain ⟨⟨T_d', hd', -, hlT⟩, hwτs'⟩ := BC.Value.WellFormedL.adt_iff.mp hwτ
      obtain rfl := BC.DeclCtx.HasTypeDecl.unique hd hd'
      have hw₁s := (BC.Value.WellFormedL.adt_iff.mp hw₁).2
      have hcτs := BC.Values.LC_iff.mp hcτ.2
      have hc₁s := BC.Values.LC_iff.mp hc₁.2
      have key : ∀ (σs : List BC.Value) (hσ : σs.length = τs.length),
          (∀ j (hj : j < σs.length), BC.Compat D σs[j] (τs[j]'(hσ ▸ hj))) →
          SharedSubtypeVTB D Δ Uc Γc mc (.adt T n cons αs? σs (vs.map (Value.layoutMap φ)) ηs)
            (.adt T (αs'.map BC.LftVar.ofOpt) τs₁) := by
        intro σs hσ hσc
        refine .adt rfl rfl hd hαlen (by omega) (fun j hj => (hσc j hj).trans ((hcomp j _).trans
          (layoutEquivalent_compatL (hle j (by omega)) (hw₁s _ (List.getElem_mem _))
            (hc₁s _ (List.getElem_mem _)) (hwτs' _ (List.getElem_mem _))
            (hcτs _ (List.getElem_mem _))).symm)) hn hηlen hge rfl ?_ ?_
        · simpa only [List.length_map, BC.TypeDecl.fieldTypes] using hlen
        · intro k hk hk'
          have hk₀ : k < vs.length := by simpa using hk
          have hk₁ : k < (T_d.fieldTypes n αs' τs' (ηs.map some)).length := by
            simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk'
          simp only [List.getElem_map]
          exact ih k hk₀ hk₁ (Values.WellFormed.get hwvs k hk₀)
            (BC.TypeDecl.fieldTypes_wellFormedL hD hd hwτ k hk₁ hcτ.2)
            (BC.TypeDecl.fieldTypes_getElem_closed hD hd hcτ.2 k hk₁) _
            (TypeDecl.fieldTypes_layoutEquivalent_of_args hD hd n αs' (ηs.map some)
              (hlT.trans hlen₁.symm) hlT hw₁s hc₁s hwτs' hcτs (fun i hi _ => hle i hi) k hk' hk₁)
            (BC.TypeDecl.fieldTypes_wellFormedL hD hd hw₁ k hk' hc₁.2)
            (BC.TypeDecl.fieldTypes_getElem_closed hD hd hc₁.2 k hk')
      simp only [Value.layoutMap]
      cases cons with
      | true =>
          simp only [if_true]
          exact key _ (by simp) fun j hj => by
            simp only [List.getElem_map]
            have hwj := hwτs _ (List.getElem_mem (by simpa using hj))
            exact (BC.Compat.self_substLifetimes φ hD hwj.toL hwj.closed).symm
      | false =>
          simp only [Bool.false_eq_true, if_false]
          exact key _ (by simp) fun j hj => by
            simp only [List.getElem_map]
            have hwj := hwτs _ (List.getElem_mem (by simpa using hj))
            exact (BC.Compat.self_layoutMap φ hD hwj.toL hwj.closed).symm
  | @adtView Uc Γc mc _ _ ρ T T_d n cons αs? τs αs' τs' τf vs ηs hv hτ hm hd hαlen hlenτ hcomp hn
      hτf hlen hfields ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ hτf
      obtain ⟨τs₁, rfl, hlen₁, hle⟩ := BC.Value.LayoutEquivalent.inv_adt hL
      obtain ⟨-, hwvs, hwτs⟩ := hwf
      obtain ⟨⟨T_d', hd', -, hlT⟩, hwτs'⟩ := BC.Value.WellFormedL.adt_iff.mp hwτ
      obtain rfl := BC.DeclCtx.HasTypeDecl.unique hd hd'
      have hw₁s := (BC.Value.WellFormedL.adt_iff.mp hw₁).2
      have hcτs := BC.Values.LC_iff.mp hcτ.2
      have hc₁s := BC.Values.LC_iff.mp hc₁.2
      have key : ∀ (σs : List BC.Value) (hσ : σs.length = τs.length),
          (∀ j (hj : j < σs.length), BC.Compat D σs[j] (τs[j]'(hσ ▸ hj))) →
          SharedSubtypeVTB D Δ Uc Γc mc (.adt T n cons αs? σs (vs.map (Value.layoutMap φ)) ηs)
            (.adt T (αs'.map BC.LftVar.ofOpt) τs₁) := by
        intro σs hσ hσc
        refine .adtView rfl rfl hm hd hαlen (by omega) (fun j hj => (hσc j hj).trans
          ((hcomp j _).trans (layoutEquivalent_compatL (hle j (by omega))
            (hw₁s _ (List.getElem_mem _)) (hc₁s _ (List.getElem_mem _))
            (hwτs' _ (List.getElem_mem _)) (hcτs _ (List.getElem_mem _))).symm)) hn rfl ?_ ?_
        · simpa only [List.length_map, BC.TypeDecl.fieldTypes] using hlen
        · intro k hk hk'
          have hk₀ : k < vs.length := by simpa using hk
          have hk₁ : k < (T_d.fieldTypes n αs' τs' (T_d.existsArgs n ρ)).length := by
            simpa only [BC.TypeDecl.fieldTypes, List.length_map] using hk'
          simp only [List.getElem_map]
          exact ih k hk₀ hk₁ (Values.WellFormed.get hwvs k hk₀)
            (BC.TypeDecl.fieldTypes_wellFormedL hD hd hwτ k hk₁ hcτ.2)
            (BC.TypeDecl.fieldTypes_getElem_closed hD hd hcτ.2 k hk₁) _
            (TypeDecl.fieldTypes_layoutEquivalent_of_args hD hd n αs' (T_d.existsArgs n ρ)
              (hlT.trans hlen₁.symm) hlT hw₁s hc₁s hwτs' hcτs (fun i hi _ => hle i hi) k hk' hk₁)
            (BC.TypeDecl.fieldTypes_wellFormedL hD hd hw₁ k hk' hc₁.2)
            (BC.TypeDecl.fieldTypes_getElem_closed hD hd hc₁.2 k hk')
      simp only [Value.layoutMap]
      cases cons with
      | true =>
          simp only [if_true]
          exact key _ (by simp) fun j hj => by
            simp only [List.getElem_map]
            have hwj := hwτs _ (List.getElem_mem (by simpa using hj))
            exact (BC.Compat.self_substLifetimes φ hD hwj.toL hwj.closed).symm
      | false =>
          simp only [Bool.false_eq_true, if_false]
          exact key _ (by simp) fun j hj => by
            simp only [List.getElem_map]
            have hwj := hwτs _ (List.getElem_mem (by simpa using hj))
            exact (BC.Compat.self_layoutMap φ hD hwj.toL hwj.closed).symm
  | @cons Uc Γc mc _ _ T n cons αs? τs τs' vs ηs μs hv hτ hlenτ hcomp hlen hfields ih =>
      intro Γ₀ Α₀ ad hwf hwτ hcτ τ₁ hL hw₁ hc₁
      subst hv hτ
      obtain ⟨ts₁, μs₁, rfl, ⟨hlt₁, hct₁⟩, hlen₁, hle⟩ := BC.Value.LayoutEquivalent.inv_cons hL
      obtain ⟨-, hwvs, hwτs⟩ := hwf
      have hwμs := (BC.Value.WellFormedL.cons_iff.mp hwτ).2.2
      have hw₁μs := (BC.Value.WellFormedL.cons_iff.mp hw₁).2.2
      have hcμs := BC.Values.LC_iff.mp hcτ.2
      have hc₁μs := BC.Values.LC_iff.mp hc₁.2
      have key : ∀ (σs : List BC.Value) (hσ : σs.length = τs.length),
          (∀ j (hj : j < σs.length), BC.Compat D σs[j] (τs[j]'(hσ ▸ hj))) →
          SharedSubtypeVTB D Δ Uc Γc mc (.adt T n cons αs? σs (vs.map (Value.layoutMap φ)) ηs)
            (.cons T n ts₁ μs₁) := by
        intro σs hσ hσc
        refine .cons rfl rfl (by omega) (fun j hj => (hσc j hj).trans ((hcomp j _).trans
          (hct₁ j (by omega)).symm)) (by simp [hlen, hlen₁]) fun k hk => ?_
        have hk₀ : k < vs.length := by simpa using hk
        simp only [List.getElem_map]
        exact ih k hk₀ (Values.WellFormed.get hwvs k hk₀) (hwμs _ (List.getElem_mem _))
          (hcμs _ (List.getElem_mem _)) _ (hle k (by omega)) (hw₁μs _ (List.getElem_mem _))
          (hc₁μs _ (List.getElem_mem _))
      simp only [Value.layoutMap]
      cases cons with
      | true =>
          simp only [if_true]
          exact key _ (by simp) fun j hj => by
            simp only [List.getElem_map]
            have hwj := hwτs _ (List.getElem_mem (by simpa using hj))
            exact (BC.Compat.self_substLifetimes φ hD hwj.toL hwj.closed).symm
      | false =>
          simp only [Bool.false_eq_true, if_false]
          exact key _ (by simp) fun j hj => by
            simp only [List.getElem_map]
            have hwj := hwτs _ (List.getElem_mem (by simpa using hj))
            exact (BC.Compat.self_layoutMap φ hD hwj.toL hwj.closed).symm


end BorrowCheck.LLBCA

end
