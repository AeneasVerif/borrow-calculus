module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.CyclicPreparation

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Finite checked preparation using initial changes and BC-invisible cyclic
    changes. Neither a target invariant nor the eventual current write is a
    constructor premise. -/
inductive MatchPreparation (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) :
    Env → Env → Prop where
  | initial : ∀ {Ω Ω' : Env},
      InitialPreparation D Δ Γ Ω Ω' → MatchPreparation D Δ Γ Ω Ω'
  | cyclic : ∀ {Ω Ω' : Env},
      CyclicPreparation D Δ Γ Ω Ω' → MatchPreparation D Δ Γ Ω Ω'
  | trans : ∀ {Ω Ω' Ω₁ : Env}, MatchPreparation D Δ Γ Ω Ω₁ →
      MatchPreparation D Δ Γ Ω₁ Ω' → MatchPreparation D Δ Γ Ω Ω'

theorem MatchPreparation.refl {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    (Ω : Env) : MatchPreparation D Δ Γ Ω Ω :=
  .initial (.refl Ω)

/-- Transport a property of an actual read through both kinds of preparation.
    Callers must establish preservation for each representation relation. -/
theorem MatchPreparation.read_property
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {v : Value} {P : Value → Prop}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hi : ∀ {v w}, InitialViews D Δ Γ v w → P v → P w)
    (hc : ∀ {v w}, CyclicRepr D Δ Γ v w → P v → P w)
    (hr : EnvRead Ω π v) (hp : P v) :
    ∃ w, EnvRead Ω' π w ∧ P w := by
  induction h generalizing v with
  | initial h =>
      obtain ⟨w, hr', hv⟩ := h.views.read hr
      exact ⟨w, hr', hi hv hp⟩
  | cyclic h =>
      obtain ⟨w, hr', hv⟩ := h.views.read hr
      exact ⟨w, hr', hc hv hp⟩
  | trans h₁ h₂ ih₁ ih₂ =>
      obtain ⟨w, hr', hp'⟩ := ih₁ hr hp
      exact ih₂ hr' hp'

theorem MatchPreparation.read_box
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {v : Value}
    (h : MatchPreparation D Δ Γ Ω Ω') (hr : EnvRead Ω π (.box v)) :
    ∃ w, EnvRead Ω' π (.box w) := by
  have hi {v w} (h : InitialViews D Δ Γ v w) (hp : ∃ c, v = .box c) :
      ∃ c, w = .box c := by
    obtain ⟨c, rfl⟩ := hp
    obtain ⟨c', rfl, hc⟩ := h.invert
    exact ⟨c', rfl⟩
  have hc {v w} (h : CyclicRepr D Δ Γ v w) (hp : ∃ c, v = .box c) :
      ∃ c, w = .box c := by
    obtain ⟨c, rfl⟩ := hp
    obtain ⟨c', rfl, hc⟩ := h.invert
    exact ⟨c', rfl⟩
  obtain ⟨w, hr', c, rfl⟩ := h.read_property hi hc hr ⟨v, rfl⟩
  exact ⟨c, hr'⟩

theorem MatchPreparation.refinement
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : MatchPreparation D Δ Γ Ω Ω') : Refine D Δ Γ Ω Ω' := by
  induction h with
  | initial h => exact h.refinement
  | cyclic h => exact h.refinement
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Construct a genuine cyclic component of mixed preparation at any binding.
    The returned table records the previous retained images for subsequent
    finite-observation arguments. -/
theorem MatchPreparation.snapshot
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hlook : Ω.lookup i = some v) :
    ∃ bases : LoanId → BC.Value,
      MatchPreparation D Δ Γ Ω (Ω.update i (v.cyclicSnapshot bases false)) ∧
      (∀ {π : Path} {ℓ : LoanId} {β : Option Lifetime}
        {τ_p τ_c : BC.Value} {c : Value},
        EnvRead Ω π (.cyclicMutBorrow ℓ β τ_p τ_c c) → bases ℓ = c.toBC) ∧
      Env.SimInvariant D Δ Γ [] (Ω.update i (v.cyclicSnapshot bases false)) ∧
      (Ω.update i (v.cyclicSnapshot bases false)).BorrowDepAcyclic := by
  obtain ⟨bases, htable, hstep, hinv', hacyc', himages, hbc⟩ :=
    hinv.hiddenCyclicSnapshot hacyc hlook
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
  simp only at heq
  subst old
  have hr := v.cyclicSnapshot_repr false hΩ.declsWf
    (hΩ.bindingsWf _ (List.mem_of_getElem? hget))
    (hΩ.toWellFormed.snapshot_bounds htable hlook)
  exact ⟨bases, .cyclic ⟨.step hstep (.refl rfl), Env.CyclicRepr.update hget hr,
    himages, Env.curFrame_bindings_length_update _ _ _⟩, htable, hinv', hacyc'⟩

theorem MatchPreparation.frameLength
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : MatchPreparation D Δ Γ Ω Ω') :
    Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  induction h with
  | initial h => exact h.frameLength
  | cyclic h => exact h.frameLength
  | trans h₁ h₂ ih₁ ih₂ => exact ih₂.trans ih₁

/-- A whole-source snapshot is one finite cyclic component of preparation,
    with exact source-table equations for all retained pairs. -/
theorem MatchPreparation.snapshot_all
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic) :
    ∃ bases : LoanId → BC.Value,
      MatchPreparation D Δ Γ Ω (Ω.cyclicSnapshot bases) ∧
      (∀ {π : Path} {ℓ : LoanId} {β : Option Lifetime}
        {τ_p τ_c : BC.Value} {c : Value},
        EnvRead Ω π (.cyclicMutBorrow ℓ β τ_p τ_c c) → bases ℓ = c.toBC) ∧
      Env.SimInvariant D Δ Γ [] (Ω.cyclicSnapshot bases) ∧
      (Ω.cyclicSnapshot bases).BorrowDepAcyclic := by
  obtain ⟨bases, htable, hr, hi, ha, hv, himages, hframe, hbc⟩ :=
    hinv.cyclicSnapshot_refines hacyc
  exact ⟨bases, .cyclic ⟨hr, hv, himages, hframe⟩, htable, hi, ha⟩

theorem MatchPreparation.of_snapshotTables
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {tables : List (LoanId → BC.Value)}
    (ht : Ω.SnapshotTables tables)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic) :
    MatchPreparation D Δ Γ Ω (Ω.cyclicSnapshots tables) := by
  induction ht with
  | nil heq =>
      subst heq
      exact .refl _
  | @cons source tables bases tail heq hs ht ih =>
      subst heq
      obtain ⟨hr, hi, ha⟩ := hinv.cyclicSnapshotPrefix_refines hacyc hs source.bindings.length
      obtain ⟨hv, himages⟩ := hinv.cyclicSnapshotPrefix_views hs source.bindings.length
      have hprep : MatchPreparation D Δ Γ source (source.cyclicSnapshot bases) :=
        .cyclic ⟨hr, hv, himages, source.cyclicSnapshotPrefix_frameLength bases _⟩
      exact .trans hprep (ih hi ha)

/-- Old shared observations survive arbitrary finite mixed preparation, even
    when retained current annotations and constructor flags change. -/
theorem MatchPreparation.shared_observation
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {v : Value} {σ : BC.Value}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω π v) (hs : SharedSubtypeVT D Δ Γ v σ) :
    ∃ w, EnvRead Ω' π w ∧ SharedSubtypeVT D Δ Γ w σ := by
  induction h generalizing v with
  | @initial source target h =>
      obtain ⟨hi, ha⟩ := h.refinement.preserves hinv hacyc
      have hwf : Env.WellFormedAndLive D Δ Γ target := by
        simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
      obtain ⟨w, hr', hv⟩ := h.views.read hr
      exact ⟨w, hr', hv.sharedSubtype hwf.declsWf
        (Env.wellFormed_read_at hwf.bindingsWf hr') hs⟩
  | @cyclic source target h =>
      have hwf : Env.WellFormedAndLive D Δ Γ source := by
        simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
      obtain ⟨hi, ha⟩ := h.refinement.preserves hinv hacyc
      have hwf' : Env.WellFormedAndLive D Δ Γ target := by
        simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
      obtain ⟨w, hr', hv⟩ := h.views.read hr
      exact ⟨w, hr', hv.sharedSubtype hwf.declsWf (.refl Γ)
        (Env.wellFormed_read_at hwf.bindingsWf hr)
        (Env.wellFormed_read_at hwf'.bindingsWf hr') hs⟩
  | trans h₁ h₂ ih₁ ih₂ =>
      obtain ⟨hi, ha⟩ := h₁.refinement.preserves hinv hacyc
      obtain ⟨w, hr', hs'⟩ := ih₁ hinv hacyc hr hs
      exact ih₂ hi ha hr' hs'

/-- The finite cyclic leaf construction as actual mixed preparation, with
    actual target read/support and unchanged original BC environment. -/
theorem PlaceEval.prepare_shared_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {k : Capa}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs αs' : List (Option Lifetime)} {τs τs' : List BC.Value} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hp : PlaceEval Γ Ω pre v [] k (.adt T (some c) cons αs τs vs) π)
    (hr : EnvRead Ω pre v) (hT : D.HasTypeDecl T T_d)
    (hs : SharedSubtypeVT D Δ Γ v (.adt T αs' τs')) :
    ∃ Ω₁ w,
      MatchPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧
      SharedSubtypeVT D Δ Γ w (.cons T c αs' τs' (T_d.fieldTypes c αs' τs')) ∧
      Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.BorrowDepAcyclic ∧ Ω₁.toBC = Ω.toBC := by
  obtain ⟨tables, ht, hobs, href, hi, ha, hbc⟩ :=
    hp.snapshot_shared_constructor hinv hacyc hr hT hs
  exact ⟨Ω.cyclicSnapshots tables, _, .of_snapshotTables ht hinv hacyc,
    hr.cyclicSnapshots tables, hobs, hi, ha, hbc⟩

theorem MatchPreparation.toBC_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : MatchPreparation D Δ Γ Ω Ω') : Ω'.toBC = Ω.toBC := by
  induction h with
  | initial h => exact h.toBC_eq
  | cyclic h => exact h.images.toBC_eq h.frameLength
  | trans h₁ h₂ ih₁ ih₂ => exact ih₂.trans ih₁

theorem MatchPreparation.findVarPos_eq
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : MatchPreparation D Δ Γ Ω Ω') (x : String) :
    Ω'.findVarPos x = Ω.findVarPos x := by
  induction h with
  | initial h => exact h.findVarPos_eq x
  | cyclic h => exact h.views.findVarPos_eq h.frameLength x
  | trans h₁ h₂ ih₁ ih₂ => exact ih₂.trans ih₁

theorem MatchPreparation.place_adt
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {k : Capa} {π : Path} {T : String} {c : Nat} {cons : Bool}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {vs : List Value}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hp : Place Γ Ω p k (.adt T (some c) cons αs τs vs) π) :
    ∃ cons' ws, Place Γ Ω' p k (.adt T (some c) cons' αs τs ws) π := by
  induction h generalizing cons vs with
  | initial h =>
      obtain ⟨ws, hp', hr⟩ := h.place_adt hp
      exact ⟨cons, ws, hp'⟩
  | cyclic h =>
      obtain ⟨cons', ws, hp', hflag, hr⟩ := h.views.place_adt h.frameLength hp
      exact ⟨cons', ws, hp'⟩
  | trans h₁ h₂ ih₁ ih₂ =>
      obtain ⟨cons₁, ws, hp₁⟩ := ih₁ hp
      exact ih₂ hp₁

/-- Mixed preparation transports the original SB and admissible spine. Only
    its initial annotation decreases; the nonempty current lifetime and
    current type are literally unchanged. -/
theorem MatchPreparation.shared_spine
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ τ : BC.Value} {α : Option Lifetime}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      CurrentViewSpine Γ root π.projs (.shrBorrow ℓ P α₀ τ₀ α τ)) :
    ∃ η, EnvRead Ω' π (.shrBorrow ℓ P α₀ η α τ) ∧
      (∀ root, Ω'.lookup π.pos = some root →
        CurrentViewSpine Γ root π.projs (.shrBorrow ℓ P α₀ η α τ)) ∧
      BC.SharedSubtype D Δ.toBC Γ η τ₀ := by
  induction h generalizing τ₀ with
  | initial h => exact h.shared_spine hr hs
  | @cyclic source target h =>
      have hwf : Env.WellFormed D Δ Γ source := by
        simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive.toWellFormed
      obtain ⟨hr', hs'⟩ := h.shared_spine hwf hr hs
      exact ⟨τ₀, hr', hs', .refl rfl⟩
  | @trans source target middle h₁ h₂ ih₁ ih₂ =>
      obtain ⟨hinv₁, hacyc₁⟩ := h₁.refinement.preserves hinv hacyc
      obtain ⟨η₁, hr₁, hs₁, hb₁⟩ := ih₁ hinv hacyc hr hs
      obtain ⟨η₂, hr₂, hs₂, hb₂⟩ := ih₂ hinv₁ hacyc₁ hr₁ hs₁
      obtain ⟨hinv₂, hacyc₂⟩ := h₂.refinement.preserves hinv₁ hacyc₁
      have hwf₂ : Env.WellFormedAndLive D Δ Γ target := by
        simpa only [Env.consAnonList_nil] using hinv₂.core.wellFormedAndLive
      have hη₂ := (Env.wellFormed_read_at hwf₂.bindingsWf hr₂).2.2.1
      exact ⟨η₂, hr₂, hs₂, BC.SharedSubtype.trans hwf₂.declsWf hη₂ hb₂ hb₁⟩

/-- Transport the original selected write through any finite mixed preparation.
    The leaf is fixed for the entire induction; outputs have exactly the
    original BC image, not merely compatible types or constructor indices. -/
theorem MatchPreparation.write_current_image
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' out : Env}
    {π : Path} {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ τ : BC.Value} {α : Option Lifetime} {new : Value}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hr : EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      CurrentViewSpine Γ root π.projs (.shrBorrow ℓ P α₀ τ₀ α τ))
    (hw : EnvWrite Ω π new out) :
    ∃ out', EnvWrite Ω' π new out' ∧ out'.toBC = out.toBC := by
  induction h generalizing τ₀ out with
  | initial h =>
      obtain ⟨out', hw', houtputs⟩ := h.views.write (InitialViews.refl new) hw
      have hframe : out'.curFrame.bindings.length = out.curFrame.bindings.length :=
        (hw'.curFrame_bindings_length.trans h.frameLength).trans
          hw.curFrame_bindings_length.symm
      exact ⟨out', hw', houtputs.toBC_eq hframe⟩
  | cyclic h =>
      obtain ⟨out', hw', houtputs⟩ :=
        h.views.write_current_image h.images hs hw
      have hframe : out'.curFrame.bindings.length = out.curFrame.bindings.length :=
        (hw'.curFrame_bindings_length.trans h.frameLength).trans
          hw.curFrame_bindings_length.symm
      exact ⟨out', hw', houtputs.toBC_eq hframe⟩
  | trans h₁ h₂ ih₁ ih₂ =>
      obtain ⟨hinv₁, hacyc₁⟩ := h₁.refinement.preserves hinv hacyc
      obtain ⟨η₁, hr₁, hs₁, hb₁⟩ := h₁.shared_spine hinv hacyc hr hs
      obtain ⟨out₁, hw₁, heq₁⟩ := ih₁ hinv hacyc hr hs hw
      obtain ⟨out₂, hw₂, heq₂⟩ := ih₂ hinv₁ hacyc₁ hr₁ hs₁ hw₁
      exact ⟨out₂, hw₂, heq₂.trans heq₁⟩

/-- Finish the fixed-c constructor write after initial plus invisible cyclic
    preparation. The checked current step, full invariant, acyclicity, and
    exact ORIGINAL chosen BC environment are conclusions. -/
theorem MatchPreparation.finish_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env} {Ω_c : BC.Env}
    {π : Path} {x : String} {ℓ : LoanId} {P : Projs} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Value} {α : Option Lifetime}
    {Q : BC.Projs} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value}
    (h : MatchPreparation D Δ Γ Ω Ω₁)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hacyc : Ω.BorrowDepAcyclic)
    (hfind : Ω.findVarPos x = some π.pos)
    (hr : EnvRead Ω π (.shrBorrow ℓ P α₀ τ₀ α τ))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      CurrentViewSpine Γ root π.projs (.shrBorrow ℓ P α₀ τ₀ α τ))
    (hnonempty : α ≠ none)
    (hacc : BC.Access Γ τ Q .immut (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hwr : BC.Write τ Pi (.cons T c αs τs (T_d.fieldTypes c αs τs)) τ')
    (hready : ∃ η, EnvRead Ω₁ π (.shrBorrow ℓ P α₀ η α τ) ∧
      BC.SharedSubtype D Δ.toBC Γ η τ')
    (hchosen : ∀ η, BC.SharedSubtype D Δ.toBC Γ η τ₀ →
      BC.SharedSubtype D Δ.toBC Γ η τ' →
      ∃ selected, EnvWrite Ω π (.shrBorrow ℓ P α₀ η α τ') selected ∧
        selected.toBC = Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.BorrowDepAcyclic ∧ Ω_l.toBC = Ω_c := by
  obtain ⟨η, hr₁, hs₁, hbelow⟩ := h.shared_spine hinv hacyc hr hs
  obtain ⟨η', hr', hready⟩ := hready
  have heq := hr'.det hr₁
  cases heq
  obtain ⟨selected, hwselected, hbc⟩ := hchosen η hbelow hready
  obtain ⟨Ω_l, hwfinal, houtputs⟩ :=
    h.write_current_image hinv hacyc hr hs hwselected
  obtain ⟨hinv₁, hacyc₁⟩ := h.refinement.preserves hinv hacyc
  have hfind₁ := (h.findVarPos_eq x).trans hfind
  obtain ⟨href, hinv_l, hacyc_l⟩ :=
    hwfinal.current_constructor_refines hinv₁ hacyc₁ hfind₁ hr₁ hs₁ hnonempty
      hready hacc hT hc hwr
  exact ⟨Ω_l, h.refinement.trans href, hinv_l, hacyc_l, houtputs.trans hbc⟩

end BorrowCheck.LLBCA

end
