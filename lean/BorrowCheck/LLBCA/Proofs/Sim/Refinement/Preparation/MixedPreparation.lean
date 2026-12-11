module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Preparation.CyclicPreparation
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Observation.CyclicSharedObservation
public import BorrowCheck.LLBCA.Proofs.WfCtxP3
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshotSpine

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
    (hi : ∀ {Γ' v w}, InitialViews D Δ Γ' v w → P v → P w)
    (hc : ∀ {Γ_s v w}, CyclicRepr D Δ Γ_s v w → P v → P w)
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
  have hi {Γ' v w} (h : InitialViews D Δ Γ' v w) (hp : ∃ c, v = .box c) :
      ∃ c, w = .box c := by
    obtain ⟨c, rfl⟩ := hp
    obtain ⟨c', rfl, hc⟩ := h.invert
    exact ⟨c', rfl⟩
  have hc {Γ_s v w} (h : CyclicRepr D Δ Γ_s v w) (hp : ∃ c, v = .box c) :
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

/-- Every binding decreases ordinarily onto its cyclic snapshot
    (`Value.cyclicSnapshot_ordinaryBases`). -/
theorem Env.OrdinaryBases.cyclicSnapshotPrefix
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {bases : SnapTable}
    (hΩ : Env.WellFormedAndLive D Δ Γ Ω)
    (htable : Ω.SnapshotTable D Δ (Env.hctx Γ Ω) bases) (n : Nat) :
    Env.OrdinaryBases D Δ (Env.hctx Γ Ω) Ω (Ω.cyclicSnapshotPrefix bases n) := by
  intro i v v' hv hv'
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hv
  simp only at heq
  subst old
  unfold Env.lookup at hv'
  rw [Env.cyclicSnapshotPrefix_bindings, hget] at hv'
  simp only [Option.map_some, Option.some.injEq] at hv'
  subst hv'
  split
  · exact (v.cyclicSnapshot_ordinaryBases false hΩ.declsWf
      (hΩ.bindingsWf _ (List.mem_of_getElem? hget)) (hΩ.snapshot_bounds htable hv)).1
  · exact .refl v

/-- Round m173B: a snapshot prefix rewrites every binding into a spine-fixed one
    (`Value.cyclicSnapshot_spineFixed`; twin of `Env.cyclicSnapshotPrefix_spineVis`). -/
theorem Env.cyclicSnapshotPrefix_spineFixed_m173B (Ω : Env) (bases : SnapTable) (n : Nat) :
    Env.SpineFixed_m173B Ω (Ω.cyclicSnapshotPrefix bases n) := by
  intro i
  rw [Env.cyclicSnapshotPrefix_bindings]
  cases hget : Ω.bindings[i]? with
  | none => exact .none
  | some p =>
      obtain ⟨b, v⟩ := p
      by_cases hi : i < n
      · simp only [Option.map_some, if_pos hi]
        exact .some (Value.cyclicSnapshot_spineFixed bases ∅ v)
      · simp only [Option.map_some, if_neg hi]
        exact .some (Value.SpineFixed.refl v)

/-- Construct a genuine cyclic component of mixed preparation at any binding.
    The returned table records the previous retained images for subsequent
    finite-observation arguments. -/
theorem MatchPreparation.snapshot
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {v : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hlook : Ω.lookup i = some v) :
    ∃ bases : SnapTable,
      MatchPreparation D Δ Γ Ω (Ω.update i (v.cyclicSnapshot bases false ∅)) ∧
      Ω.SnapshotTable D Δ (Env.hctx Γ Ω) bases ∧
      Env.SimInvariant D Δ Γ [] (Ω.update i (v.cyclicSnapshot bases false ∅)) := by
  obtain ⟨bases, htable, hstep, hinv', himages, hbc⟩ :=
    hinv.hiddenCyclicSnapshot hlook
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨⟨b, old⟩, hget, heq⟩ := Option.map_eq_some_iff.mp hlook
  simp only at heq
  subst old
  have hr := v.cyclicSnapshot_repr false hΩ.declsWf
    (hΩ.bindingsWf _ (List.mem_of_getElem? hget))
    (hΩ.snapshot_bounds htable hlook)
  exact ⟨bases, .cyclic ⟨.step hstep (.refl rfl), Env.CyclicRepr.update hget hr,
    himages, Env.curFrame_bindings_length_update _ _ _,
    Env.SpineVis.update hget (v.cyclicSnapshot_spineVis bases ∅),
    Env.OrdinaryBases.update hlook (v.cyclicSnapshot_ordinaryBases false hΩ.declsWf
      (hΩ.bindingsWf _ (List.mem_of_getElem? hget)) (hΩ.snapshot_bounds htable hlook)).1,
    Env.SpineFixed_m173B.update hget (Value.cyclicSnapshot_spineFixed bases ∅ v)⟩,
    htable, hinv'⟩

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
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    ∃ bases : SnapTable,
      MatchPreparation D Δ Γ Ω (Ω.cyclicSnapshot bases) ∧
      Ω.SnapshotTable D Δ (Env.hctx Γ Ω) bases ∧
      Env.SimInvariant D Δ Γ [] (Ω.cyclicSnapshot bases) := by
  obtain ⟨bases, htable, hr, hi, hv, himages, hframe, hbc⟩ :=
    hinv.cyclicSnapshot_refines
  have hΩ : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  exact ⟨bases, .cyclic ⟨hr, hv, himages, hframe, Ω.cyclicSnapshotPrefix_spineVis bases _,
    Env.OrdinaryBases.cyclicSnapshotPrefix hΩ htable _,
    Ω.cyclicSnapshotPrefix_spineFixed_m173B bases _⟩, htable, hi⟩

theorem MatchPreparation.of_snapshotTables
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {tables : List SnapTable}
    (ht : Ω.SnapshotTables D Δ Γ tables)
    (hinv : Env.SimInvariant D Δ Γ [] Ω) :
    MatchPreparation D Δ Γ Ω (Ω.cyclicSnapshots tables) := by
  induction ht with
  | nil heq =>
      subst heq
      exact .refl _
  | @cons source tables bases tail heq hs ht ih =>
      subst heq
      obtain ⟨hr, hi⟩ := hinv.cyclicSnapshotPrefix_refines hs source.bindings.length
      obtain ⟨hv, himages⟩ := hinv.cyclicSnapshotPrefix_views hs source.bindings.length
      have hprep : MatchPreparation D Δ Γ source (source.cyclicSnapshot bases) :=
        .cyclic ⟨hr, hv, himages, source.cyclicSnapshotPrefix_frameLength bases _,
          source.cyclicSnapshotPrefix_spineVis bases _,
          Env.OrdinaryBases.cyclicSnapshotPrefix
            (by simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive) hs _,
          source.cyclicSnapshotPrefix_spineFixed_m173B bases _⟩
      exact .trans hprep (ih hi)

/-- Old shared observations survive arbitrary finite mixed preparation, even
    when retained current annotations and constructor flags change. -/
theorem MatchPreparation.shared_observation_le
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γr : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {v : Value} {σ : BC.Ty}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hΓ : BC.Ctx.Le (Env.hctx Γ Ω) Γr)
    (hr : EnvRead Ω π v) (hs : SharedSubtypeVT D Δ Γr v σ) :
    ∃ w, EnvRead Ω' π w ∧ SharedSubtypeVT D Δ Γr w σ := by
  induction h generalizing v with
  | @initial source target h =>
      have hi := h.refinement.preserves hinv
      have hwf : Env.WellFormedAndLive D Δ Γ target := by
        simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
      obtain ⟨w, hr', hv⟩ := (h.views.mono hΓ).read hr
      exact ⟨w, hr', hv.sharedSubtype
        (Env.wellFormed_read_at hwf.bindingsWf hr' hwf.declsWf) hs⟩
  | @cyclic source target h =>
      have hwf : Env.WellFormedAndLive D Δ Γ source := by
        simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
      have hi := h.refinement.preserves hinv
      have hwf' : Env.WellFormedAndLive D Δ Γ target := by
        simpa only [Env.consAnonList_nil] using hi.core.wellFormedAndLive
      obtain ⟨w, hr', hv⟩ := h.views.read hr
      have hw' := Env.wellFormed_read_at hwf'.bindingsWf hr' hwf'.declsWf
      simp only [h.refinement.hctx_eq hwf.declsWf] at hw'
      exact ⟨w, hr', hv.sharedSubtype hwf.declsWf hΓ
        (Env.wellFormed_read_at hwf.bindingsWf hr hwf.declsWf) hw' hs⟩
  | trans h₁ h₂ ih₁ ih₂ =>
      have hi := h₁.refinement.preserves hinv
      obtain ⟨w, hr', hs'⟩ := ih₁ hinv hΓ hr hs
      exact ih₂ hi (by rw [h₁.refinement.hctx_eq hinv.core.wellFormedAndLive.declsWf]; exact hΓ)
        hr' hs'

/-- The finite cyclic leaf construction as actual mixed preparation, with
    actual target read/support and unchanged original BC environment. -/
theorem PlaceEval.prepare_shared_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {pre π : Path} {v : Value} {k : Capa}
    {T : String} {T_d : BC.TypeDecl} {c : Nat} {cons : Bool}
    {αs : Option AdtHeader} {αs' : List (Option Lifetime)}
    {τs τs' : List BC.Ty} {vs : List Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hp : PlaceEval (Env.hctx Γ Ω) Ω pre v [] k (.adt T c cons αs τs vs ηs ζ φ) π)
    (hr : EnvRead Ω pre v) (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists c = [])
    (hs : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v (.adt T (αs'.map BC.LftVar.ofOpt) τs')) :
    ∃ Ω₁ w,
      MatchPreparation D Δ Γ Ω Ω₁ ∧
      EnvRead Ω₁ pre w ∧
      SharedSubtypeVT D Δ (Env.hctx Γ Ω) w (.cons T c τs' (T_d.fieldTypes c αs' τs')) ∧
      Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC := by
  obtain ⟨tables, w, ht, hr', hobs, -, hi, hbc⟩ :=
    hp.snapshot_shared_constructor hinv (Or.inl ⟨_, _, _, _, _, _, _, rfl⟩) hr hT hex hs
  exact ⟨Ω.cyclicSnapshots tables, w, .of_snapshotTables ht hinv, hr', hobs, hi, hbc⟩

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
    {αs : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    (h : MatchPreparation D Δ Γ Ω Ω')
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} (hk : ∀ γ, k ≠ .deref γ)
    (hp : Place Γ Ω p k (.adt T c cons αs τs vs ηs ζ φ) π) :
    ∃ cons' αs' ws ηs' ζ' φ', Place Γ Ω' p k (.adt T c cons' αs' τs ws ηs' ζ' φ') π := by
  induction h generalizing cons αs vs ηs ζ φ with
  | initial h =>
      obtain ⟨ws, hp', hr⟩ := h.place_adt hp
      exact ⟨cons, αs, ws, ηs, ζ, φ, hp'⟩
  | cyclic h =>
      obtain ⟨cons', αs', ws, ηs', ζ', φ', hp', hflag, hr⟩ :=
        h.views.place_adt h.frameLength hk hp
      exact ⟨cons', αs', ws, ηs', ζ', φ', hp'⟩
  | trans h₁ h₂ ih₁ ih₂ =>
      obtain ⟨cons₁, αs₁, ws, ηs₁, ζ₁, φ₁, hp₁⟩ := ih₁ hp
      exact ih₂ hp₁

/-- Mixed preparation transports the original SB and admissible spine. Only
    its initial annotation decreases; the nonempty current lifetime and
    current type are literally unchanged. -/
theorem MatchPreparation.shared_spine
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ : BC.Ty} {α : Option Lifetime}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      CurrentViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ)) :
    ∃ η, EnvRead Ω' π (.shrBorrow ℓ α₀ η α τ) ∧
      (∀ root, Ω'.lookup π.pos = some root →
        CurrentViewSpine Γ root π.projs (.shrBorrow ℓ α₀ η α τ)) ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω) η τ₀ := by
  induction h generalizing τ₀ with
  | initial h => exact h.shared_spine hr hs
  | @cyclic source target h =>
      obtain ⟨hr', hs'⟩ := h.shared_spine hr hs
      exact ⟨τ₀, hr', hs', .refl⟩
  | @trans source target middle h₁ h₂ ih₁ ih₂ =>
      have hinv₁ := h₁.refinement.preserves hinv
      obtain ⟨η₁, hr₁, hs₁, hb₁⟩ := ih₁ hinv hr hs
      obtain ⟨η₂, hr₂, hs₂, hb₂⟩ := ih₂ hinv₁ hr₁ hs₁
      rw [h₁.refinement.hctx_eq hinv.core.wellFormedAndLive.declsWf] at hb₂
      exact ⟨η₂, hr₂, hs₂, BC.SubtypeM.trans hb₂ hb₁⟩

/-- Transport the original selected write through any finite mixed preparation.
    The leaf is fixed for the entire induction; outputs have exactly the
    original BC image, not merely compatible types or constructor indices. -/
theorem MatchPreparation.write_current_image
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' out : Env}
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ : BC.Ty} {α : Option Lifetime} {new : Value}
    (h : MatchPreparation D Δ Γ Ω Ω')
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      CurrentViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ))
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
        h.views.write_current_image h.images hs hw h.spineVis
      have hframe : out'.curFrame.bindings.length = out.curFrame.bindings.length :=
        (hw'.curFrame_bindings_length.trans h.frameLength).trans
          hw.curFrame_bindings_length.symm
      exact ⟨out', hw', houtputs.toBC_eq hframe⟩
  | trans h₁ h₂ ih₁ ih₂ =>
      have hinv₁ := h₁.refinement.preserves hinv
      obtain ⟨η₁, hr₁, hs₁, hb₁⟩ := h₁.shared_spine hinv hr hs
      obtain ⟨out₁, hw₁, heq₁⟩ := ih₁ hinv hr hs hw
      obtain ⟨out₂, hw₂, heq₂⟩ := ih₂ hinv₁ hr₁ hs₁ hw₁
      exact ⟨out₂, hw₂, heq₂.trans heq₁⟩

/-- Finish the fixed-c constructor write after initial plus invisible cyclic
    preparation. The checked current step, full invariant, acyclicity, and
    exact ORIGINAL chosen BC environment are conclusions. -/
theorem MatchPreparation.finish_constructor
    {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env} {Ω_c : BC.Env}
    {π : Path} {x : String} {ℓ : LoanId} {α₀ : Lifetime}
    {τ₀ τ τ' : BC.Ty} {α : Option Lifetime}
    {Q : BC.Projs} {Pi : BC.PathElems} {T : String} {T_d : BC.TypeDecl} {c : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty}
    (h : MatchPreparation D Δ Γ Ω Ω₁)
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hfind : Ω.findVarPos x = some π.pos)
    (hr : EnvRead Ω π (.shrBorrow ℓ α₀ τ₀ α τ))
    (hs : ∀ root, Ω.lookup π.pos = some root →
      CurrentViewSpine Γ root π.projs (.shrBorrow ℓ α₀ τ₀ α τ))
    (hnonempty : α ≠ none)
    (hacc : BC.Ty.PlaceProj Γ τ Q .immut (.adt T αs τs) Pi)
    (hT : D.HasTypeDecl T T_d) (hc : c < T_d.constructors.length)
    (hex : T_d.ctorExists c = [])
    (hwr : BC.Ty.Write τ Pi (.cons T c τs (T_d.fieldTypes c αs τs)) τ')
    (hready : ∃ η, EnvRead Ω₁ π (.shrBorrow ℓ α₀ η α τ) ∧
      BC.SharedSubtype D Δ.toBC (Env.hctx Γ Ω₁) η τ')
    (hchosen : ∀ η,
      ∃ selected, EnvWrite Ω π (.shrBorrow ℓ α₀ η α τ') selected ∧
        selected.toBC = Ω_c) :
    ∃ Ω_l, Refine D Δ Γ Ω Ω_l ∧ Env.SimInvariant D Δ Γ [] Ω_l ∧
      Ω_l.toBC = Ω_c := by
  obtain ⟨η, hr₁, hs₁, -⟩ := h.shared_spine hinv hr hs
  obtain ⟨η', hr', hready⟩ := hready
  have heq := hr'.det hr₁
  cases heq
  obtain ⟨selected, hwselected, hbc⟩ :=
    hchosen η
  obtain ⟨Ω_l, hwfinal, houtputs⟩ :=
    h.write_current_image hinv hr hs hwselected
  have hinv₁ := h.refinement.preserves hinv
  have hfind₁ := (h.findVarPos_eq x).trans hfind
  obtain ⟨href, hinv_l⟩ :=
    hwfinal.current_constructor_refines hinv₁ hfind₁ hr₁ hs₁ hnonempty
      hready hacc hT hc hex hwr
  exact ⟨Ω_l, h.refinement.trans href, hinv_l, houtputs.trans hbc⟩

end BorrowCheck.LLBCA

end
