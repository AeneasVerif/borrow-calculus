module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.LiveView
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.SourceAt

/-!
# TC-K: the scoped witness of the endable evidence (round m371A, W of `reports/bc3-wI-m369.md`)

The endable evidence of a root, carried down to a mutable borrow (`Value.EndableEvidence.readOf`,
`Env.killStep_of_rootEvidence`), gives the kill-step at the borrow's view or a live lifetime
`b' ≤ α` of the bound's node above it. This file shows that the witness is **scoped**: when the
root's endable source is valid in a context `Γs` with no hidden lifetime (an entry source of a
named root, `hidden_wf`), a hidden witness is one of the existentials of a folded value on the
borrow's own path (`Env.InsideFoldedHiding`).

* `BC.SubtypeTF.killStep_or_live_mem_m371A`: `BC.SubtypeTF.killStep_or_live` whose witness is a
  lifetime of the bound.
* `BCValueEndableSource.killStep_or_live_valid_m371A`: the witness is valid in the source's
  validity context (bounds of the first and third disjuncts are valid, `BC.Ty.substDecl_allValid`).
* `Value.EvS_m371A`: the evidence without its `endable` form — forgettable, a source, or the frozen
  mode of a variable payload (`Value.ReadMode`'s M0); `Value.EvS_m371A.readOf`: the scoped twin
  of `Value.EndableEvidence.readOf`, whose validity context grows by the existentials of the
  folds it descends (no `AllValidLifetimes` premise: the `endable` form, the only reader of it,
  is replaced by the frozen mode).
* `Env.killStep_of_rootEvidenceScoped_m371A`: W at a state of the phase.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.BC

private theorem ty_sizeOf_pos_m371A (v : Ty) : 0 < sizeOf v := by
  cases v with
  | lit | var | mutBorrow | mutLoan | shrBorrow | shrLoan | resBorrow | resLoan | box | tuple
    | adt | variants | cons | bot | fnPtr | symbolic | ifThenElse =>
      simp
      omega

/-- `BC.SubtypeTF.killStep_or_live` with the witness a lifetime of the bound. -/
theorem SubtypeTF.killStep_or_live_mem_m371A {D : DeclCtx} {Δ : TyVarCtx} (hD : D.WellFormed)
    {α : Option Lifetime} {P C : Ty}
    (hw : (Ty.mutBorrow α P C).WellFormed D Δ) :
    ∀ (σ : Ty) {Γ : LftCtx} {Α : LftSet},
      SubtypeTF D Δ Γ Α (.mutBorrow α P C) σ → Ty.KSDead D Δ Γ σ →
      Subtype D Δ (Γ.killOpt α) ∅ C P ∨
        ∃ b : Option Lifetime, ¬ LftDead Γ b ∧ LftGe Γ α b ∧ ∀ z, b = some z → z ∈ σ.lifetimes
  | σ, Γ, Α, h, hb => by
      cases h with
      | refl he =>
          subst he
          by_cases hd : LftDead Γ α
          · have hs := hb (by rwa [LftVar.toFree?_bind_free])
            rw [LftCtx.kill_eq_of_dead hd]
            exact .inl hs
          · refine .inr ⟨α, hd, .reflOld rfl, fun z hz => ?_⟩
            subst hz
            simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]
      | @mutBorrow _ _ v₀ v₁ α' β τ_p τ'_p τ_c τ'_c h0 h1 hge hp hc hwp =>
          subst h1
          injection h0 with ha hP hC
          have ha' : α' = α := by
            have := congrArg LftVar.toFree? ha
            simpa only [LftVar.toFree?_bind_free] using this.symm
          subst ha' hP hC
          by_cases hd : LftDead Γ β
          · have hs := hb (by rwa [LftVar.toFree?_bind_free])
            have hcc : Subtype D Δ (Γ.killOpt α') ∅ C τ'_c := by
              refine (hc.toSubtype.mono (Ctx.Le.kill_self Γ α')).to_empty_alpha fun γ hγ => ?_
              cases α' with
              | none => simp [LftSet.filterLe] at hγ
              | some a =>
                  have hle := (Ctx.Le.kill_self Γ (some a)).lftLe (LftSet.le_of_mem_filterLe hγ)
                  exact (LftDead.killed Γ (some a)).leDead hle
            have hcp : Subtype D Δ (Γ.killOpt α') ∅ τ'_c τ'_p := hs.mono (Ctx.Le.kill_self Γ α')
            have hpp : Subtype D Δ (Γ.killOpt α') ∅ τ'_p P :=
              hp.toSubtype.mono (Ctx.Le.kill_self Γ α')
            exact .inl (Subtype.trans hcc (Subtype.trans hcp hpp))
          · refine .inr ⟨β, hd, hge, fun z hz => ?_⟩
            subst hz
            simp [Ty.lifetimes, LftVar.freeLifetimes, LftVar.toFree?]
      | bot h0 _ hf _ _ =>
          subst h0
          exact .inl (by simpa only [LftVar.toFree?_bind_free] using (hf.mutBorrow_inv hD hw).1)
      | mutLoanRightForget h0 _ _ hf =>
          subst h0
          exact .inl (by simpa only [LftVar.toFree?_bind_free] using (hf.mutBorrow_inv hD hw).1)
      | @mutLoanRight _ _ _ _ κ _ τ' h0 h1 hs =>
          subst h0 h1
          refine (SubtypeTF.killStep_or_live_mem_m371A hD hw τ' hs hb).imp_right ?_
          rintro ⟨b, hnd, hge, hm⟩
          exact ⟨b, hnd, hge, fun z hz => by
            simp only [Ty.lifetimes, Finset.mem_union]
            exact .inr (hm z hz)⟩
      | @shrLoanRight _ _ _ _ κ _ τ' h0 h1 hs =>
          subst h0 h1
          refine (SubtypeTF.killStep_or_live_mem_m371A hD hw τ' hs hb).imp_right ?_
          rintro ⟨b, hnd, hge, hm⟩
          exact ⟨b, hnd, hge, fun z hz => by
            simp only [Ty.lifetimes, Finset.mem_union]
            exact .inr (hm z hz)⟩
      | mutBorrowDeadRight _ _ hf _ _ =>
          exact .inl (by simpa only [LftVar.toFree?_bind_free] using (hf.mutBorrow_inv hD hw).1)
      | shrBorrowDeadRight _ _ hf _ =>
          exact .inl (by simpa only [LftVar.toFree?_bind_free] using (hf.mutBorrow_inv hD hw).1)
      | @resLoanRight _ _ _ _ a b τ_p' τ_c' τ_f' h1 hd _ _ hs _ _ =>
          subst h1
          refine (SubtypeTF.killStep_or_live_mem_m371A hD hw _ hs (by
            simp only [Ty.KSDead] at hb ⊢
            exact hb (by rwa [LftVar.toFree?_bind_free]))).imp_right ?_
          rintro ⟨b', hnd, hge, hm⟩
          refine ⟨b', hnd, hge, fun z hz => ?_⟩
          have h := hm z hz
          simp only [Ty.lifetimes, Finset.mem_union] at h ⊢
          rcases h with h | h
          · exact .inl (.inr h)
          · exact .inr h
      | @resBorrowRight _ _ _ _ a b τ_p' τ_f' h1 hs _ =>
          subst h1
          have hlt : sizeOf (Ty.mutBorrow (b : Option LftVar) τ_f' τ_p') <
              sizeOf (Ty.resBorrow (a : Option LftVar) τ_p' (b : Option LftVar) τ_f') := by
            cases a with | none | some => simp; omega
          refine (SubtypeTF.killStep_or_live_mem_m371A hD hw _ hs (by
            simp only [Ty.KSDead] at hb ⊢
            exact hb)).imp_right ?_
          rintro ⟨b', hnd, hge, hm⟩
          refine ⟨b', hnd, hge, fun z hz => ?_⟩
          have h := hm z hz
          simp only [Ty.lifetimes, Finset.mem_union] at h ⊢
          rcases h with (h | h) | h
          · exact .inl (.inr h)
          · exact .inr h
          · exact .inl (.inl (.inr h))
      | _ => simp_all
termination_by σ => sizeOf σ
decreasing_by all_goals (subst_vars; simp_wf; first | omega | (have := ty_sizeOf_pos_m371A τ_c'; omega) | (simp only [sizeOf] at hlt ⊢; omega) | (simp at hlt ⊢; omega))

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **`BCValueEndableSource.killStep_or_live` with a valid witness**: the live lifetime `b ≤ α`
    left by the source is live in the source's validity context. -/
theorem BCValueEndableSource.killStep_or_live_valid_m371A {Δ : TyVarCtx} {Γ Γv : BC.LftCtx}
    {Alpha : Finset Lifetime} {α : Option Lifetime} {P C : BC.Ty} (hD : D.WellFormed)
    (hw : (BC.Ty.mutBorrow α P C).WellFormed D Δ.toBC)
    (hτl : (BC.Ty.mutBorrow α P C).Closed)
    (hsource : BCValueEndableSource D Δ Γ Γv Alpha (.mutBorrow α P C)) :
    BC.Subtype D Δ.toBC ((Γ.kill Alpha).killOpt α) ∅ C P ∨
      ∃ b : Option Lifetime, ¬ BC.LftDead (Γ.kill Alpha) b ∧ BC.LftGe (Γ.kill Alpha) α b ∧
        ∀ z, b = some z → BC.LftLive Γv z := by
  rcases hsource with ⟨Α, target, hs, he, hl⟩ | ⟨Α, inside, hf⟩ | ⟨Α, target, hs, hinst⟩
  · have htc := (hs.closed_iff hD).mp hτl
    refine (BC.SubtypeTF.killStep_or_live_mem_m371A hD hw target
      (hs.toTransFreeRec hD hw hτl htc)
      (BCValueDeadBorrow.toKSDead
        (endable_live_deadBorrow hD ((BC.Subtype.wellFormedL_iff hD hs).mp hw.toL) htc he
          hl))).imp_right ?_
    rintro ⟨b, hnd, hge, hm⟩
    exact ⟨b, hnd, hge, fun z hz =>
      BC.Ty.allValidLifetimes_iff_lifetimes.mp hl z (hm z hz)⟩
  · exact .inl (BC.Forgettable.mutBorrow_inv hD hw hf).1
  · obtain ⟨T_b, Γd, hsh, αs, τs, Α_d, inside, f, hargs, hforget, hwff, hvalf, hnef, rfl⟩ :=
      hinst
    have htc := (hs.closed_iff hD).mp hτl
    have hvt : (f.substDecl T_b (αs.map BC.LftVar.ofOpt) τs).ValidLifetimes Γv :=
      BC.Ty.substDecl_allValid f hargs.2.2.2.2.1 hargs.2.2.2.2.2.1
    refine (BC.SubtypeTF.killStep_or_live_mem_m371A hD hw _ (hs.toTransFreeRec hD hw hτl htc)
      (BCValueDeadBorrow.toKSDead
        (instForgettable_deadBorrow hD hsh.nodup hsh.liveSub hargs hforget hwff hvalf
          hnef))).imp_right ?_
    rintro ⟨b, hnd, hge, hm⟩
    exact ⟨b, hnd, hge, fun z hz =>
      BC.Ty.allValidLifetimes_iff_lifetimes.mp hvt z (hm z hz)⟩

/-! ### The scoped evidence and its descent -/

/-- A context whose live lifetimes are those of `Γ` and of `s`: the validity context grown by the
    existentials of a fold. -/
def BC.LftCtx.addLive_m371A (Γ : BC.LftCtx) (s : List Lifetime) : BC.LftCtx where
  live := Γ.live ∪ s.toFinset
  frozen := ∅
  constraints := ∅
  frozenLive := Finset.empty_subset _
  liveValid := fun _ h => absurd h (Finset.notMem_empty _)

theorem BC.LftCtx.addLive_left_m371A {Γ : BC.LftCtx} {s : List Lifetime} :
    ∀ α, BC.LftLive Γ α → BC.LftLive (BC.LftCtx.addLive_m371A Γ s) α :=
  fun _ h => Finset.mem_union_left _ h

theorem BC.LftCtx.addLive_right_m371A {Γ : BC.LftCtx} {s : List Lifetime} :
    ∀ α ∈ s, BC.LftLive (BC.LftCtx.addLive_m371A Γ s) α :=
  fun _ h => Finset.mem_union_right _ (List.mem_toFinset.mpr h)

/-- **The scoped evidence** of a value read during lifetime ending: forgettability in a context
    below `kill(Γ, Α)`, an endable source of its BC view valid in `Γe`, or the frozen mode of a
    variable payload (`Value.ReadMode`'s M0). `Value.EndableEvidence` without its `endable` form,
    whose conversion to a source is the only reader of `AllValidLifetimes`. -/
def Value.EvS_m371A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γe : BC.LftCtx)
    (Alpha : Finset Lifetime) (v : Value) : Prop :=
  (∃ (Αf : BC.LftSet) (inside : Bool) (Γf : BC.LftCtx),
    BC.Ctx.Le Γf (Γ.kill Alpha) ∧ Forgettable D Δ Γf Αf inside v) ∨
    BCValueEndableSource D Δ Γ Γe Alpha v.toBC ∨
    ∃ (Γw : BC.LftCtx) (Α : BC.LftSet),
      Γw.frozen ⊆ (Γ.kill Alpha).frozen ∧ v.WellFormed D Δ Γw Α true ∧ v.Frozen Γw

/-- The scoped evidence at a node of `Ω` at path `π`: in a validity context whose lifetimes beyond
    `Γe` are hidden by a folded value at a strict prefix of `π`. -/
def Value.ScopedEvAt_m371A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γe : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) (π : Path) (t : Value) : Prop :=
  ∃ Γe' : BC.LftCtx, (∀ z, BC.LftLive Γe' z → BC.LftLive Γe z ∨ Ω.InsideFoldedHiding π z) ∧
    t.EvS_m371A D Δ Γ Γe' Alpha

theorem Value.ScopedEvAt_m371A.refl {Δ : TyVarCtx} {Γ Γe : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {π : Path} {t : Value} (h : t.EvS_m371A D Δ Γ Γe Alpha) :
    t.ScopedEvAt_m371A D Δ Γ Γe Alpha Ω π :=
  ⟨Γe, fun _ hz => .inl hz, h⟩

/-- The path of a descent one projection down. -/
theorem Value.ScopedEvAt_m371A.cast {Δ : TyVarCtx} {Γ Γe : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {pos : Nat} {Q Pi : PathElems} {e : PathElem} {t : Value}
    (h : t.ScopedEvAt_m371A D Δ Γ Γe Alpha Ω ⟨pos, (Q ++ [e]) ++ Pi⟩) :
    t.ScopedEvAt_m371A D Δ Γ Γe Alpha Ω ⟨pos, Q ++ e :: Pi⟩ := by
  simpa only [List.append_assoc, List.singleton_append] using h

/-- A descent into a fold at `⟨pos, Q⟩` hiding `ηs`: the validity context grown by `ηs` is scoped
    by the fold. -/
theorem Value.ScopedEvAt_m371A.of_fold {Δ : TyVarCtx} {Γ Γe : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {pos : Nat} {Q Pi : PathElems} {i : Nat} {t : Value}
    {T : String} {n : Nat} {αs : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hf : EnvRead Ω ⟨pos, Q⟩ (.adt T n false αs τs vs ηs ζ φ))
    (h : t.ScopedEvAt_m371A D Δ Γ (BC.LftCtx.addLive_m371A Γe ηs) Alpha Ω
      ⟨pos, Q ++ .field i :: Pi⟩) :
    t.ScopedEvAt_m371A D Δ Γ Γe Alpha Ω ⟨pos, Q ++ .field i :: Pi⟩ := by
  obtain ⟨Γe', hsc, hev⟩ := h
  refine ⟨Γe', fun z hz => ?_, hev⟩
  rcases hsc z hz with h1 | h1
  · rcases Finset.mem_union.mp h1 with h2 | h2
    · exact .inl h2
    · exact .inr ⟨⟨pos, Q⟩, .field i, Pi, T, n, αs, τs, vs, ηs, ζ, φ, rfl, rfl, hf,
        List.mem_toFinset.mp h2⟩
  · exact .inr h1

/-- The frozen mode descends along a read. -/
theorem Value.EvS_m371A.frozen_read {Δ : TyVarCtx} {Γ Γe : BC.LftCtx} {Alpha : Finset Lifetime}
    (hD : D.WellFormed) {c t : Value} {R : PathElems}
    (h : ∃ (Γw : BC.LftCtx) (Α : BC.LftSet),
      Γw.frozen ⊆ (Γ.kill Alpha).frozen ∧ c.WellFormed D Δ Γw Α true ∧ c.Frozen Γw)
    (hr : Read c R t) : t.EvS_m371A D Δ Γ Γe Alpha := by
  obtain ⟨Γw, Α, hfr, hwf, hfz⟩ := h
  exact .inr (.inr ⟨Γw, _, hfr, hwf.read_at hr hD, hfz.read hr⟩)

/-- A stored typing below an endable source is a source. -/
theorem Value.EvS_m371A.of_hasType {Δ : TyVarCtx} {Γ Γe : BC.LftCtx} {Alpha : Finset Lifetime}
    {Α : BC.LftSet} {v : Value} {τ_p τ_f : BC.Ty}
    (htype : HasType D Δ (Γ.kill Alpha) Α v τ_p)
    (hfuture : BC.Subtype D Δ.toBC (Γ.kill Alpha) Α τ_p τ_f)
    (hsource : BCValueEndableSource D Δ Γ Γe Alpha τ_f) :
    v.EvS_m371A D Δ Γ Γe Alpha :=
  .inr (.inl (BCValueEndableSource_mono (BC.Subtype.trans htype hfuture) hsource))

/-- `Value.EndableEvidence.adt_field` for the scoped evidence (a fold without existentials nor
    anchor, or a constructor application). -/
theorem Value.EvS_m371A.adt_field {Δ : TyVarCtx}
    {Γ Γe Γw : BC.LftCtx} {Alpha : Finset Lifetime}
    {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {i : Nat} {Α : BC.LftSet}
    (hD : D.WellFormed) (hle : BC.Ctx.Le Γw (Γ.kill Alpha))
    (hwf : (Value.adt T n cons αs τs vs ηs ζ φ).WellFormed D Δ Γw Α true)
    (he : (∃ (Αf : BC.LftSet) (inside : Bool) (Γf : BC.LftCtx),
        BC.Ctx.Le Γf (Γ.kill Alpha) ∧ Forgettable D Δ Γf Αf inside (.adt T n cons αs τs vs ηs ζ φ)) ∨
      BCValueEndableSource D Δ Γ Γe Alpha (Value.adt T n cons αs τs vs ηs ζ φ).toBC)
    (hsimple : ηs = [] ∧ ζ = none) (hi : i < vs.length) :
    vs[i].EvS_m371A D Δ Γ Γe Alpha := by
  rcases he with ⟨Αf, inside, Γf, hle', hf⟩ | hs
  · exact .inl ⟨_, _, _, hle', Forgettable.adt_get hf hsimple i hi⟩
  cases cons with
  | true =>
      simp only [Value.toBC] at hs
      have hc := BCValueEndableSource_childSources hD
        (by simpa only [Value.toBC] using hwf.toBC)
        (by simpa only [Value.toBC, BC.Ty.Closed] using (hwf.weak hD).toBC_closed) hs
      simp only [BCValueChildSources] at hc
      have hci := hc i (by simpa using hi)
      simp only [List.getElem_map] at hci
      exact .inr (.inl hci)
  | false =>
      cases αs with
      | none =>
          exfalso
          obtain ⟨T_d, hd, hshape, -⟩ := id hwf
          simp at hshape
      | some lfts =>
          obtain ⟨lfts, θ₀⟩ := lfts
          simp only [Value.toBC] at hs
          have hτlc : BC.Tys.ClosedIn [] τs := by
            obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hwfa⟩ := id hwf
            exact BC.Tys.LC_iff.mpr fun τ hτ => (hwfa τ hτ).closed
          exact .inr (.inl (BCValueEndableSource_foldedAdt_field hD hle hwf rfl hsimple hi hs hτlc))

/-- `Value.EndableEvidence.adt_field_selfref` for the scoped evidence, at a validity context that
    makes the existentials live (P9″ through `EXLive`): a field of a fold with a dead anchor. -/
theorem Value.EvS_m371A.adt_field_selfref {Δ : TyVarCtx}
    {Γ Γe Γw : BC.LftCtx} {Alpha : Finset Lifetime}
    {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {i : Nat} {Α : BC.LftSet}
    (hD : D.WellFormed) (hle : BC.Ctx.Le Γw (Γ.kill Alpha))
    (hwf : (Value.adt T n cons αs τs vs ηs ζ φ).WellFormed D Δ Γw Α true)
    (he : (∃ (Αf : BC.LftSet) (inside : Bool) (Γf : BC.LftCtx),
        BC.Ctx.Le Γf (Γ.kill Alpha) ∧ Forgettable D Δ Γf Αf inside (.adt T n cons αs τs vs ηs ζ φ)) ∨
      BCValueEndableSource D Δ Γ Γe Alpha (Value.adt T n cons αs τs vs ηs ζ φ).toBC)
    (hfold : ¬ (ηs = [] ∧ ζ = none))
    (hζ : BC.LftDead (Γ.kill Alpha) ζ)
    (hη : ∀ η ∈ ηs, ¬ BC.LftDead (Γ.kill Alpha) (some η))
    (hηv : ∀ η ∈ ηs, BC.LftLive Γe η)
    (hi : i < vs.length) :
    vs[i].EvS_m371A D Δ Γ Γe Alpha := by
  cases cons with
  | true =>
      exfalso
      obtain ⟨T_d, -, -, -, -, -, hc, -⟩ := hwf
      obtain ⟨h1, h2, -⟩ := hc rfl
      exact hfold ⟨h1, h2⟩
  | false =>
      cases αs with
      | none =>
          exfalso
          obtain ⟨T_d, -, hshape, -⟩ := id hwf
          simp at hshape
      | some lfts =>
          obtain ⟨lfts, θ₀⟩ := lfts
          rcases he with ⟨Αf, inside, Γf, hle', hf⟩ | hsrc
          · cases hf with
            | adt hv _ _ _ _ _ _ hΓh hfields =>
                cases hv
                subst hΓh
                exact .inl ⟨_, _, _, BC.Ctx.Le.extend_anchor_le hle'
                  (fun _ _ hz _ => .deadLe (hz ▸ hζ)), hfields i hi⟩
            | _ => simp_all
          simp only [Value.toBC] at hsrc
          have hwBC := (hwf.toBC).toWF (hwf.weak hD).toBC_closed
          obtain ⟨T_d, hd, -, -, -, -, -, hex, hlenf, -, hhas, -, -⟩ := id hwf
          simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
            at hlenf hhas
          have hiField : i < (T_d.fieldTypesExists n lfts τs (ηs.map some)).length := by
            rw [← hlenf]; exact hi
          have htype := hhas trivial i hi hiField
          simp only [Value.toBC] at hwBC
          rw [coeLft_eq_map] at hwBC hsrc
          refine .inr (.inl (BCValueEndableSource_mono
            (htype.mono ((hle.kill ζ).trans (BC.Ctx.Le.kill_dead hζ))) ?_))
          exact EXLive hD hd hwBC hsrc (hex rfl).1 hη hηv hiField

/-- **The scoped evidence is carried down a read** (W, the scoped twin of
    `Value.EndableEvidence.readOf`): from a value of `Ω` at `⟨pos, Q⟩` with scoped evidence in
    `Γe`, the value read at `Q ++ P` has scoped evidence in a context whose lifetimes beyond `Γe`
    are existentials of folds at strict prefixes of `Q ++ P` (grown at each descent into a fold
    with a dead anchor, `Value.EvS_m371A.adt_field_selfref`). -/
theorem Value.EvS_m371A.readOf {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    (hwfK : Env.WellFormed D Δ (Γ.kill Alpha) Ω true)
    {Γw : BC.LftCtx} (hle : BC.Ctx.Le Γw (Γ.kill Alpha))
    (hfr : Γw.frozen ⊆ (Γ.kill Alpha).frozen)
    (hcl : BC.Ctx.Le (Env.hctx (Γ.kill Alpha) Ω) (Γ.kill Alpha))
    (hmode : ∀ π c, EnvRead Ω π c → c.ReadMode D Δ (Γ.kill Alpha))
    (hhid : ∀ η ∈ Ω.hidden, ¬ BC.LftDead (Γ.kill Alpha) (some η))
    {source target : Value} {pos : Nat} {Q : PathElems} {Α : BC.LftSet} {Γe : BC.LftCtx}
    (henv : EnvRead Ω ⟨pos, Q⟩ source)
    (hwf : source.WellFormed D Δ Γw Α true)
    (hevidence : source.EvS_m371A D Δ Γ Γe Alpha)
    {P : PathElems} (hread : Read source P target) :
    target.ScopedEvAt_m371A D Δ Γ Γe Alpha Ω ⟨pos, Q ++ P⟩ := by
  have hDw := hwfK.declsWf
  induction hread generalizing Q Α Γe with
  | @ifThenElse source current target s b τ_i_0 τ P R hv hP hi ih =>
      subst hv; subst hP
      have henv' := henv.append (.ifThenElse rfl rfl (.base rfl rfl))
      refine (ih henv' hwf.1 ?_).cast
      rcases hevidence with ⟨Αf, inside, Γf, hle', hf⟩ | hsource | hfz
      · cases hf with
        | ifThenElse htarget hc _ =>
            injection htarget
            subst_vars
            exact .inl ⟨_, _, _, hle', hc⟩
        | _ => simp only [reduceCtorEq] at *
      · have hchildren := BCValueEndableSource_childSources
          hDw hwf.toBC (by simpa only [Value.toBC, BC.Ty.Closed] using
              (hwf.weak hDw).toBC_closed) hsource
        refine .inr (.inl ?_)
        cases b with
        | false =>
            simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BCValueChildSources] at hchildren
            exact hchildren.2
        | true =>
            simp only [Value.toBC, ↓reduceIte, BCValueChildSources] at hchildren
            exact hchildren.1
      · exact Value.EvS_m371A.frozen_read hDw hfz (.ifThenElse rfl rfl (.base rfl rfl))
  | @resLoan source result current res vis ℓ a₀ b₀ α β p f ts P R hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.resLoan rfl rfl (.base rfl rfl))
      refine (ih henv' hwf.2.2.2.1 ?_).cast
      cases res with
      | false => exact .inl ⟨_, _, _, hle, (hwf.2.2.2.2.2.2.2.1 rfl).2.2⟩
      | true =>
          rcases hevidence with ⟨Αf, inside, Γf, hle', hf⟩ | hs | hfz
          · cases hf with
            | resLoan htarget _ hfc _ =>
                injection htarget
                subst_vars
                exact .inl ⟨_, _, _, hle', hfc⟩
            | _ => simp only [reduceCtorEq] at *
          · have hc := BCValueEndableSource_childSources hDw hwf.toBC (by simpa
              only [Value.toBC, BC.Ty.Closed] using (hwf.weak hDw).toBC_closed) hs
            simp only [Value.toBC, BCValueChildSources] at hc
            exact .inr (.inl hc.1)
          · exact Value.EvS_m371A.frozen_read hDw hfz (.resLoan rfl rfl (.base rfl rfl))
  | cyclicResLoan hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.cyclicResLoan rfl rfl (.base rfl rfl))
      exact (ih henv' hwf.2.2.2.1
        (.inl ⟨_, _, _, hcl, hwfK.crlCurrentForgettable_hctx henv⟩)).cast
  | @activatedResLoan source result current α β p c f P R hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.activatedResLoan rfl rfl (.base rfl rfl))
      refine (ih henv' hwf.2.2.1 ?_).cast
      rcases hevidence with ⟨Αf, inside, Γf, hle', hf⟩ | hs | hfz
      · cases hf with
        | activatedResLoan htarget _ hfl =>
            injection htarget
            subst_vars
            exact .inl ⟨_, _, _, hle', hfl⟩
        | _ => simp only [reduceCtorEq] at *
      · have hm := BC.Ty.WellFormed.resLoan_iff.mp hwf.2.1
        have hbc : BC.Subtype D Δ.toBC (Γ.kill Alpha) Α
            (.mutLoan β f) (.resLoan α p c β f) :=
          .resLoanDeadRight rfl rfl (by decide) (hle.lftDead hwf.1) hm.1 (hm.1.symm.trans hm.2.1)
        exact Value.EvS_m371A.of_hasType (hwf.2.2.2.mono hle) hbc
          (by simpa only [Value.toBC] using hs)
      · exact Value.EvS_m371A.frozen_read hDw hfz (.activatedResLoan rfl rfl (.base rfl rfl))
  | @activatedResBorrow source result current α β p f P R hv hP hi ih =>
      subst_vars
      have henv' := henv.append (.activatedResBorrow rfl rfl (.base rfl rfl))
      refine (ih henv' hwf.2.1 ?_).cast
      rcases hevidence with ⟨Αf, inside, Γf, hle', hf⟩ | hs | hfz
      · cases hf with
        | activatedResBorrow htarget _ hfb =>
            injection htarget
            subst_vars
            exact .inl ⟨_, _, _, hle', hfb⟩
        | _ => simp only [reduceCtorEq] at *
      · have hbc : BC.Subtype D Δ.toBC (Γ.kill Alpha) Α
            (.mutBorrow β f p) (.resBorrow α p β f) :=
          .trans (.resBorrowRight (α := none) rfl rfl)
            (.resBorrow rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl) (.reflOld rfl)
              (.reflOld rfl))
        exact Value.EvS_m371A.of_hasType (hwf.2.2.mono hle) hbc
          (by simpa only [Value.toBC] using hs)
      · exact Value.EvS_m371A.frozen_read hDw hfz (.activatedResBorrow rfl rfl (.base rfl rfl))
  | base hP htarget =>
      subst_vars
      exact .refl (by simpa using hevidence)
  | var hvalue hP hinner ih =>
      subst_vars
      obtain ⟨_, _, hwfInner, _, hfrozen, _⟩ := hwf
      have henv' := henv.append (Read.var rfl rfl (Read.base rfl rfl))
      exact (ih henv' hwfInner (.inr (.inr ⟨Γw, _, hfr, hwfInner, hfrozen⟩))).cast
  | derefBox hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append (Read.derefBox rfl rfl (Read.base rfl rfl))
      refine (ih henv' hwf ?_).cast
      rcases hevidence with ⟨Αf, inside, Γf, hle', hforget⟩ | hsource | hfz
      · cases hforget with
        | box htarget hforgetInner =>
            injection htarget
            subst_vars
            exact .inl ⟨_, _, _, hle', hforgetInner⟩
        | _ => simp only [reduceCtorEq] at *
      · exact .inr (.inl (by
          simpa [Value.toBC, BCValueChildSources] using
            BCValueEndableSource_childSources hDw
               (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
                   BC.Ty.Closed] using (hwf.weak hDw).toBC_closed)
                   hsource))
      · exact Value.EvS_m371A.frozen_read hDw hfz (Read.derefBox rfl rfl (Read.base rfl rfl))
  | @derefMutBorrow v target k α₀ α τ_p_0 τ_p current projs Pi hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
      refine (ih henv' hwf.2.2.2.1 ?_).cast
      rcases hevidence with ⟨Αf, inside, Γf, hle', hforget⟩ | hsource | hfz
      · cases hforget with
        | mutBorrow htarget hsub hforgetInner =>
            injection htarget
            subst_vars
            exact .inl ⟨_, _, _, hle', hforgetInner⟩
        | _ => simp only [reduceCtorEq] at *
      · have hwhole : BCValueEndableSource D Δ Γ Γe Alpha (.mutBorrow α τ_p current.toBC) := by
          simpa [Value.toBC] using hsource
        exact .inr (.inl (BCValueEndableSource_mutBorrow_current hDw
          (by simpa only [Value.toBC] using hwf.toBC)
          (by simpa only [Value.toBC, BC.Ty.Closed] using (hwf.weak hDw).toBC_closed) hwhole))
      · exact Value.EvS_m371A.frozen_read hDw hfz
          (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))
  | @cyclicMutBorrow v target v_c k Α_c β σ_p_0 σ_p σ_c_0 σ_c projs Pi hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))
      refine (ih henv' hwf.2.2.2.1 ?_).cast
      rcases hevidence with ⟨Αf, inside, Γf, hle', hforget⟩ | hsource | hfz
      · exact .inl ⟨_, _, _, hle', Forgettable.cyclicMutBorrow_content hforget⟩
      · exact Value.EvS_m371A.of_hasType (hwf.2.2.1.mono hle) (BC.SubtypeM.reflOld rfl)
          (BCValueEndableSource_mutBorrow_current hDw
            (by simpa only [Value.toBC] using hwf.toBC)
            (by simpa only [Value.toBC, BC.Ty.Closed] using (hwf.weak hDw).toBC_closed)
            (by simpa [Value.toBC] using hsource))
      · exact Value.EvS_m371A.frozen_read hDw hfz
          (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))
  | pinnedMutBorrow hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append (Read.pinnedMutBorrow rfl rfl (Read.base rfl rfl))
      refine (ih henv' hwf.2.2.2.1 ?_).cast
      rcases hevidence with ⟨Αf, inside, Γf, hle', hforget⟩ | hsource | hfz
      · exact .inl ⟨_, _, _, hle', Forgettable.pinnedMutBorrow_content hforget⟩
      · exact Value.EvS_m371A.of_hasType (hwf.2.2.1.mono hle) (BC.SubtypeM.reflOld rfl)
          (BCValueEndableSource_mutBorrow_current hDw
            (by simpa [Value.toBC] using hwf.toBC)
            (by simpa [Value.toBC, BC.Ty.Closed] using (hwf.weak hDw).toBC_closed)
            (by simpa [Value.toBC] using hsource))
      · exact Value.EvS_m371A.frozen_read hDw hfz
          (Read.pinnedMutBorrow rfl rfl (Read.base rfl rfl))
  | virtualMutLoan hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))
      exact (ih henv' hwf.1 (.inl ⟨_, _, _, hle, hwf.2.2.2.2.1⟩)).cast
  | fakeMutLoan hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append (Read.fakeMutLoan rfl rfl (Read.base rfl rfl))
      refine (ih henv' hwf ?_).cast
      rcases hevidence with ⟨Αf, inside, Γf, hle', hforget⟩ | hsource | hfz
      · cases hforget with
        | fakeMutLoan htarget hallow hforgetInner =>
            injection htarget
            subst_vars
            exact .inl ⟨_, _, _, hle', hforgetInner⟩
        | _ => simp only [reduceCtorEq] at *
      · exact .inr (.inl (by
          simpa [Value.toBC, BCValueChildSources] using
            BCValueEndableSource_childSources hDw
               (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
                   BC.Ty.Closed] using (hwf.weak hDw).toBC_closed)
                   hsource))
      · exact Value.EvS_m371A.frozen_read hDw hfz (Read.fakeMutLoan rfl rfl (Read.base rfl rfl))
  | bot hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append (Read.bot rfl rfl (Read.base rfl rfl))
      exact (ih henv' hwf.2.2.1 (.inl ⟨_, _, _, hle, hwf.1⟩)).cast
  | deadMutBorrow hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append (Read.deadMutBorrow rfl rfl (Read.base rfl rfl))
      have hw := hwf.2.2.2.2.2.2.2
      exact (ih henv' hw.2.2 (.inl ⟨_, _, _, hle, hw.1⟩)).cast
  | deadShrBorrow hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append (Read.deadShrBorrow rfl rfl (Read.base rfl rfl))
      have hw := hwf.2.2.2.2
      exact (ih henv' hw.2.2 (.inl ⟨_, _, _, hle, hw.1⟩)).cast
  | @shrLoan _ _ _ vis _ _ _ _ hvalue hP hinner ih =>
      subst_vars
      have henv' := henv.append (Read.shrLoan rfl rfl (Read.base rfl rfl))
      refine (ih henv' hwf.2 ?_).cast
      rcases hevidence with ⟨Αf, inside, Γf, hle', hforget⟩ | hsource | hfz
      · cases hforget with
        | shrLoan htarget hallow hforgetInner =>
            injection htarget
            subst_vars
            exact .inl ⟨_, _, _, hle', hforgetInner⟩
        | _ => simp only [reduceCtorEq] at *
      · refine .inr (.inl ?_)
        cases vis with
        | true =>
            simpa [Value.toBC, BCValueChildSources] using
              BCValueEndableSource_childSources hDw
                (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
                    BC.Ty.Closed] using (hwf.weak hDw).toBC_closed)
                    hsource
        | false =>
            simpa only [Value.toBC] using hsource
      · exact Value.EvS_m371A.frozen_read hDw hfz (Read.shrLoan rfl rfl (Read.base rfl rfl))
  | @fieldTuple _ _ component values index _ R hvalue hlookup hP hinner ih =>
      subst hvalue
      have henv' := henv.append (Read.fieldTuple rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hwfComponent := Values.WellFormed.get hwf index hi
      rw [hget] at hwfComponent
      subst hP
      refine (ih henv' hwfComponent ?_).cast
      rcases hevidence with ⟨Αf, inside, Γf, hle', hforget⟩ | hsource | hfz
      · have hforgetComponent := hforget.tuple_get index hi
        rw [hget] at hforgetComponent
        exact .inl ⟨_, _, _, hle', hforgetComponent⟩
      · have hs :=
          BCValueEndableSource_childSources hDw
             (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
                 BC.Ty.Closed] using (hwf.weak hDw).toBC_closed)
                 hsource
        simp only [Value.toBC, BCValueChildSources] at hs
        have hcomponentSource := hs index (by simpa using hi)
        exact .inr (.inl (by simpa only [List.getElem_map, hget] using hcomponentSource))
      · exact Value.EvS_m371A.frozen_read hDw hfz
          (Read.fieldTuple rfl hlookup rfl (Read.base rfl rfl))
  | @fieldAdt _ _ component T n consFlag αs τs values ηs ζ φ index _ R
      hvalue hlookup hP hinner ih =>
      subst hvalue
      have henv' := henv.append (Read.fieldAdt rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hwfComponent := Values.WellFormed.get hwf.adt_values index hi
      rw [hget] at hwfComponent
      subst hP
      have hstep : Read (.adt T n consFlag αs τs values ηs ζ φ) [.field index] values[index] :=
        Read.fieldAdt rfl (List.getElem?_eq_getElem hi) rfl (Read.base rfl rfl)
      rcases or_assoc.mpr hevidence with hev2 | hfz
      · by_cases hsimple : ηs = [] ∧ ζ = none
        · refine (ih henv' hwfComponent ?_).cast
          rw [← hget]
          exact Value.EvS_m371A.adt_field hDw hle hwf hev2 hsimple hi
        have hηΩ : ∀ η ∈ ηs, η ∈ Ω.hidden := fun η hη =>
          henv.hidden_subset η (by simp only [Value.hidden]; exact List.mem_append_left _ hη)
        rcases hmode _ _ henv with hAD | ⟨Αf, inside, Γf, hle', hf⟩ | ⟨Γw', Α', hfr', hwf', hfz'⟩
        · -- M1: the anchor is dead; the field's source is valid with the fold's existentials
          have hcf : consFlag = false := by
            cases consFlag with
            | false => rfl
            | true =>
                exfalso
                obtain ⟨T_d, -, -, -, -, -, hc, -⟩ := hwf
                obtain ⟨h1, h2, -⟩ := hc rfl
                exact hsimple ⟨h1, h2⟩
          subst hcf
          refine Value.ScopedEvAt_m371A.of_fold henv
            (ih (Γe := BC.LftCtx.addLive_m371A Γe ηs) henv' hwfComponent ?_).cast
          rw [← hget]
          exact Value.EvS_m371A.adt_field_selfref hDw hle hwf
            (hev2.imp_right (BCValueEndableSource.mono_valid BC.LftCtx.addLive_left_m371A))
            hsimple hAD.1 (fun η hη => hhid η (hηΩ η hη)) BC.LftCtx.addLive_right_m371A hi
        · -- M2: the fold is forgettable
          refine (ih henv' hwfComponent ?_).cast
          rw [← hget]
          have hpairs : ∀ z η, ζ = some z → η ∈ ηs →
              BC.LftLe (Γ.kill Alpha) (some z) (some η) := by
            by_cases hd : BC.LftDead (Γ.kill Alpha) ζ
            · exact fun _ _ hz _ => .deadLe (hz ▸ hd)
            · exact henv.anchor_lftLe hcl hd
          cases hf with
          | adt hv _ _ _ _ _ _ hΓh hfields =>
              cases hv
              subst hΓh
              exact .inl ⟨_, _, _, BC.Ctx.Le.extend_anchor_le hle' hpairs, hfields index hi⟩
          | _ => simp_all
        · -- M0: below a variable payload, the field is frozen
          refine (ih henv' hwfComponent ?_).cast
          rw [← hget]
          exact .inr (.inr ⟨Γw', _, hfr', hwf'.read_at hstep hDw, hfz'.read hstep⟩)
      · refine (ih henv' hwfComponent ?_).cast
        rw [← hget]
        exact Value.EvS_m371A.frozen_read hDw hfz hstep
  | @fieldVariants _ _ component T n τs values V index _ R hvalue hlookup hP hinner ih =>
      subst hvalue
      have henv' := henv.append (Read.fieldVariants rfl hlookup rfl (Read.base rfl rfl))
      obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hlookup
      have hwfComponent := Values.WellFormed.get hwf.2.2 index hi
      rw [hget] at hwfComponent
      subst hP
      refine (ih henv' hwfComponent ?_).cast
      rcases hevidence with ⟨Αf, inside, Γf, hle', hforget⟩ | hsource | hfz
      · have hforgetComponent := hforget.variants_get index hi
        rw [hget] at hforgetComponent
        exact .inl ⟨_, _, _, hle', hforgetComponent⟩
      · have hn : n < V.length := hwf.variants_lt_length_ksb
        have hs := BCValueEndableSource_childSources hDw
          (by simpa only [Value.toBC] using hwf.toBC) (by simpa only [Value.toBC,
              BC.Ty.Closed] using (hwf.weak hDw).toBC_closed) hsource
        simp only [Value.toBC, BCValueChildSources] at hs
        have hc := hs n _ (BC.Variants.lookup_set_self (by simpa using hn)) index
          (by simpa using hi)
        exact .inr (.inl (by simpa only [List.getElem_map, hget] using hc))
      · exact Value.EvS_m371A.frozen_read hDw hfz
          (Read.fieldVariants rfl hlookup rfl (Read.base rfl rfl))

/-- **W: the scoped witness of the root evidence** (`Env.killStep_of_rootEvidence` with a scoped
    source): at a state `u` of the phase context `Ξ = kill(Γ, Α)`, a mutable borrow below a root
    whose BC view has an endable source valid in `Γs`, with a non-frozen initial lifetime, has its
    kill-step at its view, or a live witness `b' ≤ α` which is live in `Γs` or hidden by a fold on
    the borrow's own path. -/
theorem Env.killStep_of_rootEvidenceScoped_m371A {Δ : TyVarCtx} {Γ Γs Ξ : BC.LftCtx}
    {Alpha : Finset Lifetime} {u : Env}
    (hK : Γ.kill Alpha = Ξ) (hwfK : Env.WellFormed D Δ Ξ u true) (hcl : Env.hctx Ξ u = Ξ)
    (hAD : ∀ p ∈ u.bindings, p.2.AnchorsDead Ξ)
    {pos : Nat} {b : BC.Binder} {root : Value} (hget : u.bindings[pos]? = some (b, root))
    (hsrc : BCValueEndableSource D Δ Γ Γs Alpha root.toBC)
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hnf : α₀ ∉ Ξ.frozen ∨ ∃ a, α = some a ∧ a ∉ Ξ.frozen) :
    HasType D Δ (Ξ.killOpt α) ∅ w τ_p ∨
      ∃ b' : Option Lifetime, ¬ BC.LftDead Ξ b' ∧ BC.LftGe Ξ α b' ∧
        ∀ z, b' = some z → BC.LftLive Γs z ∨ u.InsideFoldedHiding ⟨pos, P⟩ z := by
  subst hK
  have hD := hwfK.declsWf
  have hmem : (b, root) ∈ u.bindings := List.mem_of_getElem? hget
  have hwfb : ∀ p ∈ u.bindings, p.2.WellFormed D Δ (Γ.kill Alpha) ∅ true := by
    have h := hwfK.bindingsWf
    rwa [hcl] at h
  have hlook : u.lookup pos = some root := by simp [Env.lookup, hget]
  have hrootRead : EnvRead u ⟨pos, []⟩ root := .base hlook (.base rfl rfl)
  have henvT : EnvRead u ⟨pos, P⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .base hlook hr
  have hw := Env.wellFormed_read_at hwfb henvT hD
  have hclK : BC.Ctx.Le (Env.hctx (Γ.kill Alpha) u) (Γ.kill Alpha) := by
    rw [hcl]; exact BC.Ctx.Le.refl _
  have hmode := Env.readMode hwfK hclK (by rw [hcl]) (fun b v hm => hAD (b, v) hm)
  obtain ⟨Γe', hsc, hev⟩ := Value.EvS_m371A.readOf hwfK (BC.Ctx.Le.refl _) (subset_refl _) hclK
    hmode (fun η hη => hcl ▸ Env.hidden_not_dead_hctx η hη) hrootRead (hwfb _ hmem)
    (.inr (.inl hsrc)) hr
  rcases hev with ⟨Αf, inside, Γf, hle', hf⟩ | hs | ⟨Γw, Α, hfr, -, hfz⟩
  · cases hf with
    | mutBorrow htarget hsub _ =>
        injection htarget
        subst_vars
        exact .inl (hsub.mono (hle'.kill _))
    | _ => simp only [reduceCtorEq] at *
  · rcases BCValueEndableSource.killStep_or_live_valid_m371A hD
        (by simpa only [Value.toBC] using (hw.weak hD).toBCWF)
        (by simpa only [Value.toBC] using (hw.weak hD).toBC_closed)
        (by simpa only [Value.toBC] using hs) with hk | ⟨b', hnd, hge, hlv⟩
    · exact .inl hk
    · refine .inr ⟨b', hnd, hge, fun z hz => ?_⟩
      rcases hsc z (hlv z hz) with h | h
      · exact .inl h
      · exact .inr (by simpa using h)
  · rcases hnf with h | ⟨a, rfl, ha⟩
    · exact absurd (hfr hfz.1) h
    · exact absurd (hfr hfz.2.1) ha

/-! ### The hidden-free source of the endable named roots -/

/-- **The endable source of the named roots of `S` at the entry, valid in `Γ`** (`hidden_wf`: the
    BC view of a named binding names no hidden lifetime): `Env.ReorgInvariant.sourceAt_of_endable`
    from the `sim_inv` state, with the hidden-free validity context. -/
theorem Env.SimInvariant.sourceAtScoped_m371A {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live) {S : Set Nat}
    (hSE : S ⊆ Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω) :
    Env.SourceAt D Δ (Env.hctx Γ Ω) Γ (Alpha.filter (· ∉ Ω.hidden)) S Ω := by
  intro pos x v hpos hm
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hup : Env.UpWf Γ Ω := by simpa [Env.consAnonList] using hinv.upWf
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hD := hwf.declsWf
  obtain ⟨x', v', hm', hend⟩ := hSE hpos
  rw [hm] at hm'
  cases hm'
  have hlt := (List.getElem?_eq_some_iff.mp hm).1
  have hget : Ω.bindings[pos]? = some (.named x, v) := by
    rw [← Env.curFrame_bindings_getElem? hlt]
    exact hm
  have hmem : (BC.Binder.named x, v) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hw := hwf.bindingsWf _ hmem
  have hr : EnvRead Ω ⟨pos, []⟩ v := .base (by simp [Env.lookup, hget]) (.base rfl rfl)
  have hKΞ : (Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden)) = Env.hctx (Γ.kill Alpha) Ω :=
    Env.hctx_killSet_filter hhw.not_live hgroup hup hup_live
  have hend' : v.Endable D Δ ((Env.hctx Γ Ω).kill (Alpha.filter (· ∉ Ω.hidden))) := by
    rw [hKΞ]
    exact hend
  have hvH : v.toBC.ValidLifetimes (Env.hctx Γ Ω) :=
    toBC_allLive (hw.weak hD) (hwf.allLive.read_hctx hr) rfl
  refine BCValueEndableSource_of_endable (hend'.toBC hw)
    (BC.Ty.allValidLifetimes_iff_lifetimes.mpr fun a ha => ?_)
  rcases (Env.hctx_live_mem_iff Γ Ω a).mp (BC.Ty.allValidLifetimes_iff_lifetimes.mp hvH a ha)
    with h | h
  · exact h
  · exfalso
    have hin : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr h, ha⟩
    rw [hhw.2.2.1 x v hmem] at hin
    exact Finset.notMem_empty a hin

end BorrowCheck.LLBCA

end
