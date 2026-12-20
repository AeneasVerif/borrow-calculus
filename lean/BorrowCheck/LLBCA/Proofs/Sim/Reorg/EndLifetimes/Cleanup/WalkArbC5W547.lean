module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbC5431
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbStuck434

/-!
# C5-W: AR-RAISE in a fold field with the wrap `W` at the subject (round m547A)

`reports/bc3-wA-m547.md`, item (b) of the row `Env.ProgressOpen.arbCurStep_m323I` (a stale stored
typing naming a hidden lifetime not hidden above the activated reserved borrow). Round m431B's C5
(`Cleanup/WalkArbC5431.lean`) raises the stored current of an activated reserved borrow held in a fold
field to the field type's current and dead-wraps the subject `M` when the lockstep of the content
against the RAISED typing reaches `M` at a `⊥` / Dead-Right leaf (or a congruence refuted by DG-3).
Here the other image at `M`: a non-peelable image that is no mutable-borrow type (RightForget, a
shared Dead-Right) — the RAISED twin of round m434B's `of_wrapTop_m434B` — gives the same RAISE-DR
step with the wrap `W = &∅ mut (⊥τ_p | ⊥τ_p)` at `M` (`Env.arbC5FoldCoreW_m547A`, data
`Env.ArbC5WData_m547A`, step `Env.ArbC5WData_m547A.step`).

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **C5-W: AR-RAISE in a fold field with the wrap `W` at `M`** (round m547A,
    `reports/bc3-wA-m547.md`; `Env.arbC5FoldCore_m431B` with `M`'s image at the RAISED typing a
    non-peelable image that is no mutable-borrow type — RightForget, a shared Dead-Right —, whose
    hidden lifetimes are hidden by the holding fold): `M` is wrapped by `W = &∅ mut (⊥τ_p | ⊥τ_p)`,
    typed against the image by `BC.SubtypeTF.wImage_m434B` (`M`'s view anchored: a region below it is
    dead, or hidden by the holding fold, which makes `M` IFHC), `M` forgettable by the image rule's
    premise (`BC.SubtypeTF.topForg_m434B`). Then a RAISE-DR step exists (`of_arbField_m428B`). -/
theorem Env.arbC5FoldCoreW_m547A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {Tr : Nat → Lifetime → Prop} (hinv : Env.SimInvariantCore D Δ Γ Ω) {pos : Nat} {x : String}
    {root : Value} (hb : Ω.bindings[pos]? = some (.named x, root))
    (hcur : pos < Ω.curFrame.bindings.length) {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {S P₂ : PathElems}
    {a β : Option Lifetime} {τ_p₁ τ_f : BC.Ty} {c : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hS : vs[k].LoanSpineAlong false S)
    (hru : Read vs[k] S (.activatedResBorrow a τ_p₁ β τ_f c))
    (hP₂ : c.LoanSpineAlong false P₂) (hrM : Read c P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω)
    (hch : ¬ Ω.InsideFoldedHidingChain ⟨pos, Q ++ .field k :: (S ++ .loan :: P₂)⟩ α₀)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d) {F : BC.Ty}
    (hF : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F)
    {Α' : BC.LftSet} {u_F : BC.Ty}
    (hLf : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] F S Α' u_F)
    {τ_p' : BC.Ty} (hcur0 : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ τ_p₁ τ_p')
    (hcp' : BC.Compat D τ_p' τ_f) (hwp' : τ_p'.WellFormed D Δ.toBC)
    (hvp' : τ_p'.ValidLifetimes (Env.hctx Γ Ω))
    (hnew : ∀ c', BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
      (Value.activatedResBorrow a τ_p' β τ_f c').toBC u_F)
    {Α'' : BC.LftSet} {u_M : BC.Ty}
    (hLc : Value.LockX_m431B D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] S) c
      (.mutBorrow β τ_f τ_p') P₂ Α'' u_M)
    (hleafM : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α''
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC u_M)
    (hnpM : BC.Ty.NoPeel_m431B D Δ.toBC (Env.hctx Γ Ω) Α''
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC u_M)
    (huM : ¬ ∃ (γ : Option Lifetime) (P C : BC.Ty), u_M = .mutBorrow γ P C)
    (hHid : ∀ g ∈ (BC.Ty.mutBorrow β τ_f τ_p').lifetimes, g ∈ Ω.hidden → g ∈ ηs)
    (hnh : ∀ (P₁ P₂' : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
      (τ_p_0' τ_p'' : BC.Ty) (w' : Value), .field k :: (S ++ .loan :: P₂) = P₁ ++ .deref :: P₂' →
      Read (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) P₁
        (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p'' w') →
      α₀' ∉ Ω.hidden ∧ ∀ a', α' = some a' → a' ∉ Ω.hidden) :
    ∃ Ω', Env.PostWalkStepRD_m385I D Δ Γ Tr Ω Ω' := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hl : Ω.lookup pos = some root := by simp [Env.lookup, hb]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfk := (hwfK.foldedField hk).1
  have hSf := Value.LoanSpineAlong.foldedSpine S hS
  have hwfu := Value.WellFormed.read_at_spine hru hwfk hSf
  have hwfu₀ := hwfu
  obtain ⟨hbw, hwfc, -⟩ := hwfu₀
  obtain ⟨-, -, hwff, -, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hbw
  have hcwf : c.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] S) := by
    simpa only [Value.alphaAt] using hwfc
  have hru' : Read root (Q ++ .field k :: S) (.activatedResBorrow a τ_p₁ β τ_f c) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hru)
  have halu : (Value.activatedResBorrow a τ_p₁ β τ_f c).AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨pos, []⟩) hl (.base rfl rfl))).read hru'
  obtain ⟨-, hβv, -, -, hfv⟩ := halu
  -- the raised stored typing
  have hwT' : (BC.Ty.mutBorrow β τ_f τ_p').WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hcp'.symm, hwff, hwp', hβc⟩
  have hvT' : (BC.Ty.mutBorrow β τ_f τ_p').ValidLifetimes (Env.hctx Γ Ω) :=
    BC.Ty.ValidLifetimes_mutBorrow.mpr
      ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt] using BC.LftValidV_ofOpt.mpr hβv, hfv, hvp'⟩
  have hraise : BC.Subtype D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] S)
      (.resBorrow a τ_p₁ β τ_f) (.resBorrow a τ_p' β τ_f) :=
    (BC.SubtypeTF.resBorrow rfl rfl .refl .refl hcur0.of_empty_alpha (.refl rfl) hwff).toSubtype
  -- `M` and its view
  have hrMr : Read root (Q ++ .field k :: (S ++ .loan :: P₂)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    have h := hru'.append (Read.cons_iff.mpr ⟨c, rfl, hrM⟩ :
      Read (.activatedResBorrow a τ_p₁ β τ_f c) (.loan :: P₂) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    simpa [List.append_assoc] using h
  have hEM : EnvRead Ω ⟨pos, Q ++ .field k :: (S ++ .loan :: P₂)⟩
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := .base hl hrMr
  have hαh : α₀ ∈ Ω.hidden := List.mem_toFinset.mp (Finset.mem_sdiff.mp hα).1
  have hv := Env.viewUnprot_m431B hwf hhw hEM hαh (Finset.mem_sdiff.mp hα).2
  -- the wrap `W` at `M`: its image (`BC.SubtypeTF.wImage_m434B`; a region below `M`'s view is dead, or
  -- hidden by `K`, which makes `M` IFHC) and `M`'s forgettability (`BC.SubtypeTF.topForg_m434B`)
  have hwfM := Value.WellFormed.read_at_spine hrM hcwf (Value.LoanSpineAlong.foldedSpine P₂ hP₂)
  have hwM : (BC.Ty.mutBorrow α τ_p w.toBC).WellFormed D Δ.toBC := by
    have h := (hwfM.weak hD).toBCWF
    simpa only [Value.toBC] using h
  have hleaf' : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'' (.mutBorrow α τ_p w.toBC) u_M := by
    simpa only [Value.toBC] using hleafM
  have hnpM' : BC.Ty.NoPeel_m431B D Δ.toBC (Env.hctx Γ Ω) Α'' (.mutBorrow α τ_p w.toBC) u_M := by
    simpa only [Value.toBC] using hnpM
  have hanc : ∀ γ : Option Lifetime, BC.LftLe (Env.hctx Γ Ω) γ α →
      (∀ g, γ = some g → ¬ (g ∈ Ω.hidden ∧ g ∉ ηs)) → BC.LftDead (Env.hctx Γ Ω) γ := by
    intro γ hge hγ
    by_cases hγh : ∃ g, γ = some g ∧ g ∈ Ω.hidden
    · obtain ⟨g, rfl, hgh⟩ := hγh
      exfalso
      have hle : BC.LftLe (Env.hctx Γ Ω) (some g) (some α₀) :=
        .trans hge (hwf.toWellFormed.viewLe_m107B hEM)
      have hgη : g ∈ ηs := by
        by_contra hn
        exact hγ g rfl ⟨hgh, hn⟩
      exact hch (Env.anchorFoldAbove_m431B (π_f := ⟨pos, Q⟩) hhw.2.1 rfl rfl
        (.base hl hrK) hgη hgh hαh (Finset.mem_sdiff.mp hα).2 hle)
    · exact Env.anchorDead_m431B hhw.2.1 hv hge fun g hg hgh => hγh ⟨g, hg, hgh⟩
  have hW := BC.SubtypeTF.wImage_m434B (H := fun g => g ∈ Ω.hidden ∧ g ∉ ηs) hD hwM hanc
    (BC.Ty.peelSize_m431B u_M + 1) (Nat.lt_succ_self _) .refl (hLc.wellFormed hD hwT')
    (fun g hg hH => hH.2 (hHid g (hLc.target_lifetimes hg) hH.1)) hleaf'
  obtain ⟨Αf, insf, hfB⟩ := BC.SubtypeTF.topForg_m434B hleaf' hnpM' huM
  -- the field re-check of the raised node
  have hfld : ∀ (c' : Value) (d : Value) (f' : Value), Write c P₂ d c' →
      Write vs[k] S (.activatedResBorrow a τ_p' β τ_f c') f' →
      ∀ T_d', D.HasTypeDecl T T_d' →
      ∀ (hk' : k < (T_d'.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt none) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d'.fieldTypesExists n αs τs (ηs.map some))[k] := by
    intro c' _ f' _ hwS T_d' hT' hk'
    cases hT.unique hT'
    have hFk : (T_d.fieldTypesExists n αs τs (ηs.map some))[k] = F :=
      (List.getElem?_eq_some_iff.mp hF).2
    rw [hFk]
    exact (hLf.rebuild hwS (hnew c')).toSubtype
  have hm : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).HasOpenMb :=
    ⟨[], ℓ, α₀, α, τ_p_0, τ_p, w, .base rfl rfl, by simp,
      fun P₁ e P₂' x he => by simp at he⟩
  have hX : ∀ K' : Value, Value.WalkCrossTracked D Δ (Env.hctx Γ Ω)
      (Env.WalkGate D Γ Tr Ω pos root Q) (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) K'
      (.field k :: (S ++ .loan :: P₂)) := fun _ => Value.WalkCrossTracked.of_notHidden_m428B hcur hnh
  /- the wrap's image is `&∅ mut (⊥τ_p | ⊥τ_p)` -/
  obtain ⟨-, hcw, -, -, hwτ⟩ := hwfM
  have hcpb : BC.Compat D τ_p (.bot τ_p) := .symm (.bot rfl .refl)
  have hcomp' : BC.Compat D (.mutBorrow α τ_p w.toBC)
      (.mutBorrow (none : Option Lifetime) (.bot τ_p) (.bot τ_p)) :=
    .mutBorrow (α := α) (β := none) rfl rfl hcpb (.symm (.bot rfl (.symm hcw)))
  have hwTb : (BC.Ty.mutBorrow none (.bot τ_p) (.bot τ_p)).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨.refl, .bot rfl hwτ, .bot rfl hwτ,
      by simp [BC.LftVar.ClosedIn]⟩
  have hvTb : (BC.Ty.mutBorrow none (.bot τ_p) (.bot τ_p)).ValidLifetimes (Env.hctx Γ Ω) := by
    simp [BC.Ty.ValidLifetimes, BC.Ty.allLifetimes, BC.LftValid, BC.LftVar.toFree?]
  have hlf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α''
      (Value.deadMutBorrow none (.bot τ_p) (.bot τ_p) (.bot τ_p) (.bot τ_p)
        (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).toBC u_M := by
    simpa only [Value.toBC] using hW
  have hfB' := BC.Forgettable.mutBorrow_anyIndex_m361I hD hwM hfB
    (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] S) c P₂) false
  exact Env.PostWalkStepRD_m385I.of_arbField_m428B hinv hb hcur hk hQ hrK hS hru hP₂ hrM hraise
    hcp' hwp' hvp' (by simpa only [Value.toBC] using hfB') (.emptyDead rfl)
    (by simpa only [Value.toBC] using hcomp') hwTb hvTb hm
    (fun c' hw => (hLc.rebuild hw hlf).toSubtype) (fun c' f' hw hwS => hfld c' _ f' hw hwS)
    (fun _ _ _ _ => hX _)

/-- Proof-only (round m547A, `reports/bc3-wA-m547.md`; C5 of round m431B extended): **the data of
    AR-RAISE with the wrap `W` at `M`** — `Env.ArbC5FoldData_m431B`'s AR-RAISE branch, except that the
    extended lockstep of `c` against the RAISED stored typing reaches `M` at a non-peelable image that
    is no mutable-borrow type (RightForget, a shared Dead-Right) and every hidden lifetime of the raised
    stored typing is hidden by the holding fold. No DEAD-GOOD is read (the wrap needs none), so the
    root need not be an endable entry root (CR included). -/
def Env.ArbC5WData_m547A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Alpha : Finset Lifetime) (Ω : Env) (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) : Prop :=
  ∃ (x : String) (root : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (k : Nat) (_ : k < vs.length) (S P₂ : PathElems)
    (a : Option Lifetime) (τ_p₁ : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (c : Value)
    (T_d : BC.TypeDecl) (F : BC.Ty) (Α' : BC.LftSet) (u_F : BC.Ty),
    Ω.bindings[π_b.pos]? = some (.named x, root) ∧
    π_b.projs = Q ++ .field k :: (S ++ .loan :: P₂) ∧
    root.RevealableAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ vs[k].VisibleAlong S ∧
    Read vs[k] S (.activatedResBorrow a τ_p₁ β τ_f c) ∧ c.VisibleAlong P₂ ∧
    Read c P₂ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ D.HasTypeDecl T T_d ∧
    (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some F ∧
    Value.LockX_m431B D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω)
      (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω) ∅ root Q) vs[k] F S Α' u_F ∧
    ∃ (τ_p' : BC.Ty) (Α'' : BC.LftSet) (u_M : BC.Ty),
      BC.Ty.RaiseImg_m431B D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω) Α' a β τ_p₁ τ_f u_F
        τ_p' ∧
      BC.LftSet.filterLe (Env.hctx (Γ.endLifetimes Alpha) Ω) β Α' = ∅ ∧
      Value.LockX_m431B D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω)
        (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω)
          (Value.alphaAt (Env.hctx (Γ.endLifetimes Alpha) Ω) ∅ root Q) vs[k] S) c
        (.mutBorrow β τ_f τ_p') P₂ Α'' u_M ∧
      BC.SubtypeTF D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω) Α''
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC u_M ∧
      BC.Ty.NoPeel_m431B D Δ.toBC (Env.hctx (Γ.endLifetimes Alpha) Ω) Α''
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC u_M ∧
      (¬ ∃ (γ : Option Lifetime) (P C : BC.Ty), u_M = .mutBorrow γ P C) ∧
      (∀ g ∈ (BC.Ty.mutBorrow β τ_f τ_p').lifetimes, g ∈ Ω.hidden → g ∈ ηs) ∧
      Value.NoHiddenCross_m431B Ω (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
        (.field k :: (S ++ .loan :: P₂))

/-- **C5-W: the RAISE-DR step from its data** (round m547A; `Env.ArbC5FoldData_m431B.step`'s AR-RAISE
    branch with the wrap `W` at `M`). -/
theorem Env.ArbC5WData_m547A.step {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} {Tr : Nat → Lifetime → Prop}
    (hinv : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hα : α₀ ∈ Ω.hidden.toFinset \ Env.prot (Γ.endLifetimes Alpha) Ω)
    (hch : ¬ Ω.InsideFoldedHidingChain π_b α₀)
    (h : Env.ArbC5WData_m547A D Δ Γ Alpha Ω π_b ℓ α₀ α τ_p_0 τ_p w) :
    ∃ Ω', Env.PostWalkStepRD_m385I D Δ (Γ.endLifetimes Alpha) Tr Ω Ω' := by
  obtain ⟨x, root, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, S, P₂, a, τ_p₁, β, τ_f, c, T_d, F, Α',
    u_F, hb, hπ, hQrev, hrK, hSv, hru, hvis, hrM, hT, hF, hLf, hcase⟩ := h
  obtain ⟨pos, projs⟩ := π_b
  simp only at hb hπ hcur
  subst hπ
  set Γ' := Γ.endLifetimes Alpha with hΓ'
  have hwf : Env.WellFormedAndLive D Δ Γ' Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ' Ω := hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hb
  have hl : Ω.lookup pos = some root := by simp [Env.lookup, hb]
  have hQ := Value.RevealableAlong.foldedSpine_m140D Q hQrev
  have hS : vs[k].LoanSpineAlong false S := Value.VisibleAlong.loanSpine S hSv
  have hP₂ : c.LoanSpineAlong false P₂ := Value.VisibleAlong.loanSpine P₂ hvis
  have hwfr := hwf.bindingsWf _ hmem
  have hwfK := Value.WellFormed.read_at_spine hrK hwfr hQ
  -- the field type: well formed, valid, dead-good
  have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length :=
    (List.getElem?_eq_some_iff.mp hF).1
  have hFk : (T_d.fieldTypesExists n αs τs (ηs.map some))[k] = F :=
    (List.getElem?_eq_some_iff.mp hF).2
  have hwF : F.WellFormed D Δ.toBC := by
    have hwfK₀ := hwfK
    obtain ⟨T_d', hT', -, -, hτs, -, -, -, -, -, -, -, hτwf⟩ := hwfK₀
    cases hT.unique hT'
    rw [← hFk]
    exact BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  have hvF : F.ValidLifetimes (Env.hctx Γ' Ω) := by
    have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes
        (Env.hctx Γ' Ω) :=
      (hwf.allLive_read_hctx (EnvRead.base (π := ⟨pos, []⟩) hl (.base rfl rfl))).read hrK
    obtain ⟨hαs, hτsv, -, -, -⟩ := halK
    have hηs : ∀ γ ∈ ηs.map some, BC.LftLiveOpt (Env.hctx Γ' Ω) γ := by
      intro γ hγ
      obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
      exact (Env.hctx_live_mem_iff _ Ω η).mpr
        (.inr ((EnvRead.base (π := ⟨pos, Q⟩) hl hrK).hidden_subset η (by simp [Value.hidden, hη])))
    rw [← hFk]
    exact BC.TypeDecl.fieldTypesExists_allLive hαs hτsv n (fun γ hγ => (hηs γ hγ).valid)
      (List.getElem_mem hk')
  have hwuF := hLf.wellFormed hD hwF
  have hvuF := hLf.allValid hvF
  have hwfk := (hwfK.foldedField hk).1
  have hwfu := Value.WellFormed.read_at_spine hru hwfk (Value.LoanSpineAlong.foldedSpine S hS)
  have hwfu₀ := hwfu
  obtain ⟨hbw, -, -⟩ := hwfu₀
  obtain ⟨-, hwp₁, hwff, -, -⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hbw
  obtain ⟨τ_p', Α'', u_M, hRI, hfe, hLc, hleafM, hnpM, huM, hHid, hnh⟩ := hcase
  · /- AR-RAISE -/
    rcases hRI with ⟨a', β', τ_f', rfl, hle, hge, hcp, hff⟩ |
        ⟨hda, γ, P, rfl, hge, hcp, hPf⟩
    · /- congruence: the field's current -/
      obtain ⟨hcuF, hwp', hwf', -, -⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hwuF
      obtain ⟨-, -, hvp', -⟩ := BC.Ty.ValidLifetimes_resBorrow.mp hvuF
      rw [hfe] at hcp
      have hcp' : BC.Compat D τ_p' τ_f :=
        hcuF.trans (hff.toSubtype.toCompat hD hwf')
      exact Env.arbC5FoldCoreW_m547A hinv hb hcur hk hQ hrK hS hru hP₂ hrM hα hch hT hF hLf
        hcp hcp' hwp' hvp'
        (fun c' => by
          simp only [Value.toBC]
          exact .resBorrow rfl rfl hle hge (.refl rfl) hff hwf')
        hLc hleafM hnpM huM hHid hnh
    · /- activation: the field's content type -/
      obtain ⟨hcPC, hwP, hwp', -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwuF
      obtain ⟨-, -, hvp'⟩ := BC.Ty.ValidLifetimes_mutBorrow.mp hvuF
      rw [hfe] at hcp
      have hcur0 : BC.SubtypeTF D Δ.toBC (Env.hctx Γ' Ω) ∅ τ_p₁ τ_p' :=
        BC.Subtype.toTransFree hD hwp₁ hcp
      have hcp' : BC.Compat D τ_p' τ_f := hcPC.symm.trans (hPf.toCompat hD hwP)
      exact Env.arbC5FoldCoreW_m547A hinv hb hcur hk hQ hrK hS hru hP₂ hrM hα hch hT hF hLf
        hcur0 hcp' hwp' hvp'
        (fun c' => by
          simp only [Value.toBC]
          exact .resBorrowLeft rfl hda (.mutBorrow rfl rfl hge (BC.Subtype.toTransFree hD hwP hPf)
            (.refl rfl) hwP))
        hLc hleafM hnpM huM hHid hnh

end BorrowCheck.LLBCA

end
