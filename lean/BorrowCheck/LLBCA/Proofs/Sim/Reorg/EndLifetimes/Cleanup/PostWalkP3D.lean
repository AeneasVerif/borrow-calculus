module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkChain
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableDWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.HeaderRaise

/-!
# P3D along the post-phase walk (round 41)

R-WALKP3D (`reports/bc3-inv-walkcarry.md` §1.1): a walk step keeps P3D (`Env.P3D`).
`Env.PostWalkStep.p3D` by kind:
* a ⊥ leaf (`Env.PostWalkStepB`): `Env.P3D.envWrite_bot` at the inserted node;
* a VML leaf (`Env.PostWalkStepV`) at a frozen `ρ` tracked out (`Γ.frozen ⊆ Φ k`): the VML is a
  dead end for the spines and the crossing walk (`Value.virtualMutLoan_deadEnd_ws`), and the only
  new loan, its own, has its initial lifetime `ρ ∈ Φ k` (`Env.P3D.envWrite_vml`);
* round 42: a VML leaf whose `ρ` is hidden by an enclosing fold of the same binding (`ρ ∈ ηs`):
  the new loan is landed by the hiding-chain disjunct of `Value.LandedAt`, read at the fold kept
  above the write (`Env.P3D.envWrite_vml`'s second case);
* round 44: the hidden `ρ` of a VML leaf is always directly enclosed (`Env.WalkLeafOk`, route R1
  of `reports/bc3-inv-p3drest.md`), so the VML kind is closed; a chain is the residue
  `Env.WalkOpen.walkP3DRest`;
* round 44: `Value.RaiseWrap.hdrChain` decomposes a raise into its leaf's write and header writes
  (`Cleanup/HeaderRaise.lean`), so a chain step's P3D reduces to the leaf (above) and the
  vacuity of each raise's escapes at its fold's fields (`Env.HdrEscFree`, F-WKC3′'s obligation).
  Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- No folded spine passes a virtual mutable loan. -/
theorem Value.virtualMutLoan_not_spine_ws {α₀ α : Lifetime} {v : Value} {τ_f : BC.Value}
    {τs : List BC.Value} {e : PathElem} {Y : PathElems} :
    ¬ (Value.virtualMutLoan α₀ α v τ_f τs).FoldedSpineAlong (e :: Y) := by
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.FoldedSpineAlong]

/-- No crossing walk passes a virtual mutable loan (F4: the value-level loan step asks a node
    folded spines pass). -/
theorem Value.virtualMutLoan_not_cross_ws {α₀ α : Lifetime} {v : Value} {τ_f : BC.Value}
    {τs : List BC.Value} {τ u : BC.Value} {e : PathElem} {Y : PathElems} :
    ¬ Value.StructAtD D false (.virtualMutLoan α₀ α v τ_f τs) τ (e :: Y) u := by
  intro h
  generalize hx : Value.virtualMutLoan α₀ α v τ_f τs = x at h
  generalize hP : e :: Y = P at h
  induction h with
  | nil => cases hP
  | tyIte hlt => exact Bool.false_ne_true hlt
  | tyMutLoan hlt => exact Bool.false_ne_true hlt
  | tyShrLoan hlt => exact Bool.false_ne_true hlt
  | botBelow hlt => exact Bool.false_ne_true hlt
  | tyResLoan hlt => exact Bool.false_ne_true hlt
  | resLoanCur hlt => exact Bool.false_ne_true hlt
  | resBorrow hlt => exact Bool.false_ne_true hlt
  | tyMutLoanE _ ih => exact ih hx hP
  | tyShrLoanE _ ih => exact ih hx hP
  | vLoan _ hs =>
      subst hx
      exact Value.virtualMutLoan_not_spine_ws (hs rfl)
  | ite => cases hx
  | vIte => cases hx
  | box => cases hx
  | mutBorrow => cases hx
  | tuple => cases hx
  | cons => cases hx
  | adt => cases hx

/-- **P3D across the insertion of a VML whose initial lifetime is tracked out at every depth, or
    hidden by a fold enclosing it** (`hρ`; round 42: the second disjunct, the direct case of the
    hiding-chain disjunct of `Value.LandedAt`): the VML is a dead end for the spines and the
    crossing walk, and the only loan it adds is its own. -/
theorem Env.P3D.envWrite_vml {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} {π : Path}
    {ρ : Lifetime} {N : Value} (h : Env.P3D D L Φ Ω) (hr : EnvRead Ω π N)
    (hw : EnvWrite Ω π (.virtualMutLoan ρ ρ N N.toBC []) Ω')
    (hρ : (∀ k, ρ ∈ Φ k) ∨ ∃ (Q : PathElems) (e : PathElem) (S : PathElems) (Tau : String)
      (n : Nat) (αs : Option AdtHeader) (τs : List BC.Value) (υs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
      π.projs = Q ++ e :: S ∧ EnvRead Ω ⟨π.pos, Q⟩ (.adt Tau n false αs τs υs ηs ζ φ) ∧
        ρ ∈ ηs) :
    Env.P3D D L Φ Ω' := by
  have hC : ∀ k, Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω') :=
    Env.ChainSubTuD.iterate_of_envWrite hr hw rfl rfl
  cases hw with
  | @base root out hl hwr hΩ =>
      obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
      change root₀ = root at hroot
      subst hroot hΩ
      obtain ⟨u, hru⟩ := Write.read_source_tuD hwr
      refine h.update_tuD hget (fun k S ℓ α₀ α τ_p_0 τ_p w hm htr hcr => ?_)
        (fun k P α₀ hlo hn => ?_) hC
      · obtain ⟨hcr₀, w₀, hm₀⟩ := Value.CrossableD.write_back_deadEnd_tuD hwr hru
          (fun _ _ => Value.virtualMutLoan_not_spine_ws)
          (fun _ _ _ _ => Value.virtualMutLoan_not_cross_ws) hcr hm
        exact ⟨S, ℓ, α₀, α, τ_p_0, τ_p, w₀, hm₀, htr, hcr₀⟩
      · by_cases hWP : π.projs <+: P
        · left
          obtain ⟨T, rfl⟩ := hWP
          cases T with
          | nil =>
              obtain ⟨n, hrn, hn'⟩ := hlo.split_tuD
              rw [List.append_nil] at hrn
              obtain rfl := Read.det hrn hwr.readback
              rcases hn' with (⟨_, _, _, _, _, hx⟩ | ⟨_, _, _, _, hx⟩) |
                ⟨_, _, _, _, _, _, _, _, _, _, hx, -⟩
              · cases Read.det hx (.base rfl rfl)
              · cases Read.det hx (.base rfl rfl)
                rcases hρ with hρ | ⟨Q, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hQ, hrf, hη⟩
                · exact absurd (hρ k) hn
                · cases hrf with
                  | base hl' hrQ =>
                      rw [hl] at hl'
                      cases hl'
                      have hwr' := hwr
                      rw [hQ] at hwr'
                      obtain ⟨υs', hrQ'⟩ := Write.adt_prefix hwr' hrQ
                      exact .inr (.inr (.inr ⟨Q, e, S, Tau, n, αs, τs, υs', ηs, ζ, φ,
                        by simp [hQ], hrQ', .inl hη⟩))
              · cases Read.det hx (.base rfl rfl)
          | cons e Y =>
              exact .inl fun hs => Value.virtualMutLoan_not_spine_ws
                ((Value.FoldedSpineAlong.append_iff_tuD hwr.readback).mp hs).2
        · exact .inr ⟨P, α₀, hlo.write_tuD (Write.reverse_tuD hwr hru) hWP, hn,
            fun hl₀ => hl₀.write_tuD hwr hru hWP⟩

/-- **Crossability back across the write of a dead end with a loan child**
    (`reports/bc3-inv-p3dres.md`, the variant of `Value.CrossableD.write_back_deadEnd_tuD` for
    a written node `x` with a `.loan` child: the bad branch of `Value.CrossableD.write_back_tuD`
    would need a walk through `x`). -/
theorem Value.CrossableD.write_back_loanChild {root root' x u c : Value} {W S : PathElems}
    (hw : Write root W x root') (hr : Read root W u) (hxc : x.childAt .loan = some c)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxW : ∀ τ e Y A, ¬ Value.StructAtD D false x τ (e :: Y) A) (hc : root'.CrossableD D S)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {w : Value}
    (hm : Read root' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    root.CrossableD D S ∧ ∃ w₀, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) := by
  rcases Value.CrossableD.write_back_tuD hw hr hc hm
      fun h => absurd h (Value.not_holdsLiveRes_of_noSpine_tuD hxS) with
    h | ⟨Q, v, τ, R, P₂, A, -, hanc, hst, hbad⟩
  · exact h
  · exfalso
    have hrx := hw.readback
    rcases hbad with hWQ | ⟨Z, e, Y, rfl, hZ⟩
    · obtain rfl := hanc.eq_of_deadEnd_tuD hrx hxS hWQ
      obtain ⟨-, -, hrQ, -⟩ := hanc
      obtain rfl := Read.det hrQ hrx
      cases R with
      | nil => exact hxW _ _ _ _ hst
      | cons r R => exact hxW _ _ _ _ hst
    · obtain ⟨-, -, hrQ, -⟩ := hanc
      obtain ⟨n, hrn, hrest⟩ := Read.split hrx
      obtain rfl := Read.det hrn hrQ
      obtain ⟨τ', hst'⟩ := hst.split_tuD hZ hrest
      exact hxW _ _ _ _ hst'

/-- **P3D across the write of a reserved loan without a current** `RL(false)` at a binding
    (`reports/bc3-inv-p3dres.md`): a dead end for the folded spines and the crossing walk, with no
    loan of its own at its position. -/
theorem Env.P3D.envWrite_resFalse {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat}
    {b : Binder} {root out : Value} {W : PathElems} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α β : Option Lifetime} {τ_p : BC.Value} {v_c : Value} {vis : Bool} {τ_f : BC.Value}
    {τs_l : List BC.Value} (h : Env.P3D D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hw : Write root W (.resLoan false ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) out)
    (hC : ∀ k, Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] (Ω.update i out))) :
    Env.P3D D L Φ (Ω.update i out) := by
  have hxS : ∀ e Y, ¬ (Value.resLoan false ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).FoldedSpineAlong
      (e :: Y) := fun e Y hs => by simp [Value.FoldedSpineAlong] at hs
  obtain ⟨u, hr⟩ := Write.read_source_tuD hw
  refine h.update_tuD hget (fun k S ℓ' a₀ a τ_p_0 τ_p' w hm htr hcr => ?_)
    (fun k P a₀ hl hn => ?_) hC
  · obtain ⟨hcr₀, w₀, hm₀⟩ := Value.CrossableD.write_back_loanChild hw hr (c := v_c) rfl hxS
      (fun _ _ _ _ => Value.StructAtD.not_of_noSpine_tuD hxS) hcr hm
    exact ⟨S, ℓ', a₀, a, τ_p_0, τ_p', w₀, hm₀, htr, hcr₀⟩
  · rcases Value.HardLoanAt.write_back_deadEnd_tuD hw hr hxS
      Value.inert_resLoan_tuD.2.2.2.2.2.2.2.1 hl with hL | ⟨hl₀, hlift⟩
    · exact .inl hL
    · exact .inr ⟨P, a₀, hl₀, hn, hlift⟩

/-- **A de-reservation step keeps P3D** (formerly the residue `walkP3DRes`; proved by
    I-P3DRES, `reports/bc3-inv-p3dres.md`): `Env.P3D.envWrite_resFalse` at the written node. -/
theorem Env.PostWalkStepR.p3D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (h : Env.PostWalkStepR D Δ Γ Tr Ω Ω') {L Φ : Nat → Finset Lifetime}
    (hP3 : Env.P3D D L Φ Ω) : Env.P3D D L Φ Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hkl, P, ℓ, α₀, α, τ_p, v_c,
    vis, β₀, β, τ_f, τs_l, f', -, hget, -, hrK, hwK, -, -, -, hrc, hwP, -, -, rfl⟩ := h
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨hrπ, -⟩ := Env.fieldNode_insert hkl (.base hl hrK) (.base hl hwK rfl) hrc hwP
  have hwr : Write root (Q ++ .field k :: P)
      (.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hkl) rfl rfl hwP) hwK
  exact hP3.envWrite_resFalse hget hwr
    (Env.ChainSubTuD.iterate_of_envWrite hrπ (.base hl hwr rfl) rfl rfl)

/-- **A hard loan across an ARL insertion** (`reports/bc3-inv-p3darl.md` §1, the landing half,
    for any wrapped node): at or below the ARL it is the ARL's content (`InArlArbContent`), the
    ARL itself is no hard loan, and elsewhere the loan and its landing are read back across the
    write. -/
theorem Value.HardLoanAt.arlIns {E : Env} {root out N : Value} {W P : PathElems}
    {α' β' : Option Lifetime} {τ_p' τ_c' X : BC.Value} {α₀ : Lifetime} (hr : Read root W N)
    (hw : Write root W (.activatedResLoan α' τ_p' τ_c' β' X N) out)
    (hl : out.HardLoanAt P α₀) :
    out.LandedAt D E P α₀ ∨
      (root.HardLoanAt P α₀ ∧ (root.LandedAt D E P α₀ → out.LandedAt D E P α₀)) := by
  by_cases hWP : W <+: P
  · left
    obtain ⟨T, rfl⟩ := hWP
    obtain ⟨m, hrm, hm⟩ := hl.split_tuD
    obtain ⟨a, hra, hrest⟩ := Read.split (by simpa using hrm)
    obtain rfl := Read.det hra hw.readback
    cases T with
    | nil =>
        obtain rfl := Read.det hrest (.base rfl rfl)
        have hnl : ¬ (Value.activatedResLoan α' τ_p' τ_c' β' X N).IsLiveRes := fun h => h
        exact absurd hm (Value.not_hardLoanAt_tuD
          (Value.not_loanAt_tuD (fun _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ h => by cases h))
          hnl α₀)
    | cons e R =>
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hrest
        cases e with
        | loan => exact .inr (.inr (.inl ⟨W, R, _, rfl, hw.readback, .inr ⟨_, _, _, _, _, _, rfl⟩⟩))
        | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  · exact .inr ⟨hl.write_tuD (Write.reverse_tuD hw hr) hWP, fun h => h.write_tuD hw hr hWP⟩

/-- **The landing half of P3D across an ARL insertion at a binding** (`walkP3DArl`'s landing
    half, round 48): `Env.P3D.update_tuD` at an empty tracked family, whose crossing premise is
    vacuous. -/
theorem Env.OuterLoansLandedD.update_arlIns {Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat}
    {b : Binder} {root out N : Value} {W : PathElems} {α' β' : Option Lifetime}
    {τ_p' τ_c' X : BC.Value} (h : Env.OuterLoansLandedD D Φ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hr : Read root W N)
    (hw : Write root W (.activatedResLoan α' τ_p' τ_c' β' X N) out)
    (hC : ∀ k, Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] (Ω.update i out))) :
    Env.OuterLoansLandedD D Φ (Ω.update i out) := by
  have h0 : Env.P3D D (fun _ => ∅) Φ Ω :=
    ⟨fun _ _ _ _ _ _ _ _ _ _ _ _ _ htr => by simp at htr, h⟩
  exact (h0.update_tuD hget (fun _ _ _ _ _ _ _ _ _ htr _ => by simp [Env.TrackedAtD] at htr)
    (fun k P α₀ hl hn => by
      rcases Value.HardLoanAt.arlIns (E := Ω) hr hw hl with hL | ⟨hl₀, hlift⟩
      · exact .inl hL
      · exact .inr ⟨P, α₀, hl₀, hn, hlift⟩) hC).2

/-- **A walk step keeps P3D** (R-WALKP3D) when the frozen lifetimes are tracked out (`hΦ`): a ⊥
    leaf by `Env.P3D.envWrite_bot`, a VML leaf (its `ρ` frozen, or hidden by an enclosing fold)
    by `Env.P3D.envWrite_vml`, a de-reservation (F6″) by `Env.PostWalkStepR.p3D`, an ARL wrap
    keeping the outer frames by `Env.P3D.of_outFrames_eq`, and in an outer frame its landing half
    by `Env.OuterLoansLandedD.update_arlIns` (round 48); a chain is the residue
    `Env.WalkOpen.walkP3DRest`, the crossing half of an outer ARL wrap
    `Env.WalkOpen.walkArlCross`. -/
theorem Env.PostWalkStep.p3D {Δ : TyVarCtx} {Γ : BC.LftCtx} {Tr : Nat → Lifetime → Prop}
    {Ω Ω' : Env} (h : Env.PostWalkStep D Δ Γ Tr Ω Ω') {L Φ : Nat → Finset Lifetime}
    (hP3 : Env.P3D D L Φ Ω) (hΦ : ∀ k a, a ∈ Γ.frozen → a ∈ Φ k) : Env.P3D D L Φ Ω' := by
  rcases h.kinds with hB | hV | hC | hR | hA
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hkl, P, c, τ_b, f', -, hget,
      -, hrK, hwK, -, -, -, hrc, hwP, -, -, -, rfl⟩ := hB
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    obtain ⟨hrπ, hwπ⟩ := Env.fieldNode_insert hkl (.base hl hrK) (.base hl hwK rfl) hrc hwP
    exact hP3.envWrite_bot hwπ (Env.ChainSubTuD.iterate_of_envWrite hrπ hwπ rfl rfl)
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hkl, P, N, ρ, f', -, hget,
      -, hrK, hwK, -, -, -, hrN, hwP, -, -, hρ, -, rfl⟩ := hV
    have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    obtain ⟨hrπ, hwπ⟩ := Env.fieldNode_insert hkl (.base hl hrK) (.base hl hwK rfl) hrN hwP
    rcases hρ with hρf | ⟨-, π_f, e, S, Tau, n', αs', τs', υs, ηs', ζ', φ', hpos, hproj, hrf,
      hη⟩
    · exact hP3.envWrite_vml hrπ hwπ (.inl fun k => hΦ k ρ hρf)
    · obtain ⟨p_f, Q_f⟩ := π_f
      change p_f = i at hpos
      subst hpos
      exact hP3.envWrite_vml hrπ hwπ
        (.inr ⟨Q_f, e, S, Tau, n', αs', τs', υs, ηs', ζ', φ', hproj, hrf, hη⟩)
  · exact Env.WalkOpen.residue_TODO (.walkP3DRest hC hP3 hΦ)
  · exact hR.p3D hP3
  · by_cases hout : Ω'.outFrames = Ω.outFrames
    · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hkl, P, N, α', β', τ_p',
        τ_c', X, f', -, hget, -, hrK, hwK, -, -, -, hrN, hwP, -, -, -, -, rfl⟩ := hA
      have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
      obtain ⟨hrπ, hwπ⟩ := Env.fieldNode_insert hkl (.base hl hrK) (.base hl hwK rfl) hrN hwP
      exact hP3.of_outFrames_eq hout (Env.ChainSubTuD.iterate_of_envWrite hrπ hwπ rfl rfl 0)
    · refine ⟨Env.WalkOpen.residue_TODO (.walkArlCross hA hout hP3), ?_⟩
      obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hkl, P, N, α', β', τ_p',
        τ_c', X, f', -, hget, -, hrK, hwK, -, -, -, hrN, hwP, -, -, -, -, rfl⟩ := hA
      have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
      obtain ⟨hrπ, hwπ⟩ := Env.fieldNode_insert hkl (.base hl hrK) (.base hl hwK rfl) hrN hwP
      exact hP3.2.update_arlIns hget
        (hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkl) rfl hrN))
        (Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hkl) rfl rfl hwP) hwK)
        (Env.ChainSubTuD.iterate_of_envWrite hrπ hwπ rfl rfl)

/-! ### A raise is the leaf's write followed by header writes (round 44) -/

/-- **The decomposition of a raise** (`Cleanup/HeaderRaise.lean`'s reduction): the raised value is
    the leaf node written at the walk's path, followed by header writes at the raised folds. -/
theorem Value.RaiseWrap.hdrChain {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {K K' : Value} {P : PathElems} {c : Value} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) :
    ∃ K'', Write K P (lf.node c) K'' ∧ Value.HdrChain K'' K' := by
  induction h with
  | @leafBot _ T n αs θ τs τs' vs ηs ζ φ k hk P c f' τ_b _ _ _ _ _ _ _ hwP =>
      refine ⟨.adt T n false (some (αs, θ)) τs (vs.set k f') ηs ζ φ,
        Write.of_cons_tuD (by simp [Value.childAt, hk]) hwP, ?_⟩
      exact .step (.base rfl rfl) ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ (.base rfl rfl) (.refl _)
  | @leafVml _ T n αs θ τs τs' vs ηs ζ φ k hk P N f' ρ _ _ _ _ _ _ hwP =>
      refine ⟨.adt T n false (some (αs, θ)) τs (vs.set k f') ηs ζ φ,
        Write.of_cons_tuD (by simp [Value.childAt, hk]) hwP, ?_⟩
      exact .step (.base rfl rfl) ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ (.base rfl rfl) (.refl _)
  | @leafRes _ T n αs θ τs τs' vs ηs ζ φ k hk P f' _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwP =>
      refine ⟨.adt T n false (some (αs, θ)) τs (vs.set k f') ηs ζ φ,
        Write.of_cons_tuD (by simp [Value.childAt, hk]) hwP, ?_⟩
      exact .step (.base rfl rfl) ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ (.base rfl rfl) (.refl _)
  | @leafArl _ T n αs θ τs τs' vs ηs ζ φ k hk P N f' _ _ _ _ _ _ _ _ _ _ _ hwP =>
      refine ⟨.adt T n false (some (αs, θ)) τs (vs.set k f') ηs ζ φ,
        Write.of_cons_tuD (by simp [Value.childAt, hk]) hwP, ?_⟩
      exact .step (.base rfl rfl) ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ (.base rfl rfl) (.refl _)
  | @step _ T n αs θ τs τs' vs ηs ζ φ k hk R P₁ K₁ K₁' f' c lf _ _ _ _ _ hrK₁ _ hwR _ _ ih =>
      obtain ⟨K₁'', hw₁, hch₁⟩ := ih
      obtain ⟨f'', hf''⟩ := read_write_exists hrK₁ K₁''
      have hkc : (Value.adt T n false (some (αs, θ)) τs vs ηs ζ φ).childAt (.field k) =
          some vs[k] := by simp [Value.childAt, hk]
      refine ⟨.adt T n false (some (αs, θ)) τs (vs.set k f'') ηs ζ φ,
        Write.of_cons_tuD hkc (Write.append hrK₁ hw₁ hf''), ?_⟩
      have hkc'' : (Value.adt T n false (some (αs, θ)) τs (vs.set k f'') ηs ζ φ).childAt
          (.field k) = some f'' := by simp [Value.childAt, hk]
      have hmid : Value.HdrChain (.adt T n false (some (αs, θ)) τs (vs.set k f'') ηs ζ φ)
          (.adt T n false (some (αs, θ)) τs (vs.set k f') ηs ζ φ) := by
        have hw := Write.of_cons_tuD hkc'' (Write.overwrite hf'' hwR)
        simp only [Value.setChildTuD, List.set_set] at hw
        exact hch₁.lift (Read.cons_iff.mpr ⟨f'', hkc'', hf''.readback⟩) hw
      exact hmid.trans
        (.step (.base rfl rfl) ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ (.base rfl rfl) (.refl _))

end BorrowCheck.LLBCA

end
