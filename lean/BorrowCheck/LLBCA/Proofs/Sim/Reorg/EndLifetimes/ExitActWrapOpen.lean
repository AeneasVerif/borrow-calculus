module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActWrapArl
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.WrapVShared

/-!
# The WRAP arm's open items (R27.13 §1 item 1; `reports/bc3-w3-wrap-arm.md`, checkpoint 5)

* **β not necessarily dead** (`Env.ActWrapStep.of_arlBot_live`). `of_arlBot`'s `hβ` cannot be
  supplied in general: after the give-back the header's `β` is `∅`, but BC's
  Subtype-ReservedLoan is covariant in `β` (`LftLe Γ β β'`) and `∅ ≤ β'` always holds, so a
  Reorg-Subtype on the header may raise it to a live lifetime (LLBCα follows by
  Subtype-ActivatedReservedLoan; the re-check `mut_loan ∅ … ≤ mut_loan β' …` holds by the
  congruence). Without `hβ`, the re-check's trans-free inversion has one more outcome, through
  Subtype-MutableLoan-RightForget: `σ ≤ τ_f` only in `kill(Γ, β)`, together with the BC
  forgettability of `σ` (inside an indirection) in `Γ` (`BC.SubtypeTF.mutLoan_botAt_inv_live`).
  In that outcome `M`'s LLBCα forgettability comes from the latter, and the new re-check is
  rebuilt by RightForget. Mechanized for `M` the given-back value itself (ARL3's shape, `R = []`).
* **R17.1 (A2), anchored fold: vacuous** (`Read.adt_anchor_none`). `hidden_wf`'s last conjunct
  (`Value.AnchorsHidden`) makes every fold off a `⊥` unanchored, and a pin path has no `⊥`; so
  `Env.WrapStepAtDepthF.of_foldBot` (stated for `ζ = none`) covers every fold at the walk
  (`Env.WrapStepAtDepthF.of_foldBot_anchor`).
* **The relaxed-`Endable` path** (`Run.lean:554`): only `Env.EndableOrNoHard` per root is there
  (see the report); `Value.endable_arl_future_root` is `Env.endable_arl_future` for one root, for
  the roots in its `Endable` disjunct.

Proof-only. No rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Item 4: `β` live -/

/-- **The trans-free re-check through a given-back loan, any `β`**: the congruence
    (`γ ≤ β`, `σ ≤ τ_f`), or (through Subtype-MutableLoan-RightForget) `γ` dead and `σ ≤ τ_f` in
    `kill(Γ, β)`, with `σ` forgettable in `Γ` inside an indirection. -/
theorem BC.SubtypeTF.mutLoan_botAt_inv_live {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {σ τ_f : BC.Ty} {γ β : Option Lifetime} (hD : D.WellFormed)
    (h : BC.SubtypeTF D Δ Γ Α (.mutLoan γ σ) (.mutLoan β τ_f))
    (hwf : (BC.Ty.mutLoan γ σ).WellFormed D Δ)
    (hσ : σ.StructHead) (hτ : (∃ A, τ_f = .bot A) ∨ τ_f.StructHead) :
    (BC.LftLe Γ γ β ∧ BC.SubtypeTF D Δ Γ Α σ τ_f) ∨
      (BC.LftDead (Γ.killOpt β) γ ∧ BC.SubtypeTF D Δ (Γ.killOpt β) Α σ τ_f ∧
        BC.Forgettable D Δ Γ Α true σ) := by
  cases h with
  | refl he =>
      simp only [BC.Ty.mutLoan.injEq] at he
      obtain ⟨e, rfl⟩ := he
      have e' := congrArg BC.LftVar.toFree? e
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e'
      subst e'
      exact .inl ⟨BC.LftLe.reflOld rfl, .refl rfl⟩
  | mutLoan h0 h1 hle hsub =>
      simp only [BC.Ty.mutLoan.injEq] at h0 h1
      obtain ⟨e0, rfl⟩ := h0
      obtain ⟨e1, rfl⟩ := h1
      have e0' := congrArg BC.LftVar.toFree? e0
      have e1' := congrArg BC.LftVar.toFree? e1
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e0' e1'
      subst e0' e1'
      exact .inl ⟨hle, hsub⟩
  | mutLoanDeadLeft h0 h1 hd hsub =>
      subst h1
      simp only [BC.Ty.mutLoan.injEq] at h0
      obtain ⟨e, rfl⟩ := h0
      have e' := congrArg BC.LftVar.toFree? e
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e'
      subst e'
      rcases BC.SubtypeTF.structHead_mutLoan_inv_wvs hsub hσ with hs | ⟨hs, hf⟩
      · exact .inl ⟨.deadLe hd, hs⟩
      · exact .inr ⟨(BC.Ctx.Le.kill_self Γ β).lftDead hd, hs, hf⟩
  | mutLoanRightForget h0 h1 hsub hf =>
      subst h0
      simp only [BC.Ty.mutLoan.injEq] at h1
      obtain ⟨e, rfl⟩ := h1
      have e' := congrArg BC.LftVar.toFree? e
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e'
      subst e'
      obtain ⟨hd, hs⟩ := BC.SubtypeTF.mutLoan_structHead_inv hD hsub hwf hτ
      have hh := hf.forgetHead hD hwf
      simp only [BC.ForgetHead] at hh
      exact .inr ⟨hd, hs, hh.2.1⟩
  | mutLoanRight h0 h1 hsub =>
      subst h0
      simp only [BC.Ty.mutLoan.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      obtain ⟨hd, hs⟩ := BC.SubtypeTF.mutLoan_structHead_inv hD hsub hwf hτ
      exact .inl ⟨.deadLe hd, hs⟩
  | _ => simp_all

/-- `Forgettable.mutBorrow_of_bc` at any `inside` flag (Forgettable-MutableBorrow does not read
    it). -/
theorem Forgettable.mutBorrow_of_bc' {D : BC.DeclCtx} {Δ : TyVarCtx} {Θ : BC.LftCtx}
    (hD : D.WellFormed) {Α Α' Α_w : BC.LftSet} {inside : Bool} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hwM : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC)
    (hf : BC.Forgettable D Δ.toBC Θ Α' inside (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC)
    (hwfw : w.WellFormed D Δ Θ Α_w) {Γv : BC.LftCtx} (hal : w.AllValidLifetimes Γv)
    (hHL : w.HiddenLive Θ) (hanc : w.AnchorsDead Θ) :
    Forgettable D Δ Θ Α false (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  simp only [Value.toBC] at hwM hf
  obtain ⟨hkill, hfw⟩ := BC.Forgettable.mutBorrow_inv hD hwM hf
  have hfwL := Forgettable.of_toBC hD hwfw hal rfl hfw.change_alpha_inside hHL hanc
  exact .mutBorrow rfl hkill hfwL.change_alpha_inside

/-- **The activated WRAP in the ARL `⊥` situation, without `β` dead** (item 4), for `M` the
    given-back value itself (`u = ARL(a, τ_p₁, τ_c₁, β, τ_f, FML(γ, M))`, `τ_f = ⊥ A`, ARL3's
    shape). The re-check's congruence outcome is `of_arlBot`'s; in the RightForget outcome `M`'s
    forgettability is the re-check's own (Forgettable-MutableLoan inside, then
    Forgettable-MutableBorrow), and the new re-check is RightForget of
    `mut_loan γ (⊥ A) ≤ ⊥ A` in `kill(Γ, β)` (Dead-Left, then Refl), whose forgettability is
    Forgettable-MutableLoan (inside) of a `⊥`. -/
theorem Env.ActWrapStep.of_arlBot_live {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {γ : Option Lifetime} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {A : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β (.bot A)
      (.fakeMutLoan γ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)))) :
    ∃ out, Write root (Q ++ [.loan, .loan])
        (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) A) out ∧
      Env.ActWrapStep D Δ Γ i Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK : (Value.activatedResLoan a τ_p₁ τ_c₁ β (.bot A)
      (.fakeMutLoan γ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨-, -, hwfc, hty⟩ := hwfK₀
  have hcP : (Value.fakeMutLoan γ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)).LoanSpineAlong false [.loan] :=
    trivial
  have hrc : Read (.fakeMutLoan γ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) [.loan]
      (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩
  have hwP : Write (.fakeMutLoan γ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) [.loan]
      (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) A)
      (.fakeMutLoan γ (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) A)) :=
    .fakeMutLoan rfl rfl rfl (.base rfl rfl)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    ((Value.activatedResLoan a τ_p₁ τ_c₁ β (.bot A)
      (.fakeMutLoan γ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))).actSet
      (.fakeMutLoan γ (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) A)))
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActWrapStep.readWrite hrK hwK rfl rfl hrc hwP
  have hnwf : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (.fakeMutLoan γ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) [.loan]) :=
    Value.WellFormed.read_at_spine hrc hwfc trivial
  have hwfσc : (Value.fakeMutLoan γ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)).toBC.WellFormed D Δ.toBC :=
    (hwfc.weak hD).toBCWF
  have htf := BC.Subtype.toTransFree hD hwfσc hty
  simp only [Value.toBC] at htf hwfσc
  have hwM : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC :=
    (hnwf.weak hD).toBCWF
  -- the content's facts
  have hrw : Read root (Q ++ [.loan, .loan] ++ [.deref]) w :=
    hrAll.append (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩)
  have hEw : EnvRead Ω ⟨i, Q ++ [.loan, .loan] ++ [.deref]⟩ w := .base hl hrw
  have hal : w.AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrw
  have hHL : w.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEw.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ [.loan, .loan] ++ [.deref] := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false]
    exact hQ.bot_not_mem
  have hanc : w.AnchorsDead (Env.hctx Γ Ω) := Read.anchorsDead_of_binding hhw hmem hrw hbot
  have hcomp_of : BC.Compat D A (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC →
      CompatType D (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) A := fun h => .symm h
  rcases BC.SubtypeTF.mutLoan_botAt_inv_live hD htf hwfσc trivial (.inl ⟨A, rfl⟩) with
    ⟨hle, hsub⟩ | ⟨hd, hsub, hfσ⟩
  · -- the congruence: as `of_arlBot`, with `R = []`
    obtain ⟨hfBC, hcA, hwA⟩ := BC.SubtypeTF.bot_inv_mutBorrow hsub
    have hforg := Forgettable.mutBorrow_of_bc' (Α := Value.alphaAt (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (.fakeMutLoan γ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
      [.loan]) hD hwM (by simpa only [Value.toBC] using hfBC) hnwf.2.2.2.1 hal hHL hanc
    have hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (Value.fakeMutLoan γ (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) A)).toBC
        (.mutLoan β (.bot A)) := by
      simp only [Value.toBC]
      exact (BC.SubtypeTF.mutLoan rfl rfl hle
        (.bot rfl rfl (.bot rfl) (.symm (.bot rfl (.reflOld rfl))) hwA)).toSubtype
    exact ⟨out, hwAll, x, root, out, Q, _, _, _, _, [.loan], _, A, hget, hQ, hrK, hwK, rfl,
      rfl, hwfK, hcP, hrc, hwP, hnwf, hforg, hcomp_of (by simpa only [Value.toBC] using hcA),
      hwA, hre, rfl⟩
  · -- RightForget: forgettability from the re-check, rebuilt by RightForget
    obtain ⟨-, hcA, hwA⟩ := BC.SubtypeTF.bot_inv_mutBorrow hsub
    have hforg := Forgettable.mutBorrow_of_bc' (Α := Value.alphaAt (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (.fakeMutLoan γ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
      [.loan]) hD hwM (by simpa only [Value.toBC] using hfσ) hnwf.2.2.2.1 hal hHL hanc
    have hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (Value.fakeMutLoan γ (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) A)).toBC
        (.mutLoan β (.bot A)) := by
      simp only [Value.toBC]
      exact (BC.SubtypeTF.mutLoanRightForget rfl rfl
        (.mutLoanDeadLeft rfl rfl hd (.refl rfl)) (.mutLoan rfl (.bot rfl) (.inl rfl))).toSubtype
    exact ⟨out, hwAll, x, root, out, Q, _, _, _, _, [.loan], _, A, hget, hQ, hrK, hwK, rfl,
      rfl, hwfK, hcP, hrc, hwP, hnwf, hforg, hcomp_of (by simpa only [Value.toBC] using hcA),
      hwA, hre, rfl⟩

/-! ### Item 2: anchored folds are not on a pin path -/

/-- **A fold read off a `⊥` in a binding is unanchored** (`hidden_wf`, `Value.AnchorsHidden`). -/
theorem Read.adt_anchor_none {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {p : BC.Binder × Value} (hp : p ∈ Ω.bindings) {Q : PathElems} {T : String} {n : Nat}
    {cons : Bool} {αs : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hr : Read p.2 Q (.adt T n cons αs τs vs ηs ζ φ)) (hQ : PathElem.bot ∉ Q) : ζ = none :=
  (hr.anchorsHidden hQ (hhw.2.2.2 p.1 p.2 hp)).1

/-- **R17.1 (A2) for any fold at a folded spine** (item 2): `Env.WrapStepAtDepthF.of_foldBot`
    for a fold read along a folded spine of a named binding, whatever its stored anchor: it is
    `none` (`Read.adt_anchor_none`), so the anchored case is vacuous. -/
theorem Env.WrapStepAtDepthF.of_foldBot_anchor {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length)
    {R : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} {T_d : BC.TypeDecl} {A : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hR : vs[k].StructAlong R) (hrM : Read vs[k] R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hτR : BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS R)
      (.bot A))
    (hτwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC)
    (hnc : ∀ (P₁ P₂ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
      (σ_0 σ : BC.Ty) (u : Value), R = P₁ ++ .deref :: P₂ →
      ¬ Read vs[k] P₁ (.mutBorrow ℓ' α₀' α' σ_0 σ u)) :
    ζ = none ∧ ∃ out, Env.WrapStepAtDepthF D Δ Γ Ω (Ω.update i out) := by
  have hζ : ζ = none := Read.adt_anchor_none hhw (p := (.named x, root))
    (List.mem_of_getElem? hget) hrK hQ.bot_not_mem
  subst hζ
  obtain ⟨out, -, -, -, h⟩ :=
    Env.WrapStepAtDepthF.of_foldBot hwf hhw hk hget hQ hrK hR hrM hT hk' hτR hτwf hnc
  exact ⟨rfl, out, h⟩

/-! ### Item 3: the endable future type of one root -/

/-- `Env.endable_arl_future` for a single root whose BC view is endable (the `Endable` disjunct
    of `Env.EndableOrNoHard` at `Run.lean:554`, after `BC.Ty.Endable.endLifetimes`). -/
theorem Value.endable_arl_future_root {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} (he : root.toBC.Endable D Δ Γ)
    (hvis : root.VisibleAlong Q) (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c)) :
    τ_f.Endable D Δ Γ := by
  have hu := hrK.endable_visible hvis he
  simp only [Value.toBC] at hu
  cases hu with
  | resLoan hv _ hf _ =>
      simp only [BC.Ty.resLoan.injEq] at hv
      obtain ⟨-, -, -, -, rfl⟩ := hv
      exact hf
  | _ => simp_all

end BorrowCheck.LLBCA

end
