module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.KillFormsWrite
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterProt
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterE2Steps
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterFormsTouch

/-!
# The kill-step half of the End kit at the end of phase 1 (round m226B)

Rounds P2 / P3 of `reports/bc3-wC-m209.md` (cp. 1, cp. 5): the two kill-step conjuncts of the End
kit (`Env.FksViewKillProt`, KS-b; `Env.OuterProtKillForms`, KS-a) at the END of the checked run
of an End (phase 1, the 26 `DirectReorgEnd` rules), in the killed context `Γ.kill Α`, from the
two conjuncts of `sim_inv` at the run's entry, carried along the run by the class carry
`Env.ClassKillFormsH` (KS-b). With `Env.KS3_m209C.endExit` (phases 2–3) they give the kill-step
half of the kit at the start of the post-phase walk.

- **KS-b** (`ReorgEnd.fksViewKillProt_exit_m226B`): every KS-b subject of the run's last state in
  the killed context is in P2-K's class G₂ read at the entry (`Env.G2Gate`): the hidden lifetimes
  are kept by the run and `a` is not frozen (`NoOutliveFrozen`); since round m278B (P2-K-W) no
  protection argument at all (m274I's `ReorgEnd.g2wGate_of_exit_m274I`). The class carry is `ReorgEnd.p2kFormsRest_run_m21`;
  its landed-forms rest of the moving rules is `Env.ClassKillFormsMovingRest.g2_m223A` (m229B,
  after m223A's merge), given the slot forms `hSl`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **The live-set lemma** (m209 cp. 1, "no lemma found"): killing `{a}` after `Α` keeps fewer
    live lifetimes than killing `{a}` alone. -/
theorem BC.LftCtx.kill_kill_live_subset_m226B (Γ : BC.LftCtx) (Alpha A : Finset Lifetime) :
    ((Γ.kill Alpha).kill A).live ⊆ (Γ.kill A).live := by
  classical
  intro x hx
  obtain ⟨hx₁, hx₂⟩ := Finset.mem_filter.mp hx
  obtain ⟨hx₀, -⟩ := Finset.mem_filter.mp hx₁
  exact Finset.mem_filter.mpr
    ⟨hx₀, fun ⟨α, hα, hle⟩ => hx₂ ⟨α, hα, BC.LftLe.killSet_mono Alpha hle⟩⟩

/-- **The KS-b subjects of a state of the run are in the class G₂ of the entry** (the class
    change entry → exit of m209 cp. 1): a non-visible outer live mutable borrow of a state `s`
    reached from the entry `Ω` by the batch and the checked run, whose initial lifetime is hidden,
    its view `a` neither hidden nor frozen there (P2-K-W, round m278B: no protection gate). -/
theorem ReorgEnd.g2Gate_of_ksb_m226B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω s : Env} (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω s) {α₀ a : Lifetime}
    (h3 : α₀ ∈ s.hidden.toFinset)
    (h5 : a ∉ s.hidden.toFinset) (h6 : a ∉ (Γ.kill Alpha).frozen) :
    Env.G2Gate Γ Ω α₀ a := by
  refine ⟨?_, ?_, ?_⟩
  · exact List.mem_toFinset.mpr
      ((ReorgEnd.hidden_iff_oe2 htr α₀).mp (List.mem_toFinset.mp h3))
  · exact fun h => h5 (List.mem_toFinset.mpr
      ((ReorgEnd.hidden_iff_oe2 htr a).mpr (List.mem_toFinset.mp h)))
  · rwa [hgroup.killSet_frozen] at h6

/-- **P2: KS-b at the end of the checked run** (round P2 of `reports/bc3-wC-m209.md`): P2-K
    (`Env.FksViewKillProt`) at the run's last state `Ω_f`, in the killed context, from P2-K at the
    End's entry (`sim_inv`), carried along the batch and the run by the class carry for G₂
    (`ReorgEnd.p2kFormsRest_run_m21`). The landed-forms rest of the moving rules for G₂ is
    `Env.ClassKillFormsMovingRest.g2_m223A` (m223A, which deleted row `p2kMoving`), from the
    give-back forms `hSl` (proved downstream: `Env.slotForms_m44`). Row-free. -/
theorem ReorgEnd.fksViewKillProt_exit_m226B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b Ω_f : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hSl : Env.SlotFormsM10 D Δ) :
    Env.FksViewKillProt D Δ (Γ.kill Alpha) Ω_f := by
  have htr : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    (ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hbatch).trans hsteps.toReorgEnd
  have hK : Env.hctx (Γ.kill Alpha) Ω_f = Env.hctx (Γ.kill Alpha) Ω :=
    ReorgEnd.hctx_eq (D := D) (Δ := Δ) htr
  have hF : ∀ {x : Env}, ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b x →
      ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) x Ω_f →
      Env.StateFactsM21 D Δ (Env.hctx (Γ.kill Alpha) Ω) x := fun h₀ hx =>
    ReorgEnd.Checked.stateFactsM44 hinv hbatch h₀ hx hinvf
  have hrun := ReorgEnd.p2kFormsRest_run_m21 hinv hinvf.group
    (fun c hc => hinvf.upWf.2 c (by rw [ReorgEnd.upConstraints_eq htr]; exact hc))
    hbatch hsteps hF hSl
    (Call.Env.ClassKillFormsMovingRest.g2_m223A hSl.2.2)
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr h1 h2 h3 h5 h6
  have hgate := ReorgEnd.g2Gate_of_ksb_m226B hinvf.group htr h3 h5 h6
  rw [hK]
  exact hrun π_b ℓ α₀ (some a) τ_p_0 τ_p w hr (.inl h1) ⟨h2, a, rfl, hgate⟩


/-! ### P3: KS-a along the checked run (the class carry ported to a kill-step context `K α₀ α`)

`Env.ClassKillFormsH` concludes the kill-step at the borrow's VIEW (`Ξ.killOpt α`); F-OUT2
(`Env.OuterProtKillForms`, KS-a) asks it at the INITIAL lifetime. Its port: the kill-step context
is any `K α₀ α` above the phase context (`hK : BC.Ctx.Le Ξ (K α₀ α)`), the class reads only the
path and the two lifetimes (KS-a's class is read at the phase entry), and the exemption of the
folds hiding the chain of `α₀` is a premise read at the current state (as in KS-a), carried back
along each write. -/

section KillFormsAt

variable {Δ : TyVarCtx} {Ξ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
  {K : Lifetime → Option Lifetime → BC.LftCtx} {C : Path → Lifetime → Option Lifetime → Prop}

/-- Proof-only (m226B): **the members of the class `C` that are not visible and not inside a fold
    hiding the chain of their initial lifetime are typed at their promise in the kill-step context
    `K α₀ α`**. KS-a in the phase context is the instance `K α₀ _ = Ξ.killOpt (some α₀)`. -/
def Env.KillFormsAtH_m226B (D : BC.DeclCtx) (Δ : TyVarCtx)
    (K : Lifetime → Option Lifetime → BC.LftCtx) (C : Path → Lifetime → Option Lifetime → Prop)
    (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    C π_b α₀ α → ¬ Ω.InsideFoldedHidingChain π_b α₀ → HasType D Δ (K α₀ α) ∅ w τ_p

/-- The chain exemption at a path that does not strictly extend the written one is the same
    before and after a write keeping the anchor chains. -/
theorem EnvWrite.ifhc_iff_m226B {nv : Value} (hw : EnvWrite Ω π nv Ω')
    (hch : ∀ α₀, Env.chain Ω' α₀ = Env.chain Ω α₀) (q : Path)
    (hq : ∀ (e : PathElem) (S : PathElems), q ≠ π ++ (e :: S)) (α₀ : Lifetime) :
    Ω'.InsideFoldedHidingChain q α₀ ↔ Ω.InsideFoldedHidingChain q α₀ :=
  ⟨Env.InsideFoldedHidingChain.transport (fun η h => by rwa [← hch α₀])
      (fun β h => (hw.insideFoldedHiding_iff q hq).mp h),
    Env.InsideFoldedHidingChain.transport (fun η h => by rwa [hch α₀])
      (fun β h => (hw.insideFoldedHiding_iff q hq).mpr h)⟩

/-- The chain exemption strictly below a same-shape write is the same before and after it. -/
theorem EnvWrite.ifhc_below_m226B {old new : Value} (hr : EnvRead Ω π old)
    (hw : EnvWrite Ω π new Ω') (hs : old.SameShape new)
    (hch : ∀ α₀, Env.chain Ω' α₀ = Env.chain Ω α₀) (e : PathElem) (S : PathElems)
    (α₀ : Lifetime) :
    Ω'.InsideFoldedHidingChain (π ++ (e :: S)) α₀ ↔
      Ω.InsideFoldedHidingChain (π ++ (e :: S)) α₀ :=
  ⟨Env.InsideFoldedHidingChain.transport (fun η h => by rwa [← hch α₀])
      (fun β h => (hw.insideFoldedHiding_below hr hs e S).mp h),
    Env.InsideFoldedHidingChain.transport (fun η h => by rwa [hch α₀])
      (fun β h => (hw.insideFoldedHiding_below hr hs e S).mpr h)⟩

private theorem Path.ne_append_cons_m226B (π : Path) (e : PathElem) (S : PathElems) :
    π ≠ π ++ (e :: S) := by
  intro h
  have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs h
  simp at h'

/-- **Kill-forms across a lowering write** (twin of `Env.ClassKillFormsH.write_lower`). -/
theorem Env.KillFormsAtH_m226B.write_lower (hO : Env.KillFormsAtH_m226B D Δ K C Ω)
    (hK : ∀ α₀ α, BC.Ctx.Le Ξ (K α₀ α)) (hch : ∀ α₀, Env.chain Ω' α₀ = Env.chain Ω α₀)
    {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hs : old.SameShape new)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC) (hvw : Env.VariantsWf D Δ Ω)
    (hat : ∀ ℓ α₀ α τ_p_0 τ_p w, new = .mutBorrow ℓ α₀ α τ_p_0 τ_p w →
      ¬ Ω'.VisiblePath π → C π α₀ α → ¬ Ω'.InsideFoldedHidingChain π α₀ →
      HasType D Δ (K α₀ α) ∅ w τ_p) :
    Env.KillFormsAtH_m226B D Δ K C Ω' := by
  intro π_b ℓ a₀ a p₀ p w hx hnv hc hfc
  have hty : ∀ {K' : BC.LftCtx} {u u₀ : Value}, (∀ Α, BC.Subtype D Δ.toBC K' Α u.toBC u₀.toBC) →
      HasType D Δ K' ∅ u₀ p → HasType D Δ K' ∅ u p := by
    intro K' u u₀ hle h
    unfold HasType at h ⊢
    exact (hle ∅).trans h
  by_cases hbelow : ∃ S : PathElems, π_b = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    cases S with
    | nil =>
        have hπ : π ++ ([] : PathElems) = π := by
          obtain ⟨πp, πP⟩ := π
          change (⟨πp, πP ++ []⟩ : Path) = ⟨πp, πP⟩
          rw [List.append_nil]
        rw [hπ] at hx hnv hc hfc
        have hnew : new = .mutBorrow ℓ a₀ a p₀ p w := EnvRead.det hw.read_written hx
        exact hat ℓ a₀ a p₀ p w hnew hnv hc hfc
    | cons e S =>
        obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hx
        obtain rfl := EnvRead.det hv₁ hw.read_written
        have hxo : EnvRead Ω (π ++ (e :: S)) (.mutBorrow ℓ a₀ a p₀ p w) :=
          EnvRead.append hr (hs.read.mp hrx)
        exact hO _ ℓ a₀ a p₀ p w hxo (fun h => hnv ((hw.visiblePath_below hr hs e S).mpr h)) hc
          (fun h => hfc ((hw.ifhc_below_m226B hr hs hch e S a₀).mpr h))
  · have hρ : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) :=
      fun e S h => hbelow ⟨e :: S, h⟩
    have hnv₀ : ¬ Ω.VisiblePath π_b := fun h => hnv ((hw.visiblePath_iff _ hρ).mpr h)
    have hfc₀ : ¬ Ω.InsideFoldedHidingChain π_b a₀ :=
      fun h => hfc ((hw.ifhc_iff_m226B hch _ hρ a₀).mpr h)
    rcases EnvWrite.read_cases hw hx with ⟨-, hxo⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
    · exact hO π_b ℓ a₀ a p₀ p w hxo hnv₀ hc hfc₀
    · exact absurd ⟨S, hS⟩ hbelow
    · cases S with
      | nil => exact absurd rfl hSne
      | cons e S =>
          obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
          have hread₀ : Read w₀ S old := by
            obtain ⟨πp, πP⟩ := π
            obtain ⟨bp, bP⟩ := π_b
            have hpos : πp = bp := congrArg Path.pos hS
            have hprojs : πP = bP ++ PathElem.deref :: S := congrArg Path.projs hS
            subst hpos hprojs
            obtain ⟨m, hm, hmr⟩ := EnvRead.split hr
            obtain rfl := EnvRead.det hm hy
            obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hmr
            simp only [Value.childAt, Option.some.injEq] at hce
            subst hce
            exact hcs
          have hle : ∀ Α, BC.Subtype D Δ.toBC Ξ Α w.toBC w₀.toBC :=
            hw₀.subtype_back_le hread₀ hsub ((hvw _ _ hy).child (e := .deref) rfl)
          exact hty (fun Α => (hle Α).mono (hK _ _)) (hO π_b ℓ a₀ a p₀ p w₀ hy hnv₀ hc hfc₀)

/-- **Kill-forms across a give-back write** (twin of `Env.ClassKillFormsH.write_giveBack`): above
    the written path the BC views lower; at and below it every member of the written value is
    given (`hin`). -/
theorem Env.KillFormsAtH_m226B.write_giveBack (hO : Env.KillFormsAtH_m226B D Δ K C Ω)
    (hK : ∀ α₀ α, BC.Ctx.Le Ξ (K α₀ α)) (hch : ∀ α₀, Env.chain Ω' α₀ = Env.chain Ω α₀)
    {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC) (hvw : Env.VariantsWf D Δ Ω)
    (hin : ∀ (S : PathElems) ℓ α₀ α τ_p_0 τ_p w, Read new S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ Ω'.VisiblePath (π ++ S) → C (π ++ S) α₀ α →
      ¬ Ω'.InsideFoldedHidingChain (π ++ S) α₀ → HasType D Δ (K α₀ α) ∅ w τ_p) :
    Env.KillFormsAtH_m226B D Δ K C Ω' := by
  intro π_b ℓ a₀ a p₀ p w hx hnv hc hfc
  have hty : ∀ {K' : BC.LftCtx} {u u₀ : Value}, (∀ Α, BC.Subtype D Δ.toBC K' Α u.toBC u₀.toBC) →
      HasType D Δ K' ∅ u₀ p → HasType D Δ K' ∅ u p := by
    intro K' u u₀ hle h
    unfold HasType at h ⊢
    exact (hle ∅).trans h
  by_cases hbelow : ∃ S : PathElems, π_b = π ++ S
  · obtain ⟨S, rfl⟩ := hbelow
    obtain ⟨v₁, hv₁, hrx⟩ := EnvRead.split (π₀ := π.projs) (pos := π.pos) hx
    obtain rfl := EnvRead.det hv₁ hw.read_written
    exact hin S ℓ a₀ a p₀ p w hrx hnv hc hfc
  · have hρ : ∀ (e : PathElem) (S : PathElems), π_b ≠ π ++ (e :: S) :=
      fun e S h => hbelow ⟨e :: S, h⟩
    have hnv₀ : ¬ Ω.VisiblePath π_b := fun h => hnv ((hw.visiblePath_iff _ hρ).mpr h)
    have hfc₀ : ¬ Ω.InsideFoldedHidingChain π_b a₀ :=
      fun h => hfc ((hw.ifhc_iff_m226B hch _ hρ a₀).mpr h)
    rcases EnvWrite.read_cases hw hx with ⟨-, hxo⟩ | ⟨S, hS, -⟩ | ⟨S, hS, hSne, y, hy, hwy⟩
    · exact hO π_b ℓ a₀ a p₀ p w hxo hnv₀ hc hfc₀
    · exact absurd ⟨S, hS⟩ hbelow
    · cases S with
      | nil => exact absurd rfl hSne
      | cons e S =>
          obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
          have hread₀ : Read w₀ S old := by
            obtain ⟨πp, πP⟩ := π
            obtain ⟨bp, bP⟩ := π_b
            have hpos : πp = bp := congrArg Path.pos hS
            have hprojs : πP = bP ++ PathElem.deref :: S := congrArg Path.projs hS
            subst hpos hprojs
            obtain ⟨m, hm, hmr⟩ := EnvRead.split hr
            obtain rfl := EnvRead.det hm hy
            obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hmr
            simp only [Value.childAt, Option.some.injEq] at hce
            subst hce
            exact hcs
          have hle : ∀ Α, BC.Subtype D Δ.toBC Ξ Α w.toBC w₀.toBC :=
            hw₀.subtype_back_le hread₀ hsub ((hvw _ _ hy).child (e := .deref) rfl)
          exact hty (fun Α => (hle Α).mono (hK _ _)) (hO π_b ℓ a₀ a p₀ p w₀ hy hnv₀ hc hfc₀)

/-- **Kill-forms across a leaf lowering write** (no mutable borrow written). -/
theorem Env.KillFormsAtH_m226B.write_leaf (hO : Env.KillFormsAtH_m226B D Δ K C Ω)
    (hK : ∀ α₀ α, BC.Ctx.Le Ξ (K α₀ α)) (hch : ∀ α₀, Env.chain Ω' α₀ = Env.chain Ω α₀)
    {old new : Value} (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hs : old.SameShape new)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Ξ Α new.toBC old.toBC) (hvw : Env.VariantsWf D Δ Ω)
    (hnmb : ∀ ℓ α₀ α τ_p_0 τ_p w, new ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Env.KillFormsAtH_m226B D Δ K C Ω' :=
  hO.write_lower hK hch hr hw hs hsub hvw
    fun ℓ α₀ α τ_p_0 τ_p w he => absurd he (hnmb ℓ α₀ α τ_p_0 τ_p w)

/-- **MutableBorrow-Keep** (twin of `Env.ClassKillFormsH.mutBorrowKeep`): the written borrow keeps
    its content at view `∅`; a member of the class at `∅` is one at the old view `α` whose context
    is at most the one at `∅` (`hkeep`). -/
theorem Env.KillFormsAtH_m226B.mutBorrowKeep (hO : Env.KillFormsAtH_m226B D Δ K C Ω)
    (hvw : Env.VariantsWf D Δ Ω)
    (hK : ∀ α₀ α, BC.Ctx.Le Ξ (K α₀ α)) (hch : ∀ α₀, Env.chain Ω' α₀ = Env.chain Ω α₀)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) (hd : BC.LftDead Ξ α)
    (hw : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) Ω')
    (hkeep : C π α₀ none → C π α₀ α ∧
      (HasType D Δ (K α₀ α) ∅ v_c τ_p → HasType D Δ (K α₀ none) ∅ v_c τ_p)) :
    Env.KillFormsAtH_m226B D Δ K C Ω' := by
  refine hO.write_lower hK hch hr hw
    (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl) (fun e => by cases e with | _ => rfl)
      (fun e => by cases e with | _ => rfl) (fun _ _ _ _ _ _ _ _ => nofun)
      (fun _ _ _ _ _ _ _ _ => nofun))
    (fun _ => by
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)) hvw ?_
  intro ℓ' a₀ a p₀ p w he hnv hc hfc
  simp only [Value.mutBorrow.injEq] at he
  obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
  have hρ : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) :=
    Path.ne_append_cons_m226B π
  have hnv₀ : ¬ Ω.VisiblePath π := fun h => hnv ((hw.visiblePath_iff π hρ).mpr h)
  have hfc₀ : ¬ Ω.InsideFoldedHidingChain π α₀ :=
    fun h => hfc ((hw.ifhc_iff_m226B hch π hρ α₀).mpr h)
  obtain ⟨hc₀, hKk⟩ := hkeep hc
  exact hKk (hO π ℓ α₀ α τ_p_0 τ_p v_c hr hnv₀ hc₀ hfc₀)

/-- A fold read along `Env.CyclicSetsEq` reads a fold with the same metadata (copy of the private
    `Env.CyclicSetsEq.read_adt` of `EnlargePreserve.lean`). -/
private theorem Env.CyclicSetsEq.read_adt_m226B {Ω Ω' : Env} (heq : Env.CyclicSetsEq Ω Ω')
    {π : Path} {T : String} {n : Nat} {cons : Bool} {hdr : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hr : EnvRead Ω π (.adt T n cons hdr τs vs ηs ζ φ)) :
    ∃ vs', EnvRead Ω' π (.adt T n cons hdr τs vs' ηs ζ φ) := by
  obtain ⟨x, hx, hex⟩ := EnvRead.cyclicSetsEq hr heq
  cases x with
  | adt T' n' c' αs' τs' υs' ηs' ζ' φ' =>
      simp only [Value.eraseCyclicSets, Value.adt.injEq] at hex
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -, rfl, rfl, rfl⟩ := hex
      exact ⟨_, hx⟩
  | bot o τ =>
      cases o with
      | none => simp [Value.eraseCyclicSets] at hex
      | some u₀ => simp [Value.eraseCyclicSets] at hex
  | _ => simp [Value.eraseCyclicSets] at hex

/-- `Env.InsideFoldedHidingChain` along `Env.CyclicSetsEq` (copy of the private lemma of
    `EnlargePreserve.lean`). -/
theorem Env.InsideFoldedHidingChain.of_cyclicSetsEq_m226B {Ω Ω' : Env}
    (heq : Env.CyclicSetsEq Ω Ω') {π : Path} {α₀ : Lifetime}
    (hi : Ω.InsideFoldedHidingChain π α₀) : Ω'.InsideFoldedHidingChain π α₀ := by
  have ha : Ω.anchors = Ω'.anchors := by simp only [Env.anchors, heq.folds]
  obtain ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrQ, hm⟩ := hi
  obtain ⟨vs', hx⟩ := Env.CyclicSetsEq.read_adt_m226B heq hrQ
  refine ⟨π_f, e, S, _, _, _, _, _, _, _, _, hpos, hprojs, hx, ?_⟩
  rwa [← Env.chain_congr heq.hidden.symm ha α₀]

/-- Kill-forms across an enlargement of the cyclic sets. -/
theorem Env.KillFormsAtH_m226B.of_cyclicSetsEq (h : Env.KillFormsAtH_m226B D Δ K C Ω)
    (heq : Env.CyclicSetsEq Ω Ω') : Env.KillFormsAtH_m226B D Δ K C Ω' := by
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hnv hc hfc
  obtain ⟨v, hv, he⟩ := EnvRead.cyclicSetsEq hr heq.symm
  simp only [Value.eraseCyclicSets] at he
  obtain ⟨u, rfl, hu⟩ := Value.eq_mutBorrow_of_eraseCyclicSets he.symm
  exact (h π_b ℓ α₀ a τ_p_0 τ_p u hv (fun hvis => hnv ((heq.visiblePath_iff π_b).mp hvis)) hc
    (fun hi => hfc (hi.of_cyclicSetsEq_m226B heq))).of_eraseCyclicSets hu.symm

/- m231B: `Value.ResCyclicShapeLeaf_m229B` and `Value.resCyclicShapeLeaf_m229B` moved to
   `Core/FksExit.lean` (Route K's moving structures read them). -/

/-- Proof-only (m226B): **the moving steps keep the kill-forms at `K`** (twin of
    `Env.ClassKillFormsMoving`: one field per moving constructor of `DirectReorgEnd`, from the
    forms at the source to those at the target, at the sources satisfying `R`). The residue of the
    KS-a carry: its content is the landed members of each moving rule's written value (the twins
    `Env.KillFormsAtH_m226B.write_giveBack`, `….toDead` reduce each field to them). -/
structure Env.KillFormsAtMoving_m226B (D : BC.DeclCtx) (Δ : TyVarCtx) (Ξ : BC.LftCtx)
    (K : Lifetime → Option Lifetime → BC.LftCtx) (C : Path → Lifetime → Option Lifetime → Prop)
    (R : Env → Env → Prop) : Prop where
  mutBorrowKill : ∀ {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {α α'_l : Option Lifetime} {τ_p_0 τ_p τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s t → Env.KillFormsAtH_m226B D Δ K C s →
    EnvRead s π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
    EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) → Path.Disjoint π_b π_l →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) v_c.toBC none) Ω₁ →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f →
    EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) t →
    (∀ a, a ∈ s.hidden → a ∈ t.hidden) →
    Env.KillFormsAtH_m226B D Δ K C t
  virtualMutLoan : ∀ {s t : Env} {π_l : Path} {α₀ α : Lifetime} {α' : Option Lifetime}
    {v v_f : Value} {τ_f : BC.Ty} {τs : List BC.Ty} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s t → Env.KillFormsAtH_m226B D Δ K C s →
    EnvRead s π_l (.virtualMutLoan α₀ α v τ_f τs) → BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α ∧ α' = some α) ∨ (BC.LftDead Ξ (some α) ∧ α' = none)) →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v (τ_f :: τs) v_f →
    EnvWrite s π_l (.fakeMutLoan α' v_f) t →
    (∀ a, a ∈ s.hidden → a ∈ t.hidden) →
    Env.KillFormsAtH_m226B D Δ K C t
  mutBorrowCyclic : ∀ {s t : Env} {π_b : Path} {π_l : PathElems} {vis_l : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α₀ α_l : Lifetime} {α α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c v'_c : Value},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s t → Env.KillFormsAtH_m226B D Δ K C s →
    EnvRead s π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) →
    EnvRead s (π_b ++ (PathElem.deref :: π_l)) (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c →
    EnvWrite s π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) v'_c.toBC v'_c) t →
    Env.KillFormsAtH_m226B D Δ K C t
  pinnedMutBorrowKill : ∀ {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {α₀ α_l : Lifetime} {β α'_l : Option Lifetime} {τ_p_0 τ_p τ_c τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s t → Env.KillFormsAtH_m226B D Δ K C s →
    EnvRead s π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) →
    EnvRead s π_l (.mutLoan vis_l ℓ α₀ α_l τ_f τs) → Path.Disjoint π_b π_l →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p (v_c.sharedCore D) τ_c none) Ω₁ →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f →
    EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α'_l v_f else v_f) t →
    (∀ a, a ∈ s.hidden → a ∈ t.hidden) →
    Env.KillFormsAtH_m226B D Δ K C t
  pinnedMutBorrowCyclic : ∀ {s t : Env} {π_b : Path} {π_l : PathElems} {vis_l : Bool}
    {ℓ : LoanId} {Α_c : BC.LftSet} {α₀ α_l : Lifetime} {β α'_l : Option Lifetime}
    {τ_p_0 τ_p τ_c τ_f : BC.Ty} {τs : List BC.Ty} {v_c v'_c : Value},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s t → Env.KillFormsAtH_m226B D Δ K C s →
    EnvRead s π_b (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c v_c) →
    EnvRead s (π_b ++ (PathElem.deref :: π_l)) (.mutLoan vis_l ℓ α₀ α_l τ_f τs) →
    BC.LftDead Ξ (some α₀) →
    ((BC.LftLive Ξ α_l ∧ α'_l = some α_l) ∨ (BC.LftDead Ξ (some α_l) ∧ α'_l = none)) →
    Write v_c π_l (.cyclicMutLoan vis_l ℓ Α_c α'_l τ_f τs) v'_c →
    EnvWrite s π_b (.cyclicMutBorrow ℓ Α_c none τ_p_0 τ_p (v_c.sharedCore D) τ_c v'_c) t →
    Env.KillFormsAtH_m226B D Δ K C t
  cyclicMutBorrow : ∀ {s Ω₁ t : Env} {π_b π_l : Path} {vis_l : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {α_l β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c τ_f : BC.Ty}
    {τs : List BC.Ty} {v_c v_f : Value} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s t → Env.KillFormsAtH_m226B D Δ K C s →
    EnvRead s π_b (.cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c) →
    EnvRead s π_l (.cyclicMutLoan vis_l ℓ Α_c α_l τ_f τs) → Path.Disjoint π_b π_l →
    EnvWrite s π_b (.deadMutBorrow none τ_p_0 τ_p τ_c_0 τ_c none) Ω₁ →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_c (τ_f :: τs) v_f →
    EnvWrite Ω₁ π_l (if vis_l then .fakeMutLoan α_l v_f else v_f) t →
    Env.KillFormsAtH_m226B D Δ K C t
  resBorrowActivate : ∀ {s Ω₁ t : Env} {π_l π_b : Path} {res_l res_b vis : Bool} {ℓ : LoanId}
    {α₀ α_b β₀ : Lifetime} {α_l β_b β_l : Option Lifetime}
    {τ_p_l τ_f_l τ_p_b τ_f_b_0 τ_f_b : BC.Ty} {τ_s_l τ_s_b : List BC.Ty}
    {v_c v_p : Value} {Α_b : BC.LftSet} {nl : Value},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s t → Env.KillFormsAtH_m226B D Δ K C s →
    EnvRead s π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) →
    EnvRead s π_b (.resBorrow res_b ℓ α₀ α_b τ_p_b τ_s_b β₀ β_b τ_f_b_0 τ_f_b) →
    BC.LftDead Ξ (some α₀) → Path.Disjoint π_l π_b →
    subtypedValSequence D Δ Ξ (BC.LftSet.filterLe Ξ (some β₀) Α_b) s.loanSet
      v_c (τ_p_b :: τ_s_b) v_p →
    nl.NoMB → nl.VariantsWf D Δ.toBC → nl.toBC = (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC →
    (res_l = true ∨ nl.HardWithin
      (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).hardInitLfts) →
    nl.hidden = [] →
    EnvWrite s π_l nl Ω₁ →
    EnvWrite Ω₁ π_b
      (if res_b then
        .activatedResBorrow (some α_b) (latestFuture τ_p_b τ_s_b) β_b τ_f_b
          (.mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p)
        else .mutBorrow ℓ β₀ β_b τ_f_b_0 τ_f_b v_p) t →
    Env.KillFormsAtH_m226B D Δ K C t
  resBorrowCyclic : ∀ {s t : Env} {π_l : Path} {nv : Value},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s t → Env.KillFormsAtH_m226B D Δ K C s →
    (∃ (res_l vis : Bool) (ℓ : LoanId) (α₀ β₀ : Lifetime) (α_l β_l : Option Lifetime)
      (τ_p_l τ_f_l : BC.Ty) (τ_s_l : List BC.Ty) (v_c : Value),
      EnvRead s π_l (.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l) ∧
      BC.LftDead Ξ (some α₀) ∧
      nv.toBC = (Value.resLoan res_l ℓ α₀ α_l τ_p_l v_c vis β₀ β_l τ_f_l τ_s_l).toBC ∧
      Value.ResCyclicShapeLeaf_m229B v_c nv) →
    EnvWrite s π_l nv t → Env.KillFormsAtH_m226B D Δ K C t
  cyclicResBorrow : ∀ {s Ω₁ t : Env} {π_l π_b : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β : Lifetime} {β_b : Option Lifetime} {τ_f τ_b_0 τ_b τ_p : BC.Ty}
    {τs τs' : List BC.Ty} {v_c v_p : Value} {Α_b : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s t → Env.KillFormsAtH_m226B D Δ K C s →
    EnvRead s π_l (.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c) →
    EnvRead s π_b (.cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs') → Path.Disjoint π_l π_b →
    subtypedValSequence D Δ Ξ (BC.LftSet.filterLe Ξ (some β₀) Α_b) s.loanSet
      v_c (τ_p :: τs') v_p →
    EnvWrite s π_l (.mutLoan vis ℓ β₀ β τ_f τs) Ω₁ →
    EnvWrite Ω₁ π_b (.mutBorrow ℓ β₀ β_b τ_b_0 τ_b v_p) t →
    Env.KillFormsAtH_m226B D Δ K C t
  cyclicResBorrowMutReturn : ∀ {s t : Env} {π_l : Path} {vis : Bool} {ℓ : LoanId}
    {Α_c : BC.LftSet} {β₀ β_l : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c v_p v_f : Value} {Α_l : BC.LftSet},
    Env.WellFormed D Δ Ξ s true → Env.hctx Ξ s = Ξ → R s t → Env.KillFormsAtH_m226B D Δ K C s →
    EnvRead s π_l (.cyclicResLoan vis ℓ Α_c β₀ β_l τ_f τs v_c) → BC.LftDead Ξ (some β₀) →
    subtypedValSequence D Δ Ξ Α_l s.loanSet v_p (τ_f :: τs) v_f →
    EnvWrite s π_l (if vis then .fakeMutLoan (Ξ.endLft (some β_l)) v_f else v_f) t →
    (∀ a, a ∈ s.hidden → a ∈ t.hidden) →
    Env.KillFormsAtH_m226B D Δ K C t

/-- **Kill-forms at `K` across one step of the phase** (twin of `Env.ClassKillFormsH.step`): the
    sixteen lowering constructors by the leaf / keep / cyclic-set lemmas, a moving step by `hmove`.
    The class reads no state; MutableBorrow-Keep's closure is `hkeep`. -/
theorem Env.KillFormsAtH_m226B.step {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx} {Ω Ω' : Env}
    {K : Lifetime → Option Lifetime → BC.LftCtx} {C : Path → Lifetime → Option Lifetime → Prop}
    (hO : Env.KillFormsAtH_m226B D Δ K C Ω) (hK : ∀ α₀ α, BC.Ctx.Le Ξ (K α₀ α))
    (hwf : Env.WellFormed D Δ Ξ Ω true) (hΞ : Env.hctx Ξ Ω = Ξ)
    (hst : DirectReorgEnd D Δ Ξ Ω Ω')
    (hkeep : ∀ (ρ : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
      (w : Value), EnvRead Ω ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → BC.LftDead Ξ α →
      C ρ α₀ none → C ρ α₀ α ∧
        (HasType D Δ (K α₀ α) ∅ w τ_p → HasType D Δ (K α₀ none) ∅ w τ_p))
    {R : Env → Env → Prop} (hRs : R Ω Ω') (hmove : Env.KillFormsAtMoving_m226B D Δ Ξ K C R) :
    Env.KillFormsAtH_m226B D Δ K C Ω' := by
  have hes := DirectReorgEnd.hiddenEndStep (K := Ξ) (fun _ => Iff.rfl) hst
  have hch : ∀ α₀, Env.chain Ω' α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm (fun _ => hes.perm.mem_iff) (fun _ => hes.anchorsPerm.mem_iff)
  have hhid : ∀ a, a ∈ Ω.hidden → a ∈ Ω'.hidden :=
    fun _ ha => (DirectReorgEnd.hidden_perm hst).mem_iff.mpr ha
  cases hst with
  | @deadMutBorrow _ _ _ _ _ _ v? hr hw =>
      cases v? with
      | none =>
          obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
          refine hO.write_leaf hK hch hr hw (Value.SameShape.of_leaf
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf
            (fun _ _ _ _ _ _ => nofun)
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)
      | some w =>
          obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
          refine hO.write_leaf hK hch hr hw (Value.SameShape.of_leaf
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf
            (fun _ _ _ _ _ _ => nofun)
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)
  | @deadShrBorrow _ _ _ _ v? hr hw =>
      cases v? with
      | none =>
          obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
          refine hO.write_leaf hK hch hr hw (Value.SameShape.of_leaf
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf
            (fun _ _ _ _ _ _ => nofun)
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hv.1) (.reflOld rfl)
      | some w =>
          obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
          refine hO.write_leaf hK hch hr hw (Value.SameShape.of_leaf
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
            (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf
            (fun _ _ _ _ _ _ => nofun)
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe hv.1) (.reflOld rfl)
  | shrBorrowKeep hr hd _ hw =>
      refine hO.write_leaf hK hch hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf
        (fun _ _ _ _ _ _ => nofun)
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.deadLe hd) (.reflOld rfl)
  | shrBorrowKill hr hd hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
      refine hO.write_leaf hK hch hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf
        (fun _ _ _ _ _ _ => nofun)
      simp only [Value.toBC]
      exact .shrBorrow rfl rfl (.deadLe (hd.leDead hv.1)) (.reflOld rfl)
  | @shrLoan ρ vis ℓ α v hr _ hw =>
      refine hO.write_leaf hK hch hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf
        (fun _ _ _ _ _ _ => nofun)
      cases vis with
      | false => exact .reflOld (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          exact .shrLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
  | mutBorrowKeep hr hd _ hw =>
      exact hO.mutBorrowKeep hwf.variantsWf hK hch hr hd hw (hkeep _ _ _ _ _ _ _ hr hd)
  | fakeMutLoan hr _ hw =>
      refine hO.write_leaf hK hch hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf
        (fun _ _ _ _ _ _ => nofun)
      simp only [Value.toBC]
      exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
  | cyclicMutBorrowKeep hr hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
      refine hO.write_leaf hK hch hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf
        (fun _ _ _ _ _ _ => nofun)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.1) (.reflOld rfl) (.reflOld rfl)
  | pinnedMutBorrowReset hr _ hw =>
      obtain ⟨Α, hv⟩ := hwf.readValue_ext hΞ hr
      refine hO.write_leaf hK hch hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf
        (fun _ _ _ _ _ _ => nofun)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hv.2.2.2.2.2.2) (.reflOld rfl) (.reflOld rfl)
  | @cyclicMutLoan ρ vis ℓ Αc α τf τs hr _ hw =>
      refine hO.write_leaf hK hch hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf
        (fun _ _ _ _ _ _ => nofun)
      cases vis with
      | false => exact .reflOld (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          exact .mutLoan rfl rfl (.deadLe (.emptyDead rfl)) (.reflOld rfl)
  | @resBorrowKeep ρ res ℓ α₀ α β₀ β τp τf0 τf τs hr hd _ hw =>
      refine hO.write_leaf hK hch hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf
        (fun _ _ _ _ _ _ => nofun)
      cases res with
      | false =>
          simp only [Value.toBC]
          exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
      | true =>
          simp only [Value.toBC]
          exact .resBorrow (α := some α) (α' := some α) rfl rfl (.reflOld rfl) (.deadLe hd)
            (.reflOld rfl) (.reflOld rfl)
  | cyclicResBorrowKeep hr hd _ hw =>
      refine hO.write_leaf hK hch hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf
        (fun _ _ _ _ _ _ => nofun)
      simp only [Value.toBC]
      exact .mutBorrow rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl)
  | activatedResBorrow hr hα hβ hw =>
      subst hα hβ
      refine hO.write_leaf hK hch hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf
        (fun _ _ _ _ _ _ => nofun)
      simp only [Value.toBC]
      exact .resBorrow rfl rfl (BC.LftEq.endLifetime _ _).2 (BC.LftEq.endLifetime _ _).1
        (.reflOld rfl) (.reflOld rfl)
  | @resLoanKeep ρ res vis ℓ α₀ β₀ α β τp τf τs vc hr hd _ hw =>
      refine hO.write_leaf hK hch hr hw (Value.SameShape.of_leaf
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => cases res with | _ => rfl)
        (fun e => by cases e with | _ => cases res with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf
        (fun _ _ _ _ _ _ => nofun)
      cases res with
      | false =>
          cases vis with | false | true => exact .reflOld (by simp only [Value.toBC])
      | true =>
          simp only [Value.toBC]
          exact .resLoan rfl rfl (.deadLe hd) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)
  | activatedResLoan hr hα hβ hw =>
      subst hα hβ
      refine hO.write_leaf hK hch hr hw (Value.SameShape.of_leaf (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_) hwf.variantsWf
        (fun _ _ _ _ _ _ => nofun)
      simp only [Value.toBC]
      exact .resLoan rfl rfl (BC.LftEq.endLifetime _ _).1 (BC.LftEq.endLifetime _ _).2
        (.reflOld rfl) (.reflOld rfl) (.reflOld rfl)
  | enlargeCyclicSets he => exact hO.of_cyclicSetsEq (EnlargeCyclicSets.cyclicSetsEq he)
  | mutBorrowKill hrb hrl hdisj hα₀ hα' hw₁ _ _ hseq hw₂ =>
      exact hmove.mutBorrowKill hwf hΞ hRs hO hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂ hhid
  | virtualMutLoan hr hα₀ hα' _ _ hseq hw =>
      exact hmove.virtualMutLoan hwf hΞ hRs hO hr hα₀ hα' hseq hw hhid
  | mutBorrowCyclic hrb hrl hα₀ hα' hwc hw =>
      exact hmove.mutBorrowCyclic hwf hΞ hRs hO hrb hrl hα₀ hα' hwc hw
  | pinnedMutBorrowKill hrb hrl hdisj hα₀ hα' hw₁ _ _ hseq hw₂ =>
      exact hmove.pinnedMutBorrowKill hwf hΞ hRs hO hrb hrl hdisj hα₀ hα' hw₁ hseq hw₂ hhid
  | pinnedMutBorrowCyclic hrb hrl hα₀ hα' hwc hw =>
      exact hmove.pinnedMutBorrowCyclic hwf hΞ hRs hO hrb hrl hα₀ hα' hwc hw
  | cyclicMutBorrow hrb hrl hdisj hw₁ _ _ hseq hw₂ =>
      exact hmove.cyclicMutBorrow hwf hΞ hRs hO hrb hrl hdisj hw₁ hseq hw₂
  | resBorrowActivate hrl hrb hα₀ hdisj _ _ hseq hvb hvb' hβ hvis hvl hvl' hvl'' hw₁ hw₂ =>
      subst hvb hvb' hβ hvis hvl hvl' hvl''
      refine hmove.resBorrowActivate hwf hΞ hRs hO hrl hrb hα₀ hdisj hseq ?_
        Value.resBorrowActivate_loan_variantsWf ?_
        (Value.resActivate_loan_extra_m218I rfl).1 (Value.resActivate_loan_hidden_m223A rfl)
        hw₁ hw₂
      · exact Value.resBorrowActivate_loan_noMB
      · exact Value.resBorrowActivate_loan_toBC
  | resBorrowCyclic hrl hrc hα₀ hvb hvb' hwc hβ hvis hvl hvl' hvl'' hw =>
      subst hvb hvb' hβ hvis hvl hvl'
      exact hmove.resBorrowCyclic hwf hΞ hRs hO ⟨_, _, _, _, _, _, _, _, _, _, _, hrl, hα₀,
        Value.resBorrowCyclic_loan_toBC hrc hwc hvl'', Value.resCyclicShapeLeaf_m229B hrc hwc hvl''⟩ hw
  | cyclicResBorrow hrl hrb hdisj _ _ hseq hw₁ hw₂ =>
      exact hmove.cyclicResBorrow hwf hΞ hRs hO hrl hrb hdisj hseq hw₁ hw₂
  | cyclicResBorrowMutReturn hrl _ hβ₀ _ _ _ _ hseq hβ' hv' hw =>
      subst hβ' hv'
      exact hmove.cyclicResBorrowMutReturn hwf hΞ hRs hO hrl hβ₀ hseq hw hhid

/-- **Kill-forms at `K` along a checked run** (twin of `Env.ClassKillFormsH.trace`; the moving
    steps' sources are asked `R` with the run's two halves around them). -/
theorem Env.KillFormsAtH_m226B.trace {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {K : Lifetime → Option Lifetime → BC.LftCtx} {C : Path → Lifetime → Option Lifetime → Prop}
    (hK : ∀ α₀ α, BC.Ctx.Le Ξ (K α₀ α))
    (hkeep : ∀ {s : Env} (ρ : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), EnvRead s ρ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      BC.LftDead Ξ α → C ρ α₀ none → C ρ α₀ α ∧
        (HasType D Δ (K α₀ α) ∅ w τ_p → HasType D Δ (K α₀ none) ∅ w τ_p))
    {R : Env → Env → Prop} (hmove : Env.KillFormsAtMoving_m226B D Δ Ξ K C R) {s : Env} :
    ∀ {u : Env}, ReorgEnd.Checked D Δ Ξ s u →
      (∀ {x y : Env}, ReorgEnd.Checked D Δ Ξ s x → ReorgEnd.Checked D Δ Ξ x y →
        ReorgEnd.Checked D Δ Ξ y u → R x y) →
      Env.KillFormsAtH_m226B D Δ K C s → Env.KillFormsAtH_m226B D Δ K C u := by
  intro u hs
  induction hs with
  | refl => exact fun _ h => h
  | @tail b c hpre hlast ih =>
      intro hR h0
      have hb := ih (fun hx hxy hyb => hR hx hxy (hyb.tail hlast)) h0
      have hRb := hR hpre (Relation.ReflTransGen.single hlast) .refl
      obtain ⟨hwfs, -, hst, hri⟩ := hlast
      have hΞs : Env.hctx Ξ b = Ξ := by
        obtain ⟨Γ₀, A₀, Ω_r, heq, -⟩ := hri
        rw [heq]
        exact Env.hctx_idem _ _
      exact hb.step hK hwfs hΞs hst (fun ρ ℓ α₀ α τ_p_0 τ_p w => hkeep ρ ℓ α₀ α τ_p_0 τ_p w)
        hRb hmove


/-- **Kill-forms at `K` across the batch of hard shared borrows** (twin of
    `Env.ClassKillFormsH.shrEnvEnd`). -/
theorem Env.KillFormsAtH_m226B.shrEnvEnd {D : BC.DeclCtx} {Δ : TyVarCtx} {Ξ : BC.LftCtx}
    {K : Lifetime → Option Lifetime → BC.LftCtx} {C : Path → Lifetime → Option Lifetime → Prop}
    {Ω Ω' : Env} (hsteps : ShrEnvEnd Ξ Ω Ω') (hO : Env.KillFormsAtH_m226B D Δ K C Ω)
    (hvw : Env.VariantsWf D Δ Ω) (hK : ∀ α₀ α, BC.Ctx.Le Ξ (K α₀ α))
    (hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) → BC.LftLe Ξ α (some α₀)) :
    Env.KillFormsAtH_m226B D Δ K C Ω' := by
  induction hsteps with
  | refl => exact hO
  | @tail b c hprefix hlast ih =>
      cases hlast with
      | kill hr hd hw =>
          have hle := hsb _ _ _ _ _ _ (ShrEnvEnd.shrBorrow_read_back hprefix hr)
          have hes := DirectReorgEnd.hiddenEndStep (D := D) (Δ := Δ) (K := Ξ) (fun _ => Iff.rfl)
            (DirectReorgEnd.shrBorrowKill hr hd hw)
          have hch : ∀ α₀, Env.chain c α₀ = Env.chain b α₀ :=
            Env.chain_congr_perm (fun _ => hes.perm.mem_iff) (fun _ => hes.anchorsPerm.mem_iff)
          refine ih.write_leaf hK hch hr hw (Value.SameShape.of_leaf
            (fun e => by cases e with | _ => rfl)
            (fun e => by cases e with | _ => rfl) (fun e => by cases e with | _ => rfl)
            (fun _ _ _ _ _ _ _ _ => nofun) (fun _ _ _ _ _ _ _ _ => nofun)) (fun _ => ?_)
            (ShrEnvEnd.variantsWf hprefix hvw) (fun _ _ _ _ _ _ => nofun)
          simp only [Value.toBC]
          exact .shrBorrow rfl rfl (.deadLe (hd.leDead hle)) (.reflOld rfl)

/-- Proof-only (m226B): **KS-a's class read at the phase entry `Ω₀`** (`ReorgEnd.KSClassA`
    without the fold exemption, which `Env.KillFormsAtH_m226B` reads at the current state, and
    restricted to a live view): outside the current frame of `Ω₀`, the initial lifetime hidden and
    protected at `Ω₀`, neither frozen nor frozen-reached. -/
def ReorgEnd.KSClassAL_m226B (Γ : BC.LftCtx) (Ω₀ : Env) : Path → Lifetime → Option Lifetime → Prop :=
  fun π α₀ α => Ω₀.OutsideCurFrame π ∧ α₀ ∈ Ω₀.hidden.toFinset ∧ α₀ ∈ Env.prot Γ Ω₀ ∧
    α₀ ∉ Γ.frozen ∪ Env.frz Γ Ω₀ ∧ α ≠ none

/-- **KS-a at the phase entry, as kill-forms at the initial lifetime** in the phase context: F-OUT2
    of `sim_inv`, lifted to `kill(Γ, Α)^Ω`. -/
theorem ReorgEnd.ksClassAL_entry_m226B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Alpha : Finset Lifetime}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live) :
    Env.KillFormsAtH_m226B D Δ (fun α₀ _ => (Env.hctx (Γ.kill Alpha) Ω).killOpt (some α₀))
      (ReorgEnd.KSClassAL_m226B Γ Ω) Ω := by
  classical
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hok : Env.OuterProtKillForms D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.outerProtKillForms
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx (Γ.kill Alpha) Ω) :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1)
      (fun c hc _ => hup_live c hc)
  intro π ℓ α₀ α τ_p_0 τ_p w hr hnv hc hfc
  obtain ⟨hout, hh, hp, hfz, hα⟩ := hc
  cases α with
  | none => exact absurd rfl hα
  | some a =>
      have h := hok π ℓ α₀ a τ_p_0 τ_p w hr hfc hout hnv hh hp hfz
      unfold HasType at h ⊢
      exact h.mono (hle.kill (some α₀))

/-- **P3: KS-a at the end of the checked run** (round P3 of `reports/bc3-wC-m209.md`): F-OUT2
    (`Env.OuterProtKillForms`) at the run's last state `Ω_f`, in the killed context, from F-OUT2 at
    the End's entry (`sim_inv`), carried along the batch and the run by the class carry at the
    initial lifetime (`Env.KillFormsAtH_m226B`: the sixteen lowering rules and
    EnlargeCyclicSets proved, MutableBorrow-Keep vacuous — its borrow has view `∅`, no KS-a
    subject). `hmove` is the residue: the ten moving rules, at the run's steps (source on the run
    from `Ω_b`, target on the run to `Ω_f`). The class
    entry → exit: the hidden lifetimes, the anchors (so `frz`) and the current frame's length are
    kept by the run, `Γ.kill Α` has the frozen set of `Γ` (`NoOutliveFrozen`) and fewer live
    lifetimes. -/
theorem ReorgEnd.outerProtKillForms_exit_m226B {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_b Ω_f : Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω) (hgroup : BC.NoOutliveFrozen Γ Alpha)
    (hup_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ (Γ.kill Alpha).live)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b Ω_f)
    (hmove : Env.KillFormsAtMoving_m226B D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (fun α₀ _ => (Env.hctx (Γ.kill Alpha) Ω).killOpt (some α₀)) (ReorgEnd.KSClassAL_m226B Γ Ω)
      (fun s t => ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω_b s ∧
        ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) s t ∧
        ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω) t Ω_f)) :
    Env.OuterProtKillForms D Δ (Γ.kill Alpha) Ω_f := by
  classical
  set Ξ := Env.hctx (Γ.kill Alpha) Ω with hΞ
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa [Env.consAnonList] using hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := by simpa [Env.consAnonList] using hinv.hiddenWf
  have hle : BC.Ctx.Le (Env.hctx Γ Ω) Ξ :=
    Env.hctx_le_mono (BC.Ctx.Le.killSet_self Γ Alpha) hhw.not_live
      (fun x hx hl => hhw.not_live x hx (Finset.mem_filter.mp hl).1)
      (fun c hc _ => hup_live c hc)
  have hsb : ∀ ρ ℓ α₀ τ₀ α τ, EnvRead Ω ρ (.shrBorrow ℓ α₀ τ₀ α τ) →
      BC.LftLe Ξ α (some α₀) := by
    intro ρ ℓ α₀ τ₀ α τ hr
    obtain ⟨Α, hv⟩ := hwf.toWellFormed.readValue_hctx hr
    exact hle.lftLe hv.1
  have hK : ∀ (α₀ : Lifetime) (α : Option Lifetime), BC.Ctx.Le Ξ (Ξ.killOpt (some α₀)) :=
    fun α₀ _ => BC.Ctx.Le.kill_self Ξ (some α₀)
  have hb := (ReorgEnd.ksClassAL_entry_m226B (Alpha := Alpha) hinv hup_live).shrEnvEnd hbatch
    hwf.toWellFormed.variantsWf hK hsb
  have hrun := Env.KillFormsAtH_m226B.trace hK
    (fun _ _ _ _ _ _ _ _ _ hc => absurd rfl hc.2.2.2.2) hmove hsteps
    (fun hx hxy hyu => ⟨hx, hxy, hyu⟩) hb
  have htr : ReorgEnd D Δ Ξ Ω Ω_f :=
    (ShrEnvEnd.reorgEnd (D := D) (Δ := Δ) hbatch).trans hsteps.toReorgEnd
  have hctxf : Env.hctx (Γ.kill Alpha) Ω_f = Ξ := ReorgEnd.hctx_eq (D := D) (Δ := Δ) htr
  have hlen : Ω_f.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    rw [hsteps.curFrameLen_m45, hbatch.curFrameLen_m45]
  have hfrz : Env.frz (Γ.kill Alpha) Ω_f = Env.frz Γ Ω := by
    rw [ReorgEnd.frz_eq_oe2 htr]
    unfold Env.frz
    rw [hgroup.killSet_frozen]
  intro π ℓ α₀ a τ_p_0 τ_p w hr h1 h2 h3 h4 h5 h6
  have hcl : ReorgEnd.KSClassAL_m226B Γ Ω π α₀ (some a) := by
    refine ⟨?_, ?_, ?_, ?_, Option.some_ne_none a⟩
    · unfold Env.OutsideCurFrame at h2 ⊢
      rwa [hlen] at h2
    · exact List.mem_toFinset.mpr
        ((ReorgEnd.hidden_iff_oe2 htr α₀).mp (List.mem_toFinset.mp h4))
    · have hp : α₀ ∈ Env.prot (Γ.kill Alpha) Ω := by
        rwa [Env.prot_congr_perm rfl (ReorgEnd.anchors_iff htr)] at h5
      exact Env.prot_mono Ω (fun x hx => (Finset.mem_filter.mp hx).1) hp
    · rwa [hfrz, hgroup.killSet_frozen] at h6
  rw [hctxf]
  exact hrun π ℓ α₀ (some a) τ_p_0 τ_p w hr h3 hcl h1

end KillFormsAt

end BorrowCheck.LLBCA

end
