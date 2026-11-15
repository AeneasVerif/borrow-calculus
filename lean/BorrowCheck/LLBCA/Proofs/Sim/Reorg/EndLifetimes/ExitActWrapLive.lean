module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActWrapOpen
public import BorrowCheck.BC.Proofs.ForgetDescend
public import BorrowCheck.BC.Proofs.ReplaceBotPre

/-!
# `of_arlBot_live` below the given-back value (`reports/bc3-w3-wrap-arm.md`, checkpoint 6)

`Env.ActWrapStep.of_arlBot_live` (`ExitActWrapOpen.lean`) wraps `M` with a live `β` when `M` is
the given-back value itself. Below it (`M` at a structural path `R` of the given-back value `v`),
the RightForget outcome of the re-check needs, to rebuild the new re-check by RightForget, the BC
forgettability of `toBC v` with `M`'s view replaced by `⊥ A`
(`BC.Forgettable.replaceAt_bot_boxTuple`). That transfer is proved here when `R` crosses only
boxes and tuples. Through a constructor field it needs Forgettable-Cons' layout premises (not
recoverable from `ForgetHead`); through a mutable-borrow current it needs the crossed borrow's
kill-step after the replacement, i.e. a `⊥` of its promise at the image (`Value.BotPromisesAlong`,
the private `Forgettable.replaceBot_aux` of `BC/Proofs/ReplaceBotPre.lean`).

Proof-only. No rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **BC forgettability survives a `⊥`-replacement along boxes and tuples**: the path crosses no
    constructor value and no mutable-borrow current. -/
theorem BC.Forgettable.replaceAt_bot_boxTuple {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    (hD : D.WellFormed) {τ_b : BC.Ty} :
    ∀ {σ : BC.Ty} {P : BC.PathElems} {u w σ' : BC.Ty}, BC.Ty.ReplaceAt σ P u w σ' →
      w = .bot τ_b →
      (∀ Q₁ Q₂ (β : Option BC.LftVar) p c, P = Q₁ ++ .deref :: Q₂ →
        BC.Ty.StructAt σ Q₁ (.mutBorrow β p c) → False) →
      (∀ Q₁ k Q₂ T n τs υs, P = Q₁ ++ .field k :: Q₂ →
        BC.Ty.StructAt σ Q₁ (.cons T n τs υs) → False) →
      σ.WellFormed D Δ →
      ∀ {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}, BC.Forgettable D Δ Γ Α inside σ →
        BC.Forgettable D Δ Γ Α inside σ' := by
  intro σ P u w σ' hrep
  induction hrep with
  | nil =>
      intro hw _ _ _ Γ Α inside _
      subst hw
      exact .bot rfl
  | box _ ih =>
      intro hw hnm hnc hwf Γ Α inside hf
      have hh := hf.forgetHead hD hwf
      simp only [BC.ForgetHead] at hh
      refine .box rfl (ih hw (fun Q₁ Q₂ β p c hP hs => ?_) (fun Q₁ k Q₂ T n τs υs hP hs => ?_)
        (BC.Ty.WellFormed.box_iff.mp hwf) hh)
      · exact hnm (.deref :: Q₁) Q₂ β p c (by rw [hP]; rfl) (.box hs)
      · exact hnc (.deref :: Q₁) k Q₂ T n τs υs (by rw [hP]; rfl) (.box hs)
  | @tuple τs i τ τ' u w P hget _ ih =>
      intro hw hnm hnc hwf Γ Α inside hf
      have hh := hf.forgetHead hD hwf
      simp only [BC.ForgetHead] at hh
      have hτ := List.mem_of_getElem? hget
      have hf' := ih hw (fun Q₁ Q₂ β p c hP hs => hnm (.field i :: Q₁) Q₂ β p c
          (by rw [hP]; rfl) (.tuple hget hs))
        (fun Q₁ k Q₂ T n τs₁ υs hP hs => hnc (.field i :: Q₁) k Q₂ T n τs₁ υs
          (by rw [hP]; rfl) (.tuple hget hs))
        (BC.Ty.WellFormed.tuple_iff.mp hwf _ hτ) (hh _ hτ)
      refine .tuple rfl fun j hj => ?_
      by_cases hji : j = i
      · subst hji
        simp only [List.getElem_set_self]
        exact hf'
      · simp only [List.getElem_set_ne (Ne.symm hji)]
        exact hh _ (List.getElem_mem (by simpa using hj))
  | cons hget _ _ =>
      intro _ _ hnc _ _ _ _ _
      exact (hnc [] _ _ _ _ _ _ rfl .nil).elim
  | mutBorrow _ _ =>
      intro _ hnm _ _ _ _ _ _
      exact (hnm [] _ _ _ _ rfl .nil).elim

/-- **The activated WRAP in the ARL `⊥` situation, any `β`, below the given-back value**
    (item 2 of checkpoint 6): as `Env.ActWrapStep.of_arlBot` without its `hβ`, when the structural
    path `R` from the given-back value `v` to `M` crosses only boxes and tuples in `toBC v` (`hnm`,
    `hnc`). Congruence outcome of the re-check: as `of_arlBot`. RightForget outcome
    (`BC.SubtypeTF.mutLoan_botAt_inv_live`): `M`'s forgettability descends from that of `toBC v`
    (`BC.Forgettable.descend`), and the new re-check is RightForget of
    `mut_loan γ (toBC v') ≤ τ_f` in `kill(Γ, β)` (Dead-Left, then Subtype-Bot-Bot at the `⊥`), with
    `toBC v'` forgettable (`BC.Forgettable.replaceAt_bot_boxTuple`). -/
theorem Env.ActWrapStep.of_arlBot_liveR {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value} {R : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {A : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hτR : BC.Ty.StructAt τ_f (PathElems.toBCS R) (.bot A))
    (hnm : ∀ Q₁ Q₂ (β' : Option BC.LftVar) p c, PathElems.toBCS R = Q₁ ++ .deref :: Q₂ →
      BC.Ty.StructAt v.toBC Q₁ (.mutBorrow β' p c) → False)
    (hnc : ∀ Q₁ k Q₂ T n τs υs, PathElems.toBCS R = Q₁ ++ .field k :: Q₂ →
      BC.Ty.StructAt v.toBC Q₁ (.cons T n τs υs) → False) :
    ∃ out, Write root (Q ++ .loan :: .loan :: R)
        (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) A) out ∧
      Env.ActWrapStep D Δ Γ i Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK : (Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨-, hbcwf, hwfc, hty⟩ := hwfK₀
  -- the write
  obtain ⟨v', hwv⟩ := read_write_exists hrM (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) A)
  have hcP : (Value.fakeMutLoan γ v).LoanSpineAlong false (.loan :: R) :=
    Value.StructAlong.loanSpine R hR
  have hrc : Read (.fakeMutLoan γ v) (.loan :: R) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    Read.cons_iff.mpr ⟨v, rfl, hrM⟩
  have hwP : Write (.fakeMutLoan γ v) (.loan :: R) (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) A)
      (.fakeMutLoan γ v') := .fakeMutLoan rfl rfl rfl hwv
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    ((Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).actSet (.fakeMutLoan γ v'))
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActWrapStep.readWrite hrK hwK rfl rfl hrc hwP
  have hnwf : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (.fakeMutLoan γ v)
        (.loan :: R)) :=
    Value.WellFormed.read_at_spine hrc hwfc (Value.LoanSpineAlong.foldedSpine _ hcP)
  -- the re-check, inverted for any `β`
  have hwfσc : (Value.fakeMutLoan γ v).toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  have htf := BC.Subtype.toTransFree hD hwfσc hty
  simp only [Value.toBC] at htf hwfσc
  have hwfv : v.toBC.WellFormed D Δ.toBC := (BC.Ty.WellFormed.mutLoan_iff.mp hwfσc).1
  have hσR := Read.structAt_toBC hrM hR
  simp only [Value.toBC] at hσR
  have hσ : v.toBC.StructHead := hσR.structHead trivial
  have hτ : (∃ A', τ_f = .bot A') ∨ τ_f.StructHead := by
    rcases structAt_bot_cases hτR with h | h
    · exact .inl ⟨A, h⟩
    · exact .inr h
  have hwM : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC :=
    (hnwf.weak hD).toBCWF
  -- the content's facts
  have hrw : Read root (Q ++ .loan :: .loan :: R ++ [.deref]) w := by
    have h := hrAll.append (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩ :
      Read (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) [.deref] w)
    simpa using h
  have hEw : EnvRead Ω ⟨i, Q ++ .loan :: .loan :: R ++ [.deref]⟩ w := .base hl hrw
  have hal : w.AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrw
  have hHL : w.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEw.hidden_subset η hη))
  have hbR : PathElem.bot ∉ R :=
    (Value.LoanSpineAlong.foldedSpine (act := false) R (Value.StructAlong.loanSpine R hR)).bot_not_mem
  have hbot : PathElem.bot ∉ Q ++ .loan :: .loan :: R ++ [.deref] := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, List.not_mem_nil,
      or_false, not_or]
    exact ⟨hQ.bot_not_mem, hbR⟩
  have hanc : w.AnchorsDead (Env.hctx Γ Ω) := Read.anchorsDead_of_binding hhw hmem hrw hbot
  have hτfwf : τ_f.WellFormed D Δ.toBC := (BC.Ty.WellFormed.resLoan_iff.mp hbcwf).2.2.2.2.1
  have hrep := Write.toBC_replaceAt_struct R hR hrM hwv
  simp only [Value.toBC] at hrep
  have hcomp_of : BC.Compat D A (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC →
      CompatType D (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) A := fun h => .symm h
  -- no mutable borrow is crossed by `R`: no Dead-Right crossing
  have hndr : ∀ {Γ' : BC.LftCtx} {Α₀ : BC.LftSet},
      ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC Γ' Α₀ v.toBC τ_f (PathElems.toBCS R) := by
    rintro Γ' Α₀ ⟨Q₁, Q₂, α', β', τ_p', τ_c', -, -, hQ, hσ₁, -, -⟩
    exact hnm Q₁ Q₂ α' τ_p' τ_c' hQ hσ₁
  rcases BC.SubtypeTF.mutLoan_botAt_inv_live hD htf hwfσc hσ hτ with
    ⟨hle, hsub⟩ | ⟨hd, hsub, hfσ⟩
  · have hb := (BC.SubtypeTF.at_bot_alpha_or_deadRight hσR hwfv hsub hτR).resolve_right hndr
    obtain ⟨hfBC, hcA, hwA⟩ := BC.SubtypeTF.bot_inv_mutBorrow hb
    have hforg := Forgettable.mutBorrow_of_bc' (Α := Value.alphaAt (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (.fakeMutLoan γ v) (.loan :: R)) hD hwM
      (by simpa only [Value.toBC] using hfBC) hnwf.2.2.2.1 hal hHL hanc
    have hnew := BC.SubtypeTF.replaceBot_wrp hD (.symm (.bot rfl (.reflOld rfl))) hcA.symm hrep
      hwfv hsub hτfwf hτR fun hdr => (hndr hdr).elim
    have hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (Value.fakeMutLoan γ v').toBC (.mutLoan β τ_f) := by
      simp only [Value.toBC]
      exact (BC.SubtypeTF.mutLoan rfl rfl hle hnew).toSubtype
    exact ⟨out, hwAll, x, root, out, Q, _, _, _, _, .loan :: R, _, A, hget, hQ, hrK, hwK, rfl,
      rfl, hwfK, hcP, hrc, hwP, hnwf, hforg, hcomp_of (by simpa only [Value.toBC] using hcA),
      hwA, hre, rfl⟩
  · have hb := (BC.SubtypeTF.at_bot_alpha_or_deadRight hσR hwfv hsub hτR).resolve_right hndr
    obtain ⟨-, hcA, hwA⟩ := BC.SubtypeTF.bot_inv_mutBorrow hb
    obtain ⟨Α'', inside', hfM⟩ := BC.Forgettable.descend hD hσR.forgetAt hwfv hfσ
    have hforg := Forgettable.mutBorrow_of_bc' (Α := Value.alphaAt (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (.fakeMutLoan γ v) (.loan :: R)) hD hwM
      (by simpa only [Value.toBC] using hfM) hnwf.2.2.2.1 hal hHL hanc
    have hnew := BC.SubtypeTF.replaceBot_wrp hD (.symm (.bot rfl (.reflOld rfl))) hcA.symm hrep
      hwfv hsub hτfwf hτR fun hdr => (hndr hdr).elim
    have hfv' := BC.Forgettable.replaceAt_bot_boxTuple hD hrep rfl hnm hnc hwfv hfσ
    have hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (Value.fakeMutLoan γ v').toBC (.mutLoan β τ_f) := by
      simp only [Value.toBC]
      exact (BC.SubtypeTF.mutLoanRightForget rfl rfl (.mutLoanDeadLeft rfl rfl hd hnew)
        (.mutLoan rfl hfv' (.inl rfl))).toSubtype
    exact ⟨out, hwAll, x, root, out, Q, _, _, _, _, .loan :: R, _, A, hget, hQ, hrK, hwK, rfl,
      rfl, hwfK, hcP, hrc, hwP, hnwf, hforg, hcomp_of (by simpa only [Value.toBC] using hcA),
      hwA, hre, rfl⟩

/-- **BC forgettability survives a `⊥`-replacement along any structural path** whose crossed
    mutable borrows have a `⊥` in their promise at a prefix of the rest
    (`BC.Ty.BotPromisesAlong`): `BC.Forgettable.replaceBot_aux`, with its prefix transfer from
    `BC.SubtypeTF.replaceBot_pre`. -/
theorem BC.Forgettable.replaceAt_bot_pre {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {u τ_b σ σ' : BC.Ty} {P : BC.PathElems} (hc : BC.Compat D u τ_b)
    (hrep : BC.Ty.ReplaceAt σ P u (.bot τ_b) σ') (hwf : σ.WellFormed D Δ)
    (hbp : BC.Ty.BotPromisesAlong D τ_b σ P) {Γ : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    (hf : BC.Forgettable D Δ Γ Α inside σ) : BC.Forgettable D Δ Γ Α inside σ' := by
  have hS : BC.ReplaceBotPreBelow D Δ u τ_b P.length := by
    intro σ₁ P₁ σ₁' _ hrep₁ hwf₁ hbp₁ Γ₁ Α₁ τ₁ h₁ hwfτ₁ hpre₁
    exact BC.SubtypeTF.replaceBot_pre hD hc hrep₁ hwf₁ hbp₁ h₁ hwfτ₁ hpre₁
  exact BC.Forgettable.replaceBot_aux hD hS hrep rfl rfl le_rfl hwf hbp hf

/-- **The inputs of the re-check of an activated WRAP of `M`** below the given-back value `v` of a
    visible activated reserved loan, `M` at the structural path `R` of `v` replaced by `new`: the
    trans-free re-check of `u`, the well-formedness facts, `M`'s structural read and the structural
    replacement in `toBC v`. -/
theorem Env.arlWrapM_recheckInputs {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value} {R : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w new v' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hwv : Write v R new v') :
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (.mutLoan γ v.toBC) (.mutLoan β τ_f) ∧
    (BC.Ty.mutLoan γ v.toBC).WellFormed D Δ.toBC ∧ v.toBC.WellFormed D Δ.toBC ∧
    τ_f.WellFormed D Δ.toBC ∧
    BC.Ty.StructAt v.toBC (PathElems.toBCS R) (.mutBorrow α τ_p w.toBC) ∧
    BC.Ty.ReplaceAt v.toBC (PathElems.toBCS R) (.mutBorrow α τ_p w.toBC) new.toBC v'.toBC ∧
    (BC.Ty.mutBorrow α τ_p w.toBC).WellFormed D Δ.toBC := by
  have hD : D.WellFormed := hwf.declsWf
  have hwfK : (Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ (List.mem_of_getElem? hget)) hQ
  obtain ⟨-, hbcwf, hwfc, hty⟩ := hwfK
  have hcP : (Value.fakeMutLoan γ v).LoanSpineAlong false (.loan :: R) :=
    Value.StructAlong.loanSpine R hR
  have hrc : Read (.fakeMutLoan γ v) (.loan :: R) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    Read.cons_iff.mpr ⟨v, rfl, hrM⟩
  have hnwf := Value.WellFormed.read_at_spine hrc hwfc (Value.LoanSpineAlong.foldedSpine _ hcP)
  have hwM : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC :=
    (hnwf.weak hD).toBCWF
  have hwfσc : (Value.fakeMutLoan γ v).toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  have htf := BC.Subtype.toTransFree hD hwfσc hty
  have hσR := Read.structAt_toBC hrM hR
  have hrep := Write.toBC_replaceAt_struct R hR hrM hwv
  simp only [Value.toBC] at htf hwfσc hσR hrep hwM
  exact ⟨htf, hwfσc, (BC.Ty.WellFormed.mutLoan_iff.mp hwfσc).1,
    (BC.Ty.WellFormed.resLoan_iff.mp hbcwf).2.2.2.2.1, hσR, hrep, hwM⟩

/-- **The packaging of an activated WRAP of `M` below the given-back value** (shared by every
    shape of the ARL WRAP): writing `⊥(some M) τ_b` over `M` at the structural path `R` of `v`,
    given `M`'s BC forgettability at some index, yields the write through the activated node,
    `u`'s well-formedness, `M`'s well-formedness and `M`'s LLBCα forgettability
    (Forgettable-MutableBorrow from BC's, `Forgettable.mutBorrow_of_bc'`). -/
theorem Env.arlWrapM_pack {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value} {R : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {τ_b : BC.Ty} {v' : Value} {Α₁ : BC.LftSet} {ins₁ : Bool}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hwv : Write v R (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) τ_b) v')
    (hfM : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α₁ ins₁ (.mutBorrow α τ_p w.toBC)) :
    ∃ out, Write root (Q ++ .loan :: .loan :: R)
        (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) τ_b) out ∧
      Write root Q ((Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).actSet
        (.fakeMutLoan γ v')) out ∧
      (Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).WellFormed D Δ
        (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
      (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).WellFormed D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (.fakeMutLoan γ v)
          (.loan :: R)) ∧
      Forgettable D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (.fakeMutLoan γ v)
          (.loan :: R)) false (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK : (Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfc := hwfK.2.2.1
  have hcP : (Value.fakeMutLoan γ v).LoanSpineAlong false (.loan :: R) :=
    Value.StructAlong.loanSpine R hR
  have hrc : Read (.fakeMutLoan γ v) (.loan :: R) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    Read.cons_iff.mpr ⟨v, rfl, hrM⟩
  have hwP : Write (.fakeMutLoan γ v) (.loan :: R) (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) τ_b)
      (.fakeMutLoan γ v') := .fakeMutLoan rfl rfl rfl hwv
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    ((Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).actSet (.fakeMutLoan γ v'))
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActWrapStep.readWrite hrK hwK rfl rfl hrc hwP
  have hnwf : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (.fakeMutLoan γ v)
        (.loan :: R)) :=
    Value.WellFormed.read_at_spine hrc hwfc (Value.LoanSpineAlong.foldedSpine _ hcP)
  have hwM : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC :=
    (hnwf.weak hD).toBCWF
  have hrw : Read root (Q ++ .loan :: .loan :: R ++ [.deref]) w := by
    have h := hrAll.append (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩ :
      Read (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) [.deref] w)
    simpa using h
  have hEw : EnvRead Ω ⟨i, Q ++ .loan :: .loan :: R ++ [.deref]⟩ w := .base hl hrw
  have hal : w.AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrw
  have hHL : w.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEw.hidden_subset η hη))
  have hbR : PathElem.bot ∉ R :=
    (Value.LoanSpineAlong.foldedSpine (act := false) R (Value.StructAlong.loanSpine R hR)).bot_not_mem
  have hbot : PathElem.bot ∉ Q ++ .loan :: .loan :: R ++ [.deref] := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, List.not_mem_nil,
      or_false, not_or]
    exact ⟨hQ.bot_not_mem, hbR⟩
  have hanc : w.AnchorsDead (Env.hctx Γ Ω) := Read.anchorsDead_of_binding hhw hmem hrw hbot
  exact ⟨out, hwAll, hwK, hwfK, hnwf, Forgettable.mutBorrow_of_bc' hD hwM
    (by simpa only [Value.toBC] using hfM) hnwf.2.2.2.1 hal hHL hanc⟩

/-- **The activated WRAP of `M` from its re-check** (`Env.arlWrapM_pack`): given `M`'s BC
    forgettability, `Compat τ_b (toBC M)`, `τ_b`'s well-formedness and the new re-check of `u`. -/
theorem Env.ActWrapStep.of_arlWrapM {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value} {R : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {τ_b : BC.Ty} {v' : Value} {Α₁ : BC.LftSet} {ins₁ : Bool}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hwv : Write v R (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) τ_b) v')
    (hfM : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α₁ ins₁ (.mutBorrow α τ_p w.toBC))
    (hcA : BC.Compat D τ_b (.mutBorrow α τ_p w.toBC)) (hwA : τ_b.WellFormed D Δ.toBC)
    (hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (Value.fakeMutLoan γ v').toBC (.mutLoan β τ_f)) :
    ∃ out, Write root (Q ++ .loan :: .loan :: R)
        (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) τ_b) out ∧
      Env.ActWrapStep D Δ Γ i Ω (Ω.update i out) := by
  obtain ⟨out, hwAll, hwK, hwfK, hnwf, hforg⟩ :=
    Env.arlWrapM_pack hwf hhw hget hQ hrK hR hrM hwv hfM
  exact ⟨out, hwAll, x, root, out, Q, _, _, _, _, .loan :: R, _, τ_b, hget, hQ, hrK, hwK, rfl,
    rfl, hwfK, Value.StructAlong.loanSpine R hR, Read.cons_iff.mpr ⟨v, rfl, hrM⟩,
    .fakeMutLoan rfl rfl rfl hwv, hnwf, hforg,
    (by unfold CompatType; simpa only [Value.toBC] using hcA.symm), hwA, hre, rfl⟩

/-- **The re-check of the ARL `⊥` WRAP of `M`, any `β`, any structural path below the given-back
    value** (checkpoint 7), under `hbp`: every mutable borrow crossed by `R` in `toBC v` has a `⊥`
    in its promise at a prefix of the rest of `R` (`BC.Ty.BotPromisesAlong`, the BC form of the
    crossing premise `Value.WrapSpineBot`). Congruence outcome (`BC.SubtypeTF.mutLoan_botAt_inv_live`):
    `M` is forgettable by Subtype-Bot at `τ_f`'s `⊥`, and the new re-check is the congruence over
    Subtype-Bot-Bot. RightForget outcome: `M`'s forgettability descends from that of `toBC v`
    (`BC.Forgettable.descend`), and the new re-check is RightForget of
    `mut_loan γ (toBC v') ≤ τ_f` in `kill(Γ, β)` (Dead-Left), with `toBC v'` forgettable
    (`BC.Forgettable.replaceAt_bot_pre`; `hbp` is read only here). -/
theorem Env.arlBot_liveP_recheck {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root : Value} {Q : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value} {R : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {A : BC.Ty} {v' : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hτR : BC.Ty.StructAt τ_f (PathElems.toBCS R) (.bot A))
    (hbp : BC.Ty.BotPromisesAlong D A v.toBC (PathElems.toBCS R))
    (hwv : Write v R (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) A) v')
    (hnc : ∀ (P₁ P₂ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
      (σ_0 σ : BC.Ty) (u : Value), R = P₁ ++ .deref :: P₂ →
      ¬ Read v P₁ (.mutBorrow ℓ' α₀' α' σ_0 σ u)) :
    (∃ Α₁ ins₁, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α₁ ins₁ (.mutBorrow α τ_p w.toBC)) ∧
      BC.Compat D A (.mutBorrow α τ_p w.toBC) ∧ A.WellFormed D Δ.toBC ∧
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (Value.fakeMutLoan γ v').toBC (.mutLoan β τ_f) := by
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨htf, hwfσc, hwfv, hτfwf, hσR, hrep, -⟩ :=
    Env.arlWrapM_recheckInputs hwf hget hQ hrK hR hrM hwv
  simp only [Value.toBC] at hrep
  have hσ : v.toBC.StructHead := hσR.structHead trivial
  have hτ : (∃ A', τ_f = .bot A') ∨ τ_f.StructHead := by
    rcases structAt_bot_cases hτR with h | h
    · exact .inl ⟨A, h⟩
    · exact .inr h
  rcases BC.SubtypeTF.mutLoan_botAt_inv_live hD htf hwfσc hσ hτ with
    ⟨hle, hsub⟩ | ⟨hd, hsub, hfσ⟩
  · have hb := BC.SubtypeTF.at_bot_alpha_noCross hσR hwfv hsub hτR
      (Value.StructAlong.noCross_toBC hR (List.append_nil _).symm hnc)
    obtain ⟨hfBC, hcA, hwA⟩ := BC.SubtypeTF.bot_inv_mutBorrow hb
    have hnew := BC.SubtypeTF.replaceBot_wrp hD (.symm (.bot rfl (.reflOld rfl))) hcA.symm hrep
      hwfv hsub hτfwf hτR fun _ => hbp
    refine ⟨⟨_, _, hfBC⟩, hcA, hwA, ?_⟩
    simp only [Value.toBC]
    exact (BC.SubtypeTF.mutLoan rfl rfl hle hnew).toSubtype
  · have hb := BC.SubtypeTF.at_bot_alpha_noCross hσR hwfv hsub hτR
      (Value.StructAlong.noCross_toBC hR (List.append_nil _).symm hnc)
    obtain ⟨-, hcA, hwA⟩ := BC.SubtypeTF.bot_inv_mutBorrow hb
    have hnew := BC.SubtypeTF.replaceBot_wrp hD (.symm (.bot rfl (.reflOld rfl))) hcA.symm hrep
      hwfv hsub hτfwf hτR fun _ => hbp
    have hfv' := BC.Forgettable.replaceAt_bot_pre hD (.symm hcA) hrep hwfv hbp hfσ
    refine ⟨BC.Forgettable.descend hD hσR.forgetAt hwfv hfσ, hcA, hwA, ?_⟩
    simp only [Value.toBC]
    exact (BC.SubtypeTF.mutLoanRightForget rfl rfl (.mutLoanDeadLeft rfl rfl hd hnew)
      (.mutLoan rfl hfv' (.inl rfl))).toSubtype

/-- **The activated WRAP in the ARL `⊥` situation, any `β`, any structural path below the
    given-back value** (checkpoint 7): `of_arlBot_liveR` with boxes, tuples, constructor fields and
    crossed mutable-borrow currents on `R`, under `hbp` (`Env.arlBot_liveP_recheck`, packaged by
    `Env.ActWrapStep.of_arlWrapM`). -/
theorem Env.ActWrapStep.of_arlBot_liveP {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value} {R : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {A : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hτR : BC.Ty.StructAt τ_f (PathElems.toBCS R) (.bot A))
    (hbp : BC.Ty.BotPromisesAlong D A v.toBC (PathElems.toBCS R))
    (hnc : ∀ (P₁ P₂ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
      (σ_0 σ : BC.Ty) (u : Value), R = P₁ ++ .deref :: P₂ →
      ¬ Read v P₁ (.mutBorrow ℓ' α₀' α' σ_0 σ u)) :
    ∃ out, Write root (Q ++ .loan :: .loan :: R)
        (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) A) out ∧
      Env.ActWrapStep D Δ Γ i Ω (Ω.update i out) := by
  obtain ⟨v', hwv⟩ := read_write_exists hrM (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) A)
  obtain ⟨⟨Α₁, ins₁, hfM⟩, hcA, hwA, hre⟩ :=
    Env.arlBot_liveP_recheck hwf hget hQ hrK hR hrM hτR hbp hwv hnc
  exact Env.ActWrapStep.of_arlWrapM hwf hhw hget hQ hrK hR hrM hwv hfM hcA hwA hre

end BorrowCheck.LLBCA

end
