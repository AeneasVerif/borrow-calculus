module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCascade
public import BorrowCheck.LLBCA.Proofs.Sim.Overwritable
public import BorrowCheck.BC.Proofs.BotRegion

/-!
# The WRAP arm at an activated reserved loan, from the ARL `⊥` situation (R27.13 §1 item 1)

`reports/bc3-inv-exitlive-arl.md` §3.3 (crate ARL3), §5. The situation: an activated reserved
loan `u = ARL(a, τ_p₁, τ_c₁, β, τ_f, FML(γ, v))` at a folded spine of a named binding, whose
given-back value `v` holds `M = MB(ℓ, α₀, α, τ_p_0, τ_p, w)` at a structural path `R`, while
`u`'s future type `τ_f` has a `⊥ A` exactly at `M`'s image (`BC.Ty.StructAt τ_f R (⊥ A)`), and
`β` (the activated borrow's lifetime, ended at the give-back) is dead.

`Env.ActWrapStep.of_arlBot` builds the WRAP `⊥(some M) A` at `M` (`Env.ActWrapStep`) and derives
every premise from the well-formedness of the environment (`Env.WellFormedAndLive`) and
`hidden_wf` (`Env.HiddenWf`, for the dead anchors of `M`'s content):
* `M`'s LLBCα forgettability (Subtype-Bot) from the BC Subtype-Bot that the re-check
  `toBC(FML(γ, v)) ≤ mut_loan β τ_f` (`u`'s well-formedness) uses at `M`'s image: its BC premise
  `forget_BC(&α mut (τ_p | toBC w))` is Forgettable-MutableBorrow's, i.e. `M`'s killed form
  `kill(Γ^Ω, α) ⊢ toBC w ≤ τ_p` together with the BC forgettability of `toBC w`, which transports
  back to LLBCα (`Forgettable.of_toBC`; the content is inside an indirection, where the index is
  inert);
* the compatibility `toBC M ~ A` from the same Subtype-Bot;
* the new re-check by Subtype-Bot-Bot at the `⊥` (`BC.SubtypeTF.replaceBot`).

No premise is an LLBCα-only fact that BC does not guarantee: the only BC facts used are `u`'s
re-check and `τ_f`'s well-formedness, both in `u`'s well-formedness. The trans-free inversion of
the re-check through the fake mutable loan is `BC.SubtypeTF.mutLoan_botAt_inv`.

Proof-side; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### The re-check through the given-back loan -/

/-- A structural path to a `⊥` either is empty (the node is the `⊥`) or starts at a structural
    head. -/
theorem structAt_bot_cases {τ A : BC.Ty} {R : BC.PathElems}
    (h : BC.Ty.StructAt τ R (.bot A)) : τ = .bot A ∨ τ.StructHead := by
  cases h with
  | nil => exact .inl rfl
  | box _ => exact .inr trivial
  | tuple _ _ => exact .inr trivial
  | cons _ _ => exact .inr trivial
  | mutBorrow _ => exact .inr trivial

/-- A structural head below a dead mutable loan type: `σ ≤ mut_loan β τ` with `β` dead gives
    `σ ≤ τ` (Subtype-MutableLoan-Right, or -RightForget with `kill(Γ, β) = Γ`). -/
theorem BC.SubtypeTF.structHead_mutLoan_inv {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {σ τ : BC.Ty} {β : Option Lifetime}
    (h : BC.SubtypeTF D Δ Γ Α σ (.mutLoan β τ)) (hβ : BC.LftDead Γ β) (hσ : σ.StructHead) :
    BC.SubtypeTF D Δ Γ Α σ τ := by
  cases h with
  | refl he => subst he; simp [BC.Ty.StructHead] at hσ
  | mutLoanRightForget h0 h1 hsub _ =>
      subst h0
      simp only [BC.Ty.mutLoan.injEq] at h1
      obtain ⟨e, rfl⟩ := h1
      have e' := congrArg BC.LftVar.toFree? e
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e'
      subst e'
      rwa [BC.LftCtx.kill_eq_of_dead hβ] at hsub
  | mutLoanRight h0 h1 hsub =>
      subst h0
      simp only [BC.Ty.mutLoan.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      exact hsub
  | mutLoanDeadLeft h0 => subst h0; simp [BC.Ty.StructHead] at hσ
  | shrLoanDeadLeft h0 => subst h0; simp [BC.Ty.StructHead] at hσ
  | shrLoanSubsumed h0 => subst h0; simp [BC.Ty.StructHead] at hσ
  | symbolicLeft h0 => subst h0; simp [BC.Ty.StructHead] at hσ
  | resLoanLeft h0 => subst h0; simp [BC.Ty.StructHead] at hσ
  | resBorrowLeft h0 => subst h0; simp [BC.Ty.StructHead] at hσ
  | mutLoan h0 => subst h0; exact hσ.elim
  | literalValue h0 => subst h0; exact hσ.elim
  | _ => simp_all [BC.Ty.StructHead]

/-- A mutable loan type below a structural head or a `⊥`: `mut_loan γ σ ≤ τ` gives `γ` dead
    and `σ ≤ τ` (Subtype-MutableLoan-Dead-Left; at a `⊥`, Subtype-Bot, whose forgettability of
    the loan is that of its content with `γ` dead). -/
theorem BC.SubtypeTF.mutLoan_structHead_inv {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {σ τ : BC.Ty} {γ : Option Lifetime} (hD : D.WellFormed)
    (h : BC.SubtypeTF D Δ Γ Α (.mutLoan γ σ) τ)
    (hwf : (BC.Ty.mutLoan γ σ).WellFormed D Δ)
    (hτ : (∃ A, τ = .bot A) ∨ τ.StructHead) :
    BC.LftDead Γ γ ∧ BC.SubtypeTF D Δ Γ Α σ τ := by
  cases h with
  | refl he =>
      subst he
      rcases hτ with ⟨A, hA⟩ | hτ
      · cases hA
      · exact hτ.elim
  | mutLoanDeadLeft h0 h1 hd hsub =>
      subst h1
      simp only [BC.Ty.mutLoan.injEq] at h0
      obtain ⟨e, rfl⟩ := h0
      have e' := congrArg BC.LftVar.toFree? e
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e'
      subst e'
      exact ⟨hd, hsub⟩
  | bot h0 h1 hf hc hwA =>
      subst h0 h1
      have hh := hf.forgetHead hD hwf
      simp only [BC.ForgetHead, BC.LftVar.toFree?_bind_free, Bool.false_eq_true, false_or] at hh
      obtain ⟨hd, hfσ, -⟩ := hh
      exact ⟨hd, .bot rfl rfl hfσ (.trans hc (.mutLoan rfl (.reflOld rfl))) hwA⟩
  | mutLoan _ h1 =>
      subst h1
      rcases hτ with ⟨A, hA⟩ | hτ
      · cases hA
      · exact hτ.elim
  | mutLoanRight _ h1 =>
      subst h1
      rcases hτ with ⟨A, hA⟩ | hτ
      · cases hA
      · exact hτ.elim
  | mutLoanRightForget _ h1 =>
      subst h1
      rcases hτ with ⟨A, hA⟩ | hτ
      · cases hA
      · exact hτ.elim
  | shrLoanRight =>
      subst_vars
      rcases hτ with ⟨A, hA⟩ | hτ
      · cases hA
      · exact hτ.elim
  | resLoanRight =>
      subst_vars
      rcases hτ with ⟨A, hA⟩ | hτ
      · cases hA
      · exact hτ.elim
  | resBorrowRight =>
      subst_vars
      rcases hτ with ⟨A, hA⟩ | hτ
      · cases hA
      · exact hτ.elim
  | mutBorrowDeadRight h1 hd hf hpc hc =>
      have hh := hf.forgetHead hD hwf
      simp only [BC.ForgetHead, BC.LftVar.toFree?_bind_free, Bool.false_eq_true, false_or] at hh
      exact ⟨hh.1, .mutBorrowDeadRight h1 hd hh.2.1 hpc (BC.Compat.mutLoan_left hc)⟩
  | shrBorrowDeadRight h1 hd hf hc =>
      have hh := hf.forgetHead hD hwf
      simp only [BC.ForgetHead, BC.LftVar.toFree?_bind_free, Bool.false_eq_true, false_or] at hh
      exact ⟨hh.1, .shrBorrowDeadRight h1 hd hh.2.1 (BC.Compat.mutLoan_left hc)⟩
  | _ => simp_all

/-- **The trans-free re-check through a given-back loan** (`reports/bc3-inv-exitlive-arl.md` §3):
    `mut_loan γ σ ≤ mut_loan β τ_f` with `β` dead, `σ` a structural head and `τ_f` a structural
    head or a `⊥`, is the congruence: `γ ≤ β` and `σ ≤ τ_f` at the same index. -/
theorem BC.SubtypeTF.mutLoan_botAt_inv {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {σ τ_f : BC.Ty} {γ β : Option Lifetime} (hD : D.WellFormed)
    (h : BC.SubtypeTF D Δ Γ Α (.mutLoan γ σ) (.mutLoan β τ_f))
    (hwf : (BC.Ty.mutLoan γ σ).WellFormed D Δ)
    (hβ : BC.LftDead Γ β) (hσ : σ.StructHead) (hτ : (∃ A, τ_f = .bot A) ∨ τ_f.StructHead) :
    BC.LftLe Γ γ β ∧ BC.SubtypeTF D Δ Γ Α σ τ_f := by
  cases h with
  | refl he =>
      simp only [BC.Ty.mutLoan.injEq] at he
      obtain ⟨e, rfl⟩ := he
      have e' := congrArg BC.LftVar.toFree? e
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e'
      subst e'
      exact ⟨BC.LftLe.reflOld rfl, .refl rfl⟩
  | mutLoan h0 h1 hle hsub =>
      simp only [BC.Ty.mutLoan.injEq] at h0 h1
      obtain ⟨e0, rfl⟩ := h0
      obtain ⟨e1, rfl⟩ := h1
      have e0' := congrArg BC.LftVar.toFree? e0
      have e1' := congrArg BC.LftVar.toFree? e1
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e0' e1'
      subst e0' e1'
      exact ⟨hle, hsub⟩
  | mutLoanDeadLeft h0 h1 hd hsub =>
      subst h1
      simp only [BC.Ty.mutLoan.injEq] at h0
      obtain ⟨e, rfl⟩ := h0
      have e' := congrArg BC.LftVar.toFree? e
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e'
      subst e'
      exact ⟨.deadLe hd, BC.SubtypeTF.structHead_mutLoan_inv hsub hβ hσ⟩
  | mutLoanRightForget h0 h1 hsub _ =>
      subst h0
      simp only [BC.Ty.mutLoan.injEq] at h1
      obtain ⟨e, rfl⟩ := h1
      have e' := congrArg BC.LftVar.toFree? e
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e'
      subst e'
      rw [BC.LftCtx.kill_eq_of_dead hβ] at hsub
      obtain ⟨hd, hs⟩ := BC.SubtypeTF.mutLoan_structHead_inv hD hsub hwf hτ
      exact ⟨.deadLe hd, hs⟩
  | mutLoanRight h0 h1 hsub =>
      subst h0
      simp only [BC.Ty.mutLoan.injEq] at h1
      obtain ⟨-, rfl⟩ := h1
      obtain ⟨hd, hs⟩ := BC.SubtypeTF.mutLoan_structHead_inv hD hsub hwf hτ
      exact ⟨.deadLe hd, hs⟩
  | _ => simp_all

/-- A mutable borrow type below a `⊥` (trans-free): Subtype-Bot, with its premises. -/
theorem BC.SubtypeTF.bot_inv_mutBorrow {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {β : Option Lifetime} {p c A : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow β p c) (.bot A)) :
    BC.Forgettable D Δ Γ Α false (.mutBorrow β p c) ∧ BC.Compat D A (.mutBorrow β p c) ∧
      A.WellFormed D Δ := by
  cases h with
  | refl he => cases he
  | bot h0 h1 hf hc hwA =>
      subst h0
      simp only [BC.Ty.bot.injEq] at h1
      subst h1
      exact ⟨hf, hc, hwA⟩
  | _ => simp_all

/-! ### The WRAP at an activated reserved loan, from the `⊥` situation -/

/-- **The activated WRAP exists in the ARL `⊥` situation, with every premise derived**
    (R27.13 §1 item 1; `reports/bc3-inv-exitlive-arl.md` §3.3, §5): the activated reserved loan
    `u = ARL(a, τ_p₁, τ_c₁, β, τ_f, FML(γ, v))` is read along a folded spine of a named binding,
    the given-back value `v` holds `M = MB(ℓ, α₀, α, τ_p_0, τ_p, w)` at a structural path `R`,
    `τ_f` has a `⊥ A` at `M`'s image and `β` is dead. Then `⊥(some M) A` written at `M` is an
    `Env.ActWrapStep`. The premises come from the environment's well-formedness
    (`Env.WellFormedAndLive`) and `hidden_wf` (`Env.HiddenWf`: the anchors along the `⊥`-free path
    to `M`'s content are dead, `Read.anchorsDead_of_binding`):
    * `u`'s re-check `toBC(FML(γ, v)) ≤ mut_loan β τ_f` is the congruence
      (`BC.SubtypeTF.mutLoan_botAt_inv`), so `toBC v ≤ τ_f` and `γ ≤ β`;
    * at `M`'s image the derivation is Subtype-Bot (`BC.SubtypeTF.at_bot`,
      `BC.SubtypeTF.bot_inv_mutBorrow`): BC `forget(&α mut (τ_p | toBC w))` and `A ~ toBC M`;
    * BC Forgettable-MutableBorrow gives `M`'s killed form and the BC forgettability of `toBC w`
      (inside an indirection), which transports to LLBCα (`Forgettable.of_toBC`), so LLBCα
      Forgettable-MutableBorrow holds at any index;
    * the new re-check is Subtype-Bot-Bot at the `⊥` (`BC.SubtypeTF.replaceBot_wrp`) under the
      Subtype-MutableLoan congruence; at a mutable borrow crossed by `R` and related to `τ_f` only
      by Subtype-MutableBorrow-Dead-Right this needs the crossing fact `hbp` (every borrow crossed
      by `R` in `toBC v` has a `⊥` in its promise at the image of the rest of `R`, as in
      `Env.ActWrapStep.of_arlBot_liveP`; `reports/bc3-inv-deadright.md` #18).

    The hypothesis `hβ` is the given-back situation: the content of an activated reserved loan is
    a fake mutable loan only after `ReorgEnd-MutableBorrow-Kill` of the activated borrow, which
    needs `β` dead; afterwards `β` is dead or renamed to `∅` (`reports/bc3-inv-exitlive-arl.md`
    §3: with a live `β` the content is the activation's leaf loan, and `M` cannot be below it). -/
theorem Env.ActWrapStep.of_arlBot {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value} {R : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {A : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hτR : BC.Ty.StructAt τ_f (PathElems.toBCS R) (.bot A))
    (hβ : BC.LftDead (Env.hctx Γ Ω) β)
    (hbp : BC.Ty.BotPromisesAlong D A v.toBC (PathElems.toBCS R))
    (hnc : ∀ (P₁ P₂ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
      (σ_0 σ : BC.Ty) (u : Value), R = P₁ ++ .deref :: P₂ →
      ¬ Read v P₁ (.mutBorrow ℓ' α₀' α' σ_0 σ u)) :
    ∃ out, Write root (Q ++ .loan :: .loan :: R)
        (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) A) out ∧
      Env.ActWrapStep D Δ Γ i Ω (Ω.update i out) ∧
      HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w τ_p ∧ BC.LftLe (Env.hctx Γ Ω) α (some α₀) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfR := hwf.bindingsWf _ hmem
  have hwfK : (Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK hwfR hQ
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
  -- `M`'s well-formedness
  have hnwf : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (.fakeMutLoan γ v)
        (.loan :: R)) :=
    Value.WellFormed.read_at_spine hrc hwfc (Value.LoanSpineAlong.foldedSpine _ hcP)
  -- the re-check, inverted
  have hwfσc : (Value.fakeMutLoan γ v).toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  have htf := BC.Subtype.toTransFree hD hwfσc hty
  simp only [Value.toBC] at htf hwfσc
  have hσR := Read.structAt_toBC hrM hR
  simp only [Value.toBC] at hσR
  have hσ : v.toBC.StructHead := hσR.structHead trivial
  have hτ : (∃ A', τ_f = .bot A') ∨ τ_f.StructHead := by
    rcases structAt_bot_cases hτR with h | h
    · exact .inl ⟨A, h⟩
    · exact .inr h
  obtain ⟨hle, hsub⟩ := BC.SubtypeTF.mutLoan_botAt_inv hD htf hwfσc hβ hσ hτ
  have hτfwf : τ_f.WellFormed D Δ.toBC := (BC.Ty.WellFormed.resLoan_iff.mp hbcwf).2.2.2.2.1
  have hb := BC.SubtypeTF.at_bot_alpha_noCross hσR (BC.Ty.WellFormed.mutLoan_iff.mp hwfσc).1
    hsub hτR (Value.StructAlong.noCross_toBC hR (List.append_nil _).symm hnc)
  obtain ⟨hfBC, hcA, hwA⟩ := BC.SubtypeTF.bot_inv_mutBorrow hb
  -- `M`'s LLBCα forgettability: Forgettable-MutableBorrow from BC's
  have hwM : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC :=
    (hnwf.weak hD).toBCWF
  simp only [Value.toBC] at hwM
  obtain ⟨hkill, hfw⟩ := BC.Forgettable.mutBorrow_inv hD hwM hfBC
  have hrw : Read root (Q ++ .loan :: .loan :: R ++ [.deref]) w := by
    have h := hrAll.append (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩ :
      Read (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) [.deref] w)
    simpa using h
  have hEw : EnvRead Ω ⟨i, Q ++ .loan :: .loan :: R ++ [.deref]⟩ w := .base hl hrw
  have hal : w.AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrw
  have hHL : w.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEw.hidden_subset η hη))
  have hbQ : PathElem.bot ∉ Q := hQ.bot_not_mem
  have hbR : PathElem.bot ∉ R :=
    (Value.LoanSpineAlong.foldedSpine (act := false) R (Value.StructAlong.loanSpine R hR)).bot_not_mem
  have hbot : PathElem.bot ∉ Q ++ .loan :: .loan :: R ++ [.deref] := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, List.not_mem_nil,
      or_false, not_or]
    exact ⟨hbQ, hbR⟩
  have hanc : w.AnchorsDead (Env.hctx Γ Ω) := Read.anchorsDead_of_binding hhw hmem hrw hbot
  have hwfw := hnwf.2.2.2.1
  have hfwL := Forgettable.of_toBC hD hwfw hal rfl hfw.change_alpha_inside hHL hanc
  have hforg : Forgettable D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (.fakeMutLoan γ v)
        (.loan :: R)) false (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    .mutBorrow rfl hkill hfwL.change_alpha_inside
  -- the compatibility and the new re-check (Subtype-Bot-Bot under the loan congruence)
  have hcomp : CompatType D (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) A := by
    unfold CompatType
    simp only [Value.toBC]
    exact .symm hcA
  have hrep := Write.toBC_replaceAt_struct R hR hrM hwv
  simp only [Value.toBC] at hrep
  have hnew := BC.SubtypeTF.replaceBot_wrp hD (.symm (.bot rfl (.reflOld rfl))) hcA.symm hrep
    (BC.Ty.WellFormed.mutLoan_iff.mp hwfσc).1 hsub hτfwf hτR fun _ => hbp
  have hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (Value.fakeMutLoan γ v').toBC (.mutLoan β τ_f) := by
    simp only [Value.toBC]
    exact (BC.SubtypeTF.mutLoan rfl rfl hle hnew).toSubtype
  exact ⟨out, hwAll, ⟨x, root, out, Q, _, _, _, _, .loan :: R, _, A, hget, hQ, hrK, hwK, rfl, rfl,
    hwfK, hcP, hrc, hwP, hnwf, hforg, hcomp, hwA, hre, rfl⟩, hkill, hnwf.1⟩

/-! ### The dead / `∅`-region case: `M`'s full form from BC `endable` (task 3)

`reports/bc3-inv-exitlive-arl.md` §3.2. When `M`'s component of `τ_f` is `&b mut (τ'_p | τ'_c)`
with `b` dead or `∅`, ActNorm through `u` applies, and NORMed `M`'s full form
`Γ^Ω ⊢ toBC w ≤ τ_p` comes from the BC `endable` check of the End (`Run.lean:600`, `hallEnd`):
`endable(res_loan(…, τ_f)) ⊇ endable(τ_f)`, `endable` descends structurally to
`&b mut (τ'_p | τ'_c)`, whose clause is `τ'_c ≤ τ'_p` for dead `b`. With `M`'s typing at its image,
`toBC w ≤ τ'_c ≤ τ'_p ≤ τ_p`. -/

/-- BC `endable` descends along structural paths (Endable-Box, -Tuple, -Cons, and the
    unconditional recursion of Endable-MutableBorrow into the current type). -/
theorem endable_structAt {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} :
    ∀ {τ u : BC.Ty} {R : BC.PathElems}, BC.Ty.StructAt τ R u → τ.Endable D Δ Γ →
      u.Endable D Δ Γ := by
  intro τ u R h
  induction h with
  | nil => exact id
  | box _ ih =>
      intro he
      cases he with
      | box hv hi => cases hv; exact ih hi
      | _ => simp_all
  | tuple hget _ ih =>
      intro he
      cases he with
      | tuple hv hall =>
          cases hv
          obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp hget
          exact ih (e ▸ hall _ hi)
      | _ => simp_all
  | cons hget _ ih =>
      intro he
      cases he with
      | cons hv hall =>
          simp only [BC.Ty.cons.injEq] at hv
          obtain ⟨-, -, -, rfl⟩ := hv
          obtain ⟨hi, e⟩ := List.getElem?_eq_some_iff.mp hget
          exact ih (e ▸ hall _ hi)
      | _ => simp_all
  | mutBorrow _ ih =>
      intro he
      cases he with
      | mutBorrow hv _ hc =>
          simp only [BC.Ty.mutBorrow.injEq] at hv
          obtain ⟨-, -, rfl⟩ := hv
          exact ih hc
      | _ => simp_all

/-- BC `endable` of a visible LLBCα node: it descends from a named root's BC view along a
    visible path (each visible child's BC view is a child of the parent's BC view on which
    `endable` recurses: tuple and constructor fields, box, mutable-borrow currents, the
    contents of visible loans and of reserved loans, the branch of a conditional). -/
theorem Value.endable_visibleChildAt {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {v c : Value} {e : PathElem} (h : v.visibleChildAt e = some c)
    (he : v.toBC.Endable D Δ Γ) : c.toBC.Endable D Δ Γ := by
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.visibleChildAt] at h
          simp only [Value.toBC] at he
          cases he with
          | tuple hv hall =>
              cases hv
              obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
              have := hall i (by simpa using hi)
              simpa using this
          | _ => simp_all
      | _ => simp [Value.visibleChildAt] at h
  | mutBorrow =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp only [Value.toBC] at he
          cases he with
          | mutBorrow hv _ hc =>
              simp only [BC.Ty.mutBorrow.injEq] at hv
              obtain ⟨-, -, rfl⟩ := hv
              exact hc
          | _ => simp_all
      | _ => simp [Value.visibleChildAt] at h
  | fakeMutLoan =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp only [Value.toBC] at he
          cases he with
          | mutLoan hv hc =>
              simp only [BC.Ty.mutLoan.injEq] at hv
              obtain ⟨-, rfl⟩ := hv
              exact hc
          | _ => simp_all
      | _ => simp [Value.visibleChildAt] at h
  | shrLoan vis =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          cases vis with
          | true =>
              simp only [Value.toBC] at he
              cases he with
              | shrLoan hv hc =>
                  simp only [BC.Ty.shrLoan.injEq] at hv
                  obtain ⟨-, rfl⟩ := hv
                  exact hc
              | _ => simp_all
          | false => simpa only [Value.toBC] using he
      | _ => simp [Value.visibleChildAt] at h
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at h
              subst h
              simp only [Value.toBC] at he
              cases he with
              | resLoan hv hc _ _ =>
                  simp only [BC.Ty.resLoan.injEq] at hv
                  obtain ⟨-, -, rfl, -, -⟩ := hv
                  exact hc
              | _ => simp_all
          | _ => simp [Value.visibleChildAt] at h
      | false =>
          cases e with
          | _ => simp [Value.visibleChildAt] at h
  | box =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp only [Value.toBC] at he
          cases he with
          | box hv hc => cases hv; exact hc
          | _ => simp_all
      | _ => simp [Value.visibleChildAt] at h
  | adt T n cons αs τs vs ηs ζ φ =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              simp only [Value.visibleChildAt] at h
              simp only [Value.toBC] at he
              cases he with
              | cons hv hall =>
                  simp only [BC.Ty.cons.injEq] at hv
                  obtain ⟨-, -, -, rfl⟩ := hv
                  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
                  have := hall i (by simpa using hi)
                  simpa using this
              | _ => simp_all
          | _ => simp [Value.visibleChildAt] at h
      | false =>
          cases e with
          | _ => simp [Value.visibleChildAt] at h
  | ifThenElse s b w τ_i_0 τ =>
      cases e with
      | ifThenElse =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          cases b with
          | true =>
              simp only [Value.toBC, if_true] at he
              cases he with
              | ifThenElse hv h0 _ =>
                  simp only [BC.Ty.ifThenElse.injEq] at hv
                  obtain ⟨-, rfl, -⟩ := hv
                  exact h0
              | _ => simp_all
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, if_false] at he
              cases he with
              | ifThenElse hv _ h1 =>
                  simp only [BC.Ty.ifThenElse.injEq] at hv
                  obtain ⟨-, -, rfl⟩ := hv
                  exact h1
              | _ => simp_all
      | _ => simp [Value.visibleChildAt] at h
  | variants T n τs vs V =>
      cases e with
      | field i =>
          simp only [Value.visibleChildAt] at h
          split at h
          · rename_i hn
            simp only [Value.toBC] at he
            cases he with
            | variants hv hall =>
                cases hv
                obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp h
                have := hall n (vs.map Value.toBC) (BC.Variants.lookup_set_self hn) i
                  (by simpa using hi)
                simpa using this
            | _ => simp_all
          · cases h
      | _ => simp [Value.visibleChildAt] at h
  | _ =>
      cases e with
      | _ => simp [Value.visibleChildAt] at h

/-- `Value.endable_visibleChildAt` along a visible path. -/
theorem Read.endable_visible {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {v r : Value}
    {P : PathElems} (h : Read v P r) (hv : v.VisibleAlong P) (he : v.toBC.Endable D Δ Γ) :
    r.toBC.Endable D Δ Γ := by
  induction P generalizing v with
  | nil =>
      cases Read.det h (.base rfl rfl)
      exact he
  | cons e P ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp h
      obtain ⟨c', hc', hv'⟩ := Value.visibleAlong_cons.mp hv
      obtain rfl : c' = c :=
        Option.some.inj ((Value.childAt_of_visibleChildAt hc').symm.trans hc)
      exact ih hcr hv' (Value.endable_visibleChildAt hc' he)

/-- **The threaded `endable` reaches `u`'s future type** (`Run.lean:600`'s `hallEnd`): an
    activated reserved loan at a visible path of a named binding of the current frame has its
    future type `τ_f` endable (Endable-ReservedLoan on its header, the node's BC view). -/
theorem Env.endable_arl_future {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hend : BC.Env.Endable D Δ.toBC Γ Ω.toBC) {x : String} {root : Value} {Q : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {c : Value}
    (hroot : (x, root.toBC) ∈ Ω.toBC.bindings) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c)) :
    τ_f.Endable D Δ.toBC Γ := by
  have hu := hrK.endable_visible hvis (hend _ _ hroot)
  simp only [Value.toBC] at hu
  cases hu with
  | resLoan hv _ hf _ =>
      simp only [BC.Ty.resLoan.injEq] at hv
      obtain ⟨-, -, -, -, rfl⟩ := hv
      exact hf
  | _ => simp_all

/-- The clause of Endable-MutableBorrow at a dead region. -/
theorem endable_mutBorrow_dead {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {b : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (h : (BC.Ty.mutBorrow b τ'_p τ'_c).Endable D Δ Γ) (hb : BC.LftDead Γ b) :
    BC.Subtype D Δ Γ ∅ τ'_c τ'_p := by
  cases h with
  | mutBorrow hv hd _ =>
      simp only [BC.Ty.mutBorrow.injEq] at hv
      obtain ⟨e, rfl, rfl⟩ := hv
      have e' := congrArg BC.LftVar.toFree? e
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e'
      subst e'
      exact hd hb
  | _ => simp_all

/-- **`toBC w ≤ τ'_c ≤ τ'_p ≤ τ_p`: the full form of `M` at a dead or `∅` region of `τ_f`**
    (`reports/bc3-inv-exitlive-arl.md` §3.2, task 3): if `M = MB(…, some α, …, τ_p, w)` is typed
    against `&b mut (τ'_p | τ'_c)` (its image in `u`'s future type, at the index `Α` of its
    position), `b` is dead, the index's filter below `α` is dead (for a hidden unprotected `α`
    and a hidden-free index, `Env.filterLe_hiddenUnprot_dead`), and `&b mut (τ'_p | τ'_c)` is
    endable (from the threaded BC `endable`: `Env.endable_arl_future`, `endable_structAt`,
    moved to `Γ^Ω` by `BC.Ty.Endable.hctx_of_not_mem`), then `Θ ⊢ w : τ_p` at index `∅`:
    `toBC w ≤ τ'_c` (Subtype-MutableBorrow, current, moved to `∅`), `τ'_c ≤ τ'_p` (Endable at the
    dead `b`), `τ'_p ≤ τ_p` (Subtype-MutableBorrow, promise, contravariant). Round m3 (W-DR,
    `reports/bc3-atk-fnorm.md`): when `M` is related to the image only by
    Subtype-MutableBorrow-Dead-Right the full form is FALSE in reachable states (CEX-N; the former
    residue `BC.Forgettable.mutBorrow_deadRight_content_residue`, #19, deleted); that outcome
    returns the data of the WRAP-DR step instead (`M`'s image forgettable, compatible with the
    image). -/
theorem HasType.full_of_endable_deadRegion {D : BC.DeclCtx} {Δ : TyVarCtx} {Θ : BC.LftCtx}
    {Α : BC.LftSet} {α : Lifetime} {τ_p : BC.Ty} {w : Value} {b : Option Lifetime}
    {τ'_p τ'_c : BC.Ty}
    (hM : BC.SubtypeTF D Δ.toBC Θ Α (.mutBorrow (some α) τ_p w.toBC)
      (.mutBorrow b τ'_p τ'_c))
    (hfilt : ∀ γ ∈ BC.LftSet.filterLe Θ (some α) Α, BC.LftDead Θ γ)
    (hend : (BC.Ty.mutBorrow b τ'_p τ'_c).Endable D Δ.toBC Θ) (hb : BC.LftDead Θ b) :
    HasType D Δ Θ ∅ w τ_p ∨
      (BC.Forgettable D Δ.toBC Θ Α false (.mutBorrow (some α) τ_p w.toBC) ∧
        BC.Compat D (.mutBorrow (some α) τ_p w.toBC) (.mutBorrow b τ'_p τ'_c)) := by
  have hcp := endable_mutBorrow_dead hend hb
  unfold HasType
  cases hM with
  | refl he =>
      simp only [BC.Ty.mutBorrow.injEq] at he
      obtain ⟨-, rfl, rfl⟩ := he
      exact .inl hcp
  | mutBorrow h0 h1 _ hp hc _ =>
      simp only [BC.Ty.mutBorrow.injEq] at h0 h1
      obtain ⟨e0, rfl, rfl⟩ := h0
      obtain ⟨-, rfl, rfl⟩ := h1
      have e0' := congrArg BC.LftVar.toFree? e0
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e0'
      subst e0'
      have hc' := (hc.retarget_alpha (Α' := ∅) fun γ hγ => .inl (hfilt γ hγ)).toSubtype
      exact .inl (BC.Subtype.trans (BC.Subtype.trans hc' hcp) hp.toSubtype)
  | mutBorrowDeadRight h1 _ hf _ hc =>
      exact .inr ⟨hf, by rw [h1]; exact hc⟩
  | _ => simp_all

/-- **The WRAP arm's outcome** (R27.13 §1 item 1, the "wrapped" disjunct of the walk, cascade
    and step conclusions): in the ARL `⊥` situation of `Env.ActWrapStep.of_arlBot`, one activated
    WRAP is a `Reorg` in `Γ` keeping the structural invariants, the BC view, the hidden lifetimes
    and the anchor pairs, decreasing the measure, after which `M` sits at
    `π_M = ⟨i, Q ++ loan :: loan :: R ++ [⊥]⟩` and
    * every position at or below `π_M` is header-less, not IFNH and not pinnable (so it leaves
      L7.2 and FKS's full-form clause);
    * `M` keeps its killed forms, at its current lifetime and at its initial one (FKS's
      `kill(α₀)` shape, `HasType.kill_le`). -/
theorem Env.ActWrapStep.of_arlBot_outcome {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hacyc : Ω.BorrowDepAcyclic) (hcc : Ω.ClosedCycles) {i : Nat} {x : String}
    {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value} {R : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {A : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hτR : BC.Ty.StructAt τ_f (PathElems.toBCS R) (.bot A))
    (hβ : BC.LftDead (Env.hctx Γ Ω) β)
    (hbp : BC.Ty.BotPromisesAlong D A v.toBC (PathElems.toBCS R))
    (hnc : ∀ (P₁ P₂ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
      (σ_0 σ : BC.Ty) (u : Value), R = P₁ ++ .deref :: P₂ →
      ¬ Read v P₁ (.mutBorrow ℓ' α₀' α' σ_0 σ u)) :
    ∃ Ω', Env.ActWrapStep D Δ Γ i Ω Ω' ∧ Reorg D Δ Γ Ω Γ Ω' ∧
      Env.WellFormedAndLive D Δ Γ Ω' ∧ Ω'.BorrowDepAcyclic ∧ Ω'.ClosedCycles ∧
      Ω'.toBC = Ω.toBC ∧ Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors ∧
      Ω'.openMbCount < Ω.openMbCount ∧
      EnvRead Ω' ⟨i, Q ++ .loan :: .loan :: R ++ [.bot]⟩ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      (∀ S : PathElems,
        (∀ β' P' C', ¬ Ω'.BCHeaderAt D ⟨i, Q ++ .loan :: .loan :: R ++ .bot :: S⟩ β' P' C') ∧
        (∀ η, ¬ Ω'.InsideFoldedNotHiding ⟨i, Q ++ .loan :: .loan :: R ++ .bot :: S⟩ η) ∧
        (∀ η, ¬ Ω'.PinnablePath η ⟨i, Q ++ .loan :: .loan :: R ++ .bot :: S⟩)) ∧
      HasType D Δ ((Env.hctx Γ Ω').killOpt α) ∅ w τ_p ∧
      HasType D Δ ((Env.hctx Γ Ω').killOpt (some α₀)) ∅ w τ_p := by
  obtain ⟨out, hwAll, hstep, hkill, hle⟩ :=
    Env.ActWrapStep.of_arlBot hwf hhw hget hQ hrK hR hrM hτR hβ hbp hnc
  obtain ⟨hr, hwf', hacyc', hcc', hto, hb, hh, ha⟩ := hstep.reorg hwf hhw hacyc hcc
  have hΓ := hb.hctx_eq
  have hget' : (Ω.update i out).bindings[i]? = some (.named x, out) := by
    rw [Env.bindings_update Ω i out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hl' : (Ω.update i out).lookup i = some out := by simp [Env.lookup, hget']
  have hro : Read out (Q ++ .loan :: .loan :: R)
      (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) A) := Write.readback hwAll
  have hrn : Read out (Q ++ .loan :: .loan :: R ++ [.bot]) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hro.append (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
  have hbQ : PathElem.bot ∉ Q := hQ.bot_not_mem
  have hbR : PathElem.bot ∉ R :=
    (Value.LoanSpineAlong.foldedSpine (act := false) R (Value.StructAlong.loanSpine R hR)).bot_not_mem
  have hrAll : Read root (Q ++ .loan :: .loan :: R) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨v, rfl, hrM⟩⟩)
  have hbot : PathElem.bot ∉ Q ++ .loan :: .loan :: R := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hbQ, hbR⟩
  have hlt : (Ω.update i out).openMbCount < Ω.openMbCount :=
    Env.openMbCount_update_lt hget
      (Write.openMbCount_wrap_lt (R := []) hwAll hrAll hbot
        ((Value.FoldedSpineAlong.noVml hQ).append hrK
          (Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by cases he) rfl
            (Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by cases he) rfl
              (Value.StructAlong.noVml hR))))
        (.base rfl rfl) (by simp) Value.NoVmlAlong.nil)
  refine ⟨Ω.update i out, hstep, hr, hwf', hacyc', hcc', hto, hh, ha, hlt, .base hl' hrn,
    fun S => ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · exact Env.BCHeaderless.of_bot_mem (by simp)
  · exact fun η => Env.not_insideFoldedNotHiding_of_bot_mem (by simp)
  · intro η
    have := Env.not_pinnablePath_of_wrap (α₀ := η) (S := S) hget' hro
    simpa using this
  · rw [hΓ]; exact hkill
  · rw [hΓ]; exact HasType.kill_le hkill hle

/-! ### R17.1 case (A) below an activated reserved loan: the fold-field WRAP (task 4)

`reports/bc3-w3-wrap-arm.md` §Checkpoint 2. When `M` sits in the field of a folded value `K`
(unanchored) whose declared field type has `⊥ A` at `M`'s position (R17.1 (A)), and `M`'s path
crosses an activated reserved loan above `K` (so `M` is neither IFNH nor revealable and FKS gives
only its killed form), a live reborrow below a `⊥` makes NORM-at-depth (whose field re-check at
the `⊥` is `M`'s full form) and PIN impossible, as in ARL3 (crate `W3WScratch2`). The repair is
the same arm through the folded field: `Env.WrapStepAtDepthF` (already a `Reorg-Subtype`,
`Env.WrapStepAtDepthF.reorg`), whose Forgettable premise is `M`'s killed form, read from `K`'s
field typing by Subtype-Bot. -/

/-- **LLBCα Forgettable-MutableBorrow from BC's** (`Forgettable.of_toBC` on the content, inside
    an indirection where the index is inert): `M`'s killed form plus the BC forgettability of its
    content suffice, at any index. -/
theorem Forgettable.mutBorrow_of_bc {D : BC.DeclCtx} {Δ : TyVarCtx} {Θ : BC.LftCtx}
    (hD : D.WellFormed) {Α Α' Α_w : BC.LftSet} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hwM : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC)
    (hf : BC.Forgettable D Δ.toBC Θ Α' false (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC)
    (hwfw : w.WellFormed D Δ Θ Α_w) {Γv : BC.LftCtx} (hal : w.AllValidLifetimes Γv)
    (hHL : w.HiddenLive Θ) (hanc : w.AnchorsDead Θ) :
    Forgettable D Δ Θ Α false (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
  simp only [Value.toBC] at hwM hf
  obtain ⟨hkill, hfw⟩ := BC.Forgettable.mutBorrow_inv hD hwM hf
  have hfwL := Forgettable.of_toBC hD hwfw hal rfl hfw.change_alpha_inside hHL hanc
  exact .mutBorrow rfl hkill hfwL.change_alpha_inside

/-- **The fold-field WRAP exists in R17.1's case (A), with every premise derived** (task 4): the
    unanchored folded value `K` is read along a folded spine `Q` of a named binding (possibly
    through activated reserved nodes), its field `k` holds `M = MB(ℓ, α₀, α, τ_p_0, τ_p, w)` at a
    structural path `R`, and the declared field type has `⊥ A` at `M`'s image. Then `⊥(some M) A`
    written at `M` is an `Env.WrapStepAtDepthF`. `M`'s forgettability comes from `K`'s field
    typing (Subtype-Bot at the `⊥`), i.e. from `M`'s killed form; `hτwf` (the declared field
    type is well formed) is a BC well-formedness fact. -/
theorem Env.WrapStepAtDepthF.of_foldBot {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {R : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {T_d : BC.TypeDecl} {A : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hR : vs[k].StructAlong R) (hrM : Read vs[k] R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hτR : BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS R)
      (.bot A))
    (hτwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC)
    (hnc : ∀ (P₁ P₂ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
      (σ_0 σ : BC.Ty) (u : Value), R = P₁ ++ .deref :: P₂ →
      ¬ Read vs[k] P₁ (.mutBorrow ℓ' α₀' α' σ_0 σ u)) :
    ∃ out f', Write vs[k] R (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) A) f' ∧
      Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
      Env.WrapStepAtDepthF D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  obtain ⟨-, hty⟩ := hfield T_d hT hk'
  obtain ⟨f', hwv⟩ := read_write_exists hrM (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) A)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hRs : vs[k].FoldedSpineAlong R :=
    Value.LoanSpineAlong.foldedSpine (act := false) R (Value.StructAlong.loanSpine R hR)
  have hnwf := Value.WellFormed.read_at_spine hrM hwff hRs
  -- the field typing, inverted at the `⊥` (Subtype-Bot)
  have hwfσ : vs[k].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
  have htf := BC.Subtype.toTransFree hD hwfσ hty
  have hσR := Read.structAt_toBC hrM hR
  simp only [Value.toBC] at hσR
  have hb := BC.SubtypeTF.at_bot_alpha_noCross hσR hwfσ htf hτR
    (Value.StructAlong.noCross_toBC hR (List.append_nil _).symm hnc)
  obtain ⟨hfBC, hcA, hwA⟩ := BC.SubtypeTF.bot_inv_mutBorrow hb
  -- the content's facts
  have hrk : Read root (Q ++ [.field k]) vs[k] :=
    hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hrw : Read root (Q ++ [.field k] ++ R ++ [.deref]) w :=
    (hrk.append hrM).append (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩)
  have hEw : EnvRead Ω ⟨i, Q ++ [.field k] ++ R ++ [.deref]⟩ w := .base hl hrw
  have hal : w.AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrw
  have hHL : w.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEw.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ [.field k] ++ R ++ [.deref] := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, not_or]
    exact ⟨hQ.bot_not_mem, hRs.bot_not_mem⟩
  have hanc : w.AnchorsDead (Env.hctx Γ Ω) := Read.anchorsDead_of_binding hhw hmem hrw hbot
  have hwM : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC :=
    (hnwf.weak hD).toBCWF
  have hforg := Forgettable.mutBorrow_of_bc (Α := Value.alphaAt (Env.hctx Γ Ω)
    (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] R) hD hwM (by simpa only [Value.toBC, BC.LftCtx.killOpt] using hfBC)
    hnwf.2.2.2.1 hal hHL hanc
  have hcomp : CompatType D (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) A := by
    unfold CompatType
    simp only [Value.toBC]
    exact .symm hcA
  refine ⟨out, f', hwv, hwK, i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, none, φ, k, hk, R,
    _, A, A, f', hget, hQ, hrK, hwK, hwfK, hR, hrM, hwv, ?_, .symm (.bot rfl (.reflOld rfl)),
    hnwf, hforg, hcomp, hwA, rfl⟩
  intro T_d' hT' hk''
  obtain rfl := hT.unique hT'
  exact ⟨hτR, hτwf⟩

end BorrowCheck.LLBCA

end
