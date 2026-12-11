module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF521c
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF529d
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFF533d
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.ChainWrapK476
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitFF487
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNRaiseNorm414
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.NUnfoldFF487
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassCur326

/-! # The fold pass under R10.3: header re-choices of non-struct folds (round m529B)

Proof-only (`reports/bc3-wB-m529.md`, R10.3 round I). An ADT type whose declaration is not a
one-constructor existential-free structure relates to every type the same way at every index:
its trans-free rules are Subtype-Refl, Subtype-Adt (variances, index-free), Subtype-Bot (its
forgettability is index-free, `BC.Forgettable.adtIndexFree_m464I`), the Dead-Right rules and the
loan / reserved -Right target peels; the structure round trips (`adtStruct`, `adtStructAdt`) need
a one-constructor existential-free structure (`BC.SubtypeTF.adtIdx_m529B`). So a P-RELAX of such
a fold is an index-free fold-field rewrite (`Env.ffIdxFree_m521B`), and its header data are the
variance premises at every index (`BC.Env.relaxVar_m529B`), which keep the fold's own R10.3
(`Value.FFRoot.relaxHeaderVar_m487A`): under R10.3 the P-RELAX keeps R10.3 or an R10.3-keeping
alternative exists (`Env.relaxFF_m529B`). -/

@[expose] public section

namespace BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

/-- **An ADT type of a non-struct declaration relates to a type the same way at every index**
    (round m529B). By induction on the target's size. -/
theorem SubtypeTF.adtIdx_m529B (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    (hT : D.HasTypeDecl T T_d) (hns : T_d.NonStruct_m529B) :
    ∀ (m : Nat) {Γ : LftCtx} {Α Α' : LftSet} {σ t : Ty} {αs : List (Option LftVar)}
      {τs : List Ty}, t.size < m → σ = .adt T αs τs → σ.WellFormed D Δ →
      SubtypeTF D Δ Γ Α σ t → SubtypeTF D Δ Γ Α' σ t := by
  intro m
  induction m with
  | zero => intro _ _ _ _ _ _ _ hm; exact absurd hm (Nat.not_lt_zero _)
  | succ m ih =>
  intro Γ Α Α' σ t αs τs hm hσ hw h
  have hfg : ∀ {Γ' : LftCtx} {Α₁ Α₂ : LftSet} {inside : Bool},
      Forgettable D Δ Γ' Α₁ inside σ → Forgettable D Δ Γ' Α₂ inside σ := by
    intro Γ' Α₁ Α₂ inside hf
    subst hσ
    exact Forgettable.adtIndexFree_m464I hD hT hns hw hf Α₂
  cases h with
  | refl he => exact .refl he
  | adt h0 h1 hd hlenα hα hlenτ hτ hfn hwf' hwf =>
      exact .adt h0 h1 hd hlenα hα hlenτ hτ hfn hwf' hwf
  | adtStruct _ h0 _ hd _ hone hex =>
      subst hσ
      simp only [Ty.adt.injEq] at h0
      obtain ⟨rfl, -, -⟩ := h0
      cases hT.unique hd
      exact absurd ⟨hone, hex⟩ hns
  | adtStructAdt _ h0 _ hd hone hex =>
      subst hσ
      simp only [Ty.adt.injEq] at h0
      obtain ⟨rfl, -, -⟩ := h0
      cases hT.unique hd
      exact absurd ⟨hone, hex⟩ hns
  | bot h0 h1 hf hc hwb =>
      subst h0
      exact .bot rfl h1 (hfg hf) hc hwb
  | mutBorrowDeadRight h1 hd' hf hpc hc =>
      exact .mutBorrowDeadRight h1 hd' (hfg hf) hpc hc
  | shrBorrowDeadRight h1 hd' hf hc =>
      exact .shrBorrowDeadRight h1 hd' (hfg hf) hc
  | mutLoanRightForget h0 h1 hsub hf =>
      subst h0 h1
      exact .mutLoanRightForget rfl rfl
        (ih (by simp only [Ty.size] at hm ⊢; omega) hσ hw hsub) hf.change_alpha_inside
  | mutLoanRight h0 h1 hsub =>
      subst h0 h1
      exact .mutLoanRight rfl rfl (ih (by simp only [Ty.size] at hm ⊢; omega) hσ hw hsub)
  | shrLoanRight h0 h1 hsub =>
      subst h0 h1
      exact .shrLoanRight rfl rfl (ih (by simp only [Ty.size] at hm ⊢; omega) hσ hw hsub)
  | resLoanRight h1 hd' hc₁ hc₂ hsub hw₁ hw₂ =>
      subst h1
      exact .resLoanRight rfl hd' hc₁ hc₂ (ih (by simp only [Ty.size] at hm ⊢; omega) hσ hw hsub)
        hw₁ hw₂
  | resBorrowRight h1 hsub hwb =>
      subst h1
      exact .resBorrowRight rfl (ih (by simp only [Ty.size] at hm ⊢; omega) hσ hw hsub) hwb
  | adtVariants h0 _ _ hd hone hex =>
      subst hσ
      simp only [Ty.adt.injEq] at h0
      obtain ⟨rfl, -, -⟩ := h0
      cases hT.unique hd
      exact absurd ⟨hone, hex⟩ hns
  | _ =>
      subst hσ
      contradiction

/-- A well-formed ADT type of a non-struct declaration is an index-free node in every context
    (the `hidx` premise of `Env.ffIdxFree_m521B`). -/
theorem SubtypeTF.nodeAdt_m529B (hD : D.WellFormed) {Γ : LftCtx} {T : String}
    {T_d : TypeDecl} {αs : List (Option LftVar)} {τs : List Ty} (hT : D.HasTypeDecl T T_d)
    (hns : T_d.NonStruct_m529B) (hw : (Ty.adt T αs τs).WellFormed D Δ) :
    (∀ Γ'' Β Β' y, Ctx.Le Γ Γ'' → SubtypeTF D Δ Γ'' Β (.adt T αs τs) y →
        SubtypeTF D Δ Γ'' Β' (.adt T αs τs) y) ∧
      (∀ Γ'' Β Β' b, Ctx.Le Γ Γ'' → Forgettable D Δ Γ'' Β b (.adt T αs τs) →
        Forgettable D Δ Γ'' Β' b (.adt T αs τs)) :=
  ⟨fun _ _ _ _ _ h => SubtypeTF.adtIdx_m529B hD hT hns _ (Nat.lt_succ_self _) rfl hw h,
    fun _ _ Β' _ _ hf => Forgettable.adtIndexFree_m464I hD hT hns hw hf Β'⟩

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-- **The header data of a P-RELAX of a non-struct fold are the variance premises** (round
    m529B): the structure round trip's header subtyping is trans-free between two ADT types of a
    non-struct declaration, i.e. Subtype-Refl / Subtype-Adt (`BC.SubtypeTF.relaxData_m420A`). -/
theorem Env.relaxVar_m529B (hD : D.WellFormed) {Α : BC.LftSet} {T : String}
    {T_d : BC.TypeDecl} {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List BC.Ty}
    {ηs : List Lifetime} (hT : D.HasTypeDecl T T_d) (hns : T_d.NonStruct_m529B)
    (hτwf : ∀ v ∈ τs, v.WellFormed D Δ.toBC)
    (hwA : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ.toBC)
    (h : Env.RelaxHeaderData D Δ Γ Α T T_d n αs αs' τs τs' ηs) :
    ∃ (hlen : αs.length = αs'.length) (hlenτ : τs.length = τs'.length),
      (∀ j (hj : j < αs.length), BC.LftComp Γ (T_d.lftVariance j) αs[j] (αs'[j]'(hlen ▸ hj))) ∧
      (∀ j (hj : j < τs.length), BC.SubtypeMV D Δ.toBC Γ (T_d.adtMode j .regular)
        (T_d.tyVarVariance j) τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
      (∀ j (hj : j < τs.length), BC.Compat D τs[j] (τs'[j]'(hlenτ ▸ hj))) ∧
      (∀ v ∈ τs', v.WellFormed D Δ.toBC) := by
  rcases h with hvar | ⟨-, -, -, -, hsub, -⟩
  · exact hvar
  · rcases BC.SubtypeTF.relaxData_m420A hT hτwf (hsub.toTransFree hD hwA) with hvar |
      ⟨hone, hex, -⟩
    · exact hvar
    · exact absurd ⟨hone, hex⟩ hns

/-- **P-RELAX of a non-struct fold under R10.3** (round m529B): a current-frame P-RELAX
    (`Env.RelaxStepAtDepthF`'s data) of a fold `K₁` at an `SLPathFP` path `P` of the field `k` of
    the fold `K`, with the pass's subject `M` below `K₁` (at `P ++ S`), and `K₁`'s declaration not a
    one-constructor existential-free structure. Then, under R10.3, R10.3 holds after the step
    (`K₁`'s fields re-typed by the variance premises, `Value.FFRoot.relaxHeaderVar_m487A`; the
    field of `K` by the index-free carry, `Env.ffIdxFree_m521B` with the node
    `BC.SubtypeTF.nodeAdt_m529B`), or an R10.3-keeping alternative exists. -/
theorem Env.relaxFF_m529B {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) {i : Nat} {x : String}
    {root out : Value} {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {k : Nat} (hk : k < vs.length) {P S : PathElems} {P' : BC.PathElems} {T₁ : String}
    {n₁ : Nat} {αs₁ αs'₁ : List (Option Lifetime)} {θ₁ : BC.Ty} {τs₁ τs'₁ : List BC.Ty}
    {vs₁ : List Value} {ηs₁ : List Lifetime} {φ₁ : Bool} {T_d₁ : BC.TypeDecl} {f' : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : i < Ω.curFrame.bindings.length) (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hsP : vs[k].SLPathFP P P')
    (hrc : Read vs[k] P (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁))
    (hwP : Write vs[k] P (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) f')
    (hT₁ : D.HasTypeDecl T₁ T_d₁) (hns : T_d₁.NonStruct_m529B)
    (hdata : Env.RelaxHeaderData D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P) T₁ T_d₁ n₁
      αs₁ αs'₁ τs₁ τs'₁ ηs₁)
    (hcwf : (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).WellFormed D Δ
      (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k] P))
    (hre : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hrM : Read vs[k] (P ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hbR : PathElem.bot ∉ P ++ S) (hvR : vs[k].NoVmlAlong (P ++ S))
    (hW : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω) :
    Env.FoldedFieldsAtEmpty D Δ Γ [] (Ω.update i out) ∨ Env.PassAltFF_m503A D Δ Γ Ω := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hrK.anchorsHidden hQ.var_bot_not_mem.2 (hhw.2.2.2 _ _ hmem)
  set Γh := Env.hctx Γ Ω
  have hkill : Γh.killOpt none = Γh := BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  -- the relaxed node: well formed, compatible, its header data the variance premises
  obtain ⟨hsubN, hwf'⟩ := Subtype.relaxFoldedHeaderData hD hT₁ hdata hcwf
  have hKto := Value.toBC_adt_folded_m460A T₁ n₁ αs₁ θ₁ τs₁ vs₁ ηs₁ none φ₁
  have hK'to := Value.toBC_adt_folded_m460A T₁ n₁ αs'₁ θ₁ τs'₁ vs₁ ηs₁ none φ₁
  have hwN : (BC.Ty.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁).WellFormed D Δ.toBC := by
    rw [← hKto]
    exact (hcwf.weak hD).toBCWF
  have hwU : (BC.Ty.adt T₁ (αs'₁.map BC.LftVar.ofOpt) τs'₁).WellFormed D Δ.toBC := by
    rw [← hK'to]
    exact (hwf'.weak hD).toBCWF
  have hcU : BC.Compat D (BC.Ty.adt T₁ (αs₁.map BC.LftVar.ofOpt) τs₁)
      (BC.Ty.adt T₁ (αs'₁.map BC.LftVar.ofOpt) τs'₁) := by
    rw [← hKto, ← hK'to]
    exact (Subtype.weak_compat (hsubN ∅) hD (hcwf.weak hD)).2
  have hτwf : ∀ v ∈ τs₁, v.WellFormed D Δ.toBC := by
    obtain ⟨T_d', hT', -, -, -, -, -, -, -, -, -, -, hτ⟩ := hcwf
    exact hτ
  have hvar := Env.relaxVar_m529B hD hT₁ hns hτwf hwN hdata
  -- the field of `K`: the index-free carry (or an alternative)
  obtain ⟨hkv, -⟩ : k < vs.length ∧ True := ⟨hk, trivial⟩
  have hrep := hsP.write_toBC hrc hwP
  rw [hKto, hK'to] at hrep
  have hWN := hsP.read_toBC hrc
  rw [hKto] at hWN
  have hcar : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.SubtypeTF D Δ.toBC Γh ∅ f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] ∨
          Env.PassAltFF_m503A D Δ Γ Ω := by
    intro T_d hT hk'
    have hv := hre T_d hT hk'
    rw [hkill] at hv
    exact Env.ffIdxFree_m521B hwf hhw hff hcur hget hQ hrK hkv hsP hrM hbR hvR hT hk' hrep hWN
      (fun _ => hwU) hcU trivial (fun _ => BC.SubtypeTF.nodeAdt_m529B hD hT₁ hns hwU) hv
  by_cases halt : Env.PassAltFF_m503A D Δ Γ Ω
  · exact .inr halt
  refine .inl ?_
  have hw : Write root (Q ++ .field k :: P)
      (.adt T₁ n₁ false (some (αs'₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) out :=
    Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  refine Env.ffOfWrite_m521B hk hff hget hrK hsP.loanSpine hrc hw rfl hW (fun hN => ?_)
    fun f'' hw'' T_d hT hk' => ?_
  · -- `K₁`'s own R10.3: the variance premises re-type its fields; its children are kept
    obtain ⟨hroot, hch⟩ := Value.FFAR_iff_children.mp hN
    refine Value.FFAR_iff_children.mpr ⟨hroot.relaxHeaderVar_m487A hD hT₁ hcwf hdata hvar,
      fun e c hc => hch e c ?_⟩
    cases e with
    | field j => simpa only [Value.childAt] using hc
    | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  · cases Write.det hw'' hwP
    rw [hkill]
    rcases hcar T_d hT hk' with h0 | h1
    · exact h0.toSubtype
    · exact absurd h1 halt

/-- **A move carried unless an alternative exists, at ANY state of the pass** (round m529B): a
    step `Ω → Ω'` which keeps R10.3 unless an R10.3-keeping alternative exists at `Ω` gives a step
    `Ω → Ω''` with its R10.3 implication proved: the move itself, or (under R10.3, when an
    alternative exists) the alternative (`fold_pass_altFF_m503A`), which lowers `openMbCount` and
    keeps `rlTrueCount`. The walks of the pass use it at their intermediate states, where the
    dispatcher's `hALT` is not available. -/
theorem fold_pass_ffOr_m529B {Γ₀ : BC.LftCtx} {A : Lifetime → Prop} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hstep : Env.FoldPassStep D Δ Γ₀ A Ω Ω')
    (hF : Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω → ¬ Env.PassAltFF_m503A D Δ Γ₀ Ω →
      Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω') :
    ∃ Ω'', Env.FoldPassStep D Δ Γ₀ A Ω Ω'' ∧
      (Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω → Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω'') ∧
      (Ω'' = Ω' ∨ (Ω''.openMbCount < Ω.openMbCount ∧ Ω''.rlTrueCount = Ω.rlTrueCount)) := by
  by_cases hALT : Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω ∧ Env.PassAltFF_m503A D Δ Γ₀ Ω
  · obtain ⟨Ω₂, hst₂, hlt, hrl, hff₂⟩ := fold_pass_altFF_m503A hinv hdvp hALT.1 hALT.2
    exact ⟨Ω₂, hst₂.withFF_m503A fun _ => hff₂, fun _ => hff₂, .inr ⟨hlt, hrl⟩⟩
  · have hF' : Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω → Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω' :=
      fun hff => hF hff fun halt => hALT ⟨hff, halt⟩
    exact ⟨Ω', hstep.withFF_m503A hF', hF', .inl rfl⟩

/-- Proof-only (round m529B): **the open sub-case of NORM under R10.3** — the normed borrow's view is
    live and the ready decomposition's loan spine is no `SLPathFP` (it crosses a reserved loan's
    current). -/
def Env.NormResCur_m529B (Γ₀ : BC.LftCtx) (Ω : Env) (root : Value) (P : PathElems)
    (α : Option Lifetime) : Prop :=
  ¬ BC.LftDead (Env.hctx Γ₀ Ω) α ∧
    ∃ (Q₀ : PathElems) (k : Nat) (Q : PathElems) (T : String) (n : Nat)
      (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
      (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (f : Value),
      P = Q₀ ++ .field k :: Q ∧ Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
      vs[k]? = some f ∧ (¬ ∃ Q', f.SLPathFP Q Q') ∧
      /- round m533B: and some fold is below a visible shared loan (else the value index is `∅`) -/
      Env.FoldBelowShr_m533B Γ₀ Ω

/-- **NORM under R10.3, at any current-frame state of the pass** (round m529B; m521B's `hreadyG`
    argument, factored): the guarded NORM-ready decomposition of the subject, normed by the write
    `hwAll`. At a dead view the new field is below the old one at `∅` (any loan spine); at a live
    view on an `SLPathFP` the normed view `&∅ mut` is index-free (`Env.ffIdxFree_m521B`): R10.3 is
    carried or an alternative exists. Left: `Env.NormResCur_m529B`. -/
theorem Env.normFF_m529B {Γ₀ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    {π_b : Path} {x : String} {root out : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    {H : Lifetime → Prop}
    (hready : root.NormReadyGuarded_m171C D Δ Γ₀ Ω π_b.pos H π_b.projs
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hwAll : Write root π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out)
    (hctxE : Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω)
    (hff : Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω) (hnalt : ¬ Env.PassAltFF_m503A D Δ Γ₀ Ω) :
    Env.FoldedFieldsAtEmpty D Δ Γ₀ [] (Ω.update π_b.pos out) ∨
      Env.NormResCur_m529B Γ₀ Ω root π_b.projs α := by
  obtain ⟨Q₀, k, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, f', act, hP, hK, hf, hsQ, -, -, hwP, hre,
    -⟩ := hready
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hpa₀ := hpa
  rw [hP] at hpa₀
  have hQs : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
  have hpaQ : root.PinAlong ((Q₀ ++ [.field k]) ++ Q) := by simpa using hpa₀
  have hb0 : PathElem.bot ∉ Q₀ := fun hb =>
    hpaQ.bot_not_mem (List.mem_append_left _ (List.mem_append_left _ hb))
  obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hK.anchorsHidden hb0 (hhw.2.2.2 _ _ hmemΩ)
  have hrkv : Read root (Q₀ ++ [.field k]) vs[k] :=
    hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))
  have hrM : Read vs[k] Q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    have hrr₀ : Read root ((Q₀ ++ [.field k]) ++ Q) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      rw [hP] at hrr
      simpa using hrr
    obtain ⟨m, hm, hmr⟩ := hrr₀.split
    cases Read.det hm hrkv
    exact hmr
  have hW : Write root (Q₀ ++ .field k :: Q) (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out := hP ▸ hwAll
  have hkill : (Env.hctx Γ₀ Ω).killOpt none = Env.hctx Γ₀ Ω :=
    BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  have hwfK := Value.WellFormed.read_at_spine hK (hwf.bindingsWf _ hmemΩ) hQs
  have hwfK₀ := hwfK
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvs, -⟩ := hwfK₀
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hk).weak hD).toBCWF
  have hNto : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC = .mutBorrow α τ_p w.toBC := by
    rw [Value.toBC]
  have hUto : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC =
      .mutBorrow (none : Option Lifetime) τ_p w.toBC := by
    rw [Value.toBC]
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: Q) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine Q hsQ⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrM⟩) hwfK hKspine
  have hwN : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC := (hnwf.weak hD).toBCWF
  rw [hNto] at hwN
  obtain ⟨hcw, hτp, hww, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwN
  by_cases hdα : BC.LftDead (Env.hctx Γ₀ Ω) α
  · -- a dead view: the new field is below the old one (`replaceIn_le`), at `∅` by R10.3
    refine .inl (Env.ffOfWrite_m521B hk hff hget hK hsQ hrM hW rfl hctxE
      (fun h => by simpa only [Value.FFAR] using h) fun f'' hw'' T_d hT hk' => ?_)
    cases Write.det hw'' hwP
    rw [hkill]
    have hrep := Write.toBC_replaceIn Q hsQ hrM hwP
    have hleaf : ∀ Α, BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α
        (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC :=
      fun _ => by
        rw [hNto, hUto]
        exact BC.SubtypeTF.mutBorrow_none_le_dead hdα hτp
    exact BC.Subtype.trans (BC.SubtypeTF.replaceIn_le hrep hfwf hleaf).toSubtype
      (hff.fieldTy_m503A hget hK hT hk hk')
  by_cases hsl : ∃ Q', vs[k].SLPathFP Q Q'
  · obtain ⟨Q', hsQ'⟩ := hsl
    refine .inl (Env.ffOfWrite_m521B hk hff hget hK hsQ'.loanSpine hrM hW rfl hctxE
      (fun h => by simpa only [Value.FFAR] using h) fun f'' hw'' T_d hT hk' => ?_)
    cases Write.det hw'' hwP
    rw [hkill]
    have hrep := hsQ'.write_toBC hrM hwP
    rw [hNto, hUto] at hrep
    have hWN := hsQ'.read_toBC hrM
    rw [hNto] at hWN
    have hv := hre T_d hT hk'
    rw [hkill] at hv
    rcases Env.ffIdxFree_m521B (S := []) hwf hhw hff hcur hget hQs hK hk hsQ'
        (by simpa using hrM) (by simpa using fun hb => hpaQ.bot_not_mem (List.mem_append_right _ hb))
        (by simpa using hpaQ.noVml.drop hrkv) hT hk' hrep hWN
        (fun _ => BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hcw, hτp, hww, by simp⟩)
        (BC.Compat.mutBorrow rfl rfl .refl .refl) trivial
        (fun hw' => BC.SubtypeTF.nodeDeadMut_m521B hD hw' (.emptyDead rfl)) hv with h0 | halt
    · exact h0.toSubtype
    · exact absurd halt hnalt
  · /- round m533B: with every fold at value index `∅`, the step's own re-check is R10.3's -/
    by_cases hBS : Env.FoldBelowShr_m533B Γ₀ Ω
    · exact .inr ⟨hdα, Q₀, k, Q, T, n, αs, θ₀, τs, vs, ηs, none, φ, vs[k], hP, hK,
        List.getElem?_eq_getElem hk, hsl, hBS⟩
    refine .inl (Env.ffOfWrite_m521B hk hff hget hK hsQ hrM hW rfl hctxE
      (fun h => by simpa only [Value.FFAR] using h) fun f'' hw'' T_d hT hk' => ?_)
    cases Write.det hw'' hwP
    have hv := hre T_d hT hk'
    rwa [Env.FoldBelowShr_m533B.alpha_empty hBS hget hK] at hv

/-- Proof-only (round m529B): **the open sub-case of the X6 `⊥`-wrap under R10.3** — its loan spine
    is no `SLPathFP` (it crosses a reserved loan's current). -/
def Env.X6ResCur_m529B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (Ω : Env)
    (root : Value) (π_b : Path) (Ω' : Env) : Prop :=
  ∃ (Q₀ W S : PathElems) (k : Nat) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (f : Value),
    π_b.projs = Q₀ ++ .field k :: (W ++ S) ∧
    Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧ vs[k]? = some f ∧
    ¬ (∃ W', f.SLPathFP W W') ∧ Env.FoldCurBotWrapOut_m521B D Δ Γ₀ Ω root π_b Ω'

/-- **The X6 `⊥`-wrap under R10.3, at any current-frame state of the pass** (round m529B; m521B's
    `hbw` argument, factored): on an `SLPathFP` spine the `⊥` is an index-free node
    (`Env.ffIdxFree_m521B`): R10.3 is carried or an alternative exists. Left:
    `Env.X6ResCur_m529B`. -/
theorem Env.x6FF_m529B {Γ₀ : BC.LftCtx} {Ω Ω' : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hout : Env.FoldCurBotWrapOut_m521B D Δ Γ₀ Ω root π_b Ω')
    (hctxE : Env.hctx Γ₀ Ω' = Env.hctx Γ₀ Ω)
    (hff : Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω) (hnalt : ¬ Env.PassAltFF_m503A D Δ Γ₀ Ω) :
    Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω' ∨ Env.X6ResCur_m529B D Δ Γ₀ Ω root π_b Ω' := by
  have hout₀ := hout
  obtain ⟨Q₀, W, S, k, T, n, αs, θ₀, τs, vs, ηs, φ, f, c, τ_b, f', out, hπ, hK, hf, hsW, hW, hwP,
    hcomp, hτb, hre, rfl, hwAll⟩ := hout
  by_cases hsl : ∃ W', f.SLPathFP W W'
  swap
  · exact .inr ⟨Q₀, W, S, k, T, n, αs, θ₀, τs, vs, ηs, φ, f, hπ, hK, hf, hsl, hout₀⟩
  obtain ⟨W', hsW'⟩ := hsl
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hpa₀ := hpa
  rw [hπ] at hpa₀
  have hQs : root.FoldedSpineAlong Q₀ :=
    Value.PinAlong.foldedSpine Q₀ (Value.PinAlong.prefix_of_append Q₀ hpa₀)
  have hpaQ : root.PinAlong ((Q₀ ++ [.field k]) ++ (W ++ S)) := by simpa using hpa₀
  have hrkv : Read root (Q₀ ++ [.field k]) vs[k] :=
    hK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl (.base rfl rfl))
  have hrM : Read vs[k] (W ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    have hrr₀ : Read root ((Q₀ ++ [.field k]) ++ (W ++ S)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      rw [hπ] at hrr
      simpa using hrr
    obtain ⟨m, hm, hmr⟩ := hrr₀.split
    cases Read.det hm hrkv
    exact hmr
  have hcB : BC.Compat D c.toBC (.bot τ_b) :=
    BC.Compat.symm (BC.Compat.bot rfl (BC.Compat.symm (show BC.Compat D c.toBC τ_b from hcomp)))
  have hrep := hsW'.write_toBC hW hwP
  have hbt : (Value.bot (some c) τ_b).toBC = .bot τ_b := by simp [Value.toBC]
  rw [hbt] at hrep
  have hkill : (Env.hctx Γ₀ Ω).killOpt none = Env.hctx Γ₀ Ω :=
    BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  refine .inl (Env.ffOfWrite_m521B hkv hff hget hK hsW hW hwAll rfl hctxE
    (fun h => by simpa only [Value.FFAR] using h) fun f'' hw'' T_d hT hk' => ?_)
  cases Write.det hw'' hwP
  rw [hkill]
  rcases Env.ffIdxFree_m521B hwf hhw hff hcur hget hQs hK hkv hsW' hrM
      (fun hb => hpaQ.bot_not_mem (List.mem_append_right _ hb)) (hpaQ.noVml.drop hrkv) hT hk'
      hrep (hsW'.read_toBC hW) (fun _ => BC.Ty.WellFormed.bot rfl hτb) hcB trivial
      (fun _ => BC.SubtypeTF.nodeBot_m521B) (hre T_d hT hk') with h0 | halt
  · exact h0.toSubtype
  · exact absurd halt hnalt

/-- **The pass's NUNFOLD keeps R10.3** (round m529B; the pass twin of m487A's kind-10 lemma
    `Env.nestedUnfoldLSF_ff_m487A`): an existential-free fold `K₁` at an `SLPathFP` path `R` of
    the field `k₀` of `K₀` (current frame, unanchored) unfolded in place. The new field is below the
    old one at `∅` (the congruence along `R` from `∅`, the node by Subtype-Cons-Adt with `K₁`'s
    fields typed at `∅`, `Value.unfold_toBC_sub_ff_m482I`), the old one is typed at `∅`; the
    unfolded node keeps its children's R10.3. -/
theorem Env.leafUnfoldFF_m529B {Ω : Env} (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω) {i : Nat}
    {b : Binder} {root out : Value} {Q₀ R : PathElems} {R' : BC.PathElems} {k₀ : Nat}
    {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty}
    {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool} (hk₀ : k₀ < vs₀.length) {T : String}
    {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {φ : Bool} {T_d : BC.TypeDecl} {ad : Bool} {Α₂ : BC.LftSet}
    (hget : Ω.bindings[i]? = some (b, root))
    (hrK : Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hR : vs₀[k₀].SLPathFP R R') (hwk : vs₀[k₀].toBC.WellFormed D Δ.toBC)
    (hrN : Read vs₀[k₀] R (.adt T n false (some (αs, θ)) τs vs [] none φ))
    (hwfN : (Value.adt T n false (some (αs, θ)) τs vs [] none φ).WellFormed D Δ (Env.hctx Γ Ω) Α₂
      ad)
    (hT : D.HasTypeDecl T T_d) (hex : T_d.ctorExists n = [])
    (hw : Write root (Q₀ ++ .field k₀ :: R) (.adt T n true none τs vs [] none false) out)
    (hW : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω) :
    Env.FoldedFieldsAtEmpty D Δ Γ [] (Ω.update i out) := by
  have hrN' : Read root (Q₀ ++ .field k₀ :: R) (.adt T n false (some (αs, θ)) τs vs [] none φ) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl hrN)
  have hN := hff.read_m487A hget hrN'
  obtain ⟨hroot, hch⟩ := Value.FFAR_iff_children.mp hN
  have hloc : (Value.adt T n false (some (αs, θ)) τs vs [] none φ).FoldedFieldsLocal D Δ
      (Env.hctx Γ Ω) := by
    intro T' n' αs' θ' τs' vs' ηs' ζ' φ' T_d' he hT' k hk hk'
    simp only [Value.adt.injEq, Option.some.injEq, Prod.mk.injEq] at he
    obtain ⟨rfl, rfl, -, ⟨rfl, rfl⟩, rfl, rfl, rfl, rfl, rfl⟩ := he
    exact hroot αs θ T_d' rfl rfl hT' k hk hk'
  refine Env.ffOfWrite_m521B hk₀ hff hget hrK hR.loanSpine hrN hw rfl hW (fun _ => ?_)
    fun f'' hw'' T_d₀ hT₀ hk' => ?_
  · refine Value.FFAR_iff_children.mpr ⟨by simp [Value.FFRoot], fun e c hc => hch e c ?_⟩
    rw [Value.childAt_adt_any_m468A e] at hc
    exact hc
  · have hnode := Value.unfold_toBC_sub_ff_m482I hT hex hwfN hloc
      (Value.alphaAtV_m476A (Env.hctx Γ Ω) ∅ vs₀[k₀] R)
    have hcong := hR.toBC_subV_m476A (D := D) (Δ := Δ.toBC) (Γ := Env.hctx Γ Ω) (Α := ∅) hwk hrN hw''
      hnode
    rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)]
    exact .trans hcong (hff.fieldTy_m503A hget hrK hT₀ hk₀ hk')

/-- A good P-RELAX along a structural path is a good P-RELAX (`Value.StructAlong.slPathFP_m420A`). -/
theorem Env.RelaxStepGoodS_m529B.toGood {π_b : Path} {Ω Ω' : Env}
    (h : Env.RelaxStepGoodS_m529B D Δ Γ π_b Ω Ω') : Env.RelaxStepGood_m529B D Δ Γ π_b Ω Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, S, T₁, n₁, αs₁, αs'₁, θ₁,
    τs₁, τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', h1, h2, h3, h4, hP, h5⟩ := h
  exact ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, S, _, T₁, n₁, αs₁, αs'₁, θ₁,
    τs₁, τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', h1, h2, h3, h4, hP.slPathFP_m420A, h5⟩

/-- **A good P-RELAX keeps R10.3 unless an alternative exists** (round m529B):
    `Env.relaxFF_m529B` at the subject's binding (current frame). -/
theorem Env.RelaxStepGood_m529B.ff {Γ₀ : BC.LftCtx} {Ω Ω' : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hrr : ∀ x root, Ω.bindings[π_b.pos]? = some (.named x, root) →
      Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ root.PinAlong π_b.projs)
    (h : Env.RelaxStepGood_m529B D Δ Γ₀ π_b Ω Ω')
    (hctxE : Env.hctx Γ₀ Ω' = Env.hctx Γ₀ Ω)
    (hff : Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω) (hnalt : ¬ Env.PassAltFF_m503A D Δ Γ₀ Ω) :
    Env.FoldedFieldsAtEmpty D Δ Γ₀ [] Ω' := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, S, P', T₁, n₁, αs₁, αs'₁, θ₁,
    τs₁, τs'₁, vs₁, ηs₁, φ₁, T_d₁, f', hget, hQ, hrK, hwK, hsP, hπ, hrc, hwP, hT₁, hns, hdata,
    hcwf, hre, rfl⟩ := h
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  obtain ⟨hrr₀, hpa⟩ := hrr x root hget
  rw [hπ] at hrr₀ hpa
  have hrkv : Read root (Q ++ [.field k]) vs[k] :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))
  have hpaQ : root.PinAlong ((Q ++ [.field k]) ++ (P ++ S)) := by simpa using hpa
  have hrM : Read vs[k] (P ++ S) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    have hrr₁ : Read root ((Q ++ [.field k]) ++ (P ++ S)) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
      simpa using hrr₀
    obtain ⟨m, hm, hmr⟩ := hrr₁.split
    cases Read.det hm hrkv
    exact hmr
  rcases Env.relaxFF_m529B hwf hhw hff hk hcur hget hQ hrK hwK hsP hrc hwP hT₁ hns hdata hcwf hre
      hrM (fun hb => hpaQ.bot_not_mem (List.mem_append_right _ hb)) (hpaQ.noVml.drop hrkv)
      hctxE with h0 | halt
  · exact h0
  · exact absurd halt hnalt

/-- Proof-only (round m529B): **the open sub-case of P-DEMOTE under R10.3** — the demoted
    reservation's lifetime `α` is live (its BC view `resLoan α …` is then not above the demoted
    view `mutLoan β …`). -/
def Env.DemoteLive_m529B (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∃ (i : Nat) (x : String) (root : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat) (f : Value) (P : PathElems)
    (ℓ : LoanId) (α₀ β₀ : Lifetime) (α β : Option Lifetime) (τ_p : BC.Ty) (v_c : Value)
    (vis : Bool) (τ_f : BC.Ty) (τs_f : List BC.Ty),
    Ω.bindings[i]? = some (.named x, root) ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some f ∧
    Read f P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f) ∧
    ¬ BC.LftDead (Env.hctx Γ Ω) α ∧
    /- round m533B: and some fold is below a visible shared loan (else the value index is `∅`) -/
    Env.FoldBelowShr_m533B Γ Ω

/-- **P-DEMOTE keeps R10.3 at a dead reservation** (round m529B): the demoted view
    `mutLoan β τ_f` is below the reservation's view `resLoan α τ_p τ_c β τ_f` at every index when
    `α` is dead (Subtype-ReservedLoan-Dead-Right), so the new field is below the old one at `∅`
    along the loan spine (`BC.SubtypeTF.replaceIn_le`), which is typed at `∅`. Left:
    `Env.DemoteLive_m529B`. -/
theorem Env.DemoteStepAtDepthFG.ff_m529B {Ω Ω' : Env} {i : Nat}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (h : Env.DemoteStepAtDepthFG D Δ Γ i Ω Ω') (hff : Env.FoldedFieldsAtEmpty D Δ Γ [] Ω)
    (hW : Env.hctx Γ Ω' = Env.hctx Γ Ω) :
    Env.FoldedFieldsAtEmpty D Δ Γ [] Ω' ∨ Env.DemoteLive_m529B Γ Ω := by
  obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
    vis, τ_f, τs_f, f', hget, hQ, hrK, hwK, -, hP, hrc, hwP, -, -, -, -, hre, rfl⟩ := h
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  obtain ⟨rfl, -⟩ : ζ = none ∧ _ := hrK.anchorsHidden hQ.var_bot_not_mem.2 (hhw.2.2.2 _ _ hmem)
  have hw : Write root (Q ++ .field k :: P) (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f)
      out := Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl rfl hwP) hwK
  by_cases hα : BC.LftDead (Env.hctx Γ Ω) α
  swap
  · /- round m533B: with every fold at value index `∅`, the step's own re-check is R10.3's -/
    by_cases hBS : Env.FoldBelowShr_m533B Γ Ω
    · exact .inr ⟨i, x, root, Q, T, n, αs, θ₀, τs, vs, ηs, none, φ, k, vs[k], P, ℓ, α₀, β₀, α, β,
        τ_p, v_c, vis, τ_f, τs_f, hget, hrK, List.getElem?_eq_getElem hk, hrc, hα, hBS⟩
    refine .inl (Env.ffOfWrite_m521B hk hff hget hrK hP hrc hw rfl hW
      (fun h => by simpa only [Value.FFAR] using h) fun f'' hw'' T_d hT hk' => ?_)
    cases Write.det hw'' hwP
    have hv := hre T_d hT hk'
    rwa [Env.FoldBelowShr_m533B.alpha_empty hBS hget hrK] at hv
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
  have hwN := Value.WellFormed.read_at_spine hrc hwff (Value.LoanSpineAlong.foldedSpine P hP)
  have hwNB := (hwN.weak hD).toBCWF
  simp only [Value.toBC] at hwNB
  obtain ⟨hc₁, hc₂, hw₁, hw₂, -, -, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwNB
  refine .inl (Env.ffOfWrite_m521B hk hff hget hrK hP hrc hw rfl hW
    (fun h => by simpa only [Value.FFAR] using h) fun f'' hw'' T_d hT hk' => ?_)
  cases Write.det hw'' hwP
  rw [BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)]
  have hrep := Write.toBC_replaceIn P hP hrc hwP
  have hleaf : ∀ Α, BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α
      (Value.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs_f).toBC
      (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_f).toBC := fun _ => by
    simp only [Value.toBC]
    exact .resLoanRight rfl hα hc₁ ((BC.Compat.symm hc₁).trans hc₂) (.refl rfl) hw₁ hw₂
  exact BC.Subtype.trans (BC.SubtypeTF.replaceIn_le hrep hfwf hleaf).toSubtype
    (hff.fieldTy_m503A hget hrK hT hk hk')

/-- The open NORM sub-case has a fold below a visible shared loan (round m533B). -/
theorem Env.NormResCur_m529B.belowShr {Γ₀ : BC.LftCtx} {Ω : Env} {root : Value} {P : PathElems}
    {α : Option Lifetime} (h : Env.NormResCur_m529B Γ₀ Ω root P α) : Env.FoldBelowShr_m533B Γ₀ Ω := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, h⟩ := h
  exact h

/-- The open P-DEMOTE sub-case has a fold below a visible shared loan (round m533B). -/
theorem Env.DemoteLive_m529B.belowShr {Γ : BC.LftCtx} {Ω : Env} (h : Env.DemoteLive_m529B Γ Ω) :
    Env.FoldBelowShr_m533B Γ Ω := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, h⟩ := h
  exact h

end BorrowCheck.LLBCA

end
