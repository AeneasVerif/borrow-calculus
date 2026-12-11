module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkArbXF431
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ResLeaf458

/-!
# The reservation leaves of AWc: producers in an activated reserved borrow's content (round m458B)

Design `reports/bc3-wI-m452.md` cp. 3 (DEMOTE and WRAP-V-RES as leaves of AWc), corrected by
`reports/bc3-wC-m455.md` cp. 3–4. A live reservation `n = RL(true, …)` at a loan spine `R` of the
content `c` of an activated reserved borrow `ARB(a, τ_p₁, β, τ_f, c)` of a current-frame named
binding is replaced by a leaf `d` (`Value.ActLeaf_m452I`):

* `Env.ExitWrapDRStepActC_m419I.of_resLeaf_m458B`: any reservation leaf, from its LLBCα leaf data
  (subtyping, well-formedness, validity), the open borrow it holds, the re-check of the written
  content and the content-level crossing fact of the write (the AWc tuple, as
  `Env.ExitWrapDRStepActC_m419I.of_nodeCur` for a dead wrap);
* `Env.ExitWrapDRStepActC_m419I.of_demote_m458B`: DEMOTE, `RL(true) ↦ RL(false)` with the content
  kept (`Subtype.dresKept_m339A`), from (D2) in BC (`τ_c ≤ τ_p` and `τ_c` forgettable inside, at
  `∅`); the LLBCα forgettability of the content by `Forgettable.of_toBC`;
* `Env.ExitWrapDRStepActC_m419I.of_vmlRes_m458B`: WRAP-V-RES, `VML(ρ, ρ, n, τ_N, [])`
  (Subtype-VirtualMutableLoan-Right), from `ρ` live, the self-typing `n ≤ τ_N` in `kill ρ` and
  the view forgettable inside;
* `Env.ExitWrapDRStepActC_m419I.of_resForg_m458B`: from ANY forgettability of the reservation's
  view, DEMOTE when its activation lifetime `α` is dead, else WRAP-V-RES with `ρ = b` the
  reservation's own loan lifetime (`β = some b`, live since `α ≤ β`), `τ_N` its latest future
  (m455C's α-dichotomy); both leaves have the view `mutLoan β τ_f*`;
* `Env.ExitWrapDRStepActC_m419I.of_resX2Dead_m458B`: DEMOTE at a focused activation whose filtered
  index is dead (m452I's `x2_demote_m452I`).

Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **An AWc step writing a reservation leaf in an activated reserved borrow's content** (round
    m458B; the leaf-generic part of `Env.ExitWrapDRStepActC_m419I.of_nodeCur`): the leaf `d` of the
    node `n` at the loan spine `R` of the content, with its LLBCα leaf data at `n`'s index, the
    open borrow `n` holds (the walk measure), the re-check of the written content against the
    stored typing and the content-level crossing fact of the write. -/
theorem Env.ExitWrapDRStepActC_m419I.of_resLeaf_m458B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value} {R : PathElems} {n d : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q) (hwfK : (Value.activatedResBorrow a τ_p₁ β τ_f c).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q))
    (hrK : Read root Q (.activatedResBorrow a τ_p₁ β τ_f c))
    (hP : c.LoanSpineAlong false R) (hrn : Read c R n)
    (hleaf : Value.ActLeaf_m452I D Δ (Env.hctx Γ Ω) d n)
    (hsubL : Subtype D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c R) Ω.loanSet n d)
    (hdwf : d.WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c R))
    (hdal : d.AllValidLifetimes (Env.hctx Γ Ω))
    (hopen : ∃ (R' : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value),
      Read n R' (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ PathElem.bot ∉ R' ∧ n.NoVmlAlong R')
    (hnb : n.childAt .bot = none)
    (hre : ∀ c', Write c R d c' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
        (.mutBorrow β τ_f τ_p₁))
    (hxf : ∀ c', Write c R d c' → Env.ArbContentXF_m431B D Δ Γ Ω i Q c c' R) :
    ∃ out, Env.PostWalkStepAWc_m419I D Δ Γ Ω (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  obtain ⟨c', hwP⟩ := read_write_exists hrn d
  obtain ⟨out, hwK⟩ := read_write_exists hrK ((Value.activatedResBorrow a τ_p₁ β τ_f c).actSet c')
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK rfl rfl hrn hwP
  have hnv : ¬ Ω.VisiblePath ⟨i, Q ++ .loan :: R⟩ := fun ⟨x', v', hv', hvis⟩ => by
    change Ω.bindings[i]? = _ at hv'
    rw [hget] at hv'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
    change root.VisibleAlong (Q ++ .loan :: R) at hvis
    have hu := ((Read.visibleAlong_append hrK _).mp hvis).2
    simp [Value.VisibleAlong] at hu
  have hstep : Env.ExitWrapDRStepActC_m419I D Δ Γ Ω (Ω.update i out) :=
    ⟨i, x, root, out, Q, _, c, c', _, R, n, d, hget, hQ, hrK, hwK, rfl, rfl, hwfK, hP,
      hrn, ⟨hleaf, .inr ⟨a, τ_p₁, β, τ_f, c, rfl⟩⟩, hwP, hsubL, hdwf, hdal, (hre c' hwP).toSubtype,
      fun h => absurd h (Nat.not_le.mpr hcur), hopen, hcur, rfl⟩
  have hcw : ¬ Ω.OutsideCurFrame ⟨i, Q ++ .loan :: R⟩ := Nat.not_le.mpr hcur
  exact ⟨out, hstep, ⟨i, Q ++ .loan :: R⟩, _, _, .base hl hrAll, .base hl hwAll rfl,
    hleaf, hnb, hnv, hcw, Env.CrossFactW_m419I.of_arbX_m431B hget hrK (hxf c' hwP) hwK,
    ⟨Q, R, a, τ_p₁, β, τ_f, c, rfl, .base hl hrK, hP⟩⟩

/-- **DEMOTE in an activated reserved borrow's content** (round m458B; m452I's leaf
    `RL(true) ↦ RL(false, α := ∅, vis := true)`, `Subtype.dresKept_m339A`): from (D2) in BC — the
    current `v_c` below the promise and forgettable inside, at `∅` —, the open borrow the
    reservation holds, the re-check and the crossing fact of the write. The content's LLBCα
    forgettability comes from BC (`Forgettable.of_toBC`, inside: the index is inert), the stored
    futures from the reservation's well-formedness. -/
theorem Env.ExitWrapDRStepActC_m419I.of_demote_m458B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty}
    {β' : Option Lifetime} {τ_f' : BC.Ty} {c : Value} {R : PathElems} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value}
    {vis : Bool}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResBorrow a τ_p₁ β' τ_f' c))
    (hP : c.LoanSpineAlong false R)
    (hrn : Read c R (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs))
    (hsub : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC τ_p)
    (hfb : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ true v_c.toBC)
    (hopen : ∃ (R' : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
      (τ_p_0' τ_p' : BC.Ty) (v : Value),
      Read v_c R' (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' v) ∧ PathElem.bot ∉ R' ∧ v_c.NoVmlAlong R')
    (hre : ∀ c', Write c R (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) c' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
        (.mutBorrow β' τ_f' τ_p₁))
    (hxf : ∀ c', Write c R (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) c' →
      Env.ArbContentXF_m431B D Δ Γ Ω i Q c c' R) :
    ∃ out, Env.PostWalkStepAWc_m419I D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨-, hwfc, -⟩ := hwfK₀
  have hcwf : c.WellFormed D Δ Γh (Value.alphaAt Γh ∅ root Q) := by
    simpa only [Value.alphaAt] using hwfc
  have hPf := Value.LoanSpineAlong.foldedSpine R hP
  have hwfn := Value.WellFormed.read_at_spine hrn hcwf hPf
  have hrAll : Read root (Q ++ .loan :: R) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) :=
    hrK.append (Read.cons_iff.mpr ⟨c, rfl, hrn⟩)
  have haln : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hrC : Read root ((Q ++ .loan :: R) ++ [.loan]) v_c :=
    hrAll.append (Read.cons_iff.mpr ⟨v_c, rfl, .base rfl rfl⟩)
  have hHLc : v_c.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, _⟩) hl hrC).hidden_subset η hη))
  have hbot : PathElem.bot ∉ (Q ++ .loan :: R) ++ [.loan] := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or, List.not_mem_nil,
      or_false]
    exact ⟨hQ.bot_not_mem, hPf.bot_not_mem⟩
  have hancC : v_c.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrC hbot
  have hwfn₀ := hwfn
  obtain ⟨-, -, -, hvc, -, -, hseq, -⟩ := hwfn₀
  have haln₀ := haln
  obtain ⟨-, -, -, -, halc, -⟩ := haln₀
  have hfl : Forgettable D Δ Γh ∅ true v_c :=
    (Forgettable.of_toBC hD hvc halc rfl hfb.change_alpha_inside hHLc hancC).change_alpha_inside
  have hdal : (Value.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs).AllValidLifetimes Γh := by
    obtain ⟨h1, -, h3, h4, h5, h6, h7, h8⟩ := haln
    exact ⟨h1, by simp [BC.LftValid], h3, h4, h5, h6, h7, h8⟩
  obtain ⟨R', ℓ', α₀', α', τ_p_0', τ_p', v, hR', hbR', hvR'⟩ := hopen
  refine Env.ExitWrapDRStepActC_m419I.of_resLeaf_m458B hget hcur hQ hwfK hrK hP hrn
    (.inr (.inr (.inl ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, rfl, rfl⟩)))
    (Subtype.dresKept_m339A hseq hfl hsub) (hwfn.dresKept_m339A hsub hfl) hdal
    ⟨.loan :: R', ℓ', α₀', α', τ_p_0', τ_p', v, Read.cons_iff.mpr ⟨v_c, rfl, hR'⟩,
      by simpa using hbR', ?_⟩ rfl hre hxf
  exact Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by cases he) rfl hvR'

/-- **WRAP-V-RES in an activated reserved borrow's content** (round m458B; m452I's leaf
    `VML(ρ, ρ, n, τ_N, [])` over the live reservation `n`, Subtype-VirtualMutableLoan-Right; round
    m543A: over ANY node `n`, the leaf no longer asks `n.IsLiveRes`): from
    `ρ` live, the self-typing `n.toBC ≤ τ_N` in `kill ρ` at `n`'s index and the view forgettable
    inside,
    the open borrow `n` holds, the re-check and the crossing fact of the write. The LLBCα
    forgettability of `n` comes from BC (`Forgettable.of_toBC`, inside). -/
theorem Env.ExitWrapDRStepActC_m419I.of_vmlRes_m458B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty}
    {β' : Option Lifetime} {τ_f' : BC.Ty} {c : Value} {R : PathElems} {n : Value} {ρ : Lifetime}
    {τ_N : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResBorrow a τ_p₁ β' τ_f' c))
    (hP : c.LoanSpineAlong false R) (hrn : Read c R n)
    (hρ : BC.LftLive (Env.hctx Γ Ω) ρ)
    (hkill : BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ))
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c R) n.toBC τ_N)
    (hfb : ∃ Α'' : BC.LftSet, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' true n.toBC)
    (hτN : τ_N.WellFormed D Δ.toBC) (hτNal : τ_N.ValidLifetimes (Env.hctx Γ Ω))
    (hopen : ∃ (R' : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value),
      Read n R' (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ PathElem.bot ∉ R' ∧ n.NoVmlAlong R')
    (hnb : n.childAt .bot = none)
    (hre : ∀ c', Write c R (.virtualMutLoan ρ ρ n τ_N []) c' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
        (.mutBorrow β' τ_f' τ_p₁))
    (hxf : ∀ c', Write c R (.virtualMutLoan ρ ρ n τ_N []) c' →
      Env.ArbContentXF_m431B D Δ Γ Ω i Q c c' R) :
    ∃ out, Env.PostWalkStepAWc_m419I D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨-, hwfc, -⟩ := hwfK₀
  have hcwf : c.WellFormed D Δ Γh (Value.alphaAt Γh ∅ root Q) := by
    simpa only [Value.alphaAt] using hwfc
  have hPf := Value.LoanSpineAlong.foldedSpine R hP
  have hwfn := Value.WellFormed.read_at_spine hrn hcwf hPf
  have hrAll : Read root (Q ++ .loan :: R) n := hrK.append (Read.cons_iff.mpr ⟨c, rfl, hrn⟩)
  have haln : n.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLn : n.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, _⟩) hl hrAll).hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .loan :: R := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.bot_not_mem, hPf.bot_not_mem⟩
  have hancn : n.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrAll hbot
  obtain ⟨Α'', hfb⟩ := hfb
  set Αn := Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) c R
  have hforg : Forgettable D Δ Γh Αn true n :=
    Forgettable.of_toBC hD hwfn haln rfl hfb.change_alpha_inside hHLn hancn
  have hkillN : BC.Subtype D Δ.toBC (Γh.killOpt (some ρ)) Αn n.toBC τ_N := hkill
  have hbwf : (Value.virtualMutLoan ρ ρ n τ_N []).WellFormed D Δ Γh Αn := by
    unfold Value.WellFormed
    exact ⟨hwfn, .reflOld rfl, hkillN, trivial, hforg.change_alpha_inside, hτN,
      fun _ h => by cases h⟩
  exact Env.ExitWrapDRStepActC_m419I.of_resLeaf_m458B hget hcur hQ hwfK hrK hP hrn
    (.inr (.inl ⟨ρ, τ_N, rfl⟩))
    (.virtualMutLoanRight rfl rfl hρ (.refl rfl) hforg hkillN trivial) hbwf
    ⟨hρ, hρ, haln, hτNal, fun _ h => by cases h⟩ hopen hnb hre hxf

/-- **A reservation leaf from any forgettability of the reservation's view** (round m458B; m455C
    cp. 3's α-dichotomy): when the activation lifetime `α` is dead, DEMOTE ((D2) from the activated
    half's kill-step, `kill α = Γ`, `BC.Forgettable.resDemote_m458B`); otherwise `β = some b` is
    live (`α ≤ α₀ ≤ β₀ ≤ β`) and WRAP-V-RES `VML(b, b, n, τ_f*, [])` (the self-typing from the
    activated half, `BC.Forgettable.resSelf_m458B`; the view forgettable inside). Both leaves have
    the view `mutLoan β τ_f*`: the re-check and the crossing fact are asked for any leaf with
    that view. -/
theorem Env.ExitWrapDRStepActC_m419I.of_resForg_m458B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty}
    {β' : Option Lifetime} {τ_f' : BC.Ty} {c : Value} {R : PathElems} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value}
    {vis : Bool}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResBorrow a τ_p₁ β' τ_f' c))
    (hP : c.LoanSpineAlong false R)
    (hrn : Read c R (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs))
    (hF : ∃ (Α'' : BC.LftSet) (ins : Bool), BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α'' ins
      (BC.Ty.resLoan α τ_p v_c.toBC β (latestFuture τ_f τs)))
    (hopen : ∃ (R' : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
      (τ_p_0' τ_p' : BC.Ty) (v : Value),
      Read v_c R' (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' v) ∧ PathElem.bot ∉ R' ∧ v_c.NoVmlAlong R')
    (hre : ∀ d c', d.toBC = .mutLoan β (latestFuture τ_f τs) → Write c R d c' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
        (.mutBorrow β' τ_f' τ_p₁))
    (hxf : ∀ d c', d.toBC = .mutLoan β (latestFuture τ_f τs) → Write c R d c' →
      Env.ArbContentXF_m431B D Δ Γ Ω i Q c c' R) :
    ∃ out, Env.PostWalkStepAWc_m419I D Δ Γ Ω (Ω.update i out) := by
  classical
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨-, hwfc, -⟩ := hwfK₀
  have hcwf : c.WellFormed D Δ Γh (Value.alphaAt Γh ∅ root Q) := by
    simpa only [Value.alphaAt] using hwfc
  have hPf := Value.LoanSpineAlong.foldedSpine R hP
  have hwfn := Value.WellFormed.read_at_spine hrn hcwf hPf
  have hwT : (BC.Ty.resLoan α τ_p v_c.toBC β (latestFuture τ_f τs)).WellFormed D Δ.toBC := by
    have h := (hwfn.weak hD).toBCWF
    simpa only [Value.toBC] using h
  obtain ⟨Α'', ins, hf⟩ := hF
  by_cases hαd : BC.LftDead Γh α
  · obtain ⟨hsub, hfb⟩ := hf.resDemote_m458B hD hwT hαd
    exact Env.ExitWrapDRStepActC_m419I.of_demote_m458B hwf hhw hget hcur hQ hrK hP hrn hsub hfb
      hopen (fun c' hw => hre _ c' (by simp [Value.toBC]) hw)
      (fun c' hw => hxf _ c' (by simp [Value.toBC]) hw)
  · have hwfn₀ := hwfn
    obtain ⟨hαα₀, hβ₀β, hα₀β₀, -⟩ := hwfn₀
    have hab : BC.LftLe Γh α β := (hαα₀.trans hα₀β₀).trans hβ₀β
    have hβd : ¬ BC.LftDead Γh β := fun hd => hαd (hd.leDead hab)
    obtain ⟨b, hbeq⟩ : ∃ b, β = some b := by
      cases β with
      | none => exact absurd (.emptyDead rfl) hβd
      | some b => exact ⟨b, rfl⟩
    have hb : BC.LftLive Γh b := Classical.byContradiction fun hn => hβd (.dead hbeq hn)
    have hself := hf.resSelf_m458B hD hwT hab
    have hfi : BC.Forgettable D Δ.toBC Γh Α'' true
        (BC.Ty.resLoan α τ_p v_c.toBC β (latestFuture τ_f τs)) := by
      cases ins with
      | true => exact hf
      | false => exact hf.to_inside
    obtain ⟨-, -, -, -, hwτf, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwT
    have hrAll : Read root (Q ++ .loan :: R) (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) :=
      hrK.append (Read.cons_iff.mpr ⟨c, rfl, hrn⟩)
    have haln : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).AllValidLifetimes Γh :=
      (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
    obtain ⟨-, -, -, -, -, -, hτfv, hτsv⟩ := haln
    have hτNal : (latestFuture τ_f τs).ValidLifetimes Γh := by
      rcases List.mem_cons.mp (latestFuture_mem τ_f τs) with h | h
      · rw [h]
        exact hτfv
      · exact hτsv _ h
    have hnto : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).toBC =
        BC.Ty.resLoan α τ_p v_c.toBC β (latestFuture τ_f τs) := by
      simp only [Value.toBC]
    have hkill : BC.Subtype D Δ.toBC (Γh.killOpt (some b))
        (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) c R)
        (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).toBC (latestFuture τ_f τs) := by
      rw [← hbeq, hnto]
      exact hself.mono_alpha (Finset.empty_subset _)
    have hto : (Value.virtualMutLoan b b (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)
        (latestFuture τ_f τs) []).toBC = .mutLoan β (latestFuture τ_f τs) := by
      simp [Value.toBC, latestFuture, hbeq]
    obtain ⟨R', ℓ', α₀', α', τ_p_0', τ_p', v, hR', hbR', hvR'⟩ := hopen
    exact Env.ExitWrapDRStepActC_m419I.of_vmlRes_m458B hwf hhw hget hcur hQ hrK hP hrn hb
      hkill ⟨Α'', hnto ▸ hfi⟩ hwτf hτNal
      ⟨.loan :: R', ℓ', α₀', α', τ_p_0', τ_p', v, Read.cons_iff.mpr ⟨v_c, rfl, hR'⟩,
        by simpa using hbR',
        Value.NoVmlAlong.cons (fun _ _ _ _ _ he => by cases he) rfl hvR'⟩ rfl
      (fun c' hw => hre _ c' hto hw) (fun c' hw => hxf _ c' hto hw)

/-- **DEMOTE at a focused activation whose filtered index is dead** (round m458B; m452I's
    `x2_demote_m452I`, crate RLA): the core premise and the activation guard give (D2). -/
theorem Env.ExitWrapDRStepActC_m419I.of_resX2Dead_m458B {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty}
    {β' : Option Lifetime} {τ_f' : BC.Ty} {c : Value} {R : PathElems} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value}
    {vis : Bool} {Α' : BC.LftSet} {e : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResBorrow a τ_p₁ β' τ_f' c))
    (hP : c.LoanSpineAlong false R)
    (hrn : Read c R (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs))
    (hΑ : ∀ b ∈ BC.LftSet.filterLe (Env.hctx Γ Ω) α Α', BC.LftDead (Env.hctx Γ Ω) b)
    (hs : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (BC.LftSet.filterLe (Env.hctx Γ Ω) α Α') v_c.toBC e)
    (hg : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) ∅ false (.mutBorrow none τ_p e))
    (hopen : ∃ (R' : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
      (τ_p_0' τ_p' : BC.Ty) (v : Value),
      Read v_c R' (.mutBorrow ℓ' α₀' α' τ_p_0' τ_p' v) ∧ PathElem.bot ∉ R' ∧ v_c.NoVmlAlong R')
    (hre : ∀ c', Write c R (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) c' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
        (.mutBorrow β' τ_f' τ_p₁))
    (hxf : ∀ c', Write c R (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) c' →
      Env.ArbContentXF_m431B D Δ Γ Ω i Q c c' R) :
    ∃ out, Env.PostWalkStepAWc_m419I D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfK₀ := hwfK
  obtain ⟨-, hwfc, -⟩ := hwfK₀
  have hcwf : c.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) := by
    simpa only [Value.alphaAt] using hwfc
  have hwfn := Value.WellFormed.read_at_spine hrn hcwf (Value.LoanSpineAlong.foldedSpine R hP)
  have hwT : (BC.Ty.resLoan α τ_p v_c.toBC β (latestFuture τ_f τs)).WellFormed D Δ.toBC := by
    have h := (hwfn.weak hD).toBCWF
    simpa only [Value.toBC] using h
  obtain ⟨hpc, -, hwp, hwc, -⟩ := BC.Ty.WellFormed.resLoan_iff.mp hwT
  have hwm : (BC.Ty.mutBorrow none τ_p v_c.toBC).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc, hwp, hwc, by simp [BC.LftVar.ClosedIn]⟩
  obtain ⟨hsub, hfb⟩ := BC.x2_demote_m458B hD hΑ hs hg hwm
  exact Env.ExitWrapDRStepActC_m419I.of_demote_m458B hwf hhw hget hcur hQ hrK hP hrn hsub hfb
    hopen hre hxf

end BorrowCheck.LLBCA

end
