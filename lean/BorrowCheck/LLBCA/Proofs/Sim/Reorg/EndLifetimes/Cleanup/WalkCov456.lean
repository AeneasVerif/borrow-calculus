module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkMeasureArl
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WalkCover437
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.LoanSpineCross
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PinDescend456

/-!
# The walk and the cover's narrowed subject class (round m456A)

`reports/bc3-wA-m456.md`, items (a) and (b). The cover's subjects are narrowed to the reader's
exact shape (`Value.ArlFml_m456A`: `M` below `ARL(…, FML(γ, v))`, structural in `v`). Two
step-level facts of the post-phase walk about that class:

* (a) `Env.AWcArb_m456A.noCross_m456A`: an AWc step (which wraps a node on a loan spine of an
  activated reserved BORROW, `Env.AWcArb_m456A`, the proof-side restriction of round m456A) never
  crosses such a subject visibly: if the wrap position lies strictly below `M`, the path from `M`'s
  content to it passes the ARB (opaque), so `M`'s BC view does not see the write;
* (b) `Value.HoldsLiveResW.not_arlFml_m456A`: an ARL the walk creates (the `arl` leaf of
  `Value.RaiseWrap`, ARL-LIFT) wraps a holder of a live reservation (`Value.HoldsLiveResW`), so it
  is never the ARL of a subject of the class (the fake loan's child is a holder, never the start of
  a structural path to a mutable borrow);
* (c) at a state where the pinning invariant holds (the walk's start, `ReorgEnd.pinStart_m451A`),
  `Env.PinInv_m447A.covFM_m456A`: every cover subject of a relevant root outside the entry cover is
  itself forgettable (F_M), by the descent `Env.ForgCov_m388A.self_m456A`; the cover form carried
  along the walk is `Env.WalkFM_m456A` (it gives the cover `Env.WalkCov_m437A`).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **(b) A walk-created ARL makes no subject of the cover's class** (round m456A): the content
    `N` of an ARL the walk writes holds a live reservation (`Value.HoldsLiveResW`); were it a fake
    mutable loan `FML(γ, v)`, `v` would hold one too, and a holder is neither a mutable borrow nor
    the start of a structural loan-spine step. -/
theorem Value.HoldsLiveResW.not_arlFml_m456A {N : Value} (hN : N.HoldsLiveResW)
    {γ : Option Lifetime} {v : Value} (hNv : N = .fakeMutLoan γ v) {S : PathElems}
    (hsp : v.LoanSpineAlong false S) (hst : PathElems.StructSteps_m456A S) {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : Read v S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) : False := by
  subst hNv
  have hv : v.HoldsLiveResW := hN
  cases S with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exact hv
  | cons e S' =>
      have he := hst e (List.mem_cons_self ..)
      cases v with
      | resLoan res =>
          cases res with
          | false => exact hv
          | true =>
              rcases he with rfl | ⟨i, rfl⟩
              · simp [Value.LoanSpineAlong] at hsp
              · simp [Value.LoanSpineAlong] at hsp
      | shrLoan | fakeMutLoan | ifThenElse =>
          rcases he with rfl | ⟨i, rfl⟩
          · simp [Value.LoanSpineAlong] at hsp
          · simp [Value.LoanSpineAlong] at hsp
      | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
        | pinnedMutBorrow | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow
        | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | adt | bot
        | fnPtr => exact hv

/-- An activated reserved loan crossed by a loan spine without activation is impossible. -/
theorem Value.LoanSpineAlong.not_arl_m456A {c y : Value} {X Y : PathElems}
    (h : c.LoanSpineAlong false (X ++ .loan :: Y)) {a : Option Lifetime} {τ_p τ_c : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} (hy : Read c X (.activatedResLoan a τ_p τ_c β τ_f y)) :
    False := by
  have h' := Value.LoanSpineAlong.read_suffix X h hy
  simp [Value.LoanSpineAlong] at h'

/-- **(a) An AWc step does not visibly cross a subject of the cover's class** (round m456A): the
    wrap position `π` lies on a loan spine of an ARB's content (`Env.AWcArb_m456A`); if it lies
    strictly below a mutable borrow `M` of the class (`π.projs = P ++ deref :: S`), then the ARB is
    strictly below `M` too, and `M`'s content does not see `π` (`¬ w.VisibleAlong S`). The other
    relative positions are impossible: the ARB above `M` would be the subject's ARL, its fake loan,
    a structural node of the fake loan's content, or would have the ARL on its content's loan spine
    without activation. -/
theorem Env.AWcArb_m456A.noCross_m456A {Ω : Env} {π : Path} {root : Value}
    (hl : Ω.lookup π.pos = some root) (harb : Env.AWcArb_m456A Ω π) {P S : PathElems}
    (hπ : π.projs = P ++ .deref :: S) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hM : Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hcls : root.ArlFml_m456A P) : ¬ w.VisibleAlong S := by
  obtain ⟨Q, Pw, a, τ_p₁, β, τ_f, c, hQ, hu, hsp⟩ := harb
  have hrQ : Read root Q (.activatedResBorrow a τ_p₁ β τ_f c) := (EnvRead.root_iff_m380A hl).mp hu
  obtain ⟨Q', S', a', τ_p', τ_c', β', τ_f', γ, v, hP, hrA, hspv, hst⟩ := hcls
  have hrc : Read (.activatedResBorrow a τ_p₁ β τ_f c) [.loan] c :=
    Read.cons_iff.mpr ⟨c, rfl, .base rfl rfl⟩
  rw [hπ] at hQ
  rcases List.append_eq_append_iff.mp hQ with ⟨c₁, hQP, hrest⟩ | ⟨a₁, hPQ, hrest⟩
  · /- `Q = P ++ c₁`: the ARB strictly below `M` -/
    cases c₁ with
    | nil => simp at hrest
    | cons x c₂ =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, hS⟩ := hrest
        intro hvis
        rw [hQP] at hrQ
        obtain ⟨m, hm, hmu⟩ := hrQ.split
        obtain rfl := Read.det hm hM
        obtain ⟨c₃, hc₃, hwu⟩ := Read.cons_iff.mp hmu
        simp only [Value.childAt, Option.some.injEq] at hc₃
        subst hc₃
        rw [hS] at hvis
        have hu' := ((Read.visibleAlong_append hwu _).mp hvis).2
        simp [Value.VisibleAlong] at hu'
  · /- `P = Q ++ a₁`: `M` at or below the ARB — impossible -/
    exfalso
    cases a₁ with
    | nil => simp at hrest
    | cons x a₂ =>
        simp only [List.cons_append, List.cons.injEq] at hrest
        obtain ⟨rfl, hPw⟩ := hrest
        have hE : Q' ++ .loan :: .loan :: S' = Q ++ .loan :: a₂ := hP.symm.trans hPQ
        rcases List.append_eq_append_iff.mp hE with ⟨d, hQQ', hd⟩ | ⟨b, hQ'Q, hb⟩
        · /- the ARB at `Q = Q' ++ d` -/
          cases d with
          | nil =>
              rw [List.append_nil] at hQQ'
              rw [hQQ'] at hrQ
              cases Read.det hrA hrQ
          | cons y d' =>
              simp only [List.cons_append, List.cons.injEq] at hd
              obtain ⟨rfl, hd'⟩ := hd
              cases d' with
              | nil =>
                  have hrF : Read root (Q' ++ [.loan]) (.fakeMutLoan γ v) :=
                    hrA.append (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  rw [← hQQ'] at hrF
                  cases Read.det hrF hrQ
              | cons z d'' =>
                  simp only [List.cons_append, List.cons.injEq] at hd'
                  obtain ⟨rfl, hd''⟩ := hd'
                  have hm : PathElem.loan ∈ S' := by
                    rw [hd'']
                    exact List.mem_append_right _ (List.mem_cons_self ..)
                  rcases hst _ hm with h | ⟨i, h⟩
                  · cases h
                  · cases h
        · /- the ARL at `Q' = Q ++ b` -/
          cases b with
          | nil =>
              rw [List.append_nil] at hQ'Q
              rw [hQ'Q] at hrA
              cases Read.det hrA hrQ
          | cons y b' =>
              simp only [List.cons_append, List.cons.injEq] at hb
              obtain ⟨rfl, hb'⟩ := hb
              rw [hQ'Q] at hrA
              obtain ⟨m, hm, hmA⟩ := hrA.split
              obtain rfl := Read.det hm hrQ
              obtain ⟨c₂, hc₂, hcA⟩ := Read.cons_iff.mp hmA
              simp only [Value.childAt, Option.some.injEq] at hc₂
              subst hc₂
              rw [hPw, hb'] at hsp
              exact Value.LoanSpineAlong.not_arl_m456A (by simpa using hsp) hcA

/-- Proof-only (round m456A, `reports/bc3-wA-m456.md`): **every subject of the walk's cover is
    itself forgettable** (F_M, the first disjunct of `Env.CovAt_m437A`), in `Γ^Ω`. The form the
    post-phase walk carries for the narrowed class (`Value.ArlFml_m456A`): no walk step crosses
    such a subject visibly (items (a), (b)). -/
def Env.WalkFM_m456A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (E : String → Prop)
    (Ω : Env) : Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Env.CovSubj_m437A Γ E Ω π x root ℓ α₀ α τ_p_0 τ_p w →
    ∃ (Α : BC.LftSet) (ins : Bool),
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α ins (.mutBorrow (some α) τ_p w.toBC)

/-- F_M at every subject is the walk's cover. -/
theorem Env.WalkFM_m456A.cov_m456A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω : Env} (h : Env.WalkFM_m456A D Δ Γ E Ω) : Env.WalkCov_m437A D Δ Γ E Ω :=
  fun π x root ℓ α₀ α τ_p_0 τ_p w hs => .inl (h π x root ℓ α₀ α τ_p_0 τ_p w hs)

/-- **(c) F_M at a cover subject from the pinning invariant** (round m456A): a subject of the
    walk's cover at `s` is a pinnable subject of `Env.PinInv_m447A` (its initial lifetime passes
    the gate, `hg`; the invariant's chain predicate is below `s`'s chain, `hH`; a pin path is
    `var`-free); at a relevant root (`hR`) outside the entry cover (`hEC`) it has a forgettable
    ancestor-or-self, which descends to `M` itself (`Env.ForgCov_m388A.self_m456A`). -/
theorem Env.PinInv_m447A.covFM_m456A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {s : Env} {Ξ : BC.LftCtx} {R : Nat → Prop} {EC : Path → Prop}
    {g : Lifetime → Prop} {H : Lifetime → Lifetime → Prop} (hD : D.WellFormed)
    (hJ : Env.PinInv_m447A D Δ Ξ R EC g H s) (hΞ : Env.hctx Γ s = Ξ)
    (hah : ∀ b v, (b, v) ∈ s.bindings → v.AnchorsHidden)
    (hwf : ∀ p ∈ s.bindings, ∃ (Α : BC.LftSet) (ad : Bool), p.2.WellFormed D Δ Ξ Α ad)
    (hg : ∀ a, a ∈ s.hidden → a ∉ Env.prot Γ s → g a)
    (hH : ∀ α₀ η, H α₀ η → η = α₀ ∨ η ∈ s.chain α₀) {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hs : Env.CovSubj_m437A Γ E s π x root ℓ α₀ α τ_p_0 τ_p w) (hR : R π.pos) (hEC : ¬ EC π) :
    ∃ (Α : BC.LftSet) (ins : Bool),
      BC.Forgettable D Δ.toBC (Env.hctx Γ s) Α ins (.mutBorrow (some α) τ_p w.toBC) := by
  obtain ⟨-, -, hget, hrr, hpa, hal, hα₀, hα₀p, -, -, -, -⟩ := hs
  have hl : s.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hpin : ∀ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (y : Value),
      π.projs = P₁ ++ e :: P₂ → EnvRead s ⟨π.pos, P₁⟩ y → ¬ y.PinBlocks (H α₀) :=
    fun P₁ e P₂ y hP hy hb => hal P₁ e P₂ y hP ((EnvRead.root_iff_m380A hl).mp hy)
      (hb.mono fun η h => hH α₀ η h)
  have hsubj : Env.PinSubj_m447A g H s π :=
    ⟨ℓ, α₀, some α, τ_p_0, τ_p, w, .base hl hrr, hg α₀ hα₀ hα₀p, hpa.var_not_mem, hpin⟩
  rcases hJ π hR hsubj with hc | hc
  · obtain ⟨Α, ins, hf⟩ := hc.self_m456A hD hah hwf (.base hl hrr) hpa.var_not_mem hpin
    refine ⟨Α, ins, ?_⟩
    rw [hΞ]
    simpa [Value.toBC, BC.LftVar.ofOpt] using hf
  · exact absurd hc hEC

/-- **(a) F_M across an AWc step** (round m456A): the step's dead wrap is a one-node rewrite
    (`Value.covRw_deadWrap_m437A`) at a position on a loan spine of an ARB's content
    (`Env.AWcArb_m456A`). A subject of the target was one of the source (`Value.covRw_readBack_m437A`
    and the class transports of the exit pass), with the same content, or crossed by the write; a
    crossed subject of the class does not see the write (`Env.AWcArb_m456A.noCross_m456A`), so its
    BC view, hence F_M, is kept (`Write.toBC_invisible_m437A`). -/
theorem Env.WalkFM_m456A.awc_m456A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (h : Env.WalkFM_m456A D Δ Γ E Ω)
    (hs : Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hanc : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) : Env.WalkFM_m456A D Δ Γ E Ω' := by
  obtain ⟨-, πw, n, d, hrn, hwd, hdw, -, -, -, -, harb⟩ := hs
  obtain ⟨root₀, out, hl, hwr, rfl⟩ : ∃ root₀ out, Ω.lookup πw.pos = some root₀ ∧
      Write root₀ πw.projs d out ∧ Ω' = Ω.update πw.pos out := by
    cases hwd with
    | base hl hwr he => exact ⟨_, _, hl, hwr, he⟩
  have hrn₀ : Read root₀ πw.projs n := (EnvRead.root_iff_m380A hl).mp hrn
  obtain ⟨b, hgetb⟩ : ∃ b, Ω.bindings[πw.pos]? = some (b, root₀) := by
    simp only [Env.lookup] at hl
    obtain ⟨⟨b, r⟩, hbr, hr⟩ := Option.map_eq_some_iff.mp hl
    simp only at hr
    subst hr
    exact ⟨b, hbr⟩
  intro π x root' ℓ α₀ α τ_p_0 τ_p w' hsubj
  obtain ⟨hcur, hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv, hasp⟩ := hsubj
  have hP : Env.prot Γ (Ω.update πw.pos out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  have hch : Env.chain (Ω.update πw.pos out) α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm hhid hanc α₀
  have hK : Env.hctx Γ (Ω.update πw.pos out) = Env.hctx Γ Ω := Env.hctx_congr hhid hanc
  rw [hK]
  rw [hP] at hα₀p hαp
  rw [hhid α₀] at hα₀
  rw [hhid α] at hα
  rw [hch] at hal
  have hcur' : ¬ Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at hcur ⊢
    rwa [Env.curFrame_bindings_length_update] at hcur
  rw [Env.bindings_update Ω πw.pos out hgetb] at hget'
  by_cases hπi : π.pos = πw.pos
  · rw [hπi, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hgetb).1] at hget'
    simp only [Option.some.injEq, Prod.mk.injEq] at hget'
    obtain ⟨rfl, rfl⟩ := hget'
    have hget₀ : Ω.bindings[π.pos]? = some (.named x, root₀) := hπi ▸ hgetb
    /- round m507A: no subject lies at or below the leaf (every mutable borrow of a leaf is below
       a node blocking pinning, `Value.ActLeaf_m452I.nonext_m507A`; the SLR-W leaf is no one-node
       rewrite of the cover: its top wrap has a pin child) -/
    have hSn : ∀ U, π.projs ≠ πw.projs ++ U := Value.ActLeaf_m452I.nonext_m507A hdw hwr hrr hal
    have hpa₀ : root₀.PinAlong π.projs := hwr.pinAlong_back hpa hSn
    have hal₀ : root₀.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs := by
      intro P₁ e P₂ y hP₁ hy hb
      have hQ₁ : ∀ U, P₁ ≠ πw.projs ++ U := fun U hU =>
        hSn (U ++ e :: P₂) (by rw [hP₁, hU]; simp)
      obtain ⟨y', hy', hrel'⟩ := Write.read_fwd_nonext hwr hrn₀ hQ₁ hy
      refine hal P₁ e P₂ y' hP₁ hy' ?_
      rcases hrel' with rfl | ⟨T, hWT, hwT, -⟩
      · exact hb
      · cases T with
        | nil => exact (hQ₁ [] (by simp [hWT])).elim
        | cons e₁ T => exact ((Write.head_cons hwT).1 _).mpr hb
    have hnv₀ : ¬ root₀.VisibleAlong π.projs := fun hv => hnv ((hwr.visibleAlong_nonext hSn).mpr hv)
    have hasp₀ : root₀.ArlFml_m456A π.projs :=
      Value.arlFml_back_nonext_m456A hwr hrn₀ hSn hpa hasp
    obtain ⟨m, hm₀, hrel⟩ := Write.read_back_nonext hwr hrn₀ hSn hrr
    rcases hrel with rfl | ⟨S, hS, hwo, -⟩
    · exact h π x root₀ ℓ α₀ α τ_p_0 τ_p w'
        ⟨hcur', hnE, hget₀, hm₀, hpa₀, hal₀, hα₀, hα₀p, hα, hαp, hnv₀, hasp₀⟩
    · cases S with
      | nil => exact (hSn [] (by simp [hS])).elim
      | cons e S' =>
          obtain ⟨w₀, hw₀, hww, rfl⟩ := Write.cons_inv_mutBorrow hwo
          rw [hw₀] at hm₀
          obtain ⟨Α, ins, hf⟩ := h π x root₀ ℓ α₀ α τ_p_0 τ_p w₀
            ⟨hcur', hnE, hget₀, hm₀, hpa₀, hal₀, hα₀, hα₀p, hα, hαp, hnv₀, hasp₀⟩
          have hvs := Env.AWcArb_m456A.noCross_m456A hl harb hS hm₀ hasp₀
          have heq := Write.toBC_invisible_m437A hww hvs
          exact ⟨Α, ins, by simpa only [Value.toBC, heq] using hf⟩
  · rw [List.getElem?_set_ne (Ne.symm hπi)] at hget'
    exact h π x root' ℓ α₀ α τ_p_0 τ_p w'
      ⟨hcur', hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv, hasp⟩

end BorrowCheck.LLBCA

end
