module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkRCKind620

/-!
# The post-phase walk by RC-W (round m625A)

Proof-only (`reports/bc3-wA-m625.md`; design `reports/bc3-wI-m614.md`, staged by round m620A,
`reports/bc3-wA-m620.md`; ANCH-N of `reports/bc3-wC-m624.md`). The walk takes ONE kind of step,
RC-W (`Env.PostWalkStepRC_m620A`, the seventh disjunct of `Env.PostWalkStep`), at every state that
is not done:

* a state that is not done has a current-frame failing subject of the trigger cover — a walk
  trigger (`Env.walkTrig_iff_m140D`: an outer one is refuted, `outer_false_m358C`; its reduced
  subject fails (R), `curView_m386B`) or a failing ARB-direct subject (`M620A.arbView`,
  `M620A.arbPin`);
* the UNRESTRICTED trigger cover (`Env.TrigCovAll_m620A`, at the walk's start
  `ReorgEnd.walkStartTrigAll_m620A`, kept by RC-W `M620A.trigCovAll_rcw`) gives it a dead-good node
  at a visible prefix, where RC-W is a step lowering the number of failing subjects
  (`M620A.rcw_kind`, `M614I.B`) and keeping the rest of the End-exit kit;
* the walk is an induction on `M614I.B`.

It replaces the trigger-driven dispatch of `Cleanup/PostWalkKit.lean` and its open cases (the six
rows of the former `Env.ProgressOpen`, deleted with `Env.ProgressOpen.residue_TODO`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

namespace M625A

open Classical M614I

/-- Proof-only: **the view-pinnable subjects** (`Env.TrigSubjV_m625A`). -/
def FailSetV (Γ : BC.LftCtx) (Ω : Env) : Set Path :=
  {π | ∃ (x : String) (root : Value) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Env.TrigSubjV_m625A Γ Ω π x root ℓ α₀ a τ_p_0 τ_p w}

/-- The view-pinnable subjects are finitely many. -/
theorem failSetV_finite (Γ : BC.LftCtx) (Ω : Env) : (FailSetV Γ Ω).Finite := by
  have hfin : ∀ pos ∈ {p : Nat | p < Ω.bindings.length},
      ((fun P => (⟨pos, P⟩ : Path)) '' {P | ∃ b root u, Ω.bindings[pos]? = some (b, root) ∧
        Read root P u}).Finite := by
    intro pos _
    refine Set.Finite.image _ ?_
    cases hb : Ω.bindings[pos]? with
    | none =>
        refine Set.Finite.subset Set.finite_empty ?_
        rintro P ⟨b, root, u, h, -⟩
        cases h
    | some p =>
        refine Set.Finite.subset (readPaths_finite (sizeOf p.2) p.2 rfl) ?_
        rintro P ⟨b, root, u, h, hr⟩
        cases h
        exact ⟨u, hr⟩
  refine Set.Finite.subset (Set.Finite.biUnion (Set.finite_lt_nat _) hfin) ?_
  rintro ⟨pos, P⟩ ⟨x, root, ℓ, α₀, a, τ_p_0, τ_p, w, -, hb, hr, -⟩
  refine Set.mem_biUnion (x := pos) (List.getElem?_eq_some_iff.mp hb).1 ⟨P, ⟨_, root, _, hb, hr⟩, rfl⟩

/-- The view-pinnable walk measure: number of `Env.TrigSubjV_m625A` paths. -/
noncomputable def BV (Γ : BC.LftCtx) (Ω : Env) : Nat :=
  (failSetV_finite Γ Ω).toFinset.card

theorem BV_lt {Γ : BC.LftCtx} {Ω Ω' : Env} (h : FailSetV Γ Ω' ⊂ FailSetV Γ Ω) :
    BV Γ Ω' < BV Γ Ω :=
  Finset.card_lt_card ((Set.Finite.toFinset_ssubset_toFinset).mpr h)

theorem BV_le {Γ : BC.LftCtx} {Ω Ω' : Env} (h : FailSetV Γ Ω' ⊆ FailSetV Γ Ω) :
    BV Γ Ω' ≤ BV Γ Ω :=
  Finset.card_le_card ((Set.Finite.toFinset_subset_toFinset).mpr h)

theorem B_le {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : FailSet D Δ Γ Ω' ⊆ FailSet D Δ Γ Ω) : B D Δ Γ Ω' ≤ B D Δ Γ Ω :=
  Finset.card_le_card ((Set.Finite.toFinset_subset_toFinset).mpr h)

/-- **RC-W creates no `Env.TrigSubjV_m625A` subject and leaves none in the realized content**
    (inside `c'`: refuted in 4 lines by `M614I.ec_views`; elsewhere: pulled back to `Ω`). -/
theorem failSetV_rcw {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String}
    {root out X c c' : Value} {Q : PathElems} {e : PathElem} {κ : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hrX : Read root Q X)
    (hvQ : root.VisibleAlong Q) (hpc : X.pinChildAt e = some c) (hcomp : Comp D X e κ)
    (hwc : Write root (Q ++ [e]) c' out) (hto' : c'.toBC = κ) (hsat : Sat D c')
    (h0 : Carry0 D Δ Γ Ω (Ω.update i out)) :
    ∀ π ∈ FailSetV Γ (Ω.update i out), π ∈ FailSetV Γ Ω ∧
      ¬ (π.pos = i ∧ ∃ S, π.projs = Q ++ e :: S) := by
  obtain ⟨-, hinv', -, hh, ha, -, -, -, -, -⟩ := h0
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hP' : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω := Env.prot_congr_perm rfl fun q => by rw [ha]
  have hch : ∀ a, Env.chain (Ω.update i out) a = Env.chain Ω a :=
    fun a => Env.chain_congr_perm (fun x => by rw [hh]) (fun q => by rw [ha]) a
  have hlen : (Ω.update i out).curFrame.bindings.length = Ω.curFrame.bindings.length :=
    Env.curFrame_bindings_length_update Ω i out
  have hget' : (Ω.update i out).bindings[i]? = some (.named x, out) := bindings_update_self hget
  have hmem' : (BC.Binder.named x, out) ∈ (Ω.update i out).bindings := List.mem_of_getElem? hget'
  have hcX : X.childAt e = some c := Value.pinChildAt_childAt hpc
  obtain ⟨hcomp', hpc', -, htoX, hnmb⟩ := Comp.set_self (c' := c') hpc hcomp
  have hwQ : Write root Q (X.setChildTuD e c') out := lift_child hrX hcX hwc
  have hvQ' : out.VisibleAlong Q := (hwQ.visibleAlong_iff Q fun e' S' he' => by
    have := congrArg List.length he'; simp at this).mpr hvQ
  have hrc : Read root (Q ++ [e]) c := hrX.append (Read.cons_iff.mpr ⟨c, hcX, .base rfl rfl⟩)
  rintro π ⟨x', root', ℓ, α₀, a, τ_p_0, τ_p, w, hcurN, hb', hr', hpa', hpin', hah, hap⟩
  have hah₀ : a ∈ Ω.hidden := by rwa [hh] at hah
  have hap₀ : a ∉ Env.prot Γ Ω := by rwa [hP'] at hap
  have hcur₀ : ¬ Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at hcurN ⊢
    rwa [hlen] at hcurN
  by_cases hpos : π.pos = i
  · obtain ⟨pos, P⟩ := π
    simp only at hpos
    subst pos
    rw [hget'] at hb'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    simp only at hr' hpa' hpin' ⊢
    by_cases hbelow : ∃ S, P = Q ++ e :: S
    · exfalso
      obtain ⟨S, rfl⟩ := hbelow
      have hP2 : Q ++ e :: S = (Q ++ [e]) ++ S := by simp
      have hpinS := hpin'
      rw [hP2] at hr' hpa'
      obtain ⟨m, hm, hmS⟩ := Read.split hr'
      cases Read.det hm hwc.readback
      obtain ⟨Q', k', R', T', n', hdr', τs', vs', ηs', ζ', φ', hEq, hrF, haη⟩ :=
        ec_views (hinv'.hiddenWf.2.2.1 x out hmem') hwQ.readback hvQ' hpc' hcomp' hto' hsat
          (Value.PinAlong.append_left hpa' hwc.readback) hmS hah
      exact hpinS Q' (.field k') R' _ hEq hrF
        ⟨a, by simpa [Value.ownHidden, Value.foldInfo] using haη, .inl rfl⟩
    · have hU : ∀ T, P ≠ (Q ++ [e]) ++ T := fun T hT => hbelow ⟨T, by simpa using hT⟩
      have hpa₀ : root.PinAlong P := Write.pinAlong_back hwc hpa' hU
      have hpin₀ : root.PinnableAlong (fun η => η = a ∨ η ∈ Ω.chain a) P := by
        refine Write.pinnable_nonext_back_m463B hwc hrc hU ?_
        simpa only [hch] using hpin'
      have hE : EnvRead (Ω.update i out) ⟨i, P⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
        .base (by simp [Env.lookup, hget']) hr'
      have hwE2 : EnvWrite Ω ⟨i, Q ++ [e]⟩ c' (Ω.update i out) := .base hl hwc rfl
      have hwE : EnvWrite Ω ⟨i, Q⟩ (X.setChildTuD e c') (Ω.update i out) := .base hl hwQ rfl
      refine ⟨?_, fun h => hbelow h.2⟩
      rcases EnvWrite.read_cases hwE2 hE with ⟨-, hrE⟩ | ⟨S, hS, -⟩ | ⟨S, hπ, hne, -⟩
      · obtain ⟨b₁, v₁, hb₁, hr₁⟩ := EnvRead.iff_bindings.mp hrE
        rw [hget] at hb₁
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
        exact ⟨x, root, ℓ, α₀, a, τ_p_0, τ_p, w, hcur₀, hget, hr₁, hpa₀, hpin₀, hah₀, hap₀⟩
      · exact absurd ⟨S, by simpa using congrArg Path.projs hS⟩ hbelow
      · rcases EnvWrite.read_cases hwE hE with ⟨-, hrE⟩ | ⟨S', hS', hrS'⟩ | ⟨S', hπ', hne', old, hold, hwo⟩
        · obtain ⟨b₁, v₁, hb₁, hr₁⟩ := EnvRead.iff_bindings.mp hrE
          rw [hget] at hb₁
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
          exact ⟨x, root, ℓ, α₀, a, τ_p_0, τ_p, w, hcur₀, hget, hr₁, hpa₀, hpin₀, hah₀, hap₀⟩
        · exfalso
          have h1 : (Q ++ [e]).length = (P ++ S).length := congrArg (fun π : Path => π.projs.length) hπ
          have h2 : P = Q ++ S' := congrArg Path.projs hS'
          have hSl := List.length_pos_iff.mpr hne
          cases S' with
          | nil =>
              simp only [List.append_nil] at h2
              subst h2
              exact hnmb _ _ _ _ _ _ (Read.det hrS' (.base rfl rfl)).symm
          | cons e' S'' =>
              subst h2
              rw [List.length_append, List.length_append, List.length_append, List.length_cons,
                List.length_cons, List.length_nil] at h1
              omega
        · obtain ⟨w₀, rfl, -⟩ := Env.contentAbove_toBC (EnvRead.base hl hrX) htoX hπ' hne' hold hwo
          obtain ⟨b₁, v₁, hb₁, hr₁⟩ := EnvRead.iff_bindings.mp hold
          rw [hget] at hb₁
          obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
          exact ⟨x, root, ℓ, α₀, a, τ_p_0, τ_p, w₀, hcur₀, hget, hr₁, hpa₀, hpin₀, hah₀, hap₀⟩
  · have hb₀ : Ω.bindings[π.pos]? = some (.named x', root') := by
      rw [← hb']
      rw [Env.bindings_update Ω i out hget, List.getElem?_set_ne (Ne.symm hpos)]
    refine ⟨⟨x', root', ℓ, α₀, a, τ_p_0, τ_p, w, hcur₀, hb₀, hr', hpa', ?_, hah₀, hap₀⟩,
      fun ⟨h, _⟩ => hpos h⟩
    simpa only [hch] using hpin'

/-- **RC-W keeps `Env.TrigCovAllV_m625A`**: inside `c'` vacuous by `M614I.ec_views`; elsewhere
    the subject pulls back to `Ω` and its visible cover node carries forward via `M620A.visNode_fwd`. -/
theorem trigCovAllV_rcw {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x₀ : String}
    {root out X c c' : Value} {Q : PathElems} {e₀ : PathElem} {κ : BC.Ty}
    (h : Env.TrigCovAllV_m625A D Δ Γ Ω)
    (hget : Ω.bindings[i]? = some (.named x₀, root)) (hrX : Read root Q X)
    (hvQ : root.VisibleAlong Q) (hpc : X.pinChildAt e₀ = some c) (hcomp : Comp D X e₀ κ)
    (hwc : Write root (Q ++ [e₀]) c' out) (hto' : c'.toBC = κ) (hsat : Sat D c')
    (h0 : Carry0 D Δ Γ Ω (Ω.update i out)) :
    Env.TrigCovAllV_m625A D Δ Γ (Ω.update i out) := by
  obtain ⟨-, hinv', -, hh, ha, -, -, -, -, -⟩ := h0
  have hhid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hh]
  have hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [ha]
  have hcX : X.childAt e₀ = some c := Value.pinChildAt_childAt hpc
  obtain ⟨hop, hop'⟩ := M620A.Comp.noVis hcomp c'
  obtain ⟨hcomp', hpc', -, hbc, hK'mb⟩ := Comp.set_self (c' := c') hpc hcomp
  have hw : Write root Q (X.setChildTuD e₀ c') out := lift_child hrX hcX hwc
  have hvQ' : out.VisibleAlong Q := (hw.visibleAlong_iff Q fun e' S' he' => by
    have := congrArg List.length he'; simp at this).mpr hvQ
  have hrc : Read root (Q ++ [e₀]) c := hrX.append (Read.cons_iff.mpr ⟨c, hcX, .base rfl rfl⟩)
  have hP : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := Env.hctx_congr hhid hanc
  have hget' : (Ω.update i out).bindings[i]? = some (.named x₀, out) := bindings_update_self hget
  have hmem' : (BC.Binder.named x₀, out) ∈ (Ω.update i out).bindings := List.mem_of_getElem? hget'
  intro π x root' ℓ α₀ a τ_p_0 τ_p w' hs'
  obtain ⟨hcur, hb', hrr, hpa, hal, hah, hap⟩ := hs'
  have hch : Env.chain (Ω.update i out) a = Env.chain Ω a := Env.chain_congr_perm hhid hanc a
  have hcur' : ¬ Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at hcur ⊢
    rwa [Env.curFrame_bindings_length_update] at hcur
  rw [Env.bindings_update Ω i out hget] at hb'
  by_cases hπi : π.pos = i
  · rw [hπi, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hb'
    simp only [Option.some.injEq, Prod.mk.injEq, BC.Binder.named.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    have hget₀ : Ω.bindings[π.pos]? = some (.named x₀, root) := hπi ▸ hget
    by_cases hin' : ∃ S, π.projs = Q ++ e₀ :: S
    · exfalso
      obtain ⟨S, hS⟩ := hin'
      have hS' : π.projs = (Q ++ [e₀]) ++ S := by rw [hS]; simp
      have halS := hal
      rw [hS] at halS
      rw [hS'] at hrr hpa
      obtain ⟨m, hm, hmS⟩ := Read.split hrr
      obtain rfl := Read.det hm hwc.readback
      obtain ⟨Q', k', R', T', n', hdr', τs', vs', ηs', ζ', φ', hEq, hrF, haη⟩ :=
        ec_views (hinv'.hiddenWf.2.2.1 x₀ out hmem') hw.readback hvQ' hpc' hcomp' hto' hsat
          (hpa.append_left hwc.readback) hmS hah
      exact halS Q' (.field k') R' _ hEq hrF
        ⟨a, by simpa [Value.ownHidden, Value.foldInfo] using haη, .inl rfl⟩
    have hS2 : ∀ U, π.projs ≠ (Q ++ [e₀]) ++ U := fun U hU => hin' ⟨U, by rw [hU]; simp⟩
    rw [hP] at hap
    rw [hhid a] at hah
    rw [hch] at hal
    have hpa₀ : root.PinAlong π.projs := hwc.pinAlong_back hpa hS2
    have hal₀ := Write.pinnable_nonext_back_m463B hwc hrc hS2 hal
    obtain ⟨w, hm₀⟩ : ∃ w, Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) := by
      by_cases hext : ∃ U, π.projs = Q ++ U
      · obtain ⟨U, hU⟩ := hext
        rw [hU] at hrr
        obtain ⟨m, hm, hmU⟩ := Read.split hrr
        obtain rfl := Read.det hm hw.readback
        cases U with
        | nil => exact absurd (Read.det (.base rfl rfl) hmU) (hK'mb _ _ _ _ _ _)
        | cons f U' =>
            have hfe : f ≠ e₀ := fun hfe => hin' ⟨U', by rw [hU, hfe]⟩
            obtain ⟨d, hd, hdU⟩ := Read.cons_iff.mp hmU
            rw [Value.childAt_setChildTuD_ne hcX hfe] at hd
            exact ⟨w', by rw [hU]; exact hrX.append (Read.cons_iff.mpr ⟨d, hd, hdU⟩)⟩
      · have hS : ∀ U, π.projs ≠ Q ++ U := fun U hU => hext ⟨U, hU⟩
        obtain ⟨m, hm₀, hrel⟩ := Write.read_back_nonext hw hrX hS hrr
        obtain ⟨w, rfl, -⟩ := Value.WrapRel.mutBorrow_back (nt := X.setChildTuD e₀ c')
          (v_a := X) (hrel.imp_right fun ⟨T, _, hwT, hrT⟩ => ⟨T, hwT, hrT⟩) hK'mb rfl
        exact ⟨w, hm₀⟩
    rw [hK]
    obtain ⟨⟨Q₀, R₀, n, hPQ, hvis, hrn, hdg⟩, ⟨Q₁, R₁, n₁, hPQ₁, hvis₁, hrn₁, hrg⟩⟩ :=
      h π x₀ root ℓ α₀ a τ_p_0 τ_p w ⟨hcur', hget₀, hm₀, hpa₀, hal₀, hah, hap⟩
    obtain ⟨n', hvis', hrn', hnn⟩ := M620A.visNode_fwd hrX hw hbc hop hvis hrn
    obtain ⟨n₁', hvis₁', hrn₁', hnn₁⟩ := M620A.visNode_fwd hrX hw hbc hop hvis₁ hrn₁
    exact ⟨⟨Q₀, R₀, n', hPQ, hvis', hrn', hnn ▸ hdg⟩,
      ⟨Q₁, R₁, n₁', hPQ₁, hvis₁', hrn₁', hnn₁ ▸ hrg⟩⟩
  · rw [List.getElem?_set_ne (Ne.symm hπi)] at hb'
    rw [hK]
    rw [hP] at hap
    rw [hhid a] at hah
    rw [hch] at hal
    exact h π x root' ℓ α₀ a τ_p_0 τ_p w' ⟨hcur', hb', hrr, hpa, hal, hah, hap⟩

/-- **RC-W at a covered `Env.TrigSubjV_m625A` subject** (twin of `M614I.rcw_at_trigger`). -/
theorem rcw_at_triggerV {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hfks : Env.FrozenKillStepsPreWrap D Δ Γ Ω)
    (hpmb : Env.PmbAnchorsHidden Γ Ω) {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hs : Env.TrigSubjV_m625A Γ Ω π x root ℓ α₀ a τ_p_0 τ_p w)
    {Q₀ R₀ : PathElems} {n : Value} (hW : π.projs = Q₀ ++ R₀) (hvQ₀ : root.VisibleAlong Q₀)
    (hrn : Read root Q₀ n) (hdg : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) n.toBC) :
    ∃ (Q : PathElems) (e : PathElem) (P : PathElems) (X c : Value), π.projs = Q ++ e :: P ∧
      Read root Q X ∧ X.pinChildAt e = some c ∧ X.visibleChildAt e = none ∧ Read c P
        (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ root.VisibleAlong Q ∧ root.PinAlong (Q ++ [e]) ∧
      (∃ R₀', Q = Q₀ ++ R₀') ∧
      ∃ out c' κ, Write root (Q ++ [e]) c' out ∧ Comp D X e κ ∧ c'.toBC = κ ∧ Sat D c' ∧
        Env.PostWalkCarry D Δ Γ Ω (Ω.update π.pos out) ∧
        Env.PmbAnchorsHidden Γ (Ω.update π.pos out) ∧ Carry0 D Δ Γ Ω (Ω.update π.pos out) ∧
        MbChain root out ∧
        ∀ (S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β : Option Lifetime) (σ_p_0 σ_p : BC.Ty)
          (u : Value), c'.PinAlong S → Read c' S (.mutBorrow ℓ' β₀ β σ_p_0 σ_p u) →
          β₀ ∈ (Ω.update π.pos out).hidden.toFinset \ Env.prot Γ (Ω.update π.pos out) →
          ¬ (Ω.update π.pos out).InsideFoldedHidingChain ⟨π.pos, Q ++ e :: S⟩ β₀ →
          HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ u σ_p := by
  obtain ⟨hcurN, hget, hr, hpa, -, ha_hid, -⟩ := hs
  have hcur : π.pos < Ω.curFrame.bindings.length := by
    unfold Env.OutsideCurFrame at hcurN
    omega
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  rcases RC608.frontier hr hpa with hvis | ⟨P₁, e, P₂, F, d, hP, hv₁, hrF, hpF, hnF, hrd, -⟩
  · exfalso
    have hm := Read.toBC_lifetimes_subset hr hvis (view_mem_toBC (ℓ := ℓ) (α₀ := α₀) (y := a)
      (τ_p_0 := τ_p_0) (τ_p := τ_p) (w := w))
    have : a ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha_hid, hm⟩
    rw [hinv.hiddenWf.2.2.1 x root hmem] at this
    simp at this
  · have hpre : ∃ R₀', P₁ = Q₀ ++ R₀' := by
      rcases List.append_eq_append_iff.mp (hW.symm.trans hP) with ⟨a', h1, -⟩ | ⟨c', h1, h2⟩
      · exact ⟨a', h1⟩
      · cases c' with
        | nil => exact ⟨[], by simpa using h1.symm⟩
        | cons e' c'' =>
            exfalso
            simp only [List.cons_append, List.cons.injEq] at h2
            obtain ⟨he, -⟩ := h2
            rw [h1, ← he] at hvQ₀
            have hvis' := (Read.visibleAlong_append hrF (e :: c'')).mp hvQ₀
            obtain ⟨d', hd', -⟩ := Value.visibleAlong_cons.mp hvis'.2
            rw [hnF] at hd'
            cases hd'
    obtain ⟨R₀', hR₀'⟩ := hpre
    have hpaQ : root.PinAlong (P₁ ++ [e]) := by
      rw [hP] at hpa
      exact Value.PinAlong.prefix (B := P₂) (by simpa using hpa)
    obtain ⟨out, c', κ, hw, hcomp, hto, hsat, hcarry, hpmb', h0, hmc⟩ :=
      rcw_step hinv hfks hpmb hget hcur hrF hv₁ hpF hnF hpaQ hR₀' hrn hdg
    refine ⟨P₁, e, P₂, F, d, hP, hrF, hpF, hnF, hrd, hv₁, hpaQ, ⟨R₀', hR₀'⟩, out, c', κ, hw, hcomp,
      hto, hsat, hcarry, hpmb', h0, hmc, fun S ℓ' β₀ β σ_p_0 σ_p u hpin hrS hβ hex => ?_⟩
    exact subj_end hinv hget hrF hv₁ hpF hcomp hpaQ hw hto hsat h0 hR₀' hrn hdg hpin hrS hβ hex

/-- Assemble an `Env.PostWalkStepRC_m620A` step together with `ExitKitRest`, `TrigCovAll`,
    `TrigCovAllV`, and both `FailSet`/`FailSetV` monotonicity facts from any RC-W step tuple. -/
theorem rcw_assemble {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hkr : Env.ExitKitRest D Δ Γ Ω)
    (htc : Env.TrigCovAll_m620A D Δ Γ Ω) (htcV : Env.TrigCovAllV_m625A D Δ Γ Ω)
    {i : Nat} {x : String} {root out X c c' n : Value}
    {Q Q₀ R₀' : PathElems} {e : PathElem} {κ : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hcur : i < Ω.curFrame.bindings.length)
    (hrX : Read root Q X) (hvQ : root.VisibleAlong Q) (hpc : X.pinChildAt e = some c)
    (hpaQ : root.PinAlong (Q ++ [e])) (hR₀' : Q = Q₀ ++ R₀') (hrn : Read root Q₀ n)
    (hdg : BC.Ty.DeadGood_m256A D Δ.toBC (Env.hctx Γ Ω) n.toBC)
    (hwc : Write root (Q ++ [e]) c' out) (hcomp : Comp D X e κ) (hto' : c'.toBC = κ)
    (hsat : Sat D c') (hcarry : Env.PostWalkCarry D Δ Γ Ω (Ω.update i out))
    (hpmb' : Env.PmbAnchorsHidden Γ (Ω.update i out)) (h0 : Carry0 D Δ Γ Ω (Ω.update i out))
    (hmc : MbChain root out)
    (hpass : ∀ (S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β : Option Lifetime)
      (σ_p_0 σ_p : BC.Ty) (u : Value), c'.PinAlong S → Read c' S (.mutBorrow ℓ' β₀ β σ_p_0 σ_p u) →
      β₀ ∈ (Ω.update i out).hidden.toFinset \ Env.prot Γ (Ω.update i out) →
      ¬ (Ω.update i out).InsideFoldedHidingChain ⟨i, Q ++ e :: S⟩ β₀ →
      HasType D Δ (Env.hctx Γ (Ω.update i out)) ∅ u σ_p) :
    Env.PostWalkStepRC_m620A D Δ Γ Ω (Ω.update i out) ∧
      Env.ExitKitRest D Δ Γ (Ω.update i out) ∧
      Env.TrigCovAll_m620A D Δ Γ (Ω.update i out) ∧
      Env.TrigCovAllV_m625A D Δ Γ (Ω.update i out) ∧
      (∀ π' ∈ FailSet D Δ Γ (Ω.update i out), π' ∈ FailSet D Δ Γ Ω ∧
        ¬ (π'.pos = i ∧ ∃ S, π'.projs = Q ++ e :: S)) ∧
      (∀ π' ∈ FailSetV Γ (Ω.update i out), π' ∈ FailSetV Γ Ω ∧
        ¬ (π'.pos = i ∧ ∃ S, π'.projs = Q ++ e :: S)) := by
  obtain ⟨hop, hop'⟩ := M620A.Comp.noVis hcomp c'
  obtain ⟨-, -, -, htoX, -⟩ := Comp.set_self (c' := c') hpc hcomp
  have hcX : X.childAt e = some c := Value.pinChildAt_childAt hpc
  have hwQ : Write root Q (X.setChildTuD e c') out := lift_child hrX hcX hwc
  have hin : ∀ (S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β : Option Lifetime)
      (σ_p_0 σ_p : BC.Ty) (u : Value), c'.PinAlong S →
      Read c' S (.mutBorrow ℓ' β₀ β σ_p_0 σ_p u) →
      β₀ ∈ (Ω.update i out).hidden.toFinset \ Env.prot Γ (Ω.update i out) →
      ¬ (Ω.update i out).InsideFoldedHidingChain ⟨i, Q ++ e :: S⟩ β₀ →
      (∀ b, β = some b → b ∉ (Ω.update i out).hidden) ∧
        HasType D Δ (Env.hctx Γ (Ω.update i out)) ∅ u σ_p :=
    fun S ℓ' β₀ β σ_p_0 σ_p u hpin hrS hβ hex =>
      ⟨M620A.subj_view hinv hget hrX hvQ hpc hcomp hwc hto' hsat h0 hpin hrS hβ hex,
        hpass S ℓ' β₀ β σ_p_0 σ_p u hpin hrS hβ hex⟩
  have hanch : root.AnchMBP_m207B (Γ.live ∪ Env.prot Γ Ω) →
      out.AnchMBP_m207B (Γ.live ∪ Env.prot Γ Ω) := by
    intro hA
    by_cases harl : ∃ a' τ_p' τ_c' β τ_f d, X = .activatedResLoan a' τ_p' τ_c' β τ_f d
    · obtain ⟨a', τ_p', τ_c', β, τ_f, d, rfl⟩ := harl
      have he : e = .loan := by
        rcases hcomp with ⟨-, he⟩ | ⟨T, n', αs, θ, τs, vs, ηs, ζ, φ, k, T_d, hX, -⟩
        · exact he
        · cases hX
      subst he
      obtain ⟨-, hinv', -, -, -, ha, -⟩ := hcarry
      exact Value.AnchMBP_m207B.write_arlNew_m625A hA hwQ hrX hop'
        (M620A.anch_arl_m625A hinv' (fun p => by rw [ha]) hget hvQ hwQ
          fun S ℓ' β₀ β σ_p_0 σ_p u hpin hrS hβ hex =>
            (hin S ℓ' β₀ β σ_p_0 σ_p u hpin hrS hβ hex).1)
    · have hnarl : ∀ a' τ_p' τ_c' β τ_f d, X ≠ .activatedResLoan a' τ_p' τ_c' β τ_f d :=
        fun a' τ_p' τ_c' β τ_f d he => harl ⟨a', τ_p', τ_c', β, τ_f, d, he⟩
      exact Value.AnchMBP_m207B.write_leaf_m211B hA hwQ hrX hop'
        (M620A.Comp.notArl hcomp hnarl c')
  have hstep : Env.PostWalkStepRC_m620A D Δ Γ Ω (Ω.update i out) :=
    ⟨i, x, root, out, X, c, c', Q, e, hget, hcur, hvQ, hrX, hpc, hop, hop', hpaQ, hwc, htoX,
      hcarry, fun hk => ⟨h0.2.2.2.2.2.2.2.2.1 hk.pmbAnchorsHidden,
        h0.2.2.2.2.2.2.2.2.2 hk.phiFoldExists⟩,
      fun hfv => M620A.fvh_end hinv hfv hget hrX hvQ hpc hcomp hpaQ hwc hto' hsat h0 hmc hpmb'
        hR₀' hrn hdg,
      hmc.2.2.2, hin, hanch, rfl⟩
  exact ⟨hstep, ⟨h0.2.2.2.2.2.2.2.2.1 hkr.pmbAnchorsHidden,
      h0.2.2.2.2.2.2.2.2.2 hkr.phiFoldExists⟩,
    M620A.trigCovAll_rcw htc hstep,
    trigCovAllV_rcw htcV hget hrX hvQ hpc hcomp hwc hto' hsat h0,
    failSet_rcw hget hrX hpc hcomp hwc h0 hpass,
    failSetV_rcw hget hrX hvQ hpc hcomp hwc hto' hsat h0⟩

/-- **Zero `Env.TrigSubjV_m625A` subjects gives `Env.CurHiddenPinned2V`** (via `var_frozen_view`
    and `Value.PinnableAlong.pinAlong`). -/
theorem curHiddenPinned2V_of_noSubjV {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hcore : Env.SimInvariantCore D Δ Γ Ω)
    (hno : ∀ π x root ℓ α₀ a τ_p_0 τ_p w, ¬ Env.TrigSubjV_m625A Γ Ω π x root ℓ α₀ a τ_p_0 τ_p w) :
    Env.CurHiddenPinned2V Γ Ω := by
  intro π ℓ α₀ a τ_p_0 τ_p w hr hcur ⟨x, root, hget, hal⟩ hah
  by_contra hap
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hrr : Read root π.projs (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
    (EnvRead.root_iff_m380A hl).mp hr
  have hvar : PathElem.var ∉ π.projs := by
    intro hvm
    obtain ⟨P₁, P₂, hP⟩ := List.append_of_mem hvm
    have hrr' := hrr
    rw [hP] at hrr'
    obtain ⟨u, hu, huR⟩ := Read.split hrr'
    obtain ⟨d, hd, hdR⟩ := Read.cons_iff.mp huR
    cases u with
    | var name d' =>
        simp only [Value.childAt, Option.some.injEq] at hd
        subst hd
        exact not_frozen hcore.hiddenWf
          (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hah, hap⟩)
          (var_frozen_view hcore hget hu hdR)
    | _ => simp [Value.childAt] at hd
  exact hno π x root ℓ α₀ a τ_p_0 τ_p w
    ⟨hcur, hget, hrr, Value.PinnableAlong.pinAlong hrr hal hvar, hal, hah, hap⟩

end M625A

/-- **A reached state of the post-phase walk that is not done makes an RC-W step** (round m625A):
    the step lowers the combined measure `M614I.B + M625A.BV`, keeps both unrestricted trigger
    covers (`TrigCovAll` and `TrigCovAllV`), and keeps the rest of the End-exit kit. -/
theorem Env.postWalk_progressRC_m625A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω₀ Ω : Env} {Γh : BC.LftCtx} {Ω₁ : Env}
    (hpp : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁)
    (hmb : Env.OuterMbSyn_m353I (Γ.endLifetimes Alpha) Ω₁)
    (hsb : Env.OuterSlotSubjBuried_m355C Ω₀ Ω₁)
    (hlen : Ω₁.curFrame.bindings.length = Ω₀.curFrame.bindings.length)
    (hfks : Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω₁)
    (htc : Env.TrigCovAll_m620A D Δ (Γ.endLifetimes Alpha) Ω₁)
    (htcV : Env.TrigCovAllV_m625A D Δ (Γ.endLifetimes Alpha) Ω₁)
    (hkr : Env.ExitKitRest D Δ (Γ.endLifetimes Alpha) Ω₁)
    (hnd : ¬ (Env.WrapDoneRW_m140D D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
      Env.FksV2RArbCur_m323I D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
      ¬ Env.LandingTriggerI_m140D Ω₀ Ω₁ ∧
      Env.CurHiddenPinned2V (Γ.endLifetimes Alpha) Ω₁)) :
    ∃ Ω₂, Env.PostWalkStepRC_m620A D Δ (Γ.endLifetimes Alpha) Ω₁ Ω₂ ∧
      M614I.B D Δ (Γ.endLifetimes Alpha) Ω₂ + M625A.BV (Γ.endLifetimes Alpha) Ω₂ <
        M614I.B D Δ (Γ.endLifetimes Alpha) Ω₁ + M625A.BV (Γ.endLifetimes Alpha) Ω₁ ∧
      Env.TrigCovAll_m620A D Δ (Γ.endLifetimes Alpha) Ω₂ ∧
      Env.TrigCovAllV_m625A D Δ (Γ.endLifetimes Alpha) Ω₂ ∧
      Env.ExitKitRest D Δ (Γ.endLifetimes Alpha) Ω₂ := by
  have hcore : Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω₁ :=
    hpp.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hcons : ∀ b v, (b, v) ∈ Ω₁.bindings → v.ConsHidesNothing := by
    have hc : Env.consAnonList [] Ω₁ = Ω₁ := by simp [Env.consAnonList]
    exact (hc ▸ hcore.core.wellFormedAndLive).consHidesNothing
  /- at a covered failing `TrigSubj_m466B` subject, RC-W lowers `B` and does not raise `BV` -/
  have key : ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ a : Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value),
      Env.TrigSubj_m466B (Γ.endLifetimes Alpha) Ω₁ π x root ℓ α₀ a τ_p_0 τ_p w →
      ¬ HasType D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω₁) ∅ w τ_p →
      ∃ Ω₂, Env.PostWalkStepRC_m620A D Δ (Γ.endLifetimes Alpha) Ω₁ Ω₂ ∧
        M614I.B D Δ (Γ.endLifetimes Alpha) Ω₂ + M625A.BV (Γ.endLifetimes Alpha) Ω₂ <
          M614I.B D Δ (Γ.endLifetimes Alpha) Ω₁ + M625A.BV (Γ.endLifetimes Alpha) Ω₁ ∧
        Env.TrigCovAll_m620A D Δ (Γ.endLifetimes Alpha) Ω₂ ∧
        Env.TrigCovAllV_m625A D Δ (Γ.endLifetimes Alpha) Ω₂ ∧
        Env.ExitKitRest D Δ (Γ.endLifetimes Alpha) Ω₂ := by
    intro π x root ℓ α₀ a τ_p_0 τ_p w hs hnt
    rcases htc π x root ℓ α₀ a τ_p_0 τ_p w hs with hR | ⟨⟨Q₀, R₀, n, hPQ, hvis, hrn, hdg⟩, -⟩
    · exact absurd hR hnt
    · obtain ⟨Q, e, P, X, c, hP, hrX, hpc, -, -, hvQ, hpaQ, ⟨R₀', hR₀'⟩, out, c', κ, hwc, hcomp,
        hto', hsat, hcarry, hpmb', h0, hmc, hpass⟩ :=
        M614I.rcw_at_trigger hcore hfks hkr.pmbAnchorsHidden hs hnt hPQ hvis hrn hdg
      have hcur : π.pos < Ω₁.curFrame.bindings.length := by
        have := hs.1
        unfold Env.OutsideCurFrame at this
        omega
      obtain ⟨hstep, hkr', htc', htcV', hsubB, hsubBV⟩ :=
        M625A.rcw_assemble hcore hkr htc htcV hs.2.1 hcur hrX hvQ hpc hpaQ hR₀' hrn hdg
          hwc hcomp hto' hsat hcarry hpmb' h0 hmc hpass
      have hπ : π ∈ M614I.FailSet D Δ (Γ.endLifetimes Alpha) Ω₁ :=
        ⟨x, root, ℓ, α₀, a, τ_p_0, τ_p, w, hs, hnt⟩
      have hBlt : M614I.B D Δ (Γ.endLifetimes Alpha) (Ω₁.update π.pos out) <
          M614I.B D Δ (Γ.endLifetimes Alpha) Ω₁ :=
        M614I.B_lt_m625A ⟨fun π' hπ' => (hsubB π' hπ').1,
          fun hsup => (hsubB π (hsup hπ)).2 ⟨rfl, P, hP⟩⟩
      have hBVle : M625A.BV (Γ.endLifetimes Alpha) (Ω₁.update π.pos out) ≤
          M625A.BV (Γ.endLifetimes Alpha) Ω₁ :=
        M625A.BV_le fun π' hπ' => (hsubBV π' hπ').1
      exact ⟨Ω₁.update π.pos out, hstep, by omega, htc', htcV', hkr'⟩
  by_cases hold3 : Env.WrapDoneRW_m140D D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
      Env.FksV2RArbCur_m323I D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
      ¬ Env.LandingTriggerI_m140D Ω₀ Ω₁
  · /- all old done conditions hold, so `CurHiddenPinned2V` fails: RC-W at a `TrigSubjV_m625A` -/
    have hnV : ¬ Env.CurHiddenPinned2V (Γ.endLifetimes Alpha) Ω₁ :=
      fun hp => hnd ⟨hold3.1, hold3.2.1, hold3.2.2, hp⟩
    have hexV : ∃ π x root ℓ α₀ a τ_p_0 τ_p w,
        Env.TrigSubjV_m625A (Γ.endLifetimes Alpha) Ω₁ π x root ℓ α₀ a τ_p_0 τ_p w := by
      by_contra hno
      push Not at hno
      exact hnV (M625A.curHiddenPinned2V_of_noSubjV hcore hno)
    obtain ⟨π, x, root, ℓ, α₀, a, τ_p_0, τ_p, w, hs⟩ := hexV
    obtain ⟨⟨Q₀, R₀, n, hPQ, hvis, hrn, hdg⟩, -⟩ := htcV π x root ℓ α₀ a τ_p_0 τ_p w hs
    obtain ⟨Q, e, P, X, c, hP, hrX, hpc, -, -, hvQ, hpaQ, ⟨R₀', hR₀'⟩, out, c', κ, hwc, hcomp,
      hto', hsat, hcarry, hpmb', h0, hmc, hpass⟩ :=
      M625A.rcw_at_triggerV hcore hfks hkr.pmbAnchorsHidden hs hPQ hvis hrn hdg
    have hcur : π.pos < Ω₁.curFrame.bindings.length := by
      have := hs.1
      unfold Env.OutsideCurFrame at this
      omega
    obtain ⟨hstep, hkr', htc', htcV', hsubB, hsubBV⟩ :=
      M625A.rcw_assemble hcore hkr htc htcV hs.2.1 hcur hrX hvQ hpc hpaQ hR₀' hrn hdg
        hwc hcomp hto' hsat hcarry hpmb' h0 hmc hpass
    have hπ : π ∈ M625A.FailSetV (Γ.endLifetimes Alpha) Ω₁ :=
      ⟨x, root, ℓ, α₀, a, τ_p_0, τ_p, w, hs⟩
    have hBle : M614I.B D Δ (Γ.endLifetimes Alpha) (Ω₁.update π.pos out) ≤
        M614I.B D Δ (Γ.endLifetimes Alpha) Ω₁ :=
      M625A.B_le fun π' hπ' => (hsubB π' hπ').1
    have hBVlt : M625A.BV (Γ.endLifetimes Alpha) (Ω₁.update π.pos out) <
        M625A.BV (Γ.endLifetimes Alpha) Ω₁ :=
      M625A.BV_lt ⟨fun π' hπ' => (hsubBV π' hπ').1,
        fun hsup => (hsubBV π (hsup hπ)).2 ⟨rfl, P, hP⟩⟩
    exact ⟨Ω₁.update π.pos out, hstep, by omega, htc', htcV', hkr'⟩
  by_cases hold : Env.WrapDoneRW_m140D D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
      ¬ Env.LandingTriggerI_m140D Ω₀ Ω₁
  · /- a failing ARB-direct subject (`Env.FksV2RArbCur_m323I` fails) -/
    have hna : ¬ Env.FksV2RArbCur_m323I D Δ (Γ.endLifetimes Alpha) Ω₁ :=
      fun ha => hold3 ⟨hold.1, ha, hold.2⟩
    unfold Env.FksV2RArbCur_m323I at hna
    push Not at hna
    obtain ⟨⟨p, W⟩, ℓ, α₀, α, τ_p_0, τ_p, w, hr, hnv, hα, hch, hcur, harb, hnt⟩ := hna
    obtain ⟨a, rfl⟩ := M620A.arbView hfks hr hnv hα hch hnt
    obtain ⟨x, root, -, -, -, -, -, -, -, hb, -⟩ := id harb
    exact key _ x root ℓ α₀ a τ_p_0 τ_p w (M620A.arbPin hcons hb hcur hr hα hch harb) hnt
  · /- a walk trigger: in the current frame, its reduced subject failing (R) -/
    have hnd' : ¬ Env.WrapDoneRW_m140D D Δ (Γ.endLifetimes Alpha) Ω₁ ∨
        Env.LandingTriggerI_m140D Ω₀ Ω₁ := by
      by_cases h₁ : Env.WrapDoneRW_m140D D Δ (Γ.endLifetimes Alpha) Ω₁
      · by_cases h₃ : Env.LandingTriggerI_m140D Ω₀ Ω₁
        · exact .inr h₃
        · exact absurd ⟨h₁, h₃⟩ hold
      · exact .inl h₁
    obtain ⟨i, W, ht⟩ := Env.walkTrig_iff_m140D.mp hnd'
    obtain ⟨x, root, -, -, -, -, -, -, -, -, -, -, -, -, -, hb, -⟩ := ht.normal
    have hcur : i < Ω₁.curFrame.bindings.length :=
      Nat.lt_of_not_le fun hi => ht.outer_false_m358C hi hcore.hiddenWf hmb hsb
    obtain ⟨ℓ, α₀, a, τ_p_0, τ_p, w, hr, hα, hch, hin, -, hnt⟩ := ht.curView_m386B hcur hlen hfks
    exact key _ x root ℓ α₀ a τ_p_0 τ_p w
      (Env.trigSubj_of_trigger_m466B hcons hb hcur hr hα hch hin) hnt

/-- **The post-phase walk exists** (round m625A; replaces the trigger-driven `Env.postPhaseWalk_walk`
    of `Cleanup/PostWalkKit.lean` and its open cases `Env.ProgressOpen`): by induction on the
    combined measure `M614I.B + M625A.BV`, every state reached by RC-W steps that is not done
    makes an RC-W step (`Env.postWalk_progressRC_m625A`), keeping both unrestricted trigger covers
    and the rest of the End-exit kit. At its end `Env.WrapDone`, `¬ Env.LandingTriggerI_m140D`,
    and `Env.CurHiddenPinned2V` all hold. -/
theorem Env.postPhaseWalk_walk_m625A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω : Env} {Ω'_r : BC.Env} {Γh : BC.LftCtx}
    (hinv : Env.SimInvariant D Δ Γ [] Ω₀)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω₀) Ω₀ Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω₀) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω)
    (hw : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω true)
    (hd : Env.AnonDroppable D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) Ω) (hc : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic) (hhw : Env.HiddenWf (Γ.endLifetimes Alpha) Ω)
    (hf : Env.OuterFrozen (Γ.endLifetimes Alpha) Ω)
    (hp : Env.OuterPinned (Γ.endLifetimes Alpha) Ω)
    (hpl : Env.PinnedLinks D Δ (Γ.endLifetimes Alpha) Ω)
    (horc : Env.OuterRevealedCovered D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden)
    (hac : Env.AnchorsContained (Γ.endLifetimes Alpha) Ω)
    (hvf : Env.VarPayloadsFrozen (Γ.endLifetimes Alpha) Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha) (hll₀ : Env.LoansLandedOuter D Γ Ω₀)
    (hPin : ReorgEnd.PinIfHard_m447A D Δ Γ Alpha Ω₀)
    (hΓh : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Γh = Env.hctx (Γ.endLifetimes Alpha) Ω₁)
    (hcoreW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω₁)
    (hUW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Call.Env.OuterCurKillStepsU_m234I D Δ (Γ.endLifetimes Alpha) Ω₁)
    (hmbW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.OuterMbSyn_m353I (Γ.endLifetimes Alpha) Ω₁)
    (hsbW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.OuterSlotSubjBuried_m355C Ω₀ Ω₁)
    (hlenW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Ω₁.curFrame.bindings.length = Ω₀.curFrame.bindings.length)
    (hfksW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω₁)
    (htc₀ : Env.TrigCovAll_m620A D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden)
    (htcV₀ : Env.TrigCovAllV_m625A D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden)
    (hkr₀ : Env.ExitKitRest D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden) :
    ∃ Ω_w, Relation.ReflTransGen
        (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
          (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k))
        Ω.dropDeadHidden Ω_w ∧
      Env.WrapDone D Δ (Γ.endLifetimes Alpha) Ω_w ∧ ¬ Env.LandingTriggerI_m140D Ω₀ Ω_w ∧
      Env.CurHiddenPinned2V (Γ.endLifetimes Alpha) Ω_w := by
  have hwalk : ∀ (k : Nat) (Ω₁ : Env),
      M614I.B D Δ (Γ.endLifetimes Alpha) Ω₁ + M625A.BV (Γ.endLifetimes Alpha) Ω₁ = k →
      Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.TrigCovAll_m620A D Δ (Γ.endLifetimes Alpha) Ω₁ →
      Env.TrigCovAllV_m625A D Δ (Γ.endLifetimes Alpha) Ω₁ →
      Env.ExitKitRest D Δ (Γ.endLifetimes Alpha) Ω₁ →
      ∃ Ω_w, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
          (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω_w ∧
        Env.WrapDoneRW_m140D D Δ (Γ.endLifetimes Alpha) Ω_w ∧
        Env.FksV2RArbCur_m323I D Δ (Γ.endLifetimes Alpha) Ω_w ∧
        ¬ Env.LandingTriggerI_m140D Ω₀ Ω_w ∧
        Env.CurHiddenPinned2V (Γ.endLifetimes Alpha) Ω_w := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
        intro Ω₁ hk hreach htc htcV hkr
        by_cases hdone : Env.WrapDoneRW_m140D D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
            Env.FksV2RArbCur_m323I D Δ (Γ.endLifetimes Alpha) Ω₁ ∧
            ¬ Env.LandingTriggerI_m140D Ω₀ Ω₁ ∧
            Env.CurHiddenPinned2V (Γ.endLifetimes Alpha) Ω₁
        · exact ⟨Ω₁, hreach, hdone⟩
        · have hpp₁ : Env.ProgressPremises D Δ Γ Φ Alpha Ω₀ Ω Γh Ω₁ :=
            ⟨hinv, ⟨_, _, _, hbatch, hsteps, hinvf, hend⟩, hw, hd, hc, hacyc, hhw, hf, hp, hpl,
              horc, hac, hvf, hreach, hgroup, hll₀, hΓh Ω₁ hreach, hcoreW Ω₁ hreach, hPin⟩
          obtain ⟨Ω₂, hs, hlt, htc₂, htcV₂, hkr₂⟩ := Env.postWalk_progressRC_m625A hpp₁
            (hmbW Ω₁ hreach) (hsbW Ω₁ hreach) (hlenW Ω₁ hreach) (hfksW Ω₁ hreach) htc htcV hkr hdone
          have hs' : Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
              (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) Ω₁ Ω₂ :=
            .inr (.inr (.inr (.inr (.inr (.inr hs)))))
          exact ih _ (hk ▸ hlt) Ω₂ rfl (hreach.tail hs') htc₂ htcV₂ hkr₂
  obtain ⟨Ω_w, hwk, hdL, hArb, hnl, hpin2V⟩ := hwalk _ Ω.dropDeadHidden rfl .refl htc₀ htcV₀ hkr₀
  exact ⟨Ω_w, hwk, Env.WrapDone.of_RWA_m323I hdL hArb
    (Env.fksRRestOuter_of_mbSyn_m386B (hmbW Ω_w hwk) (hcoreW Ω_w hwk).hiddenWf)
    (hUW Ω_w hwk)
    (hcoreW Ω_w hwk).variantsGuarded_m637, hnl, hpin2V⟩

/-- **The post-phase walk** (round m625A: the former `Env.postPhaseWalk_kit` of
    `Cleanup/PostWalkKit.lean`, over the RC-W walk `Env.postPhaseWalk_walk_m625A`): after the closing
    End and the drop of the hidden shared loans at `∅`, the walk reaches a state of `sim_inv` up to
    policy P's pins, with the same BC image, the outer frames transported, the same hidden lifetimes
    and anchor pairs, the variable payloads and pin premises kept, no landing trigger left,
    `CurHiddenPinned2V` established, and every property kept by the walk's steps at its gate carried. -/
theorem Env.postPhaseWalk_kit_m625A {Δ : TyVarCtx} {Γ : BC.LftCtx} {Φ : Nat → Finset Lifetime}
    {Alpha : Finset Lifetime} {Ω₀ Ω_b Ω_f Ω : Env} {Ω'_r : BC.Env}
    (hinv : Env.SimInvariant D Δ Γ [] Ω₀)
    (hbatch : ShrEnvEnd (Env.hctx (Γ.kill Alpha) Ω₀) Ω₀ Ω_b)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω₀) Ω_b Ω_f)
    (hinvf : Env.ReorgInvariant D Δ Γ Alpha Ω'_r Ω_f)
    (hG19 : ReorgEnd.G19RunIfHard_m384A D Δ Γ Alpha Ω₀)
    (hPin : ReorgEnd.PinIfHard_m447A D Δ Γ Alpha Ω₀)
    (hend : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω)
    (hw : Env.WellFormedAndLive D Δ (Γ.endLifetimes Alpha) Ω true)
    (hd : Env.AnonDroppable D Δ (Env.hctx (Γ.endLifetimes Alpha) Ω) Ω) (hc : Ω.ClosedCycles)
    (hacyc : Ω.BorrowDepAcyclic) (hhw : Env.HiddenWf (Γ.endLifetimes Alpha) Ω)
    (hf : Env.OuterFrozen (Γ.endLifetimes Alpha) Ω)
    (hA : Env.OuterAnchStoredP_m155I (Γ.endLifetimes Alpha) Ω)
    (hp : Env.OuterPinned (Γ.endLifetimes Alpha) Ω)
    (hpl : Env.PinnedLinks D Δ (Γ.endLifetimes Alpha) Ω)
    (horc : Env.OuterRevealedCovered D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden)
    (hac : Env.AnchorsContained (Γ.endLifetimes Alpha) Ω)
    (hvf : Env.VarPayloadsFrozen (Γ.endLifetimes Alpha) Ω)
    (hgroup : BC.NoOutliveFrozen Γ Alpha) (hll₀ : Env.LoansLandedOuter D Γ Ω₀)
    {Γh : BC.LftCtx}
    (hΓh : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Γh = Env.hctx (Γ.endLifetimes Alpha) Ω₁)
    {S : Set Nat}
    (hsrc : Env.SourceAt D Δ (Env.hctx Γ Ω₀) (Env.hctx Γ Ω₀) (Alpha.filter (· ∉ Ω₀.hidden)) S
      Ω_b)
    (hS : ∀ {pos : Nat} {x : String} {v : Value}, Ω₀.curFrame.bindings[pos]? = some (.named x, v) →
      v.Endable D Δ (Env.hctx (Γ.kill Alpha) Ω₀) → pos ∈ S)
    (hSE : S ⊆ Env.endableRootPos D Δ (Env.hctx (Γ.kill Alpha) Ω₀) Ω₀)
    (hUW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Call.Env.OuterCurKillStepsU_m234I D Δ (Γ.endLifetimes Alpha) Ω₁)
    (hmbW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.OuterMbSyn_m353I (Γ.endLifetimes Alpha) Ω₁)
    (hsbW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.OuterSlotSubjBuried_m355C Ω₀ Ω₁)
    (hlenW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Ω₁.curFrame.bindings.length = Ω₀.curFrame.bindings.length)
    (htc₀ : Env.TrigCovAll_m620A D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden)
    (htcV₀ : Env.TrigCovAllV_m625A D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden)
    (hkr₀ : Env.ExitKitRest D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden)
    (hup : Env.UpWf (Γ.endLifetimes Alpha) Ω) :
    ∃ Ω_w, Reorg D Δ (Γ.endLifetimes Alpha) Ω (Γ.endLifetimes Alpha) Ω_w ∧
      Env.SimInvariantPending D Δ (Γ.endLifetimes Alpha) Ω_w ∧ Ω_w.toBC = Ω.toBC ∧
      (∀ Γ₀ : BC.LftCtx, (∀ b ∈ Ω.bindings, ∀ {P name w},
          Read b.2 P (.var name w) → w.Frozen Γ₀) →
        ∀ b ∈ Ω_w.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) ∧
      (Env.EndPinPremises D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden →
        Env.EndPinPremises D Δ (Γ.endLifetimes Alpha) Ω_w) ∧
      Call.FrameTransport Ω.dropDeadHidden.outFrames Ω_w.outFrames ∧
      Ω_w.hidden = Ω.dropDeadHidden.hidden ∧
      Ω_w.anchors.Perm Ω.dropDeadHidden.anchors ∧
      ¬ Env.LandingTriggerI_m140D Ω₀ Ω_w ∧
      Env.CurHiddenPinned2V (Γ.endLifetimes Alpha) Ω_w ∧
      ∀ K : Env → Prop, Env.WalkStableAt D Δ (Γ.endLifetimes Alpha)
        (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k) K → K Ω.dropDeadHidden → K Ω_w := by
  have haa : Env.AnchorsAcyclic Ω :=
    (hinvf.anchorsAcyclic.mono fun _ hp => (hend.mem_anchors.mp hp).1).real
  have hfks : Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω.dropDeadHidden :=
    Env.FrozenKillStepsPreWrap.reorgEnd_exit hinv hbatch hsteps hinvf Env.slotForms_m44 hG19 hend
      hsrc hS hSE
  obtain ⟨hdropStep, hstart, htoStart⟩ :=
    Env.dropDeadHidden_simPreWrap hw.declsWf hw hd hc hacyc hhw hf hA hp hpl hfks horc hac hvf haa hup
  have hcoreW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.SimInvariantCore D Δ (Γ.endLifetimes Alpha) Ω₁ := fun _ hr =>
    (Env.postWalk_carry hr hstart.toCore hstart.frozenKillStepsPre.preWrap).2.1
  have hfksW : ∀ Ω₁, Relation.ReflTransGen (Env.PostWalkStep D Δ (Γ.endLifetimes Alpha)
      (fun k a => a ∈ Γ.frozen ∧ a ∉ Φ k)) Ω.dropDeadHidden Ω₁ →
      Env.FrozenKillStepsPreWrap D Δ (Γ.endLifetimes Alpha) Ω₁ := fun _ hr =>
    (Env.postWalk_carry hr hstart.toCore hstart.frozenKillStepsPre.preWrap).2.2.1
  obtain ⟨Ω_w, hwalk, hdone, hnl, hpin2V⟩ := Env.postPhaseWalk_walk_m625A hinv hbatch hsteps hinvf
    hend hw hd hc hacyc hhw hf hp hpl horc hac hvf hgroup hll₀ hPin hΓh hcoreW hUW hmbW hsbW
    hlenW hfksW htc₀ htcV₀ hkr₀
  obtain ⟨hr, hcore, hfks', hto, hh, ha, hv, hpin, hF⟩ :=
    Env.postWalk_carry hwalk hstart.toCore hstart.frozenKillStepsPre.preWrap
  refine ⟨Ω_w, hdropStep.trans hr, hcore.toPending_wrapDone hfks' hdone, hto.trans htoStart,
    fun Γ₀ hv₀ => hv Γ₀ (Env.VarPayloadsFrozen.dropDeadHidden hv₀), hpin, hF,
    hh, ?_, hnl, hpin2V, fun K hKs hk => ?_⟩
  · rw [ha]
  · clear hr hcore hfks' hto hh ha hv hpin hF hdone hnl hpin2V
    induction hwalk with
    | refl => exact hk
    | tail _ hlast ih => exact hKs _ _ hlast ih

end BorrowCheck.LLBCA

end
