module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.PinRun447
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MbSynCallPtr443

/-!
# Stage (E) at the CallPtr `End {γ}`: the entry and the run (round m447A)

`reports/bc3-wA-m447.md`. The pinning invariant of the End run (`Env.PinInv_m447A`,
`Call/Frame/PinRun447.lean`) at the phase start, from stage (S) of round m443A: every named
current-frame root satisfies the syntactic clause `Value.MbSynV_m443A` at the gate (no subject on
its folded spine outside a fold hiding its chain, hence none at a pinnable position,
`Value.MbSynV_m443A.not_pinnable`), or is the destination, written at a path `P` of a root that
does, every position below `P` being entry-covered (`Env.PinInv_m447A.entry_m447A`). With DF′
(`ReorgEnd.G19LandAt_m391A`) at every state of the checked run, the invariant holds at every state
of the run (`ReorgEnd.pinRun_m447A`, `Call/Frame/PinRun447.lean`). The B8 hypothesis
`ReorgEnd.PinIfHard_m447A` is produced at Eval-CallPtr by `Call.callPtr_pinIfHard_m447A`.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ### Reads across a write, in a value, with the shell -/

/-- **A read after a write, not at or below it, pulled back** (in a value), with the write
    strictly below the node when it changed. -/
theorem Write.read_back_shell_m447A {u u' new v : Value} {P X : PathElems}
    (hw : Write u P new u') (hr : Read u' X v) (hn : ¬ P <+: X) :
    ∃ x, Read u X x ∧ (x = v ∨ ∃ (e : PathElem) (T : PathElems), Write x (e :: T) new v) := by
  by_cases hRP : X <+: P
  · obtain ⟨T, hT⟩ := hRP
    cases T with
    | nil =>
        rw [List.append_nil] at hT
        exact absurd ⟨[], by rw [List.append_nil, hT]⟩ hn
    | cons e T =>
        rw [← hT] at hw
        obtain ⟨v₁, v₁', h₁, hw₁, hw₀⟩ := Write.split hw
        obtain rfl := Read.det hw₀.readback hr
        exact ⟨v₁, h₁, .inr ⟨e, T, hw₁⟩⟩
  · exact ⟨v, (hw.read_disjoint_value ⟨hn, hRP⟩).mp hr, .inl rfl⟩

/-- **A read before a write, not at or below it, carried forward** (in a value), with the write
    strictly below the node when it changed. -/
theorem Write.read_fwd_shell_m447A {u u' new x : Value} {P X : PathElems}
    (hw : Write u P new u') (hrx : Read u X x) (hn : ¬ P <+: X) :
    ∃ v, Read u' X v ∧ (v = x ∨ ∃ (e : PathElem) (T : PathElems), Write x (e :: T) new v) := by
  have hns : ¬ ∃ e T, X = P ++ e :: T := fun ⟨e, T, h⟩ => hn ⟨e :: T, h.symm⟩
  obtain ⟨x', hx', h | ⟨T, hT, hwT⟩⟩ := Write.read_fwd_m380A hw hrx hns
  · exact ⟨x', hx', .inl h⟩
  · cases T with
    | nil =>
        rw [List.append_nil] at hT
        exact absurd ⟨[], by rw [List.append_nil, hT]⟩ hn
    | cons e T => exact ⟨x', hx', .inr ⟨e, T, hwT⟩⟩

/-! ### The entry -/

/-- **The pinning invariant at a phase start** where every named current-frame root satisfies the
    syntactic clause at the gate `g` (stage (S)), or is written at a path `P` of a root that does,
    every position below `P` being entry-covered: no subject sits at a pinnable position outside
    the entry covers. -/
theorem Env.PinInv_m447A.entry_m447A {Ξ : BC.LftCtx} {R : Nat → Prop} {EC : Path → Prop}
    {g : Lifetime → Prop} {Ω : Env}
    (hR : ∀ pos, R pos → pos < Ω.curFrame.bindings.length ∧
      ∃ (x : String) (u' : Value), Ω.curFrame.bindings[pos]? = some (.named x, u'))
    (hb : ∀ {pos : Nat} {x : String} {u' : Value},
      Ω.curFrame.bindings[pos]? = some (.named x, u') →
      u'.MbSynV_m443A g Ω ∨ ∃ (u_c : Value) (P : PathElems) (v : Value),
        u_c.MbSynV_m443A g Ω ∧ Write u_c P v u' ∧ ∀ T, EC ⟨pos, P ++ T⟩) :
    Env.PinInv_m447A D Δ Ξ R EC g (fun α₀ η => η = α₀ ∨ η ∈ Ω.chain α₀) Ω := by
  intro π hRπ hs
  obtain ⟨hlt, x, u', hget⟩ := hR π.pos hRπ
  have hgetR : Ω.bindings[π.pos]? = some (.named x, u') := by
    rw [← Env.curFrame_bindings_getElem? hlt]
    exact hget
  have hl : Ω.lookup π.pos = some u' := by simp [Env.lookup, hgetR]
  obtain ⟨ℓ, α₀, α, τ_p_0, τ_p, w, hrd, hg, hvar, hpin⟩ := hs
  have hrr : Read u' π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    (EnvRead.root_iff_m380A hl).mp hrd
  have hpa : u'.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs :=
    fun P₁ e P₂ y hP hy => hpin P₁ e P₂ y hP ((EnvRead.root_iff_m380A hl).mpr hy)
  rcases hb hget with h | ⟨u_c, P, v, h, hw, hEC⟩
  · exact absurd hpa (h.not_pinnable hrr hg hvar)
  · by_cases hP : P <+: π.projs
    · obtain ⟨T, hT⟩ := hP
      right
      have h' := hEC T
      rw [hT] at h'
      exact h'
    · exfalso
      obtain ⟨x₀, hx₀, h0 | ⟨e, T, hwx⟩⟩ := hw.read_back_shell_m447A hrr hP
      · subst h0
        refine h.not_pinnable hx₀ hg hvar fun P₁ e P₂ y hP₁ hy hblk => ?_
        have hn : ¬ P <+: P₁ := fun ⟨Z, hZ⟩ =>
          hP ⟨Z ++ e :: P₂, by rw [hP₁, ← hZ, List.append_assoc]⟩
        obtain ⟨y', hy', h1 | ⟨e', T', hwy⟩⟩ := hw.read_fwd_shell_m447A hy hn
        · subst h1
          exact hpa P₁ e P₂ y' hP₁ hy' hblk
        · exact hpa P₁ e P₂ y' hP₁ hy' ((hwy.shell_m447A.1 _).mpr hblk)
      · obtain ⟨w', rfl⟩ := hwx.shell_m447A.2 rfl
        refine h.not_pinnable hx₀ hg hvar fun P₁ e P₂ y hP₁ hy hblk => ?_
        have hn : ¬ P <+: P₁ := fun ⟨Z, hZ⟩ =>
          hP ⟨Z ++ e :: P₂, by rw [hP₁, ← hZ, List.append_assoc]⟩
        obtain ⟨y', hy', h1 | ⟨e', T', hwy⟩⟩ := hw.read_fwd_shell_m447A hy hn
        · subst h1
          exact hpa P₁ e P₂ y' hP₁ hy' hblk
        · exact hpa P₁ e P₂ y' hP₁ hy' ((hwy.shell_m447A.1 _).mpr hblk)

/-! ### The V1 clauses at the relevant roots (round m537A) -/

/-- `outer_mb_syn` at one binding is the generic clause for the borrow subjects. -/
theorem Value.MbSynV_m443A.synV_m537 {g : Lifetime → Prop} {E : Env} {u : Value}
    (h : u.MbSynV_m443A g E) : Value.SynV_m537 Value.MbAt_m402A g E u := by
  rintro P a ⟨ℓ, α, τ_p_0, τ_p, w, hr⟩ hg
  exact (h P ℓ a α τ_p_0 τ_p w hr).1 hg

/-- `outer_mb_syn` at one binding is the generic clause for the borrow-view subjects. -/
theorem Value.MbSynV_m443A.synViewV_m625A {g : Lifetime → Prop} {E : Env} {u : Value}
    (h : u.MbSynV_m443A g E) : Value.SynV_m537 Value.MbViewAt_m625A g E u := by
  rintro P a ⟨ℓ, α₀, τ_p_0, τ_p, w, hr⟩ hg
  exact (h P ℓ α₀ (some a) τ_p_0 τ_p w hr).2 a rfl hg

/-- **The V1 clause at the relevant roots of a phase start** from the clause at each named
    current-frame binding (or at the binding it is written in, every extension of the written path
    being entry-covered). -/
theorem Env.SynPlainR_m537.of_cur_m537 {Γ : BC.LftCtx} {Alpha : Finset Lifetime} {Ω : Env}
    {S : Value → PathElems → Lifetime → Prop} {g : Lifetime → Prop} {E : Env}
    (K : Env.SubjKit_m402A S)
    (hb : ∀ {pos : Nat} {x : String} {u' : Value},
      Ω.curFrame.bindings[pos]? = some (.named x, u') →
      Value.SynV_m537 S g E u' ∨ ∃ (u_c : Value) (P : PathElems) (v : Value),
        Value.SynV_m537 S g E u_c ∧ Write u_c P v u' ∧
        ∀ T, ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω ⟨pos, P ++ T⟩) :
    Env.SynPlainR_m537 (ReorgEnd.RelPos_m391A D Δ Γ Alpha Ω)
      (ReorgEnd.EntryCovered_m380A D Δ Γ Alpha Ω) S g E Ω := by
  refine Env.SynPlainR_m537.of_roots_m537 K fun {i b root} hi hget => ?_
  obtain ⟨hlt, x, r, hcur, -⟩ := hi
  have h' : Ω.bindings[i]? = some (.named x, r) := by
    rw [← Env.curFrame_bindings_getElem? hlt]
    exact hcur
  rw [hget] at h'
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h')
  exact hb hcur

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-- **The caller facts at the gate of the CallPtr `End {γ}`** (round m447A; the clause of
    `Call.callPtr_newSubjOffSpine_m443A` for every binding of the caller facts): the sixth caller
    fact at `G = Γ.live`, whose rest `{γ}` is no initial lifetime of a mutable borrow of the
    operand's result and starts no anchor pair. -/
theorem callerFacts_mbSyn_m447A {Γ Ξ' : BC.LftCtx} {γ : Lifetime} {Ω Ω₁ Ωr : Env}
    {op : BC.Operand} {f : String} {τs_v : List BC.Ty} {τ_fn τ_fn_0 : BC.Ty}
    (hi : Env.SimInvariant D Δ Γ [] Ω) (hγΓ : γ ∉ Γ.live) (hγX : γ ∉ Ω.hidden)
    (heop : EvalOp D Δ (Γ.freshBelow γ) Ω op (.fnPtr f τs_v τ_fn τ_fn_0) Ω₁)
    (hanγ : ∀ p ∈ Ω₁.anchors, p.1 ∉ ({γ} : Finset Lifetime)) :
    ∀ u, CallerFacts D Δ (Γ.freshBelow γ) Ω₁ Ξ' Ωr u →
      u.MbSynV_m443A (fun a => a ∉ Γ.live ∧ a ∉ Ωr.reach Γ.live) Ωr := by
  have hlive : Γ.live ⊆ (Γ.freshBelow γ).live := fun _ h => Finset.mem_insert_of_mem h
  have hrest : ∀ {a}, a ∈ (Γ.freshBelow γ).live \ Γ.live → a = γ := fun ha => by
    obtain ⟨h₁, h₂⟩ := Finset.mem_sdiff.mp ha
    rcases Finset.mem_insert.mp h₁ with h | h
    · exact h
    · exact absurd h h₂
  have hav₀ : Ω.AvoidsInitB_m443A γ := by
    refine Env.AvoidsInitB_m443A.of_allValid (Ξ := Env.hctx Γ Ω) (fun b hb => ?_) ?_
    · have h := hi.core.wellFormedAndLive.allLive b (by simpa only [Env.consAnonList] using hb)
      simpa only [Env.consAnonList] using h
    · intro hl
      rcases (Env.hctx_live_mem_iff Γ Ω γ).mp hl with h | h
      · exact hγΓ h
      · exact hγX h
  have hav : Ω₁.AvoidsInitB_m443A γ := (EvalOp.avoidsInit_m443A heop hav₀).2
  have havV₀ : Ω.AvoidsViewB γ := by
    refine Env.AvoidsViewB.of_allValid (Ξ := Env.hctx Γ Ω) (fun b hb => ?_) ?_
    · have h := hi.core.wellFormedAndLive.allLive b (by simpa only [Env.consAnonList] using hb)
      simpa only [Env.consAnonList] using h
    · intro hl
      rcases (Env.hctx_live_mem_iff Γ Ω γ).mp hl with h | h
      · exact hγΓ h
      · exact hγX h
  have havV : Ω₁.AvoidsViewB γ := (EvalOp.avoidsView heop havV₀).2
  exact fun u hu =>
    hu.2.2.2.2.2.1 Γ.live hlive (fun _ h => Γ.frozenLive h)
      (fun a ha => by rw [hrest ha]; exact hav)
      (fun a ha => by rw [hrest ha]; exact havV)
      (fun p hp ha => hanγ p hp (by rw [hrest ha]; exact Finset.mem_singleton_self γ))

/-- **Stage (E)'s hypothesis at the CallPtr `End {γ}`**, generalized to post-call context `Γ_out`
    with `Γ_base.live ⊆ (Γ_out.kill {γ}).live`. -/
theorem callPtr_pinIfHard_m447A {Γ_base Γ_out : BC.LftCtx} {γ : Lifetime} {Ωr : Env}
    (hsub : Γ_base.live ⊆ (Γ_out.kill {γ}).live)
    (hXnl : ∀ x ∈ Ωr.hidden, x ∉ Γ_base.live)
    (hcc : Ωr.ClosedCycles)
    (hcov : ∀ {pos : Nat} {x : String} {u' : Value},
      Ωr.curFrame.bindings[pos]? = some (.named x, u') →
      ¬ u'.Endable D Δ (Env.hctx (Γ_out.kill {γ}) Ωr) →
      ∀ {Pc : PathElems} {c : Value}, Read u' Pc c → u'.ForgetFreeAlong Pc →
      (∃ a, BC.LftDead (Env.hctx (Γ_out.kill {γ}) Ωr) (some a) ∧
        a ∈ c.hardInitLfts ∧ a ∈ c.ownInitLfts) →
      (∀ ℓ α₀ α τ_p_0 τ_p w, c ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ReorgEnd.EntryCovered_m380A D Δ Γ_out {γ} Ωr ⟨pos, Pc⟩ ∨
        ∃ P₁ P₂ d, Pc = P₁ ++ P₂ ∧ Read u' P₁ d ∧
          ∃ Α inside, BC.Forgettable D Δ.toBC (Env.hctx (Γ_out.kill {γ}) Ωr) Α
            inside d.toBC)
    (hent : ∀ {pos : Nat} {x : String} {u' : Value},
      Ωr.curFrame.bindings[pos]? = some (.named x, u') →
      u'.MbSynV_m443A (fun a => a ∉ Γ_base.live ∧ a ∉ Ωr.reach Γ_base.live) Ωr ∨
        ∃ (u_c : Value) (P : PathElems) (v : Value),
          u_c.MbSynV_m443A (fun a => a ∉ Γ_base.live ∧ a ∉ Ωr.reach Γ_base.live) Ωr ∧
          Write u_c P v u' ∧
          ∀ T, ReorgEnd.EntryCovered_m380A D Δ Γ_out {γ} Ωr ⟨pos, P ++ T⟩)
    (hnf : ∀ {pos : Nat} {x : String} {u' : Value},
      Ωr.curFrame.bindings[pos]? = some (.named x, u') →
      Value.SynV_m537 Value.SubjA_m402A (fun a => a ∉ Γ_base.live ∧ a ∉ Ωr.reach Γ_base.live) Ωr u' ∨
        ∃ (u_c : Value) (P : PathElems) (v : Value),
          Value.SynV_m537 Value.SubjA_m402A (fun a => a ∉ Γ_base.live ∧ a ∉ Ωr.reach Γ_base.live) Ωr u_c ∧
          Write u_c P v u' ∧
          ∀ T, ReorgEnd.EntryCovered_m380A D Δ Γ_out {γ} Ωr ⟨pos, P ++ T⟩) :
    ReorgEnd.PinIfHard_m447A D Δ Γ_out {γ} Ωr := fun _ =>
  have hgate : ∀ a, a ∉ (Env.hctx (Γ_out.kill {γ}) Ωr).live →
      a ∉ Γ_base.live ∧ a ∉ Ωr.reach Γ_base.live := fun _ ha =>
    ⟨fun hl => ha ((Env.hctx_live_mem_iff _ _ _).2 (.inl (hsub hl))),
     fun hr => ha ((Env.hctx_live_mem_iff _ _ _).2
       (.inr (List.mem_toFinset.mp (Env.reach_subset_hidden Ωr Γ_base.live hr))))⟩
  ⟨ReorgEnd.g19Land_of_landInv_m391A (ReorgEnd.landInv_entry_m391A hcc hcov),
    fun a => a ∉ Γ_base.live ∧ a ∉ Ωr.reach Γ_base.live,
    fun a ha hp => ⟨hXnl a ha, fun hr => hp (Env.reach_mono hsub hr)⟩,
    Env.PinInv_m447A.entry_m447A (fun _ ⟨hlt, x, r, hget, _⟩ => ⟨hlt, x, r, hget⟩) hent,
    Env.SynPlainR_m537.of_cur_m537 Env.subjKitA_m402A fun hget =>
      (hnf hget).imp (fun h => h.mono hgate) fun ⟨u_c, P, v, h, hw, hc⟩ =>
        ⟨u_c, P, v, h.mono hgate, hw, hc⟩,
    Env.SynPlainR_m537.of_cur_m537 Env.subjKitMb_m402A fun hget =>
      (hent hget).imp (fun h => h.synV_m537) fun ⟨u_c, P, v, h, hw, hc⟩ =>
        ⟨u_c, P, v, h.synV_m537, hw, hc⟩,
    Env.SynPlainR_m537.of_cur_m537 Env.subjKitMbView_m625A fun hget =>
      (hent hget).imp (fun h => h.synViewV_m625A) fun ⟨u_c, P, v, h, hw, hc⟩ =>
        ⟨u_c, P, v, h.synViewV_m625A, hw, hc⟩⟩

end BorrowCheck.LLBCA.Call

end
