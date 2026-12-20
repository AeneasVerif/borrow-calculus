module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MbSynCaller443
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.InitProt
public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallerFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PinAlong
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass

/-!
# The new subjects of the call-return `End {γ}` at its entry (round m443A, stage (S))

`reports/bc3-wA-m443.md`. At Eval-CallPtr, the call is simulated in `Γ.freshBelow γ` and its
`End {γ}` starts at the return state `Ωr`. A NEW subject of that End is a mutable borrow of a
named caller root whose initial lifetime `α₀` is hidden and protected only through `γ`
(`α₀ ∉ prot(Γ, Ωr) = reach_{Ωr}(Γ.live)`). The sixth conjunct of the call's caller facts
(`Call.CallerMbSyn_m443A`) at `G = Γ.live` — whose rest `{γ}` is fresh at the call: no mutable
borrow has it as initial lifetime (validity in `Γ`, kept by the pointer operand) and no anchor pair
starts at it — puts every such borrow off the root's folded spine or inside a folded value hiding
its chain (`Call.callPtr_newSubjOffSpine_m443A`), hence at no pinnable position
(`Value.MbSynV_m443A.not_pinnable`), except inside the call's output at the destination.
With L7.2 at `Ωr` for the old subjects, no subject of the `End {γ}` sits at a pinnable position of
a named caller root at the End's entry, outside the destination's output; the walk's triggers
and the exit pass's violators there are arrivals of the End run. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **Off the folded spine or inside a fold hiding the chain means not pinnable** (along a path
    with no variable payload step). -/
theorem Value.MbSynV_m443A.not_pinnable {g : Lifetime → Prop} {E : Env} {u : Value}
    (h : u.MbSynV_m443A g E) {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hr : Read u P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hg : g α₀)
    (hvar : PathElem.var ∉ P) :
    ¬ u.PinnableAlong (fun η => η = α₀ ∨ η ∈ E.chain α₀) P := by
  intro hpin
  rcases (h P ℓ α₀ α τ_p_0 τ_p w hr).1 hg with hns | hi
  · exact hns (Value.PinAlong.foldedSpine P (Value.PinnableAlong.pinAlong hr hpin hvar))
  · obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη⟩ := hi
    refine hpin Q e S _ hP hrQ ?_
    simp only [Value.PinBlocks, Value.ownHidden, Value.foldInfo]
    rcases hη with hη | ⟨η, hη, hc⟩
    · exact ⟨α₀, hη, .inl rfl⟩
    · exact ⟨η, hη, .inr hc⟩

end BorrowCheck.LLBCA

namespace BorrowCheck.LLBCA.Call

/-- **Stage (S) of the call-return `End {γ}`** (round m443A): at the return state `Ωr` of
    Eval-CallPtr, every named caller root is off its folded spine or inside a fold hiding the chain
    at every mutable borrow whose initial lifetime is neither live in the caller's `Γ` nor
    reached from it — or it is the destination, written with the call's output at a visible path
    of a root that satisfies it. From the sixth caller fact (`Call.CallerMbSyn_m443A`) at
    `G = Γ.live`: `γ` is no initial lifetime of a mutable borrow of the pointer operand's result
    (validity in `Γ`, `γ` fresh, `EvalOp.avoidsInit_m443A`) and starts no anchor pair (`hanγ`). -/
theorem callPtr_newSubjOffSpine_m443A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Ξ : BC.LftCtx}
    {γ : Lifetime} {Ω Ω₁ Ωr : Env} {op : BC.Operand} {f : String} {τs_v : List BC.Ty}
    {τ_fn τ_fn_0 : BC.Ty} {ν : SymbolicId → SymbolicId} {lγ : List Lifetime}
    {τs_i : List BC.Ty} (hi : Env.SimInvariant D Δ Γ [] Ω) (hγΓ : γ ∉ Γ.live)
    (hγX : γ ∉ Ω.hidden)
    (heop : EvalOp D Δ (Γ.freshBelow γ) Ω op (.fnPtr f τs_v τ_fn τ_fn_0) Ω₁)
    (hanγ : ∀ p ∈ Ω₁.anchors, p.1 ∉ ({γ} : Finset Lifetime))
    (hcaller : OutcomeCallerFrame (Γ.freshBelow γ).live
      (CallOutputValue D Δ (Γ.freshBelow γ) ν f lγ τs_i)
      (CallerFacts D Δ (Γ.freshBelow γ) Ω₁) Ω₁ (.state .unit Ξ Ωr))
    {x : String} {u' : Value} (hmem : (BC.Binder.named x, u') ∈ Ωr.curFrame.bindings) :
    u'.MbSynV_m443A (fun a => a ∉ Γ.live ∧ a ∉ Ωr.reach Γ.live) Ωr ∨
      ∃ u_c P v, u_c.MbSynV_m443A (fun a => a ∉ Γ.live ∧ a ∉ Ωr.reach Γ.live) Ωr ∧
        CallOutputValue D Δ (Γ.freshBelow γ) ν f lγ τs_i v ∧ u_c.VisibleAlong P ∧
        Write u_c P v u' := by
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
  have hfacts : ∀ u, CallerFacts D Δ (Γ.freshBelow γ) Ω₁ Ξ Ωr u →
      u.MbSynV_m443A (fun a => a ∉ Γ.live ∧ a ∉ Ωr.reach Γ.live) Ωr := fun u hu =>
    hu.2.2.2.2.2.1 Γ.live hlive (fun _ h => Γ.frozenLive h)
      (fun a ha => by rw [hrest ha]; exact hav)
      (fun a ha => by rw [hrest ha]; exact havV)
      (fun p hp ha => hanγ p hp (by rw [hrest ha]; exact Finset.mem_singleton_self γ))
  obtain ⟨_, _, _, _, hcase⟩ := hcaller hmem
  rcases hcase with ⟨-, hPb⟩ | ⟨u_c, P, v, -, hPb, hPv, hvisP, hwr⟩
  · exact .inl (hfacts u' hPb)
  · exact .inr ⟨u_c, P, v, hfacts u_c hPb, hPv, hvisP, hwr⟩

end BorrowCheck.LLBCA.Call

end
