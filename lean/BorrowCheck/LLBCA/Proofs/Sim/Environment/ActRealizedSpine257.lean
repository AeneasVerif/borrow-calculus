module

public import BorrowCheck.LLBCA.Proofs.Typing.ActRealizedKit257
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesSees
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.IteShiftKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPass
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MembersUnexposedDef

/-!
# The consumer chain of `act_realized` and the additive conjunct `content_buried` (round m260A, K1)

`reports/bc3-wA-m260.md`; design `reports/bc3-wI-m257.md` (investigator m257I). Additive.

* `SpineA_m257I`, `SpineA_m257I.covered`, `SpineA_m257I.of_spine`, `Env.hiddenSubject_offSpine_m257I`:
  a landing subject of a hidden lifetime at a fold-free position is off the folded spine, outside
  class (R-c′) (`Value.InResContentUncovered_m257I`).
* `Env.ContentOffSpineL_m257I`, `Env.ContentOffSpineM_m257I` (the two clauses of `content_buried`),
  `Env.ContentOffSpineM_m257I.not_pin`, `Value.offSpine_write_m257I`.

Ported from the scratch files `Tests/M257I{Consumer,Assembly,Outer}Scratch.lean`.
-/

@[expose] public section

/-! Ported from the scratch file `M257IConsumerScratch.lean` (investigator m257I). -/
/-! Scratch (investigator m257I, `reports/bc3-wI-m257.md`): the consumer chain of `act_realized`
    (final form), end to end.

    `SpineA_m257I Γ v R π u`: a fold-free spine path of `v` to `u` through activated nodes that
    satisfy the stored fact. `SpineA_m257I.covered`: the root's view has a structural walk along
    the type path whose loan lifetimes cover the lifetime of the landing node reached.
    `Env.spineA_hidden_false_m257I`: so that lifetime is not hidden (`hidden_wf`). -/

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- The lifetime `a` is dead in `Γ` or below a lifetime of `K` there. -/
def Covered_m257I (Γ : BC.LftCtx) (a : Lifetime) (K : List (Option Lifetime)) : Prop :=
  BC.LftDead Γ (some a) ∨ ∃ k ∈ K, BC.LftLe Γ (some a) k

theorem Covered_m257I.of_killsLe {Γ : BC.LftCtx} {a : Lifetime} {K K' : List (Option Lifetime)}
    (hk : KillsLe_m257I Γ K K') (h : Covered_m257I Γ a K) : Covered_m257I Γ a K' := by
  rcases h with hd | ⟨k, hkK, hle⟩
  · exact .inl hd
  · rcases hk k hkK with hdk | hm
    · exact .inl (BC.LftDead.leDead hdk hle)
    · exact .inr ⟨k, hm, hle⟩

/-- The view through which the walk is produced at a node: an activated reserved loan at its
    re-check type; any other node at its spine view (round m275B; its BC view before). -/
def Value.aView_m257I : Value → BC.Ty
  | .activatedResLoan _ _ _ β τ_f _ => .mutLoan (BC.LftVar.ofOpt β) τ_f
  | v => v.spineView_m275B

theorem RWalk_m257I.toBC_of_aView {w : Value} {π : List RStep_m257I}
    {K : List (Option Lifetime)} (h : RWalk_m257I w.aView_m257I π K) : RWalk_m257I w.toBC π K := by
  cases w with
  | activatedResLoan α τ_p τ_c β τ_f v =>
      simp only [Value.aView_m257I] at h
      simp only [Value.toBC]
      rw [BC.LftVar.monadLift_eq_ofOpt β]
      exact h.resLoan_of_mutLoan
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot
  | fnPtr | ifThenElse => exact RWalk_m257I.toBC_of_spineView_m275B _ h

/-- A walk of the walk view is a walk of the spine view (round m275B). -/
theorem RWalk_m257I.spineView_of_aView_m275B {w : Value} {π : List RStep_m257I}
    {K : List (Option Lifetime)} (h : RWalk_m257I w.aView_m257I π K) :
    RWalk_m257I w.spineView_m275B π K := by
  cases w with
  | activatedResLoan α τ_p τ_c β τ_f v =>
      simp only [Value.aView_m257I] at h
      simp only [Value.spineView_m275B]
      rw [BC.LftVar.monadLift_eq_ofOpt β]
      exact h.resLoan_of_mutLoan
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | cyclicResLoan | box | adt | bot
  | fnPtr | ifThenElse => exact h

/-- **The own view of a landing node covers its lifetime** (the `RWalk` form of
    `Value.sees_landNode_m62D`). -/
theorem Value.landNode_covered_m257I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {u : Value} {a : Lifetime}
    (hwf : u.WellFormed D Δ Γ Α ad) (hn : u.LandNode_m62D a) :
    ∃ K, RWalk_m257I u.loanView_m257I [] K ∧ RWalk_m257I u.aView_m257I [] K ∧
      Covered_m257I Γ a K := by
  cases u with
  | mutLoan vis ℓ α₀ α τ_f τs =>
      change α₀ = a at hn
      subst hn
      simp only [Value.WellFormed] at hwf
      obtain ⟨hle, hvis, -⟩ := hwf
      cases vis with
      | true =>
          simp only [Value.loanView_m257I, Value.aView_m257I, Value.spineView_m275B, Value.toBC]
          exact ⟨[some α], .mutLoan rfl .nil, .mutLoan rfl .nil,
            .inr ⟨_, List.mem_cons_self .., hle⟩⟩
      | false =>
          exact ⟨[], .nil, .nil, .inl (BC.LftDead.leDead (hvis rfl) hle)⟩
  | virtualMutLoan α₀ α v τ_f τs =>
      change α₀ = a at hn
      subst hn
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, hle, -⟩ := hwf
      simp only [Value.loanView_m257I, Value.aView_m257I, Value.spineView_m275B, Value.toBC]
      exact ⟨[some α], .mutLoan rfl .nil, .mutLoan rfl .nil,
        .inr ⟨_, List.mem_cons_self .., hle⟩⟩
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, hβ, hαβ, -, -, -, -, -, hvis, -⟩ := hwf
      have hβ₀ : BC.LftLe Γ (some α₀) β := BC.LftLe.trans hαβ hβ
      cases res with
      | true =>
          have hle : BC.LftLe Γ (some a) β := by
            rcases hn with rfl | rfl
            · exact hβ₀
            · exact hβ
          simp only [Value.loanView_m257I, Value.aView_m257I, Value.spineView_m275B]
          exact ⟨[β], .mutLoan rfl .nil, .resFut (BC.LftVar.monadLift_eq_ofOpt β) .nil,
            .inr ⟨_, List.mem_cons_self .., hle⟩⟩
      | false =>
          change α₀ = a at hn
          subst hn
          cases vis with
          | true =>
              simp only [Value.loanView_m257I, Value.aView_m257I, Value.spineView_m275B, Value.toBC]
              exact ⟨[β], .mutLoan (BC.LftVar.monadLift_eq_ofOpt β) .nil,
                .mutLoan (BC.LftVar.monadLift_eq_ofOpt β) .nil,
                .inr ⟨_, List.mem_cons_self .., hβ₀⟩⟩
          | false =>
              exact ⟨[], .nil, .nil, .inl (BC.LftDead.leDead (hvis rfl) hβ₀)⟩
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      change β₀ = a at hn
      subst hn
      simp only [Value.WellFormed] at hwf
      obtain ⟨hle, hvis, -⟩ := hwf
      cases vis with
      | true =>
          simp only [Value.loanView_m257I, Value.aView_m257I, Value.spineView_m275B, Value.toBC]
          exact ⟨[some β], .mutLoan rfl .nil, .mutLoan rfl .nil,
            .inr ⟨_, List.mem_cons_self .., hle⟩⟩
      | false =>
          exact ⟨[], .nil, .nil, .inl (BC.LftDead.leDead (hvis rfl) hle)⟩
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | activatedResLoan | box | adt | bot | fnPtr
  | ifThenElse => exact hn.elim

/-- A fold-free spine path through activated nodes that satisfy the stored fact (in `Γ`). The
    content of a live reservation that is the direct child of an activated reserved loan is
    entered only when the node has the first disjunct of `Value.ArlOk_m257I` (`arl`); otherwise the
    path stops at the child (`arlNode`): class (R-c′). -/
inductive SpineA_m257I (Γ : BC.LftCtx) : Value → PathElems → List RStep_m257I → Value → Prop
  | nil {v : Value} : SpineA_m257I Γ v [] [] v
  | box {w u : Value} {R : PathElems} {π : List RStep_m257I} :
      SpineA_m257I Γ w R π u → SpineA_m257I Γ (.box w) (.deref :: R) (.deref :: π) u
  | mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp0 τp : BC.Ty} {w u : Value}
      {R : PathElems} {π : List RStep_m257I} :
      SpineA_m257I Γ w R π u →
      SpineA_m257I Γ (.mutBorrow ℓ α₀ α τp0 τp w) (.deref :: R) (.deref :: π) u
  | tuple {ws : List Value} {i : Nat} {w u : Value} {R : PathElems} {π : List RStep_m257I} :
      ws[i]? = some w → SpineA_m257I Γ w R π u →
      SpineA_m257I Γ (.tuple ws) (.field i :: R) (.field i :: π) u
  | cons {T : String} {n : Nat} {h : Option AdtHeader} {τs : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat}
      {w u : Value} {R : PathElems} {π : List RStep_m257I} :
      vs[k]? = some w → SpineA_m257I Γ w R π u →
      SpineA_m257I Γ (.adt T n true h τs vs ηs ζ φ) (.field k :: R) (.field k :: π) u
  | fakeMutLoan {a : Option Lifetime} {w u : Value} {R : PathElems} {π : List RStep_m257I} :
      SpineA_m257I Γ w R π u → SpineA_m257I Γ (.fakeMutLoan a w) (.loan :: R) π u
  | shrLoan {vis : Bool} {ℓ : LoanId} {a : Option Lifetime} {w u : Value} {R : PathElems}
      {π : List RStep_m257I} :
      SpineA_m257I Γ w R π u → SpineA_m257I Γ (.shrLoan vis ℓ a w) (.loan :: R) π u
  | resLoan {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τp : BC.Ty} {w : Value}
      {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τf : BC.Ty} {τs : List BC.Ty}
      {u : Value} {R : PathElems} {π : List RStep_m257I} :
      SpineA_m257I Γ w R π u →
      SpineA_m257I Γ (.resLoan true ℓ α₀ α τp w vis β₀ β τf τs) (.loan :: R) (.res :: π) u
  | ite {s : SymbolicId} {b : Bool} {w : Value} {τ₀ τ : BC.Ty} {u : Value} {R : PathElems}
      {π : List RStep_m257I} :
      SpineA_m257I Γ w R π u →
      SpineA_m257I Γ (.ifThenElse s b w τ₀ τ) (.ifThenElse :: R) (.branch s b :: π) u
  | arl {α β : Option Lifetime} {p c f : BC.Ty} {w u : Value} {R : PathElems}
      {π : List RStep_m257I} :
      TyRef_m257I Γ w.spineView_m275B (.mutLoan (BC.LftVar.ofOpt β) f) → SpineA_m257I Γ w R π u →
      SpineA_m257I Γ (.activatedResLoan α p c β f w) (.loan :: R) π u
  | arlNode {α β : Option Lifetime} {p c f : BC.Ty} {w : Value} :
      w.IsResNode_m257I → TyRef_m257I Γ w.loanView_m257I (.mutLoan (BC.LftVar.ofOpt β) f) →
      SpineA_m257I Γ (.activatedResLoan α p c β f w) [.loan] [] w
  | arlArl {α β α' β' : Option Lifetime} {p c f p' c' f' : BC.Ty} {w' u : Value} {R : PathElems}
      {π : List RStep_m257I} :
      TyRef_m257I Γ (.mutLoan (BC.LftVar.ofOpt β') f') (.mutLoan (BC.LftVar.ofOpt β) f) →
      SpineA_m257I Γ (.activatedResLoan α' p' c' β' f' w') R π u →
      SpineA_m257I Γ (.activatedResLoan α p c β f (.activatedResLoan α' p' c' β' f' w'))
        (.loan :: R) π u
  | arb {α β : Option Lifetime} {p f : BC.Ty} {w u : Value} {R : PathElems}
      {π : List RStep_m257I} :
      TyRef_m257I Γ w.spineView_m275B (.mutBorrow (BC.LftVar.ofOpt β) f p) →
        SpineA_m257I Γ w R π u →
      SpineA_m257I Γ (.activatedResBorrow α p β f w) (.loan :: R) π u

/-- **The consumer fact, proved** (final form). Along a fold-free spine path through activated
    nodes that satisfy the stored fact, the view of a well-formed value has a structural walk along
    the type path whose loan lifetimes cover the lifetime of the landing node it reaches. -/
theorem SpineA_m257I.covered {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {v u : Value}
    {R : PathElems} {π : List RStep_m257I} (h : SpineA_m257I Γ v R π u) {a : Lifetime}
    (hn : u.LandNode_m62D a) :
    ∀ {Α : BC.LftSet} {ad : Bool}, v.WellFormed D Δ Γ Α ad →
      ∃ K, RWalk_m257I v.aView_m257I π K ∧ Covered_m257I Γ a K := by
  induction h with
  | nil =>
      intro Α ad hwf
      obtain ⟨K, -, hw, hc⟩ := Value.landNode_covered_m257I hwf hn
      exact ⟨K, hw, hc⟩
  | box _ ih =>
      intro Α ad hwf
      simp only [Value.WellFormed] at hwf
      obtain ⟨K, hw, hc⟩ := ih hn hwf
      exact ⟨K, by simpa only [Value.aView_m257I, Value.spineView_m275B] using RWalk_m257I.box hw.spineView_of_aView_m275B,
        hc⟩
  | mutBorrow _ ih =>
      intro Α ad hwf
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, -, -, hwc, -⟩ := hwf
      obtain ⟨K, hw, hc⟩ := ih hn hwc
      exact ⟨K, by
        simpa only [Value.aView_m257I, Value.spineView_m275B] using RWalk_m257I.mutBorrow hw.spineView_of_aView_m275B, hc⟩
  | @tuple ws i w u R π hget _ ih =>
      intro Α ad hwf
      simp only [Value.WellFormed] at hwf
      obtain ⟨hi, hw⟩ := List.getElem?_eq_some_iff.mp hget
      have hwfw : w.WellFormed D Δ Γ Α ad := hw ▸ Values.WellFormed.get hwf i hi
      have hk : (ws.map Value.spineView_m275B)[i]? = some w.spineView_m275B := by simp [hget]
      obtain ⟨K, hw', hc⟩ := ih hn hwfw
      exact ⟨K, by
        simpa only [Value.aView_m257I, Value.spineView_m275B] using RWalk_m257I.tuple hk hw'.spineView_of_aView_m275B, hc⟩
  | @cons T n hd τs vs ηs ζ φ k w u R π hget _ ih =>
      intro Α ad hwf
      obtain ⟨hk, hw⟩ := List.getElem?_eq_some_iff.mp hget
      simp only [Value.WellFormed] at hwf
      obtain ⟨T_d, hT, hch, -, -, -, -, -, hlen, -, hty, hvs, -⟩ := hwf
      have hwfw : w.WellFormed D Δ Γ Α ad := hw ▸ Values.WellFormed.get hvs k hk
      have hk' : (vs.map Value.spineView_m275B)[k]? = some w.spineView_m275B := by
        simp [hget]
      obtain ⟨K, hw', hc⟩ := ih hn hwfw
      exact ⟨K, by
        simpa only [Value.aView_m257I, Value.spineView_m275B] using
          RWalk_m257I.cons (T := T) (n := n) (τs := τs) hk' hw'.spineView_of_aView_m275B, hc⟩
  | @fakeMutLoan α w u R π _ ih =>
      intro Α ad hwf
      simp only [Value.WellFormed] at hwf
      obtain ⟨K, hw', hc⟩ := ih hn hwf
      refine ⟨α :: K, ?_, ?_⟩
      · simp only [Value.aView_m257I, Value.spineView_m275B]
        exact .mutLoan (BC.LftVar.monadLift_eq_ofOpt α) hw'.spineView_of_aView_m275B
      · rcases hc with hd | ⟨k, hk, hle⟩
        · exact .inl hd
        · exact .inr ⟨k, List.mem_cons_of_mem _ hk, hle⟩
  | @shrLoan vis ℓ α w u R π _ ih =>
      intro Α ad hwf
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, hwc⟩ := hwf
      obtain ⟨K, hw', hc⟩ := ih hn hwc
      cases vis with
      | true =>
          exact ⟨K, by
            simpa only [Value.aView_m257I, Value.spineView_m275B] using RWalk_m257I.shrLoan hw'.spineView_of_aView_m275B,
            hc⟩
      | false =>
          exact ⟨K, by simpa only [Value.aView_m257I, Value.spineView_m275B] using hw'.spineView_of_aView_m275B, hc⟩
  | @resLoan ℓ α₀ α τp w vis β₀ β τf τs u R π _ ih =>
      intro Α ad hwf
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, -, -, hwc, -⟩ := hwf
      obtain ⟨K, hw', hc⟩ := ih hn hwc
      exact ⟨K, by
        simpa only [Value.aView_m257I, Value.spineView_m275B] using RWalk_m257I.resCur hw'.spineView_of_aView_m275B, hc⟩
  | @ite s b w τ₀ τ u R π _ ih =>
      intro Α ad hwf
      simp only [Value.WellFormed] at hwf
      obtain ⟨hwc, -⟩ := hwf
      obtain ⟨K, hw', hc⟩ := ih hn hwc
      refine ⟨K, ?_, hc⟩
      cases b with
      | true =>
          simp only [Value.aView_m257I, Value.spineView_m275B]
          exact .ite hw'.spineView_of_aView_m275B
      | false =>
          simp only [Value.aView_m257I, Value.spineView_m275B]
          exact .ite hw'.spineView_of_aView_m275B
  | @arl α β p c f w u R π hsk _ ih =>
      intro Α ad hwf
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, -, hwc, -⟩ := hwf
      obtain ⟨K, hw', hc⟩ := ih hn hwc
      obtain ⟨K', hw'', hk⟩ := hsk _ _ hw'.spineView_of_aView_m275B
      exact ⟨K', hw'', hc.of_killsLe hk⟩
  | @arlNode α β p c f w hres hsk =>
      intro Α ad hwf
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, -, hwc, -⟩ := hwf
      obtain ⟨K, hw', -, hc⟩ := Value.landNode_covered_m257I hwc hn
      obtain ⟨K', hw'', hk⟩ := hsk _ _ hw'
      exact ⟨K', hw'', hc.of_killsLe hk⟩
  | @arlArl α β α' β' p c f p' c' f' w' u R π hsk _ ih =>
      intro Α ad hwf
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, -, hwc, -⟩ := hwf
      obtain ⟨K, hw', hc⟩ := ih hn hwc
      obtain ⟨K', hw'', hk⟩ := hsk _ _ hw'
      exact ⟨K', hw'', hc.of_killsLe hk⟩
  | @arb α β p f w u R π hsk _ ih =>
      intro Α ad hwf
      simp only [Value.WellFormed] at hwf
      obtain ⟨-, hwc, -⟩ := hwf
      obtain ⟨K, hw', hc⟩ := ih hn hwc
      obtain ⟨K', hw'', hk⟩ := hsk _ _ hw'.spineView_of_aView_m275B
      refine ⟨K', ?_, hc.of_killsLe hk⟩
      simp only [Value.aView_m257I, Value.spineView_m275B]
      rw [BC.LftVar.monadLift_eq_ofOpt β]
      exact hw''.resBorrow_of_mutBorrow

/-- **End of the chain, hidden lifetimes.** In an environment with `hidden_wf`, a fold-free spine
    path of a named binding through activated nodes that satisfy the stored fact reaches no
    landing node of a hidden lifetime. -/
theorem Env.spineA_hidden_false_m257I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) {x : String} {root u : Value} {Α : BC.LftSet} {ad : Bool}
    (hb : (BC.Binder.named x, root) ∈ Ω.bindings)
    (hwf : root.WellFormed D Δ (Env.hctx Γ Ω) Α ad) {P : PathElems} {π : List RStep_m257I}
    (hs : SpineA_m257I (Env.hctx Γ Ω) root P π u) {a : Lifetime} (hn : u.LandNode_m62D a)
    (ha : a ∈ Ω.hidden) : False := by
  obtain ⟨K, hw, hc⟩ := hs.covered hn hwf
  have hw' := hw.toBC_of_aView
  rcases hc with hd | ⟨k, hk, hle⟩
  · cases hd with
    | dead he hnl =>
        cases he
        exact hnl (by simp only [Env.hctx, Finset.mem_union]; exact .inr (List.mem_toFinset.mpr ha))
    | emptyDead he => cases he
  · obtain ⟨b, hbe, hbh, -⟩ := hctx_le_hidden_m67D hhw hle a rfl ha
    subst hbe
    have hm : b ∈ root.toBC.lifetimes := hw'.mem_lifetimes hk
    have hi : b ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hbh, hm⟩
    rw [hhw.2.2.1 x root hb] at hi
    simp at hi

end BorrowCheck.LLBCA

/-! Ported from the scratch file `M257IAssemblyScratch.lean` (investigator m257I). -/
/-! Scratch (investigator m257I, `reports/bc3-wI-m257.md`): the assembly of the consumer chain.
    From `act_realized` on a value, a path on the folded spine with no folded value above its end
    and outside class (R-c′) is a `SpineA_m257I` path; hence (with `hidden_wf`) a landing subject
    of a HIDDEN lifetime at a fold-free position is off the folded spine or in (R-c′). -/

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- No folded value at a strict prefix of `P`. -/
def Value.FoldFreeAlong_m257I (root : Value) (P : PathElems) : Prop :=
  ∀ (Q₀ : PathElems) (e : PathElem) (Q₁ : PathElems) (T : String) (n : Nat)
    (αs : Option AdtHeader) (τs : List BC.Ty) (υs : List Value) (ηs : List Lifetime)
    (ζ : Option Lifetime) (φ : Bool),
    P = Q₀ ++ e :: Q₁ → ¬ Read root Q₀ (.adt T n false αs τs υs ηs ζ φ)

/-- **Class (R-c′)**: `P` enters the content of a live reservation that is the direct child of an
    activated reserved loan whose re-check type does not keep the kills of the reservation's full
    view (an ARL-LIFT node, or a raw reservation given back into a hidden loan and then raised). -/
def Value.InResContentUncovered_m257I (Γ : BC.LftCtx) (root : Value) (P : PathElems) : Prop :=
  ∃ (Q₀ R : PathElems) (α : Option Lifetime) (p c : BC.Ty) (β : Option Lifetime) (f : BC.Ty)
    (w : Value), P = Q₀ ++ .loan :: .loan :: R ∧
    Read root Q₀ (.activatedResLoan α p c β f w) ∧ w.IsLiveRes ∧
    ¬ TyRef_m257I Γ w.spineView_m275B (.mutLoan (BC.LftVar.ofOpt β) f)

theorem Value.ActRealized_m257I.child {Γ : BC.LftCtx} {v c : Value} {e : PathElem}
    (hc : v.childAt e = some c) (h : v.ActRealized_m257I Γ) : c.ActRealized_m257I Γ :=
  ⟨fun Q α τ_p τ_c β τ_f x hr => h.1 (e :: Q) α τ_p τ_c β τ_f x (Read.cons_iff.mpr ⟨c, hc, hr⟩),
    fun Q α τ_p β τ_f x hr => h.2 (e :: Q) α τ_p β τ_f x (Read.cons_iff.mpr ⟨c, hc, hr⟩)⟩

theorem Value.FoldFreeAlong_m257I.child {v c : Value} {e : PathElem} {R : PathElems}
    (hc : v.childAt e = some c) (h : v.FoldFreeAlong_m257I (e :: R)) :
    c.FoldFreeAlong_m257I R := by
  intro Q₀ e' Q₁ T n αs τs υs ηs ζ φ hR hr
  exact h (e :: Q₀) e' Q₁ T n αs τs υs ηs ζ φ (by simp [hR]) (Read.cons_iff.mpr ⟨c, hc, hr⟩)

theorem Value.InResContentUncovered_m257I.cons {Γ : BC.LftCtx} {v c : Value} {e : PathElem}
    {R : PathElems} (hc : v.childAt e = some c) (h : c.InResContentUncovered_m257I Γ R) :
    v.InResContentUncovered_m257I Γ (e :: R) := by
  obtain ⟨Q₀, R', α, p, c', β, f, w, hR, hr, hl, hn⟩ := h
  exact ⟨e :: Q₀, R', α, p, c', β, f, w, by simp [hR], Read.cons_iff.mpr ⟨c, hc, hr⟩, hl, hn⟩

/-- **The assembly.** A path on the folded spine of a value that satisfies `act_realized`, with no
    folded value above its end and outside class (R-c′), is a `SpineA_m257I` path to the node it
    reads. -/
theorem SpineA_m257I.of_spine {Γ : BC.LftCtx} {R : PathElems} {v u : Value} (hr : Read v R u)
    (hsp : v.FoldedSpineAlong R) (hact : v.ActRealized_m257I Γ)
    (hff : v.FoldFreeAlong_m257I R) (hnr : ¬ v.InResContentUncovered_m257I Γ R) :
    ∃ π, SpineA_m257I Γ v R π u := by
  induction R generalizing v with
  | nil =>
      cases hr.det (.base rfl rfl)
      exact ⟨[], .nil⟩
  | cons e R ih =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      have hactc := hact.child hc
      have hffc := hff.child hc
      have hnrc : ¬ c.InResContentUncovered_m257I Γ R := fun h => hnr (h.cons hc)
      unfold Value.FoldedSpineAlong at hsp
      split at hsp
      next heq => exact absurd heq (by simp)
      next w P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨π, hπ⟩ := ih hrc hsp hactc hffc hnrc
          exact ⟨_, .box hπ⟩
      next ℓ α₀ α τp0 τp w P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨π, hπ⟩ := ih hrc hsp hactc hffc hnrc
          exact ⟨_, .mutBorrow hπ⟩
      next ws i P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          have hc' := hc
          simp only [Value.childAt] at hc'
          obtain ⟨π, hπ⟩ := ih hrc
            (by obtain ⟨w, hw', hs⟩ := hsp; rw [hc'] at hw'; cases hw'; exact hs) hactc hffc hnrc
          exact ⟨_, .tuple hc' hπ⟩
      next T n cb hd τs vs ηs ζ φ i P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          have hc' := hc
          simp only [Value.childAt] at hc'
          cases cb with
          | false =>
              exact (hff [] (.field i) R T n hd τs vs ηs ζ φ rfl (.base rfl rfl)).elim
          | true =>
              obtain ⟨π, hπ⟩ := ih hrc
                (by obtain ⟨w, hw', hs⟩ := hsp; rw [hc'] at hw'; cases hw'; exact hs) hactc hffc
                hnrc
              exact ⟨_, .cons hc' hπ⟩
      next α w P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨π, hπ⟩ := ih hrc hsp hactc hffc hnrc
          exact ⟨_, .fakeMutLoan hπ⟩
      next vis ℓ α w P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨π, hπ⟩ := ih hrc hsp hactc hffc hnrc
          exact ⟨_, .shrLoan hπ⟩
      next ℓ α₀ α τp w vis β₀ β τf τs P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨π, hπ⟩ := ih hrc hsp hactc hffc hnrc
          exact ⟨_, .resLoan hπ⟩
      next α τp τc β τf w P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨π, hπ⟩ := ih hrc hsp hactc hffc hnrc
          rcases hact.1 [] α τp τc β τf w (.base rfl rfl) with hs | ⟨hres, hl⟩
          · exact ⟨_, .arl hs hπ⟩
          · cases R with
            | nil =>
                cases hrc.det (.base rfl rfl)
                exact ⟨[], .arlNode hres hl⟩
            | cons e' R' =>
                by_cases hs : TyRef_m257I Γ w.spineView_m275B (.mutLoan (BC.LftVar.ofOpt β) τf)
                · exact ⟨_, .arl hs hπ⟩
                · cases w with
                  | activatedResLoan α' p' c' β' f' w' => exact ⟨_, .arlArl hl hπ⟩
                  | resLoan res ℓ α₀ α'' τp' v_c vis β₀ β'' τf' τs =>
                      cases res with
                      | false => exact hres.elim
                      | true =>
                          have he : e' = .loan := by
                            cases e' with
                            | loan => rfl
                            | deref => exact absurd hsp (by simp [Value.FoldedSpineAlong])
                            | field j => exact absurd hsp (by simp [Value.FoldedSpineAlong])
                            | ifThenElse => exact absurd hsp (by simp [Value.FoldedSpineAlong])
                            | bot => exact absurd hsp (by simp [Value.FoldedSpineAlong])
                            | var => exact absurd hsp (by simp [Value.FoldedSpineAlong])
                            | cycle => exact absurd hsp (by simp [Value.FoldedSpineAlong])
                          subst he
                          exact (hnr ⟨[], R', α, τp, τc, β, τf, _, rfl, .base rfl rfl, trivial,
                            hs⟩).elim
                  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
                  | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan
                  | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
                  | cyclicResLoan | box | adt | bot | fnPtr | ifThenElse => exact hres.elim
      next α τp β τf w P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨π, hπ⟩ := ih hrc hsp hactc hffc hnrc
          exact ⟨_, .arb (hact.2 [] α τp β τf w (.base rfl rfl)) hπ⟩
      next s b w τ₀ τ P heq =>
          obtain ⟨rfl, rfl⟩ := List.cons.inj heq
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨π, hπ⟩ := ih hrc hsp hactc hffc hnrc
          exact ⟨_, .ite hπ⟩
      next => exact hsp.elim

/-- **End to end, hidden lifetimes** (the fact REAL has to establish before a call, for activated
    content at fold-free positions: it HOLDS at every state of `act_realized`, with no realization
    step). In an environment with `hidden_wf` and `act_realized`, a landing subject of a hidden
    lifetime of a named binding, at a position with no folded value above it and outside class
    (R-c′), is off the folded spine. -/
theorem Env.hiddenSubject_offSpine_m257I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω)
    (hact : Env.ActRealized_m257I Γ Ω) {x : String} {root : Value} {P : PathElems} {a : Lifetime}
    (hb : (BC.Binder.named x, root) ∈ Ω.bindings) (hsub : root.LandSubjectAt P a)
    (ha : a ∈ Ω.hidden) (hff : root.FoldFreeAlong_m257I P)
    (hnr : ¬ root.InResContentUncovered_m257I (Env.hctx Γ Ω) P) : ¬ root.FoldedSpineAlong P := by
  intro hsp
  obtain ⟨u, hr, hn⟩ := hsub.node_m62D
  obtain ⟨π, hπ⟩ := SpineA_m257I.of_spine hr hsp (hact _ root hb) hff hnr
  exact Env.spineA_hidden_false_m257I hhw hb (hwf.bindingsWf _ hb) hπ hn ha

end BorrowCheck.LLBCA

/-! Ported from the scratch file `M257IOuterScratch.lean` (investigator m257I). -/
/-! Scratch (investigator m257I, `reports/bc3-wI-m257.md`): the outer conjunct, cheaper design.

    `Env.ContentOffSpineL_m257I` / `…M_m257I` (candidate ADDITIVE stored conjunct `content_buried`):
    an outer landing subject / member borrow in activated content, at a position with no folded
    value above it and outside class (R-c′), is OFF the folded spine. The three stored outer
    clauses and their definitions are untouched.
    1. It is the fold-free fragment of m253's `F` forms (`of_F`).
    2. Its consumer fact: no such borrow is on a pin path.
    3. Its hidden-loan half is a THEOREM at every state of `act_realized` (no realization step).
    4. Its carry across an arrival (a write at or below an off-spine position). -/

namespace BorrowCheck.LLBCA
open BorrowCheck

variable {D : BC.DeclCtx}

/-! ## m253's `F` form, repeated (definitions only) -/

def Value.FoldAnchorX_m257I (D : BC.DeclCtx) (root : Value) (Q : PathElems) (v : Value)
    (τ : BC.Ty) : Prop :=
  ∃ Q₀, root.FoldedSpineAlong Q₀ ∧ Read root Q v ∧
    ∃ (k : Nat) (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ₀ : BC.Ty)
      (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime)
      (φ : Bool) (T_d : BC.TypeDecl),
      Q = Q₀ ++ [.field k] ∧ Read root Q₀ (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧
      D.HasTypeDecl T T_d ∧ (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some τ

/-- `Value.BelowBotF_m253I`, verbatim. -/
def Value.BelowBotFX_m257I (D : BC.DeclCtx) (root : Value) (S : PathElems) : Prop :=
  ∃ (Q : PathElems) (v : Value) (τ : BC.Ty) (S₁ S₂ : PathElems) (A : BC.Ty),
    S = Q ++ S₁ ++ S₂ ∧ root.FoldAnchorX_m257I D Q v τ ∧ Value.StructAtD D true v τ S₁ (.bot A)

/-- `Value.BuriedF_m253I`, verbatim. -/
def Value.BuriedFX_m257I (D : BC.DeclCtx) (root : Value) (P : PathElems) : Prop :=
  ¬ root.FoldedSpineAlong P ∨ root.BelowBotFX_m257I D P

/-- **At a fold-free position `BuriedF` is "off the folded spine"**: a fold-field anchor needs a
    folded value above. -/
theorem Value.BuriedFX_m257I.offSpine {root : Value} {P : PathElems}
    (h : root.BuriedFX_m257I D P) (hff : root.FoldFreeAlong_m257I P) :
    ¬ root.FoldedSpineAlong P := by
  rcases h with h | ⟨Q, v, τ, S₁, S₂, A, hS, ⟨Q₀, -, -, k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d,
    hQ, hr, -, -⟩, -⟩
  · exact h
  · subst hQ
    exact (hff Q₀ (.field k) (S₁ ++ S₂) T n (some (αs, θ₀)) τs vs ηs ζ φ (by simp [hS]) hr).elim

/-! ## The additive conjunct -/

/-- **`content_buried`, loans** (candidate, additive): an outer landing subject of a hidden or
    non-frozen lifetime in activated content, with no folded value above it and outside class
    (R-c′), is off the folded spine. -/
def Env.ContentOffSpineL_m257I (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (α₀ : Lifetime),
    Ω.bindings[i]? = some (.named x, root) → root.LandSubjectAt P α₀ →
    Ω.curFrame.bindings.length ≤ i → (α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen) →
    root.InArlArbContent P → root.FoldFreeAlong_m257I P →
    ¬ root.InResContentUncovered_m257I (Env.hctx Γ Ω) P → ¬ root.FoldedSpineAlong P

/-- **`content_buried`, member borrows** (candidate, additive): the same for an outer mutable
    borrow whose initial lifetime or view is a member lifetime. -/
def Env.ContentOffSpineM_m257I (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Ω.OutsideCurFrame π → Ω.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (α₀ ∈ Env.memLfts_m210C Γ Ω ∨ ∃ a, α = some a ∧ a ∈ Env.memLfts_m210C Γ Ω) →
    root.InArlArbContent π.projs → root.FoldFreeAlong_m257I π.projs →
    ¬ root.InResContentUncovered_m257I (Env.hctx Γ Ω) π.projs →
    ¬ root.FoldedSpineAlong π.projs

/-- m253's `Env.LoansLandedOuterF_m253I`, verbatim body. -/
def Env.LoansLandedOuterFX_m257I (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (i : Nat) (x : String) (root : Value) (P : PathElems) (α₀ : Lifetime),
    Ω.bindings[i]? = some (.named x, root) → root.LandSubjectAt P α₀ →
    Ω.curFrame.bindings.length ≤ i → (α₀ ∈ Ω.hidden ∨ α₀ ∉ Γ.frozen) →
    root.BuriedFX_m257I D P ∨ root.InsideFoldedHidingChainAlong Ω P α₀

/-- m253's `Env.MembersUnexposedF_m253I`, verbatim body. -/
def Env.MembersUnexposedFX_m257I (D : BC.DeclCtx) (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
    (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    Ω.OutsideCurFrame π → Ω.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
    (α₀ ∈ Env.memLfts_m210C Γ Ω ∨ ∃ a, α = some a ∧ a ∈ Env.memLfts_m210C Γ Ω) →
    root.BuriedFX_m257I D π.projs

/-- 1a. The additive conjunct is the fold-free fragment of the `F` form (loans). -/
theorem Env.ContentOffSpineL_m257I.of_F {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.LoansLandedOuterFX_m257I D Γ Ω) : Env.ContentOffSpineL_m257I Γ Ω := by
  intro i x root P α₀ hb hs hi ha _ hff _
  rcases h i x root P α₀ hb hs hi ha with h | ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, -⟩
  · exact h.offSpine hff
  · exact (hff Q e S T n αs τs υs ηs ζ φ hP hr).elim

/-- 1b. The additive conjunct is the fold-free fragment of the `F` form (member borrows). -/
theorem Env.ContentOffSpineM_m257I.of_F {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.MembersUnexposedFX_m257I D Γ Ω) : Env.ContentOffSpineM_m257I Γ Ω := by
  intro π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr hm _ hff _
  exact (h π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr hm).offSpine hff

/-- **2. The consumer fact** (what empties the rows): an outer member borrow in the content of an
    activated node, with no folded value above it and outside class (R-c′), is on NO pin path. -/
theorem Env.ContentOffSpineM_m257I.not_pin {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.ContentOffSpineM_m257I Γ Ω) {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (ho : Ω.OutsideCurFrame π) (hb : Ω.bindings[π.pos]? = some (.named x, root))
    (hr : Read root π.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hm : α₀ ∈ Env.memLfts_m210C Γ Ω ∨ ∃ a, α = some a ∧ a ∈ Env.memLfts_m210C Γ Ω)
    (hc : root.InArlArbContent π.projs) (hff : root.FoldFreeAlong_m257I π.projs)
    (hnr : ¬ root.InResContentUncovered_m257I (Env.hctx Γ Ω) π.projs) :
    ¬ root.PinAlong π.projs :=
  fun hpin => h π x root ℓ α₀ α τ_p_0 τ_p w ho hb hr hm hc hff hnr
    (Value.PinAlong.foldedSpine _ hpin)

/-- **3. The hidden half of the loan clause is a theorem** at every state with `act_realized`,
    `hidden_wf` and well-formedness — in every frame, with no realization step: the fact REAL would
    have to establish before a call for activated content at fold-free positions. -/
theorem Env.contentOffSpineL_hidden_m257I {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {ad : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω)
    (hact : Env.ActRealized_m257I Γ Ω) (i : Nat) (x : String) (root : Value) (P : PathElems)
    (α₀ : Lifetime) (hb : Ω.bindings[i]? = some (.named x, root))
    (hs : root.LandSubjectAt P α₀) (ha : α₀ ∈ Ω.hidden) (hff : root.FoldFreeAlong_m257I P)
    (hnr : ¬ root.InResContentUncovered_m257I (Env.hctx Γ Ω) P) : ¬ root.FoldedSpineAlong P :=
  Env.hiddenSubject_offSpine_m257I hwf hhw hact (List.mem_of_getElem? hb) hs ha hff hnr

/-- **4. The carry across an arrival**: after a write at `W`, a position off the folded spine at
    `W` stays off it, and so does every position below `W` (whatever is written). -/
theorem Value.offSpine_write_m257I {root root' old x : Value} {W : PathElems}
    (hr : Read root W old) (hw : Write root W x root') (hoff : ¬ root.FoldedSpineAlong W)
    (X : PathElems) : ¬ root'.FoldedSpineAlong (W ++ X) :=
  fun h => hoff ((Value.FoldedSpineAlong.writeAt_iff_m18 hr hw).mp
    (Value.FoldedSpineAlong.of_append_tuD h))

/-- **`act_realized` alone does not bury a member BORROW**: a value that satisfies it (exact
    child), with a mutable borrow of an arbitrary lifetime `k` on the folded spine in activated
    content at a fold-free position. So the borrow half of the outer fact has to be CARRIED (a
    stored conjunct); only the hidden-loan half is a consequence of `act_realized`. -/
theorem actRealized_borrow_onSpine_m257I (Γ : BC.LftCtx) (a : Option Lifetime) (P C p0 p : BC.Ty)
    (ℓ : LoanId) (k : Lifetime) (v : Value) (hv : v.ActRealized_m257I Γ) :
    (Value.activatedResLoan a P C none (Value.mutBorrow ℓ k (some k) p0 p v).toBC
        (.fakeMutLoan none (.mutBorrow ℓ k (some k) p0 p v))).ActRealized_m257I Γ ∧
      (Value.activatedResLoan a P C none (Value.mutBorrow ℓ k (some k) p0 p v).toBC
        (.fakeMutLoan none (.mutBorrow ℓ k (some k) p0 p v))).FoldedSpineAlong [.loan, .loan] ∧
      (Value.activatedResLoan a P C none (Value.mutBorrow ℓ k (some k) p0 p v).toBC
        (.fakeMutLoan none (.mutBorrow ℓ k (some k) p0 p v))).InArlArbContent [.loan, .loan] ∧
      Read (Value.activatedResLoan a P C none (Value.mutBorrow ℓ k (some k) p0 p v).toBC
        (.fakeMutLoan none (.mutBorrow ℓ k (some k) p0 p v))) [.loan, .loan]
        (.mutBorrow ℓ k (some k) p0 p v) := by
  refine ⟨⟨?_, ?_⟩, by simp [Value.FoldedSpineAlong],
    ⟨[], [.loan], _, rfl, .base rfl rfl, .inr ⟨_, _, _, _, _, _, rfl⟩⟩,
    Read.cons_iff.mpr ⟨.fakeMutLoan none (.mutBorrow ℓ k (some k) p0 p v), by simp [Value.childAt],
      Read.cons_iff.mpr ⟨.mutBorrow ℓ k (some k) p0 p v, by simp [Value.childAt],
        .base rfl rfl⟩⟩⟩
  · intro Q α τ_p τ_c β τ_f c hr
    cases Q with
    | nil =>
        cases hr.det (.base rfl rfl)
        exact Value.ArlOk_m257I.of_eq (by
          simp only [Value.toBC]
          rw [BC.LftVar.monadLift_eq_ofOpt none])
    | cons e Q =>
        obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc₁
            subst hc₁
            cases Q with
            | nil => cases hr₁.det (.base rfl rfl)
            | cons e Q =>
                obtain ⟨c₂, hc₂, hr₂⟩ := Read.cons_iff.mp hr₁
                cases e with
                | loan =>
                    simp only [Value.childAt, Option.some.injEq] at hc₂
                    subst hc₂
                    cases Q with
                    | nil => cases hr₂.det (.base rfl rfl)
                    | cons e Q =>
                        obtain ⟨c₃, hc₃, hr₃⟩ := Read.cons_iff.mp hr₂
                        cases e with
                        | deref =>
                            simp only [Value.childAt, Option.some.injEq] at hc₃
                            subst hc₃
                            exact hv.1 Q α τ_p τ_c β τ_f c hr₃
                        | var | field | loan | cycle | bot | ifThenElse =>
                            simp [Value.childAt] at hc₃
                | var | field | deref | cycle | bot | ifThenElse => simp [Value.childAt] at hc₂
        | var | field | deref | cycle | bot | ifThenElse => simp [Value.childAt] at hc₁
  · intro Q α τ_p β τ_f c hr
    cases Q with
    | nil => cases hr.det (.base rfl rfl)
    | cons e Q =>
        obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
        cases e with
        | loan =>
            simp only [Value.childAt, Option.some.injEq] at hc₁
            subst hc₁
            cases Q with
            | nil => cases hr₁.det (.base rfl rfl)
            | cons e Q =>
                obtain ⟨c₂, hc₂, hr₂⟩ := Read.cons_iff.mp hr₁
                cases e with
                | loan =>
                    simp only [Value.childAt, Option.some.injEq] at hc₂
                    subst hc₂
                    cases Q with
                    | nil => cases hr₂.det (.base rfl rfl)
                    | cons e Q =>
                        obtain ⟨c₃, hc₃, hr₃⟩ := Read.cons_iff.mp hr₂
                        cases e with
                        | deref =>
                            simp only [Value.childAt, Option.some.injEq] at hc₃
                            subst hc₃
                            exact hv.2 Q α τ_p β τ_f c hr₃
                        | var | field | loan | cycle | bot | ifThenElse =>
                            simp [Value.childAt] at hc₃
                | var | field | deref | cycle | bot | ifThenElse => simp [Value.childAt] at hc₂
        | var | field | deref | cycle | bot | ifThenElse => simp [Value.childAt] at hc₁

end BorrowCheck.LLBCA

/-! ## The consumer from the stored form (round m260A) -/

namespace BorrowCheck.LLBCA
open BorrowCheck

/-- `Env.hiddenSubject_offSpine_m257I` from the stored, context-free conjunct
    `Env.ActRealized0_m257I`. -/
theorem Env.hiddenSubject_offSpine0_m257I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω)
    (hact : Env.ActRealized0_m257I Ω) {x : String} {root : Value} {P : PathElems} {a : Lifetime}
    (hb : (BC.Binder.named x, root) ∈ Ω.bindings) (hsub : root.LandSubjectAt P a)
    (ha : a ∈ Ω.hidden) (hff : root.FoldFreeAlong_m257I P)
    (hnr : ¬ root.InResContentUncovered_m257I (Env.hctx Γ Ω) P) : ¬ root.FoldedSpineAlong P :=
  Env.hiddenSubject_offSpine_m257I hwf hhw (hact.toCtx Γ) hb hsub ha hff hnr

end BorrowCheck.LLBCA

end
