module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.OuterProt
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.HiddenEnd
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Finish
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedTransport
public import BorrowCheck.LLBCA.Proofs.EnlargeCyclicSets
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksExit
public import BorrowCheck.BC.Proofs.HR.FnptrViews
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.FnptrCovResBC

/-!
# The visible nodes of the current frame along the lifetime-ending phase (V9 case 3)

Proof-only (`reports/bc3-inv-g19.md` §3, `reports/bc3-w1-v9-hdying.md`). A forward invariant of the
runtime part of Reorg-EndLifetimes on every node at a visible path of a named binding of the current
frame (`Env.NodesOK (DyingNodeOK L H Pr)`), with `L` the live lifetimes of the phase context, `H` the
hidden lifetimes and `Pr` the protected lifetimes at the entry:
- a mutable borrow with a hidden initial lifetime has it in `Pr` or a current view in `L`;
- a loan whose initial lifetime dies gives back a value whose BC view is `CovLive L`, i.e. whose
  visible borrows have their current views in `L`.

A give-back writes a value whose BC view is the latest view of the loan
(`subtypedValSequence.toBC_latest`), so the written nodes satisfy the invariant
(`DyingNodeOK.of_covLive`). A Keep step needs a dead current view, which the invariant excludes for an
unprotected borrow. The closing End keeps current views and initial lifetimes, so at the exit a dead
mutable borrow at a visible path of a named binding has a protected initial lifetime
(`Env.NodesOK.dead_prot_exit`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Covariant live views of a BC type -/

/-- Proof-only: under some symbol map `ν`, every covariant view (`BC.Ty.CovView`: the current
    views of the borrows reached through tuples, boxes, borrow currents, loan contents,
    constructors and conditionals) of `τ` is a lifetime of `L`. -/
def CovLive (D : BC.DeclCtx) (L : Finset Lifetime) (τ : BC.Ty) : Prop :=
  ∃ ν : SymbolicId → SymbolicId,
    ∀ g, BC.Ty.CovView D (τ.substSymbolicIds ν) g → ∃ a, g = some a ∧ a ∈ L

/-- `CovLive` is monotone in the live lifetimes. -/
theorem CovLive.mono {D : BC.DeclCtx} {L L' : Finset Lifetime} {τ : BC.Ty} (hL : L ⊆ L')
    (h : CovLive D L τ) : CovLive D L' τ := by
  obtain ⟨ν, hν⟩ := h
  refine ⟨ν, fun g hg => ?_⟩
  obtain ⟨a, rfl, ha⟩ := hν g hg
  exact ⟨a, rfl, hL ha⟩

/-- `CovLive` descends to a part of the type whose covariant views are covariant views of the
    type. -/
theorem CovLive.of_sub {D : BC.DeclCtx} {L : Finset Lifetime} {τ τ' : BC.Ty}
    (h : CovLive D L τ)
    (hsub : ∀ ν g, BC.Ty.CovView D (τ'.substSymbolicIds ν) g →
      BC.Ty.CovView D (τ.substSymbolicIds ν) g) : CovLive D L τ' := by
  obtain ⟨ν, hν⟩ := h
  exact ⟨ν, fun g hg => hν g (hsub ν g hg)⟩

/-- A view of `τ` under `ν` is a covariant view of `τ` under `ν` when `τ` is a mutable borrow. -/
theorem CovLive.mutBorrow_view {D : BC.DeclCtx} {L : Finset Lifetime} {α : Option Lifetime}
    {τ_p τ_c : BC.Ty} (h : CovLive D L (.mutBorrow (BC.LftVar.ofOpt α) τ_p τ_c)) :
    (∃ a, α = some a ∧ a ∈ L) ∧ CovLive D L τ_c := by
  refine ⟨?_, h.of_sub fun ν g hg => ?_⟩
  · obtain ⟨ν, hν⟩ := h
    exact hν α (by
      rw [BC.Ty.CovView.iff]
      simp [BC.Ty.substSymbolicIds, BC.Ty.covViewChild])
  · rw [BC.Ty.CovView.iff]
    simp only [BC.Ty.substSymbolicIds, BC.Ty.covViewChild]
    exact .inr hg

/-- The same for a reserved borrow (`β` its borrow view, `τ_p` its promise). -/
theorem CovLive.resBorrow_view {D : BC.DeclCtx} {L : Finset Lifetime} {α : Option BC.LftVar}
    {β : Option Lifetime} {τ_p τ_f : BC.Ty}
    (h : CovLive D L (.resBorrow α τ_p (BC.LftVar.ofOpt β) τ_f)) :
    (∃ b, β = some b ∧ b ∈ L) ∧ CovLive D L τ_p := by
  refine ⟨?_, h.of_sub fun ν g hg => ?_⟩
  · obtain ⟨ν, hν⟩ := h
    exact hν β (by
      rw [BC.Ty.CovView.iff]
      simp [BC.Ty.substSymbolicIds, BC.Ty.covViewChild])
  · rw [BC.Ty.CovView.iff]
    simp only [BC.Ty.substSymbolicIds, BC.Ty.covViewChild]
    exact .inr hg

/-- The content of a mutable loan. -/
theorem CovLive.mutLoan_content {D : BC.DeclCtx} {L : Finset Lifetime} {α : Option BC.LftVar}
    {τ : BC.Ty} (h : CovLive D L (.mutLoan α τ)) : CovLive D L τ :=
  h.of_sub fun _ _ hg => by
    rw [BC.Ty.CovView.iff]
    simpa only [BC.Ty.substSymbolicIds, BC.Ty.covViewChild] using hg

/-- A mutable loan with `CovLive` content. -/
theorem CovLive.mutLoan_of {D : BC.DeclCtx} {L : Finset Lifetime} {α : Option BC.LftVar}
    {τ : BC.Ty} (h : CovLive D L τ) : CovLive D L (.mutLoan α τ) := by
  refine h.of_sub fun ν g hg => ?_
  rw [BC.Ty.CovView.iff] at hg
  simpa only [BC.Ty.substSymbolicIds, BC.Ty.covViewChild] using hg

/-! ### The node predicate -/

/-- Proof-only: the facts the lifetime-ending phase needs at a node at a visible path of a named
    binding of the current frame (`L`: live lifetimes of the phase context, `H`: hidden lifetimes,
    `Pr`: protected lifetimes at the entry). Only the head of the node matters. A reserved loan
    with a reserved content (`res = true`) activates into an invisible node, so only the other
    reserved loans need their future. -/
def DyingNodeOK (D : BC.DeclCtx) (L : Finset Lifetime) (H : List Lifetime) (Pr : Finset Lifetime) :
    Value → Prop
  | .mutBorrow _ α₀ α _ _ _ => α₀ ∈ H → α₀ ∈ Pr ∨ ∃ a, α = some a ∧ a ∈ L
  | .mutLoan _ _ α₀ _ τ_f τs => α₀ ∉ L → CovLive D L (latestFuture τ_f τs)
  | .virtualMutLoan α₀ _ _ τ_f τs => α₀ ∉ L → CovLive D L (latestFuture τ_f τs)
  | .cyclicMutLoan _ _ _ _ τ_f τs => CovLive D L (latestFuture τ_f τs)
  | .resBorrow _ _ α₀ _ τ_p τs β₀ β _ _ => α₀ ∉ L →
      CovLive D L (latestFuture τ_p τs) ∧ (β₀ ∈ H → β₀ ∈ Pr ∨ ∃ b, β = some b ∧ b ∈ L)
  | .resLoan res _ α₀ _ _ _ _ β₀ _ τ_f τs =>
      res = false → α₀ ∉ L → β₀ ∉ L → CovLive D L (latestFuture τ_f τs)
  | .cyclicResBorrow _ _ β₀ β _ _ τ_p τs =>
      CovLive D L (latestFuture τ_p τs) ∧ (β₀ ∈ H → β₀ ∈ Pr ∨ ∃ b, β = some b ∧ b ∈ L)
  | .cyclicResLoan _ _ _ β₀ _ τ_f τs _ => β₀ ∉ L → CovLive D L (latestFuture τ_f τs)
  | _ => True

/-- The BC view of a node, `CovLive`, gives the node facts. -/
theorem DyingNodeOK.of_covLive {D : BC.DeclCtx} {L : Finset Lifetime} {H : List Lifetime}
    {Pr : Finset Lifetime} {w : Value} (h : CovLive D L w.toBC) : DyingNodeOK D L H Pr w := by
  cases w with
  | mutBorrow ℓ α₀ α τ_p_0 τ_p v_c =>
      simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at h
      exact fun _ => .inr (CovLive.mutBorrow_view h).1
  | mutLoan vis ℓ α₀ α τ_f τs =>
      intro _
      cases vis with
      | true =>
          simp only [Value.toBC] at h
          exact CovLive.mutLoan_content h
      | false => simpa only [Value.toBC] using h
  | virtualMutLoan α₀ α v τ_f τs =>
      simp only [Value.toBC] at h
      exact fun _ => CovLive.mutLoan_content h
  | cyclicMutLoan vis ℓ Α_c α τ_f τs =>
      show CovLive D L _
      cases vis with
      | true =>
          simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at h
          exact CovLive.mutLoan_content h
      | false => simpa only [Value.toBC] using h
  | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      intro _
      cases res with
      | true =>
          simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at h
          obtain ⟨hβ, hp⟩ := CovLive.resBorrow_view h
          exact ⟨hp, fun _ => .inr hβ⟩
      | false =>
          simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at h
          obtain ⟨hβ, hc⟩ := CovLive.mutBorrow_view h
          exact ⟨hc, fun _ => .inr hβ⟩
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      intro hres _ _
      subst hres
      cases vis with
      | true =>
          simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at h
          exact CovLive.mutLoan_content h
      | false => simpa only [Value.toBC] using h
  | cyclicResBorrow ℓ Α_c β₀ β τ_f_0 τ_f τ_p τs =>
      simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at h
      obtain ⟨hβ, hc⟩ := CovLive.mutBorrow_view h
      exact ⟨hc, fun _ => .inr hβ⟩
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      intro _
      cases vis with
      | true =>
          simp only [Value.toBC] at h
          exact CovLive.mutLoan_content h
      | false => simpa only [Value.toBC] using h
  | lit | var | tuple | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan
  | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow | activatedResLoan | box | adt
  | variants | bot | fnPtr | ifThenElse =>
      simp [DyingNodeOK]

/-- `CovLive` descends to the BC view of a visible child: `toBC` converts the child at a visible
    position of a borrow's current value, a loan's content, a box, a tuple, an unfolded
    constructor or a conditional. -/
theorem CovLive.visibleChildAt {D : BC.DeclCtx} {L : Finset Lifetime} {w c : Value}
    {e : PathElem} (h : CovLive D L w.toBC) (hc' : w.visibleChildAt e = some c) :
    CovLive D L c.toBC := by
  refine h.of_sub fun ν g hc => ?_
  rw [BC.Ty.CovView.iff]
  cases w with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.visibleChildAt] at hc'
          simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covViewChild, List.map_map]
          exact ⟨_, List.mem_map_of_mem (List.mem_of_getElem? hc'), hc⟩
      | deref | loan | cycle | var | bot | ifThenElse => simp [Value.visibleChildAt] at hc'
  | mutBorrow =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc'
          subst hc'
          simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covViewChild]
          exact .inr hc
      | field | loan | cycle | var | bot | ifThenElse => simp [Value.visibleChildAt] at hc'
  | fakeMutLoan =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc'
          subst hc'
          simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covViewChild]
          exact hc
      | field | deref | cycle | var | bot | ifThenElse => simp [Value.visibleChildAt] at hc'
  | shrLoan vis =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc'
          subst hc'
          cases vis with
          | false =>
              rw [← BC.Ty.CovView.iff]
              simpa only [Value.toBC] using hc
          | true =>
              simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covViewChild]
              exact hc
      | field | deref | cycle | var | bot | ifThenElse => simp [Value.visibleChildAt] at hc'
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc'
              subst hc'
              simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covViewChild]
              exact hc
          | field | deref | cycle | var | bot | ifThenElse => simp [Value.visibleChildAt] at hc'
      | false =>
          cases e with
          | field | deref | loan | cycle | var | bot | ifThenElse =>
              simp [Value.visibleChildAt] at hc'
  | box =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc'
          subst hc'
          simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covViewChild]
          exact hc
      | field | loan | cycle | var | bot | ifThenElse => simp [Value.visibleChildAt] at hc'
  | adt T n cons =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              simp only [Value.visibleChildAt] at hc'
              simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covViewChild, List.map_map]
              exact ⟨_, List.mem_map_of_mem (List.mem_of_getElem? hc'), hc⟩
          | deref | loan | cycle | var | bot | ifThenElse => simp [Value.visibleChildAt] at hc'
      | false =>
          cases e with
          | field | deref | loan | cycle | var | bot | ifThenElse =>
              simp [Value.visibleChildAt] at hc'
  | variants T n τs vs V =>
      cases e with
      | field i =>
          by_cases hn : n < V.length
          · simp only [Value.visibleChildAt, hn, ↓reduceIte] at hc'
            simp only [Value.toBC, BC.Ty.substSymbolicIds_variants, BC.Ty.covViewChild]
            exact ⟨_, List.mem_map_of_mem (List.mem_set hn _),
              _, List.mem_map_of_mem (List.mem_map_of_mem (List.mem_of_getElem? hc')), hc⟩
          · simp [Value.visibleChildAt, hn] at hc'
      | deref | loan | cycle | var | bot | ifThenElse => simp [Value.visibleChildAt] at hc'
  | ifThenElse s b =>
      cases e with
      | ifThenElse =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc'
          subst hc'
          cases b with
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.substSymbolicIds,
                BC.Ty.covViewChild]
              exact .inr hc
          | true =>
              simp only [Value.toBC, ↓reduceIte, BC.Ty.substSymbolicIds, BC.Ty.covViewChild]
              exact .inl hc
      | field | deref | loan | cycle | var | bot => simp [Value.visibleChildAt] at hc'
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
  | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow
  | activatedResLoan | cyclicResBorrow | cyclicResLoan | bot | fnPtr =>
      simp [Value.visibleChildAt] at hc'

/-- `CovLive` of the BC view of a value gives the node facts at each of its visible nodes. -/
theorem DyingNodeOK.of_covLive_read {D : BC.DeclCtx} {L : Finset Lifetime} {H : List Lifetime}
    {Pr : Finset Lifetime} : ∀ {S : PathElems} {w r : Value}, CovLive D L w.toBC →
      w.VisibleAlong S → Read w S r → DyingNodeOK D L H Pr r
  | [], w, r, h, _, hr => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact DyingNodeOK.of_covLive h
  | e :: S, w, r, h, hv, hr => by
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp hv
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      obtain rfl : c' = c := Option.some.inj (hc'.symm.trans (Value.childAt_of_visibleChildAt hc))
      exact DyingNodeOK.of_covLive_read (h.visibleChildAt hc) hcv hr'

/-- A write strictly below a node keeps its head, hence its node facts. -/
theorem Write.dyingNodeOK_cons {D : BC.DeclCtx} {L : Finset Lifetime} {H : List Lifetime} {Pr : Finset Lifetime}
    {old new r : Value} {e : PathElem} {S : PathElems} (hw : Write old (e :: S) new r)
    (h : DyingNodeOK D L H Pr old) : DyingNodeOK D L H Pr r := by
  cases hw with
  | base hp _ => cases hp
  | derefMutBorrow hv _ hout _ =>
      subst hv hout
      exact h
  | virtualMutLoan hv _ hout _ =>
      subst hv hout
      exact h
  | resLoan hv _ hout _ =>
      subst hv hout
      exact h
  | cyclicResLoan hv _ hout _ =>
      subst hv hout
      exact h
  | var _ _ hout _ | derefBox _ _ hout _ | cyclicMutBorrow _ _ hout _
  | pinnedMutBorrow _ _ hout _ | fakeMutLoan _ _ hout _ | bot _ _ hout _ | shrLoan _ _ hout _
  | deadMutBorrow _ _ hout _ | deadShrBorrow _ _ hout _
  | activatedResBorrow _ _ hout _ | activatedResLoan _ _ hout _ | fieldTuple _ _ _ hout _
  | fieldAdt _ _ _ hout _ | fieldVariants _ _ _ hout _ | ifThenElse _ _ hout _ =>
      subst hout
      simp [DyingNodeOK]

/-! ### The invariant -/

/-- Proof-only: `N` holds at every node at a visible path of a named binding of the current
    frame. -/
def Env.NodesOK (N : Value → Prop) (Ω : Env) : Prop :=
  ∀ (π : Path) (r : Value), π.pos < Ω.curFrame.bindings.length → Ω.VisiblePath π →
    EnvRead Ω π r → N r

/-- A path visible after a write, and not strictly below the written position, is visible
    before it. -/
theorem EnvWrite.visiblePath_back {Ω Ω' : Env} {π ρ : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω')
    (hρ : ρ.pos = π.pos → ∀ e S, ρ.projs ≠ π.projs ++ e :: S) (h : Ω'.VisiblePath ρ) :
    Ω.VisiblePath ρ := by
  obtain ⟨x, root, hb, hal⟩ := h
  obtain ⟨root₀, hb₀⟩ := hw.named_getElem? hb
  refine ⟨x, root₀, hb₀, ?_⟩
  cases hw with
  | @base _ target hl hwv hΩ =>
      subst hΩ
      have hl' : (Ω.update π.pos target).lookup ρ.pos = some root := by simp [Env.lookup, hb]
      have hl₀ : Ω.lookup ρ.pos = some root₀ := by simp [Env.lookup, hb₀]
      by_cases hp : ρ.pos = π.pos
      · rw [hp] at hl' hl₀
        rw [Env.lookup_update_self hl] at hl'
        obtain rfl := Option.some.inj hl'
        obtain rfl := Option.some.inj (hl₀.symm.trans hl)
        exact (hwv.visibleAlong_iff ρ.projs (hρ hp)).mp hal
      · rw [Env.lookup_update_ne (Ne.symm hp)] at hl'
        obtain rfl := Option.some.inj (hl'.symm.trans hl₀)
        exact hal

/-- A path visible in an environment, extended along a visible path of the value it reads, is
    visible. -/
theorem Env.VisiblePath.append {Ω : Env} {π : Path} {v : Value} {S : PathElems}
    (h : Ω.VisiblePath π) (hr : EnvRead Ω π v) (hv : v.VisibleAlong S) :
    Ω.VisiblePath (π ++ S) := by
  obtain ⟨x, root, hb, hal⟩ := h
  refine ⟨x, root, hb, ?_⟩
  cases hr with
  | base hl hrd =>
      have hl' : Ω.lookup π.pos = some root := by simp [Env.lookup, hb]
      obtain rfl := Option.some.inj (hl.symm.trans hl')
      exact Value.VisibleAlong.append hal hrd hv

/-- **A write keeps `Env.NodesOK N`**, given `N` at every visible node of the written value when
    the written position is a visible position of the current frame (`hnew`), and `N` kept by
    writes strictly below a node (`hcons`). -/
theorem Env.NodesOK.write {N : Value → Prop} {Ω Ω' : Env} {π : Path} {new : Value}
    (h : Env.NodesOK N Ω) (hw : EnvWrite Ω π new Ω')
    (hcons : ∀ {old r n : Value} {e : PathElem} {S : PathElems},
      Write old (e :: S) n r → N old → N r)
    (hnew : π.pos < Ω.curFrame.bindings.length → Ω.VisiblePath π →
      ∀ S r, new.VisibleAlong S → Read new S r → N r) :
    Env.NodesOK N Ω' := by
  have hlen : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
    cases hw with
    | base _ _ hΩ =>
        subst hΩ
        exact Env.curFrame_bindings_length_update _ _ _
  intro ρ r hpos hvis hr
  rw [hlen] at hpos
  rcases hw.read_cases hr with ⟨hd, hs⟩ | ⟨S, hS, hn⟩ | ⟨S, hS, hne, old, hold, hwo⟩
  · refine h ρ r hpos (hw.visiblePath_back (fun hp e S he => ?_) hvis) hs
    exact hd.1 ⟨hp.symm, ⟨e :: S, he.symm⟩⟩
  · subst hS
    have hvπ' : Ω'.VisiblePath π := by
      obtain ⟨x, root, hb, hal⟩ := hvis
      exact ⟨x, root, hb, Value.VisibleAlong.of_append hal⟩
    have hvπ : Ω.VisiblePath π := hw.visiblePath_back (fun _ e S he => by
      have := congrArg List.length he
      simp at this) hvπ'
    have hnv : new.VisibleAlong S := by
      obtain ⟨x, root, hb, hal⟩ := hvis
      cases hw.read_written with
      | base hl hrd =>
          have hl' : Ω'.lookup π.pos = some root := by
            simp only [Path.append_pos] at hb
            simp [Env.lookup, hb]
          obtain rfl := Option.some.inj (hl.symm.trans hl')
          exact Value.visibleAlong_append_read hal hrd
    exact hnew hpos hvπ S r hnv hn
  · obtain ⟨e, S', rfl⟩ := List.exists_cons_of_ne_nil hne
    subst hS
    have hvρ : Ω.VisiblePath ρ := hw.visiblePath_back (fun _ e₁ S₁ he₁ => by
      have := congrArg List.length he₁
      simp at this) hvis
    exact hcons hwo (h ρ old hpos hvρ hold)

/-- **A write of a node with the visible children of the overwritten one keeps
    `Env.NodesOK N`**, when the node keeps `N` (`hnode`). -/
theorem Env.NodesOK.write_node {N : Value → Prop} {Ω Ω' : Env} {π : Path} {old new : Value}
    (h : Env.NodesOK N Ω) (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old)
    (hcons : ∀ {old r n : Value} {e : PathElem} {S : PathElems},
      Write old (e :: S) n r → N old → N r)
    (hnode : N old → N new) (hch : ∀ e, new.visibleChildAt e = old.visibleChildAt e) :
    Env.NodesOK N Ω' := by
  refine h.write hw hcons fun hpos hvis S r hv hrn => ?_
  cases S with
  | nil =>
      obtain rfl := Read.det hrn (.base rfl rfl)
      exact hnode (h π old hpos hvis hr)
  | cons e S =>
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp hv
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hrn
      obtain rfl : c' = c := Option.some.inj (hc'.symm.trans (Value.childAt_of_visibleChildAt hc))
      rw [hch] at hc
      have hro : Read old (e :: S) r := Read.cons_iff.mpr ⟨c', Value.childAt_of_visibleChildAt hc, hr'⟩
      have hvo : old.VisibleAlong (e :: S) := Value.visibleAlong_cons.mpr ⟨c', hc, hcv⟩
      cases hr with
      | base hl hrd =>
          exact h (π ++ (e :: S)) r hpos (hvis.append (.base hl hrd) hvo)
            (EnvRead.append (π₀ := π.projs) (pos := π.pos) (.base hl hrd) hro)

/-- A write keeps the length of the current frame. -/
theorem EnvWrite.curFrame_length {Ω Ω' : Env} {π : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω') : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  cases hw with
  | base _ _ hΩ =>
      subst hΩ
      exact Env.curFrame_bindings_length_update _ _ _

/-- A path visible after the write of a node with no visible child is visible before it. -/
theorem EnvWrite.visiblePath_back_leaf {Ω Ω' : Env} {π ρ : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω') (hleaf : ∀ e, new.visibleChildAt e = none)
    (h : Ω'.VisiblePath ρ) : Ω.VisiblePath ρ := by
  refine hw.visiblePath_back (fun hp e S he => ?_) h
  obtain ⟨x, root, hb, hal⟩ := h
  cases hw.read_written with
  | base hl hrd =>
      have hl' : Ω'.lookup π.pos = some root := by
        rw [← hp]
        simp [Env.lookup, hb]
      obtain rfl := Option.some.inj (hl.symm.trans hl')
      rw [he] at hal
      have hv := Value.visibleAlong_append_read hal hrd
      obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hv
      rw [hleaf e] at hc
      cases hc

/-- A path visible after a write at a disjoint path is visible before it. -/
theorem EnvWrite.visiblePath_back_disjoint {Ω Ω' : Env} {π ρ : Path} {new : Value}
    (hw : EnvWrite Ω π new Ω') (hd : Path.Disjoint π ρ) (h : Ω'.VisiblePath ρ) :
    Ω.VisiblePath ρ :=
  hw.visiblePath_back (fun hp e S he => hd.1 ⟨hp.symm, ⟨e :: S, he.symm⟩⟩) h

/-- The write of a node with no visible child keeps `Env.NodesOK N`, when it keeps `N` at the
    overwritten node. -/
theorem Env.NodesOK.write_leaf {N : Value → Prop} {Ω Ω' : Env} {π : Path} {old new : Value}
    (h : Env.NodesOK N Ω) (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old)
    (hcons : ∀ {old r n : Value} {e : PathElem} {S : PathElems},
      Write old (e :: S) n r → N old → N r)
    (hnode : N old → N new) (hleaf : ∀ e, new.visibleChildAt e = none) :
    Env.NodesOK N Ω' := by
  refine h.write hw hcons fun hpos hvis S r hv hrn => ?_
  cases S with
  | nil =>
      obtain rfl := Read.det hrn (.base rfl rfl)
      exact hnode (h π old hpos hvis hr)
  | cons e S =>
      obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hv
      rw [hleaf e] at hc
      cases hc

/-- The only visible node of a node with no visible child is itself. -/
theorem Value.read_of_leaf {m r : Value} {S : PathElems} (hleaf : ∀ e, m.visibleChildAt e = none)
    (hv : m.VisibleAlong S) (hr : Read m S r) : r = m := by
  cases S with
  | nil => exact Read.det hr (.base rfl rfl)
  | cons e S =>
      obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hv
      rw [hleaf e] at hc
      cases hc

/-- The write of a node with no visible child keeps `Env.NodesOK N`, when the node satisfies `N`
    whenever its position is visible. -/
theorem Env.NodesOK.write_leaf' {N : Value → Prop} {Ω Ω' : Env} {π : Path} {new : Value}
    (h : Env.NodesOK N Ω) (hw : EnvWrite Ω π new Ω')
    (hcons : ∀ {old r n : Value} {e : PathElem} {S : PathElems},
      Write old (e :: S) n r → N old → N r)
    (hnode : π.pos < Ω.curFrame.bindings.length → Ω.VisiblePath π → N new)
    (hleaf : ∀ e, new.visibleChildAt e = none) :
    Env.NodesOK N Ω' :=
  h.write hw hcons fun hpos hvis _ _ hv hr => by
    rw [Value.read_of_leaf hleaf hv hr]
    exact hnode hpos hvis

/-- The write of a value whose BC view is `CovLive` keeps the node invariant. -/
theorem Env.NodesOK.write_covLive {D : BC.DeclCtx} {L : Finset Lifetime} {H : List Lifetime}
    {Pr : Finset Lifetime} {Ω Ω' : Env} {π : Path} {new : Value}
    (h : Env.NodesOK (DyingNodeOK D L H Pr) Ω) (hw : EnvWrite Ω π new Ω')
    (hcov : π.pos < Ω.curFrame.bindings.length → Ω.VisiblePath π → CovLive D L new.toBC) :
    Env.NodesOK (DyingNodeOK D L H Pr) Ω' :=
  h.write hw (fun hw h => Write.dyingNodeOK_cons hw h) fun hpos hvis _ _ hv hr =>
    DyingNodeOK.of_covLive_read (hcov hpos hvis) hv hr

/-- The BC view of a give-back value, possibly wrapped in a fake mutable loan. -/
theorem CovLive.ite_fakeMutLoan {D : BC.DeclCtx} {L : Finset Lifetime} {vis : Bool}
    {α : Option Lifetime} {v : Value} (h : CovLive D L v.toBC) :
    CovLive D L (if vis then Value.fakeMutLoan α v else v).toBC := by
  cases vis with
  | true =>
      simp only [↓reduceIte, Value.toBC]
      exact CovLive.mutLoan_of h
  | false => simpa only [Bool.false_eq_true, ↓reduceIte] using h

/-- A dead lifetime is not live. -/
theorem LftDead.not_mem_live {Γ : BC.LftCtx} {a : Lifetime} (h : BC.LftDead Γ (some a)) :
    a ∉ Γ.live := by
  cases h with
  | emptyDead hα_eq => cases hα_eq
  | dead hα_eq h => cases hα_eq; exact h

/-- A dead optional lifetime is no live lifetime. -/
theorem LftDead.not_live_view {Γ : BC.LftCtx} {α : Option Lifetime} (h : BC.LftDead Γ α) :
    ¬ ∃ a, α = some a ∧ a ∈ Γ.live := by
  rintro ⟨a, rfl, ha⟩
  exact LftDead.not_mem_live h ha

/-- The node facts of a mutable borrow whose current view becomes `∅` while it is dead. -/
theorem DyingNodeOK.view_none {L : Finset Lifetime} {H : List Lifetime} {Pr : Finset Lifetime}
    {Γ : BC.LftCtx} (hL : L = Γ.live) {α₀ : Lifetime} {α : Option Lifetime}
    (hd : BC.LftDead Γ α) (h : α₀ ∈ H → α₀ ∈ Pr ∨ ∃ a, α = some a ∧ a ∈ L) :
    α₀ ∈ H → α₀ ∈ Pr ∨ ∃ a, (none : Option Lifetime) = some a ∧ a ∈ L := by
  intro hh
  rcases h hh with hp | hv
  · exact .inl hp
  · subst hL
    exact absurd hv (LftDead.not_live_view hd)

theorem Value.visibleChildAt_deadMutBorrow {α : Option Lifetime}
    {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v? : Option Value} {e : PathElem} :
    (Value.deadMutBorrow α τ_p_0 τ_p τ_c_0 τ_c v?).visibleChildAt e = none := by
  simp [Value.visibleChildAt]

theorem Value.visibleChildAt_cyclicMutBorrow {ℓ : LoanId} {Α_c : BC.LftSet}
    {α : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Ty} {v_c : Value} {e : PathElem} :
    (Value.cyclicMutBorrow ℓ Α_c α τ_p_0 τ_p τ_c_0 τ_c v_c).visibleChildAt e = none := by
  simp [Value.visibleChildAt]

theorem Value.visibleChildAt_cyclicResLoan {vis : Bool} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β₀ β : Lifetime} {τ_f : BC.Ty} {τs : List BC.Ty} {v_c : Value} {e : PathElem} :
    (Value.cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c).visibleChildAt e = none := by
  simp [Value.visibleChildAt]

/-- The visible nodes of a node with no visible child, possibly wrapped in a fake mutable loan. -/
theorem Value.read_ite_fakeMutLoan_leaf {c : Bool} {α : Option Lifetime} {m r : Value}
    {S : PathElems} (hleaf : ∀ e, m.visibleChildAt e = none)
    (hv : (if c then Value.fakeMutLoan α m else m).VisibleAlong S)
    (hr : Read (if c then Value.fakeMutLoan α m else m) S r) :
    r = .fakeMutLoan α m ∨ r = m := by
  have hm : ∀ {S r}, m.VisibleAlong S → Read m S r → r = m := by
    intro S r hv hr
    cases S with
    | nil => exact Read.det hr (.base rfl rfl)
    | cons e S =>
        obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hv
        rw [hleaf e] at hc
        cases hc
  cases c with
  | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hv hr
      exact .inr (hm hv hr)
  | true =>
      simp only [↓reduceIte] at hv hr
      cases S with
      | nil => exact .inl (Read.det hr (.base rfl rfl))
      | cons e S =>
          obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp hv
          obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
          obtain rfl : c' = c :=
            Option.some.inj (hc'.symm.trans (Value.childAt_of_visibleChildAt hc))
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc
              subst hc
              exact .inr (hm hcv hr')
          | field | deref | cycle | var | bot | ifThenElse => simp [Value.visibleChildAt] at hc

/-- The visible nodes of a mutable borrow: the borrow itself, and the visible nodes of its
    current value. -/
theorem DyingNodeOK.mutBorrow_read {D : BC.DeclCtx} {L : Finset Lifetime} {H : List Lifetime}
    {Pr : Finset Lifetime} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v_c r : Value} {S : PathElems}
    (hroot : DyingNodeOK D L H Pr (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) (hcov : CovLive D L v_c.toBC)
    (hv : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c).VisibleAlong S)
    (hr : Read (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c) S r) : DyingNodeOK D L H Pr r := by
  cases S with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exact hroot
  | cons e S =>
      obtain ⟨c, hc, hcv⟩ := Value.visibleAlong_cons.mp hv
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      obtain rfl : c' = c := Option.some.inj (hc'.symm.trans (Value.childAt_of_visibleChildAt hc))
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at hc
          subst hc
          exact DyingNodeOK.of_covLive_read hcov hcv hr'
      | field | loan | cycle | var | bot | ifThenElse => simp [Value.visibleChildAt] at hc

/-- **One ending step keeps the node invariant** (`L` the live lifetimes of the step context). -/
theorem DirectReorgEnd.nodesOK {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {H : List Lifetime} {Pr : Finset Lifetime} {Ω Ω' : Env}
    (hstep : DirectReorgEnd D Δ Γ Ω Ω') (h : Env.NodesOK (DyingNodeOK D Γ.live H Pr) Ω) :
    Env.NodesOK (DyingNodeOK D Γ.live H Pr) Ω' := by
  have hc : ∀ {old r n : Value} {e : PathElem} {S : PathElems},
      Write old (e :: S) n r → DyingNodeOK D Γ.live H Pr old → DyingNodeOK D Γ.live H Pr r :=
    fun hw h => Write.dyingNodeOK_cons hw h
  cases hstep with
  | deadMutBorrow hr hw =>
      exact h.write_leaf hw hr hc (fun _ => by simp [DyingNodeOK])
        (fun e => by simp [Value.visibleChildAt])
  | pinnedMutBorrowReset hr hd hw =>
      exact h.write_leaf hw hr hc (fun _ => by simp [DyingNodeOK])
        (fun e => by simp [Value.visibleChildAt])
  | deadShrBorrow hr hw =>
      exact h.write_leaf hw hr hc (fun _ => by simp [DyingNodeOK])
        (fun e => by simp [Value.visibleChildAt])
  | shrBorrowKeep hr hd hl hw =>
      exact h.write_leaf hw hr hc (fun _ => by simp [DyingNodeOK])
        (fun e => by simp [Value.visibleChildAt])
  | shrBorrowKill hr hd hw =>
      exact h.write_leaf hw hr hc (fun _ => by simp [DyingNodeOK])
        (fun e => by simp [Value.visibleChildAt])
  | shrLoan hr hd hw =>
      exact h.write_node hw hr hc (fun _ => by simp [DyingNodeOK]) fun e => by
        cases e with
        | field | deref | loan | cycle | var | bot | ifThenElse => rfl
  | mutBorrowKeep hr hd hl hw =>
      exact h.write_node hw hr hc (fun hn => DyingNodeOK.view_none rfl hd hn) fun e => by
        cases e with
        | field | deref | loan | cycle | var | bot | ifThenElse => rfl
  | mutBorrowKill hb hl hdisj hd hcl hw₁ hsrc houter hseq hw₂ =>
      refine (h.write_leaf hw₁ hb hc (fun _ => by simp [DyingNodeOK])
        (fun _ => Value.visibleChildAt_deadMutBorrow)).write_covLive hw₂
        fun hpos hvis => ?_
      rw [hw₁.curFrame_length] at hpos
      have hn := h _ _ hpos (hw₁.visiblePath_back_leaf
        (fun _ => Value.visibleChildAt_deadMutBorrow) hvis) hl
      refine CovLive.ite_fakeMutLoan ?_
      rw [subtypedValSequence.toBC_latest hseq]
      exact hn (LftDead.not_mem_live hd)
  | virtualMutLoan hr hd hcl hsrc houter hseq hw =>
      refine h.write_covLive hw fun hpos hvis => ?_
      have hn := h _ _ hpos hvis hr
      simp only [Value.toBC]
      refine CovLive.mutLoan_of ?_
      rw [subtypedValSequence.toBC_latest hseq]
      exact hn (LftDead.not_mem_live hd)
  | fakeMutLoan hr hd hw =>
      exact h.write_node hw hr hc (fun _ => by simp [DyingNodeOK]) fun e => by
        cases e with
        | field | deref | loan | cycle | var | bot | ifThenElse => rfl
  | cyclicMutBorrowKeep hr hw =>
      exact h.write_leaf hw hr hc (fun _ => by simp [DyingNodeOK])
        (fun e => by simp [Value.visibleChildAt])
  | cyclicMutLoan hr hd hw =>
      exact h.write_leaf hw hr hc id (fun e => by simp [Value.visibleChildAt])
  | mutBorrowCyclic hb hl hd hcl hwInner hw =>
      exact h.write_leaf hw hb hc (fun _ => by simp [DyingNodeOK])
        (fun e => by simp [Value.visibleChildAt])
  | pinnedMutBorrowKill hb hl hdisj hd hcl hw₁ hsrc houter hseq hw₂ =>
      refine (h.write_leaf hw₁ hb hc (fun _ => by simp [DyingNodeOK])
        (fun _ => Value.visibleChildAt_deadMutBorrow)).write_covLive hw₂
        fun hpos hvis => ?_
      rw [hw₁.curFrame_length] at hpos
      have hn := h _ _ hpos (hw₁.visiblePath_back_leaf
        (fun _ => Value.visibleChildAt_deadMutBorrow) hvis) hl
      refine CovLive.ite_fakeMutLoan ?_
      rw [subtypedValSequence.toBC_latest hseq]
      exact hn (LftDead.not_mem_live hd)
  | pinnedMutBorrowCyclic hb hl hd hcl hwInner hw =>
      exact h.write_leaf hw hb hc (fun _ => by simp [DyingNodeOK])
        (fun e => by simp [Value.visibleChildAt])
  | cyclicMutBorrow hb hl hdisj hw₁ hsrc houter hseq hw₂ =>
      refine (h.write_leaf hw₁ hb hc (fun _ => by simp [DyingNodeOK])
        (fun _ => Value.visibleChildAt_deadMutBorrow)).write_covLive hw₂
        fun hpos hvis => ?_
      rw [hw₁.curFrame_length] at hpos
      have hn := h _ _ hpos (hw₁.visiblePath_back_leaf
        (fun _ => Value.visibleChildAt_deadMutBorrow) hvis) hl
      refine CovLive.ite_fakeMutLoan ?_
      rw [subtypedValSequence.toBC_latest hseq]
      exact hn
  | resBorrowKeep hr hd hl hw =>
      refine h.write_leaf hw hr hc (fun hn hα => ?_) (fun e => by simp [Value.visibleChildAt])
      obtain ⟨hcov, hβ⟩ := hn hα
      exact ⟨hcov, DyingNodeOK.view_none rfl hd hβ⟩
  | @resBorrowActivate π_l π_b π_src res_l res_b vis vis' ℓ α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v_p v_b v'_b v_l v'_l v''_l v_src Ω₁ P_src Α_b
      hl hb hd hdisj hsrc houter hseq he_base he_b hβ hvis he_l he_future he_vis hw_l hw_b =>
      subst he_base he_b hβ hvis he_l he_future he_vis
      have h₁ : Env.NodesOK (DyingNodeOK D Γ.live H Pr) Ω₁ := by
        refine h.write hw_l hc fun hpos hvisl S r hv hr => ?_
        have hn := h _ _ hpos hvisl hl
        cases res_l with
        | true =>
            simp only [↓reduceIte] at hv hr
            rw [Value.read_of_leaf (fun _ => by simp [Value.visibleChildAt]) hv hr]
            simp [DyingNodeOK]
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at hv hr
            rcases Value.read_ite_fakeMutLoan_leaf (fun _ => by simp [Value.visibleChildAt]) hv hr
              with rfl | rfl
            · simp [DyingNodeOK]
            · exact hn rfl (LftDead.not_mem_live hd)
      refine h₁.write hw_b hc fun hpos hvisb S r hv hr => ?_
      rw [hw_l.curFrame_length] at hpos
      have hn := (h _ _ hpos (hw_l.visiblePath_back_disjoint hdisj hvisb) hb)
        (LftDead.not_mem_live hd)
      cases res_b with
      | true =>
          simp only [↓reduceIte] at hv hr
          rw [Value.read_of_leaf (fun _ => by simp [Value.visibleChildAt]) hv hr]
          simp [DyingNodeOK]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hv hr
          refine DyingNodeOK.mutBorrow_read hn.2 ?_ hv hr
          rw [subtypedValSequence.toBC_latest hseq]
          exact hn.1
  | @resBorrowCyclic π_l Pi_b res_l res_b vis vis' ℓ Α_c α₀ α_b β₀ β'_l α_l β_b β_l τ_p_l τ_f_l
      τ_p_b τ_f_b_0 τ_f_b τ_s_l τ_s_b v_c v'_c v_b v'_b v_l v'_l v''_l
      hl hb hd he_base he_b hw_c hβ hvis he_l he_future he_vis hw =>
      subst he_base he_b hβ hvis he_l he_future he_vis
      refine h.write hw hc fun hpos hvisl S r hv hr => ?_
      have hn := h _ _ hpos hvisl hl
      cases res_l with
      | true =>
          simp only [↓reduceIte] at hv hr
          rw [Value.read_of_leaf (fun _ => by simp [Value.visibleChildAt]) hv hr]
          simp [DyingNodeOK]
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hv hr
          rcases Value.read_ite_fakeMutLoan_leaf (fun _ => by simp [Value.visibleChildAt]) hv hr
            with rfl | rfl
          · simp [DyingNodeOK]
          · exact hn rfl (LftDead.not_mem_live hd)
  | cyclicResBorrow hl hb hdisj hsrc houter hseq hw_l hw_b =>
      have h₁ := h.write_leaf hw_l hl hc id (fun _ => by simp [Value.visibleChildAt])
      refine h₁.write hw_b hc fun hpos hvisb S r hv hr => ?_
      rw [hw_l.curFrame_length] at hpos
      have hn := h _ _ hpos (hw_l.visiblePath_back_disjoint hdisj hvisb) hb
      refine DyingNodeOK.mutBorrow_read hn.2 ?_ hv hr
      rw [subtypedValSequence.toBC_latest hseq]
      exact hn.1
  | cyclicResBorrowMutReturn hl hb hd hw_c hs_c hsrc houter hs_f hβ he_vis hw =>
      subst he_vis
      refine h.write_covLive hw fun hpos hvis => ?_
      have hn := h _ _ hpos hvis hl
      refine CovLive.ite_fakeMutLoan ?_
      rw [subtypedValSequence.toBC_latest hs_f]
      exact hn (LftDead.not_mem_live hd)
  | cyclicResBorrowKeep hr hd hl hw =>
      refine h.write_leaf hw hr hc (fun hn => ?_) (fun e => by simp [Value.visibleChildAt])
      exact ⟨hn.1, DyingNodeOK.view_none rfl hd hn.2⟩
  | activatedResBorrow hr hα hβ hw =>
      exact h.write_leaf hw hr hc (fun _ => by simp [DyingNodeOK])
        (fun e => by simp [Value.visibleChildAt])
  | @resLoanKeep π res vis ℓ α₀ β₀ α β τ_p τ_f τs v_c hr hd hl hw =>
      refine h.write_node hw hr hc id fun e => ?_
      cases res with
      | true =>
          cases e with
          | field | deref | loan | cycle | var | bot | ifThenElse => rfl
      | false =>
          cases e with
          | field | deref | loan | cycle | var | bot | ifThenElse => rfl
  | activatedResLoan hr hα hβ hw =>
      exact h.write_leaf hw hr hc (fun _ => by simp [DyingNodeOK])
        (fun e => by simp [Value.visibleChildAt])
  | enlargeCyclicSets he =>
      refine EnlargeCyclicSets.preserve (fun hd hP => ?_) he h
      cases hd with
      | mutable hb hl _ _ hw₁ hw₂ =>
          refine (hP.write_leaf hw₁ hb hc (fun _ => by simp [DyingNodeOK])
            (fun _ => Value.visibleChildAt_cyclicMutBorrow)).write_leaf' hw₂
            hc (fun hpos hvis => ?_) (fun _ => by simp [Value.visibleChildAt])
          rw [hw₁.curFrame_length] at hpos
          have hn := hP _ _ hpos
            (hw₁.visiblePath_back_leaf (fun _ => Value.visibleChildAt_cyclicMutBorrow) hvis) hl
          exact hn
      | reserved hl hb _ _ hw₁ hw₂ =>
          refine (hP.write_leaf hw₁ hl hc id (fun _ => Value.visibleChildAt_cyclicResLoan)).write_leaf'
            hw₂ hc (fun hpos hvis => ?_) (fun _ => by simp [Value.visibleChildAt])
          rw [hw₁.curFrame_length] at hpos
          have hn := hP _ _ hpos
            (hw₁.visiblePath_back_leaf (fun _ => Value.visibleChildAt_cyclicResLoan) hvis) hb
          exact hn

/-- **An ending run keeps the node invariant.** -/
theorem ReorgEnd.nodesOK {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {H : List Lifetime}
    {Pr : Finset Lifetime} {Ω Ω' : Env} (hsteps : ReorgEnd D Δ Γ Ω Ω')
    (h : Env.NodesOK (DyingNodeOK D Γ.live H Pr) Ω) : Env.NodesOK (DyingNodeOK D Γ.live H Pr) Ω' := by
  induction hsteps with
  | refl => exact h
  | tail _ hlast ih => exact hlast.nodesOK ih

/-- A node of the dropped value whose image is a mutable borrow is a mutable borrow with the same
    initial lifetime and current view. -/
theorem Value.dropDeadHidden_eq_mutBorrow_node {u : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {c : Value}
    (h : u.dropDeadHidden = .mutBorrow ℓ α₀ α τ_p_0 τ_p c)
    (hx : ∀ ℓ w, u ≠ .shrLoan false ℓ none w) :
    ∃ c', u = .mutBorrow ℓ α₀ α τ_p_0 τ_p c' := by
  cases u with
  | mutBorrow ℓ' α₀' α' σ_p_0 σ_p c' =>
      simp only [Value.dropDeadHidden, Value.mutBorrow.injEq] at h
      obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := h
      exact ⟨c', rfl⟩
  | shrLoan vis ℓ' a w =>
      cases vis with
      | true => simp [Value.dropDeadHidden] at h
      | false =>
          cases a with
          | none => exact absurd rfl (hx ℓ' w)
          | some a => simp [Value.dropDeadHidden] at h
  | bot inner τ =>
      cases inner with
      | none => simp [Value.dropDeadHidden] at h
      | some w => simp [Value.dropDeadHidden] at h
  | lit | var | tuple | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow | deadShrBorrow | resLoan
  | resBorrow | activatedResLoan | activatedResBorrow | cyclicResLoan | cyclicResBorrow | box
  | adt | variants | fnPtr | ifThenElse =>
      simp [Value.dropDeadHidden] at h

/-- **At the exit of the phase**: a mutable borrow at a visible path of a named binding of the
    current frame, after the closing End and the drop of the hidden shared loans at `∅`, satisfies
    the borrow clause of the invariant held before the closing End (the End keeps the initial
    lifetime and the current view of a mutable borrow, and visibility). -/
theorem Env.NodesOK.exit_mutBorrow {D : BC.DeclCtx} {K : BC.LftCtx} {L : Finset Lifetime}
    {H : List Lifetime} {Pr : Finset Lifetime} {Ω_f Ω' : Env}
    (h : Env.NodesOK (DyingNodeOK D L H Pr) Ω_f) (hend : Env.EndLifetimes D K Ω_f Ω')
    {pos : Nat} {x : String} {root : Value} {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hget : Ω'.dropDeadHidden.curFrame.bindings[pos]? = some (.named x, root))
    (hva : root.VisibleAlong P) (hrr : Read root P (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) :
    α₀ ∈ H → α₀ ∈ Pr ∨ ∃ a, α = some a ∧ a ∈ L := by
  obtain ⟨hlt, -⟩ := List.getElem?_eq_some_iff.mp hget
  have hb : Ω'.dropDeadHidden.bindings[pos]? = some (.named x, root) := by
    rw [Env.bindings_eq_curFrame_append, List.getElem?_append_left hlt]
    exact hget
  rw [Env.bindings_dropDeadHidden, List.getElem?_map] at hb
  obtain ⟨⟨b, r⟩, hbr, he⟩ := Option.map_eq_some_iff.mp hb
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨Q', u', hr', hcorr, hu⟩ := Read.dropDeadHidden_corr P hrr
  have hvis' : r.VisibleAlong Q' := hcorr.visibleAlong_iff.mpr hva
  obtain ⟨c', rfl⟩ : ∃ c', u' = .mutBorrow ℓ α₀ α τ_p_0 τ_p c' := by
    rcases hu with hu | ⟨hu, hx⟩
    · exact ⟨v_c, hu.symm⟩
    · exact Value.dropDeadHidden_eq_mutBorrow_node hu.symm hx
  obtain ⟨hlenB, hpt⟩ := List.forall₂_iff_get.mp hend.2.1
  have hpos' : pos < Ω'.bindings.length := (List.getElem?_eq_some_iff.mp hbr).1
  have hpos₀ : pos < Ω_f.bindings.length := hlenB ▸ hpos'
  obtain ⟨hbind, hE⟩ := hpt pos hpos₀ hpos'
  simp only [List.get_eq_getElem] at hbind hE
  have hgr : Ω'.bindings[pos] = (.named x, r) := by
    rw [List.getElem?_eq_getElem hpos'] at hbr
    exact Option.some.inj hbr
  rw [hgr] at hbind hE
  obtain ⟨r₁, hr₁, hE₁⟩ := Value.EndLifetimes.read_right hE hr'
  obtain ⟨σ_p_0, σ_p, c₁, rfl⟩ : ∃ σ_p_0 σ_p c₁, r₁ = .mutBorrow ℓ α₀ α σ_p_0 σ_p c₁ := by
    cases hE₁ with
    | mutBorrow hv hv' _ _ _ =>
        subst hv
        cases hv'
        exact ⟨_, _, _, rfl⟩
    | lit _ hv' | var _ hv' _ | mutLoan _ hv' | cyclicMutLoan _ hv' | fakeMutLoan _ hv' _
    | shrLoan _ hv' _ | shrBorrow _ hv' | deadShrBorrowNone _ hv' | deadShrBorrowSome _ hv'
    | resBorrow _ hv'
    | activatedResBorrow _ hv' | cyclicResBorrow _ hv' | resLoan _ hv'
    | activatedResLoan _ hv' | cyclicResLoan _ hv' | box _ hv' _ | botNone _ hv'
    | botSome _ hv' | tuple _ hv' | deadMutBorrowNone _ hv' | deadMutBorrowSome _ hv'
    | cyclicMutBorrow _ hv'
    | pinnedMutBorrow _ hv' | virtualMutLoan _ hv' | adt _ hv' | cons _ hv' | variants _ hv'
    | fnPtr _ hv' | ifThenElse _ hv' =>
        cases hv'
  have hlenC : pos < Ω_f.curFrame.bindings.length := by
    rw [Env.curFrame_bindings_length_of_frames hend.1, ← Env.curFrame_bindings_length_of_frames
      (Env.frames_dropDeadHidden Ω')]
    exact hlt
  have hgf : Ω_f.bindings[pos]? = some (.named x, Ω_f.bindings[pos].2) := by
    rw [List.getElem?_eq_getElem hpos₀]
    exact congrArg some (Prod.ext hbind rfl)
  have hn := h ⟨pos, Q'⟩ _ hlenC
    ⟨x, _, hgf, (Value.EndLifetimes.visibleAlong_iff hE).mpr hvis'⟩
    (.base (by simp [Env.lookup, hgf]) hr₁)
  exact hn

/-- **Closed cycles hide the cyclic mutable loans and the cyclic reserved borrows**: such a node
    lies below its partner, whose child is not visible. -/
theorem Env.ClosedCycles.not_visible_cyclic {Ω : Env} (hc : Ω.ClosedCycles) {π : Path}
    (hvis : Ω.VisiblePath π) {r : Value} (hr : EnvRead Ω π r) :
    (∀ vis ℓ Α_c α τ_f τs, r ≠ .cyclicMutLoan vis ℓ Α_c α τ_f τs) ∧
    (∀ ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs, r ≠ .cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs) := by
  have key : ∀ {π₀ : Path} {n : Value} {e : PathElem}, EnvRead Ω π₀ n →
      n.visibleChildAt e = none → Path.IsPrefix (π₀ ++ [e]) π → False := by
    intro π₀ n e hn hnone hp
    obtain ⟨hpos, S, hS⟩ := hp
    obtain ⟨x, root, hb, hal⟩ := hvis
    cases hn with
    | base hl hrd =>
        have hl' : Ω.lookup π₀.pos = some root := by
          simp only [Path.append_pos] at hpos
          rw [hpos]
          simp [Env.lookup, hb]
        obtain rfl := Option.some.inj (hl.symm.trans hl')
        simp only [Path.append_projs, List.append_assoc, List.singleton_append] at hS
        rw [← hS] at hal
        have hv := Value.visibleAlong_append_read hal hrd
        obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hv
        rw [hnone] at hc
        cases hc
  refine ⟨fun vis ℓ Α_c α τ_f τs he => ?_, fun ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs he => ?_⟩
  · subst he
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hb, hp⟩ := hc.1 hr
    exact key hb Value.visibleChildAt_cyclicMutBorrow hp
  · subst he
    obtain ⟨π_l, vis, β, τ_f, τs', v_c, hl, hp⟩ := hc.2 hr
    exact key hl Value.visibleChildAt_cyclicResLoan hp

/-- Proof-only: the loan and reserved clauses of `DyingNodeOK`. -/
def DyingLoanOK (D : BC.DeclCtx) (L : Finset Lifetime) (H : List Lifetime) (Pr : Finset Lifetime) :
    Value → Prop
  | .mutLoan _ _ α₀ _ τ_f τs => α₀ ∉ L → CovLive D L (latestFuture τ_f τs)
  | .virtualMutLoan α₀ _ _ τ_f τs => α₀ ∉ L → CovLive D L (latestFuture τ_f τs)
  | .resBorrow _ _ α₀ _ τ_p τs β₀ β _ _ => α₀ ∉ L →
      CovLive D L (latestFuture τ_p τs) ∧ (β₀ ∈ H → β₀ ∈ Pr ∨ ∃ b, β = some b ∧ b ∈ L)
  | .resLoan res _ α₀ _ _ _ _ β₀ _ τ_f τs =>
      res = false → α₀ ∉ L → β₀ ∉ L → CovLive D L (latestFuture τ_f τs)
  | .cyclicResLoan _ _ _ β₀ _ τ_f τs _ => β₀ ∉ L → CovLive D L (latestFuture τ_f τs)
  | _ => True

/-- Proof-only (`hdying`, `reports/bc3-inv-g19.md` §3.2): at the entry `Ω` of the lifetime-ending
    phase in `K = kill(Γ, Α)`, every loan or reserved node at a visible path of a named binding of
    the current frame whose initial lifetime dies in `Ξ = K ∪ {hidden(Ω)}` gives back a value whose
    visible borrows have live current views (`DyingLoanOK`). Needed only when a named binding is
    not endable: at the fresh-lifetime End of Eval-CallPtr-Body-Return. -/
def Env.DyingLoansIfHard (D : BC.DeclCtx) (Δ : TyVarCtx) (K : BC.LftCtx) (Ω : Env) : Prop :=
  (∃ (x : String) (v : Value), (BC.Binder.named x, v) ∈ Ω.curFrame.bindings ∧
    ¬ v.Endable D Δ K) →
  Env.NodesOK (DyingLoanOK D (Env.hctx K Ω).live Ω.hidden (Env.prot K Ω)) Ω

/-- At a regular End every named root is endable, so `Env.DyingLoansIfHard` is vacuous. -/
theorem Endable.dyingLoansIfHard {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx} {Ω : Env}
    (h : Endable D Δ K Ω) : Env.DyingLoansIfHard D Δ K Ω :=
  fun ⟨_, _, hm, hne⟩ => absurd (h hm) hne

/-- **The node invariant at the entry**: R1′ for the mutable borrows, `closed_cycles` for the
    cyclic mutable loans and cyclic reserved borrows, `DyingLoanOK` for the others. -/
theorem Env.NodesOK.entry {D : BC.DeclCtx} {K : BC.LftCtx} {Ω : Env} (hR1' : Env.VisibleHiddenProt K Ω)
    (hcc : Ω.ClosedCycles)
    (hdying : Env.NodesOK (DyingLoanOK D (Env.hctx K Ω).live Ω.hidden (Env.prot K Ω)) Ω) :
    Env.NodesOK (DyingNodeOK D (Env.hctx K Ω).live Ω.hidden (Env.prot K Ω)) Ω := by
  intro π r hpos hvis hr
  have hd := hdying π r hpos hvis hr
  obtain ⟨hcml, hcrb⟩ := hcc.not_visible_cyclic hvis hr
  cases r with
  | mutBorrow ℓ α₀ α τ_p_0 τ_p w =>
      intro hh
      obtain ⟨x, root, hb, hal⟩ := hvis
      have hmem : (BC.Binder.named x, root) ∈ Ω.curFrame.bindings := by
        have hb' := hb
        rw [Env.bindings_eq_curFrame_append, List.getElem?_append_left hpos] at hb'
        exact List.mem_of_getElem? hb'
      cases hr with
      | base hl hrd =>
          have hl' : Ω.lookup π.pos = some root := by simp [Env.lookup, hb]
          obtain rfl := Option.some.inj (hl.symm.trans hl')
          exact .inl (hR1' x _ π.projs ℓ α₀ α τ_p_0 τ_p w hmem hal hrd hh)
  | cyclicMutLoan vis ℓ Α_c α τ_f τs => exact absurd rfl (hcml vis ℓ Α_c α τ_f τs)
  | cyclicResBorrow ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs =>
      exact absurd rfl (hcrb ℓ Α_c β₀ β_b τ_b_0 τ_b τ_p τs)
  | mutLoan | virtualMutLoan | resBorrow | resLoan | cyclicResLoan => exact hd
  | lit | var | tuple | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | fakeMutLoan
  | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow | activatedResLoan | box | adt
  | variants | bot | fnPtr | ifThenElse =>
      simp [DyingNodeOK]

/-- **V9, every case**: after the lifetime-ending phase entered with the node invariant
    (`Env.NodesOK.entry`), a dead mutable borrow at a visible path of a named binding of the
    current frame of the exit, with a hidden initial lifetime, has it protected at the exit. -/
theorem Env.NodesOK.dead_prot_exit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Alpha : Finset Lifetime} {Ω Ω_f Ω' : Env}
    (h0 : Env.NodesOK (DyingNodeOK D (Env.hctx (Γ.kill Alpha) Ω).live Ω.hidden
      (Env.prot (Γ.kill Alpha) Ω)) Ω)
    (hsteps : ReorgEnd.Checked D Δ (Env.hctx (Γ.kill Alpha) Ω)
      (Ω.endHardShrBorrows (Env.hctx (Γ.kill Alpha) Ω)) Ω_f)
    (hmeta : Env.EndLifetimes D (Γ.kill Alpha) Ω_f Ω')
    {pos : Nat} {x : String} {root : Value} {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hget : Ω'.dropDeadHidden.curFrame.bindings[pos]? = some (.named x, root))
    (hva : root.VisibleAlong P) (hrr : Read root P (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hα₀ : α₀ ∈ Ω'.dropDeadHidden.hidden) :
    α₀ ∈ Env.prot (Γ.endLifetimes Alpha) Ω'.dropDeadHidden := by
  have hdeadΞ : ∀ α, ¬ BC.LftLive (Env.hctx (Γ.kill Alpha) Ω) α →
      BC.LftDead (Env.hctx (Γ.kill Alpha) Ω) (some α) :=
    fun _ hα => BC.LftDead.dead rfl hα
  have hrun : ReorgEnd D Δ (Env.hctx (Γ.kill Alpha) Ω) Ω Ω_f :=
    (Env.endHardShrBorrows_reorg hdeadΞ Ω).trans hsteps.toReorgEnd
  have hf := hrun.nodesOK h0
  have hh : α₀ ∈ Ω.hidden := by
    rw [Env.hidden_dropDeadHidden, hmeta.mem_hidden, hrun.hidden_iff] at hα₀
    exact hα₀
  rcases hf.exit_mutBorrow hmeta hget hva hrr hh with hp | ⟨a, ha, -⟩
  · exact Env.prot_endExit (Env.endHardShrBorrows_shr hdeadΞ Ω) hsteps hmeta hp
  · cases ha

/-- The node facts give the loan facts. -/
theorem DyingLoanOK.of_dyingNodeOK {D : BC.DeclCtx} {L : Finset Lifetime} {H : List Lifetime}
    {Pr : Finset Lifetime} {r : Value} (h : DyingNodeOK D L H Pr r) : DyingLoanOK D L H Pr r := by
  cases r with
  | mutLoan | virtualMutLoan | resBorrow | resLoan | cyclicResLoan => exact h
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow
  | activatedResLoan | cyclicResBorrow | box | adt | variants | bot | fnPtr | ifThenElse =>
      simp [DyingLoanOK]

/-- The loan facts hold at a node whose own initial lifetimes are live. -/
theorem DyingLoanOK.of_ownInitLfts {D : BC.DeclCtx} {L : Finset Lifetime} {H : List Lifetime}
    {Pr : Finset Lifetime} {r : Value} (h : ∀ a ∈ r.ownInitLfts, a ∈ L) :
    DyingLoanOK D L H Pr r := by
  cases r with
  | mutLoan vis ℓ α₀ α τ_f τs =>
      exact fun hn => absurd (h α₀ (by simp [Value.ownInitLfts])) hn
  | virtualMutLoan α₀ α v τ_f τs =>
      exact fun hn => absurd (h α₀ (by simp [Value.ownInitLfts])) hn
  | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      exact fun hn => absurd (h α₀ (by simp [Value.ownInitLfts])) hn
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      exact fun _ hn => absurd (h α₀ (by simp [Value.ownInitLfts])) hn
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      exact fun hn => absurd (h β₀ (by simp [Value.ownInitLfts])) hn
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow
  | activatedResLoan | cyclicResBorrow | box | adt | variants | bot | fnPtr | ifThenElse =>
      simp [DyingLoanOK]

/-! ### The reservation lifetimes of the give-backs (round m207B, plan 7c′ step F)

The twin of `CovLive` / `DyingLoanOK` for the reservation lifetimes at covariant positions
(`BC.Ty.CovRes_m204I`, fact N2 of `reports/bc3-wI-m201.md`): a dying loan gives back a value whose
BC view has no reserved-loan type of a reservation lifetime outside the live lifetimes at a
covariant position, so the give-back writes no visible activated reserved loan; a visible reserved
loan with a reserved content whose initial lifetime dies has a live reservation view, so the End
does not activate it into a new anchor. The current frame's anchor form along the End run (step F)
reads it. -/

/-- (Round m205B, moved here from `Call/FnptrCovRes.lean` in round m207B.) Twin of `Value.covView_visibleChildAt`. -/
theorem Value.covRes_visibleChildAt_m204I {D : BC.DeclCtx} (ν : SymbolicId → SymbolicId)
    {v c : Value} {e : PathElem} (h : v.visibleChildAt e = some c) {g : Option Lifetime}
    (hc : BC.Ty.CovRes_m204I D (c.toBC.substSymbolicIds ν) g) :
    BC.Ty.CovRes_m204I D (v.toBC.substSymbolicIds ν) g := by
  rw [BC.Ty.CovRes_m204I.iff]
  cases v with
  | tuple vs =>
      cases e with
      | field i =>
          simp only [Value.visibleChildAt] at h
          simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covResChild_m204I, List.map_map]
          exact ⟨_, List.mem_map_of_mem (List.mem_of_getElem? h), hc⟩
      | _ => simp [Value.visibleChildAt] at h
  | mutBorrow =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covResChild_m204I]
          exact hc
      | _ => simp [Value.visibleChildAt] at h
  | fakeMutLoan =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covResChild_m204I]
          exact hc
      | _ => simp [Value.visibleChildAt] at h
  | shrLoan vis =>
      cases e with
      | loan =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          cases vis with
          | false =>
              rw [← BC.Ty.CovRes_m204I.iff]
              simpa only [Value.toBC] using hc
          | true =>
              simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covResChild_m204I]
              exact hc
      | _ => simp [Value.visibleChildAt] at h
  | resLoan res =>
      cases res with
      | true =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at h
              subst h
              simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covResChild_m204I]
              exact .inr hc
          | _ => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | box =>
      cases e with
      | deref =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covResChild_m204I]
          exact hc
      | _ => simp [Value.visibleChildAt] at h
  | adt T n cons =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              simp only [Value.visibleChildAt] at h
              simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covResChild_m204I, List.map_map]
              exact ⟨_, List.mem_map_of_mem (List.mem_of_getElem? h), hc⟩
          | _ => simp [Value.visibleChildAt] at h
      | false => simp [Value.visibleChildAt] at h
  | variants T n τs vs V =>
      cases e with
      | field i =>
          by_cases hn : n < V.length
          · simp only [Value.visibleChildAt, hn, ↓reduceIte] at h
            simp only [Value.toBC, BC.Ty.substSymbolicIds_variants, BC.Ty.covResChild_m204I]
            exact ⟨_, List.mem_map_of_mem (List.mem_set hn _),
              _, List.mem_map_of_mem (List.mem_map_of_mem (List.mem_of_getElem? h)), hc⟩
          · simp [Value.visibleChildAt, hn] at h
      | _ => simp [Value.visibleChildAt] at h
  | ifThenElse s b =>
      cases e with
      | ifThenElse =>
          simp only [Value.visibleChildAt, Option.some.injEq] at h
          subst h
          cases b with
          | false =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.substSymbolicIds,
                BC.Ty.covResChild_m204I]
              exact .inr hc
          | true =>
              simp only [Value.toBC, ↓reduceIte, BC.Ty.substSymbolicIds, BC.Ty.covResChild_m204I]
              exact .inl hc
      | _ => simp [Value.visibleChildAt] at h
  | _ => simp [Value.visibleChildAt] at h

/-- A reservation lifetime at a covariant position of the BC view of a value read at a visible
    path is one of the BC view of the whole value. -/
theorem Read.covRes_toBC_m204I {D : BC.DeclCtx} (ν : SymbolicId → SymbolicId) {v r : Value}
    {S : PathElems} (hvis : v.VisibleAlong S) (hr : Read v S r) {g : Option Lifetime}
    (hg : BC.Ty.CovRes_m204I D (r.toBC.substSymbolicIds ν) g) :
    BC.Ty.CovRes_m204I D (v.toBC.substSymbolicIds ν) g := by
  induction S generalizing v with
  | nil =>
      have he := Read.det hr (.base rfl rfl)
      subst he
      exact hg
  | cons e S ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      obtain ⟨c', hc', hv'⟩ := Value.visibleAlong_cons.mp hvis
      obtain rfl : c' = c :=
        Option.some.inj ((Value.childAt_of_visibleChildAt hc').symm.trans hc)
      exact Value.covRes_visibleChildAt_m204I ν hc' (ih hv' hcr)

theorem Value.covRes_activatedResLoan_m204I {D : BC.DeclCtx} (ν : SymbolicId → SymbolicId)
    {a β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {c : Value} :
    BC.Ty.CovRes_m204I D ((Value.activatedResLoan a τ_p τ_c β τ_f c).toBC.substSymbolicIds ν) a := by
  rw [BC.Ty.CovRes_m204I.iff]
  simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covResChild_m204I,
    BC.LftVar.monadLift_eq_ofOpt]
  exact .inl trivial

theorem Value.covRes_resLoan_m204I {D : BC.DeclCtx} (ν : SymbolicId → SymbolicId)
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {τs : List BC.Ty}
    {v_c : Value} {vis : Bool} :
    BC.Ty.CovRes_m204I D
      ((Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs).toBC.substSymbolicIds ν) α := by
  rw [BC.Ty.CovRes_m204I.iff]
  simp only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covResChild_m204I,
    BC.LftVar.monadLift_eq_ofOpt]
  exact .inl trivial

/-- Proof-only (round m207B): under some symbol map `ν`, every reservation lifetime at a covariant
    position of `τ` (`BC.Ty.CovRes_m204I`) is a lifetime of `L` (twin of `CovLive`). -/
def CovResLive_m207B (D : BC.DeclCtx) (L : Finset Lifetime) (τ : BC.Ty) : Prop :=
  ∃ ν : SymbolicId → SymbolicId,
    ∀ g, BC.Ty.CovRes_m204I D (τ.substSymbolicIds ν) g → ∃ a, g = some a ∧ a ∈ L

/-- `CovResLive_m207B` descends to a part of the type. -/
theorem CovResLive_m207B.of_sub {D : BC.DeclCtx} {L : Finset Lifetime} {τ τ' : BC.Ty}
    (h : CovResLive_m207B D L τ)
    (hsub : ∀ ν g, BC.Ty.CovRes_m204I D (τ'.substSymbolicIds ν) g →
      BC.Ty.CovRes_m204I D (τ.substSymbolicIds ν) g) : CovResLive_m207B D L τ' := by
  obtain ⟨ν, hν⟩ := h
  exact ⟨ν, fun g hg => hν g (hsub ν g hg)⟩

/-- Proof-only (round m207B): the facts on a loan-like node at a visible path of a named binding
    of the current frame that the current frame's anchor form needs along the lifetime-ending
    phase (`L`: the live lifetimes of the phase context): a dying loan gives back a value whose BC
    view is `CovResLive_m207B L`; a reserved loan with a reserved content whose initial lifetime
    dies has a live reservation view. -/
def DyingLoanRes_m207B (D : BC.DeclCtx) (L : Finset Lifetime) : Value → Prop
  | .mutLoan _ _ α₀ _ τ_f τs => α₀ ∉ L → CovResLive_m207B D L (latestFuture τ_f τs)
  | .virtualMutLoan α₀ _ _ τ_f τs => α₀ ∉ L → CovResLive_m207B D L (latestFuture τ_f τs)
  | .resBorrow _ _ α₀ _ τ_p τs _ _ _ _ => α₀ ∉ L → CovResLive_m207B D L (latestFuture τ_p τs)
  | .resLoan res _ α₀ α _ _ _ β₀ _ τ_f τs =>
      (res = true → α₀ ∉ L → ∃ a, α = some a ∧ a ∈ L) ∧
      (res = false → α₀ ∉ L → β₀ ∉ L → CovResLive_m207B D L (latestFuture τ_f τs))
  | .cyclicResLoan _ _ _ β₀ _ τ_f τs _ => β₀ ∉ L → CovResLive_m207B D L (latestFuture τ_f τs)
  | _ => True

/-- The BC view of a node, `CovResLive_m207B`, gives its facts (twin of `DyingNodeOK.of_covLive`). -/
theorem DyingLoanRes_m207B.of_covRes {D : BC.DeclCtx} {L : Finset Lifetime} {w : Value}
    (h : CovResLive_m207B D L w.toBC) : DyingLoanRes_m207B D L w := by
  have hc : ∀ {α : Option BC.LftVar} {τ : BC.Ty}, CovResLive_m207B D L (.mutLoan α τ) →
      CovResLive_m207B D L τ := fun h' => h'.of_sub fun _ _ hg => by
    rw [BC.Ty.CovRes_m204I.iff]
    simpa only [BC.Ty.substSymbolicIds, BC.Ty.covResChild_m204I] using hg
  cases w with
  | mutLoan vis ℓ α₀ α τ_f τs =>
      intro _
      cases vis with
      | true =>
          simp only [Value.toBC] at h
          exact hc h
      | false => simpa only [Value.toBC] using h
  | virtualMutLoan α₀ α v τ_f τs =>
      simp only [Value.toBC] at h
      exact fun _ => hc h
  | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      intro _
      refine h.of_sub fun _ _ hg => ?_
      rw [BC.Ty.CovRes_m204I.iff]
      cases res with
      | true =>
          simpa only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covResChild_m204I] using hg
      | false =>
          simpa only [Value.toBC, BC.Ty.substSymbolicIds, BC.Ty.covResChild_m204I] using hg
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      refine ⟨fun hres _ => ?_, fun hres _ _ => ?_⟩
      · subst hres
        obtain ⟨ν, hν⟩ := h
        exact hν α (Value.covRes_resLoan_m204I ν)
      · subst hres
        cases vis with
        | true =>
            simp only [Value.toBC] at h
            exact hc h
        | false => simpa only [Value.toBC] using h
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      intro _
      cases vis with
      | true =>
          simp only [Value.toBC] at h
          exact hc h
      | false => simpa only [Value.toBC] using h
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow
  | activatedResLoan | cyclicResBorrow | box | adt | variants | bot | fnPtr | ifThenElse =>
      simp [DyingLoanRes_m207B]

/-- `CovResLive_m207B` of the BC view of a value gives the node facts at each of its visible
    nodes (twin of `DyingNodeOK.of_covLive_read`). -/
theorem DyingLoanRes_m207B.of_covRes_read {D : BC.DeclCtx} {L : Finset Lifetime} {S : PathElems}
    {w r : Value} (h : CovResLive_m207B D L w.toBC) (hv : w.VisibleAlong S) (hr : Read w S r) :
    DyingLoanRes_m207B D L r := by
  obtain ⟨ν, hν⟩ := h
  exact DyingLoanRes_m207B.of_covRes ⟨ν, fun g hg => hν g (Read.covRes_toBC_m204I ν hv hr hg)⟩

/-- The node facts hold at a node whose own initial lifetimes are live. -/
theorem DyingLoanRes_m207B.of_ownInitLfts {D : BC.DeclCtx} {L : Finset Lifetime} {r : Value}
    (h : ∀ a ∈ r.ownInitLfts, a ∈ L) : DyingLoanRes_m207B D L r := by
  cases r with
  | mutLoan vis ℓ α₀ α τ_f τs =>
      exact fun hn => absurd (h α₀ (by simp [Value.ownInitLfts])) hn
  | virtualMutLoan α₀ α v τ_f τs =>
      exact fun hn => absurd (h α₀ (by simp [Value.ownInitLfts])) hn
  | resBorrow res ℓ α₀ α τ_p τs β₀ β τ_f_0 τ_f =>
      exact fun hn => absurd (h α₀ (by simp [Value.ownInitLfts])) hn
  | resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs =>
      exact ⟨fun _ hn => absurd (h α₀ (by simp [Value.ownInitLfts])) hn,
        fun _ hn => absurd (h α₀ (by simp [Value.ownInitLfts])) hn⟩
  | cyclicResLoan vis ℓ Α_c β₀ β τ_f τs v_c =>
      exact fun hn => absurd (h β₀ (by simp [Value.ownInitLfts])) hn
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow
  | activatedResLoan | cyclicResBorrow | box | adt | variants | bot | fnPtr | ifThenElse =>
      simp [DyingLoanRes_m207B]

/-- **The per-root anchor form of the current frame under a non-endable root** (plan 7c′ step E,
    `reports/bc3-wI-m198.md` (CA), `reports/bc3-wI-m201.md` Checkpoint 5; round m205B; moved here
    from `OuterProt.lean` and extended in round m207B): when some named binding of the current
    frame is not endable in `K = kill(Γ, Α)`, (1) every named binding of the current frame
    satisfies the peeled per-root form of `outer_anchor` (`Value.AnchStoredP_m155I`) against the
    live lifetimes of `K` and what they protect, and (2) every node at a visible path of a named
    binding of the current frame has the give-back facts `DyingLoanRes_m207B` for the live
    lifetimes of the phase context (round m207B, plan 7c′ step F: what the End run needs to carry
    (1) for the current frame, from N2). The third `…IfHard` premise of the relaxed End of
    Eval-CallPtr-Body-Return (`Call.callPtr_curAnchIfHard_m205B`); vacuous at a regular End
    (`Endable.curAnchIfHard_m201I`). -/
def Env.CurAnchIfHard_m201I (D : BC.DeclCtx) (Δ : TyVarCtx) (K : BC.LftCtx) (Ω : Env) : Prop :=
  (∃ (x : String) (v : Value), (BC.Binder.named x, v) ∈ Ω.curFrame.bindings ∧
    ¬ v.Endable D Δ K) →
  (∀ (x : String) (root : Value), (BC.Binder.named x, root) ∈ Ω.curFrame.bindings →
    root.AnchStoredP_m155I (K.live ∪ Env.prot K Ω)) ∧
  Env.NodesOK (DyingLoanRes_m207B D (Env.hctx K Ω).live) Ω

/-- At a regular End every named root is endable, so `Env.CurAnchIfHard_m201I` is vacuous. -/
theorem Endable.curAnchIfHard_m201I {D : BC.DeclCtx} {Δ : TyVarCtx} {K : BC.LftCtx} {Ω : Env}
    (h : Endable D Δ K Ω) : Env.CurAnchIfHard_m201I D Δ K Ω :=
  fun ⟨_, _, hm, hne⟩ => absurd (h hm) hne

end BorrowCheck.LLBCA

end
