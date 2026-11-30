module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCascadeFks
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitCascade
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitPin
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlDeadRegion
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlDeadRegion
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WalkMeasure
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveArlCases
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlLoanPath
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WrapV
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WrapVArl372
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynKit372
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapDR
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveArlAdt
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedFormSteps
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedUncrossableXCore
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FormTransfer
public import BorrowCheck.BC.Proofs.BotPremises
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldDeadRight
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCrossKeepRec
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCrossKeepGen
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNormPinD115
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitOSV
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveCand
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveCandDR
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCrossTopWrap215
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.EndKitCarry
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldFieldDesc
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.MembersExitPass252
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DeadGoodPath256
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.TrackedFreeExit315
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterNFSynExit360
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterMbSynExit367B
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.RFormsPin315
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitSync335
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitNormEndable348
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.WrapViaMB362
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.DRWrap398

/-!
# P-NP's pins at the End exit, in every frame, with L7.2 on its real body

After Reorg-EndLifetimes and the post-phase wrap, policy P pins the dead mutable borrows with a
hidden, unprotected initial lifetime: those of the outer frames (`end_pins_outer`, invisible) and
those of the current frame (`end_pins_dead_pending`). L7.2 also needs the live ones. A live borrow
with a visible or protected view has its initial lifetime protected (`Env.prot_of_liveLe`,
`Env.prot_of_protLe`). What remains is a hidden, unprotected view, in any frame
(`Env.ExitLiveHiddenViewAll`; design v17 R16.1 (★), R17.1).

Design v17 Revision 17 replaces G-18's positional claim at the outer arrivals
(`OuterArrivalsOnRegion`, false: crate `G18L`, P3 Round 75) by one live pass over every frame. A
live, pinnable, unprotected borrow `M` with a hidden view is handled by a case analysis from
`sim_inv` alone (`LiveUnprotHandled`, R17.1): its bound chain meets a `⊥` region (A: LOWER the
nested header to `∅`, NORM, PIN), a dead or `∅` bound (B: the R16.5 cascade), or arises in the
kill-typed current of a borrow `E` above it (E). Case (E) is vacuous for a pinnable `M`
(`Env.exitLive_killTypedCurrent`, `reports/bc3-assess-r165.md`). A borrow below an activated
reserved node is NORMed through it, the header kept (`Env.ActNormStep`, R24.3). One step of the
pass is `Env.ExitLiveStep`; its existence is `Env.exitLiveStep`: the LOWER/NORM cascade
(`Env.exitLiveCascade`) then a PIN (`Env.exitLivePin`). The cascade keeps `sim_inv` with pins
pending given its fresh kill-steps (`Env.exitCascade_simInvariantPending`); the region walk that
produces it from a violator (`Env.exitLive_violator`), with those kill-steps, is the one piece not
yet mechanized (`Env.exitLiveWalkNorm`); at a revealable pin path the kill-steps at the normed
borrow itself are FKS v2's full form (`Env.fksAt_normed_revealable`).

`end_pins_exit_carry_of` runs the dead pins and the live steps until all are done, and closes `sim_inv`
with L7.2 on its real body (`Env.SimInvariantPending.toSimInvariant_exit`), the outer frames
through `Env.HiddenPinned2Pending.of_outerPending`.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### The kill-typed-current residue is vacuous (design v17 R16.5, G-2 (b))

`reports/bc3-assess-r165.md` §2 and `reports/bc3-assess-r165-crate.lean` (`residue_core`). The
chain steps of `Ω` have unique predecessors (`Nodup hidden`), and a lifetime hidden by an
unanchored fold has none. -/

/-- Ancestors of a node in a relation with unique predecessors are comparable. -/
private theorem rtg_comparable {α : Type} {R : α → α → Prop}
    (hu : ∀ a b c, R a c → R b c → a = b) {a b x : α} (ha : Relation.ReflTransGen R a x)
    (hb : Relation.ReflTransGen R b x) :
    Relation.ReflTransGen R a b ∨ Relation.ReflTransGen R b a := by
  induction ha generalizing b with
  | refl => exact .inr hb
  | @tail y z hay hyz ih =>
    rcases Relation.ReflTransGen.cases_tail hb with h | ⟨y', hby', hy'z⟩
    · subst h
      exact .inl (hay.tail hyz)
    · have := hu _ _ _ hy'z hyz
      subst this
      exact ih hby'

/-- A root `η` above `x`, and a common ancestor `c` of `x` and `y`, force `η` above `y`. -/
private theorem rtg_root_shared {α : Type} {R : α → α → Prop}
    (hu : ∀ a b c, R a c → R b c → a = b) {η c x y : α} (hroot : ∀ ζ, ¬ R ζ η)
    (hη : Relation.ReflTransGen R η x) (hcx : Relation.ReflTransGen R c x)
    (hcy : Relation.ReflTransGen R c y) : Relation.ReflTransGen R η y := by
  rcases rtg_comparable hu hη hcx with h | h
  · exact h.trans hcy
  · rcases Relation.ReflTransGen.cases_tail h with h' | ⟨z, -, hz⟩
    · subst h'
      exact hcy
    · exact absurd hz (hroot z)

/-- `Nodup hidden`: a hidden lifetime belongs to one fold entry. -/
private theorem Env.exitLive_fold_unique {Ω : Env} (hnd : Ω.hidden.Nodup)
    {f₁ f₂ : List Lifetime × Option Lifetime} {η : Lifetime} (h₁ : f₁ ∈ Ω.folds)
    (h₂ : f₂ ∈ Ω.folds) (hη₁ : η ∈ f₁.fst) (hη₂ : η ∈ f₂.fst) : f₁ = f₂ := by
  rw [Env.hidden_eq_folds, List.nodup_flatMap] at hnd
  by_contra hne
  have hd := @List.Pairwise.forall _
    (fun a b : List Lifetime × Option Lifetime => List.Disjoint a.fst b.fst) _
    ⟨fun _ _ h => List.Disjoint.symm h⟩ hnd.2 _ h₁ _ h₂ hne
  exact (List.disjoint_left.mp hd) hη₁ hη₂

/-- The chain steps of `Ω` have unique predecessors: the anchor of a hidden lifetime is its fold's. -/
private theorem Env.exitLive_chainStep_unique {Ω : Env} (hnd : Ω.hidden.Nodup) :
    ∀ a b c, Env.ChainStep Ω a c → Env.ChainStep Ω b c → a = b := by
  intro a b c h₁ h₂
  obtain ⟨ηs₁, hf₁, hη₁⟩ := Env.mem_anchors.mp h₁.1
  obtain ⟨ηs₂, hf₂, hη₂⟩ := Env.mem_anchors.mp h₂.1
  have := Env.exitLive_fold_unique hnd hf₁ hf₂ hη₁ hη₂
  simp only [Prod.mk.injEq, Option.some.injEq] at this
  exact this.2

/-- A lifetime hidden by an unanchored fold entry has no chain predecessor. -/
private theorem Env.exitLive_root_of_unanchored {Ω : Env} (hnd : Ω.hidden.Nodup)
    {ηs : List Lifetime} {η : Lifetime} (hf : (ηs, none) ∈ Ω.folds) (hη : η ∈ ηs) :
    ∀ ζ, ¬ Env.ChainStep Ω ζ η := by
  intro ζ hs
  obtain ⟨ηs', hf', hη'⟩ := Env.mem_anchors.mp hs.1
  have := Env.exitLive_fold_unique hnd hf hf' hη hη'
  simp at this

/-- `η ∈ {x} ∪ chain_Ω(x)` is `η` reaching `x` by chain steps. -/
private theorem Env.exitLive_mem_D_iff {Ω : Env} {η x : Lifetime} :
    (η = x ∨ η ∈ Ω.chain x) ↔ Relation.ReflTransGen (Env.ChainStep Ω) η x := by
  rw [Env.mem_chain, Relation.reflTransGen_iff_eq_or_transGen, eq_comm]

/-- `Value.PinBlocks` splits into the lifetime-independent blockers and a fold whose own hidden
    list meets the set. -/
private theorem Value.exitLive_pinBlocks_iff (H : Lifetime → Prop) (v : Value) :
    v.PinBlocks H ↔ v.PinBlocks (fun _ => False) ∨ ∃ η ∈ v.ownHidden, H η := by
  cases v with
  | bot | pinnedMutBorrow | cyclicMutBorrow | cyclicResLoan | virtualMutLoan =>
      simp [Value.PinBlocks]
  | resLoan res =>
      cases res with
      | false => simp [Value.PinBlocks]
      | true => simp [Value.PinBlocks]
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | fakeMutLoan
  | shrLoan | shrBorrow | deadShrBorrow | resBorrow | activatedResBorrow | cyclicResBorrow
  | activatedResLoan | box | adt | fnPtr | ifThenElse => simp [Value.PinBlocks]

/-- A node that does not block pinning is no forgettability source. -/
private theorem Value.forgetSourceAt_eq_none_of_not_pinBlocks {H : Lifetime → Prop} {v : Value}
    (h : ¬ v.PinBlocks H) (e : PathElem) : v.forgetSourceAt e = none := by
  unfold Value.forgetSourceAt
  split
  · simp [Value.PinBlocks] at h
  · simp [Value.PinBlocks] at h
  · simp [Value.PinBlocks] at h
  · simp [Value.PinBlocks] at h
  · simp [Value.PinBlocks] at h
  · simp [Value.PinBlocks] at h
  · rfl

/-- A path pinnable below a prefix crosses no forgettability source along that prefix. -/
theorem Value.PinnableAlong.forgetFreeAlong {H : Lifetime → Prop} {e : PathElem}
    {Q : PathElems} : ∀ {v : Value} {P : PathElems}, v.PinnableAlong H (P ++ e :: Q) →
      v.ForgetFreeAlong P
  | _, [], _ => trivial
  | v, e' :: P, h => by
      refine ⟨Value.forgetSourceAt_eq_none_of_not_pinBlocks
        (h [] e' (P ++ e :: Q) v rfl (.base rfl rfl)) e', fun c hc => ?_⟩
      refine Value.PinnableAlong.forgetFreeAlong (H := H) (e := e) (Q := Q) (v := c) (P := P) ?_
      intro P₁ e₁ P₂ w hP hr
      exact h (e' :: P₁) e₁ P₂ w (by simp [hP]) (Read.cons_iff.mpr ⟨c, hc, hr⟩)

/-- **The R16.5 residue, chain form** (`reports/bc3-assess-r165.md` §2, `residue_core`): in a
    binding, a path `P_E ++ S` pinnable for `α₀` and its chain has its prefix `P_E` pinnable for
    any `α₀E` whose `{α₀E} ∪ chain(α₀E)` shares a lifetime `c` with `{α₀} ∪ chain(α₀)`. A fold
    blocking `P_E` for `α₀E` lies on a strict prefix crossing no `⊥`, so its anchor is `∅`
    (`anchors_hidden`); its blocking hidden lifetime then has no chain predecessor, hence is the
    root of `α₀E`'s chain, above `c`, and so in `α₀`'s chain: it blocks `P_E ++ S` too. -/
theorem Env.pinnableAlong_of_shared {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {p : Nat} {b : BC.Binder} {root : Value} {P_E S : PathElems} {α₀ α₀E c : Lifetime}
    (hget : Ω.bindings[p]? = some (b, root))
    (hM : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) (P_E ++ S))
    (hcM : Relation.ReflTransGen (Env.ChainStep Ω) c α₀)
    (hcE : Relation.ReflTransGen (Env.ChainStep Ω) c α₀E) :
    root.PinnableAlong (fun η => η = α₀E ∨ η ∈ Ω.chain α₀E) P_E := by
  intro P₁ e P₂ w hP hr hblk
  have hPM : P_E ++ S = P₁ ++ e :: (P₂ ++ S) := by
    rw [hP]
    simp
  have hnb := hM P₁ e (P₂ ++ S) w hPM hr
  rcases (Value.exitLive_pinBlocks_iff _ w).mp hblk with h0 | ⟨η, hηw, hηE⟩
  · exact hnb (h0.mono fun _ h => h.elim)
  · apply hnb
    refine (Value.exitLive_pinBlocks_iff _ w).mpr (.inr ⟨η, hηw, ?_⟩)
    have hff : root.ForgetFreeAlong P₁ := Value.PinnableAlong.forgetFreeAlong (hPM ▸ hM)
    have hah : root.AnchorsHidden := hhw.2.2.2 b root (List.mem_of_getElem? hget)
    have hwah : w.AnchorsHidden := hah.read_forgetFree hff hr
    cases w with
    | adt T n cons h τs vs ηs ζ φ =>
        simp only [Value.AnchorsHidden] at hwah
        obtain ⟨rfl, -⟩ := hwah
        simp only [Value.ownHidden, Value.foldInfo] at hηw
        have hf : (ηs, (none : Option Lifetime)) ∈ Ω.folds := by
          have hw : (ηs, (none : Option Lifetime)) ∈ root.folds :=
            Read.folds_subset hr _ (by simp [Value.folds])
          exact List.mem_flatMap.mpr ⟨(b, root), List.mem_of_getElem? hget, hw⟩
        exact Env.exitLive_mem_D_iff.mpr
          (rtg_root_shared (Env.exitLive_chainStep_unique hhw.1)
            (Env.exitLive_root_of_unanchored hhw.1 hf hηw) (Env.exitLive_mem_D_iff.mp hηE) hcE
            hcM)
    | _ => simp [Value.ownHidden, Value.foldInfo] at hηw

/-- **`exitLive_killTypedCurrent`: the R16.5 residue is vacuous** (design v17 R16.5, R17.5′;
    G-2 (b); `reports/bc3-assess-r165.md`). Let `M` be at `P_E ++ S`, pinnable for its initial
    lifetime `α₀` and its chain, below a borrow `E` at `P_E` with initial lifetime `α₀E`, and let
    `M`'s region arise in the kill-typed current of `E`: a hidden `b` with `Γ^Ω ⊢ b ≤ α₀` and
    `Γ^Ω ⊢ b ≤ α₀E`. Then `E` is pinnable for `α₀E` (`Env.pinnableAlong_of_shared`), so "`E` not
    pinnable" is contradictory. -/
theorem Env.exitLive_killTypedCurrent {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {p : Nat} {b : BC.Binder} {root : Value} {P_E S : PathElems} {α₀ α₀E β : Lifetime}
    (hget : Ω.bindings[p]? = some (b, root))
    (hM : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) (P_E ++ S))
    (hE : ¬ root.PinnableAlong (fun η => η = α₀E ∨ η ∈ Ω.chain α₀E) P_E)
    (hβ : β ∈ Ω.hidden) (hβM : BC.LftLe (Env.hctx Γ Ω) (some β) (some α₀))
    (hβE : BC.LftLe (Env.hctx Γ Ω) (some β) (some α₀E)) : False :=
  hE (Env.pinnableAlong_of_shared hhw hget hM
    (Env.exitLive_mem_D_iff.mp (Env.hidden_le_chain hhw hβ hβM))
    (Env.exitLive_mem_D_iff.mp (Env.hidden_le_chain hhw hβ hβE)))

/-! ### The live pass, every frame -/

/-- The live pins are done in every frame up to the visible and protected views (design v17
    R16.1 (★), R17.5): every unpinned live mutable borrow at a pin path of a named binding,
    pinnable for its hidden initial lifetime, with a hidden, unprotected view, has its initial
    lifetime protected. `Env.ExitLiveHiddenView` is its current-frame part. -/
def Env.ExitLiveHiddenViewAll (Γ : BC.LftCtx) (Ω : Env) : Prop :=
  ∀ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value), Ω.bindings[π.pos]? = some (.named x, root) →
    Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) → root.PinAlong π.projs →
    root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs →
    α₀ ∈ Ω.hidden → α ∈ Ω.hidden → α ∉ Env.prot Γ Ω → α₀ ∈ Env.prot Γ Ω

theorem Env.ExitLiveHiddenViewAll.cur {Γ : BC.LftCtx} {Ω : Env}
    (h : Env.ExitLiveHiddenViewAll Γ Ω) : Env.ExitLiveHiddenView Γ Ω :=
  fun π x root ℓ α₀ α τ_p_0 τ_p w hget hrr hpa hal _ hh hα hαp =>
    h π x root ℓ α₀ α τ_p_0 τ_p w hget hrr hpa hal hh hα hαp

/-- **No outer live pin is pending once the live pass is done** (design v17 R17.5, replacing
    G-18's positional claim): an outer live borrow at a position pinnable for its hidden initial
    lifetime is at a pin path (`var_frozen`); a visible or protected view protects its initial
    lifetime (`Env.prot_of_liveLe`, `Env.prot_of_protLe`), and a hidden, unprotected one is
    covered by `Env.ExitLiveHiddenViewAll`. -/
theorem Env.SimInvariantPending.outerLivePending {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω)
    (h : Env.ExitLiveHiddenViewAll Γ Ω) : Env.OuterLivePending Γ Ω := by
  rintro π ℓ α₀ α τ_p_0 τ_p w hr ⟨x, root, hget, hal⟩ hh hnp -
  apply hnp
  have hhw := hinv.hiddenWf
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hrr : Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := by
    cases hr with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  have hnf : α₀ ∉ Γ.frozen := fun hf => by
    have h' : α₀ ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, by simp [BC.LftCtx.lifetimes, hf]⟩
    rw [hhw.2.1] at h'
    simp at h'
  have hvar : PathElem.var ∉ π.projs := hinv.varFrozen.envRead_no_var hr (fun hfz => hnf hfz.1)
  have hpa : root.PinAlong π.projs := Value.PinnableAlong.pinAlong hrr hal hvar
  obtain ⟨hle, hlive⟩ := hinv.liveView_le hr
  by_cases hαh : α ∈ Ω.hidden
  · by_cases hαp : α ∈ Env.prot Γ Ω
    · exact Env.prot_of_protLe hhw hαp hh hle
    · exact h π x root ℓ α₀ α τ_p_0 τ_p w hget hrr hpa hal hh hαh hαp
  · rcases Finset.mem_union.mp hlive with hl' | hl'
    · exact Env.prot_of_liveLe hhw hl' hh hle
    · exact absurd (List.mem_toFinset.mp hl') hαh

/-- **BC's `endable` at the End exit, for the roots named in `E`** (R27.13 §1 item 1, KI-d): every
    binding of the BC view whose name satisfies `E` is endable in `Γ`. At the regular End all
    names (`Run.lean`, from BC's `Reorg-EndLifetimes` premise carried through End); at the
    relaxed End of Eval-CallPtr-Body-Return the endable entry roots; elsewhere none. It reads only
    the BC view, which every exit step keeps. The live walk reads it for the dead or `∅` region
    of an activated reserved loan's future type (`HasType.full_of_endable_deadRegion`). -/
def Env.ExitEndable (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (E : String → Prop)
    (Ω : Env) : Prop :=
  ∀ x τ, (x, τ) ∈ Ω.toBC.bindings → E x → τ.Endable D Δ.toBC Γ

theorem Env.ExitEndable.of_toBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (h : Env.ExitEndable D Δ Γ E Ω) (hto : Ω'.toBC = Ω.toBC) :
    Env.ExitEndable D Δ Γ E Ω' := fun x τ hm hx => h x τ (hto ▸ hm) hx

theorem Env.ExitEndable.none (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) :
    Env.ExitEndable D Δ Γ (fun _ => False) Ω := fun _ _ _ h => h.elim

theorem Env.ExitEndable.of_endable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (h : BC.Env.Endable D Δ.toBC Γ Ω.toBC) : Env.ExitEndable D Δ Γ (fun _ => True) Ω :=
  fun x τ hm _ => h x τ hm

/-- Proof-only (round m207B): part `mb` (OAV) of the per-root form of `outer_anchor`
    (`Value.AnchStored_m151D`) on a root: a mutable borrow at a structural path of the given-back
    value of a visible anchor has its initial lifetime in `G`. The only part the walk reads
    (`Env.exitLive_arlOther_of_anchStored_m198I`). -/
def Value.AnchMB_m207B (G : Finset Lifetime) (root : Value) : Prop :=
  ∀ (Q : PathElems) (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime)
    (τ_f : BC.Ty) (γ : Option Lifetime) (v : Value) (R : PathElems) (ℓ : LoanId)
    (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    root.VisibleAlong Q → Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)) →
    v.StructAlong R → Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → α₀ ∈ G

/-- Proof-only (round m207B): part `mb` of the peeled per-root form (`Value.AnchStoredP_m155I`). -/
def Value.AnchMBP_m207B (G : Finset Lifetime) (root : Value) : Prop :=
  root.peelW_m155I.AnchMB_m207B G

theorem Value.AnchStoredP_m155I.toMBP_m207B {G : Finset Lifetime} {root : Value}
    (h : root.AnchStoredP_m155I G) : root.AnchMBP_m207B G :=
  h.mb

/-- The peeled part `mb` gives part `mb` of the root (the `mb` half of
    `Value.AnchStoredP_m155I.toStored`). -/
theorem Value.AnchMBP_m207B.toMB {G : Finset Lifetime} {root : Value}
    (h : root.AnchMBP_m207B G) : root.AnchMB_m207B G := by
  intro Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w hvis hr hR hm
  obtain ⟨Q', hr', hv'⟩ := Read.peelW_vis_m155I hr hvis
  simp only [Value.peelW_m155I] at hr'
  obtain ⟨hm', hR'⟩ := Read.peelW_struct_m155I hm hR
  simp only [Value.peelW_m155I] at hm'
  exact h Q' a τ_p₁ τ_c₁ β τ_f γ _ R ℓ α₀ α τ_p_0 τ_p _ hv' hr' hR' hm'

/-- Proof-only (plan 7c′ step E, round m205B; round m207B: part `mb` only): **the current frame's
    anchor form at a state of the exit pass**: every named binding of the current frame not named
    in `E` (a hard root of the relaxed End of Eval-CallPtr-Body-Return; at a regular End `E` names
    every current-frame root) satisfies part `mb` of the peeled per-root form of `outer_anchor`
    against the live lifetimes and what they protect. Read by the walk
    (`Env.WalkViolator.curAnch`) to close the former open item #15 (`Env.exitLiveWalk_arlFull`);
    threaded along the exit pass (`end_pins_exit_carry_with`) by the pins (`Env.PinStable`) and the
    live steps (`Env.ExitLiveStepCarryE_m115I`, `Env.CurAnchPassStable_m207B`). -/
def Env.CurAnchHard_m205B (Γ : BC.LftCtx) (E : String → Prop) (Ω : Env) : Prop :=
  ∀ (x : String) (root : Value), (BC.Binder.named x, root) ∈ Ω.curFrame.bindings → ¬ E x →
    root.AnchMBP_m207B (Γ.live ∪ Env.prot Γ Ω)

/-- **One live step of P-NP at the End exit, in any frame** (design v17 R16.1 (★), R16.5, R17;
    KI-d: the step ends with a PIN or a WRAP): while the dead pins are done in every frame and
    some live mutable borrow, pinnable for its hidden unprotected initial lifetime, has a hidden
    unprotected view, a reorganization in `Γ` (LOWER, NORM, ActLOWER, P-DEMOTE, then PIN or WRAP)
    keeps `sim_inv` with pins pending, the pin premises, the BC view, the outer frames up to
    `Call.FrameTransport`, the hidden lifetimes, the anchor pairs and the variable payloads (up
    to their position, a WRAP moving them below its `⊥`), and removes a mutable borrow not below
    a `⊥`. BC's `endable` of the roots in `E` is read (`Env.ExitEndable`). -/
def Env.ExitLiveStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Prop :=
  ∀ (E S : String → Prop) (Ω : Env), Env.SimInvariantPending D Δ Γ Ω →
    Env.EndPinPremises D Δ Γ Ω → Env.ExitEndable D Δ Γ E Ω →
    Env.ExitDeadPinned Γ Ω → Env.ExitOuterDeadPinned Γ Ω → ¬ Env.ExitLiveHiddenViewAll Γ Ω →
    Env.ArlDeadRegionProtOn S Γ Ω →
    Env.OuterProtForms D Δ Γ Ω → Env.OuterStructViews_m146D Γ Ω →
    Env.CurAnchHard_m205B Γ E Ω → Env.OuterMbSyn_m353I Γ Ω →
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantPending D Δ Γ Ω' ∧
      Env.EndPinPremises D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Call.FrameTransport Ω.outFrames Ω'.outFrames ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors.Perm Ω.anchors ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω' ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w)) ∧
      Env.WalkLt Ω' Ω ∧ (Env.ExitKit D Δ Γ Ω → Env.ExitKit D Δ Γ Ω') ∧
      (∀ S', Env.ArlDeadRegionProtOn S' Γ Ω → Env.ArlDeadRegionProtOn S' Γ Ω')

/-- **The LOWER/NORM cascade of a live step** (design v17 R16.5, R17.1–R17.4; KI-d): while the
    dead pins are done in every frame and some live mutable borrow, pinnable for its hidden
    unprotected initial lifetime, has a hidden unprotected view, a reorganization in `Γ` (the
    steps of the cascade, possibly ended by its terminal WRAP) keeps `sim_inv` with pins pending,
    the pin premises, the BC view, the outer frames up to `Call.FrameTransport`, the hidden
    lifetimes, the anchor pairs, the variable payloads (up to their position) and does not
    increase the number of mutable borrows, and either leaves some mutable borrow at a pin path
    of a named binding dead and invisible, with a hidden, unprotected initial lifetime (the
    borrow the cascade NORMed, to be PINned, `Env.exitLivePin`), or has wrapped one (the number
    of mutable borrows decreases). -/
def Env.ExitLiveCascade (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Prop :=
  ∀ (E S : String → Prop) (Ω : Env), Env.SimInvariantPending D Δ Γ Ω →
    Env.EndPinPremises D Δ Γ Ω → Env.ExitEndable D Δ Γ E Ω →
    Env.ExitDeadPinned Γ Ω → Env.ExitOuterDeadPinned Γ Ω → ¬ Env.ExitLiveHiddenViewAll Γ Ω →
    Env.ArlDeadRegionProtOn S Γ Ω →
    Env.OuterProtForms D Δ Γ Ω → Env.OuterStructViews_m146D Γ Ω →
    Env.CurAnchHard_m205B Γ E Ω → Env.OuterMbSyn_m353I Γ Ω →
    ∃ Ω₁, Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariantPending D Δ Γ Ω₁ ∧
      Env.EndPinPremises D Δ Γ Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
      Call.FrameTransport Ω.outFrames Ω₁.outFrames ∧
      Ω₁.hidden = Ω.hidden ∧ Ω₁.anchors.Perm Ω.anchors ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω₁ ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w)) ∧
      Ω₁.openMbCount ≤ Ω.openMbCount ∧ (Env.ExitKit D Δ Γ Ω → Env.ExitKit D Δ Γ Ω₁) ∧
      Ω₁.rlTrueCount ≤ Ω.rlTrueCount ∧
      (∀ S', Env.ArlDeadRegionProtOn S' Γ Ω → Env.ArlDeadRegionProtOn S' Γ Ω₁) ∧
      ((∃ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
        (τ_p_0 τ_p : BC.Ty) (v_c : Value),
        Ω₁.bindings[π.pos]? = some (.named x, root) ∧
        Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) ∧ root.PinAlong π.projs ∧
        ¬ root.VisibleAlong π.projs ∧
        ((α₀ ∈ Ω₁.hidden ∧ α₀ ∉ Env.prot Γ Ω₁ ∧ ¬ Ω₁.InsideFoldedHidingChain π α₀) ∨
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω₁) ∅ v_c.toBC τ_p)) ∨
        Ω₁.openMbCount < Ω.openMbCount ∨ Ω₁.rlTrueCount < Ω.rlTrueCount)

/-- Proof-only: **a violator of the live pass at `π`** (the negation of
    `Env.ExitLiveHiddenViewAll` at one position): a live mutable borrow at a pin path of a named
    binding, pinnable for its hidden, unprotected initial lifetime, with a hidden, unprotected
    view. -/
def Env.ExitLiveViolatorAt (Γ : BC.LftCtx) (Ω : Env) (π : Path) : Prop :=
  ∃ (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), Ω.bindings[π.pos]? = some (.named x, root) ∧
    Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧ root.PinAlong π.projs ∧
    root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs ∧
    α₀ ∈ Ω.hidden ∧ α ∈ Ω.hidden ∧ α ∉ Env.prot Γ Ω ∧ α₀ ∉ Env.prot Γ Ω

/-- Proof-only: **`π` is a topmost violator** (`reports/bc3-inv-arl.md` §5, `reports/bc3-atk-arl.md`
    C9): no strict prefix of `π`'s path, in the same binding, is a violator. -/
def Env.ExitLiveTop (Γ : BC.LftCtx) (Ω : Env) (π : Path) : Prop :=
  ∀ P₁ S, π.projs = P₁ ++ S → S ≠ [] → ¬ Env.ExitLiveViolatorAt Γ Ω ⟨π.pos, P₁⟩

/-- **A topmost violator exists below any violator**: the violator with the shortest path among
    the prefixes of a given one (`reports/bc3-atk-arl.md` C9: chosen at the walk's entry, no
    retarget lemma). -/
theorem Env.ExitLiveViolatorAt.top {Γ : BC.LftCtx} {Ω : Env} :
    ∀ (n : Nat) (π : Path), π.projs.length = n → Env.ExitLiveViolatorAt Γ Ω π →
      ∃ π', Env.ExitLiveViolatorAt Γ Ω π' ∧ Env.ExitLiveTop Γ Ω π' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro π hn hv
    by_cases ht : Env.ExitLiveTop Γ Ω π
    · exact ⟨π, hv, ht⟩
    · unfold Env.ExitLiveTop at ht
      push Not at ht
      obtain ⟨P₁, S, hPS, hS, hv₁⟩ := ht
      have hlt : P₁.length < n := by
        rw [← hn, hPS, List.length_append]
        have : 0 < S.length := List.length_pos_iff.mpr hS
        omega
      exact ih P₁.length hlt ⟨π.pos, P₁⟩ rfl hv₁

/-- **A violator of the live pass, not visible** (design v17 R16.1 (★), R17.1): while the live
    pass is not done, some live mutable borrow at a pin path of a named binding, pinnable for its
    hidden, unprotected initial lifetime, has a hidden, unprotected view. It is not at a visible
    position: there `hidden_pinned` with pins pending makes a node with a hidden, unprotected
    initial lifetime a dead mutable borrow (`Env.HiddenPinnedPending`). -/
theorem Env.exitLive_violator {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantPending D Δ Γ Ω) (hstar : ¬ Env.ExitLiveHiddenViewAll Γ Ω) :
    ∃ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Ω.bindings[π.pos]? = some (.named x, root) ∧
      Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧ root.PinAlong π.projs ∧
      root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs ∧
      α₀ ∈ Ω.hidden ∧ α ∈ Ω.hidden ∧ α ∉ Env.prot Γ Ω ∧ α₀ ∉ Env.prot Γ Ω ∧
      ¬ root.VisibleAlong π.projs ∧ Env.ExitLiveTop Γ Ω π := by
  unfold Env.ExitLiveHiddenViewAll at hstar
  push Not at hstar
  obtain ⟨π₀, x₀, root₀, ℓ₀, α₀₀, α₁, τ₀, τ₁, w₀, hget₀, hrr₀, hpa₀, hal₀, hα₀₀, hα₁, hα₁p,
    hα₀₀p⟩ := hstar
  obtain ⟨π, ⟨x, root, ℓ, α₀, α, τ_p_0, τ_p, w, hget, hrr, hpa, hal, hα₀, hα, hαp, hα₀p⟩, htop⟩ :=
    Env.ExitLiveViolatorAt.top _ π₀ rfl
      ⟨x₀, root₀, ℓ₀, α₀₀, α₁, τ₀, τ₁, w₀, hget₀, hrr₀, hpa₀, hal₀, hα₀₀, hα₁, hα₁p, hα₀₀p⟩
  refine ⟨π, x, root, ℓ, α₀, α, τ_p_0, τ_p, w, hget, hrr, hpa, hal, hα₀, hα, hαp, hα₀p,
    fun hva => ?_, htop⟩
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  obtain ⟨-, ℓ', τ', τ'', v', he⟩ := hinv.hiddenPinnedPending π _ (.base hl hrr)
    ⟨x, root, hget, hva⟩ α₀ (by simp [Value.ownInitLfts]) hα₀ hα₀p
  cases he

/-- A pinnable path for `α₀` and its chain lies inside no folded value hiding them. -/
theorem Value.PinnableAlong.not_insideFoldedHidingChain {Ω : Env} {π : Path} {x : String}
    {root : Value} {α₀ : Lifetime} (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hal : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs) :
    ¬ Ω.InsideFoldedHidingChain π α₀ := by
  rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hr, hη⟩
  cases hr with
  | base hl hr =>
      rw [hpos] at hl
      simp only [Env.lookup, hget, Option.map_some, Option.some.injEq] at hl
      subst hl
      apply hal π_f.projs e S _ hprojs hr
      simp only [Value.PinBlocks, Value.ownHidden, Value.foldInfo]
      rcases hη with hη | ⟨η, hη, hc⟩
      · exact ⟨α₀, hη, .inl rfl⟩
      · exact ⟨η, hη, .inr hc⟩

/-- **The full form of a violator at a revealable pin path** (round m105A,
    `reports/bc3-wA-m105.md`; the first half of `Env.fksAt_normed_revealable`): FKS v2's
    revealable clause at `M`. It is the fact the NORM steps record in an outer frame
    (`Env.ActNormStep`, `Env.NormStepAtDepthFN`). -/
theorem Env.fullForm_revealable_m105A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω)
    {π : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hrr : Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
    (hrev : root.RevealableAlong π.projs)
    (hal : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs)
    (hα₀ : α₀ ∈ Ω.hidden) (hα₀p : α₀ ∉ Env.prot Γ Ω) (hnv : ¬ root.VisibleAlong π.projs) :
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p := by
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hnvP : ¬ Ω.VisiblePath π := by
    rintro ⟨x', r', hg', hv⟩
    rw [hget] at hg'
    cases hg'
    exact hnv hv
  have hsub : Env.FksSubject Γ Ω π α₀ :=
    .inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hα₀, hα₀p⟩)
  obtain ⟨h₁, -⟩ := hinv.frozenKillSteps2.real.main π ℓ α₀ (some α) τ_p_0 τ_p w (.base hl hrr)
    hnvP hsub (Value.PinnableAlong.not_insideFoldedHidingChain hget hal)
  exact h₁ (.inr (.inr (.inr ⟨List.mem_toFinset.mpr hα₀, .inl ⟨x, root, hget, hrev⟩⟩)))

/-- **The full form at the normed borrow** (design v17 R17.4, via FKS v2's revealable clause): a
    live mutable borrow `M` of a named binding, at a revealable position (its pin path crosses no
    activated reserved loan) pinnable for its hidden, unprotected initial lifetime `α₀`, and not
    visible, has its content typed in the full `Γ^Ω` (FKS v2, the live form at a revealable
    position). So the clauses of `frozen_kill_steps` hold at `M` normed (`α = none`) after any
    cascade keeping the positions, its content's BC view kept. No minimal violator is needed. -/
theorem Env.fksAt_normed_revealable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω₁ : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) (hp : Env.CascadePos Ω Ω₁)
    {π : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w w₁ : Value} (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hrr : Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
    (hrev : root.RevealableAlong π.projs)
    (hal : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs)
    (hα₀ : α₀ ∈ Ω.hidden) (hα₀p : α₀ ∉ Env.prot Γ Ω) (hnv : ¬ root.VisibleAlong π.projs)
    (he : w₁.toBC = w.toBC) : Env.FksAt D Δ Γ Ω₁ π α₀ none τ_p w₁ := by
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hnvP : ¬ Ω.VisiblePath π := by
    rintro ⟨x', r', hg', hv⟩
    rw [hget] at hg'
    cases hg'
    exact hnv hv
  have hsub : Env.FksSubject Γ Ω π α₀ :=
    .inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hα₀, hα₀p⟩)
  obtain ⟨h₁, -⟩ := hinv.frozenKillSteps2.real.main π ℓ α₀ (some α) τ_p_0 τ_p w (.base hl hrr)
    hnvP hsub (Value.PinnableAlong.not_insideFoldedHidingChain hget hal)
  have ht : HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p :=
    h₁ (.inr (.inr (.inr ⟨List.mem_toFinset.mpr hα₀, .inl ⟨x, root, hget, hrev⟩⟩)))
  refine Env.FksAt.cascade hp he ⟨fun _ _ _ => ⟨fun _ => ht, fun h => absurd rfl h⟩, ?_⟩
  intro a ha
  cases ha

/-- **The last hidden node of a pin path** (design v17 R17.1, R24.3; the first step of the region
    walk): a pin path that is not visible crosses a last node `u` whose child it enters is not
    visible; below that child the path is visible. -/
theorem Value.PinAlong.lastHidden : ∀ (P : PathElems) {v : Value}, v.PinAlong P →
    ¬ v.VisibleAlong P → ∃ (Q : PathElems) (e : PathElem) (P' : PathElems) (u c : Value),
      P = Q ++ e :: P' ∧ Read v Q u ∧ v.PinAlong Q ∧ u.pinChildAt e = some c ∧
      u.visibleChildAt e = none ∧ c.VisibleAlong P'
  | [], _, _, hnv => absurd (Value.visibleAlong_nil _) hnv
  | e :: P, v, hpa, hnv => by
      obtain ⟨c, hc, hp⟩ := Value.pinAlong_cons.mp hpa
      by_cases hvc : c.VisibleAlong P
      · refine ⟨[], e, P, v, c, rfl, .base rfl rfl, trivial, hc, ?_, hvc⟩
        cases h : v.visibleChildAt e with
        | none => rfl
        | some c' =>
            have h' := Value.visibleChildAt_pinChildAt h
            rw [hc] at h'
            cases h'
            exact absurd (Value.visibleAlong_cons.mpr ⟨c, h, hvc⟩) hnv
      · obtain ⟨Q, e', P', u, c', rfl, hr, hpq, hpc, hvn, hv⟩ :=
          Value.PinAlong.lastHidden P hp hvc
        exact ⟨e :: Q, e', P', u, c', rfl, Read.cons_iff.mpr ⟨c, Value.pinChildAt_childAt hc, hr⟩,
          Value.pinAlong_cons.mpr ⟨c, hc, hpq⟩, hpc, hvn, hv⟩

/-- A node a pin path enters through a non-visible child is a folded ADT value (entered at a
    field) or an activated reserved borrow or loan (entered at its content). -/
theorem Value.pinChildAt_hidden {u c : Value} {e : PathElem} (hp : u.pinChildAt e = some c)
    (hv : u.visibleChildAt e = none) :
    (∃ (T : String) (n : Nat) (h : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat),
        u = .adt T n false h τs vs ηs ζ φ ∧ e = .field k ∧ vs[k]? = some c) ∨
      (u.IsActivatedReserved ∧ e = .loan ∧ u.childAt .loan = some c) := by
  unfold Value.pinChildAt at hp
  split at hp
  next vs i => simp [Value.visibleChildAt, hp] at hv
  next => simp [Value.visibleChildAt, hp] at hv
  next => simp [Value.visibleChildAt, hp] at hv
  next => simp [Value.visibleChildAt, hp] at hv
  next => simp [Value.visibleChildAt, hp] at hv
  next => simp [Value.visibleChildAt, hp] at hv
  next T n cons h τs vs ηs ζ φ i =>
      cases cons with
      | true => simp [Value.visibleChildAt, hp] at hv
      | false => exact .inl ⟨T, n, h, τs, vs, ηs, ζ, φ, i, rfl, rfl, hp⟩
  next => simp [Value.visibleChildAt, hp] at hv
  next => exact .inr ⟨trivial, rfl, by simpa [Value.childAt] using hp⟩
  next => exact .inr ⟨trivial, rfl, by simpa [Value.childAt] using hp⟩
  next => cases hp

/-- **The borrows one cascade step moves** (the fresh kill-steps of a step, `Env.FksFresh`): a
    write at `π` of a node with the children of the old one, below the content of a typed
    container `K` read at `Q` (`π.projs = Q ++ e₀ :: P`), keeps every mutable borrow (same
    position, signature and content BC view) except the one at `π` and the spine borrows strictly
    between `K`'s content and `π`: `K`'s BC view does not read its content. -/
theorem EnvWrite.mutBorrow_kept_or_below {Ω Ω' : Env} {π : Path} {old new root K : Value}
    {Q P : PathElems} {e₀ : PathElem} (hw : EnvWrite Ω π new Ω')
    (hl : Ω.lookup π.pos = some root) (hro : Read root π.projs old)
    (hc : ∀ e, old.childAt e = new.childAt e) (hπ : π.projs = Q ++ e₀ :: P)
    (hK : Read root Q K) (hct : K.IsContentContainer) {q : Path} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {σ_0 σ : BC.Ty} {u : Value}
    (hr : EnvRead Ω' q (.mutBorrow ℓ β₀ β σ_0 σ u)) (hq : q ≠ π)
    (hnk : ¬ ∃ u₀, EnvRead Ω q (.mutBorrow ℓ β₀ β σ_0 σ u₀) ∧ u.toBC = u₀.toBC) :
    q.pos = π.pos ∧ ∃ S S', S ≠ [] ∧ π.projs = q.projs ++ S ∧ q.projs = Q ++ e₀ :: S' := by
  rcases hw.read_cases hr with ⟨-, h₀⟩ | ⟨S, rfl, hn⟩ | ⟨S, hS, hSne, old_q, hold, hwq⟩
  · exact absurd ⟨u, h₀, rfl⟩ hnk
  · exfalso
    cases S with
    | nil =>
        apply hq
        obtain ⟨p, P⟩ := π
        change (⟨p, P ++ []⟩ : Path) = ⟨p, P⟩
        rw [List.append_nil]
    | cons e S =>
        obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hn
        apply hnk
        refine ⟨u, .base (by simpa using hl) ?_, rfl⟩
        simpa using hro.append (Read.cons_iff.mpr ⟨c, (hc e).trans hce, hcs⟩)
  · have hpos : q.pos = π.pos := by rw [hS]; rfl
    have hproj : π.projs = q.projs ++ S := by rw [hS]; rfl
    have hlq : Ω.lookup q.pos = some root := hpos ▸ hl
    have hrq : Read root q.projs old_q := by
      cases hold with
      | base hl' hr' =>
          rw [hlq] at hl'
          cases hl'
          exact hr'
    obtain ⟨e, S₁, rfl⟩ := List.exists_cons_of_ne_nil hSne
    obtain ⟨u₀, rfl, hwu, rfl⟩ := Write.cons_inv_mutBorrow hwq
    refine ⟨hpos, ?_⟩
    have hproj' := hproj
    rw [hπ] at hproj'
    rcases List.append_eq_append_iff.mp hproj' with ⟨a', hq', he⟩ | ⟨c', hQ, he⟩
    · cases a' with
      | nil =>
          exfalso
          simp only [List.append_nil] at hq'
          rw [hq'] at hrq
          cases Read.det hK hrq
          exact (show False from hct)
      | cons e' a'' =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, -⟩ := he
          exact ⟨_, a'', hSne, hproj, hq'⟩
    · exfalso
      cases c' with
      | nil =>
          simp only [List.append_nil] at hQ
          subst hQ
          cases Read.det hK hrq
          exact (show False from hct)
      | cons e' c'' =>
          simp only [List.cons_append, List.cons.injEq] at he
          obtain ⟨rfl, rfl⟩ := he
          obtain ⟨K₁, hK₁, hK₁K⟩ := Read.split (hQ ▸ hK)
          cases Read.det hK₁ hrq
          obtain ⟨c₀, hc₀, hc₀K⟩ := Read.cons_iff.mp hK₁K
          simp only [Value.childAt, Option.some.injEq] at hc₀
          subst hc₀
          obtain ⟨K₀, K', hK₀, hwK, hwo⟩ := Write.split hwu
          cases Read.det hK₀ hc₀K
          obtain ⟨-, c', -, -, hwo₂⟩ := Write.split (π₀ := [e₀]) (π₁ := P) hwK
          have hKK : K'.toBC = K.toBC := Write.toBC_container hct hwo₂
          exact hnk ⟨u₀, hold, Write.toBC_congr hwo hc₀K hKK⟩
/- `EnvWrite.mutBorrow_notKept_cases` moved to `ExitLiveCand.lean` (round m150D). -/
/-- **A mutable borrow not kept by a write sits strictly above the written position**, and was a
    mutable borrow with the same signature there (the variant of
    `EnvWrite.mutBorrow_kept_or_below` returning the source borrow). -/
theorem EnvWrite.mutBorrow_notKept_above {Ω Ω' : Env} {π : Path} {old new root : Value}
    (hw : EnvWrite Ω π new Ω') (hl : Ω.lookup π.pos = some root) (hro : Read root π.projs old)
    (hc : ∀ e, old.childAt e = new.childAt e) {q : Path} {ℓ : LoanId} {β₀ : Lifetime}
    {β : Option Lifetime} {σ_0 σ : BC.Ty} {u : Value}
    (hr : EnvRead Ω' q (.mutBorrow ℓ β₀ β σ_0 σ u)) (hq : q ≠ π)
    (hnk : ¬ ∃ u₀, EnvRead Ω q (.mutBorrow ℓ β₀ β σ_0 σ u₀) ∧ u.toBC = u₀.toBC) :
    q.pos = π.pos ∧ ∃ S u₀, S ≠ [] ∧ π.projs = q.projs ++ S ∧
      EnvRead Ω q (.mutBorrow ℓ β₀ β σ_0 σ u₀) := by
  rcases hw.read_cases hr with ⟨-, h₀⟩ | ⟨S, rfl, hn⟩ | ⟨S, hS, hSne, old_q, hold, hwq⟩
  · exact absurd ⟨u, h₀, rfl⟩ hnk
  · exfalso
    cases S with
    | nil =>
        apply hq
        obtain ⟨p, P⟩ := π
        change (⟨p, P ++ []⟩ : Path) = ⟨p, P⟩
        rw [List.append_nil]
    | cons e S =>
        obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hn
        apply hnk
        refine ⟨u, .base (by simpa using hl) ?_, rfl⟩
        simpa using hro.append (Read.cons_iff.mpr ⟨c, (hc e).trans hce, hcs⟩)
  · have hpos : q.pos = π.pos := by rw [hS]; rfl
    have hproj : π.projs = q.projs ++ S := by rw [hS]; rfl
    obtain ⟨e, S₁, rfl⟩ := List.exists_cons_of_ne_nil hSne
    obtain ⟨u₀, rfl, -, rfl⟩ := Write.cons_inv_mutBorrow hwq
    exact ⟨hpos, _, u₀, hSne, hproj, hold⟩

/-- **R24.3, the region of a borrow below an activated reserved borrow** (design v17 R24.3): the
    content `M = MB(ℓ, α₀, α, …)` of an activated reserved borrow `u` at a visible path of a named
    binding, with a hidden, unprotected view `α`, has its stored region `β` (the region of `u`'s
    stored type) dead or `∅`. A live `β` is not hidden (`Env.activated_region_visible`), so it is
    live in `Γ`, and `&α mut ≤ &β mut` (`u`'s re-check) gives `Γ^Ω ⊢ β ≤ α`, which protects `α`
    (`Env.prot_of_liveLe`). -/
theorem Env.activatedBorrow_region_dead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hD : D.WellFormed) (hhw : Env.HiddenWf Γ Ω) {p : Nat} {x : String}
    {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {Α : BC.LftSet} {ad : Bool}
    (hget : Ω.bindings[p]? = some (.named x, root))
    (hrK : Read root Q
      (.activatedResBorrow a τ_p₁ β τ_f (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)))
    (hvis : root.VisibleAlong Q)
    (hwf : (Value.activatedResBorrow a τ_p₁ β τ_f (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)).WellFormed
      D Δ (Env.hctx Γ Ω) Α ad)
    (hα : α ∈ Ω.hidden) (hαp : α ∉ Env.prot Γ Ω) : BC.LftDead (Env.hctx Γ Ω) β := by
  obtain ⟨-, hwfc, hty⟩ := hwf
  have hwfσ : (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC :=
    (hwfc.weak hD).toBCWF
  have hle : BC.LftLe (Env.hctx Γ Ω) β (some α) := by
    have h := BC.Subtype.toTransFree hD hwfσ hty
    simp only [Value.toBC] at h
    exact BC.SubtypeTF.mutBorrow_lftLe h
  cases β with
  | none => exact .emptyDead rfl
  | some b =>
      by_cases hb : b ∈ (Env.hctx Γ Ω).live
      · exfalso
        have hdis := Env.activated_region_visible hhw hget hrK hvis (τ := .mutBorrow (some b) τ_f τ_p₁)
          rfl
        rcases (Env.hctx_live_mem_iff Γ Ω b).mp hb with hbl | hbh
        · exact hαp (Env.prot_of_liveLe hhw hbl hα hle)
        · have hm : b ∈ Ω.hidden.toFinset ∩ (BC.Ty.mutBorrow (some b) τ_f τ_p₁).lifetimes :=
            Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hbh, by simp [BC.Ty.lifetimes]⟩
          rw [hdis] at hm
          exact Finset.notMem_empty b hm
      · exact .dead rfl hb

/-- NORM's leaf at a dead region, at any index whose filter below the old region is dead: if
    `&α mut (τ_p | τ_c) ≤ &β mut (τ'_p | τ'_c)` at `Α`, `β` is dead and every member of
    `filter_{Γ,α}(Α)` is dead, then `&∅ mut (τ_p | τ_c) ≤ &β mut (τ'_p | τ'_c)` at `Α` (the content
    clause moves from `filter_{Γ,α}(Α)` to `filter_{Γ,∅}(Α) = ∅`), unless the two are related only
    by Subtype-MutableBorrow-Dead-Right (the source is only forgettable) and `Γ ⊢ τ_c ≤ τ_p` fails
    (Forgettable-MutableBorrow at `∅` needs it). -/
theorem BC.SubtypeTF.mutBorrow_none_of_deadRegion_alpha {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {α β : Option Lifetime}
    {τ_p τ_c τ'_p τ'_c : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow α τ_p τ_c) (.mutBorrow β τ'_p τ'_c))
    (hb : BC.LftDead Γ β) (hf : ∀ γ ∈ BC.LftSet.filterLe Γ α Α, BC.LftDead Γ γ)
    (hwfu : (BC.Ty.mutBorrow α τ_p τ_c).WellFormed D Δ) :
    BC.SubtypeTF D Δ Γ Α (.mutBorrow (none : Option Lifetime) τ_p τ_c)
      (.mutBorrow β τ'_p τ'_c) ∨
      (BC.SubtypeTF.OnlyDeadRight D Δ Γ Α α β τ_p τ_c τ'_p τ'_c ∧
        ¬ BC.Subtype D Δ Γ ∅ τ_c τ_p) := by
  have hwf : τ_p.WellFormed D Δ := (BC.Ty.WellFormed.mutBorrow_iff.mp hwfu).2.1
  cases h with
  | refl he =>
      simp only [BC.Ty.mutBorrow.injEq] at he
      obtain ⟨-, rfl, rfl⟩ := he
      exact .inl (.mutBorrow rfl rfl (.deadLe hb) (.refl rfl) (.refl rfl) hwf)
  | mutBorrow h0 h1 _ hp hc hwfp =>
      simp only [BC.Ty.mutBorrow.injEq] at h0 h1
      obtain ⟨e0, rfl, rfl⟩ := h0
      obtain ⟨e1, rfl, rfl⟩ := h1
      have e0' := congrArg BC.LftVar.toFree? e0
      have e1' := congrArg BC.LftVar.toFree? e1
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e0' e1'
      subst e0' e1'
      exact .inl (.mutBorrow rfl rfl (.deadLe hb) hp
        (hc.retarget_alpha fun γ hγ => .inl (hf γ hγ)) hwfp)
  | mutBorrowDeadRight h1 hd hfg hpc' hc =>
      have e1 := h1
      simp only [BC.Ty.mutBorrow.injEq] at e1
      obtain ⟨e1, rfl, rfl⟩ := e1
      have e1' := congrArg BC.LftVar.toFree? e1
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e1'
      subst e1'
      by_cases hcg : BC.LftGe Γ α β ∧ BC.SubtypeTF D Δ Γ ∅ τ'_p τ_p ∧
          BC.SubtypeTF D Δ Γ (BC.LftSet.filterLe Γ α Α) τ_c τ'_c ∧ τ'_p.WellFormed D Δ
      · obtain ⟨-, hp, hc', hwfp⟩ := hcg
        exact .inl (.mutBorrow rfl rfl (.deadLe hb) hp
          (hc'.retarget_alpha fun γ hγ => .inl (hf γ hγ)) hwfp)
      by_cases hpc : BC.Subtype D Δ Γ ∅ τ_c τ_p
      · obtain ⟨-, hfc⟩ := BC.Forgettable.mutBorrow_inv hD hwfu hfg
        exact .inl (.mutBorrowDeadRight h1 hd (.mutBorrow rfl hpc hfc.change_alpha_inside) hpc'
          (.trans (.mutBorrow rfl rfl (.reflOld rfl) (.reflOld rfl)) hc))
      · exact .inr ⟨⟨hb, hcg⟩, hpc⟩
  | _ => simp only [reduceCtorEq] at *

/-- NORM's leaf does not depend on the index (round m35): with the region `∅`, the content clause
    of Subtype-MutableBorrow is at `filter_{Γ,∅}(Α) = ∅`, and Forgettable-MutableBorrow's at `∅`
    too, so `&∅ mut (τ_p | τ_c) ≤ &β mut (τ'_p | τ'_c)` at `Α` holds at any `Α'`. -/
theorem BC.SubtypeTF.mutBorrow_none_reindex_m35w4 {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Α Α' : BC.LftSet} {β : Option Lifetime}
    {τ_p τ_c τ'_p τ'_c : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.mutBorrow (none : Option Lifetime) τ_p τ_c)
      (.mutBorrow β τ'_p τ'_c))
    (hwfu : (BC.Ty.mutBorrow (none : Option Lifetime) τ_p τ_c).WellFormed D Δ) :
    BC.SubtypeTF D Δ Γ Α' (.mutBorrow (none : Option Lifetime) τ_p τ_c)
      (.mutBorrow β τ'_p τ'_c) := by
  cases h with
  | refl he => exact .refl he
  | mutBorrow h0 h1 hge hp hc hwfp =>
      have e0 := h0
      simp only [BC.Ty.mutBorrow.injEq] at e0
      obtain ⟨e0, -, -⟩ := e0
      have e0' := congrArg BC.LftVar.toFree? e0
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e0'
      subst e0'
      exact .mutBorrow h0 h1 hge hp hc hwfp
  | mutBorrowDeadRight h1 hd hfg hpc' hc =>
      obtain ⟨hpc, hfc⟩ := BC.Forgettable.mutBorrow_inv hD hwfu hfg
      exact .mutBorrowDeadRight h1 hd (.mutBorrow rfl hpc hfc.change_alpha_inside) hpc' hc
  | _ => simp only [reduceCtorEq] at *


/-- **The re-check of an activated NORM at the borrow itself, at a non-empty index** (design v17
    R24.3): the content `M = MB(ℓ, α₀, α, …)` of an activated reserved borrow at a visible path of a
    named binding, with a hidden, unprotected view `α`, normed to `∅`, re-checks against the stored
    type at the binding's index. The stored region is dead or `∅`
    (`Env.activatedBorrow_region_dead`), and the content clause moves from `filter(α)` of the
    index, which is dead (`Env.filterLe_hiddenUnprot_dead`, the index being hidden-free,
    `Env.alphaAt_visible_notHidden`), to `filter(∅) = ∅`. -/
theorem Env.activatedBorrow_recheck_norm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hD : D.WellFormed) (hhw : Env.HiddenWf Γ Ω) {p : Nat} {x : String}
    {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {ad : Bool}
    (hget : Ω.bindings[p]? = some (.named x, root))
    (hrK : Read root Q
      (.activatedResBorrow a τ_p₁ β τ_f (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)))
    (hvis : root.VisibleAlong Q)
    (hwf : (Value.activatedResBorrow a τ_p₁ β τ_f (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)).WellFormed
      D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ad)
    (hα : α ∈ Ω.hidden) (hαp : α ∉ Env.prot Γ Ω)
    (hdr : BC.SubtypeTF.OnlyDeadRight D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (some α) β τ_p w.toBC τ_f τ_p₁ →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p) :
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC (.mutBorrow β τ_f τ_p₁) := by
  have hdead := Env.activatedBorrow_region_dead hD hhw hget hrK hvis hwf hα hαp
  obtain ⟨-, hwfc, hty⟩ := hwf
  have hwfσ : (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC :=
    (hwfc.weak hD).toBCWF
  have h := BC.Subtype.toTransFree hD hwfσ hty
  simp only [Value.toBC] at h hwfσ ⊢
  rcases BC.SubtypeTF.mutBorrow_none_of_deadRegion_alpha hD h hdead
    (Env.filterLe_hiddenUnprot_dead hhw hα hαp (Env.alphaAt_visible_notHidden hhw hget hvis))
    hwfσ with hle | ⟨hodr, hnpc⟩
  · exact hle.toSubtype
  · exact absurd (hdr hodr) hnpc

/-- **The activated arm of the region walk, at the borrow directly below a visible activated
    reserved borrow** (design v17 R24.3): when the violator `M` is the content of an activated
    reserved borrow `u` at a visible path of its named binding, one NORM through `u`
    (`Env.ActNormStep`, header kept) leaves `M` normed and invisible at the same pin path; the
    re-check is `Env.activatedBorrow_recheck_norm`. The path is revealable, and the step moves no
    other mutable borrow (`EnvWrite.mutBorrow_kept_or_below`: no spine lies between `u`'s content
    and `M`), so the fresh kill-steps away from `M` are vacuous. -/
theorem Env.exitLiveWalkNorm_actDirect {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} (Ω : Env)
    (hinv : Env.SimInvariantPending D Δ Γ Ω)
    {π : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hget : Ω.bindings[π.pos]? = some (.named x, root))
    {Q : PathElems} {a : Option Lifetime} {τ_p₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} (hπ : π.projs = Q ++ [.loan])
    (hvis : root.VisibleAlong Q)
    (hrK : Read root Q
      (.activatedResBorrow a τ_p₁ β τ_f (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)))
    (hα : α ∈ Ω.hidden) (hαp : α ∉ Env.prot Γ Ω)
    (hdr : BC.SubtypeTF.OnlyDeadRight D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (some α) β τ_p w.toBC τ_f τ_p₁ →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p)
    (hfullM : HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p)
    (hcf : ¬ Ω.curFrame.bindings.length ≤ π.pos →
      Env.CrossNonSubj_m230I Γ Ω ⟨π.pos, Q ++ [.loan]⟩) :
    ∃ Ω₁, Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁ ∧
      (∀ S, Env.ArlDeadRegionProtOn S Γ Ω → Env.ArlDeadRegionProtOn S Γ Ω₁) ∧
      root.RevealableAlong π.projs ∧ ∃ (root₁ v_c : Value),
          Ω₁.bindings[π.pos]? = some (.named x, root₁) ∧
          Read root₁ π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) ∧ root₁.PinAlong π.projs ∧
          ¬ root₁.VisibleAlong π.projs ∧ v_c.toBC = w.toBC ∧
          ∀ (q : Path) (ℓ' : LoanId) (β₀ : Lifetime) (β : Option Lifetime)
            (σ_0 σ : BC.Ty) (u : Value), q ≠ π →
            EnvRead Ω₁ q (.mutBorrow ℓ' β₀ β σ_0 σ u) →
            (¬ ∃ u₀, EnvRead Ω q (.mutBorrow ℓ' β₀ β σ_0 σ u₀) ∧ u.toBC = u₀.toBC) →
            Env.FksAt D Δ Γ Ω₁ q β₀ β σ u := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.activatedResBorrow a τ_p₁ β τ_f (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
  have hwfR := hwfL.bindingsWf _ (List.mem_of_getElem? hget)
  have hQs : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
  have hwfK := Value.WellFormed.read_at_spine hrK hwfR hQs
  have hre := Env.activatedBorrow_recheck_norm hD hhw hget hrK hvis hwfK hα hαp hdr
  have hstep : Env.ActNormStep D Δ Γ π.pos Ω (Ω.update π.pos out) := by
    refine ⟨x, root, out, Q, _, _, _, _, [], ℓ, α₀, some α, τ_p_0, τ_p, w, hget, hQs, hrK, hwK,
      rfl, rfl, hwfK, trivial, .base rfl rfl, .base rfl rfl, ?_, ?_, hre,
      ⟨fun _ => ⟨hfullM,
        fun _ _ _ hPS hSn _ => absurd (List.append_eq_nil_iff.mp hPS.symm).2 hSn,
        .of_noCross fun _ _ _ _ _ _ _ _ hP _ => by simp at hP,
        .of_noCross_m213A fun _ _ _ _ _ _ _ _ hP _ => by simp at hP⟩, hcf⟩, rfl⟩
    · intro P' S y hPS hry _ b hb
      obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp hPS.symm
      cases Read.det hry (.base rfl rfl)
      simp [Value.hardInitLfts] at hb
    · simpa only [Value.alphaAt] using hwfK.2.1
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK rfl rfl
    (.base rfl rfl) (.base rfl rfl)
  rw [← hπ] at hrAll hwAll
  have hget₁ : (Ω.update π.pos out).bindings[π.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π.pos out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hpa₁ : out.PinAlong π.projs := by
    have hvo : out.VisibleAlong Q := (Write.visibleAlong_iff hwK Q (fun e S h => by
      have := congrArg List.length h
      simp at this)).mpr hvis
    rw [hπ]
    exact Value.PinAlong.append_read
      (w := .activatedResBorrow a τ_p₁ β τ_f (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
      (Value.pinAlong_cons.mpr ⟨_, rfl, by simp [Value.PinAlong]⟩)
      (Value.PinAlong.of_visibleAlong hvo) (Write.readback hwK)
  refine ⟨_, .single ⟨π.pos, .inr (.inr (.inl hstep))⟩, ?_, ?_, out, w, hget₁,
    Write.readback hwAll, hpa₁, ?_, rfl, ?_⟩
  · intro S hS
    have hpa₀ : root.PinAlong π.projs := by
      rw [hπ]
      exact Value.PinAlong.append_read
        (w := .activatedResBorrow a τ_p₁ β τ_f (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
        (Value.pinAlong_cons.mpr ⟨_, rfl, by simp [Value.PinAlong]⟩)
        (Value.PinAlong.of_visibleAlong hvis) hrK
    have hwE : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) (Ω.update π.pos out) :=
      .base hl hwAll rfl
    have hrE : EnvRead Ω π (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := .base hl hrAll
    have hAn : ∀ p, p ∈ (Ω.update π.pos out).anchors ↔ p ∈ Ω.anchors :=
      hwE.anchors_iff_of_folds hrE (by simp [Value.folds])
    exact hS.of_sameChildren hl hrAll hpa₀ hwE (fun e => (Value.childAt_mutBorrow_view e).symm)
      (fun e => by
        cases e with
        | deref => rfl
        | var | loan | cycle | bot | field _ | ifThenElse => rfl)
      (fun e => by
        cases e with
        | deref => rfl
        | var | loan | cycle | bot | field _ | ifThenElse => rfl)
      (fun _ _ _ _ _ _ he => by simp at he) (fun _ _ _ _ _ _ he => by cases he)
      (EnvWrite.hctx_eq hwE hrE (by simp [Value.folds]))
      (EnvWrite.hidden_eq hwE hrE (by simp only [Value.hidden])) (Env.prot_congr_perm rfl hAn)
  · rw [hπ]
    exact (Read.revealableAlong_append hrK [.loan]).mpr
      ⟨hvis.revealable, by simp [Value.RevealableAlong]⟩
  · intro hv
    rw [hπ] at hv
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp
      (Value.visibleAlong_append_read hv (Write.readback hwK))
    simp [Value.visibleChildAt] at hd
  · intro q ℓ' β₀ β' σ_0 σ u hq hr hnk
    exfalso
    obtain ⟨-, S, S', hSne, hproj, hq'⟩ := EnvWrite.mutBorrow_kept_or_below (.base hl hwAll rfl)
      hl hrAll (fun e => Value.childAt_mutBorrow_view e) hπ hrK
      (Value.actStored_contentContainer (u := .activatedResBorrow a τ_p₁ β τ_f
        (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)) rfl w).1 hr hq hnk
    have hlen := congrArg List.length hproj
    rw [hπ, hq'] at hlen
    have hS := List.length_pos_of_ne_nil hSne
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega

/-- Proof-only: **the violator of the region walk** (the hypotheses of `Env.exitLiveWalkNorm`):
    a live mutable borrow `M` at a pin path `π` of a named binding, pinnable for its hidden
    unprotected initial lifetime, with a hidden unprotected view, not visible. -/
structure Env.WalkViolator (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (E : String → Prop)
    (S : String → Prop) (Fz : Finset Lifetime) (Ω : Env) (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value) : Prop where
  inv : Env.SimInvariantPending D Δ Γ Ω
  pre : Env.EndPinPremises D Δ Γ Ω
  endable : Env.ExitEndable D Δ Γ E Ω
  dead : Env.ExitDeadPinned Γ Ω
  outerDead : Env.ExitOuterDeadPinned Γ Ω
  get : Ω.bindings[π.pos]? = some (.named x, root)
  read : Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)
  pinAlong : root.PinAlong π.projs
  pinnable : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs
  init_hidden : α₀ ∈ Ω.hidden
  view_hidden : α ∈ Ω.hidden
  view_unprot : α ∉ Env.prot Γ Ω
  init_unprot : α₀ ∉ Env.prot Γ Ω
  not_visible : ¬ root.VisibleAlong π.projs
  arl : Env.ArlDeadRegionProtOn S Γ Ω
  /-- No strict prefix of `π` in the same binding is a violator (`Env.ExitLiveTop`, round 28). -/
  top : Env.ExitLiveTop Γ Ω π
  /-- Round m12–m13 (`reports/bc3-atk-r2p.md` §3.1 (i)): the names `Fz` (instantiated by B8 with
      the hidden lifetimes frozen-reached at the End's entry, `Env.outerProt_exit`) are
      protected. -/
  entryProt : ∀ a ∈ Fz, a ∈ Ω.hidden → a ∈ Env.prot Γ Ω
  /-- Round m30: the dead half of `outer_prot_forms` at the walk's state (from the exit
      recursion's final kit, `hkh`). -/
  outerProtForms : Env.OuterProtForms D Δ Γ Ω
  /-- Round m146D (round R1 of `reports/bc3-wI-m143.md`): OSV at the walk's state, asserted at the
      exit pass's start by the row `outerStruct_m146D` (deleted in round m151D: OSV now comes from the stored conjunct `outer_anchor`) (FALSE bare,
      TRUE-argued at reachable states) and kept along the pass (`ExitOSV.lean`). -/
  osv : Env.OuterStructViews_m146D Γ Ω
  /-- Round m205B (plan 7c′ step E): the current frame's anchor form at the walk's state, for the
      roots not named in `E` (`Env.CurAnchHard_m205B`; from the third `…IfHard` premise of the
      relaxed End, `Env.CurAnchIfHard_m201I`, transported along the End run and the walk, round m211B: `Env.curAnchStepF_run_m211B`,
      `Env.PostWalkStep.curAnchHard_m211B`). -/
  curAnch : Env.CurAnchHard_m205B Γ E Ω
  /-- Round m398A (`reports/bc3-wA-m398.md`): the stored clause `outer_mb_syn` at the walk's
      state (the exit pass carries it, `end_pins_exit_carry_with`; the live step's contract
      `Env.ExitLiveStepCarryE_m115I` passes it to the walk). With it an OUTER violator lies in
      activated content (`Env.WalkViolator.outerArl_m372B`). -/
  outerMbSyn : Env.OuterMbSyn_m353I Γ Ω

/-- **An outer violator is in activated content under `outer_mb_syn`** (round m372B,
    `reports/bc3-wB-m372.md`; the positive form of `Env.WalkViolator.outerMbSyn_false_m353I`):
    `α₀` is hidden (so not frozen) and unprotected (so not frozen-reached), the pin path is a
    folded spine and the pinnable path lies inside no fold hiding `α₀`'s chain. -/
theorem Env.WalkViolator.outerArl_m372B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w)
    (hout : Ω.OutsideCurFrame π) (hB : Env.OuterMbSyn_m353I Γ Ω) :
    root.InArlArbContent π.projs := by
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  rcases hB π.pos x root π.projs ℓ α₀ (some α) τ_p_0 τ_p w hout hv.get hv.read
      (hhw.hidden_not_frozen_m147D α₀ hv.init_hidden)
      (fun hf => hv.init_unprot (Env.frz_subset_prot Γ Ω hf)) with h | h | h
  · exact absurd (Value.PinAlong.foldedSpine _ hv.pinAlong) h
  · exact h
  · exact absurd (Value.InsideFoldedHidingChainAlong.toEnv hv.get h)
      (Value.PinnableAlong.not_insideFoldedHidingChain hv.get hv.pinnable)

/-- **Every mutable-borrow view is live or hidden** (`reports/bc3-atk-arl.md` C10, kernel-checked
    as `AtkArlScratch2.viewLiveOrHidden`): in a well-formed-and-live environment, a mutable borrow
    read anywhere (any frame) with view `some b` has `b` live in `Γ` or hidden. -/
theorem Env.WellFormedAndLive.viewLiveOrHidden_exitLive {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead)
    {π : Path} {ℓ : LoanId} {β₀ b : Lifetime} {σ_0 σ : BC.Ty} {u : Value}
    (hr : EnvRead Ω π (.mutBorrow ℓ β₀ (some b) σ_0 σ u)) : b ∈ Γ.live ∨ b ∈ Ω.hidden := by
  have h := hwf.allLive_read_hctx hr
  simp only [Value.AllValidLifetimes] at h
  exact (Env.hctx_live_mem_iff Γ Ω b).mp (BC.LftValid_some.mp h.2.1)

/-- A pin path of a named binding of a well-formed environment is pinnable for `β₀` or lies inside
    a folded value hiding `β₀` or a lifetime of its chain: the other blockers
    (`Env.notPinnable_cases`) are not nodes of a pin path. -/
theorem Env.pinAlong_pinnable_or_ifhc_m230I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad) {q : Path} {x : String}
    {root t : Value} (hget : Ω.bindings[q.pos]? = some (.named x, root))
    (hr : Read root q.projs t) (hpa : root.PinAlong q.projs) (β₀ : Lifetime) :
    root.PinnableAlong (fun η => η = β₀ ∨ η ∈ Ω.chain β₀) q.projs ∨
      Ω.InsideFoldedHidingChain q β₀ := by
  by_cases hp : Ω.PinnablePath β₀ q
  · obtain ⟨x', root', hget', hal⟩ := hp
    rw [hget] at hget'
    cases hget'
    exact .inl hal
  by_cases hi : Ω.InsideFoldedHidingChain q β₀
  · exact .inr hi
  exfalso
  obtain ⟨P₁, e, P₂, u, c, hπ, hu, hc, -, hcase⟩ := Env.notPinnable_cases hwf hget hr hp hi
  rw [hπ] at hpa
  have hpu : u.PinAlong (e :: P₂) := hpa.append_left hu
  obtain ⟨c', hc', -⟩ := Value.pinAlong_cons.mp hpu
  rcases hcase with ⟨τ, rfl⟩ | ⟨ℓ, a, β, t0, t1, t2, rfl⟩ | ⟨ℓ, A, a, t0, t1, t2, t3, rfl⟩ |
    ⟨vis, ℓ, A, b0, b, tf, ts, rfl⟩ | ⟨a0, a, tf, ts, rfl⟩ |
    ⟨ℓ, a0, a, tp, vis, b0, b, tf, ts, rfl⟩ | ⟨a, t0, t1, t2, t3, rfl⟩ | ⟨a, t0, t1, rfl⟩
  · simp [Value.pinChildAt] at hc'
  · simp [Value.pinChildAt] at hc'
  · simp [Value.pinChildAt] at hc'
  · simp [Value.pinChildAt] at hc'
  · simp [Value.pinChildAt] at hc'
  · simp [Value.pinChildAt] at hc'
  · simp [Value.pinChildAt] at hc'
  · simp [Value.pinChildAt] at hc'

/-- **Q-CUR (a).** A mutable borrow `Y` read at a strict prefix `P₁` of a walk violator's path, in
    the current frame, with a hidden initial lifetime `β₀`: `β₀` is protected, or `Y` lies inside a
    folded value hiding `β₀` or a lifetime of its chain. No hypothesis on the shape of the path
    (a loan spine below an activated node, a fold field, …): only that it is a prefix of the
    violator's pin path. -/
theorem Env.WalkViolator.crossed_prot_or_ifhc_m230I {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E S' : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path}
    {x : String} {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S' Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {P₁ S : PathElems}
    (hπ : π.projs = P₁ ++ S) (hS : S ≠ []) {ℓ' : LoanId} {β₀ : Lifetime}
    {β' : Option Lifetime} {σ_0 σ : BC.Ty} {u₀ : Value}
    (hcr : Read root P₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀)) (hcur : ¬ Ω.OutsideCurFrame π)
    (hβ₀ : β₀ ∈ Ω.hidden) :
    β₀ ∈ Env.prot Γ Ω ∨ Ω.InsideFoldedHidingChain ⟨π.pos, P₁⟩ β₀ := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hpa : root.PinAlong P₁ := by
    have h := hv.pinAlong
    rw [hπ] at h
    exact Value.PinAlong.prefix h
  rcases Env.pinAlong_pinnable_or_ifhc_m230I hwfL.toWellFormed (q := ⟨π.pos, P₁⟩) hv.get hcr hpa
    β₀ with hal | hi
  swap
  · exact .inr hi
  refine .inl ?_
  by_contra hβ₀p
  have hcur' : ¬ Ω.OutsideCurFrame ⟨π.pos, P₁⟩ := hcur
  cases β' with
  | none =>
      exact hβ₀p (hv.dead ⟨π.pos, P₁⟩ x root ℓ' β₀ σ_0 σ u₀ hv.get hcr hpa (.inr hal) hcur' hβ₀)
  | some b =>
      have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hv.get]
      have hold : EnvRead Ω ⟨π.pos, P₁⟩ (.mutBorrow ℓ' β₀ (some b) σ_0 σ u₀) := .base hl hcr
      have hleb := hwfL.toWellFormed.view_le_init hold
      by_cases hbl : b ∈ Γ.live
      · exact hβ₀p (Env.prot_of_liveLe hhw hbl hβ₀ hleb)
      by_cases hbp : b ∈ Env.prot Γ Ω
      · exact hβ₀p (Env.prot_of_protLe hhw hbp hβ₀ hleb)
      have hbh : b ∈ Ω.hidden := (hwfL.viewLiveOrHidden_exitLive hold).resolve_left hbl
      exact hv.top P₁ S hπ hS ⟨x, root, ℓ', β₀, b, σ_0, σ, u₀, hv.get, hcr, hpa, hal, hβ₀, hbh,
        hbp, hβ₀p⟩

/-- **Q-CUR (a), as a kill-step fact**: the `frozen_kill_steps` clauses hold vacuously, in any
    environment `Ω'` with the same hidden lifetimes, protection, current frame and at least the
    chain exemptions of `Ω` at the position, at a borrow crossed strictly above a current-frame
    walk violator. -/
theorem Env.WalkViolator.crossed_fksAt_m230I {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E S' : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path}
    {x : String} {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S' Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {P₁ S : PathElems}
    (hπ : π.projs = P₁ ++ S) (hS : S ≠ []) {ℓ' : LoanId} {β₀ : Lifetime}
    {β' : Option Lifetime} {σ_0 σ : BC.Ty} {u₀ : Value}
    (hcr : Read root P₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀)) (hcur : ¬ Ω.OutsideCurFrame π)
    {Ω' : Env} (hh : Ω'.hidden = Ω.hidden) (hP : Env.prot Γ Ω' = Env.prot Γ Ω)
    (hcf : Ω'.OutsideCurFrame ⟨π.pos, P₁⟩ → Ω.OutsideCurFrame ⟨π.pos, P₁⟩)
    (hifhc : Ω.InsideFoldedHidingChain ⟨π.pos, P₁⟩ β₀ →
      Ω'.InsideFoldedHidingChain ⟨π.pos, P₁⟩ β₀) (σ' : BC.Ty) (u : Value) :
    Env.FksAt D Δ Γ Ω' ⟨π.pos, P₁⟩ β₀ β' σ' u := by
  have hcur' : ¬ Ω.OutsideCurFrame ⟨π.pos, P₁⟩ := hcur
  refine ⟨fun _ hsub hni => ?_, fun _ _ _ hout => absurd (hcf hout) hcur'⟩
  exfalso
  rcases hsub with hhu | ⟨hout, -⟩
  · rw [hh, hP] at hhu
    obtain ⟨hβ₀h, hβ₀p⟩ := Finset.mem_sdiff.mp hhu
    rcases hv.crossed_prot_or_ifhc_m230I hπ hS hcr hcur (List.mem_toFinset.mp hβ₀h) with h | h
    · exact hβ₀p h
    · exact hni (hifhc h)
  · exact hcur' (hcf hout)


/-- **Q-CUR (a) as (CF)**: every write position at a prefix of a current-frame walk violator's
    path (the violator's own position included) has (CF). -/
theorem Env.WalkViolator.crossNonSubj_m230I {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E S' : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path}
    {x : String} {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S' Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w)
    (hcur : ¬ Ω.OutsideCurFrame π) {P₁ S₁ : PathElems} (hπ : π.projs = P₁ ++ S₁) :
    Env.CrossNonSubj_m230I Γ Ω ⟨π.pos, P₁⟩ := by
  intro q S ℓ' β₀ β' σ_0 σ u₀ hq hS hr hβ₀ hβ₀p
  obtain ⟨qp, qs⟩ := q
  have hpos : π.pos = qp := congrArg Path.pos hq
  have hprj : P₁ = qs ++ S := congrArg Path.projs hq
  subst hpos
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hv.get]
  have hrq : Read root qs (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) := by
    cases hr with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  have hπ' : π.projs = qs ++ (S ++ S₁) := by rw [hπ, hprj, List.append_assoc]
  have hne : S ++ S₁ ≠ [] := fun h => hS (And.left (List.append_eq_nil_iff.mp h))
  rcases hv.crossed_prot_or_ifhc_m230I hπ' hne hrq hcur hβ₀ with h | h
  · exact absurd h hβ₀p
  · exact h


/-- (CF) at a prefix of a violator's path, in the form the producers' current-frame clause asks
    (round m233A). -/
theorem Env.WalkViolator.crossNonSubjCur_m233A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E S' : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path}
    {x : String} {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S' Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {P₁ S₁ : PathElems}
    (hπ : π.projs = P₁ ++ S₁) :
    ¬ Ω.curFrame.bindings.length ≤ π.pos → Env.CrossNonSubj_m230I Γ Ω ⟨π.pos, P₁⟩ :=
  fun hcur => hv.crossNonSubj_m230I hcur hπ

/-- **OSV excludes an outer-frame violator of walk branch (b)** (m143's
    `Env.WalkViolator.not_outer_arlStruct_m143I`, kernel-checked in `Tests/M143IOSVScratch.lean`;
    ported, OSV now read from the walk's own field): a violator below the fake loan of a visible
    activated reserved loan at a structural path has its hidden initial lifetime frozen-reached,
    hence protected, against `init_unprot`. -/
theorem Env.WalkViolator.not_outer_arlStruct_m146D {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) : ¬ Ω.OutsideCurFrame π := by
  intro hout
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hr₂⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  exact hv.init_unprot (Env.frz_subset_prot Γ Ω
    (hv.osv π.pos x root Q R a τ_p₁ τ_c₁ β τ_f γ v ℓ α₀ (some α) τ_p_0 τ_p w hout hv.get hvis hrK
      hR hr₂ ⟨x, root, hv.get, by
        have h := hv.pinnable
        rw [hπ] at h
        exact h⟩ hv.init_hidden))

/-- **In an outer frame every gap-form producer has the KEPT form** (round m209C, kernel-checked
    in `Tests/M209CStatementsScratch.lean`; ported in round m213A, round G0 of
    `reports/bc3-wC-m209.md`): the producers of the former gap disjunct of `Env.ExitWrapStepAct` and
    of the crossing clause of `Env.ActNormStep` all have the walk's violator at a STRUCTURAL path
    `R` of the given-back value of an activated reserved loan (`hπ`, `hrK`, `hR`), and supply
    `Env.CrossVisible_m100A` (`hvx`: the anchor is visible as soon as a borrow is crossed). A
    crossing then makes the violator an outer-frame violator of walk branch (b), which OSV excludes
    (`Env.WalkViolator.not_outer_arlStruct_m146D`). So in an outer frame nothing is crossed, and the
    kept form holds for every class and every context. -/
theorem Env.WalkViolator.actCrossKept_outer_m209C {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path}
    {x : String} {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) {c' : Value} {P : PathElems}
    (hvx : Env.CrossVisible_m100A root Q (.fakeMutLoan γ v) P)
    (ho : Ω.curFrame.bindings.length ≤ π.pos) (Ξ : BC.LftCtx)
    (T : Lifetime → Option Lifetime → Prop) :
    Env.ActCrossKeptT_m131A D Δ Ξ T (.fakeMutLoan γ v) c' P := by
  intro P₁ P₂ ℓ' β₀ β' σ_0 σ u u' hP hr _ _
  exact absurd ho (hv.not_outer_arlStruct_m146D hπ (hvx ⟨P₁, P₂, ℓ', β₀, β', σ_0, σ, u, hP, hr⟩)
    hrK hR)

/-- An outer position of the target of an update of one binding is an outer position of the
    source (`Env.update` keeps the current frame's length). -/
theorem Env.OutsideCurFrame.of_update_m146D {Ω : Env} {i : Nat} {out : Value} {q : Path}
    (h : (Ω.update i out).OutsideCurFrame q) : Ω.OutsideCurFrame q := by
  unfold Env.OutsideCurFrame at h ⊢
  rw [Env.curFrame_bindings_length_update] at h
  exact h

/-- Proof-only: **the outcome of the region walk** (the conclusion of `Env.exitLiveWalkNorm`):
    a cascade, then `M` normed at a revealable pin path, or some violator dead at its pin path, or
    a terminal WRAP, or a demotion, or (round 21) a WRAP-V (`Env.ExitWrapVStep`), or (round m3,
    W-DR) a WRAP-DR (round m25: gated, `Env.ExitWrapDRStepG`), with the fresh
    kill-steps. Round 41 (PIN-E): the dead borrow of the second outcome is pinnable for its hidden
    unprotected initial lifetime, or comes with its pin premise. -/
def Env.WalkOutcome (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (π : Path)
    (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) :
    Prop :=
  ∃ Ω₁, Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁ ∧
    (∀ S, Env.ArlDeadRegionProtOn S Γ Ω → Env.ArlDeadRegionProtOn S Γ Ω₁) ∧
    ((root.RevealableAlong π.projs ∧ ∃ (root₁ v_c : Value),
        Ω₁.bindings[π.pos]? = some (.named x, root₁) ∧
        Read root₁ π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) ∧ root₁.PinAlong π.projs ∧
        ¬ root₁.VisibleAlong π.projs ∧ v_c.toBC = w.toBC ∧
        ∀ (q : Path) (ℓ' : LoanId) (β₀ : Lifetime) (β : Option Lifetime)
          (σ_0 σ : BC.Ty) (u : Value), q ≠ π →
          EnvRead Ω₁ q (.mutBorrow ℓ' β₀ β σ_0 σ u) →
          (¬ ∃ u₀, EnvRead Ω q (.mutBorrow ℓ' β₀ β σ_0 σ u₀) ∧ u.toBC = u₀.toBC) →
          Env.FksAt D Δ Γ Ω₁ q β₀ β σ u) ∨
      (Env.FksFresh D Δ Γ Ω Ω₁ ∧
        ∃ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
          (τ_p_0 τ_p : BC.Ty) (v_c : Value),
          Ω₁.bindings[π.pos]? = some (.named x, root) ∧
          Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) ∧ root.PinAlong π.projs ∧
          ¬ root.VisibleAlong π.projs ∧
          ((α₀ ∈ Ω₁.hidden ∧ α₀ ∉ Env.prot Γ Ω₁ ∧ ¬ Ω₁.InsideFoldedHidingChain π α₀) ∨
            BC.Subtype D Δ.toBC (Env.hctx Γ Ω₁) ∅ v_c.toBC τ_p)) ∨
      (Env.FksFresh D Δ Γ Ω Ω₁ ∧
        ∃ Ω₂, Env.ExitWrapStep D Δ Γ Ω₁ Ω₂ ∧ Env.FksFresh D Δ Γ Ω₁ Ω₂) ∨
      (Env.FksFresh D Δ Γ Ω Ω₁ ∧ Ω₁.rlTrueCount < Ω.rlTrueCount) ∨
      (Env.FksFresh D Δ Γ Ω Ω₁ ∧ ∃ Ω₂, Env.ExitWrapVStep D Δ Γ Ω₁ Ω₂) ∨
      (Env.FksFresh D Δ Γ Ω Ω₁ ∧ ∃ Ω₂, Env.ExitWrapDRStepG D Δ Γ Ω₁ Ω₂))

/-- **A W-DR step writes a dead wrap** (round m280A): the write position of the step's own data. -/
theorem Env.ExitWrapDRStep.deadWrapWrite_m280A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitWrapDRStep D Δ Γ Ω Ω') :
    ∃ (π : Path) (n d : Value), EnvRead Ω π n ∧ EnvWrite Ω π d Ω' ∧ d.DeadWrapOf n := by
  rcases h with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, d, hget, -, hrK, hwK, hs, hc, -, -,
      hrM, hdw, hwP, -, -, -, -, -, -, -, rfl⟩ |
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', m, d, hget, -, hrK, hwK,
      -, -, hrM, hdw, hwP, -, -, -, -, -, -, -, rfl⟩
  · have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
    exact ⟨⟨i, Q ++ .loan :: P⟩, n, d, .base hl hrAll, .base hl hwAll rfl, hdw⟩
  · have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
    have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
    have hwK₁ : Write (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) (.field k :: P) d
        (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) :=
      .fieldAdt rfl hget' rfl rfl hwP
    exact ⟨⟨i, Q ++ .field k :: P⟩, m, d, .base hl (hrK.append (.fieldAdt rfl hget' rfl hrM)),
      .base hl (Write.append hrK hwK₁ hwK) rfl, hdw⟩

/-- Proof-only (round m280A): **an ungated W-DR step at the violator's binding in an outer
    frame** — the restatement, at its use, of the former row `Env.ExitWrapDROpen.ungated` (deleted):
    the violator's path `π` is outside the current frame and some W-DR step writing the binding
    `π.pos` fails its good-header gate. The walk's dispatchers route this case to the residue of
    its class (the in-fold activated reserved loan: `Env.ActOtherOpen.rnfWrapOther`; the fold
    field: `Env.exitLiveWalk_folded_descRes_m250A`), and only when a mutable borrow is crossed on
    the violator's path below the container (`Env.WdrOuterOK_m280A`). -/
def Env.WdrUngatedOuter_m280A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (π : Path) : Prop :=
  Ω.OutsideCurFrame π ∧ ∃ out, Env.ExitWrapDRStep D Δ Γ Ω (Ω.update π.pos out) ∧
    ¬ Env.ExitWrapDRGate D Δ Γ Ω (Ω.update π.pos out)

/-- Proof-only (round m280A): **what a W-DR site of the walk needs in an outer frame**: the path
    `P` in the container's child `c` (the rest of the violator's path below the container) crosses
    no mutable borrow, or no W-DR step at the violator's binding is ungated. -/
def Env.WdrOuterOK_m280A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (π : Path)
    (c : Value) (P : PathElems) : Prop :=
  Ω.OutsideCurFrame π → Value.NoMbCross_m280A c P ∨ ¬ Env.WdrUngatedOuter_m280A D Δ Γ Ω π

/-- In the current frame the clause is vacuous. -/
theorem Env.WdrOuterOK_m280A.of_cur {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π : Path} {c : Value} {P : PathElems} (h : ¬ Ω.OutsideCurFrame π) :
    Env.WdrOuterOK_m280A D Δ Γ Ω π c P :=
  fun ho => absurd ho h

/-- No crossing gives the clause. -/
theorem Env.WdrOuterOK_m280A.of_noCross {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {π : Path} {c : Value} {P : PathElems} (h : Value.NoMbCross_m280A c P ∨ ¬ Ω.OutsideCurFrame π) :
    Env.WdrOuterOK_m280A D Δ Γ Ω π c P :=
  fun ho => .inl (h.resolve_right (not_not_intro ho))

/-- The clause at another container path whose no-crossing follows. -/
theorem Env.WdrOuterOK_m280A.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π : Path} {c c' : Value} {P P' : PathElems} (h : Env.WdrOuterOK_m280A D Δ Γ Ω π c P)
    (himp : Value.NoMbCross_m280A c P → Value.NoMbCross_m280A c' P') :
    Env.WdrOuterOK_m280A D Δ Γ Ω π c' P' :=
  fun ho => (h ho).imp himp id

/-- **The clause gives the gate in an outer frame** for a step at the violator's binding whose
    gate follows from no crossing (the producers' second output). -/
theorem Env.WdrOuterOK_m280A.gate {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π : Path} {c : Value} {P : PathElems} (h : Env.WdrOuterOK_m280A D Δ Γ Ω π c P) {out : Value}
    (hstep : Env.ExitWrapDRStep D Δ Γ Ω (Ω.update π.pos out))
    (hg : Value.NoMbCross_m280A c P → Env.ExitWrapDRGate D Δ Γ Ω (Ω.update π.pos out)) :
    Ω.OutsideCurFrame π → Env.ExitWrapDRGate D Δ Γ Ω (Ω.update π.pos out) := by
  intro ho
  rcases h ho with hnc | hng
  · exact hg hnc
  · by_contra hn
    exact hng ⟨ho, out, hstep, hn⟩

/-- The clause outside the routed case "crossing and ungated". -/
theorem Env.WdrOuterOK_m280A.of_not {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π : Path} {c : Value} {P : PathElems}
    (h : ¬ (¬ Value.NoMbCross_m280A c P ∧ Env.WdrUngatedOuter_m280A D Δ Γ Ω π)) :
    Env.WdrOuterOK_m280A D Δ Γ Ω π c P := by
  intro _
  by_cases hnc : Value.NoMbCross_m280A c P
  · exact .inl hnc
  · exact .inr fun hU => h ⟨hnc, hU⟩

/-- **A WRAP-DR step is a walk outcome** (round m25): the gated step is the sixth outcome. Round
    m243A (CUR-5): the frame split `Env.ExitWrapDRStep.gateOrCur_m243A` first — a current-frame step
    with (CF) at its position (recorded by the producers from the violator) is the sixth outcome
    without the gate. Round m280A: the step writes the violator's binding (`π.pos`), and the caller
    supplies the gate in an outer frame (`hog`); the former row `Env.ExitWrapDROpen.ungated` (an
    outer-frame step with a failing gate, with no violator, path or frame premise) and its residue
    lemma `Env.ExitWrapDROpen.residue_TODO` are deleted. Every caller discharges `hog`: OSV (a visible
    activated anchor has no outer-frame violator), no crossing (the producers' gate, e.g.
    `Env.ExitWrapDRGate.of_noCross_m280A`), or `Env.WdrOuterOK_m280A` from its dispatcher. -/
theorem Env.walkOutcome_wdr {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {π : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hinv : Env.SimInvariantPending D Δ Γ Ω) {out : Value}
    (hstep : Env.ExitWrapDRStep D Δ Γ Ω (Ω.update π.pos out))
    (hog : Ω.OutsideCurFrame π → Env.ExitWrapDRGate D Δ Γ Ω (Ω.update π.pos out)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  rcases hstep.gateOrCur_m243A hinv with hg | hcw | hout
  · exact ⟨Ω, .refl, fun _ h => h,
      .inr (.inr (.inr (.inr (.inr ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep, .inl hg⟩))))⟩
  · exact ⟨Ω, .refl, fun _ h => h,
      .inr (.inr (.inr (.inr (.inr ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep, .inr hcw⟩))))⟩
  obtain ⟨π', n, d, hr, hw, hdw⟩ := hstep.deadWrapWrite_m280A
  have ho := hout π' n d hr hw hdw
  unfold Env.OutsideCurFrame at ho
  rw [EnvWrite.deadWrap_pos_m243A hr hw hdw] at ho
  exact ⟨Ω, .refl, fun _ h => h,
    .inr (.inr (.inr (.inr (.inr ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep, .inl (hog ho)⟩))))⟩

/-- Proof-only: **the mechanized fold-field WRAP shape** of walk branch (a)
    (`Env.exitLiveWalk_folded`): the folded value has a header, `M`'s path `P'` in the field `k`
    is structural and crosses no mutable borrow, and the declared field type has `⊥ A` at the
    image of a prefix `P₁` of `P'` (at `M` itself, or above it). -/
def Env.FoldWrapShape (D : BC.DeclCtx) (T : String) (n : Nat) (hdr : Option AdtHeader)
    (τs : List BC.Ty) (ηs : List Lifetime) (k : Nat) (c : Value) (P' : PathElems) : Prop :=
  ∃ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (T_d : BC.TypeDecl) (A : BC.Ty)
    (P₁ P₂ : PathElems),
    hdr = some (αs, θ₀) ∧ D.HasTypeDecl T T_d ∧ c.StructAlong P' ∧
    (∀ R₁ S, P' = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read c R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) ∧
    P' = P₁ ++ P₂ ∧
    ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P₁) (.bot A)

/-- Proof-only: **the direct NORM shape of walk branch (a)** (`Env.exitLiveWalk_foldedDirect`): the
    violator is the field `k` itself of a folded value with a header at a path `Q` with a
    hidden-free index, and the declared field type is a mutable-borrow type
    `&β' mut (τ'_p | τ'_c)` whose region is dead in `Γ^Ω`, or live and either not hidden or one of
    the folded value's own hidden lifetimes; `Q` is revealable (round 15; round 14: visible), or
    (round m33) the field type's dead clause `τ'_c ≤ τ'_p` holds in `Γ^Ω` (a good header). -/
def Env.FoldDirectNormShape (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (T : String) (n : Nat) (hdr : Option AdtHeader)
    (τs : List BC.Ty) (ηs : List Lifetime) (k : Nat) (P' : PathElems) : Prop :=
  P' = [] ∧
    (∀ γ, some γ ∈ Value.alphaAt (Env.hctx Γ Ω) ∅ root Q → γ ∉ Ω.hidden.toFinset) ∧
    ∃ (αs : List (Option Lifetime)) (θ₀ : BC.Ty), hdr = some (αs, θ₀) ∧
      ∃ (T_d : BC.TypeDecl), D.HasTypeDecl T T_d ∧
        ∃ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (β' : Option Lifetime)
          (τ'_p τ'_c : BC.Ty),
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] = .mutBorrow β' τ'_p τ'_c ∧
          (BC.LftDead (Env.hctx Γ Ω) β' ∨ ∃ b, β' = some b ∧ (b ∈ Ω.hidden → b ∈ ηs)) ∧
          (root.RevealableAlong Q ∨ BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ'_c τ'_p)

/-- Proof-only (round m8): **a Dead-Right crossing of a folded field's typing along a structural
    prefix of the violator's path** — the field `k` of the folded value `K` (header
    `(αs, θ₀)`, declaration `T_d`) holds `c`; along a structural prefix `R₁` of `M`'s path `P'` in
    `c` (possibly `M` itself, `R₁ = P'' ++ [deref]`), a mutable borrow is related to the declared
    field type only by Subtype-MutableBorrow-Dead-Right (`BC.SubtypeTF.DeadRightAlong`). -/
def Env.FoldDRCrossing (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (Q : PathElems) (T : String) (n : Nat) (hdr : Option AdtHeader) (τs : List BC.Ty)
    (ηs : List Lifetime) (k : Nat) (c : Value) (P' : PathElems) : Prop :=
  ∃ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (T_d : BC.TypeDecl) (R₁ R₂ : PathElems),
    hdr = some (αs, θ₀) ∧ D.HasTypeDecl T T_d ∧ P' = R₁ ++ R₂ ∧ c.StructAlong R₁ ∧
    ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        c.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS R₁)

/-- Proof-only (round m189A, ENCL-WRAP; the End-exit twin of the fold pass's zero-crossing
    selection `Env.WrapSelect_m171C` / `Value.ZeroCross_m171C`): **a zero-crossing fold-field WRAP
    candidate at ANY folded value on the violator's path** `P` (not only the last hidden one, as
    `Env.FoldWrapShape` / `Env.ActFoldWrapShape`). A folded value with a header is read at the prefix
    `Q_K` of `P`; `P` enters its field `k` and continues along a structural path `P₁` crossing no
    mutable borrow strictly, to a node `c₀` without hard initial lifetime; the declared field type
    has `⊥ A` at the image of `P₁`. The rest `P₂` of `P` below `c₀` is arbitrary (other folds,
    crossed mutable borrows, activated nodes): the WRAP of `c₀` touches nothing below it and
    crosses nothing above it in the field. Crate KFF-P (`reports/bc3-wI-m184.md` Checkpoint 3b):
    `Q_K` the enclosing fold `K'`, `P₁ = []`, `c₀` its whole field (a box). -/
def Env.FoldEnclWrapCand_m189A (D : BC.DeclCtx) (root : Value) (P : PathElems) : Prop :=
  ∃ (Q_K : PathElems) (k : Nat) (P₁ P₂ : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (c c₀ : Value) (T_d : BC.TypeDecl)
    (A : BC.Ty),
    P = Q_K ++ .field k :: (P₁ ++ P₂) ∧
    Read root Q_K (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some c ∧
    c.StructAlong P₁ ∧
    (∀ R₁ S, P₁ = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read c R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) ∧
    Read c P₁ c₀ ∧ c₀.hardInitLfts = ∅ ∧ D.HasTypeDecl T T_d ∧
    ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P₁) (.bot A)

/-- **A current-frame (R) candidate of a fold field is a terminal WRAP** (round m247A, CUR-4 of
    `reports/bc3-wI-m230.md`; the field twin of `Env.ExitWrapStepAct.of_candR_cur_m230I`): the
    current-frame crossing arm `Env.ExitWrapStepFieldC_m230I`, with the wrapped node's
    well-formedness read off the folded field along its structural path. -/
theorem Env.ExitWrapStepFieldC_m230I.of_candR_m247A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String}
    {root out : Value} {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {k : Nat} (hk : k < vs.length) {P : PathElems} {c : Value} {τ_b : BC.Ty}
    {f' : Value} (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ) out)
    (hcand : Env.FoldWrapCandR_m230I D Δ Γ Ω root Q T n αs τs ηs ζ k vs[k] P c τ_b f')
    (hcur : ¬ Ω.curFrame.bindings.length ≤ i)
    (hmb : ∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value),
      Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ PathElem.bot ∉ R ∧ c.NoVmlAlong R)
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .field k :: P⟩) :
    Env.ExitWrapStepFieldC_m230I D Δ Γ Ω (Ω.update i out) := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨hwff, -⟩ := hwfK.foldedField hk
  have hcand₀ := hcand
  obtain ⟨hP, hrc, -⟩ := hcand₀
  have hPs : vs[k].FoldedSpineAlong P := Value.LoanSpineAlong.foldedSpine (act := false) P hP
  exact ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', hget, hcur, hQ,
    hrK, hwK, hwfK, hcand, Value.WellFormed.read_at_spine hrc hwff hPs, hmb, hcf, rfl⟩

/-- **The fresh kill-steps of a fold-field WRAP whose crossed borrows owe nothing** (round m247A;
    the field twin of `Env.fksFresh_actWrapCross_m230I`): the borrows below the new `⊥` by the
    position transport, the crossed ones by `hcross`. -/
theorem Env.fksFresh_fieldWrapCross_m247A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {x : String} {root out : Value} {Q : PathElems} {T : String} {n : Nat}
    {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {P : PathElems}
    {c f' : Value} {τ_b : BC.Ty}
    (hfks : ∀ (q : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Env.FksAt D Δ Γ Ω q α₀ α τ_p w)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hanc : (Ω.update i out).anchors = Ω.anchors)
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hrK : Read root Q (.adt T n false hdr τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false hdr τs (vs.set k f') ηs ζ φ) out)
    (hrc : Read vs[k] P c) (hwP : Write vs[k] P (.bot (some c) τ_b) f')
    (hcross : ∀ (S' S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β' : Option Lifetime)
      (σ_0 σ : BC.Ty) (u₀ w : Value), P = S' ++ S → S ≠ [] →
      Read root (Q ++ .field k :: S') (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) →
      Env.FksAt D Δ Γ (Ω.update i out) ⟨i, Q ++ .field k :: S'⟩ β₀ β' σ w) :
    Env.FksFresh D Δ Γ Ω (Ω.update i out) := by
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hhid]) fun q => by rw [hanc]
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hk
  have hwAll : Write root (Q ++ .field k :: P) (.bot (some c) τ_b) out :=
    Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK
  have hrAll : Read root (Q ++ .field k :: P) c :=
    hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrc⟩)
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hctK : (Value.adt T n false hdr τs vs ηs ζ φ).IsContentContainer := trivial
  have hwE : EnvWrite Ω ⟨i, Q ++ .field k :: P⟩ (.bot (some c) τ_b) (Ω.update i out) :=
    .base hl hwAll rfl
  have hnvπ : ¬ Ω.VisiblePath ⟨i, Q ++ .field k :: P⟩ := by
    rintro ⟨x', v', hv', hvis'⟩
    change Ω.bindings[i]? = some (.named x', v') at hv'
    rw [hget] at hv'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvis' hrK)
    simp [Value.visibleChildAt] at hd
  intro q ℓ' β₀ β' σ_0 σ w hr hnk
  rcases EnvWrite.mutBorrow_notKept_cases hwE hl (Q := Q) (e₀ := .field k) (P := P) rfl hrK hctK
      hr hnk with ⟨S, rfl, hn⟩ | ⟨hqpos, ⟨u₀, hold⟩, S, S', hSne, hproj, hq'⟩
  · /- below the new `⊥` -/
    cases S with
    | nil => cases Read.det hn (.base rfl rfl)
    | cons e S =>
        obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hn
        cases e with
        | bot =>
            exact Env.FksAt.insertBot_arlShapes (.base hl hrAll) hwE hK hhid hanc hnvπ hfks hr
        | var | loan | cycle | deref | field _ | ifThenElse => simp [Value.childAt] at hd
  · /- a crossed borrow -/
    obtain ⟨qp, qs⟩ := q
    simp only at hqpos hproj hq'
    subst hqpos hq'
    have hPS : P = S' ++ S := by
      simp only [List.append_assoc, List.cons_append] at hproj
      exact (List.cons.inj (List.append_cancel_left hproj)).2
    have hrq : Read root (Q ++ .field k :: S') (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) := by
      cases hold with
      | base hl' hr' =>
          rw [hl] at hl'
          cases hl'
          exact hr'
    exact hcross S' S ℓ' β₀ β' σ_0 σ u₀ w hPS hSne hrq

/-- **CUR-4: (R) candidate of a fold field ⇒ walk outcome, current frame** (round m247A; the field
    twin of `Env.exitLiveWalk_actCandR_cur_m230I`): a current-frame violator `M` in the field `k`
    of the folded value read at `Q` (a pin path), at `Q ++ field k :: (P ++ S')`, and a node `c₀`
    at the structural path `P` of the field whose `⊥`-wrap passes the field's re-check (R). The
    wrap is the current-frame crossing arm `Env.ExitWrapStepFieldC_m230I` and the walk's WRAP
    outcome with `Ω₁ = Ω`: the crossed borrows owe no kill-step
    (`Env.WalkViolator.crossed_fksAt_m230I`, Q-CUR (a)), (CF) holds at the wrap's position
    (`Env.WalkViolator.crossNonSubj_m230I`), and `M` below `c₀` is the mutable borrow the measure
    removes (the rest of a pin path is a folded spine). -/
theorem Env.exitLiveWalk_foldCandR_cur_m247A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems}
    {k : Nat} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {c : Value} (hπ : π.projs = Q ++ .field k :: P')
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) (hpQ : root.PinAlong Q)
    (hk : vs[k]? = some c) (hcur : ¬ Ω.OutsideCurFrame π) {P S' : PathElems} {c₀ : Value}
    {τ_b : BC.Ty} {f' : Value} (hPS : P' = P ++ S')
    (hcand : Env.FoldWrapCandR_m230I D Δ Γ Ω root Q T n αs τs ηs ζ k c P c₀ τ_b f') :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  obtain ⟨hkl, hvk⟩ := List.getElem?_eq_some_iff.mp hk
  subst hvk
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
  have hcand₀ := hcand
  obtain ⟨-, hrc, hwP, -⟩ := hcand₀
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hkl
  have hrAll : Read root (Q ++ .field k :: P) c₀ :=
    hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hkl], hrc⟩)
  /- `M` below `c₀`, along the rest of the pin path (a folded spine) -/
  have hπ' : π.projs = (Q ++ .field k :: P) ++ S' := by rw [hπ, hPS]; simp
  have hrM := hv.read
  rw [hπ'] at hrM
  obtain ⟨c₁, hc₁, hc₀M⟩ := hrM.split
  cases Read.det hc₁ hrAll
  have hfs : root.FoldedSpineAlong ((Q ++ .field k :: P) ++ S') := by
    rw [← hπ']
    exact Value.PinAlong.foldedSpine _ hv.pinAlong
  have hS' : c₀.FoldedSpineAlong S' := Value.FoldedSpineAlong.suffix_m68D hfs hrAll
  have hcurlt : ¬ Ω.curFrame.bindings.length ≤ π.pos := hcur
  have hstep := Env.ExitWrapStepFieldC_m230I.of_candR_m247A hwf hkl hv.get
    (Value.PinAlong.foldedSpine Q hpQ) hrK hwK hcand hcurlt
    ⟨S', ℓ, α₀, some α, τ_p_0, τ_p, w, hc₀M, hS'.bot_not_mem', hS'.noVml⟩
    (hv.crossNonSubj_m230I hcur hπ')
  obtain ⟨-, -, -, -, -, hhid, hanc, -⟩ :=
    Env.ExitWrapStep.facts hv.inv.toCore hv.pre (.inr (.inr hstep))
  have hPr : Env.prot Γ (Ω.update π.pos out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [hanc]
  have hch : ∀ a, Env.chain Ω a = Env.chain (Ω.update π.pos out) a :=
    Env.chain_congr_perm (fun z => by rw [hhid]) fun q => by rw [hanc]
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hv.get]
  have hwE : EnvWrite Ω ⟨π.pos, Q ++ .field k :: P⟩ (.bot (some c₀) τ_b) (Ω.update π.pos out) :=
    .base hl (Write.append hrK (.fieldAdt rfl hget' rfl rfl hwP) hwK) rfl
  have hfr := Env.fksFresh_fieldWrapCross_m247A hkl
    (fun _ _ _ _ _ _ _ hx => Env.FksAt.of_fks2_arlShapes hv.inv.frozenKillSteps2 hx) hhid hanc
    hv.get hrK hwK hrc hwP
    (fun S₁ S₂ ℓ' β₀ β' σ_0 σ u₀ w' hP hS₂ hrq => by
      have hπ'' : π.projs = (Q ++ .field k :: S₁) ++ (S₂ ++ S') := by
        rw [hπ, hPS, hP]
        simp
      have hne : S₂ ++ S' ≠ [] := by
        intro h
        exact hS₂ (And.left (List.append_eq_nil_iff.mp h))
      refine hv.crossed_fksAt_m230I hπ'' hne hrq hcur hhid hPr (fun ho => ?_) (fun hi => ?_) σ w'
      · unfold Env.OutsideCurFrame at ho ⊢
        rw [Env.curFrame_bindings_length_update] at ho
        exact ho
      · have hpk := Env.posKept_of_write hwE ⟨π.pos, Q ++ .field k :: S₁⟩ fun e' T' hqe => by
          have h₁ := congrArg (fun p : Path => p.projs.length) hqe
          simp only [Path.append_projs, List.length_append, List.length_cons] at h₁
          have h₂ := congrArg List.length hP
          simp only [List.length_append] at h₂
          have h₃ := List.length_pos_of_ne_nil hS₂
          omega
        exact Env.InsideFoldedHidingChain.transport (fun η hη => hch β₀ ▸ hη)
          (And.left (And.right hpk)) hi)
  exact ⟨Ω, .refl, fun _ h => h,
    .inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, .inr (.inr hstep), hfr⟩))⟩

/-- **Walk branch (a), the direct NORM** (`reports/bc3-w3-r14.md` §6): the violator `M` is the
    field `k` of the folded value `K` at a revealable path `Q` with a hidden-free index (round
    15; a visible `Q` has both, `Value.VisibleAlong.revealable`, `Env.alphaAt_visible_notHidden`),
    whose declared field type is
    `&β' mut (τ'_p | τ'_c)`. The field typing gives `Γ^Ω ⊢ β' ≤ α`. A live `β'` contradicts the
    violator: a non-hidden one protects the view `α` (`Env.prot_of_liveLe`), one of `K`'s own
    hidden lifetimes blocks pinning (`Value.PinnableAlong.not_hiding_le`, through `α ≤ α₀`). A dead
    `β'`: one NORM at depth (`Env.NormStepAtDepthF`, `P = []`), the field re-check by
    `BC.SubtypeTF.mutBorrow_none_of_deadRegion_alpha` (the index being hidden-free, its filter
    below `α` is dead, `Env.filterLe_hiddenUnprot_dead`); `M` is normed at its revealable pin path (first outcome); no
    other mutable borrow moves (no spine between `K`'s field and `M`).

    Round m33: or `Q` not revealable (e.g. below an activated reserved loan's content) with the
    field type's dead clause `Γ^Ω ⊢ τ'_c ≤ τ'_p` (`hrev`'s second disjunct, a good header): the
    tie gives `M`'s full form (`HasType.full_of_deadClause`), and the normed `M` is the second
    outcome, its fresh kill-step (view `none`) the full form; the tie's other outcome (`M`
    forgettable and compatible) is WRAP-DR (`hwdr`), as the Dead-Right-only re-check. -/
theorem Env.exitLiveWalk_foldedDirect {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q : PathElems} {k : Nat}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {c : Value}
    (hπ : π.projs = Q ++ [.field k])
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hfree : ∀ γ, some γ ∈ Value.alphaAt (Env.hctx Γ Ω) ∅ root Q → γ ∉ Ω.hidden.toFinset)
    (hk : vs[k]? = some c) {T_d : BC.TypeDecl}
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {β' : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (hF : (T_d.fieldTypesExists n αs τs (ηs.map some))[k] = .mutBorrow β' τ'_p τ'_c)
    (hβ : BC.LftDead (Env.hctx Γ Ω) β' ∨ ∃ b, β' = some b ∧ (b ∈ Ω.hidden → b ∈ ηs))
    (hrev : root.RevealableAlong Q ∨ BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ'_c τ'_p) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hpQ : root.PinAlong Q := by
    have h := hv.pinAlong
    rw [hπ] at h
    exact Value.PinAlong.prefix h
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  have hζ : ζ = none := Read.adt_anchor_none hhw (p := (.named x, root)) hmem hrK
    hQs.bot_not_mem
  subst hζ
  obtain ⟨hkl, hvk⟩ := List.getElem?_eq_some_iff.mp hk
  subst hvk
  have hrAll : Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := hv.read
  have heq : vs[k] = .mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w := by
    have hr1 : Read root (Q ++ [.field k]) vs[k] :=
      hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
    rw [hπ] at hrAll
    exact Read.det hr1 hrAll
  have hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem) hQs
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hkl
  obtain ⟨-, hty⟩ := hfield T_d hT hk'
  rw [heq, hF] at hty
  rw [heq] at hwff
  have hwfσ : (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC :=
    (hwff.weak hD).toBCWF
  have htf := BC.Subtype.toTransFree hD hwfσ hty
  simp only [Value.toBC] at htf hwfσ
  have hle : BC.LftLe (Env.hctx Γ Ω) β' (some α) := BC.SubtypeTF.mutBorrow_lftLe htf
  by_cases hdead : BC.LftDead (Env.hctx Γ Ω) β'
  swap
  · exfalso
    obtain ⟨b, rfl, hbη⟩ := hβ.resolve_left hdead
    have hbl : b ∈ (Env.hctx Γ Ω).live := by
      by_contra hn
      exact hdead (.dead rfl hn)
    rcases (Env.hctx_live_mem_iff Γ Ω b).mp hbl with hbΓ | hbh
    · exact hv.view_unprot (Env.prot_of_liveLe hhw hbΓ hv.view_hidden hle)
    · have hα₀ : BC.LftLe (Env.hctx Γ Ω) (some α) (some α₀) :=
        hwfL.toWellFormed.view_le_init (.base hl hv.read)
      exact Value.PinnableAlong.not_hiding_le hhw hv.pinnable hπ hrK (hbη hbh) hbh
        (.trans hle hα₀)
  /- WRAP-DR of `M` (W-DR #32): from Subtype-MutableBorrow-Dead-Right's premises at the field
     type, `M` is rewritten into `DMB(β', τ'_p, τ'_p, τ'_c, τ'_c, some M)`, whose BC view is the
     field type itself. -/
  have hwdr : ∀ {Α₁ : BC.LftSet},
      BC.Forgettable D Δ.toBC ((Env.hctx Γ Ω).killOpt none) Α₁ false
        (.mutBorrow (some α) τ_p w.toBC) →
      BC.Compat D (.mutBorrow (some α) τ_p w.toBC) (.mutBorrow β' τ'_p τ'_c) →
      Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
    intro Α₁ hfB hcomp
    have hwfK₀ := hwfK
    obtain ⟨T_d', hT', -, -, hτs, -, -, -, -, -, -, -, hτwf⟩ := hwfK₀
    cases hT.unique hT'
    have hwT := BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
    rw [hF] at hwT
    have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes
        (Env.hctx Γ Ω) :=
      (hwfL.allLive_read_hctx (EnvRead.base (π := ⟨π.pos, []⟩) hl (.base rfl rfl))).read hrK
    obtain ⟨hαs, hτsv, -, -, -⟩ := halK
    have hηs : ∀ γ ∈ ηs.map some, BC.LftLiveOpt (Env.hctx Γ Ω) γ := by
      intro γ hγ
      obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
      exact (Env.hctx_live_mem_iff _ Ω η).mpr
        (.inr ((EnvRead.base (π := ⟨π.pos, Q⟩) hl hrK).hidden_subset η
          (by simp [Value.hidden, hη])))
    have hvT := BC.TypeDecl.fieldTypesExists_allLive hαs hτsv n (fun γ hγ => (hηs γ hγ).valid)
      (List.getElem_mem hk')
    rw [hF] at hvT
    obtain ⟨out, hstep, hgate⟩ := Env.ExitWrapDRStepField.of_node hwfL hhw hkl hget hQs hrK hwfK
      (by rw [heq]; exact hwff) (P := []) trivial (by rw [heq]; exact .base rfl rfl)
      (fun P' S y hPS hy => by
        obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp hPS.symm
        cases Read.det hy (.base rfl rfl)
        rw [heq]
        simp [Value.hardInitLfts])
      (by simp only [Value.toBC]; exact hfB) hdead
      (by simp only [Value.toBC]; exact hcomp) hwT hvT
      (fun f' hw T_d'' hT'' hk'' => by
        obtain rfl := Write.det hw (.base rfl rfl)
        obtain rfl := hT.unique hT''
        rw [hF]
        simp only [BC.LftCtx.killOpt, Value.toBC]
        exact .reflOld rfl) (hv.crossNonSubjCur_m233A (S₁ := []) (by rw [hπ]; simp))
    exact Env.walkOutcome_wdr hv.inv (.inr hstep) fun _ => hgate (Value.NoMbCross_m280A.nil _)
  have hfilt := Env.filterLe_hiddenUnprot_dead hhw hv.view_hidden hv.view_unprot hfree
  rcases BC.SubtypeTF.mutBorrow_none_of_deadRegion_alpha hD htf hdead hfilt hwfσ with
    hrecheck | ⟨hodr, -⟩
  swap
  · /- NORM is impossible there (`reports/bc3-atk-fnorm.md`, CEX-N) -/
    obtain ⟨hfB, hcomp⟩ := BC.SubtypeTF.DeadRightAlongF.node hwfσ htf hodr
    exact hwdr (Α₁ := Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (by exact hfB) (by exact hcomp)
  /- round m105A: `M`'s full form, recorded by the step in an outer frame (at a revealable `Q`
     FKS v2's revealable clause, `Env.fullForm_revealable_m105A`; otherwise the tie, whose other
     outcome is WRAP-DR) -/
  by_cases hfullM : HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p
  swap
  · rcases hrev with hrevQ | hcp
    · refine absurd (Env.fullForm_revealable_m105A hv.inv hget hv.read ?_ hv.pinnable
        hv.init_hidden hv.init_unprot hv.not_visible) hfullM
      rw [hπ]
      exact (Read.revealableAlong_append hrK [.field k]).mpr
        ⟨hrevQ, by simp [Value.RevealableAlong, hk]⟩
    · rcases HasType.full_of_deadClause htf hfilt hcp with hfull | ⟨hfB, hcomp⟩
      · exact absurd hfull hfullM
      · exact hwdr (Α₁ := Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (by exact hfB) (by exact hcomp)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) ηs none φ)
  have hstep : Env.NormStepAtDepthFN D Δ Γ π.pos Ω (Ω.update π.pos out) := by
    refine ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, none, φ, k, hkl, [], ℓ, α₀, some α,
      τ_p_0, τ_p, w, .mutBorrow ℓ α₀ none τ_p_0 τ_p w, false, hget, hQs, hrK, hwK, hwfK, trivial,
      (fun h => by cases h), (by rw [heq]; exact .base rfl rfl), (by rw [heq]; exact .base rfl rfl),
      ?_, ?_, ?_, ⟨fun _ => ⟨fun P₁ P₂ _ _ _ _ _ _ hP => absurd hP (by
        cases P₁ with
        | nil => simp
        | cons _ _ => simp), trivial, hfullM,
        fun _ _ _ hPS hSn _ => absurd (List.append_eq_nil_iff.mp hPS.symm).2 hSn⟩,
        hv.crossNonSubjCur_m233A (S₁ := []) (by rw [hπ]; simp)⟩, rfl⟩
    · intro _ P₀ S₀ y hPS hry _ b hb
      obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp hPS.symm
      rw [heq] at hry
      cases Read.det hry (.base rfl rfl)
      simp [Value.hardInitLfts] at hb
    · simpa only [Value.alphaAt] using hwff
    · intro T_d' hT' hk''
      obtain rfl := hT.unique hT'
      rw [hF]
      simpa only [BC.LftCtx.killOpt, Value.toBC] using hrecheck.toSubtype
  have hwAll : Write root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out := by
    rw [hπ]
    exact Write.append hrK (.fieldAdt rfl hk rfl rfl (.base rfl rfl)) hwK
  have hget₁ : (Ω.update π.pos out).bindings[π.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π.pos out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hpa₁ : out.PinAlong π.projs := Write.pinAlong hwAll hv.pinAlong
  have hrA : Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := hv.read
  have hwE : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) (Ω.update π.pos out) :=
    .base hl hwAll rfl
  have hrE : EnvRead Ω π (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := .base hl hrA
  have hctx₁ : Env.hctx Γ (Ω.update π.pos out) = Env.hctx Γ Ω :=
    EnvWrite.hctx_eq hwE hrE (by simp [Value.folds])
  have hkeep : ∀ S', Env.ArlDeadRegionProtOn S' Γ Ω →
      Env.ArlDeadRegionProtOn S' Γ (Ω.update π.pos out) := by
    intro S' hS
    have hAn : ∀ p, p ∈ (Ω.update π.pos out).anchors ↔ p ∈ Ω.anchors :=
      hwE.anchors_iff_of_folds hrE (by simp [Value.folds])
    exact hS.of_sameChildren hl hrA hv.pinAlong hwE
      (fun e => (Value.childAt_mutBorrow_view e).symm)
      (fun e => by
        cases e with
        | deref => rfl
        | var | loan | cycle | bot | field _ | ifThenElse => rfl)
      (fun e => by
        cases e with
        | deref => rfl
        | var | loan | cycle | bot | field _ | ifThenElse => rfl)
      (fun _ _ _ _ _ _ he => by simp at he) (fun _ _ _ _ _ _ he => by cases he)
      hctx₁ (EnvWrite.hidden_eq hwE hrE (by simp only [Value.hidden]))
      (Env.prot_congr_perm rfl hAn)
  have hnvis : ¬ out.VisibleAlong π.projs := by
    intro hvv
    rw [hπ] at hvv
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp
      (Value.visibleAlong_append_read hvv (Write.readback hwK))
    simp [Value.visibleChildAt] at hd
  have hother : ∀ (q : Path) (ℓ' : LoanId) (β₀ : Lifetime) (β'' : Option Lifetime)
      (σ_0 σ : BC.Ty) (u : Value), q ≠ π →
      EnvRead (Ω.update π.pos out) q (.mutBorrow ℓ' β₀ β'' σ_0 σ u) →
      (¬ ∃ u₀, EnvRead Ω q (.mutBorrow ℓ' β₀ β'' σ_0 σ u₀) ∧ u.toBC = u₀.toBC) → False := by
    intro q ℓ' β₀ β'' σ_0 σ u hq hr hnk
    obtain ⟨-, S₁, S₂, hSne, hproj, hq'⟩ := EnvWrite.mutBorrow_kept_or_below
      hwE hl hrA (fun e => Value.childAt_mutBorrow_view e) hπ hrK
      (show (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).IsContentContainer from trivial)
      hr hq hnk
    have hlen := congrArg List.length hproj
    rw [hπ, hq'] at hlen
    have hS := List.length_pos_of_ne_nil hSne
    simp only [List.length_append, List.length_cons, List.length_nil] at hlen
    omega
  rcases hrev with hrev | hcp
  · refine ⟨_, .single ⟨π.pos, .inr (.inl hstep)⟩, hkeep, .inl ⟨?_, out, w, hget₁,
      Write.readback hwAll, hpa₁, hnvis, rfl,
      fun q ℓ' β₀ β'' σ_0 σ u hq hr hnk => (hother q ℓ' β₀ β'' σ_0 σ u hq hr hnk).elim⟩⟩
    rw [hπ]
    exact (Read.revealableAlong_append hrK [.field k]).mpr
      ⟨hrev, by simp [Value.RevealableAlong, hk]⟩
  /- round m33: `Q` not revealable, the field type's dead clause given (a good header): the tie
     gives `M`'s full form (`HasType.full_of_deadClause`; its other outcome is WRAP-DR), so the
     normed `M` is the second outcome, its fresh kill-step the full form -/
  rcases HasType.full_of_deadClause htf hfilt hcp with hfull | ⟨hfB, hcomp⟩
  swap
  · exact hwdr (Α₁ := Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (by exact hfB) (by exact hcomp)
  have hfull₁ : HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ w τ_p := by
    rw [hctx₁]
    exact hfull
  refine ⟨_, .single ⟨π.pos, .inr (.inl hstep)⟩, hkeep, .inr (.inl ⟨?_, π, x, out, ℓ, α₀,
    τ_p_0, τ_p, w, hget₁, Write.readback hwAll, hpa₁, hnvis, .inr hfull₁⟩)⟩
  intro q ℓ' β₀ β'' σ_0 σ u hr hnk
  by_cases hq : q = π
  · subst hq
    have hr₁ : EnvRead (Ω.update q.pos out) q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) :=
      .base (by simp [Env.lookup, hget₁]) (Write.readback hwAll)
    cases EnvRead.det hr hr₁
    exact ⟨fun _ _ _ => ⟨fun _ => hfull₁, fun h => (h rfl).elim⟩, fun a ha => by cases ha⟩
  · exact (hother q ℓ' β₀ β'' σ_0 σ u hq hr hnk).elim

/-- **WRAP-DR at the first Dead-Right crossing of a fold field's typing** (round m243A; was
    `Env.ExitWrapDRStepField.of_foldDeadRightAt` over `Env.FoldDeadRightAt.of_deadRightAlong`,
    replaced so that the step's position is known to be a prefix of the structural path `R`, where
    the caller's (CF) applies): the first crossing (`BC.SubtypeTF.DeadRightAlong.first_wdr`) is a
    `Value.mutBorrow C` read at a prefix `P₁` of `R`; `C` is rewritten into
    `DMB(β', τ'_p, τ'_p, τ'_c, τ'_c, some C)` with `&β' mut (τ'_p | τ'_c)` the node of the field type
    there, and the field re-check is rebuilt above the crossing with a reflexive leaf. -/
theorem Env.ExitWrapDRStepField.of_fieldCrossing_m243A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {R : PathElems}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hR : vs[k].StructAlong R) {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hdr : BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS R))
    (hcf : ¬ Ω.curFrame.bindings.length ≤ i →
      Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .field k :: R⟩) :
    ∃ out, Env.ExitWrapDRStepField D Δ Γ Ω (Ω.update i out) ∧
      (Value.NoMbCross_m280A vs[k] R → Env.ExitWrapDRGate D Δ Γ Ω (Ω.update i out)) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  obtain ⟨-, hty⟩ := hfield T_d hT hk'
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
  have hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      vs[k].toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] :=
    BC.Subtype.toTransFree hD hfwf hty
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, -, -, -, -, hτwf⟩ := hwfK₀
  cases hT.unique hT'
  have hτkwf := BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  obtain ⟨Q₁, Q₂, α', β', τ_p, τ_c, τ'_p, τ'_c, hQe, hσ₁, hτ₁, hodr, hfB, hcomp, hreb⟩ :=
    BC.SubtypeTF.DeadRightAlong.first_wdr hfwf hsub hdr
  obtain ⟨P₁, P₂, ℓ, α₀, α, τ_p_0, τ_p', w, rfl, hPQ, hrC⟩ := hR.mutBorrow_of_toBC_wdr hQe hσ₁
  subst hPQ
  have hP₁ : vs[k].StructAlong P₁ := Value.StructAlong.prefix_wdr hR hrC
  have hCto : (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p' w).toBC = .mutBorrow α' τ_p τ_c :=
    (Read.structAt_toBC hrC hP₁).det hσ₁
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes
      (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨hαs, hτsv, -, -, -⟩ := halK
  have hηs : ∀ γ ∈ ηs.map some, BC.LftLiveOpt (Env.hctx Γ Ω) γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨i, Q⟩) hl hrK).hidden_subset η (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs hτsv n (fun γ hγ => (hηs γ hγ).valid)
    (List.getElem_mem hk')
  have hhard : ∀ P' S y, P₁ = P' ++ S → Read vs[k] P' y → y.hardInitLfts = ∅ := by
    intro P' S y hPS hy
    by_cases hS : S = []
    · subst hS
      rw [List.append_nil] at hPS
      subst hPS
      cases Read.det hy hrC
      rfl
    · exact Value.StructAlong.hardInit_strict P' (hPS ▸ hP₁) hS hy
  refine Exists.imp (fun _ h => ⟨h.1, fun hnc => h.2 hnc.prefix⟩)
    (Env.ExitWrapDRStepField.of_node hwf hhw hk hget hQ hrK hwfK hwff
      (Value.StructAlong.loanSpine P₁ hP₁) hrC hhard (hCto ▸ hfB) hodr.1 (hCto ▸ hcomp)
      (hτ₁.wellFormed hτkwf) (hτ₁.allValid_wvs hτf) (fun f' hw T_d'' hT'' hk'' => ?_)
      (fun h => (hcf h).prefix_m243A (S := .deref :: P₂) (by simp)))
  cases hT.unique hT''
  have hrep := Write.toBC_replaceAt_struct P₁ hP₁ hrC hw
  rw [hCto] at hrep
  simp only [BC.LftCtx.killOpt]
  exact (hreb _ _ hrep (.refl (by simp [Value.toBC]))).toSubtype

/-- **Walk branch (a), a Dead-Right crossing of the field typing** (round m8; the Dead-Right part of
    `Env.exitLiveWalk_folded_otherRes`, F-NORM): the first crossing `C` along the structural prefix
    is rewritten into `DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some C)` (any frame: the fold read on the pin
    path is unanchored, `Read.adt_anchor_none`), the sixth outcome
    (`Env.ExitWrapDRStepField.of_fieldCrossing_m243A`; round m243A: with (CF) at the crossing in
    the current frame, from the violator, `hπ`). -/
theorem Env.exitLiveWalk_foldedDR {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems} {k : Nat}
    {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {c : Value}
    (hπ : π.projs = Q ++ .field k :: P')
    (hrK : Read root Q (.adt T n false hdr τs vs ηs ζ φ))
    (hpQ : root.PinAlong Q) (hk : vs[k]? = some c)
    (hDR : Env.FoldDRCrossing D Δ Γ Ω root Q T n hdr τs ηs k c P')
    (hwg : Env.WdrOuterOK_m280A D Δ Γ Ω π c P') :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  obtain ⟨αs, θ₀, T_d, R₁, R₂, rfl, hT, hP', hR₁, hk', hdr⟩ := hDR
  have hζ : ζ = none := Read.adt_anchor_none hhw (p := (.named x, root))
    (List.mem_of_getElem? hget) hrK hpQ.bot_not_mem
  subst hζ
  obtain ⟨hkl, hkc⟩ := List.getElem?_eq_some_iff.mp hk
  subst hkc
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  obtain ⟨out, hstep, hgate⟩ := Env.ExitWrapDRStepField.of_fieldCrossing_m243A hwfL hhw hget hQs
    hrK hkl hR₁ hT hk' hdr (hv.crossNonSubjCur_m233A (S₁ := R₂) (by rw [hπ, hP']; simp))
  exact Env.walkOutcome_wdr hv.inv (.inr hstep)
    ((hwg.mono fun h => (hP' ▸ h : Value.NoMbCross_m280A vs[k] (R₁ ++ R₂)).prefix).gate
      (.inr hstep) hgate)

/-! ### Old #13 on the field descent (round m250A, m246C's X0)

Ported from m246C's scratch `Tests/M246CFoldTwinsScratch.lean` (`reports/bc3-wC-m246.md` cp. 1, 3):
the visible rest of a fold field's path splits into an `SLPathFP` path or a first reserved loan
with a current (`Value.VisibleAlong.slPath_or_resLoan_m246C`); on an `SLPathFP` path the field
descent (`Value.fieldDesc_of_wf_fwv`) gives an outcome; the fold pass's branch `hdrt` has its
End-exit twin (`Env.exitLiveWalk_foldedDescDR_m246C`, round m243A's WRAP-DR field arm with (CF)
from the violator). -/

/-- Proof-only (m246C): a reserved loan with a current. -/
def Value.IsRLTrue_m246C : Value → Prop
  | .resLoan true _ _ _ _ _ _ _ _ _ _ => True
  | _ => False

/-- **A visible path is an `SLPathFP` path, or crosses a reserved loan with a current below an
    `SLPathFP` prefix** (m246C, kernel-checked in its scratch; ported round m250A). -/
theorem Value.VisibleAlong.slPath_or_resLoan_m246C : ∀ (P : PathElems) {c : Value},
    c.VisibleAlong P →
    (∃ P', c.SLPathFP P P') ∨
      ∃ (R₁ R₂ : PathElems) (R₁' : BC.PathElems) (u : Value),
        P = R₁ ++ .loan :: R₂ ∧ c.SLPathFP R₁ R₁' ∧ Read c R₁ u ∧ u.IsRLTrue_m246C
  | [], _, _ => .inl ⟨[], .nil⟩
  | e :: P, c, h => by
      obtain ⟨c', hc', hv'⟩ := Value.visibleAlong_cons.mp h
      have ih := Value.VisibleAlong.slPath_or_resLoan_m246C P hv'
      cases c with
      | tuple vs =>
          cases e with
          | field i =>
              simp only [Value.visibleChildAt] at hc'
              rcases ih with ⟨P', hP'⟩ | ⟨R₁, R₂, R₁', u, rfl, hs, hr, hu⟩
              · exact .inl ⟨_, .tuple hc' hP'⟩
              · exact .inr ⟨.field i :: R₁, R₂, _, u, rfl, .tuple hc' hs,
                  Read.cons_iff.mpr ⟨c', by simp [Value.childAt, hc'], hr⟩, hu⟩
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at hc'
      | mutBorrow ℓ α₀ α t0 t1 v =>
          cases e with
          | deref =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc'
              subst hc'
              rcases ih with ⟨P', hP'⟩ | ⟨R₁, R₂, R₁', u, rfl, hs, hr, hu⟩
              · exact .inl ⟨_, .mutBorrow hP'⟩
              · exact .inr ⟨.deref :: R₁, R₂, _, u, rfl, .mutBorrow hs,
                  Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hr⟩, hu⟩
          | var | field | loan | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at hc'
      | box v =>
          cases e with
          | deref =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc'
              subst hc'
              rcases ih with ⟨P', hP'⟩ | ⟨R₁, R₂, R₁', u, rfl, hs, hr, hu⟩
              · exact .inl ⟨_, .box hP'⟩
              · exact .inr ⟨.deref :: R₁, R₂, _, u, rfl, .box hs,
                  Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hr⟩, hu⟩
          | var | field | loan | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at hc'
      | fakeMutLoan γ v =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc'
              subst hc'
              rcases ih with ⟨P', hP'⟩ | ⟨R₁, R₂, R₁', u, rfl, hs, hr, hu⟩
              · exact .inl ⟨_, .fakeMutLoan hP'⟩
              · exact .inr ⟨.loan :: R₁, R₂, _, u, rfl, .fakeMutLoan hs,
                  Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hr⟩, hu⟩
          | var | field | deref | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at hc'
      | shrLoan b ℓ γ v =>
          cases e with
          | loan =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc'
              subst hc'
              cases b with
              | true =>
                  rcases ih with ⟨P', hP'⟩ | ⟨R₁, R₂, R₁', u, rfl, hs, hr, hu⟩
                  · exact .inl ⟨_, .shrLoanVis hP'⟩
                  · exact .inr ⟨.loan :: R₁, R₂, _, u, rfl, .shrLoanVis hs,
                      Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hr⟩, hu⟩
              | false =>
                  rcases ih with ⟨P', hP'⟩ | ⟨R₁, R₂, R₁', u, rfl, hs, hr, hu⟩
                  · exact .inl ⟨_, .shrLoanHid hP'⟩
                  · exact .inr ⟨.loan :: R₁, R₂, _, u, rfl, .shrLoanHid hs,
                      Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hr⟩, hu⟩
          | var | field | deref | cycle | bot | ifThenElse => simp [Value.visibleChildAt] at hc'
      | resLoan res a1 a2 a3 a4 v a5 a6 a7 a8 a9 =>
          cases res with
          | true =>
              cases e with
              | loan => exact .inr ⟨[], P, [], _, rfl, .nil, .base rfl rfl, trivial⟩
              | var | field | deref | cycle | bot | ifThenElse =>
                  simp [Value.visibleChildAt] at hc'
          | false =>
              cases e with
              | var | field | deref | loan | cycle | bot | ifThenElse =>
                  simp [Value.visibleChildAt] at hc'
      | adt T n cons hdr τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  simp only [Value.visibleChildAt] at hc'
                  rcases ih with ⟨P', hP'⟩ | ⟨R₁, R₂, R₁', u, rfl, hs, hr, hu⟩
                  · exact .inl ⟨_, .adt hc' hP'⟩
                  · exact .inr ⟨.field i :: R₁, R₂, _, u, rfl, .adt hc' hs,
                      Read.cons_iff.mpr ⟨c', by simp [Value.childAt, hc'], hr⟩, hu⟩
              | var | deref | loan | cycle | bot | ifThenElse =>
                  simp [Value.visibleChildAt] at hc'
          | false =>
              cases e with
              | var | field | deref | loan | cycle | bot | ifThenElse =>
                  simp [Value.visibleChildAt] at hc'
      | ifThenElse s b v t0 t1 =>
          cases e with
          | ifThenElse =>
              simp only [Value.visibleChildAt, Option.some.injEq] at hc'
              subst hc'
              cases b with
              | true =>
                  rcases ih with ⟨P', hP'⟩ | ⟨R₁, R₂, R₁', u, rfl, hs, hr, hu⟩
                  · exact .inl ⟨_, .iteT hP'⟩
                  · exact .inr ⟨.ifThenElse :: R₁, R₂, _, u, rfl, .iteT hs,
                      Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hr⟩, hu⟩
              | false =>
                  rcases ih with ⟨P', hP'⟩ | ⟨R₁, R₂, R₁', u, rfl, hs, hr, hu⟩
                  · exact .inl ⟨_, .iteF hP'⟩
                  · exact .inr ⟨.ifThenElse :: R₁, R₂, _, u, rfl, .iteF hs,
                      Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hr⟩, hu⟩
          | var | field | deref | loan | cycle | bot => simp [Value.visibleChildAt] at hc'
      | _ => simp [Value.visibleChildAt] at hc'

/-- Proof-only (round m250A): **the shape of the fold pass's branch `hdrt` at the field descent**
    — the descent's target node is a mutable-borrow type `&β mut (τ'_p | τ'_c)` of the field type
    (`BC.SubtypeTF.DescTgt_m186B`), whose rebuild re-checks the field, with `β` dead and `M`
    forgettable and compatible with it (Subtype-MutableBorrow-Dead-Right's premises). -/
def Env.FoldDescDRShape_m250A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (T_d : BC.TypeDecl) (n : Nat) (αs : List (Option Lifetime))
    (τs : List BC.Ty) (ηs : List Lifetime) (k : Nat)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) (c : Value)
    (Q' : BC.PathElems) (α : Lifetime) (τ_p : BC.Ty) (w : Value) : Prop :=
  ∃ (Α' : BC.LftSet) (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
      (.mutBorrow β τ'_p τ'_c) ∧
    (∀ w' σ', BC.Ty.LoanReplaceFP c.toBC Q'
        (.mutBorrow (some α : Option Lifetime) τ_p w.toBC) w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' (.mutBorrow β τ'_p τ'_c) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
    BC.LftDead (Env.hctx Γ Ω) β ∧
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false
      (.mutBorrow (some α : Option Lifetime) τ_p w.toBC) ∧
    BC.Compat D (.mutBorrow (some α : Option Lifetime) τ_p w.toBC) (.mutBorrow β τ'_p τ'_c)

/-- **End-exit twin of the fold pass's branch `hdrt`** (m246C; ported round m250A on round
    m243A's WRAP-DR field arm): the descent of the folded field's typing along `M`'s `SLPathFP`
    path reaches `M` below a dead mutable-borrow image `M` is forgettable and compatible with;
    `M` is rewritten into `DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some M)`
    (`Env.ExitWrapDRStepField.of_node`; the field re-checks by the descent's rebuild with the
    reflexive leaf; (CF) at `M`'s position from the violator), the walk's W-DR outcome. -/
theorem Env.exitLiveWalk_foldedDescDR_m246C {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems} {k : Nat}
    {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {c : Value}
    (hπ : π.projs = Q ++ .field k :: P')
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hpQ : root.PinAlong Q) (hk : vs[k]? = some c) {Q' : BC.PathElems} (hsQ : c.SLPathFP P' Q')
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {Α' : BC.LftSet} {β : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (htg : BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
      (.mutBorrow β τ'_p τ'_c))
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceFP c.toBC Q'
        (.mutBorrow (some α : Option Lifetime) τ_p w.toBC) w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' (.mutBorrow β τ'_p τ'_c) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hβ : BC.LftDead (Env.hctx Γ Ω) β)
    (hfB : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false
      (.mutBorrow (some α : Option Lifetime) τ_p w.toBC))
    (hcomp : BC.Compat D (.mutBorrow (some α : Option Lifetime) τ_p w.toBC)
      (.mutBorrow β τ'_p τ'_c)) (hwg : Env.WdrOuterOK_m280A D Δ Γ Ω π c P') :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hD : D.WellFormed := hwfL.declsWf
  have hget := hv.get
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hζ : ζ = none := Read.adt_anchor_none hhw (p := (.named x, root)) hmem hrK
    hpQ.bot_not_mem
  subst hζ
  obtain ⟨hkl, hkc⟩ := List.getElem?_eq_some_iff.mp hk
  subst hkc
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  have hrM : Read vs[k] P' (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := by
    have hrr := hv.read
    rw [hπ] at hrr
    obtain ⟨m, hm, hmr⟩ := hrr.split
    cases Read.det hm hrK
    obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmr
    simp only [Value.childAt, List.getElem?_eq_getElem hkl, Option.some.injEq] at hc
    subst hc
    exact hcr
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem) hQs
  obtain ⟨hwff, -⟩ := hwfK.foldedField hkl
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, -, -, -, -, hτwf⟩ := hwfK₀
  cases hT.unique hT'
  have hτkwf := BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes
      (Env.hctx Γ Ω) :=
    (hwfL.allLive_read_hctx (EnvRead.base (π := ⟨π.pos, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨hαs, hτsv, -, -, -⟩ := halK
  have hηs : ∀ γ ∈ ηs.map some, BC.LftLiveOpt (Env.hctx Γ Ω) γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨π.pos, Q⟩) hl hrK).hidden_subset η
        (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs hτsv n (fun γ hγ => (hηs γ hγ).valid)
    (List.getElem_mem hk')
  have hCto : (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC =
      .mutBorrow (some α : Option Lifetime) τ_p w.toBC := by
    rw [Value.toBC]
  have hhard : ∀ P₁ S₁ y, P' = P₁ ++ S₁ → Read vs[k] P₁ y → y.hardInitLfts = ∅ := by
    intro P₁ S₁ y hPS hy
    by_cases hS : S₁ = []
    · subst hS
      rw [List.append_nil] at hPS
      subst hPS
      cases Read.det hy hrM
      rfl
    · exact hsQ.hardInit_strict P₁ S₁ hPS hS hy
  obtain ⟨out, hstep, hgate⟩ := Env.ExitWrapDRStepField.of_node hwfL hhw hkl hget hQs hrK hwfK
    hwff hsQ.loanSpine hrM hhard (hCto ▸ hfB) hβ (hCto ▸ hcomp) (htg.1 hD hτkwf) (htg.2 _ hτf)
    (fun f' hw T_d'' hT'' hk'' => by
      cases hT.unique hT''
      have hrep := hsQ.write_toBC hrM hw
      rw [hCto] at hrep
      simp only [BC.LftCtx.killOpt]
      exact (hreb _ _ hrep (.refl (by simp [Value.toBC]))).toSubtype)
    (hv.crossNonSubjCur_m233A (P₁ := Q ++ .field k :: P') (S₁ := []) (by rw [hπ, List.append_nil]))
  exact Env.walkOutcome_wdr hv.inv (.inr hstep) (hwg.gate (.inr hstep) hgate)

/-- **Old #13 restated on the field descent** (m246C, kernel-checked in its scratch; ported round
    m250A): the residue of walk branch (a) follows from two narrower obligations —
    (SL) `M`'s path in the field is an `SLPathFP` path, GIVEN the outcome of the field descent
    (`BC.SubtypeTF.FieldDescRes_fwv`: `M`'s image reached with its rebuild, or a node judgement
    at a prefix with its rebuild) — the shape of the fold pass's `restCur` and of its proved
    descent branches; (RL) the path crosses a reserved loan with a current below an `SLPathFP`
    prefix — the shape of `demoteImg`. -/
theorem Env.exitLiveWalk_folded_otherRes_of_desc_m246C {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems} {k : Nat}
    {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {c : Value}
    (hrK : Read root Q (.adt T n false hdr τs vs ηs ζ φ))
    (hpQ : root.PinAlong Q) (hk : vs[k]? = some c) (hvc : c.VisibleAlong P')
    (hSL : ∀ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (Q' : BC.PathElems) (T_d : BC.TypeDecl),
      hdr = some (αs, θ₀) → ζ = none → c.SLPathFP P' Q' → D.HasTypeDecl T T_d →
      ∀ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
        BC.SubtypeTF.FieldDescRes_fwv D Δ.toBC (Env.hctx Γ Ω)
          (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q'
          (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC →
        Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w)
    (hRL : ∀ (R₁ R₂ : PathElems) (R₁' : BC.PathElems) (u : Value),
      P' = R₁ ++ .loan :: R₂ → c.SLPathFP R₁ R₁' → Read c R₁ u → u.IsRLTrue_m246C →
      Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w)
    (hπ : π.projs = Q ++ .field k :: P') :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  rcases Value.VisibleAlong.slPath_or_resLoan_m246C P' hvc with
    ⟨Q', hsQ⟩ | ⟨R₁, R₂, R₁', u, hP, hs, hr, hu⟩
  · have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
    have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
    have hget := hv.get
    have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hζ : ζ = none := Read.adt_anchor_none hhw (p := (.named x, root)) hmem hrK
      hpQ.bot_not_mem
    subst hζ
    have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
    have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem) hQs
    obtain ⟨hkl, hkc⟩ := List.getElem?_eq_some_iff.mp hk
    subst hkc
    have hrM : Read vs[k] P' (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := by
      have hrr := hv.read
      rw [hπ] at hrr
      obtain ⟨m, hm, hmr⟩ := hrr.split
      cases Read.det hm hrK
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmr
      simp only [Value.childAt, List.getElem?_eq_getElem hkl, Option.some.injEq] at hc
      subst hc
      exact hcr
    cases hdr with
    | none =>
        obtain ⟨T_d, -, hc, -⟩ := hwfK
        exact absurd (hc.mpr rfl) (by simp)
    | some h =>
        obtain ⟨αs, θ₀⟩ := h
        obtain ⟨T_d, hT, hk', hres⟩ :=
          Value.fieldDesc_of_wf_fwv hwfL.declsWf hwfK hkl hsQ hrM
        exact hSL αs θ₀ Q' T_d rfl rfl hsQ hT hk' hres
  · exact hRL R₁ R₂ R₁' u hP hs hr hu

/-- **X1 of m246 (the NORM-ready bridge), round m254A**: at a CURRENT-frame walk violator `M`, a
    NORM-ready decomposition of its pin path (the fold pass's `Value.NormReadyAlong`: a fold with a
    header at a prefix `Q₀`, `M` on a loan spine `Q` of its field `k`, the field with `M` normed
    re-checked by the field type) is ONE cascade NORM at depth (`Env.NormStepAtDepthFN`; (CF) at
    `M`'s position from the violator, `Env.WalkViolator.crossNonSubj_m230I`; the hard-initial clause
    is outer-only) and the walk's first outcome when the path is revealable, the second when `M`'s
    full form is given (`hform`). The borrows crossed strictly above `M` on the spine change their
    content's BC view and owe a fresh kill-step: vacuous in the current frame
    (`Env.WalkViolator.crossed_fksAt_m230I`); nothing below `M` changes. `H` is arbitrary (the
    hard-initial clause of the readiness is not read in the current frame). -/
theorem Env.exitLiveWalk_normReady_cur_m254A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w)
    (hcur : ¬ Ω.OutsideCurFrame π) {H : Lifetime → Prop}
    (hready : root.NormReadyAlong D Δ (Env.hctx Γ Ω) H π.projs
      (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hform : root.RevealableAlong π.projs ∨ BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hget := hv.get
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  obtain ⟨Q₀, k, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, f, f', act, hπ, hrK, hf, hsQ, hact, -, hwP,
    hfield⟩ := hready
  obtain ⟨hkl, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hpQ : root.PinAlong Q₀ := by
    have h := hv.pinAlong
    rw [hπ] at h
    exact Value.PinAlong.prefix_of_append Q₀ h
  have hQs : root.FoldedSpineAlong Q₀ := Value.PinAlong.foldedSpine Q₀ hpQ
  have hrA : Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := hv.read
  have hrM : Read vs[k] Q (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := by
    have hrr := hrA
    rw [hπ] at hrr
    obtain ⟨m, hm, hmr⟩ := hrr.split
    cases Read.det hm hrK
    obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmr
    simp only [Value.childAt, List.getElem?_eq_getElem hkl, Option.some.injEq] at hc
    subst hc
    exact hcr
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem) hQs
  obtain ⟨hwff, -⟩ := hwfK.foldedField hkl
  have hwfM := Value.WellFormed.read_at_spine hrM hwff (Value.LoanSpineAlong.foldedSpine Q hsQ)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
  have hcurlt : ¬ Ω.curFrame.bindings.length ≤ π.pos := hcur
  have hstep : Env.NormStepAtDepthFN D Δ Γ π.pos Ω (Ω.update π.pos out) := by
    refine ⟨x, root, out, Q₀, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hkl, Q, ℓ, α₀, some α, τ_p_0,
      τ_p, w, f', act, hget, hQs, hrK, hwK, hwfK, hsQ, ?_, hrM, hwP,
      fun ho => absurd ho hcurlt, hwfM, hfield, ⟨fun ho => absurd ho hcurlt, fun _ => ?_⟩, rfl⟩
    · intro ha
      obtain ⟨ℓ', a0, a, t0, t, w', hr', hd⟩ := hact ha
      cases Read.det hr' hrM
      exact hd
    · exact hv.crossNonSubj_m230I hcur (S₁ := []) (by rw [hπ, List.append_nil])
  have hwAll : Write root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) out := by
    rw [hπ]
    exact Write.append hrK (.fieldAdt rfl (List.getElem?_eq_getElem hkl) rfl rfl hwP) hwK
  have hget₁ : (Ω.update π.pos out).bindings[π.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π.pos out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hpa₁ : out.PinAlong π.projs := Write.pinAlong hwAll hv.pinAlong
  have hwE : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) (Ω.update π.pos out) :=
    .base hl hwAll rfl
  have hrE : EnvRead Ω π (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := .base hl hrA
  have hctx₁ : Env.hctx Γ (Ω.update π.pos out) = Env.hctx Γ Ω :=
    EnvWrite.hctx_eq hwE hrE (by simp [Value.folds])
  have hhid : (Ω.update π.pos out).hidden = Ω.hidden :=
    EnvWrite.hidden_eq hwE hrE (by simp only [Value.hidden])
  have hAn : ∀ p, p ∈ (Ω.update π.pos out).anchors ↔ p ∈ Ω.anchors :=
    hwE.anchors_iff_of_folds hrE (by simp [Value.folds])
  have hPr : Env.prot Γ (Ω.update π.pos out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hAn
  have hch : ∀ a, Env.chain Ω a = Env.chain (Ω.update π.pos out) a :=
    Env.chain_congr_perm (fun z => by rw [hhid]) fun p => (hAn p).symm
  have hkeep : ∀ S', Env.ArlDeadRegionProtOn S' Γ Ω →
      Env.ArlDeadRegionProtOn S' Γ (Ω.update π.pos out) := by
    intro S' hS
    exact hS.of_sameChildren hl hrA hv.pinAlong hwE
      (fun e => (Value.childAt_mutBorrow_view e).symm)
      (fun e => by
        cases e with
        | deref => rfl
        | var | loan | cycle | bot | field _ | ifThenElse => rfl)
      (fun e => by
        cases e with
        | deref => rfl
        | var | loan | cycle | bot | field _ | ifThenElse => rfl)
      (fun _ _ _ _ _ _ he => by simp at he) (fun _ _ _ _ _ _ he => by cases he)
      hctx₁ hhid hPr
  have hnvis : ¬ out.VisibleAlong π.projs := by
    intro hvv
    rw [hπ] at hvv
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp
      (Value.visibleAlong_append_read hvv (Write.readback hwK))
    simp [Value.visibleChildAt] at hd
  /- the borrows the NORM moves, other than `M`: the ones crossed strictly above `M` in the
     field (Q-CUR (a)); nothing below `M` changes -/
  have hother : ∀ (q : Path) (ℓ' : LoanId) (β₀ : Lifetime) (β'' : Option Lifetime)
      (σ_0 σ : BC.Ty) (u : Value), q ≠ π →
      EnvRead (Ω.update π.pos out) q (.mutBorrow ℓ' β₀ β'' σ_0 σ u) →
      (¬ ∃ u₀, EnvRead Ω q (.mutBorrow ℓ' β₀ β'' σ_0 σ u₀) ∧ u.toBC = u₀.toBC) →
      Env.FksAt D Δ Γ (Ω.update π.pos out) q β₀ β'' σ u := by
    intro q ℓ' β₀ β'' σ_0 σ u hq hr hnk
    rcases EnvWrite.mutBorrow_notKept_cases hwE hl (Q := Q₀) (e₀ := .field k) (P := Q) hπ hrK
        (show (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer from trivial)
        hr hnk with ⟨S₁, rfl, hn⟩ | ⟨hqpos, ⟨u₀, hold⟩, S₁, S', hSne, hproj, -⟩
    · exfalso
      cases S₁ with
      | nil =>
          apply hq
          obtain ⟨p, P⟩ := π
          change (⟨p, P ++ []⟩ : Path) = ⟨p, P⟩
          rw [List.append_nil]
      | cons e S₂ =>
          obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hn
          apply hnk
          refine ⟨u, .base (by simpa using hl) ?_, rfl⟩
          simpa using hrA.append
            (Read.cons_iff.mpr ⟨c, (Value.childAt_mutBorrow_view e).trans hce, hcs⟩)
    · obtain ⟨qp, qs⟩ := q
      simp only at hqpos hproj
      subst hqpos
      have hrq : Read root qs (.mutBorrow ℓ' β₀ β'' σ_0 σ u₀) := by
        cases hold with
        | base hl' hr' =>
            rw [hl] at hl'
            cases hl'
            exact hr'
      refine hv.crossed_fksAt_m230I hproj hSne hrq hcur hhid hPr
        (fun ho => Env.OutsideCurFrame.of_update_m146D ho) (fun hi => ?_) σ u
      have hpk := Env.posKept_of_write hwE ⟨π.pos, qs⟩ fun e' T' hqe => by
        have h₁ := congrArg (fun p : Path => p.projs.length) hqe
        simp only [Path.append_projs, List.length_append, List.length_cons] at h₁
        have h₂ := congrArg List.length hproj
        simp only [List.length_append] at h₂
        have h₃ := List.length_pos_of_ne_nil hSne
        omega
      exact Env.InsideFoldedHidingChain.transport (fun η hη => hch β₀ ▸ hη)
        (And.left (And.right hpk)) hi
  rcases hform with hrev | hfull
  · exact ⟨_, .single ⟨π.pos, .inr (.inl hstep)⟩, hkeep, .inl ⟨hrev, out, w, hget₁,
      Write.readback hwAll, hpa₁, hnvis, rfl, hother⟩⟩
  · have hfull₁ : HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ w τ_p := by
      rw [hctx₁]
      exact hfull
    refine ⟨_, .single ⟨π.pos, .inr (.inl hstep)⟩, hkeep, .inr (.inl ⟨?_, π, x, out, ℓ, α₀,
      τ_p_0, τ_p, w, hget₁, Write.readback hwAll, hpa₁, hnvis, .inr hfull₁⟩)⟩
    intro q ℓ' β₀ β'' σ_0 σ u hr hnk
    by_cases hq : q = π
    · subst hq
      have hr₁ : EnvRead (Ω.update q.pos out) q (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) :=
        .base (by simp [Env.lookup, hget₁]) (Write.readback hwAll)
      cases EnvRead.det hr hr₁
      exact ⟨fun _ _ _ => ⟨fun _ => hfull₁, fun h => (h rfl).elim⟩, fun a ha => by cases ha⟩
    · exact hother q ℓ' β₀ β'' σ_0 σ u hq hr hnk

/-! ### Round m348A (rounds #6 / #7 of `reports/bc3-wI-m317.md`): X2 and the Dead-Right arm at
    the field descent's node judgements -/

/-- Proof-only (round m348A, X2 of `reports/bc3-wC-m246.md`): **a Subtype-Bot outcome of the field
    descent at a node of `M`'s path** — in the field `k` (value `c`) of the folded value read at
    `Q` (header `(αs, θ₀)`, declaration `T_d`), the node `N` at an `SLPathFP` prefix `R₁` (BC image
    `P₁`) of `M`'s path `P'` (`N = M` when `R₂ = []`) is typed `N ≤ ⊥A` at the descent's index `Α'`,
    with the descent's rebuild, and `N`'s view is forgettable at `N`'s own LLBCα index (automatic at
    a mutable-borrow node: `Env.FoldDescBot_m348A.of_mb`). Both shapes of the descent's outcome
    `BC.SubtypeTF.FieldDescRes_fwv` with a `⊥` target fit: `M` itself reached at `⊥A`, and
    Subtype-Bot ending the descent at a prefix (`BC.SubtypeTF.ArlPreJ`'s first disjunct). -/
def Env.FoldDescBot_m348A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (T : String) (n : Nat) (hdr : Option AdtHeader)
    (τs : List BC.Ty) (ηs : List Lifetime) (k : Nat) (c : Value) (P' : PathElems) : Prop :=
  ∃ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (T_d : BC.TypeDecl) (R₁ R₂ : PathElems)
    (P₁ : BC.PathElems) (N : Value) (A : BC.Ty) (Α' : BC.LftSet),
    hdr = some (αs, θ₀) ∧ D.HasTypeDecl T T_d ∧ P' = R₁ ++ R₂ ∧ c.SLPathFP R₁ P₁ ∧
    Read c R₁ N ∧
    ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC (.bot A) ∧
      (∀ w' σ', BC.Ty.LoanReplaceFP c.toBC P₁ N.toBC w' σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' (.bot A) →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c R₁) false N.toBC

/-- **The Subtype-Bot outcome is an (R) candidate of the field** (round m348A, X2; the End-exit twin
    of `Env.foldCurBotWrap_of_desc_m326A`): the `⊥`-wrap of `N` along the loan spine `R₁`
    (`Env.FoldWrapCandR_m230I`, loan spines since this round), `A`'s well-formedness and the
    compatibility from Subtype-Bot's premises (`BC.SubtypeTF.bot_premises`), the forgettability
    by `Forgettable.of_toBC`, the re-check from the descent's rebuild with the reflexive leaf
    `⊥A ≤ ⊥A`; the fold is unanchored (it lies on a pin path, `Read.adt_anchor_none`). -/
theorem Env.FoldDescBot_m348A.candR {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q P' : PathElems} {k : Nat} {T : String} {n : Nat} {hdr : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {c : Value} (hget : Ω.bindings[i]? = some (.named x, root)) (hpQ : root.PinAlong Q)
    (hrK : Read root Q (.adt T n false hdr τs vs ηs ζ φ)) (hk : vs[k]? = some c)
    (h : Env.FoldDescBot_m348A D Δ Γ Ω root Q T n hdr τs ηs k c P') :
    ∃ (αs : List (Option Lifetime)) (θ₀ : BC.Ty), hdr = some (αs, θ₀) ∧
      ∃ (P S₁ : PathElems) (c₀ : Value) (τ_b : BC.Ty) (f' : Value),
        P' = P ++ S₁ ∧ Env.FoldWrapCandR_m230I D Δ Γ Ω root Q T n αs τs ηs ζ k c P c₀ τ_b f' := by
  obtain ⟨αs, θ₀, T_d, R₁, R₂, P₁, N, A, Α', rfl, hT, hP', hs₁, hrN, hk', hj, hreb, hfN⟩ := h
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hζ : ζ = none := Read.adt_anchor_none hhw (p := (.named x, root)) hmem hrK hpQ.bot_not_mem
  subst hζ
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  set Γh := Env.hctx Γ Ω
  have hQ₀ : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, -, -, -, -, -, -, -, hvs, -⟩ := hwfK₀
  cases hT.unique hT'
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hkv).weak hD).toBCWF
  have hwN : N.toBC.WellFormed D Δ.toBC := (hs₁.read_toBC hrN).wellFormed hfwf
  obtain ⟨-, hcA, hAwf⟩ := BC.SubtypeTF.bot_premises hD hwN hj
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: R₁) :=
    ⟨vs[k], List.getElem?_eq_getElem hkv, Value.LoanSpineAlong.foldedSpine R₁ hs₁.loanSpine⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hkv], hrN⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hkv] at hnwf
  have hrAll : Read root (Q ++ .field k :: R₁) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl hrN)
  have hEN : EnvRead Ω ⟨i, Q ++ .field k :: R₁⟩ N := .base hl hrAll
  have halN : N.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : N.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .field k :: R₁ := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ₀.var_bot_not_mem.2,
      (Value.LoanSpineAlong.foldedSpine R₁ hs₁.loanSpine).var_bot_not_mem.2⟩
  have hancN : N.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfN hHLN hancN
  have hcompT : CompatType D N A := by
    unfold CompatType
    exact hcA.symm
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.bot (some N) A)
  have hrep := hs₁.write_toBC hrN hwP
  refine ⟨αs, θ₀, rfl, R₁, R₂, N, A, f', hP', hs₁.loanSpine, hrN, hwP, hforg, hcompT, hAwf,
    fun T_d' hT' _ => ?_⟩
  cases hT.unique hT'
  simp only [BC.LftCtx.killOpt]
  exact (hreb _ _ hrep (.refl (by simp [Value.toBC]))).toSubtype

/-- **At a mutable-borrow node the forgettability clause is automatic** (round m348A; as
    `Env.foldCurBotWrap_of_descMB_m326A`): a mutable borrow type's forgettability is index-free
    (`BC.Forgettable.mutBorrow_inv`), so Subtype-Bot at the descent's index gives it at the node's
    own LLBCα index. Hence the descent reaching `M` itself at a `⊥`, or ending by Subtype-Bot at a
    crossed mutable borrow above `M`, is an `Env.FoldDescBot_m348A`. -/
theorem Env.FoldDescBot_m348A.of_mb {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    {Q P' R₁ R₂ : PathElems} {k : Nat} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {c : Value} {P₁ : BC.PathElems} {T_d : BC.TypeDecl} {A : BC.Ty} {Α' : BC.LftSet}
    {ℓc : LoanId} {αc₀ : Lifetime} {αc : Option Lifetime} {τc_0 τc : BC.Ty} {wc : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hpQ : root.PinAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ)) (hk : vs[k]? = some c)
    (hT : D.HasTypeDecl T T_d) (hP' : P' = R₁ ++ R₂) (hs₁ : c.SLPathFP R₁ P₁)
    (hrN : Read c R₁ (.mutBorrow ℓc αc₀ αc τc_0 τc wc))
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hj : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.mutBorrow αc τc wc.toBC) (.bot A))
    (hreb : ∀ w' σ', BC.Ty.LoanReplaceFP c.toBC P₁ (.mutBorrow αc τc wc.toBC) w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' (.bot A) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    Env.FoldDescBot_m348A D Δ Γ Ω root Q T n (some (αs, θ₀)) τs ηs k c P' := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hCto : (Value.mutBorrow ℓc αc₀ αc τc_0 τc wc).toBC = .mutBorrow αc τc wc.toBC := by
    rw [Value.toBC]
  have hQ₀ : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ₀
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hvs, -⟩ := hwfK
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC :=
    ((Values.WellFormed.get hvs k hkv).weak hD).toBCWF
  have hσQ := hs₁.read_toBC hrN
  rw [hCto] at hσQ
  have hwN := hσQ.wellFormed hfwf
  obtain ⟨hfB, -, -⟩ := BC.SubtypeTF.bot_premises hD hwN hj
  obtain ⟨hkf, hcf⟩ := BC.Forgettable.mutBorrow_inv hD hwN hfB
  refine ⟨αs, θ₀, T_d, R₁, R₂, P₁, _, A, Α', rfl, hT, hP', hs₁, hrN, hk', hCto ▸ hj,
    hCto ▸ hreb, ?_⟩
  rw [hCto]
  exact .mutBorrow rfl hkf hcf.change_alpha_inside

/-- Proof-only (round m362B, R2: the End-exit twin of the fold pass's `Env.FoldDescBotP_m362B`):
    **a Subtype-Bot outcome of the field descent on `M`'s `SLPathFP` path, at ANY node, with no
    forgettability clause** — `M = MB(ℓ, α₀, α, …)` is read at the `SLPathFP` path `P'` (BC image
    `Q'`) of the field `k` (value `c`) of the folded value read at `Q` (header `(αs, θ₀)`), and the
    descent of the field typing along `Q'` (`Value.fieldDesc_of_wf_fwv`) has a Subtype-Bot outcome
    (`BC.SubtypeTF.FieldDescBot_m362B`: `M` reached at a `⊥`, or Subtype-Bot at any node of a
    prefix). Unlike `Env.FoldDescBot_m348A`, the node need not be forgettable at its own LLBCα
    index (m326A's index obstruction): WRAP-MB wraps the first mutable borrow below it. -/
def Env.FoldDescBotV_m362B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (T : String) (n : Nat) (hdr : Option AdtHeader)
    (τs : List BC.Ty) (ηs : List Lifetime) (k : Nat) (c : Value) (P' : PathElems) : Prop :=
  ∃ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (Q' : BC.PathElems) (T_d : BC.TypeDecl)
    (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    hdr = some (αs, θ₀) ∧ c.SLPathFP P' Q' ∧ Read c P' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    D.HasTypeDecl T T_d ∧
    ∃ _hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      BC.SubtypeTF.FieldDescBot_m362B D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c.toBC
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q'
        (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC

/-- **WRAP-MB: a Subtype-Bot outcome at any node is an (R) candidate of the field** (round m362B,
    R2; the twin of `Env.FoldDescBot_m348A.candR` and of the fold pass's
    `Env.FoldDescBotP_m362B.curBotWrap`): the node `N` of the outcome
    (`Value.SLPathFP.descBot_node_m362B`) lies above `M` along an `SLPathFP` segment, and the
    `⊥`-wrap of the FIRST mutable borrow `C` below `N` (`Env.wrapViaMB_of_bot_m362B`) is an
    `Env.FoldWrapCandR_m230I` at the loan-spine prefix `R₁ ++ Rm` of `P'`: `C`'s forgettability is
    index-free, the field re-checks by the descent's rebuild at `N`; the fold is unanchored. -/
theorem Env.FoldDescBotV_m362B.candR {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat} {x : String}
    {root : Value} {Q P' : PathElems} {k : Nat} {T : String} {n : Nat} {hdr : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {c : Value} (hget : Ω.bindings[i]? = some (.named x, root)) (hpQ : root.PinAlong Q)
    (hrK : Read root Q (.adt T n false hdr τs vs ηs ζ φ)) (hk : vs[k]? = some c)
    (h : Env.FoldDescBotV_m362B D Δ Γ Ω root Q T n hdr τs ηs k c P') :
    ∃ (αs : List (Option Lifetime)) (θ₀ : BC.Ty), hdr = some (αs, θ₀) ∧
      ∃ (P S₁ : PathElems) (c₀ : Value) (τ_b : BC.Ty) (f' : Value),
        P' = P ++ S₁ ∧ Env.FoldWrapCandR_m230I D Δ Γ Ω root Q T n αs τs ηs ζ k c P c₀ τ_b f' := by
  obtain ⟨αs, θ₀, Q', T_d, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, hsQ, hrM, hT, hk', hbot⟩ := h
  have hζ : ζ = none := Read.adt_anchor_none hhw (p := (.named x, root))
    (List.mem_of_getElem? hget) hrK hpQ.bot_not_mem
  subst hζ
  obtain ⟨R₁, R₂, P₁, P₂, N, A, Α', rfl, hs₁, hrN, hs₂, hrNM, hj, hreb⟩ :=
    hsQ.descBot_node_m362B hrM hbot
  obtain ⟨Rm, R₃, c₀, f', rfl, hsp, hrc, hwc, hforg, hcomp, hwC, hre⟩ :=
    Env.wrapViaMB_of_bot_m362B hwf hhw hget (Value.PinAlong.foldedSpine Q hpQ) hrK hk hs₁ hrN
      hs₂ hrNM hT hk' hj hreb
  refine ⟨αs, θ₀, rfl, R₁ ++ Rm, R₃, c₀, c₀.toBC, f', by simp, hsp, hrc, hwc, hforg, hcomp, hwC,
    fun T_d' hT' hk'' => ?_⟩
  simp only [BC.LftCtx.killOpt]
  exact hre T_d' hT' hk''

/-- Proof-only (round m348A, the item (DRx) of the fold pass's `restCur` at the End exit): **a
    Dead-Right outcome of the field descent at a mutable borrow of `M`'s path** — the mutable
    borrow `C = MB(ℓc, αc₀, αc, …)` (any view; `C = M` when `R₂ = []`) read at an `SLPathFP` prefix
    `R₁` (BC image `P₁`) of `M`'s path in the field, reached by the descent below a dead
    mutable-borrow target node `&β mut (τ'_p | τ'_c)` of the field type, with the descent's rebuild,
    and `C` forgettable and compatible with it (Subtype-MutableBorrow-Dead-Right's premises). It
    contains the fold pass's `hdrt` shape at the End exit (`Env.FoldDescDRShape_m250A`: `C = M`).
    The shared arm of the same outcome (SharedBorrow-Dead-Right at a node of the path) is vacuous
    (`BC.Ty.LoanAtFP.not_compat_shrBorrow_m326A`). -/
def Env.FoldDescDRMB_m348A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (T : String) (n : Nat) (hdr : Option AdtHeader)
    (τs : List BC.Ty) (ηs : List Lifetime) (k : Nat) (c : Value) (P' : PathElems) : Prop :=
  ∃ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (T_d : BC.TypeDecl) (R₁ R₂ : PathElems)
    (P₁ : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime) (αc : Option Lifetime) (τc_0 τc : BC.Ty)
    (wc : Value) (Α' : BC.LftSet) (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
    hdr = some (αs, θ₀) ∧ D.HasTypeDecl T T_d ∧ P' = R₁ ++ R₂ ∧ c.SLPathFP R₁ P₁ ∧
    Read c R₁ (.mutBorrow ℓc αc₀ αc τc_0 τc wc) ∧
    ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]
        (.mutBorrow β τ'_p τ'_c) ∧
      (∀ w' σ', BC.Ty.LoanReplaceFP c.toBC P₁ (.mutBorrow αc τc wc.toBC) w' σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w' (.mutBorrow β τ'_p τ'_c) →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
      BC.LftDead (Env.hctx Γ Ω) β ∧
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false (.mutBorrow αc τc wc.toBC) ∧
      BC.Compat D (.mutBorrow αc τc wc.toBC) (.mutBorrow β τ'_p τ'_c)

/-- **The fold pass's `hdrt` shape is a Dead-Right outcome at `M`** (round m348A). -/
theorem Env.FoldDescDRShape_m250A.toDRMB_m348A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {root : Value} {Q P' : PathElems} {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {ηs : List Lifetime} {k : Nat}
    {hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length} {c : Value}
    {Q' : BC.PathElems} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (h : Env.FoldDescDRShape_m250A D Δ Γ Ω root Q T_d n αs τs ηs k hk' c Q' α τ_p w)
    (hT : D.HasTypeDecl T T_d) (hsQ : c.SLPathFP P' Q')
    (hrM : Read c P' (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)) :
    Env.FoldDescDRMB_m348A D Δ Γ Ω root Q T n (some (αs, θ₀)) τs ηs k c P' := by
  obtain ⟨Α', β, τ'_p, τ'_c, htg, hreb, hβ, hfB, hcomp⟩ := h
  exact ⟨αs, θ₀, T_d, P', [], Q', ℓ, α₀, some α, τ_p_0, τ_p, w, Α', β, τ'_p, τ'_c, rfl, hT,
    (List.append_nil P').symm, hsQ, hrM, hk', htg, hreb, hβ, hfB, hcomp⟩

/-- **A Dead-Right outcome at a mutable borrow of `M`'s path is the walk's W-DR outcome** (round
    m348A; `Env.exitLiveWalk_foldedDescDR_m246C` at any `SLPathFP` prefix and any view): `C` is
    rewritten into `DMB(β, τ'_p, τ'_p, τ'_c, τ'_c, some C)` (`Env.ExitWrapDRStepField.of_node`; the
    field re-checks by the descent's rebuild with the reflexive leaf; (CF) at `C`'s position from
    the violator), gated in an outer frame by `hwg` (no crossing on `R₁` follows from none on
    `P'`). -/
theorem Env.exitLiveWalk_foldDescDRMB_m348A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems} {k : Nat}
    {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {c : Value}
    (hπ : π.projs = Q ++ .field k :: P')
    (hrK : Read root Q (.adt T n false hdr τs vs ηs ζ φ))
    (hpQ : root.PinAlong Q) (hk : vs[k]? = some c)
    (h : Env.FoldDescDRMB_m348A D Δ Γ Ω root Q T n hdr τs ηs k c P')
    (hwg : Env.WdrOuterOK_m280A D Δ Γ Ω π c P') :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨αs, θ₀, T_d, R₁, R₂, P₁, ℓc, αc₀, αc, τc_0, τc, wc, Α', β, τ'_p, τ'_c, rfl, hT, hP',
    hsR, hrN, hk', htg, hreb, hβ, hfB, hcomp⟩ := h
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hD : D.WellFormed := hwfL.declsWf
  have hget := hv.get
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hζ : ζ = none := Read.adt_anchor_none hhw (p := (.named x, root)) hmem hrK
    hpQ.bot_not_mem
  subst hζ
  obtain ⟨hkl, hkc⟩ := List.getElem?_eq_some_iff.mp hk
  subst hkc
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem) hQs
  obtain ⟨hwff, -⟩ := hwfK.foldedField hkl
  have hwfK₀ := hwfK
  obtain ⟨T_d', hT', -, -, hτs, -, -, -, -, -, -, -, hτwf⟩ := hwfK₀
  cases hT.unique hT'
  have hτkwf := BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hτs.symm hτwf k hk'
  have halK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes
      (Env.hctx Γ Ω) :=
    (hwfL.allLive_read_hctx (EnvRead.base (π := ⟨π.pos, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨hαs, hτsv, -, -, -⟩ := halK
  have hηs : ∀ γ ∈ ηs.map some, BC.LftLiveOpt (Env.hctx Γ Ω) γ := by
    intro γ hγ
    obtain ⟨η, hη, rfl⟩ := List.mem_map.mp hγ
    exact (Env.hctx_live_mem_iff _ Ω η).mpr
      (.inr ((EnvRead.base (π := ⟨π.pos, Q⟩) hl hrK).hidden_subset η
        (by simp [Value.hidden, hη])))
  have hτf := BC.TypeDecl.fieldTypesExists_allLive hαs hτsv n (fun γ hγ => (hηs γ hγ).valid)
    (List.getElem_mem hk')
  have hCto : (Value.mutBorrow ℓc αc₀ αc τc_0 τc wc).toBC = .mutBorrow αc τc wc.toBC := by
    rw [Value.toBC]
  have hhard : ∀ P₂ S₁ y, R₁ = P₂ ++ S₁ → Read vs[k] P₂ y → y.hardInitLfts = ∅ := by
    intro P₂ S₁ y hPS hy
    by_cases hS : S₁ = []
    · subst hS
      rw [List.append_nil] at hPS
      subst hPS
      cases Read.det hy hrN
      rfl
    · exact hsR.hardInit_strict P₂ S₁ hPS hS hy
  obtain ⟨out, hstep, hgate⟩ := Env.ExitWrapDRStepField.of_node hwfL hhw hkl hget hQs hrK hwfK
    hwff hsR.loanSpine hrN hhard (hCto ▸ hfB) hβ (hCto ▸ hcomp) (htg.1 hD hτkwf) (htg.2 _ hτf)
    (fun f' hw T_d'' hT'' hk'' => by
      cases hT.unique hT''
      have hrep := hsR.write_toBC hrN hw
      rw [hCto] at hrep
      simp only [BC.LftCtx.killOpt]
      exact (hreb _ _ hrep (.refl (by simp [Value.toBC]))).toSubtype)
    (hv.crossNonSubjCur_m233A (P₁ := Q ++ .field k :: R₁) (S₁ := R₂)
      (by rw [hπ, hP']; simp))
  have hwg' : Env.WdrOuterOK_m280A D Δ Γ Ω π vs[k] R₁ :=
    hwg.mono fun hn => Value.NoMbCross_m280A.prefix (R₂ := R₂) (hP' ▸ hn)
  exact Env.walkOutcome_wdr hv.inv (.inr hstep) (hwg'.gate (.inr hstep) hgate)

/-- **A write of a node with the same children and fewer visible / pin children at an invisible
    position keeps `Env.ArlDeadRegionProtOn`** (round m339A: `of_sameChildrenInvis_m335A` with the
    equalities of the visible and pin children weakened to inclusions — ActDEMOTE writes an
    `RL(false)`, which has none). -/
theorem Env.ArlDeadRegionProtOn.of_fewerChildrenInvis_m339A {S : String → Prop} {K : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {root old nt : Value} (h : Env.ArlDeadRegionProtOn S K Ω)
    (hl : Ω.lookup π.pos = some root) (hm : Read root π.projs old) (hpa : root.PinAlong π.projs)
    (hnvis : ¬ root.VisibleAlong π.projs)
    (hw : EnvWrite Ω π nt Ω') (hc : ∀ e, old.childAt e = nt.childAt e)
    (hvc : ∀ e d, nt.visibleChildAt e = some d → old.visibleChildAt e = some d)
    (hpc : ∀ e d, nt.pinChildAt e = some d → old.pinChildAt e = some d)
    (hnmb : ∀ ℓ α₀ a τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)
    (hK : Env.hctx K Ω' = Env.hctx K Ω) (hhid : Ω'.hidden = Ω.hidden)
    (hP : Env.prot K Ω' = Env.prot K Ω) : Env.ArlDeadRegionProtOn S K Ω' := by
  intro i x root' Q R a τ_p₁ τ_c₁ β τ_f c ℓ α₀ α τ_p_0 τ_p w b τ'_p τ'_c hi hget hSx hvis hrK hrM
    hpa' hst hb hh
  rw [hP]
  rw [hK] at hb
  rw [hhid] at hh
  have hw₀ := hw
  obtain ⟨hl₀, hwr, hΩ⟩ := hw₀
  rename_i root₀ out
  obtain rfl : root₀ = root := Option.some.inj (hl₀.symm.trans hl)
  subst hΩ
  obtain ⟨⟨b₀, r₀⟩, hget₀, hr₀e⟩ := Option.map_eq_some_iff.mp hl
  change r₀ = root₀ at hr₀e
  subst hr₀e
  have hlen := Env.curFrame_bindings_length_update Ω π.pos out
  rw [hlen] at hi
  have hbind := Env.bindings_update Ω π.pos out hget₀
  have hget' := hget
  rw [hbind] at hget
  by_cases hpos : i = π.pos
  · subst hpos
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget₀).1] at hget
    simp only [Option.some.injEq, Prod.mk.injEq] at hget
    obtain ⟨rfl, rfl⟩ := hget
    have hl' : (Ω.update π.pos out).lookup π.pos = some out := by simp [Env.lookup, hget']
    -- visibility of `Q`
    have hvis₀ : r₀.VisibleAlong Q := by
      by_cases hQ : ∃ (e : PathElem) (S' : PathElems), Q = π.projs ++ e :: S'
      · obtain ⟨e, S', rfl⟩ := hQ
        obtain ⟨hvπ, hvn⟩ := (Read.visibleAlong_append hwr.readback (e :: S')).mp hvis
        have hvπ₀ := (hwr.visibleAlong_iff π.projs fun e' S'' h' => by
          have := congrArg List.length h'
          simp at this).mp hvπ
        obtain ⟨d, hd, hdv⟩ := Value.visibleAlong_cons.mp hvn
        replace hd := hvc e d hd
        exact (Read.visibleAlong_append hm (e :: S')).mpr
          ⟨hvπ₀, Value.visibleAlong_cons.mpr ⟨d, hd, hdv⟩⟩
      · exact (hwr.visibleAlong_iff Q fun e S' h' => hQ ⟨e, S', h'⟩).mp hvis
    -- the activated reserved loan of the source
    obtain ⟨c₀, hrK₀⟩ : ∃ c₀, Read r₀ Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀) := by
      rcases EnvWrite.keepPin_read_back hl hm hpa hw hc (ρ := ⟨π.pos, Q⟩) (.base hl' hrK) with
        ⟨hρ, -⟩ | hr₀ | ⟨e, S', y, -, -, hry, hwy, -⟩
      · have hQπ : Q = π.projs := congrArg Path.projs hρ
        subst hQπ
        exact absurd hvis₀ hnvis
      · cases hr₀ with
        | base hl₂ hr₂ =>
            change Ω.lookup π.pos = _ at hl₂
            rw [hl] at hl₂
            cases hl₂
            exact ⟨c, hr₂⟩
      · obtain ⟨c₀, rfl⟩ := Write.cons_inv_activatedResLoan hwy
        cases hry with
        | base hl₂ hr₂ =>
            change Ω.lookup π.pos = _ at hl₂
            rw [hl] at hl₂
            cases hl₂
            exact ⟨c₀, hr₂⟩
    -- the mutable borrow of the source
    obtain ⟨w₀, hrM₀⟩ : ∃ w₀, Read r₀ (Q ++ .loan :: .loan :: R)
        (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w₀) := by
      rcases EnvWrite.keepPin_read_back hl hm hpa hw hc
          (ρ := ⟨π.pos, Q ++ .loan :: .loan :: R⟩) (.base hl' hrM) with
        ⟨-, he⟩ | hr₀ | ⟨e, S', y, -, -, hry, hwy, -⟩
      · exact absurd he.symm (hnmb _ _ _ _ _ _)
      · cases hr₀ with
        | base hl₂ hr₂ =>
            change Ω.lookup π.pos = _ at hl₂
            rw [hl] at hl₂
            cases hl₂
            exact ⟨w, hr₂⟩
      · obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwy
        cases hry with
        | base hl₂ hr₂ =>
            change Ω.lookup π.pos = _ at hl₂
            rw [hl] at hl₂
            cases hl₂
            exact ⟨w₀, hr₂⟩
    -- the pin path
    have hpa₀ : r₀.PinAlong (Q ++ .loan :: .loan :: R) := by
      by_cases hext : ∃ T, Q ++ .loan :: .loan :: R = π.projs ++ T
      · obtain ⟨T, hT⟩ := hext
        rw [hT] at hpa' ⊢
        have hnt : nt.PinAlong T := hpa'.append_left hwr.readback
        have hold : old.PinAlong T := by
          cases T with
          | nil => trivial
          | cons e T =>
              obtain ⟨d, hd, hdp⟩ := Value.pinAlong_cons.mp hnt
              replace hd := hpc e d hd
              exact Value.pinAlong_cons.mpr ⟨d, hd, hdp⟩
        exact Value.PinAlong.append_read hold hpa hm
      · exact hwr.pinAlong_back hpa' fun U hU => hext ⟨U, hU⟩
    exact h π.pos x r₀ Q R a τ_p₁ τ_c₁ β τ_f c₀ ℓ α₀ α τ_p_0 τ_p w₀ b τ'_p τ'_c hi hget₀ hSx
      hvis₀ hrK₀ hrM₀ hpa₀ hst hb hh
  · rw [List.getElem?_set_ne (Ne.symm hpos)] at hget
    exact h i x root' Q R a τ_p₁ τ_c₁ β τ_f c ℓ α₀ α τ_p_0 τ_p w b τ'_p τ'_c hi hget hSx hvis hrK
      hrM hpa' hst hb hh

/-- Proof-only (round m348A, X5-E of `reports/bc3-wC-m246.md`): **a P-DEMOTE candidate of the (RL)
    shape** — `M`'s path in the field `k` (value `c`) of the folded value read at `Q` crosses, at
    the `SLPathFP` prefix `R₁`, a live reservation `u = RL(true, ℓ', a₀, a, σ_p, v_c, vis, b₀, b,
    σ_f, σs)` whose current holds the rest of the path (`P' = R₁ ++ loan :: R₂`); its
    de-reservation with the current kept (`RL(false, …, ∅, …, v_c, true, …)`, P-DEMOTE's write) has
    `v_c` LLBCα-forgettable and BC-below its promise at `∅` (the leaf `Subtype.dresKept_m339A`), the
    mutable borrows crossed on `R₁` keep their contents typed (P-DEMOTE's crossing premise), `u`'s
    hard initial lifetimes are frozen or hidden when its ancestors are forget-free (P-DEMOTE's
    hard clause at `u`; the strict prefixes are hard-free on an `SLPathFP` path), and the new field
    re-checks against `K`'s field type. -/
def Env.FoldDemoteCand_m348A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (T : String) (n : Nat) (hdr : Option AdtHeader)
    (τs : List BC.Ty) (ηs : List Lifetime) (ζ : Option Lifetime) (k : Nat) (c : Value)
    (P' : PathElems) : Prop :=
  ∃ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (R₁ R₂ : PathElems) (R₁' : BC.PathElems)
    (ℓ' : LoanId) (a₀ : Lifetime) (a : Option Lifetime) (σ_p : BC.Ty) (v_c : Value) (vis : Bool)
    (b₀ : Lifetime) (b : Option Lifetime) (σ_f : BC.Ty) (σs : List BC.Ty) (f' : Value),
    hdr = some (αs, θ₀) ∧ P' = R₁ ++ .loan :: R₂ ∧ c.SLPathFP R₁ R₁' ∧
    Read c R₁ (.resLoan true ℓ' a₀ a σ_p v_c vis b₀ b σ_f σs) ∧
    Write c R₁ (.resLoan false ℓ' a₀ none σ_p v_c true b₀ b σ_f σs) f' ∧
    Forgettable D Δ (Env.hctx Γ Ω) ∅ true v_c ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC σ_p ∧
    (∀ P₁ P₂ ℓ₁ α₁ α₁' τ₁ τ₂ w₁ w₂, R₁ = P₁ ++ .deref :: P₂ →
      Read c P₁ (.mutBorrow ℓ₁ α₁ α₁' τ₁ τ₂ w₁) →
      Write w₁ P₂ (.resLoan false ℓ' a₀ none σ_p v_c true b₀ b σ_f σs) w₂ →
      ∀ Θ, HasType D Δ Θ ∅ w₁ τ₂ → HasType D Δ Θ ∅ w₂ τ₂) ∧
    (c.ForgetFreeAlong R₁ →
      ∀ z ∈ (Value.resLoan true ℓ' a₀ a σ_p v_c vis b₀ b σ_f σs).hardInitLfts,
        z ∈ Γ.frozen ∨ z ∈ Ω.hidden) ∧
    ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          f'.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- **A current-frame P-DEMOTE candidate is the walk's fourth outcome** (round m348A, X5-E: the
    first producer of the cascade's P-DEMOTE `Env.DemoteStepAtDepthFC`; its outer covers clause is
    vacuous in the current frame): one cascade step; the fresh kill-steps are those of the
    borrows crossed strictly above `u` on `M`'s path (vacuous in the current frame,
    `Env.WalkViolator.crossed_fksAt_m230I`; below `u` nothing changes, `u`'s children are kept,
    `Env.fksFresh_sameChildren_m335A`); the write is inside a folded value, at an invisible
    position, so `Env.ArlDeadRegionProtOn` is kept; the live reservations drop by one
    (`Env.DemoteStepAtDepthF.rlTrueCount_lt`). -/
theorem Env.exitLiveWalk_foldDemote_m348A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems} {k : Nat}
    {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {c : Value}
    (hπ : π.projs = Q ++ .field k :: P')
    (hrK : Read root Q (.adt T n false hdr τs vs ηs ζ φ))
    (hpQ : root.PinAlong Q) (hk : vs[k]? = some c) (hcur : ¬ Ω.OutsideCurFrame π)
    (h : Env.FoldDemoteCand_m348A D Δ Γ Ω root Q T n hdr τs ηs ζ k c P') :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨αs, θ₀, R₁, R₂, R₁', ℓ', a₀, a, σ_p, v_c, vis, b₀, b, σ_f, σs, f', rfl, hP', hsR, hrN,
    hwN, hfl, hsub, hcross, hhd, hre⟩ := h
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hget := hv.get
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  obtain ⟨hkl, rfl⟩ := List.getElem?_eq_some_iff.mp hk
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem) hQs
  obtain ⟨hwff, -⟩ := hwfK.foldedField hkl
  have hPf : vs[k].FoldedSpineAlong R₁ := Value.LoanSpineAlong.foldedSpine R₁ hsR.loanSpine
  have hwfn := Value.WellFormed.read_at_spine hrN hwff hPf
  have hseq := hwfn.2.2.2.2.2.2.1
  have hhard : ∀ P₂ S₂ y, R₁ = P₂ ++ S₂ → Read vs[k] P₂ y → vs[k].ForgetFreeAlong P₂ →
      ∀ z ∈ y.hardInitLfts, z ∈ Γ.frozen ∨ z ∈ Ω.hidden := by
    intro P₂ S₂ y hPS hy hff z hz
    by_cases hS : S₂ = []
    · subst hS
      rw [List.append_nil] at hPS
      subst hPS
      cases Read.det hy hrN
      exact hhd hff z hz
    · rw [hsR.hardInit_strict P₂ S₂ hPS hS hy] at hz
      exact absurd hz (Finset.notMem_empty z)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs ζ φ)
  have hstep : Env.DemoteStepAtDepthFC D Δ Γ π.pos Ω (Ω.update π.pos out) :=
    ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hkl, R₁, ℓ', a₀, b₀, a, b, σ_p, v_c, vis,
      σ_f, σs, f', hget, hQs, hrK, hwK, hwfK, hsR.loanSpine, hrN, hwN,
      fun _ => Subtype.dresKept_m339A hseq hfl hsub, hwfn.dresKept_m339A hsub hfl, hcross, hhard,
      hre, fun ho => absurd ho hcur, rfl⟩
  have hcs : Env.ExitCascadeStep D Δ Γ Ω (Ω.update π.pos out) :=
    ⟨π.pos, .inr (.inr (.inr (.inr (.inl hstep))))⟩
  obtain ⟨-, -, -, -, -, hhid₁, hanc₁, -, -⟩ := hcs.facts hv.inv.toCore hv.pre
  have hPr₁ : Env.prot Γ (Ω.update π.pos out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [hanc₁]
  have hK₁ : Env.hctx Γ (Ω.update π.pos out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hhid₁]) fun q => by rw [hanc₁]
  have hch₁ : ∀ a', Env.chain Ω a' = Env.chain (Ω.update π.pos out) a' :=
    Env.chain_congr_perm (fun z => by rw [hhid₁]) fun q => by rw [hanc₁]
  have hget' : vs[k]? = some vs[k] := List.getElem?_eq_getElem hkl
  have hrAll : Read root (Q ++ .field k :: R₁) (.resLoan true ℓ' a₀ a σ_p v_c vis b₀ b σ_f σs) :=
    hrK.append (.fieldAdt rfl hget' rfl hrN)
  have hwAll : Write root (Q ++ .field k :: R₁)
      (.resLoan false ℓ' a₀ none σ_p v_c true b₀ b σ_f σs) out :=
    Write.append hrK (.fieldAdt rfl hget' rfl rfl hwN) hwK
  have hwE : EnvWrite Ω ⟨π.pos, Q ++ .field k :: R₁⟩
      (.resLoan false ℓ' a₀ none σ_p v_c true b₀ b σ_f σs) (Ω.update π.pos out) :=
    .base hl hwAll rfl
  have hch : ∀ e, (Value.resLoan false ℓ' a₀ none σ_p v_c true b₀ b σ_f σs).childAt e =
      (Value.resLoan true ℓ' a₀ a σ_p v_c vis b₀ b σ_f σs).childAt e :=
    fun e => Value.childAt_dresKept_m339A e
  have hnmb : ∀ ℓ₁ α₁ a₁ τ₁ τ₂ w₁,
      Value.resLoan false ℓ' a₀ none σ_p v_c true b₀ b σ_f σs ≠ .mutBorrow ℓ₁ α₁ a₁ τ₁ τ₂ w₁ :=
    fun _ _ _ _ _ _ h => by cases h
  have hctK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).IsContentContainer := trivial
  have hπ' : π.projs = (Q ++ .field k :: R₁) ++ .loan :: R₂ := by rw [hπ, hP']; simp
  -- the fresh kill-steps: the borrows crossed strictly above `u` on `M`'s path
  have hfr : Env.FksFresh D Δ Γ Ω (Ω.update π.pos out) := by
    refine Env.fksFresh_sameChildren_m335A hget hrK hctK hrAll hwAll hch hnmb
      fun q ℓ₁ β₀ β' σ_0 σ u' S₁ S₂ hqp hS₁ hproj _ _ ⟨u₀, hr₀⟩ => ?_
    obtain ⟨qp, qs⟩ := q
    simp only at hqp hproj
    subst hqp
    have hcr : Read root qs (.mutBorrow ℓ₁ β₀ β' σ_0 σ u₀) := by
      cases hr₀ with
      | base hl' hr' =>
          rw [hl] at hl'
          cases hl'
          exact hr'
    have hπq : π.projs = qs ++ (S₁ ++ .loan :: R₂) := by
      rw [hπ', hproj, List.append_assoc]
    have hne : S₁ ++ .loan :: R₂ ≠ [] := by simp
    refine hv.crossed_fksAt_m230I hπq hne hcr hcur hhid₁ hPr₁
      (fun ho => Env.OutsideCurFrame.of_update_m146D ho) (fun hi => ?_) σ u'
    have hpk := Env.posKept_of_write hwE ⟨π.pos, qs⟩ fun e' T' hqe => by
      have h₁ := congrArg (fun p : Path => p.projs.length) hqe
      simp only [Path.append_projs, List.length_append, List.length_cons] at h₁
      have h₂ := congrArg List.length hproj
      simp only [List.length_append, List.length_cons] at h₂
      have h₃ := List.length_pos_of_ne_nil hS₁
      omega
    exact Env.InsideFoldedHidingChain.transport (fun η hη => hch₁ β₀ ▸ hη)
      (And.left (And.right hpk)) hi
  -- `Env.ArlDeadRegionProtOn`: the write is inside a folded value, at an invisible position
  have hpN : root.PinAlong (Q ++ .field k :: R₁) := by
    have hpa := hv.pinAlong
    rw [hπ'] at hpa
    exact Value.PinAlong.prefix hpa
  have hnvisN : ¬ root.VisibleAlong (Q ++ .field k :: R₁) := by
    intro hvis
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvis hrK)
    simp [Value.visibleChildAt] at hd
  have hkeep : ∀ S'', Env.ArlDeadRegionProtOn S'' Γ Ω →
      Env.ArlDeadRegionProtOn S'' Γ (Ω.update π.pos out) := fun _ hS =>
    hS.of_fewerChildrenInvis_m339A (π := ⟨π.pos, Q ++ .field k :: R₁⟩) hl hrAll hpN hnvisN hwE
      (fun e => (hch e).symm)
      (fun e d hd => by
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt] at hd)
      (fun e d hd => by
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.pinChildAt] at hd)
      (fun _ _ _ _ _ _ h => by cases h) hK₁ hhid₁ hPr₁
  exact ⟨Ω.update π.pos out, .single hcs, hkeep,
    .inr (.inr (.inr (.inl ⟨hfr, hstep.toF.rlTrueCount_lt⟩)))⟩

/-! ### Round m350B (X4 of `reports/bc3-wA-m348.md`): RightForget at a live region of the field
    descent, the fold-field WRAP-V -/

/-- **WRAP-V in a folded field at the node judgement ending the field descent** (round m350B; the
    End-exit twin of the fold pass's `Env.FoldWrapVStep.of_fieldDesc`, with (CF) at the violator's
    position): the descent of the field typing along the BC image `R'` of `M`'s `SLPathFP` path `R`
    ends at a prefix `P₁` by Subtype-MutableLoan-RightForget at a region `ρ` not dead; the node `N`
    of the field at the matching prefix is wrapped as the self-typed `VML(ρ, ρ, N, toBC N, [])`
    (index-free premises: Subtype-Refl, `N`'s forgettability at `inside = true`), the field
    re-checked by the descent's rebuild with the leaf `BC.SubtypeTF.selfRecheck_fwv`. -/
theorem Env.ExitWrapVStepFld_m350B.of_fieldDesc {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} {R : PathElems} {R' P₁ P₂ : BC.PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {T_d : BC.TypeDecl} {u₁ τ' : BC.Ty} {ρ : Option Lifetime} {Α' : BC.LftSet}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)) (hk : k < vs.length)
    (hsR : vs[k].SLPathFP R R') (hrM : Read vs[k] R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hbR : PathElem.bot ∉ R) (hvR : vs[k].NoVmlAlong R) (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hPe : R' = P₁ ++ P₂) (hst : BC.Ty.LoanAtFP vs[k].toBC P₁ u₁)
    (hρ : ¬ BC.LftDead (Env.hctx Γ Ω) ρ)
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α' u₁ τ')
    (hfg : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true u₁)
    (hrb : ∀ w σ', BC.Ty.LoanReplaceFP vs[k].toBC P₁ u₁ w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hfrm : (i < Ω.curFrame.bindings.length ∧
        Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .field k :: R⟩) ∨
      (Ω.curFrame.bindings.length ≤ i ∧
        (∀ ρ₀, ρ = some ρ₀ → ρ₀ ∈ Γ.frozen ∧ ρ₀ ∉ Ω.hidden) ∧ Value.NoMbCross_m280A vs[k] R ∧
        (Env.OuterMbSyn_m353I Γ Ω → root.InArlArbContent Q))) :
    ∃ out, Env.ExitWrapVStep D Δ Γ Ω (Ω.update i out) := by
  obtain ⟨ρ₀, rfl, hρl⟩ : ∃ ρ₀, ρ = some ρ₀ ∧ BC.LftLive (Env.hctx Γ Ω) ρ₀ := by
    cases ρ with
    | none => exact absurd (.emptyDead rfl) hρ
    | some ρ₀ =>
        refine ⟨ρ₀, rfl, ?_⟩
        by_contra hn
        exact hρ (.dead rfl hn)
  obtain ⟨R₁, R₂, rfl, hs₁, -⟩ := Value.SLPathFP.split_fwv hsR hPe
  obtain ⟨N, hrN, hR₂⟩ := hrM.split
  cases BC.Ty.LoanAtFP.det_fwv hst (hs₁.read_toBC hrN)
  /- the frame clause: (CF) in the current frame; in an outer frame `ρ` frozen and not hidden, no
     crossing, a hard-free spine (`Value.SLPathFP.hardInit_strict`; the end node is `M` or a strict
     node of `M`'s path) -/
  have hfr : Env.WrapVFldFrame_m350B D Δ Γ Ω i (Q ++ .field k :: R₁) vs[k] R₁ ρ₀ N.toBC := by
    rcases hfrm with ⟨hcur, hcf⟩ | ⟨hge, hρc, hnc, harl⟩
    · exact .inl ⟨hcur, hcf.prefix_m243A (S := R₂) (by simp only [List.cons_append,
        List.append_assoc])⟩
    · obtain ⟨hρf, hρh⟩ := hρc ρ₀ rfl
      refine .inr ⟨hge, hρf, hρh, fun P₁ S hP hS => hnc P₁ (S ++ R₂)
        (by rw [hP, List.append_assoc]) (by simp [hS]), fun P' S y hPS hy => ?_, ⟨Α', hfg⟩,
        fun hB x' root' hb' => ?_⟩
      swap
      · /- round m372B: under `outer_mb_syn`, in activated content above the fold -/
        rw [hget] at hb'
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
        exact (harl hB).append_m372B _
      by_cases hSR : S ++ R₂ = []
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hSR
        rw [List.append_nil] at hPS
        subst hPS
        obtain rfl := Read.det hy hrN
        obtain rfl := Read.det hR₂ (.base rfl rfl)
        rfl
      · exact hsR.hardInit_strict P' (S ++ R₂) (by rw [hPS, List.append_assoc]) hSR hy
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  set Γh := Env.hctx Γ Ω
  have hP : vs[k].LoanSpineAlong false R₁ := hs₁.loanSpine
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  -- the node's well-formedness and forgettability
  have hKspine : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedSpineAlong
      (.field k :: R₁) :=
    ⟨vs[k], List.getElem?_eq_getElem hk, Value.LoanSpineAlong.foldedSpine R₁ hP⟩
  have hnwf := Value.WellFormed.read_at_spine
    (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrN⟩) hwfK hKspine
  simp only [Value.alphaAt, List.getElem?_eq_getElem hk] at hnwf
  have hrAll : Read root (Q ++ .field k :: R₁) N :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  have hEN : EnvRead Ω ⟨i, Q ++ .field k :: R₁⟩ N := .base hl hrAll
  have halN : N.AllValidLifetimes Γh :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrAll
  have hHLN : N.HiddenLive Γh := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEN.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ .field k :: R₁ := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, false_or, not_or]
    exact ⟨hQ.var_bot_not_mem.2, (Value.LoanSpineAlong.foldedSpine R₁ hP).var_bot_not_mem.2⟩
  have hancN : N.AnchorsDead Γh := Read.anchorsDead_of_binding hhw hmem hrAll hbot
  have hforg := Forgettable.of_toBC hD hnwf halN rfl hfg.change_alpha_inside hHLN hancN
  have hNwf : N.toBC.WellFormed D Δ.toBC := (hnwf.weak hD).toBCWF
  have hNal : N.toBC.ValidLifetimes Γh := toBC_allLive (hnwf.weak hD) halN rfl
  -- the write and the new field's re-check
  obtain ⟨f', hwP⟩ := read_write_exists hrN (.virtualMutLoan ρ₀ ρ₀ N N.toBC [])
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  refine ⟨out, .inr ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, none, φ, k, hk, R₁, N, f', ρ₀,
    N.toBC, hget, hQ, hrK, hwK, hwfK, hP, hrN, hwP, hnwf, hρl, .reflOld rfl, hforg, hNwf,
    hNal, fun T_d' hT' _ => ?_,
    ⟨R₂, ℓ, α₀, α, τ_p_0, τ_p, w, hR₂, fun hb => hbR (List.mem_append_right _ hb),
      hvR.drop hrN⟩, hfr, rfl⟩⟩
  cases hT.unique hT'
  have hrep := hs₁.write_toBC hrN hwP
  have hvml : (Value.virtualMutLoan ρ₀ ρ₀ N N.toBC []).toBC =
      .mutLoan (BC.LftVar.ofOpt (some ρ₀)) N.toBC := by
    simp [Value.toBC, latestFuture]
  have hleaf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
      (Value.virtualMutLoan ρ₀ ρ₀ N N.toBC []).toBC (.mutLoan (BC.LftVar.ofOpt (some ρ₀)) τ') :=
    hvml ▸ BC.SubtypeTF.selfRecheck_fwv hkill hfg
  simp only [BC.LftCtx.killOpt]
  exact (hrb _ _ hrep hleaf).toSubtype

/-- Proof-only (round m350B, X4 of `reports/bc3-wA-m348.md`): **a RightForget outcome of the field
    descent at a live region** — in the field `k` (value `c`) of the folded value read at `Q`
    (header `(αs, θ₀)`, declaration `T_d`), the descent of the field typing along the BC image `Q'`
    of `M`'s `SLPathFP` path `P'` ends at a prefix `P₁` (node `u₁`) by
    Subtype-MutableLoan-RightForget at a region `ρ` not dead (`BC.SubtypeTF.ArlPreJ`'s second
    disjunct), with the descent's rebuild. -/
def Env.FoldDescRF_m350B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (T : String) (n : Nat) (hdr : Option AdtHeader)
    (τs : List BC.Ty) (ηs : List Lifetime) (k : Nat) (c : Value) (P' : PathElems) : Prop :=
  ∃ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (T_d : BC.TypeDecl) (Q' P₁ P₂ : BC.PathElems)
    (u₁ τ' : BC.Ty) (ρ : Option Lifetime) (Α' : BC.LftSet),
    hdr = some (αs, θ₀) ∧ D.HasTypeDecl T T_d ∧ c.SLPathFP P' Q' ∧ Q' = P₁ ++ P₂ ∧
    BC.Ty.LoanAtFP c.toBC P₁ u₁ ∧
    ∃ _ : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      ¬ BC.LftDead (Env.hctx Γ Ω) ρ ∧
      BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α' u₁ τ' ∧
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true u₁ ∧
      ∀ w σ', BC.Ty.LoanReplaceFP c.toBC P₁ u₁ w σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- Proof-only (round m350B, X4 in an OUTER frame): **the RightForget outcome of the field descent
    with the outer clauses of the fold-field WRAP-V** — `Env.FoldDescRF_m350B`'s data, the region
    `ρ` frozen and not hidden (the new VML is then no landing subject the stored clauses ask, and
    covers itself), and no mutable borrow crossed on `M`'s path in the field
    (`Value.NoMbCross_m280A`: the crossed borrows keep their BC view). -/
def Env.FoldDescRFOut_m350B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (T : String) (n : Nat) (hdr : Option AdtHeader)
    (τs : List BC.Ty) (ηs : List Lifetime) (k : Nat) (c : Value) (P' : PathElems) : Prop :=
  ∃ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (T_d : BC.TypeDecl) (Q' P₁ P₂ : BC.PathElems)
    (u₁ τ' : BC.Ty) (ρ : Option Lifetime) (Α' : BC.LftSet),
    hdr = some (αs, θ₀) ∧ D.HasTypeDecl T T_d ∧ c.SLPathFP P' Q' ∧ Q' = P₁ ++ P₂ ∧
    BC.Ty.LoanAtFP c.toBC P₁ u₁ ∧
    ∃ _ : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      ¬ BC.LftDead (Env.hctx Γ Ω) ρ ∧
      BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α' u₁ τ' ∧
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true u₁ ∧
      (∀ w σ', BC.Ty.LoanReplaceFP c.toBC P₁ u₁ w σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
      (∀ ρ₀, ρ = some ρ₀ → ρ₀ ∈ Γ.frozen ∧ ρ₀ ∉ Ω.hidden) ∧ Value.NoMbCross_m280A c P'

/-- **The outer RightForget outcome with the outer clauses is the walk's WRAP-V outcome** (round
    m350B, X4 in an outer frame): the fold-field arm of `Env.ExitWrapVStep` in its outer form. -/
theorem Env.exitLiveWalk_foldDescRFOut_m350B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems} {k : Nat}
    {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {c : Value}
    (hπ : π.projs = Q ++ .field k :: P')
    (hrK : Read root Q (.adt T n false hdr τs vs ηs ζ φ))
    (hpQ : root.PinAlong Q) (hk : vs[k]? = some c) (hout : Ω.OutsideCurFrame π)
    (h : Env.FoldDescRFOut_m350B D Δ Γ Ω root Q T n hdr τs ηs k c P') :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨αs, θ₀, T_d, Q', P₁, P₂, u₁, τ', ρ, Α', rfl, hT, hsQ, hPe, hst, hk', hρ, hkill, hfg,
    hrb, hρc, hnc⟩ := h
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hv.get
  have hζ : ζ = none := Read.adt_anchor_none hhw (p := (.named x, root)) hmem hrK
    hpQ.bot_not_mem
  subst hζ
  obtain ⟨hkl, hkc⟩ := List.getElem?_eq_some_iff.mp hk
  subst hkc
  have hrM : Read vs[k] P' (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := by
    have hrr := hv.read
    rw [hπ] at hrr
    obtain ⟨m, hm, hmr⟩ := hrr.split
    cases Read.det hm hrK
    obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hmr
    simp only [Value.childAt, List.getElem?_eq_getElem hkl, Option.some.injEq] at hc'
    subst hc'
    exact hcr
  have hPf := Value.LoanSpineAlong.foldedSpine P' hsQ.loanSpine
  obtain ⟨out, hstep⟩ := Env.ExitWrapVStepFld_m350B.of_fieldDesc hwfL hhw
    hv.get (Value.PinAlong.foldedSpine Q hpQ) hrK hkl hsQ hrM hPf.var_bot_not_mem.2
    (Value.FoldedSpineAlong.noVml hPf) hT hk' hPe hst hρ hkill hfg hrb (.inr ⟨hout, hρc, hnc,
      /- round m372B: under `outer_mb_syn` the violator is in activated content, which its
         `SLPathFP` path in the field does not enter: the fold is -/
      fun hB => Value.inArl_field_m372B hrK (List.getElem?_eq_getElem hkl) hsQ.not_inArl_m372B
        (hπ ▸ hv.outerArl_m372B hout hB)⟩)
  exact ⟨Ω, .refl, fun _ h => h,
    .inr (.inr (.inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep⟩))))⟩

/-- **The RightForget outcome of the field descent, current frame, is the walk's WRAP-V outcome**
    (round m350B, X4): the fold-field arm of `Env.ExitWrapVStep`
    (`Env.ExitWrapVStepFld_m350B.of_fieldDesc`), (CF) at the violator's position
    (`Env.WalkViolator.crossNonSubj_m230I`); the fold is unanchored (it lies on a pin path). -/
theorem Env.exitLiveWalk_foldDescRF_m350B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems} {k : Nat}
    {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {c : Value}
    (hπ : π.projs = Q ++ .field k :: P')
    (hrK : Read root Q (.adt T n false hdr τs vs ηs ζ φ))
    (hpQ : root.PinAlong Q) (hk : vs[k]? = some c) (hcur : ¬ Ω.OutsideCurFrame π)
    (h : Env.FoldDescRF_m350B D Δ Γ Ω root Q T n hdr τs ηs k c P') :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨αs, θ₀, T_d, Q', P₁, P₂, u₁, τ', ρ, Α', rfl, hT, hsQ, hPe, hst, hk', hρ, hkill, hfg,
    hrb⟩ := h
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hv.get
  have hζ : ζ = none := Read.adt_anchor_none hhw (p := (.named x, root)) hmem hrK
    hpQ.bot_not_mem
  subst hζ
  obtain ⟨hkl, hkc⟩ := List.getElem?_eq_some_iff.mp hk
  subst hkc
  have hrM : Read vs[k] P' (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := by
    have hrr := hv.read
    rw [hπ] at hrr
    obtain ⟨m, hm, hmr⟩ := hrr.split
    cases Read.det hm hrK
    obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hmr
    simp only [Value.childAt, List.getElem?_eq_getElem hkl, Option.some.injEq] at hc'
    subst hc'
    exact hcr
  have hPf := Value.LoanSpineAlong.foldedSpine P' hsQ.loanSpine
  have hcf : Env.CrossNonSubj_m230I Γ Ω ⟨π.pos, Q ++ .field k :: P'⟩ :=
    hv.crossNonSubj_m230I hcur (S₁ := []) (by rw [hπ, List.append_nil])
  obtain ⟨out, hstep⟩ := Env.ExitWrapVStepFld_m350B.of_fieldDesc hwfL hhw
    hv.get (Value.PinAlong.foldedSpine Q hpQ) hrK hkl hsQ hrM hPf.var_bot_not_mem.2
    (Value.FoldedSpineAlong.noVml hPf) hT hk' hPe hst hρ hkill hfg hrb (.inl ⟨Nat.lt_of_not_le hcur, hcf⟩)
  exact ⟨Ω, .refl, fun _ h => h,
    .inr (.inr (.inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep⟩))))⟩

/-! ### Round m398A: a Dead-Right node outcome below hidden shared loans (`DRWrap398.lean`) -/

/-- Proof-only (round m398A): **a Dead-Right node outcome of the (SL) field descent, at an LLBCα
    node satisfying `W`** — in the field `k` (value `c`) of the folded value read at `Q` (header
    `(αs, θ₀)`, declaration `T_d`), the descent of the field typing along the BC image `Q'` of `M`'s
    `SLPathFP` path `P'` ends at the BC prefix `P₁` (node `u₁`) by Subtype-MutableBorrow- or
    Subtype-SharedBorrow-Dead-Right (`BC.SubtypeTF.ArlPreJ`'s third disjunct), with the descent's
    rebuild; `C` is an LLBCα node of `M`'s path at an `SLPathFP` prefix `R₁` with BC image `P₁`
    (so `C.toBC = u₁`). -/
def Env.FoldDescDRN_m398A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (T : String) (n : Nat) (hdr : Option AdtHeader)
    (τs : List BC.Ty) (ηs : List Lifetime) (k : Nat) (c : Value) (P' : PathElems)
    (W : Value → Prop) : Prop :=
  ∃ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (T_d : BC.TypeDecl) (P₁ : BC.PathElems)
    (u₁ t : BC.Ty) (Α' : BC.LftSet) (R₁ R₂ : PathElems) (C : Value),
    hdr = some (αs, θ₀) ∧ D.HasTypeDecl T T_d ∧ P' = R₁ ++ R₂ ∧ c.SLPathFP R₁ P₁ ∧
    Read c R₁ C ∧ C.toBC = u₁ ∧ W C ∧
    ∃ _ : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      (((∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty), t = .mutBorrow β τ'_p τ'_c ∧
          BC.LftDead (Env.hctx Γ Ω) β) ∨
        (∃ (β : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow β τ' ∧
          BC.LftDead (Env.hctx Γ Ω) β)) ∧
        BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false u₁ ∧ BC.Compat D u₁ t) ∧
      BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] t ∧
      ∀ w σ', BC.Ty.LoanReplaceFP c.toBC P₁ u₁ w σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w t →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]

/-- **The Dead-Right node outcome of the (SL) descent, at the node below the hidden shared loans**
    (round m398A): a Dead-Right node judgement of `hcase`'s (SL) descent is a
    `Env.FoldDescDRN_m398A` at an LLBCα node that is no hidden shared loan (split the LLBCα path at
    the BC prefix, `Value.SLPathFP.split_fwv`, then peel the hidden shared loans,
    `Value.SLPathFP.peelHid_m398A`). -/
theorem Env.FoldDescDRN_m398A.of_desc {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {root : Value} {Q P' : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {ηs : List Lifetime} {k : Nat} {c : Value} {Q' : BC.PathElems}
    {T_d : BC.TypeDecl} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hT : D.HasTypeDecl T T_d) (hsQ : c.SLPathFP P' Q')
    (hrM : Read c P' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    {P₁ P₂ : BC.PathElems} {u₁ t : BC.Ty} {Α' : BC.LftSet} (hP : Q' = P₁ ++ P₂)
    (hst : BC.Ty.LoanAtFP c.toBC P₁ u₁)
    (hdr : ((∃ (β : Option Lifetime) (τ'_p τ'_c : BC.Ty), t = .mutBorrow β τ'_p τ'_c ∧
          BC.LftDead (Env.hctx Γ Ω) β) ∨
        (∃ (β : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow β τ' ∧
          BC.LftDead (Env.hctx Γ Ω) β)) ∧
        BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false u₁ ∧ BC.Compat D u₁ t)
    (htg : BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] t)
    (hrb : ∀ w σ', BC.Ty.LoanReplaceFP c.toBC P₁ u₁ w σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w t →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) σ'
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) :
    Env.FoldDescDRN_m398A D Δ Γ Ω root Q T n (some (αs, θ₀)) τs ηs k c P'
      (fun C => ∀ (ℓ : LoanId) (α : Option Lifetime) (v : Value), C ≠ .shrLoan false ℓ α v) := by
  obtain ⟨R₁, R₂, rfl, hs₁, hrest⟩ := Value.SLPathFP.split_fwv hsQ hP
  obtain ⟨N, hrN, hR₂⟩ := hrM.split
  obtain ⟨R₀, R₃, C, rfl, hs₀, hr₀, hto, -, -, hC⟩ :=
    Value.SLPathFP.peelHid_m398A (hrest hrN) hR₂ (fun _ _ _ h => by cases h)
  have hu : N.toBC = u₁ := BC.Ty.LoanAtFP.det_fwv (hs₁.read_toBC hrN) hst
  have hs₁₀ : c.SLPathFP (R₁ ++ R₀) P₁ := by
    simpa using Value.SLPathFP.append_m361I hs₁ hrN hs₀
  exact ⟨αs, θ₀, T_d, P₁, u₁, t, Α', R₁ ++ R₀, R₃, C, rfl, hT, by rw [List.append_assoc], hs₁₀,
    hrN.append hr₀, hto.trans hu, hC, hk', hdr, htg, hrb⟩

/-- **A Dead-Right node outcome at a node that is neither a hidden shared loan nor a loan /
    conditional wrapper is a Dead-Right outcome at a MUTABLE BORROW** (round m398A): the other
    `SLPathFP` nodes (box, tuple, constructed ADT) have a BC view of another shape than a borrow
    type (`BC.Compat.toShape`), and the end node is `M` itself; so the node is a mutable borrow and
    the outcome is `Env.FoldDescDRMB_m348A` (the shared Dead-Right disjunct is vacuous there:
    a mutable-borrow type has no shared-borrow shape). -/
theorem Env.FoldDescDRN_m398A.toDRMB {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {root : Value} {Q P' : PathElems} {T : String} {n : Nat} {hdr : Option AdtHeader}
    {τs : List BC.Ty} {ηs : List Lifetime} {k : Nat} {c : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hrM : Read c P' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hsP : ∃ Q', c.SLPathFP P' Q')
    (h : Env.FoldDescDRN_m398A D Δ Γ Ω root Q T n hdr τs ηs k c P'
      (fun C => (∀ (ℓ : LoanId) (α : Option Lifetime) (v : Value), C ≠ .shrLoan false ℓ α v) ∧
        ¬ C.DRWrapNode_m398A)) :
    Env.FoldDescDRMB_m348A D Δ Γ Ω root Q T n hdr τs ηs k c P' := by
  obtain ⟨αs, θ₀, T_d, P₁, u₁, t, Α', R₁, R₂, C, rfl, hT, rfl, hs₁, hrC, hto, ⟨hnh, hnw⟩, hk',
    ⟨hdead, hfB, hcomp⟩, htg, hrb⟩ := h
  obtain ⟨Q', hsQ⟩ := hsP
  obtain ⟨ℓc, αc₀, αc, τc_0, τc, wc, β, τ'_p, τ'_c, rfl, rfl, rfl, hβ⟩ :=
    hs₁.drNode_mb_m398A hsQ hrC hrM hto hnh hnw hdead hcomp
  exact ⟨αs, θ₀, T_d, R₁, R₂, P₁, ℓc, αc₀, αc, τc_0, τc, wc, Α', β, τ'_p, τ'_c, rfl, hT, rfl,
    hs₁, hrC, hk', htg, hrb, hβ, hfB, hcomp⟩

/-- **Walk branch (a): the last hidden node of `M`'s pin path is a folded value**, entered at its
    field `k`, the rest of the path being visible (`Value.PinAlong.lastHidden`).

    TODO(selfref) KI-d: TRUE-argued (design v17 R17.1, R16.5, R27.12; residue R-RLREC/P-RELAX).
    The rest of the path is a loan spine (`Value.VisibleAlong.loanSpine`). Sub-branches, by the
    declared field type of `k` along the spine (`BC.Ty.StructAt`):
    * **pin path** — a dead or `∅` bound `b` of `M`'s region: LOWER (`Env.LowerStepAtDepthF`,
      dead ↦ `∅`) then NORM (`Env.NormStepAtDepthF`); `M` normed at its pin path (first outcome,
      or the second through a reborrow taken first, R17.4); a visible live bound protects `α₀`
      (`Env.prot_of_liveLe`), a hidden one hidden by a fold on the path blocks pinning
      (`Value.PinnableAlong.not_hiding_le`) — both contradict the violator;
    * **wrapped** — a `⊥` region prefix (A): the fold-field WRAP (`Env.WrapStepAtDepthF.of_foldBot`,
      `of_foldBot_node`, `of_foldBot_anchor`), the third outcome;
    * **Demote** — a reserved loan with a current crossed on the spine, no crossed promise
      recording it: P-DEMOTE (`Env.DemoteStepAtDepthF`, `Value.demote_of_fieldTyping`) as the
      fourth `Env.WalkOutcome` (`rlTrueCount` decreases, `Env.DemoteStepAtDepthF.rlTrueCount_lt`; the
      live step recurses on `Env.WalkLt`); otherwise P-RELAX (the fold pass, w2), residue R-RLREC.
      The leaf premises (the Subtype-ReservedLoan step and the demoted node's well-formedness)
      follow from the path inversion `Env.pathInversion_resLoan` and `Value.demoteLeaf`
      (`PathInversionDemote.lean`). UNKNOWN, precisely: (i) the field typing at index `∅` of `K`
      (the R10.3 carry `Env.FoldedFieldsAtEmpty`, not established; `alphaAt` is non-empty below a
      visible shared loan); (ii) the D1 data come in a context `Γ'` below `Γ^Ω` at
      `filterLe Γ' α Α'` (`BC.SubtypeTF.resLoanLeaf_inv`), `Value.demoteLeaf` needs `Γ' = Γ^Ω`,
      `Α' = ∅` (no forgetting / shared loan wrapper of the image above the reserved loan);
      (iii) the RL-RL image is P-RELAX (w2); (iv) the crossing premise, the hard-initial premise
      and the field re-check (`BC.SubtypeTF.demotePath` under `DemoteImgOK`); (v) loan-content
      segments of `P` (shared / fake loans) between the field and the reserved loan — the path
      inversion covers structural `R` only. The spine premises
      (`NormSpineOK`/`SpineNodeS`/`LowerOK`/`WrapImgOK`) are conditions on the crossed promises'
      images (no reserved-loan type, variance), not consequences of a typing: UNKNOWN.
    Missing: the field-type case analysis along the spine, and the fresh kill-steps
    (`Env.FksFresh`) of the crossed spine borrows (crossing facts of the steps, tracked only).

    Round 11: the sub-case `Env.FoldWrapShape` (a structural path crossing no mutable borrow, the
    declared field type having `⊥` at the image of a prefix of `M`'s path) is mechanized in
    `Env.exitLiveWalk_foldedWrap`; this residue (**FOLDED-OTHER**) is the rest, with the verdicts
    above: the pin path (LOWER/NORM), the `⊥` reached through a loan spine or across a crossed
    mutable borrow, and Demote.

    Round 14: the direct NORM shape (`Env.FoldDirectNormShape`: `M` is the field itself, a
    mutable-borrow field type whose region is dead, live non-hidden, or one of `K`'s hidden
    lifetimes) is mechanized in `Env.exitLiveWalk_foldedDirect` and excluded here (`hnd`); round
    15 widens it from a visible `Q` to a revealable `Q` with a hidden-free index (`K` below a
    hidden folded value or an activated reserved borrow). Left of the direct case:
    * `Q` crossing an activated reserved **loan**'s content (not revealable: the first outcome is
      unavailable; R17.4's reborrow route through the second outcome needs `M`'s full form):
      TRUE-argued (R17.4). Round m33: **mechanized when the field type's dead clause
      `τ'_c ≤ τ'_p` holds in `Γ^Ω`** (a good header; `Env.FoldDirectNormShape`'s last conjunct,
      `Env.exitLiveWalk_foldedDirect`: the tie gives the full form, `HasType.full_of_deadClause`,
      the second outcome); left: a non-revealable `Q` with a **bad header** at the field type
      (the dead clause fails in `Γ^Ω`), the bad-header class of ARL-OTHER / R-NF-BAD, UNKNOWN;
    * a revealable `Q` whose index holds a hidden lifetime (a visible shared loan inside a folded
      value above `K`): UNKNOWN — the NORM re-check moves `filter(α)` of the index to `∅`, which
      needs that filter dead; a hidden unprotected `γ ≤ α` in it is not excluded;
    * a field-type region hidden by a fold other than `K`: UNKNOWN;
    * the reserved-borrow / loan-wrapped field types (P-DEMOTE/P-RELAX, as above).

    Round m6 (`reports/bc3-w4-m6.md` C3): the "dead anchor" slice of `reports/bc3-inv-deadclause-m8.md`
    §3.4 is the whole residue — a fold read along a `⊥`-free path of a binding is unanchored
    (`Read.adt_anchor_none`, `hidden_wf`), so `kill(Γ^Ω, ζ) = Γ^Ω` and the fold seal (the folded
    field typing of WF, at `Γ.killOpt ζ`) is already the field typing in `Γ^Ω` that every sub-case
    above starts from. The dead clause is therefore not what is missing; the open points are the
    ones listed (spine crossings' fresh kill-steps, Demote/P-RELAX, revealability of `Q`, hidden
    lifetimes of the index), plus, for a Dead-Right-only field tie (F-NORM), WRAP-DR of `M`, which
    needs `M`'s kill form at its view (not provided by FKS v2, see `Env.exitLive_arlOther_TODO`).

    Round m8: the Dead-Right part is excluded (`hDR`): a Dead-Right crossing of the field typing
    along a structural prefix of `M`'s path (`M` itself included) is WRAP-DR'd by
    `Env.exitLiveWalk_foldedDR` (DEAD-RIGHT-F at depth, any frame).
    Round m12 (walk policy, `reports/bc3-atk-gout.md` §3, regression crate GV): when the field
    type has a `⊥` on `M`'s path above a crossed mutable borrow, the outcome must be the WRAP at
    the **topmost** such `⊥` (crossing only the borrows above it), never a LOWER/NORM/PIN/WRAP at
    `M`. In GV the crossed `E` is an outer non-frozen subject whose promise names `M`'s hidden view,
    so any step below `E` breaks `E`'s forms and the simulation of the callee's later
    `reveal; End; write`. Not mechanized: it needs a fold-field WRAP with crossings above the `⊥`
    (`Env.FoldWrapShape` and `Env.ExitWrapStepField` forbid every crossing).
    Round m110A (`reports/bc3-wA-m110.md`): a P-DEMOTE of the cascade (`Env.DemoteStepAtDepthFC`)
    also records, in an outer frame, that the demotion keeps the forgettability of the demoted
    loan's strict ancestors on its spine (`Value.ForgetKeptAbove_m110A`), which this residue now
    owes for its demotions. Round m118A (`reports/bc3-wI-m115.md` Checkpoint 2): verdict of that
    clause **UNKNOWN** (not TRUE-argued as round m110A said: P-RELAX, `Subtype.relaxFoldedHeader`,
    re-types the header of a nested unanchored folded value and never changes a reservation's
    promise, so "P-RELAXed first" does not apply). Failing shape: a crossed **live reservation**
    `u = RL(true, …, a, τ_pu, v_cu, …)` strictly above the demoted reservation on `P`, with
    `kill(a) ⊢ toBC v_cu ≤ τ_pu` before the demotion and not after, i.e. `τ_pu` records the demoted
    reservation `res_loan c …` at its image with `c` live in `kill(a)` (round m110A's value-level
    instance, `Tests/M110ADemoteCoverScratch.lean`, kernel-checked); no alternative step exists
    there (demoting `u` needs its content below its promise at index `∅`, a `⊥`-wrap of `u` fails
    the field re-check, PIN applies to mutable borrows only). The shape needs the fold's field type
    to name one of the fold's existentials in a nested reserved-loan type: legal, not excluded by
    any known invariant, not crated. A weaker sufficient clause is stated in
    `reports/bc3-wI-m115.md` (`Value.CoverKeptAbove_m115I`).
    Round m137A: checked — the residue owes a walk outcome only; no part fed the removed step
    clauses (`Env.ActHidBelow_m128C`, the image clauses); unchanged.
    Round m189A (ENCL-WRAP, `reports/bc3-wA-m189.md`): narrowed by `hne` — no zero-crossing
    fold-field WRAP candidate at ANY folded value on `M`'s path (`Env.FoldEnclWrapCand_m189A`;
    such a candidate is the walk's WRAP outcome, `Env.exitLiveWalk_enclWrap_m189A`). This takes
    crate KFF-P (`reports/bc3-wI-m184.md` Checkpoint 3b: the `⊥` header of the ENCLOSING fold)
    out of the residue. Left of the "`⊥` across a crossed mutable borrow" item: every fold on the
    path whose field type has its `⊥` only below a crossed borrow, or above a node with a hard
    initial lifetime (crate KGFA-P: the WRAP of `M2` inside `K` crossing `X1`, kept in the kill
    contexts only — not attempted, it depends on the owed class, m184 Checkpoint 5). Verdict
    unchanged: **UNKNOWN**.
    Round m247A (CUR-4 of `reports/bc3-wI-m230.md`; m230I's `Env.FoldedOtherResO_m230I`): narrowed
    by `hncR` — in the CURRENT frame no prefix `P` of `P'` carries an (R) candidate of the field
    (`Env.FoldWrapCandR_m230I`: a node at a structural path of the field, forgettable, whose
    `⊥`-wrap keeps the field's re-check; NO clause on the crossed borrows). Such a candidate is the
    walk's WRAP outcome through the new current-frame crossing arm `Env.ExitWrapStepFieldC_m230I`
    (`Env.exitLiveWalk_foldCandR_cur_m247A`; crossed borrows are non-subjects by (CF)). This takes
    the current-frame half of the item "the `⊥` reached across a crossed mutable borrow" out of
    the residue whenever the field's re-check survives the wrap (crate GV's shape moved to the
    current frame; KGFA-P when `M2`'s wrap keeps the re-check). Left: that item in an OUTER frame
    (the bad-header / owed-class question, (D3)), the current-frame shapes with no (R)-passing node
    on the path (a congruent derivation down to `M`, m230I cp. 4 (c) item 2: NORM / LOWER), the
    pin-path items (LOWER / NORM / Demote / P-RELAX), the revealability / index items. Verdict:
    **UNKNOWN**.
    **Round m250A (m246C's X0, `reports/bc3-wC-m246.md` cp. 3):** this residue is now stated on the
    FIELD DESCENT's outcome (it was `Env.exitLiveWalk_folded_otherRes`, old #13, which is now a
    theorem through `Env.exitLiveWalk_folded_otherRes_of_desc_m246C`). Premise `hcase`: either
    (SL) `M`'s path in the field is a `Value.SLPathFP` path `Q'`, the fold has a header and no
    anchor, and the descent `Value.fieldDesc_of_wf_fwv` gives its outcome
    (`BC.SubtypeTF.FieldDescRes_fwv`: `M`'s image reached with its rebuild, or a node judgement at
    a prefix), NOT in the shape of the fold pass's branch `hdrt` (`Env.FoldDescDRShape_m250A`:
    a dead mutable-borrow target `M` is forgettable and compatible with — that shape is the walk's
    W-DR outcome, `Env.exitLiveWalk_foldedDescDR_m246C`); or (RL) the path crosses a reserved
    loan with a current below an `SLPathFP` prefix (`Value.VisibleAlong.slPath_or_resLoan_m246C`).
    (SL) is the shape of the pass's `restCur`, (RL) of its `demoteImg`. The items above map as
    m246C cp. 9: pin path LOWER / NORM and "`⊥` through a loan spine / across a crossed borrow"
    are (SL) outcomes; Demote is (RL); "Dead-Right along the descent" is OUT (closed by the twin);
    P-RELAX / hidden index / bad header / KGFA-P are (SL) or (RL) shapes with the verdicts above.
    Verdict: **UNKNOWN** (narrower).
    **Round m254A (m246C's X1, the NORM-ready bridge):** narrowed by `hnr` — in the CURRENT frame,
    no NORM-ready decomposition of `M`'s pin path (`Value.NormReadyAlong`, any fold on the path,
    any loan spine in its field) with a revealable path or `M`'s full form; such a state is one
    cascade NORM and the walk's first / second outcome (`Env.exitLiveWalk_normReady_cur_m254A`).
    This takes out of the residue every current-frame state the fold pass's NORM producers
    (`Value.normReadyAlong_of_dead`, `…_of_deadRegion`, `…_of_fullForm`) cover. Left of the
    "pin path LOWER / NORM" item in the current frame: a NORM that needs a LOWER / P-RELAX first, or
    whose field re-check fails, or a non-revealable path without `M`'s full form (the bad-header
    class; the endable descent, `EndableDescent254.lean`, not proved). Verdict: **UNKNOWN**
    (narrower).
    **Round m280A (the former row `Env.ExitWrapDROpen.ungated` at its use on the fold field):**
    `hDR` and the (SL) exclusion of `hcase` are weakened by the disjunct "a mutable borrow is
    crossed on `P'` in the field and some W-DR step at the violator's binding fails its gate in
    an OUTER frame" (`Env.WdrUngatedOuter_m280A`): the field W-DR leaves
    (`Env.exitLiveWalk_foldedDR`, `Env.exitLiveWalk_foldedDescDR_m246C`) are taken only outside
    that case (`Env.WdrOuterOK_m280A`), and the case lands here — the outer-frame item "across a
    crossed mutable borrow" above (the bad-header / owed-class question, (D3)). Verdict:
    **UNKNOWN** (unchanged).
    **Round m348A (rounds #6 / #7 of `reports/bc3-wI-m317.md`):** renamed `…_m348A` (the old name
    is now the theorem dispatching to it) and narrowed by two hypotheses, each the exclusion of a
    class of the field descent's node judgements on `M`'s `SLPathFP` path:
    * `hnbot` (X2, CURRENT frame) — no Subtype-Bot outcome `Env.FoldDescBot_m348A` (the descent
      types a node `N` of the path, `M` included, `N ≤ ⊥A`, with `N`'s view forgettable at its own
      LLBCα index). Such an outcome is an (R) candidate of the field
      (`Env.FoldDescBot_m348A.candR`), against `hncR`, since `Env.FoldWrapCandR_m230I` and the
      current-frame crossing arm `Env.ExitWrapStepFieldC_m230I` now take a LOAN-SPINE path of the
      field. At a mutable-borrow node the forgettability clause is automatic
      (`Env.FoldDescBot_m348A.of_mb`): the items "`⊥` at `M`" and "`⊥` across a crossed mutable
      borrow through a loan spine" are out in the current frame.
    * `hndx` (any frame) — no Dead-Right outcome at a mutable borrow of the path
      (`Env.FoldDescDRMB_m348A`, any view, `M` included: it contains the `hdrt` shape
      `Env.FoldDescDRShape_m250A`, `Env.FoldDescDRShape_m250A.toDRMB_m348A`), unless a mutable
      borrow is crossed on `P'` and a W-DR step at the violator's binding is ungated in an outer
      frame (the m280A case, kept); such an outcome is the walk's W-DR outcome
      (`Env.exitLiveWalk_foldDescDRMB_m348A`). The shared Dead-Right outcome is vacuous
      (`BC.Ty.LoanAtFP.not_compat_shrBorrow_m326A`).
    Left of the (SL) node judgements: Subtype-Bot at a NON-mutable-borrow node forgettable only at
    the descent's index (m326A's index obstruction: Subtype-SharedLoan adds the target's `β`, LLBCα's
    `Value.alphaAt` the value's `α`) and every Subtype-Bot outcome in an OUTER frame;
    RightForget at a live region (X4: no fold-field WRAP-V at the exit); Dead-Right at a node whose
    LLBCα value is not a mutable borrow (a hidden shared loan over one, whose BC view is its
    content's). Left of the reached outcomes: `M`'s image a target node other than `⊥` and other
    than a dead borrow type with `M` forgettable (congruence: the NORM / LOWER / P-RELAX items,
    hidden index, bad header — X1's NORM-ready states are out by `hnr`). (RL) and the outer items
    are unchanged in their shape; in the CURRENT frame the (RL) states with a P-DEMOTE of the first
    crossed live reservation `u` are out (`hndem`, X5-E: `Env.FoldDemoteCand_m348A` — `u`'s current
    forgettable and below its promise at `∅`, the crossed borrows' contents kept, `u`'s hard initial
    lifetimes frozen or hidden, the demoted field re-checked — is the walk's fourth outcome through
    the cascade's P-DEMOTE, `Env.exitLiveWalk_foldDemote_m348A`, the first producer of
    `Env.DemoteStepAtDepthFC`); left of (RL) in the current frame: the reservations whose
    de-reservation fails one of these (the existence half D2–D5 of m246C: the field descent through a
    reserved loan with a current, `BC.ResLoanSnapshot_m246C`, the P-RELAX first — X3), and the NORM
    after the relaxation at a weak promise (crate RRN2's shape).
    * `hnrE` (ED at fold fields, CURRENT frame, roots named in `E`): on an (SL) path, the field
      of `K` with `M` normed (view `∅`) does NOT re-check against `K`'s field type. Such a re-check
      is NORM-ready and, at an endable root, gives `M`'s full form
      (`Env.normFullForm_endable_m348A`: the field type is dead-good in `Γ^Ω`, m256A's descent down
      to `K` then the ADT step, and the dead-good fact goes down the re-check to the normed `M`), so
      the NORM-ready bridge takes it (against `hnr`). Left of the "pin path LOWER / NORM" item in
      the current frame at `E` roots: the NORM's re-check itself fails (a LOWER / P-RELAX needed
      first, the hidden index C1); at hard roots (`¬ E x`) the non-revealable / no-full-form case
      is unchanged (E5).
    Verdict: **UNKNOWN** (narrower).
    **Round m350B (X4 of `reports/bc3-wA-m348.md`):** renamed `…_m350B` and narrowed by `hnrf`
    (CURRENT frame): no RightForget outcome of the field descent at a live region on `M`'s
    `SLPathFP` path (`Env.FoldDescRF_m350B`, `BC.SubtypeTF.ArlPreJ`'s second disjunct). Such an
    outcome is the walk's WRAP-V outcome through the new fold-field arm of `Env.ExitWrapVStep`
    (`Env.ExitWrapVStepFld_m350B`, `Env.exitLiveWalk_foldDescRF_m350B`: the node at the prefix is
    wrapped as the self-typed `VML(ρ, ρ, N, toBC N, [])`, whose premises are index-free, so m326A's
    index obstruction does not arise; the field re-checks by the descent's rebuild; (CF) from the
    violator). In an OUTER frame, by `hnrfo`: no such outcome with `ρ` frozen and not hidden and no
    mutable borrow crossed on `M`'s path in the field (`Env.FoldDescRFOut_m350B`, the outer form
    of the arm, `Env.exitLiveWalk_foldDescRFOut_m350B`: outer covers with `ρ` frozen, the caller
    kill carry with the fold's anchor step, landing / promise by the VML twins of
    `updateInAct_m224B`). Left of X4: the outer RightForget outcome with a crossed mutable borrow
    in the field (its typing transfer past the VML: the bad-header class (D3)) or with `ρ` hidden
    or not frozen (the new VML is then a landing subject of the stored clause on a folded spine:
    it must lie inside a fold hiding `ρ`'s chain — TRUE when `ρ` is an existential of an
    enclosing fold, not mechanized).
    Verdict: **UNKNOWN** (narrower).
    **Round m362B (R2 of `reports/bc3-wI-m361.md`, WRAP-MB):** renamed `…_m362B` and narrowed by
    `hnbotV` (CURRENT frame): no Subtype-Bot outcome of the field descent at ANY node of `M`'s
    `SLPathFP` path (`Env.FoldDescBotV_m362B`, `BC.SubtypeTF.FieldDescBot_m362B`: `M` reached at a
    `⊥`, or Subtype-Bot at a prefix), with NO forgettability clause on the node. Such an outcome is
    an (R) candidate of the field at the FIRST mutable borrow `C` below the node
    (`Env.FoldDescBotV_m362B.candR`, `Env.wrapViaMB_of_bot_m362B`: the segment from the node to
    `M` is an `SLPathFP` segment, `Value.SLPathFP.descBot_node_m362B`, so `C` exists,
    `Value.SLPathFP.firstMB_m362B`, and its BC image crosses no mutable borrow; `C`'s
    forgettability is index-free, `BC.Forgettable.mutBorrow_anyIndex_m361I`; the field re-checks by
    the descent's rebuild at the node fed the node's view with `⊥` at `C`, forgettable at the
    descent's index by `BC.Forgettable.replace_m361I`), against `hncR`. This takes out the item
    "Subtype-Bot at a NON-mutable-borrow node forgettable only at the descent's index" (m326A's
    index obstruction) in the current frame, entirely: the descent runs on `SLPathFP` paths, so no
    reserved loan with a current, activated node or folded value lies between the node and `C`
    (m361I's residual sub-slice does not arise in this item; those shapes are the (RL) items).
    Every Subtype-Bot outcome of the (SL) descent is now out in the current frame
    (`BC.SubtypeTF.FieldDescRes_fwv.bot_or_m362B`: the other outcomes have a non-`⊥` target).
    Left of the (SL) node judgements: Subtype-Bot outcomes in an OUTER frame; RightForget outside
    the m350B arms; Dead-Right at a node whose LLBCα value is not a mutable borrow. Left of the
    reached outcomes and of (RL): unchanged.
    Verdict: **UNKNOWN** (narrower).
    **Round m398A (`reports/bc3-wA-m398.md`; m353I's D3 argument, `reports/bc3-wI-m353.md`
    cp. 2):** renamed `…_m398A` and narrowed by `hG1`: in an OUTER frame the fold `K` read at `Q`
    lies in ACTIVATED CONTENT (`root.InArlArbContent Q`). The violator now carries the stored
    clause `outer_mb_syn` at the walk's state (`Env.WalkViolator.outerMbSyn`, threaded from the exit
    pass through the live-step contract `Env.ExitLiveStepCarryE_m115I`), so an outer violator is in
    activated content (`Env.WalkViolator.outerArl_m372B`); its path in the field is visible
    (`hvc`), which enters no activated node (`Value.VisibleAlong.not_inArl_m398A`), so the
    activated node is above `K` (`Value.inArl_field_m372B`). Out of the residue: every OUTER item
    outside activated content — Subtype-Bot outcomes in an outer frame, the outer RightForget with
    a crossed mutable borrow (D3) or with `ρ` hidden / not frozen, the outer W-DR ungated case of
    m280A (crate KD3F's state, which m353I's `kd3f_trigger` already prevents at the call), the
    outer reached outcomes and the outer (RL) items. Left in an outer frame: G1 only (a fold inside
    activated content of an outer frame), whose emptiness is V1's exemption-free clause
    (`Env.OuterMbSynA_m353I` of m353I: no outer violator at all,
    `Env.WalkViolator.outerMbSynA_false_m353I` [K in m353I's scratch]); its producer at the call is
    the in-content pass `Env.SimInvariant.callRealizeA11_m394B` (`reports/bc3-wB-m394.md`), not
    wired.
    Also narrowed by `hnDRN` (CURRENT frame, (SL) path): no Dead-Right node outcome of the
    descent (`Env.FoldDescDRN_m398A`, `BC.SubtypeTF.ArlPreJ`'s third disjunct) at an LLBCα node of
    `M`'s path that is neither a hidden shared loan nor a loan / conditional wrapper
    (`Value.DRWrapNode_m398A`: a fake mutable loan, a visible shared loan, an if-then-else value).
    Such an outcome is a Dead-Right outcome at a MUTABLE BORROW (`Env.FoldDescDRN_m398A.toDRMB`:
    a box / tuple / constructed-ADT node has a BC view of another shape than the dead borrow type,
    `BC.Compat.toShape`; the end node is `M`), the walk's W-DR outcome
    (`Env.exitLiveWalk_foldDescDRMB_m348A`, the dispatcher's `hdx`). Every Dead-Right node outcome
    of the (SL) descent is such a `FoldDescDRN` at the first node below the hidden shared loans at
    the BC prefix (`Env.FoldDescDRN_m398A.of_desc`, `Value.SLPathFP.peelHid_m398A`: a hidden shared
    loan is transparent to `toBC`), so the item "Dead-Right at a node whose LLBCα value is not a
    mutable borrow (a hidden shared loan over one)" is OUT; left of it: the node below the hidden
    shared loans is a WRAPPER (`FML(γ, ·)`, `SL(vis)`, `ite`) whose BC view (a loan / conditional
    type, `BC.Compat` and `BC.Ty.shape` being transparent through loans) is judged by
    Subtype-MutableBorrow-Dead-Right against the dead borrow type — the W-DR rewrite of the mutable
    borrow below the wrapper needs a new re-check of the wrapper's view against that type (not a
    Dead-Right instance of the wrapper's old judgement); no member known.
    Left in the current frame, otherwise unchanged: a RightForget outcome is out entirely
    (`hnrf`; the item "RightForget outside the m350B arms" was named for its OUTER part, now out);
    the reached outcomes NORM / LOWER / P-RELAX, hidden index, bad header; (RL) minus `hndem`; hard
    roots (E5).
    Verdict: **UNKNOWN** (narrower). -/
theorem Env.exitLiveWalk_folded_descRes_m398A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems} {k : Nat}
    {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {c : Value}
    (hπ : π.projs = Q ++ .field k :: P') (hrK : Read root Q (.adt T n false hdr τs vs ηs ζ φ))
    (hpQ : root.PinAlong Q) (hk : vs[k]? = some c) (hvc : c.VisibleAlong P')
    (hns : ¬ Env.FoldWrapShape D T n hdr τs ηs k c P')
    (hnd : ¬ Env.FoldDirectNormShape D Δ Γ Ω root Q T n hdr τs ηs k P')
    (hDR : ¬ Env.FoldDRCrossing D Δ Γ Ω root Q T n hdr τs ηs k c P' ∨
      (¬ Value.NoMbCross_m280A c P' ∧ Env.WdrUngatedOuter_m280A D Δ Γ Ω π))
    (hne : ¬ Env.FoldEnclWrapCand_m189A D root π.projs)
    (hncR : ¬ Ω.OutsideCurFrame π → ∀ (αs : List (Option Lifetime)) (θ₀ : BC.Ty),
      hdr = some (αs, θ₀) → ¬ ∃ (P S₁ : PathElems) (c₀ : Value) (τ_b : BC.Ty) (f' : Value),
        P' = P ++ S₁ ∧ Env.FoldWrapCandR_m230I D Δ Γ Ω root Q T n αs τs ηs ζ k c P c₀ τ_b f')
    (hnr : ¬ (¬ Ω.OutsideCurFrame π ∧
      root.NormReadyAlong D Δ (Env.hctx Γ Ω) (fun _ => True) π.projs
        (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧
      (root.RevealableAlong π.projs ∨ BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p)))
    (hcase :
      (∃ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (Q' : BC.PathElems) (T_d : BC.TypeDecl),
        hdr = some (αs, θ₀) ∧ ζ = none ∧ c.SLPathFP P' Q' ∧ D.HasTypeDecl T T_d ∧
        ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
          BC.SubtypeTF.FieldDescRes_fwv D Δ.toBC (Env.hctx Γ Ω)
            (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q'
            (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC ∧
          (¬ Env.FoldDescDRShape_m250A D Δ Γ Ω root Q T_d n αs τs ηs k hk' c Q' α τ_p w ∨
            (¬ Value.NoMbCross_m280A c P' ∧ Env.WdrUngatedOuter_m280A D Δ Γ Ω π))) ∨
      (∃ (R₁ R₂ : PathElems) (R₁' : BC.PathElems) (u : Value),
        P' = R₁ ++ .loan :: R₂ ∧ c.SLPathFP R₁ R₁' ∧ Read c R₁ u ∧ u.IsRLTrue_m246C))
    (hndx : ¬ Env.FoldDescDRMB_m348A D Δ Γ Ω root Q T n hdr τs ηs k c P' ∨
      (¬ Value.NoMbCross_m280A c P' ∧ Env.WdrUngatedOuter_m280A D Δ Γ Ω π))
    (hnbot : ¬ Ω.OutsideCurFrame π → ¬ Env.FoldDescBot_m348A D Δ Γ Ω root Q T n hdr τs ηs k c P')
    (hndem : ¬ Ω.OutsideCurFrame π →
      ¬ Env.FoldDemoteCand_m348A D Δ Γ Ω root Q T n hdr τs ηs ζ k c P')
    (hnrE : ¬ Ω.OutsideCurFrame π → E x →
      ∀ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (Q' : BC.PathElems) (f' : Value),
        hdr = some (αs, θ₀) → c.SLPathFP P' Q' →
        Write c P' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) f' →
        ¬ ∀ T_d, D.HasTypeDecl T T_d →
          ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
            BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt ζ)
              (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) f'.toBC
              (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hnrf : ¬ Ω.OutsideCurFrame π → ¬ Env.FoldDescRF_m350B D Δ Γ Ω root Q T n hdr τs ηs k c P')
    (hnrfo : Ω.OutsideCurFrame π →
      ¬ Env.FoldDescRFOut_m350B D Δ Γ Ω root Q T n hdr τs ηs k c P')
    (hnbotV : ¬ Ω.OutsideCurFrame π →
      ¬ Env.FoldDescBotV_m362B D Δ Γ Ω root Q T n hdr τs ηs k c P')
    (hG1 : Ω.OutsideCurFrame π → root.InArlArbContent Q)
    (hnDRN : ¬ Ω.OutsideCurFrame π → ∀ Q' : BC.PathElems, c.SLPathFP P' Q' →
      ¬ Env.FoldDescDRN_m398A D Δ Γ Ω root Q T n hdr τs ηs k c P'
        (fun C => (∀ (ℓ : LoanId) (α : Option Lifetime) (v : Value), C ≠ .shrLoan false ℓ α v) ∧
          ¬ C.DRWrapNode_m398A)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  sorry

/-- A visible path enters no activated reserved node (round m398A): `Value.visibleChildAt` has
    no case at `ARB` / `ARL`. -/
theorem Value.VisibleAlong.not_inArl_m398A {c : Value} {P : PathElems} (h : c.VisibleAlong P) :
    ¬ c.InArlArbContent P := by
  rintro ⟨Q₀, R, u, rfl, hr, hu⟩
  have hu' : u.VisibleAlong (.loan :: R) := Value.visibleAlong_append_read h hr
  obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hu'
  rcases hu with ⟨α, τ_p, β, τ_f, c', rfl⟩ | ⟨α, τ_p, τ_c, β, τ_f, c', rfl⟩
  · simp [Value.visibleChildAt] at hd
  · simp [Value.visibleChildAt] at hd

/-- **Walk branch (a), FOLDED-OTHER on the field descent: the dispatcher** (round m348A; the
    residue's old name). A Dead-Right outcome of the descent at a mutable borrow of `M`'s path,
    outside the routed m280A case, is the walk's W-DR outcome
    (`Env.exitLiveWalk_foldDescDRMB_m348A`); a current-frame Subtype-Bot outcome is an (R)
    candidate of the field (`Env.FoldDescBot_m348A.candR`), excluded by `hncR`; a current-frame
    P-DEMOTE candidate of the (RL) shape is the fourth outcome (`Env.exitLiveWalk_foldDemote_m348A`);
    at a current-frame root named in `E`, a NORM of `M` re-checking the field is NORM-ready with
    `M`'s full form (`Env.normFullForm_endable_m348A`), excluded by `hnr`; round m350B: a
    current-frame RightForget outcome at a live region is the fold-field WRAP-V
    (`Env.exitLiveWalk_foldDescRF_m350B`); the rest is the residue
    `Env.exitLiveWalk_folded_descRes_m398A` (whose docstring carries the history and the
    verdicts); round m362B: a current-frame Subtype-Bot outcome at any node of `M`'s `SLPathFP`
    path is an (R) candidate at the first mutable borrow below it (`Env.FoldDescBotV_m362B.candR`,
    WRAP-MB), excluded by `hncR`; round m398A: an outer violator lies in activated content above
    the fold (`outer_mb_syn` at the walk's state, `Env.WalkViolator.outerArl_m372B`), the premise
    `hG1` of the residue, now `Env.exitLiveWalk_folded_descRes_m398A`; and a current-frame
    Dead-Right node outcome at a non-wrapper node below the hidden shared loans is a Dead-Right
    outcome at a mutable borrow (`Env.FoldDescDRN_m398A.toDRMB`), excluded by `hdx` (premise
    `hnDRN`). -/
theorem Env.exitLiveWalk_folded_descRes_m250A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems} {k : Nat}
    {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {c : Value}
    (hπ : π.projs = Q ++ .field k :: P') (hrK : Read root Q (.adt T n false hdr τs vs ηs ζ φ))
    (hpQ : root.PinAlong Q) (hk : vs[k]? = some c) (hvc : c.VisibleAlong P')
    (hns : ¬ Env.FoldWrapShape D T n hdr τs ηs k c P')
    (hnd : ¬ Env.FoldDirectNormShape D Δ Γ Ω root Q T n hdr τs ηs k P')
    (hDR : ¬ Env.FoldDRCrossing D Δ Γ Ω root Q T n hdr τs ηs k c P' ∨
      (¬ Value.NoMbCross_m280A c P' ∧ Env.WdrUngatedOuter_m280A D Δ Γ Ω π))
    (hne : ¬ Env.FoldEnclWrapCand_m189A D root π.projs)
    (hncR : ¬ Ω.OutsideCurFrame π → ∀ (αs : List (Option Lifetime)) (θ₀ : BC.Ty),
      hdr = some (αs, θ₀) → ¬ ∃ (P S₁ : PathElems) (c₀ : Value) (τ_b : BC.Ty) (f' : Value),
        P' = P ++ S₁ ∧ Env.FoldWrapCandR_m230I D Δ Γ Ω root Q T n αs τs ηs ζ k c P c₀ τ_b f')
    (hnr : ¬ (¬ Ω.OutsideCurFrame π ∧
      root.NormReadyAlong D Δ (Env.hctx Γ Ω) (fun _ => True) π.projs
        (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧
      (root.RevealableAlong π.projs ∨ BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p)))
    (hcase :
      (∃ (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (Q' : BC.PathElems) (T_d : BC.TypeDecl),
        hdr = some (αs, θ₀) ∧ ζ = none ∧ c.SLPathFP P' Q' ∧ D.HasTypeDecl T T_d ∧
        ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
          BC.SubtypeTF.FieldDescRes_fwv D Δ.toBC (Env.hctx Γ Ω)
            (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c.toBC
            (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Q'
            (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC ∧
          (¬ Env.FoldDescDRShape_m250A D Δ Γ Ω root Q T_d n αs τs ηs k hk' c Q' α τ_p w ∨
            (¬ Value.NoMbCross_m280A c P' ∧ Env.WdrUngatedOuter_m280A D Δ Γ Ω π))) ∨
      (∃ (R₁ R₂ : PathElems) (R₁' : BC.PathElems) (u : Value),
        P' = R₁ ++ .loan :: R₂ ∧ c.SLPathFP R₁ R₁' ∧ Read c R₁ u ∧ u.IsRLTrue_m246C)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  by_cases hdx : Env.FoldDescDRMB_m348A D Δ Γ Ω root Q T n hdr τs ηs k c P' ∧
      ¬ (¬ Value.NoMbCross_m280A c P' ∧ Env.WdrUngatedOuter_m280A D Δ Γ Ω π)
  · exact Env.exitLiveWalk_foldDescDRMB_m348A hv hπ hrK hpQ hk hdx.1 (.of_not hdx.2)
  by_cases hdm : ¬ Ω.OutsideCurFrame π ∧
      Env.FoldDemoteCand_m348A D Δ Γ Ω root Q T n hdr τs ηs ζ k c P'
  · exact Env.exitLiveWalk_foldDemote_m348A hv hπ hrK hpQ hk hdm.1 hdm.2
  /- round m350B (X4): a current-frame RightForget outcome is the fold-field WRAP-V, and so is an
     outer one with `ρ` frozen and not hidden and no crossing -/
  by_cases hrf : ¬ Ω.OutsideCurFrame π ∧ Env.FoldDescRF_m350B D Δ Γ Ω root Q T n hdr τs ηs k c P'
  · exact Env.exitLiveWalk_foldDescRF_m350B hv hπ hrK hpQ hk hrf.1 hrf.2
  by_cases hrfo : Ω.OutsideCurFrame π ∧
      Env.FoldDescRFOut_m350B D Δ Γ Ω root Q T n hdr τs ηs k c P'
  · exact Env.exitLiveWalk_foldDescRFOut_m350B hv hπ hrK hpQ hk hrfo.1 hrfo.2
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  refine Env.exitLiveWalk_folded_descRes_m398A hv hπ hrK hpQ hk hvc hns hnd hDR hne hncR hnr hcase
    ((not_and_or.mp hdx).imp id not_not.mp) (fun hcur hb => ?_) (fun hcur hd => hdm ⟨hcur, hd⟩)
    (fun hcur hE αs θ₀ Q' f' hh hsQ hwM hre => ?_) (fun hcur h => hrf ⟨hcur, h⟩)
    (fun hout h => hrfo ⟨hout, h⟩) (fun hcur hb => ?_)
    (fun hout => Value.inArl_field_m372B hrK hk hvc.not_inArl_m398A
      (hπ ▸ hv.outerArl_m372B hout hv.outerMbSyn)) (fun hcur Q' hsQ hd => ?_)
  · obtain ⟨αs, θ₀, hh, P, S₁, c₀, τ_b, f', hPS, hcand⟩ :=
      hb.candR hwfL hv.inv.hiddenWf hv.get hpQ hrK hk
    exact hncR hcur αs θ₀ hh ⟨P, S₁, c₀, τ_b, f', hPS, hcand⟩
  · /- ED at the fold field (round m348A): the NORM of `M` re-checking the field is NORM-ready,
       and at a root named in `E` it gives `M`'s full form (`Env.normFullForm_endable_m348A`),
       so the NORM-ready bridge applies, against `hnr` -/
    subst hh
    have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
    have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hv.get
    have hζ : ζ = none := Read.adt_anchor_none hhw (p := (.named x, root)) hmem hrK
      hpQ.bot_not_mem
    subst hζ
    obtain ⟨hkl, hkc⟩ := List.getElem?_eq_some_iff.mp hk
    subst hkc
    have hrM : Read vs[k] P' (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := by
      have hrr := hv.read
      rw [hπ] at hrr
      obtain ⟨m, hm, hmr⟩ := hrr.split
      cases Read.det hm hrK
      obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hmr
      simp only [Value.childAt, List.getElem?_eq_getElem hkl, Option.some.injEq] at hc'
      subst hc'
      exact hcr
    have hready : root.NormReadyAlong D Δ (Env.hctx Γ Ω) (fun _ => True) π.projs
        (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) :=
      ⟨Q, k, P', T, n, αs, θ₀, τs, vs, ηs, none, φ, vs[k], f', false, hπ, hrK, hk,
        hsQ.loanSpine, (fun h => by cases h), fun _ _ _ _ _ _ _ _ _ => trivial, hwM, hre⟩
    have hlt : π.pos < Ω.curFrame.bindings.length := Nat.lt_of_not_le hcur
    have hcurget : Ω.curFrame.bindings[π.pos]? = some (.named x, root) := by
      have hget := hv.get
      rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_left hlt] at hget
      exact hget
    have hendr : root.toBC.Endable D Δ.toBC Γ := by
      apply hv.endable x root.toBC _ hE
      simp only [Env.toBC, bindingsToBC]
      exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hcurget, rfl⟩
    have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem)
      (Value.PinAlong.foldedSpine Q hpQ)
    obtain ⟨T_d, hT, -, -, -, -, -, -, hlen, -⟩ := hwfK
    simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
    have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hkl
    have hfull := Env.normFullForm_endable_m348A hwfL hhw hv.get hendr hpQ hrK hk hsQ hrM hwM hT
      hk' (by simpa only [BC.LftCtx.killOpt] using hre T_d hT hk')
    exact hnr ⟨hcur, hready, .inr hfull⟩
  · /- round m362B (R2, WRAP-MB): a current-frame Subtype-Bot outcome at ANY node of `M`'s
       `SLPathFP` path is an (R) candidate at the first mutable borrow below the node -/
    obtain ⟨αs, θ₀, hh, P, S₁, c₀, τ_b, f', hPS, hcand⟩ :=
      hb.candR hwfL hv.inv.hiddenWf hv.get hpQ hrK hk
    exact hncR hcur αs θ₀ hh ⟨P, S₁, c₀, τ_b, f', hPS, hcand⟩
  · /- round m398A: a current-frame Dead-Right node outcome at a node that is neither a hidden
       shared loan nor a loan / conditional wrapper is a Dead-Right outcome at a mutable borrow
       (`Env.FoldDescDRN_m398A.toDRMB`), the walk's W-DR outcome taken above (`hdx`; the m280A
       case is outer) -/
    have hrr := hv.read
    rw [hπ] at hrr
    obtain ⟨m, hm, hmr⟩ := hrr.split
    cases Read.det hm hrK
    obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hmr
    simp only [Value.childAt, hk, Option.some.injEq] at hc'
    subst hc'
    exact hdx ⟨hd.toDRMB hcr ⟨Q', hsQ⟩, fun h => hcur h.2.1⟩

/-- **Walk branch (a), the rest: old #13, now a theorem** (round m250A, m246C's X0): by the
    split of the visible rest (`Env.exitLiveWalk_folded_otherRes_of_desc_m246C`), an (SL) path in
    the `hdrt` shape is the walk's W-DR outcome (`Env.exitLiveWalk_foldedDescDR_m246C`), every other
    (SL) descent outcome and every (RL) path is the residue `Env.exitLiveWalk_folded_descRes_m250A`
    (whose docstring carries this residue's history and verdicts). -/
theorem Env.exitLiveWalk_folded_otherRes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems} {k : Nat}
    {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {c : Value}
    (hπ : π.projs = Q ++ .field k :: P') (hrK : Read root Q (.adt T n false hdr τs vs ηs ζ φ))
    (hpQ : root.PinAlong Q) (hk : vs[k]? = some c) (hvc : c.VisibleAlong P')
    (hns : ¬ Env.FoldWrapShape D T n hdr τs ηs k c P')
    (hnd : ¬ Env.FoldDirectNormShape D Δ Γ Ω root Q T n hdr τs ηs k P')
    (hDR : ¬ Env.FoldDRCrossing D Δ Γ Ω root Q T n hdr τs ηs k c P' ∨
      (¬ Value.NoMbCross_m280A c P' ∧ Env.WdrUngatedOuter_m280A D Δ Γ Ω π))
    (hne : ¬ Env.FoldEnclWrapCand_m189A D root π.projs)
    (hncR : ¬ Ω.OutsideCurFrame π → ∀ (αs : List (Option Lifetime)) (θ₀ : BC.Ty),
      hdr = some (αs, θ₀) → ¬ ∃ (P S₁ : PathElems) (c₀ : Value) (τ_b : BC.Ty) (f' : Value),
        P' = P ++ S₁ ∧ Env.FoldWrapCandR_m230I D Δ Γ Ω root Q T n αs τs ηs ζ k c P c₀ τ_b f') :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  by_cases hnr : ¬ Ω.OutsideCurFrame π ∧
      root.NormReadyAlong D Δ (Env.hctx Γ Ω) (fun _ => True) π.projs
        (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧
      (root.RevealableAlong π.projs ∨ BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p)
  · obtain ⟨hcur, hready, hform⟩ := hnr
    exact Env.exitLiveWalk_normReady_cur_m254A hv hcur hready hform
  refine Env.exitLiveWalk_folded_otherRes_of_desc_m246C hv hrK hpQ hk hvc ?_ ?_ hπ
  · intro αs θ₀ Q' T_d hh hζ hsQ hT hk' hres
    by_cases hdrS : Env.FoldDescDRShape_m250A D Δ Γ Ω root Q T_d n αs τs ηs k hk' c Q' α τ_p w ∧
        ¬ (¬ Value.NoMbCross_m280A c P' ∧ Env.WdrUngatedOuter_m280A D Δ Γ Ω π)
    · obtain ⟨⟨Α', β, τ'_p, τ'_c, htg, hreb, hβ, hfB, hcomp⟩, hU⟩ := hdrS
      subst hh
      exact Env.exitLiveWalk_foldedDescDR_m246C hv hπ hrK hpQ hk hsQ hT hk' htg hreb hβ hfB hcomp
        (.of_not hU)
    · exact Env.exitLiveWalk_folded_descRes_m250A hv hπ hrK hpQ hk hvc hns hnd hDR hne hncR hnr
        (.inl ⟨αs, θ₀, Q', T_d, hh, hζ, hsQ, hT, hk', hres,
          (not_and_or.mp hdrS).imp id not_not.mp⟩)
  · intro R₁ R₂ R₁' u hP hs hr hu
    exact Env.exitLiveWalk_folded_descRes_m250A hv hπ hrK hpQ hk hvc hns hnd hDR hne hncR hnr
      (.inr ⟨R₁, R₂, R₁', u, hP, hs, hr, hu⟩)

/-- **Walk branch (a), outside the fold-field WRAP shape** (dispatcher, round 14): the direct NORM
    shape (`Env.FoldDirectNormShape`) by `Env.exitLiveWalk_foldedDirect`; the rest is the residue
    `Env.exitLiveWalk_folded_otherRes`. Round m189A: no enclosing-fold WRAP candidate (`hne`).
    Round m247A (CUR-4): before the residue, a current-frame (R) candidate of the field on `M`'s
    path is wrapped (`Env.exitLiveWalk_foldCandR_cur_m247A`). -/
theorem Env.exitLiveWalk_folded_other {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems} {k : Nat}
    {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {c : Value}
    (hπ : π.projs = Q ++ .field k :: P') (hrK : Read root Q (.adt T n false hdr τs vs ηs ζ φ))
    (hpQ : root.PinAlong Q) (hk : vs[k]? = some c) (hvc : c.VisibleAlong P')
    (hns : ¬ Env.FoldWrapShape D T n hdr τs ηs k c P')
    (hne : ¬ Env.FoldEnclWrapCand_m189A D root π.projs) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  by_cases hd : Env.FoldDirectNormShape D Δ Γ Ω root Q T n hdr τs ηs k P'
  · obtain ⟨rfl, hfree, αs, θ₀, rfl, T_d, hT, hk', β', τ'_p, τ'_c, hF, hβ, hrev⟩ := hd
    exact Env.exitLiveWalk_foldedDirect hv hπ hrK hfree hk hT hk' hF hβ hrev
  · by_cases hDR : Env.FoldDRCrossing D Δ Γ Ω root Q T n hdr τs ηs k c P' ∧
        ¬ (¬ Value.NoMbCross_m280A c P' ∧ Env.WdrUngatedOuter_m280A D Δ Γ Ω π)
    · exact Env.exitLiveWalk_foldedDR hv hπ hrK hpQ hk hDR.1 (.of_not hDR.2)
    · by_cases hC : ¬ Ω.OutsideCurFrame π ∧ ∃ (αs : List (Option Lifetime)) (θ₀ : BC.Ty),
          hdr = some (αs, θ₀) ∧ ∃ (P S₁ : PathElems) (c₀ : Value) (τ_b : BC.Ty) (f' : Value),
            P' = P ++ S₁ ∧ Env.FoldWrapCandR_m230I D Δ Γ Ω root Q T n αs τs ηs ζ k c P c₀ τ_b f'
      · obtain ⟨hcur, αs, θ₀, rfl, P, S₁, c₀, τ_b, f', hPS, hcand⟩ := hC
        exact Env.exitLiveWalk_foldCandR_cur_m247A hv hπ hrK hpQ hk hcur hPS hcand
      · exact Env.exitLiveWalk_folded_otherRes hv hπ hrK hpQ hk hvc hns hd
          ((not_and_or.mp hDR).imp id not_not.mp) hne
          fun hcur αs θ₀ hh hex => hC ⟨hcur, αs, θ₀, hh, hex⟩

/-- **The fold-field WRAP of a node, as a terminal `Env.ExitWrapStep`**
    (`Env.WrapStepAtDepthF.of_foldBot_node`, with the two extra premises of the terminal WRAP
    given: P37 at the wrapped node `hhi`, and a mutable borrow off the `⊥` below it `hmb`). -/
theorem Env.ExitWrapStep.of_foldBot_node_walk {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {i : Nat}
    {x : String} {root : Value} {Q : PathElems} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {k : Nat} (hk : k < vs.length) {R : PathElems}
    {c : Value} {T_d : BC.TypeDecl} {A : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ))
    (hR : vs[k].StructAlong R) (hrc : Read vs[k] R c)
    (hT : D.HasTypeDecl T T_d) (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hτR : BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS R)
      (.bot A))
    (hτwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC)
    (hhi : vs[k].ForgetFreeAlong R → ∀ a ∈ c.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)
    (hmb : ∃ (R' : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value),
      Read c R' (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ PathElem.bot ∉ R' ∧ c.NoVmlAlong R')
    (hnc : ∀ (P₁ P₂ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), R = P₁ ++ .deref :: P₂ →
      ¬ Read vs[k] P₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ out f', Write vs[k] R (.bot (some c) A) f' ∧
      Write root Q (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ) out ∧
      Env.ExitWrapStep D Δ Γ Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  obtain ⟨-, hty⟩ := hfield T_d hT hk'
  obtain ⟨f', hwv⟩ := read_write_exists hrc (.bot (some c) A)
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    (.adt T n false (some (αs, θ₀)) τs (vs.set k f') ηs none φ)
  have hRs : vs[k].FoldedSpineAlong R :=
    Value.LoanSpineAlong.foldedSpine (act := false) R (Value.StructAlong.loanSpine R hR)
  have hnwf := Value.WellFormed.read_at_spine hrc hwff hRs
  have hwfσ : vs[k].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
  have htf := BC.Subtype.toTransFree hD hwfσ hty
  have hσR := Read.structAt_toBC hrc hR
  have hb := BC.SubtypeTF.at_bot_alpha_noCross hσR hwfσ htf hτR
    (Value.StructAlong.noCross_toBC hR (List.append_nil _).symm hnc)
  obtain ⟨hfBC, hcA, hwA⟩ := BC.SubtypeTF.bot_premises hD (hnwf.weak hD).toBCWF hb
  have hret := Value.alphaS_retarget (Γ := Env.hctx Γ Ω)
    (Α' := Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) R hwff hR
    (fun β hβ => .inr ⟨β, hβ, .reflOld rfl⟩)
  have hfBC' := hfBC.change_alpha hret
  have hrk : Read root (Q ++ [.field k]) vs[k] :=
    hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hrw : Read root (Q ++ [.field k] ++ R) c := hrk.append hrc
  have hEw : EnvRead Ω ⟨i, Q ++ [.field k] ++ R⟩ c := .base hl hrw
  have hal : c.AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwf.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrw
  have hHL : c.HiddenLive (Env.hctx Γ Ω) := fun η hη =>
    (Env.hctx_live_mem_iff Γ Ω η).mpr (.inr (hEw.hidden_subset η hη))
  have hbot : PathElem.bot ∉ Q ++ [.field k] ++ R := by
    simp only [List.mem_append, List.mem_cons, reduceCtorEq, List.not_mem_nil, or_false, not_or]
    exact ⟨hQ.bot_not_mem, hRs.bot_not_mem⟩
  have hanc : c.AnchorsDead (Env.hctx Γ Ω) := Read.anchorsDead_of_binding hhw hmem hrw hbot
  have hforg := Forgettable.of_toBC hD hnwf hal rfl hfBC' hHL hanc
  have hcomp : CompatType D c A := by
    unfold CompatType
    exact .symm hcA
  refine ⟨out, f', hwv, hwK, .inr (.inl ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, none, φ, k,
    hk, R, c, A, A, f', hget, hQ, hrK, hwK, hwfK, hR, hrc, hwv, ?_, .symm (.bot rfl (.reflOld rfl)),
    hnwf, hforg, hcomp, hwA, hhi, hmb, hnc, rfl⟩)⟩
  intro T_d' hT' hk''
  obtain rfl := hT.unique hT'
  exact ⟨hτR, hτwf⟩

/-- **The fold-field WRAP of a node above `M`, as a walk outcome** (design v17 R17.1 (A);
    `reports/bc3-inv-exitlive-outer.md` §3.2, §5.2): the folded value `K` at `Q` (a pin path)
    holds in its field `k` a node `c₀` at a structural path `P₁` crossing no mutable borrow
    strictly, the declared field type has `⊥ A` at the image of `P₁`, `M` sits below `c₀` at a
    path `P₂` without `⊥`, and `c₀` has no hard initial lifetime. Then `c₀` is wrapped
    (`Env.ExitWrapStep.of_foldBot_node_walk`: Subtype-Bot's premises at `c₀`'s image, whichever
    rule reaches the `⊥`, `BC.SubtypeTF.bot_premises`), third outcome with `Ω₁ = Ω`. The fresh
    kill-steps: every mutable borrow below the new `⊥` (`M` included) by the position transport
    `Env.FksAt.insertBot_arlShapes` from FKS at its old position; no borrow is crossed above `c₀`
    in the field. -/
theorem Env.exitLiveWalk_foldWrapAt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P₁ P₂ : PathElems}
    {k : Nat} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {c c₀ : Value} {T_d : BC.TypeDecl} {A : BC.Ty}
    (hrK : Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ))
    (hpQ : root.PinAlong Q) (hk : vs[k]? = some c) (hR₁ : c.StructAlong P₁)
    (hnc : ∀ R₁ S, P₁ = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read c R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u))
    (hrc₀ : Read c P₁ c₀) (hc₀M : Read c₀ P₂ (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
    (hbP₂ : PathElem.bot ∉ P₂) (hvP₂ : c₀.NoVmlAlong P₂) (hhi₀ : c₀.hardInitLfts = ∅)
    (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
    (hτR : BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P₁)
      (.bot A)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  have hζ : ζ = none := Read.adt_anchor_none hhw (p := (.named x, root))
    (List.mem_of_getElem? hget) hrK hQs.bot_not_mem
  subst hζ
  obtain ⟨hkl, hvk⟩ := List.getElem?_eq_some_iff.mp hk
  subst hvk
  -- the field type's well-formedness
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).WellFormed D Δ
      (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem) hQs
  have hwfKB := (hwfK.weak hD).toBCWF
  simp only [Value.toBC] at hwfKB
  have hwfKB' : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ.toBC := by
    convert hwfKB using 2
    simp [List.map_eq_flatMap]
  have hτwf := BC.TypeDecl.fieldTypesExists_wellFormed hD hT hwfKB' (n := n) (γs := ηs.map some) k hk'
  obtain ⟨out, f', hwv, hwK, hstep⟩ :=
    Env.ExitWrapStep.of_foldBot_node_walk hwfL hhw hkl hget hQs hrK hR₁ hrc₀ hT hk' hτR hτwf
      (fun _ a ha => by simp [hhi₀] at ha)
      ⟨P₂, ℓ, α₀, some α, τ_p_0, τ_p, w, hc₀M, hbP₂, hvP₂⟩
      (fun R₁ S ℓ' β₀ β' σ_0 σ u hRS => hnc R₁ (.deref :: S) hRS (by simp) ℓ' β₀ β' σ_0 σ u)
  let π₁ : Path := ⟨π.pos, Q ++ .field k :: P₁⟩
  have hwAll : Write root π₁.projs (.bot (some c₀) A) out :=
    Write.append hrK (.fieldAdt rfl hk rfl rfl hwv) hwK
  obtain ⟨-, -, -, -, -, hhid, hanc, -⟩ := hstep.facts hv.inv.toCore hv.pre
  have hK : Env.hctx Γ (Ω.update π.pos out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hhid]) fun q => by rw [hanc]
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hwE : EnvWrite Ω π₁ (.bot (some c₀) A) (Ω.update π.pos out) := .base hl hwAll rfl
  have hrc₀E : EnvRead Ω π₁ c₀ :=
    .base hl (hrK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], hrc₀⟩))
  have hnvπ₁ : ¬ Ω.VisiblePath π₁ := by
    rintro ⟨x', v', hv', hvis'⟩
    change Ω.bindings[π.pos]? = some (.named x', v') at hv'
    rw [hget] at hv'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvis' hrK)
    simp [Value.visibleChildAt] at hd
  refine ⟨Ω, .refl, fun _ h => h, .inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep,
    fun q ℓ' β₀ β' σ_0 σ u hr hnk => ?_⟩))⟩
  rcases EnvWrite.mutBorrow_notKept_cases hwE hl (Q := Q) (e₀ := .field k) (P := P₁) rfl hrK
      (show (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).IsContentContainer from trivial)
      hr hnk with
    ⟨S, rfl, hn⟩ | ⟨hqpos, ⟨u₀, hold⟩, S, S', hSne, hproj, hq'⟩
  · cases S with
    | nil => cases Read.det hn (.base rfl rfl)
    | cons e S =>
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hn
        cases e with
        | bot =>
            exact Env.FksAt.insertBot_arlShapes hrc₀E hwE hK hhid hanc hnvπ₁
              (fun _ _ _ _ _ _ _ hx => Env.FksAt.of_fks2_arlShapes hv.inv.frozenKillSteps2 hx) hr
        | var | loan | cycle | deref | field _ | ifThenElse => simp [Value.childAt] at hc
  · exfalso
    have hrq : Read root q.projs (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) := by
      cases hold with
      | base hl' hr' =>
          rw [hqpos, hl] at hl'
          cases hl'
          exact hr'
    rw [hq'] at hproj hrq
    change Q ++ .field k :: P₁ = (Q ++ .field k :: S') ++ S at hproj
    rw [List.append_assoc, List.cons_append] at hproj
    have hSR := List.append_cancel_left hproj
    simp only [List.cons.injEq] at hSR
    obtain ⟨-, hSR⟩ := hSR
    obtain ⟨y, hy, hyr⟩ := hrq.split
    cases Read.det hy hrK
    obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hyr
    have hc' : vs[k]? = some c := by simpa [Value.childAt] using hc
    rw [hk] at hc'
    cases hc'
    exact hnc S' S hSR hSne _ _ _ _ _ _ hcr

/-- **Walk branch (a), the fold-field WRAP** (design v17 R17.1 (A), the mechanized sub-case of
    `Env.exitLiveWalk_folded`): `M` sits in the field `k` of the folded value `K` at `Q` along a
    structural path `P' = P₁ ++ P₂` crossing no mutable borrow, and the declared field type has
    `⊥ A` at the image of `P₁`. The node `c₀` at `P₁` (`M` itself when `P₂ = []`, otherwise a box,
    tuple or constructor above it, with no hard initial lifetime) is wrapped
    (`Env.exitLiveWalk_foldWrapAt`). -/
theorem Env.exitLiveWalk_foldedWrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems} {k : Nat}
    {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {c : Value}
    (hπ : π.projs = Q ++ .field k :: P') (hrK : Read root Q (.adt T n false hdr τs vs ηs ζ φ))
    (hpQ : root.PinAlong Q) (hk : vs[k]? = some c)
    (hsh : Env.FoldWrapShape D T n hdr τs ηs k c P') :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨αs, θ₀, T_d, A, P₁, P₂, rfl, hT, hR, hnc, rfl, hk', hτR⟩ := hsh
  -- `M` in the field, below the node `c₀` at `P₁`
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hrM⟩ := Read.cons_iff.mp hmr
  have hc₁' : vs[k]? = some c₁ := by simpa [Value.childAt] using hc₁
  rw [hk] at hc₁'
  cases hc₁'
  obtain ⟨c₀, hrc₀, hc₀M⟩ := hrM.split
  obtain ⟨hR₁, hR₂⟩ := Value.StructAlong.split_fw hR hrc₀
  have hhi₀ : c₀.hardInitLfts = ∅ := by
    by_cases hP₂ : P₂ = []
    · subst hP₂
      cases Read.det hc₀M (.base rfl rfl)
      simp [Value.hardInitLfts]
    · exact Value.StructAlong.hardInit_strict P₁ hR hP₂ hrc₀
  have hbP₂ : PathElem.bot ∉ P₂ :=
    (Value.LoanSpineAlong.foldedSpine (act := false) P₂ (Value.StructAlong.loanSpine P₂ hR₂)).bot_not_mem
  exact Env.exitLiveWalk_foldWrapAt hv hrK hpQ hk hR₁
    (fun R₁ S' hP hS' => hnc R₁ (S' ++ P₂) (by rw [hP, List.append_assoc]) (by simp [hS']))
    hrc₀ hc₀M hbP₂ (Value.StructAlong.noVml hR₂) hhi₀ hT hk' hτR

/-- **ENCL-WRAP: a zero-crossing fold-field WRAP candidate on the violator's path ⇒ walk outcome**
    (round m189A, `reports/bc3-wA-m189.md`; plan step 3 of `reports/bc3-wI-m184.md` Checkpoint 6).
    The candidate's node `c₀` in the field `k` of the folded value at `Q_K` (any fold on `M`'s pin
    path, the enclosing one included) is wrapped by `Env.exitLiveWalk_foldWrapAt`: the step is an
    `Env.ExitWrapStepField` (zero crossing above `c₀` in the field); the measure is `M` held by
    `c₀` off a `⊥` (the rest `P₂` of the PIN path is `⊥`-free and VML-free; no structure of `P₂` is
    used); the fresh kill-steps of the borrows below the new `⊥` are FKS at their old positions
    (`Env.FksAt.insertBot_arlShapes`). The step's kill carry for every family, `anch` included
    (`Env.ExitWrapStepField.killCarry`), its P3-X (`Env.ExitWrapStep.tuX`) and its OSV
    (`Env.ExitWrapStep.osv_m146D`) are those of the field arm, which read no crossing. -/
theorem Env.exitLiveWalk_enclWrap_m189A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w)
    (hcd : Env.FoldEnclWrapCand_m189A D root π.projs) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨Q_K, k, P₁, P₂, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, c, c₀, T_d, A, hπ, hrKK, hk, hR₁, hnc,
    hrc₀, hhi₀, hT, hk', hτR⟩ := hcd
  have hpK : root.PinAlong Q_K := by
    have h := hv.pinAlong
    rw [hπ] at h
    exact Value.PinAlong.prefix h
  /- the measure: `M` below `c₀` at `P₂`, read off the pin path -/
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrKK
  obtain ⟨c₁, hc₁, hrM⟩ := Read.cons_iff.mp hmr
  have hc₁' : vs[k]? = some c₁ := by simpa [Value.childAt] using hc₁
  rw [hk] at hc₁'
  cases hc₁'
  obtain ⟨c₂, hrc₂, hc₀M⟩ := hrM.split
  obtain rfl := Read.det hrc₀ hrc₂
  have hbP₂ : PathElem.bot ∉ P₂ := by
    have hb := hv.pinAlong.bot_not_mem
    rw [hπ] at hb
    intro hm₂
    exact hb (by simp [hm₂])
  have hvP₂ : c₀.NoVmlAlong P₂ := by
    have h := hv.pinAlong.noVml
    rw [hπ] at h
    have hrc₀' : Read root (Q_K ++ .field k :: P₁) c₀ :=
      hrKK.append (Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hk, hrc₀⟩)
    exact Value.NoVmlAlong.drop (by simpa using h) hrc₀'
  exact Env.exitLiveWalk_foldWrapAt hv hrKK hpK hk hR₁ hnc hrc₀ hc₀M hbP₂ hvP₂ hhi₀ hT hk' hτR

/-- **Walk branch (a): the last hidden node of `M`'s pin path is a folded value**, entered at its
    field `k`, the rest of the path being visible (`Value.PinAlong.lastHidden`): the mechanized
    fold-field WRAP of `M` (`Env.exitLiveWalk_foldedWrap`, shape `Env.FoldWrapShape`); round
    m189A: a zero-crossing fold-field WRAP candidate at any fold on the path, the enclosing ones
    included (`Env.exitLiveWalk_enclWrap_m189A`); otherwise the residue
    `Env.exitLiveWalk_folded_other` (FOLDED-OTHER, B18). -/
theorem Env.exitLiveWalk_folded {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems} {k : Nat}
    {T : String} {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {c : Value}
    (hπ : π.projs = Q ++ .field k :: P') (hrK : Read root Q (.adt T n false hdr τs vs ηs ζ φ))
    (hpQ : root.PinAlong Q) (hk : vs[k]? = some c) (hvc : c.VisibleAlong P') :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  by_cases hsh : Env.FoldWrapShape D T n hdr τs ηs k c P'
  · exact Env.exitLiveWalk_foldedWrap hv hπ hrK hpQ hk hsh
  · by_cases hcd : Env.FoldEnclWrapCand_m189A D root π.projs
    · exact Env.exitLiveWalk_enclWrap_m189A hv hcd
    · exact Env.exitLiveWalk_folded_other hv hπ hrK hpQ hk hvc hsh hcd

/-- Proof-only: **the mechanized WRAP shapes of the non-structural image** (`Env.exitLiveWalk_arlNonStruct`):
    the node `τ₁` of `τ_f` at the prefix `P₁` of `M`'s image path is a `⊥`, or `τ₁` is an ADT type
    recorded for an unfolded constructor (Subtype-Cons-Adt, `P₁ ≠ []`) whose instantiated field type
    has a `⊥` at a prefix of `M`'s path in the field (one constructor layer). -/
def Env.ArlNonStructWrapShape (D : BC.DeclCtx) (τ₁ : BC.Ty) (P₁ P₂ : BC.PathElems) : Prop :=
  (∃ A, τ₁ = .bot A) ∨
    (P₁ ≠ [] ∧ ∃ (T' : String) (αs : List (Option BC.LftVar)) (τs' : List BC.Ty) (k : Nat)
      (P₂' : BC.PathElems), τ₁ = .adt T' αs τs' ∧ P₂ = .field k :: P₂' ∧
      ∀ (T_d : BC.TypeDecl) (αs' : List (Option Lifetime)) (n : Nat) (F : BC.Ty),
        D.HasTypeDecl T' T_d → αs = αs'.map BC.LftVar.ofOpt →
        (T_d.fieldTypes n αs' τs')[k]? = some F →
        ∃ P₃ P₄ A, P₂' = P₃ ++ P₄ ∧ BC.Ty.StructAt F P₃ (.bot A))

/-- A structural path is visible (boxes, tuple fields, mutable-borrow derefs, fields of
    constructor applications). -/
theorem Value.StructAlong.visibleAlong_exitLive : ∀ {v : Value} {P : PathElems},
    v.StructAlong P → v.VisibleAlong P
  | _, [], _ => Value.visibleAlong_nil _
  | v, e :: P, h => by
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hs⟩ := h
              exact Value.visibleAlong_cons.mpr ⟨c, by simpa [Value.visibleChildAt] using hc,
                Value.StructAlong.visibleAlong_exitLive hs⟩
          | _ => exact (show False from h).elim
      | box c =>
          cases e with
          | deref =>
              exact Value.visibleAlong_cons.mpr ⟨c, rfl, Value.StructAlong.visibleAlong_exitLive h⟩
          | _ => exact (show False from h).elim
      | mutBorrow _ _ _ _ _ c =>
          cases e with
          | deref =>
              exact Value.visibleAlong_cons.mpr ⟨c, rfl, Value.StructAlong.visibleAlong_exitLive h⟩
          | _ => exact (show False from h).elim
      | adt T n f hdr τs vs ηs ζ φ =>
          cases f with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c, hc, hs⟩ := h
                  exact Value.visibleAlong_cons.mpr ⟨c, by simpa [Value.visibleChildAt] using hc,
                    Value.StructAlong.visibleAlong_exitLive hs⟩
              | _ => exact (show False from h).elim
          | false => cases e with | _ => exact (show False from h).elim
      | _ => cases e with | _ => exact (show False from h).elim

/-- **A borrow crossed by `M`'s path in the given-back value of a visible activated reserved
    loan is at a path pinnable for any set of lifetimes**: the visible prefix (constructor
    applications carry no hidden lifetime, `Value.UnfoldedClean`), the activated reserved loan
    and its fake mutable loan (never blocking), and the structural rest. -/
theorem Value.PinnableAlong.arlCrossed_exitLive {H : Lifetime → Prop} {root v : Value}
    {Q R₁ : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime}
    {τ_f : BC.Ty} {γ : Option Lifetime} (hcl : root.UnfoldedClean)
    (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR₁ : v.StructAlong R₁) :
    root.PinnableAlong H (Q ++ .loan :: .loan :: R₁) := by
  have hrF : Read (Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)) [.loan]
      (.fakeMutLoan γ v) := Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩
  have hclF : (Value.fakeMutLoan γ v).UnfoldedClean :=
    UnfoldedClean.read hcl (hrK.append hrF)
  have hF : (Value.fakeMutLoan γ v).PinnableAlong H (.loan :: R₁) :=
    Value.VisibleAlong.pinnableAlong
      (Value.visibleAlong_cons.mpr ⟨v, rfl, hR₁.visibleAlong_exitLive⟩) hclF
  have hU : (Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).PinnableAlong H
      [.loan] := by
    intro P₁ e P₂ w hP hw
    cases P₁ with
    | nil =>
        cases Read.det hw (.base rfl rfl)
        simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo]
    | cons e₁ P₁' => simp at hP
  have hUF := Value.PinnableAlong.append hU hrF hF
  exact Value.PinnableAlong.append (Value.VisibleAlong.pinnableAlong hvis hcl) hrK hUF

/-- **The dead-view case of ARL-NORM-CROSS (B) / ARL-NS-CROSS-WRAP (2)**: a mutable borrow
    `M_i = MB(ℓ', β₀, none, …)` with a dead view, crossed by `M`'s path `R = R₁ ++ S` in the
    given-back value `v` of a visible activated reserved loan, in the current frame, has its hidden
    initial lifetime protected: its path is a pin path (a prefix of `M`'s) pinnable for `β₀`
    (`Value.PinnableAlong.arlCrossed_exitLive`), so `Env.ExitDeadPinned` applies. -/
theorem Env.arlCrossed_deadView_prot_exitLive {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S' : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S' Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R R₁ S : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hRS : R = R₁ ++ S) {ℓ' : LoanId} {β₀ : Lifetime}
    {σ_0 σ : BC.Ty} {u₀ : Value} (hcr : Read v R₁ (.mutBorrow ℓ' β₀ none σ_0 σ u₀))
    (hcur : ¬ Ω.OutsideCurFrame ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩) (hβ₀ : β₀ ∈ Ω.hidden) :
    β₀ ∈ Env.prot Γ Ω := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hcl : root.UnfoldedClean :=
    UnfoldedClean.of_wellFormed hD (hwfL.bindingsWf _ (List.mem_of_getElem? hv.get))
  subst hRS
  have hR₁ : v.StructAlong R₁ := (Value.StructAlong.split_fw hR hcr).1
  have hrq : Read root (Q ++ .loan :: .loan :: R₁) (.mutBorrow ℓ' β₀ none σ_0 σ u₀) :=
    hrK.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨v, rfl, hcr⟩⟩)
  have hpa : root.PinAlong (Q ++ .loan :: .loan :: R₁) := by
    have h := hv.pinAlong
    rw [hπ, show Q ++ .loan :: .loan :: (R₁ ++ S) = (Q ++ .loan :: .loan :: R₁) ++ S by simp] at h
    exact Value.PinAlong.prefix h
  exact hv.dead ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩ x root ℓ' β₀ σ_0 σ u₀ hv.get hrq hpa
    (.inr (Value.PinnableAlong.arlCrossed_exitLive hcl hvis hrK hR₁)) hcur hβ₀

/-- **A crossed borrow above the walk's violator is not a violator** (the topmost choice,
    `Env.WalkViolator.top`; `reports/bc3-inv-arl.md` §5 (2), `reports/bc3-atk-arl.md` C9–C10): a
    mutable borrow `M_i = MB(ℓ', β₀, some b, …)` crossed by `M`'s path `R = R₁ ++ S` in the
    given-back value `v` of a visible activated reserved loan, with `β₀` hidden and unprotected
    and `b` neither live nor protected, would be a violator at a strict prefix of `M`'s path (`b`
    is hidden by C10, the path is a pin path pinnable for `β₀`,
    `Value.PinnableAlong.arlCrossed_exitLive`). -/
theorem Env.WalkViolator.arlCrossed_notTop_exitLive {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E S' : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S' Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R R₁ S : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hRS : R = R₁ ++ S) (hS : S ≠ []) {ℓ' : LoanId} {β₀ b : Lifetime}
    {σ_0 σ : BC.Ty} {u₀ : Value} (hcr : Read v R₁ (.mutBorrow ℓ' β₀ (some b) σ_0 σ u₀))
    (hβ₀ : β₀ ∈ Ω.hidden) (hβ₀p : β₀ ∉ Env.prot Γ Ω) (hbl : b ∉ Γ.live)
    (hbp : b ∉ Env.prot Γ Ω) : False := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hcl : root.UnfoldedClean :=
    UnfoldedClean.of_wellFormed hD (hwfL.bindingsWf _ (List.mem_of_getElem? hv.get))
  subst hRS
  have hR₁ : v.StructAlong R₁ := (Value.StructAlong.split_fw hR hcr).1
  have hrq : Read root (Q ++ .loan :: .loan :: R₁) (.mutBorrow ℓ' β₀ (some b) σ_0 σ u₀) :=
    hrK.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨v, rfl, hcr⟩⟩)
  have hπ' : π.projs = (Q ++ .loan :: .loan :: R₁) ++ S := by rw [hπ]; simp
  have hpa : root.PinAlong (Q ++ .loan :: .loan :: R₁) := by
    have h := hv.pinAlong
    rw [hπ'] at h
    exact Value.PinAlong.prefix h
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hv.get]
  have hbh : b ∈ Ω.hidden :=
    (hwfL.viewLiveOrHidden_exitLive (π := ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩)
      (.base hl hrq)).resolve_left hbl
  exact hv.top _ S hπ' hS ⟨x, root, ℓ', β₀, b, σ_0, σ, u₀, hv.get, hrq, hpa,
    Value.PinnableAlong.arlCrossed_exitLive hcl hvis hrK hR₁, hβ₀, hbh, hbp, hβ₀p⟩

/-- **Every borrow crossed above the walk's violator in the current frame is a non-subject**
    (round 28; `reports/bc3-inv-arl.md` §6, `reports/bc3-atk-arl.md` C9–C10, C13): a mutable
    borrow crossed by `M`'s path in the given-back value of a visible activated reserved loan of a
    current-frame binding has a protected hidden initial lifetime (a dead view:
    `Env.arlCrossed_deadView_prot_exitLive`; a live or protected view: `Env.prot_of_liveLe`,
    `Env.prot_of_protLe`), or would be a violator above `M`
    (`Env.WalkViolator.arlCrossed_notTop_exitLive`). -/
theorem Env.WalkViolator.arlCrossed_nonSubject_exitLive {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E S' : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S' Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R R₁ S : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hRS : R = R₁ ++ S) (hS : S ≠ []) {ℓ' : LoanId} {β₀ : Lifetime}
    {β' : Option Lifetime} {σ_0 σ : BC.Ty} {u₀ : Value}
    (hcr : Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀)) (hcur : ¬ Ω.OutsideCurFrame π) :
    ¬ Ω.OutsideCurFrame ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩ ∧
      ¬ Env.FksSubject Γ Ω ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩ β₀ := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hcur' : ¬ Ω.OutsideCurFrame ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩ := hcur
  refine ⟨hcur', ?_⟩
  rintro (hhu | ⟨hout, -⟩)
  · obtain ⟨hβ₀h, hβ₀p⟩ := Finset.mem_sdiff.mp hhu
    have hβ₀h' : β₀ ∈ Ω.hidden := List.mem_toFinset.mp hβ₀h
    cases β' with
    | none =>
        exact hβ₀p (Env.arlCrossed_deadView_prot_exitLive hv hπ hvis hrK hR hRS hcr hcur' hβ₀h')
    | some b =>
        have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hv.get]
        have hrq : Read root (Q ++ .loan :: .loan :: R₁) (.mutBorrow ℓ' β₀ (some b) σ_0 σ u₀) :=
          hrK.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨v, rfl, hcr⟩⟩)
        have hleb := hwfL.toWellFormed.view_le_init
          (EnvRead.base (π := ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩) hl hrq)
        by_cases hbl : b ∈ Γ.live
        · exact hβ₀p (Env.prot_of_liveLe hhw hbl hβ₀h' hleb)
        by_cases hbp : b ∈ Env.prot Γ Ω
        · exact hβ₀p (Env.prot_of_protLe hhw hbp hβ₀h' hleb)
        exact Env.WalkViolator.arlCrossed_notTop_exitLive hv hπ hvis hrK hR hRS hS hcr hβ₀h' hβ₀p
          hbl hbp
  · exact hcur' hout

/-- **A hidden initial lifetime of a borrow crossed above the walk's violator is protected, in
    any frame** (round m10, the hidden slice of the outer-frame crossed-borrow gap G-out): a
    mutable borrow crossed by `M`'s path in the given-back value of a visible activated reserved
    loan, with `β₀` hidden, has `β₀` protected. A dead view: `Env.ExitDeadPinned` in the current
    frame (`Env.arlCrossed_deadView_prot_exitLive`), `Env.ExitOuterDeadPinned` in an outer one
    (the path is invisible below the activated loan); a live or protected view:
    `Env.prot_of_liveLe`/`prot_of_protLe`; otherwise it would be a violator above `M`
    (`Env.WalkViolator.arlCrossed_notTop_exitLive`). -/
theorem Env.WalkViolator.arlCrossed_hiddenInit_prot_exitLive {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E S' : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S' Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R R₁ S : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hRS : R = R₁ ++ S) (hS : S ≠ []) {ℓ' : LoanId} {β₀ : Lifetime}
    {β' : Option Lifetime} {σ_0 σ : BC.Ty} {u₀ : Value}
    (hcr : Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀)) (hβ₀ : β₀ ∈ Ω.hidden) :
    β₀ ∈ Env.prot Γ Ω := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  by_contra hβ₀p
  cases β' with
  | none =>
      by_cases hcur : Ω.OutsideCurFrame ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩
      · have hD : D.WellFormed := hwfL.declsWf
        have hcl : root.UnfoldedClean :=
          UnfoldedClean.of_wellFormed hD (hwfL.bindingsWf _ (List.mem_of_getElem? hv.get))
        have hR₁ : v.StructAlong R₁ := (Value.StructAlong.split_fw (hRS ▸ hR) hcr).1
        have hrq : Read root (Q ++ .loan :: .loan :: R₁) (.mutBorrow ℓ' β₀ none σ_0 σ u₀) :=
          hrK.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨v, rfl, hcr⟩⟩)
        have hpa : root.PinAlong (Q ++ .loan :: .loan :: R₁) := by
          have h := hv.pinAlong
          rw [hπ, hRS,
            show Q ++ .loan :: .loan :: (R₁ ++ S) = (Q ++ .loan :: .loan :: R₁) ++ S by simp] at h
          exact Value.PinAlong.prefix h
        have hnv : ¬ root.VisibleAlong (Q ++ .loan :: .loan :: R₁) := fun hvo => by
          obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvo hrK)
          simp [Value.visibleChildAt] at hd
        exact hβ₀p (hv.outerDead ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩ x root ℓ' β₀ σ_0 σ u₀
          hv.get hrq hpa (Value.PinnableAlong.arlCrossed_exitLive hcl hvis hrK hR₁) hnv hcur hβ₀)
      · exact hβ₀p (Env.arlCrossed_deadView_prot_exitLive hv hπ hvis hrK hR hRS hcr hcur hβ₀)
  | some b =>
      have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hv.get]
      have hrq : Read root (Q ++ .loan :: .loan :: R₁) (.mutBorrow ℓ' β₀ (some b) σ_0 σ u₀) :=
        hrK.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨v, rfl, hcr⟩⟩)
      have hleb := hwfL.toWellFormed.view_le_init
        (EnvRead.base (π := ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩) hl hrq)
      by_cases hbl : b ∈ Γ.live
      · exact hβ₀p (Env.prot_of_liveLe hhw hbl hβ₀ hleb)
      by_cases hbp : b ∈ Env.prot Γ Ω
      · exact hβ₀p (Env.prot_of_protLe hhw hbp hβ₀ hleb)
      exact Env.WalkViolator.arlCrossed_notTop_exitLive hv hπ hvis hrK hR hRS hS hcr hβ₀ hβ₀p
        hbl hbp

/-- **The `frozen_kill_steps` clauses of a borrow with a hidden protected initial lifetime** hold
    vacuously: it is no subject (clause (i)), and clause (ii) asks an unhidden one. -/
theorem Env.FksAt.of_hiddenProt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {q : Path} {β₀ : Lifetime} {β' : Option Lifetime} {σ : BC.Ty} {u : Value}
    (hh : β₀ ∈ Ω.hidden) (hp : β₀ ∈ Env.prot Γ Ω) : Env.FksAt D Δ Γ Ω q β₀ β' σ u := by
  have hh' : β₀ ∈ Ω.hidden.toFinset := List.mem_toFinset.mpr hh
  refine ⟨fun _ hs _ => absurd hs ?_, fun _ _ _ _ hn _ => absurd hh' hn⟩
  rintro (h | ⟨-, h⟩)
  · exact (Finset.mem_sdiff.mp h).2 hp
  · exact h (Finset.mem_union_right _ hh')

/-- **The `frozen_kill_steps` clauses of a borrow with an unhidden frozen initial lifetime and
    a frozen view (if any)** hold vacuously: it is no subject (clause (i)), and clause (ii) asks
    a non-frozen view or initial lifetime. -/
theorem Env.FksAt.of_frozenUnhidden {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {q : Path} {β₀ : Lifetime} {β' : Option Lifetime} {σ : BC.Ty} {u : Value}
    (hh : β₀ ∉ Ω.hidden) (hf : β₀ ∈ Γ.frozen) (hv : ∀ a, β' = some a → a ∈ Γ.frozen) :
    Env.FksAt D Δ Γ Ω q β₀ β' σ u := by
  refine ⟨fun _ hs _ => absurd hs ?_, fun a ha _ _ _ hn => ?_⟩
  · rintro (h | ⟨-, h⟩)
    · exact hh (List.mem_toFinset.mp (Finset.mem_sdiff.mp h).1)
    · exact h (Finset.mem_union_left _ hf)
  · rcases hn with hn | hn
    · exact absurd (hv a ha) hn
    · exact absurd hf hn

/-- Proof-only: **the congruence WRAP shape at a crossed `⊥`** (`Env.exitLiveWalk_arlNonStruct_crossWrap`,
    round 11, crate VE): `τ_f`'s node at `P₁` is a `⊥ A`, no mutable borrow of `toBC v` is crossed
    strictly between `P₁` and `M`'s image — or (round 12, ARL-NS-CROSS-ADT) `τ_f` records an ADT
    type at `P₁ ≠ []` whose instantiated field `k` (the next step of `M`'s image path) has a `⊥`
    above `M`, with no mutable borrow crossed inside the field — and a **congruence** re-check of
    `u` is available (Subtype-MutableLoan: `γ ≤ β` and `toBC v ≤ τ_f` in `Γ^Ω`, trans-free),
    whatever outcome the stored derivation took. Round 41 (PIN-E, `reports/bc3-inv-d2pp.md` §2):
    the round-37 conjunct F-H (the crossing fact of an outer WRAP) left the shape; the producer
    `Env.exitLiveWalk_arlNonStruct_crossWrap` splits on it (WRAP, or PIN of a crossed borrow
    whose form the WRAP would break, `Env.exitLiveWalk_arlCross_pinE`). -/
def Env.ArlCongrWrapShape (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (γ β : Option Lifetime) (τ_f : BC.Ty) (v : Value)
    (P₁ P₂ : BC.PathElems) (τ₁ : BC.Ty) : Prop :=
  ((∃ A, τ₁ = .bot A) ∧
    (∀ Q₁ Q₂ (b : Option BC.LftVar) p c, P₂ = Q₁ ++ .deref :: Q₂ →
      BC.Ty.StructAt v.toBC (P₁ ++ Q₁) (.mutBorrow b p c) → False) ∨
   P₁ ≠ [] ∧ ∃ (T' : String) (αs : List (Option BC.LftVar)) (τs' : List BC.Ty) (k : Nat)
      (P₂' : BC.PathElems), τ₁ = .adt T' αs τs' ∧ P₂ = .field k :: P₂' ∧
      (∀ (T_d : BC.TypeDecl) (αs' : List (Option Lifetime)) (n : Nat) (F : BC.Ty),
        D.HasTypeDecl T' T_d → αs = αs'.map BC.LftVar.ofOpt →
        (T_d.fieldTypes n αs' τs')[k]? = some F →
        ∃ P₃ P₄ A, P₂' = P₃ ++ P₄ ∧ BC.Ty.StructAt F P₃ (.bot A)) ∧
      (∀ Q₁ Q₂ (b : Option BC.LftVar) p c, P₂' = Q₁ ++ .deref :: Q₂ →
        BC.Ty.StructAt v.toBC (P₁ ++ .field k :: Q₁) (.mutBorrow b p c) → False)) ∧
    BC.LftLe (Env.hctx Γ Ω) γ β ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f

/-- A structural replacement replaces the node read along its path. -/
theorem BC.Ty.ReplaceAt.structAt_crw {u w : BC.Ty} :
    ∀ {σ σ' : BC.Ty} {P : BC.PathElems}, BC.Ty.ReplaceAt σ P u w σ' →
      BC.Ty.StructAt σ P u := by
  intro σ σ' P h
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih => exact .tuple hget ih
  | cons hget _ ih => exact .cons hget ih
  | mutBorrow _ ih => exact .mutBorrow ih

/-- **The `frozen_kill_steps` clauses of a borrow with its full form**: the live form gives every
    kill-step (`BC.Ctx.Le.kill_self`). -/
theorem Env.FksAt.of_full_crw {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {q : Path} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Ty} {w : Value}
    (h : HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) : Env.FksAt D Δ Γ Ω q α₀ α τ_p w :=
  ⟨fun _ _ _ => ⟨fun _ => h, fun _ => HasType.mono (BC.Ctx.Le.kill_self _ _) h⟩,
    fun _ _ _ _ _ _ => HasType.mono (BC.Ctx.Le.kill_self _ _) h⟩

/-- **The full form of a borrow below a visible activated reserved loan of an endable root**
    (round 14, the `endable` slice of ARL-NS-CROSS-WRAP (2)): at any well-formed state, a mutable
    borrow `MB(ℓ, β₀, b, σ_0, σ, u)` at a structural path `R₁` of the given-back value of a visible
    activated reserved loan, with a hidden unprotected view `b`, whose root's BC view is endable,
    has its full form `Γ^Ω ⊢ toBC u ≤ σ` in the congruence outcome of `Env.arlImage_cases` with a
    mutable-borrow image (`Env.arlDeadFull_of_endable`; round m3: or the WRAP-DR data of a
    Dead-Right-only tie, second outcome); the other outcomes are returned. At the
    state after the congruence WRAP of `M` (which keeps the BC view, hence `endable`), it gives
    the crossed borrows their full form; `Env.exitLiveWalk_arlNonStruct_crossWrapRes` (2) assumes
    its absence, so it is vacuous there. -/
theorem Env.arlCrossedFull_of_endable_crw {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω) {p : Nat}
    {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value} {R₁ : PathElems}
    {ℓ : LoanId} {β₀ b : Lifetime} {σ_0 σ : BC.Ty} {u : Value}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR₁ : v.StructAlong R₁) (hrM : Read v R₁ (.mutBorrow ℓ β₀ (some b) σ_0 σ u))
    (hb : b ∈ Ω.hidden) (hbp : b ∉ Env.prot Γ Ω) (hE : root.toBC.Endable D Δ.toBC Γ) :
    HasType D Δ (Env.hctx Γ Ω) ∅ u σ ∨
    (∃ (b' : Option Lifetime) (τ'_p τ'_c : BC.Ty) (Α' : BC.LftSet),
      BC.Ty.StructAt τ_f (PathElems.toBCS R₁) (.mutBorrow b' τ'_p τ'_c) ∧
      BC.LftDead (Env.hctx Γ Ω) b' ∧
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false (.mutBorrow (some b) σ u.toBC) ∧
      BC.Compat D (.mutBorrow (some b) σ u.toBC) (.mutBorrow b' τ'_p τ'_c)) ∨
    (∃ P₁ P₂ τ₁, PathElems.toBCS R₁ = P₁ ++ P₂ ∧ BC.Ty.StructAt τ_f P₁ τ₁ ∧
      ¬ τ₁.StructHead) ∨
    (∃ (b' : Option Lifetime) (τ'_p τ'_c img : BC.Ty) (Γ' : BC.LftCtx),
      BC.Ty.StructAt τ_f (PathElems.toBCS R₁) img ∧ Env.ArlMBImg img b' τ'_p τ'_c ∧
      (Γ' = Env.hctx Γ Ω ∨ Γ' = (Env.hctx Γ Ω).killOpt β) ∧ BC.LftDead Γ' b' ∧
      ¬ (Γ' = Env.hctx Γ Ω ∧ img = .mutBorrow (BC.LftVar.ofOpt b') τ'_p τ'_c)) ∨
    ∃ Γ' : BC.LftCtx, (Γ' = Env.hctx Γ Ω ∨ Γ' = (Env.hctx Γ Ω).killOpt β) ∧
      BC.SubtypeTF.DeadRightAlong D Δ.toBC Γ' (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f
        (PathElems.toBCS R₁) := by
  rcases Env.arlImage_cases hwf hhw hget hvis hrK hR₁ hrM hb hbp with h1 |
      ⟨b', τ'_p, τ'_c, img, Γ', Α', hst, himg, -, hΓ', hsub, hfree, hdead, -, -⟩ |
      ⟨Γ', hΓ', hdr, -, -⟩
  rotate_right
  · exact .inr (.inr (.inr (.inr ⟨Γ', hΓ', hdr⟩)))
  · exact .inr (.inr (.inl h1))
  · by_cases hc : Γ' = Env.hctx Γ Ω ∧ img = .mutBorrow (BC.LftVar.ofOpt b') τ'_p τ'_c
    · obtain ⟨rfl, rfl⟩ := hc
      have hst' : BC.Ty.StructAt τ_f (PathElems.toBCS R₁) (.mutBorrow b' τ'_p τ'_c) := by
        simp only [BC.LftVar.monadLift_eq_ofOpt]; exact hst
      rcases Env.arlDeadFull_of_endable hwf hhw hget hvis hrK hE hst' hsub (hfree rfl) hb hbp
          hdead with h | ⟨hf, hcm⟩
      · exact .inl h
      · exact .inr (.inl ⟨b', τ'_p, τ'_c, Α', hst', hdead, hf, hcm⟩)
    · exact .inr (.inr (.inr (.inl ⟨b', τ'_p, τ'_c, img, Γ', hst, himg, hΓ', hdead, hc⟩)))

/-- **The good-header gate refines a retype-or-gap split** (round m24a): in the gap, a crossed
    borrow inside the gate (`Env.DrCrossGated_wdr`, w3's `Value.DrCrossGood_m19w3`) still has its
    typings (`Env.DrCrossGoodAt_wdr.hasType`), so the gap is left only outside the gate. -/
theorem Env.retype_or_gated_m24a {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {β' : Option Lifetime} {σ : BC.Ty} {u₀ u : Value} {G : Prop}
    (h : (∀ c : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt c) ∅ u₀ σ →
      HasType D Δ ((Env.hctx Γ Ω).killOpt c) ∅ u σ) ∨ G) :
    (∀ c : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt c) ∅ u₀ σ →
      HasType D Δ ((Env.hctx Γ Ω).killOpt c) ∅ u σ) ∨
      (G ∧ ¬ Env.DrCrossGated_wdr D Δ Γ Ω β' σ u₀ u) := by
  rcases h with h | h
  · exact .inl h
  · by_cases hg : Env.DrCrossGated_wdr D Δ Γ Ω β' σ u₀ u
    · exact .inl fun c ht => (hg c ht).hasType hD
    · exact .inr ⟨h, hg⟩

/-- `Env.arlCrossed_retype_exitLive` for a write at the path `R` of any mutable borrow of the
    given-back value (round m20/m21: the wrapped borrow need not be the walk's violator). -/
theorem Env.arlCrossed_retype_exitLiveG {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S' : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S' Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R R₁ S : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    {ℓN : LoanId} {α₀N : Lifetime} {αN : Option Lifetime} {pN0 pN : BC.Ty} {wN : Value}
    (hrM : Read v R (.mutBorrow ℓN α₀N αN pN0 pN wN))
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hRS : R = R₁ ++ S) (hS : S ≠ []) {ℓ' : LoanId} {β₀ : Lifetime}
    {β' : Option Lifetime} {σ_0 σ : BC.Ty} {u₀ u out : Value}
    (hcr : Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀)) {X : Value}
    (hwAll : Write root (Q ++ .loan :: .loan :: R) X out)
    {q : Path} (hqpos : q.pos = π.pos) (hq : q.projs = Q ++ .loan :: .loan :: R₁)
    (hr : EnvRead (Ω.update π.pos out) q (.mutBorrow ℓ' β₀ β' σ_0 σ u))
    (hhid : (Ω.update π.pos out).hidden = Ω.hidden)
    (hanc : (Ω.update π.pos out).anchors = Ω.anchors) {G : PathElems → Prop}
    (hkey : ∀ S₀, u₀.toBC.WellFormed D Δ.toBC → σ.WellFormed D Δ.toBC →
      BC.Ty.ReplaceAt u₀.toBC (PathElems.toBCS S₀)
        (Value.mutBorrow ℓN α₀N αN pN0 pN wN).toBC X.toBC u.toBC →
      (∀ c : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt c) ∅ u₀ σ →
        HasType D Δ ((Env.hctx Γ Ω).killOpt c) ∅ u σ) ∨ G S₀) :
    Env.FksAt D Δ Γ (Ω.update π.pos out) q β₀ β' σ u ∨ ∃ S₀, S = .deref :: S₀ ∧ G S₀ := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hrq : Read root (Q ++ .loan :: .loan :: R₁) (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) :=
    hrK.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨v, rfl, hcr⟩⟩)
  obtain ⟨qp, qs⟩ := q
  simp only at hqpos hq
  subst hqpos hq
  have hold : EnvRead Ω ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) :=
    .base hl hrq
  cases S with
  | nil => exact absurd rfl hS
  | cons e S₀ =>
  subst hRS
  obtain ⟨y, hy, hyr⟩ := hrM.split
  obtain rfl := Read.det hy hcr
  obtain ⟨c, hc, hcM⟩ := Read.cons_iff.mp hyr
  cases e with
  | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.childAt] at hc
  | deref =>
  simp only [Value.childAt, Option.some.injEq] at hc
  subst hc
  have hstr : u₀.StructAlong S₀ := by
    have h := (Value.StructAlong.split_fw hR hcr).2
    simpa only [Value.StructAlong] using h
  -- the write below `E`
  have hpath : Q ++ .loan :: .loan :: (R₁ ++ .deref :: S₀) =
      (Q ++ .loan :: .loan :: R₁) ++ .deref :: S₀ := by simp
  rw [hpath] at hwAll
  obtain ⟨E₁, E₁', hrE₁, hwE₁, hwroot⟩ := Write.split hwAll
  obtain rfl := Read.det hrE₁ hrq
  have hget₁ : (Ω.update π.pos out).bindings[π.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π.pos out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hl₁ : (Ω.update π.pos out).lookup π.pos = some out := by simp [Env.lookup, hget₁]
  have hE₁' : E₁' = .mutBorrow ℓ' β₀ β' σ_0 σ u := by
    cases hr with
    | base hl' hr' =>
        rw [hl₁] at hl'
        cases hl'
        exact Read.det (Write.readback hwroot) hr'
  subst hE₁'
  obtain ⟨u₀', hu₀', hwu, -⟩ := Write.cons_inv_mutBorrow hwE₁
  simp only [Value.mutBorrow.injEq] at hu₀'
  obtain ⟨-, -, -, -, -, rfl⟩ := hu₀'
  have hrep := Write.toBC_replaceAt_struct S₀ hstr hcM hwu
  -- well-formedness of `E`'s content and promise
  obtain ⟨Α₀, hwE⟩ := hwfL.wellFormed_of_envRead_hctx hold
  have hwEb := (hwE.weak hD).toBCWF
  simp only [Value.toBC] at hwEb
  obtain ⟨-, hwσ, hwu₀, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwEb
  rcases hkey S₀ hwu₀ hwσ hrep with hty | hgap
  · refine .inl (Env.FksAt.of_retyped (Env.FksAt.of_fks2_arlShapes hv.inv.frozenKillSteps2 hold)
      ?_ hhid ?_ ?_ ?_ ?_ hty)
    · have hwE : EnvWrite Ω ⟨π.pos, Q ++ .loan :: .loan :: (R₁ ++ .deref :: S₀)⟩ X
          (Ω.update π.pos out) := by
        rw [← hpath] at hwAll
        exact .base hl hwAll rfl
      refine Env.posKept_of_write hwE _ fun e' T heq => ?_
      have h₁ := congrArg (fun p : Path => p.projs.length) heq
      simp only [Path.append_projs, List.length_append, List.length_cons] at h₁
      omega
    · exact Env.hctx_congr (fun z => by rw [hhid]) fun q => by rw [hanc]
    · exact Env.prot_congr_perm rfl fun q => by rw [hanc]
    · intro hout
      unfold Env.OutsideCurFrame at hout ⊢
      rwa [Env.curFrame_bindings_length_update] at hout
    · intro η hη
      rw [Env.chain_congr_perm (Ω := Ω.update π.pos out) (Ω' := Ω) (fun z => by rw [hhid])
        (fun q => by rw [hanc])]
      exact hη
  · exact .inr ⟨S₀, rfl, hgap⟩

/-- **A borrow crossed above the walk's violator keeps its `frozen_kill_steps` clauses across a
    write `X` at `M`, given the retyping of its content** (G-out′ inversion, round m12,
    `reports/bc3-w4-m12.md` §1): `M = MB(ℓ, α₀, some α, …)` at `R = R₁ ++ deref :: S₀` of the
    given-back value `v` of a visible activated reserved loan, the crossed borrow
    `E = MB(ℓ', β₀, β', σ_0, σ, u₀)` at `R₁`. `E`'s content becomes `u`, `u₀` with `M` replaced by
    `X` (`Write.toBC_replaceAt_struct`); its source clauses (FKS v2, `Env.FksAt.of_fks2_arlShapes`)
    carry over (`Env.FksAt.of_retyped`, the position kept, `Env.posKept_of_write`) when every
    typing of `u₀` against `σ` is one of `u` (`hkey`), else `G` holds. -/
theorem Env.arlCrossed_retype_exitLive {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S' : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S' Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R R₁ S : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hRS : R = R₁ ++ S) (hS : S ≠ []) {ℓ' : LoanId} {β₀ : Lifetime}
    {β' : Option Lifetime} {σ_0 σ : BC.Ty} {u₀ u out : Value}
    (hcr : Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀)) {X : Value}
    (hwAll : Write root (Q ++ .loan :: .loan :: R) X out)
    {q : Path} (hqpos : q.pos = π.pos) (hq : q.projs = Q ++ .loan :: .loan :: R₁)
    (hr : EnvRead (Ω.update π.pos out) q (.mutBorrow ℓ' β₀ β' σ_0 σ u))
    (hhid : (Ω.update π.pos out).hidden = Ω.hidden)
    (hanc : (Ω.update π.pos out).anchors = Ω.anchors) {G : PathElems → Prop}
    (hkey : ∀ S₀, u₀.toBC.WellFormed D Δ.toBC → σ.WellFormed D Δ.toBC →
      BC.Ty.ReplaceAt u₀.toBC (PathElems.toBCS S₀)
        (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC X.toBC u.toBC →
      (∀ c : Option Lifetime, HasType D Δ ((Env.hctx Γ Ω).killOpt c) ∅ u₀ σ →
        HasType D Δ ((Env.hctx Γ Ω).killOpt c) ∅ u σ) ∨ G S₀) :
    Env.FksAt D Δ Γ (Ω.update π.pos out) q β₀ β' σ u ∨ ∃ S₀, S = .deref :: S₀ ∧ G S₀ := by
  have hrM : Read v R (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := by
    have hrr := hv.read
    rw [hπ] at hrr
    obtain ⟨m, hm, hmr⟩ := hrr.split
    obtain rfl := Read.det hm hrK
    obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
    simp only [Value.childAt, Option.some.injEq] at hc₁
    subst hc₁
    obtain ⟨c₂, hc₂, hr₂⟩ := Read.cons_iff.mp hr₁
    simp only [Value.childAt, Option.some.injEq] at hc₂
    subst hc₂
    exact hr₂
  exact Env.arlCrossed_retype_exitLiveG hv hrM hrK hR hRS hS hcr hwAll hqpos hq hr hhid hanc hkey

/-- **The loan region and the future type of a visible activated reserved loan of a named binding
    are hidden-free** (`Env.activated_region_visible`, from `hidden_wf`'s third conjunct). -/
theorem Env.arl_loan_hiddenFree {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {p : Nat}
    {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty}
    {β : Option Lifetime} {τ_f : BC.Ty} {c : Value}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f c)) :
    (∀ b₀, β = some b₀ → b₀ ∉ Ω.hidden) ∧ ∀ a' ∈ τ_f.lifetimes, a' ∉ Ω.hidden := by
  have hdis := Env.activated_region_visible hhw hget hrK hvis
    (τ := .mutLoan (BC.LftVar.ofOpt β) τ_f) (by simp [Value.actStored])
  have hno : ∀ z ∈ (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).lifetimes, z ∉ Ω.hidden :=
    fun z hz hh => by
      have hm : z ∈ Ω.hidden.toFinset ∩ (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).lifetimes :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh, hz⟩
      rw [hdis] at hm
      exact Finset.notMem_empty z hm
  refine ⟨fun b₀ hβ => hno b₀ ?_, fun a' ha => hno a' ?_⟩
  · subst hβ
    simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
  · simp only [BC.Ty.lifetimes]
    exact Finset.mem_union_right _ ha

/-- **The crossed borrow's promise tie under the congruence WRAP shape** (round m14, D2's last
    row): with `Env.ArlCongrWrapShape`'s first conjunct (`hcase`: the `⊥` — or the recorded ADT
    — of `τ_f` at `P₁`, no mutable borrow crossed below `P₁` on the way to `M`), the congruence
    re-check `σv ≤ τ_f` (`hsub`) and no Dead-Right crossing (`hDR`), a mutable borrow
    `&β'' mut (σ | c₀)` of `σv` at `R₁'` (strictly above `M`) has its image
    `&b' mut (A_f | C_f)` in `τ_f` with `A_f ≤ σ` (`BC.SubtypeTF.crossTie_cases`: a non-structural
    node of `τ_f` above it would sit above `P₁` — impossible, `BC.Ty.StructAt.prefix_structHead` —
    or at `P₁`, putting the crossing below `P₁`); `A_f` is hidden-free (round m16: the hidden
    region is handled by the caller, `Env.tgtFail_tie_rest`). -/
theorem Env.crossWrap_tie {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {τ_f σv : BC.Ty} (hτf : ∀ a ∈ τ_f.lifetimes, a ∉ Ω.hidden)
    (hwf : σv.WellFormed D Δ.toBC) {P₁ P₂ : BC.PathElems} {τ₁ : BC.Ty}
    (hcase : ((∃ A, τ₁ = .bot A) ∧
      (∀ Q₁ Q₂ (b : Option BC.LftVar) p c, P₂ = Q₁ ++ .deref :: Q₂ →
        BC.Ty.StructAt σv (P₁ ++ Q₁) (.mutBorrow b p c) → False)) ∨
      P₁ ≠ [] ∧ ∃ (T' : String) (αs : List (Option BC.LftVar)) (τs' : List BC.Ty) (k : Nat)
        (P₂' : BC.PathElems), τ₁ = .adt T' αs τs' ∧ P₂ = .field k :: P₂' ∧
        (∀ (T_d : BC.TypeDecl) (αs' : List (Option Lifetime)) (n : Nat) (F : BC.Ty),
          D.HasTypeDecl T' T_d → αs = αs'.map BC.LftVar.ofOpt →
          (T_d.fieldTypes n αs' τs')[k]? = some F →
          ∃ P₃ P₄ A, P₂' = P₃ ++ P₄ ∧ BC.Ty.StructAt F P₃ (.bot A)) ∧
        (∀ Q₁ Q₂ (b : Option BC.LftVar) p c, P₂' = Q₁ ++ .deref :: Q₂ →
          BC.Ty.StructAt σv (P₁ ++ .field k :: Q₁) (.mutBorrow b p c) → False))
    {Α : BC.LftSet} (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α σv τ_f)
    (hDR : ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω) Α σv τ_f (P₁ ++ P₂))
    (hτ₁ : BC.Ty.StructAt τ_f P₁ τ₁) (hn : ¬ τ₁.StructHead) {R₁' S₀' : BC.PathElems}
    (hPe : P₁ ++ P₂ = R₁' ++ .deref :: S₀') {β'' : Option Lifetime} {σ c₀ : BC.Ty}
    (hc : BC.Ty.StructAt σv R₁' (.mutBorrow (BC.LftVar.ofOpt β'') σ c₀)) :
    ∃ (b' : Option BC.LftVar) (A_f C_f : BC.Ty),
      BC.Ty.StructAt τ_f R₁' (.mutBorrow b' A_f C_f) ∧
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ A_f σ ∧ ∀ a ∈ A_f.lifetimes, a ∉ Ω.hidden := by
  have hbelow : ∀ Q', R₁' = P₁ ++ Q' → False := by
    intro Q' hQ'
    subst hQ'
    have hP₂ : P₂ = Q' ++ .deref :: S₀' := by
      have h := hPe
      rw [List.append_assoc] at h
      exact List.append_cancel_left h
    rcases hcase with ⟨-, hnm₂⟩ | ⟨-, T', αs, τs', k, P₂', -, rfl, -, hnmF⟩
    · exact hnm₂ Q' S₀' _ _ _ hP₂ hc
    · cases Q' with
      | nil => simp at hP₂
      | cons e Q'' =>
          simp only [List.cons_append, List.cons.injEq] at hP₂
          obtain ⟨rfl, hP₂'⟩ := hP₂
          exact hnmF Q'' S₀' _ _ _ hP₂' hc
  rcases BC.SubtypeTF.crossTie_cases hwf hsub hc S₀' with ⟨Q₁, Q₂, τ₂, hQ, hst₂, hn₂⟩ | hdr |
      ⟨b', A_f, C_f, hτ, hA⟩
  · exfalso
    subst hQ
    rw [List.append_assoc] at hPe
    rcases List.append_eq_append_iff.mp hPe with ⟨a', rfl, -⟩ | ⟨c', rfl, -⟩
    · cases a' with
      | nil => exact hbelow Q₂ (by simp)
      | cons e T => exact hn (BC.Ty.StructAt.prefix_structHead hst₂ hτ₁)
    · cases c' with
      | nil => exact hbelow Q₂ (by simp)
      | cons e T => exact hn₂ (BC.Ty.StructAt.prefix_structHead hτ₁ hst₂)
  · exact absurd (by rw [hPe]; exact hdr) hDR
  · refine ⟨b', A_f, C_f, hτ, hA, fun a ha => hτf a ?_⟩
    apply hτ.lifetimes_subset
    simp only [BC.Ty.lifetimes]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)

/-- **The crossed borrow's promise tie under the dead-image congruence** (round m14, D4's last
    row; the ActNORM twin of `Env.crossWrap_tie`): with the congruence re-check `σv ≤ τ_f` in
    `Γ^Ω` (`hsub`), `τ_f` structural down to `M`'s image (`hst`) and no Dead-Right crossing down
    to `M` (`hDR`), a mutable borrow `&β'' mut (σ | c₀)` of `σv` at `R₁'` strictly above `M` has
    its image `&b' mut (A_f | C_f)` in `τ_f` with `A_f ≤ σ` (`BC.SubtypeTF.crossTie_cases`: a
    non-structural node of `τ_f` above `M`'s image contradicts `hst`,
    `BC.Ty.StructAt.prefix_structHead`); `A_f` is hidden-free. -/
theorem Env.crossNorm_tie {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {τ_f σv : BC.Ty} (hτf : ∀ a ∈ τ_f.lifetimes, a ∉ Ω.hidden)
    (hwf : σv.WellFormed D Δ.toBC) {P : BC.PathElems} {img : BC.Ty}
    (hst : BC.Ty.StructAt τ_f P img) {Α : BC.LftSet}
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α σv τ_f)
    (hDR : ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω) Α σv τ_f P)
    {R₁' S₀' : BC.PathElems} (hPe : P = R₁' ++ .deref :: S₀') {β'' : Option Lifetime}
    {σ c₀ : BC.Ty} (hc : BC.Ty.StructAt σv R₁' (.mutBorrow (BC.LftVar.ofOpt β'') σ c₀)) :
    ∃ (b' : Option BC.LftVar) (A_f C_f : BC.Ty),
      BC.Ty.StructAt τ_f R₁' (.mutBorrow b' A_f C_f) ∧
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ A_f σ ∧ ∀ a ∈ A_f.lifetimes, a ∉ Ω.hidden := by
  rcases BC.SubtypeTF.crossTie_cases hwf hsub hc S₀' with ⟨Q₁, Q₂, τ₂, hQ, hst₂, hn₂⟩ | hdr |
      ⟨b', A_f, C_f, hτ, hA⟩
  · exfalso
    subst hQ
    rw [hPe, List.append_assoc] at hst
    cases Q₂ with
    | nil => exact hn₂ (BC.Ty.StructAt.prefix_structHead hst hst₂)
    | cons e T =>
        rw [List.cons_append] at hst
        exact hn₂ (BC.Ty.StructAt.prefix_structHead hst hst₂)
  · exact absurd (by rw [hPe]; exact hdr) hDR
  · refine ⟨b', A_f, C_f, hτ, hA, fun a ha => hτf a ?_⟩
    apply hτ.lifetimes_subset
    simp only [BC.Ty.lifetimes]
    exact Finset.mem_union_left _ (Finset.mem_union_right _ ha)

/-- **The crossed borrow's hidden-region row from the stored re-check** (round m14, D4's last
    row): the activated reserved loan's stored re-check `mut_loan γ (toBC v) ≤ mut_loan β τ_f`
    inverts (`BC.SubtypeTF.mutLoan_botAt_inv_live_arlCases`; `τ_f` not `Env.ArlTopOK` is itself
    a non-structural node) to `toBC v ≤ τ_f` in `Γ^Ω` or `kill(Γ^Ω, β)`, then
    `Env.arlPromise_open`. -/
theorem Env.arlRecheck_promiseOpen {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hD : D.WellFormed) (hhw : Env.HiddenWf Γ Ω) {p : Nat} {x : String} {root : Value}
    {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime}
    {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hwfσc : (BC.Ty.mutLoan γ v.toBC).WellFormed D Δ.toBC) (hσ : v.toBC.StructHead)
    (htf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (.mutLoan γ v.toBC) (.mutLoan β τ_f))
    {R₁' S₀' : BC.PathElems} {β'' : Option Lifetime} {σ c₀ : BC.Ty}
    (hc : BC.Ty.StructAt v.toBC R₁' (.mutBorrow (BC.LftVar.ofOpt β'') σ c₀)) {b : Lifetime}
    {p' c' : BC.Ty} (hst : BC.Ty.StructAt σ S₀' (.mutBorrow (BC.LftVar.ofOpt (some b)) p' c'))
    (hb : b ∈ Ω.hidden) :
    Env.ArlPromiseOpen D Δ Γ Ω β (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f R₁' σ S₀' := by
  obtain ⟨hβ, hτf⟩ := Env.arl_loan_hiddenFree hhw hget hvis hrK
  have hwfv : v.toBC.WellFormed D Δ.toBC := (BC.Ty.WellFormed.mutLoan_iff.mp hwfσc).1
  by_cases hτ : Env.ArlTopOK τ_f
  · rcases BC.SubtypeTF.mutLoan_botAt_inv_live_arlCases hD htf hwfσc hσ hτ with
      ⟨-, hs⟩ | ⟨-, hs, -⟩
    · exact Env.arlPromise_open hhw hβ hτf (.inl rfl) hwfv hs hc hst hb
    · exact Env.arlPromise_open hhw hβ hτf (.inr rfl) hwfv hs hc hst hb
  · exact ⟨_, .inl rfl, .inl ⟨[], R₁', τ_f, rfl, .nil, fun h => hτ (.inr (.inl h))⟩⟩

/-- Proof-only (round m27): **a dead mutable borrow crossed on `M`'s path `R` in the given-back
    value, with its full form in `Γ^Ω`** — the PIN-D premise. -/
def Env.ArlCrossPinD (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (v : Value)
    (R : PathElems) : Prop :=
  ∃ (R₁ S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (σ_0 σ : BC.Ty) (u : Value),
    R = R₁ ++ S ∧ S ≠ [] ∧ Read v R₁ (.mutBorrow ℓ' β₀ none σ_0 σ u) ∧
    HasType D Δ (Env.hctx Γ Ω) ∅ u σ

/-- **The crossing fact of the ActNORM below a visible activated reserved loan, from PIN-D's
    negation** (round m115I; moved here from `ExitNormPinD115.lean` in round m118A, next to
    `Env.ArlCrossPinD`): at the content `fakeMutLoan γ v` and the path `loan :: R` of
    `Env.exitLiveWalk_arlNormCore`, when no dead mutable borrow crossed on `R` has its full form
    (`¬ Env.ArlCrossPinD`, in scope at every crossing producer after the PIN-D case split). -/
theorem Env.NormCrossHAt_m105A.of_notPinD_m115I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {γ : Option Lifetime} {v nv : Value} {R : PathElems}
    (hnpd : ¬ Env.ArlCrossPinD D Δ Γ Ω v R) :
    Env.NormCrossHAt_m105A D Δ Ω (.fakeMutLoan γ v) (.loan :: R) nv (Env.hctx Γ.thaw Ω) := by
  refine Env.NormCrossHAt_m105A.of_notFull_m115I hhw ?_
  intro P₁ P₂ ℓ α₀ τ_p_0 τ_p w hP hr ht
  cases P₁ with
  | nil => cases Read.det hr (.base rfl rfl)
  | cons e R₁ =>
      obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hr
      have he : e = .loan := by
        have h := congrArg List.head? hP
        simpa using h.symm
      subst he
      simp only [Value.childAt, Option.some.injEq] at hc₁
      subst hc₁
      have hR : R = R₁ ++ .deref :: P₂ := by
        have h := congrArg List.tail hP
        simpa using h
      exact hnpd ⟨R₁, .deref :: P₂, ℓ, α₀, τ_p_0, τ_p, w, hR, by simp, hr₁, ht⟩

/-- Proof-only (round m28): **the `BC.SrcNFOf` gap at the value level, after PIN-D**: a mutable
    borrow `D` of the crossed borrow's content `u₀` at a strict structural prefix `S₁` of the path
    `S₀`, not forgettable in a kill descendant of `Γ^Ω`, which is live or lacks its full form in
    `Γ^Ω` (a dead `D` with its full form is pinned, `Env.exitLiveWalk_arlCross_pinD`); round m28: a
    dead `D` without it has a frozen initial lifetime, or a hidden one that is protected or inside
    a folded value hiding its chain (otherwise `D` is an FKS subject, whose main clause is the full
    form); round m30: a protected one is moreover frozen-reached (`Env.frz`; otherwise
    `Env.OuterProtForms` gives the full form); round m31: never inside a folded value hiding
    its chain (`Env.arlGiven_notIFHC`: the loan's path is visible, `D`'s is structural). The dead
    disjunct left — `β₀D` frozen, or hidden, protected and frozen-reached — is the **bad-header
    (`unfit_frozen`) class** at `D` (`Env.UnfitFrozen`, `Env.BadHeaderClass`); accepted as this
    residue's final form for now (owner decision, round m31 (b)). Round m29
    (`reports/bc3-inv-liveD.md`): with the leaf failure `Lb` of the target below the dead node —
    for the WRAP / NORM of the violator (`Env.CrossLbW`, `Env.CrossLbN`), a mutable-borrow type
    whose region is hidden, unprotected and below the violator's view in `Γ^Ω`, or (NORM) the
    index failure. -/
def Env.SrcNFRest (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (Lb : BC.LftCtx → BC.LftSet → BC.Ty → Prop) (u₀ : Value) (S₀ : PathElems) : Prop :=
  ∃ (S₁ S₂ : PathElems) (ℓD : LoanId) (β₀D : Lifetime) (αD : Option Lifetime) (σ0D σD : BC.Ty)
    (uD : Value) (Γ' : BC.LftCtx) (Α' : BC.LftSet),
    S₀ = S₁ ++ .deref :: S₂ ∧ Read u₀ S₁ (.mutBorrow ℓD β₀D αD σ0D σD uD) ∧
    BC.LftCtx.KillDescCkr (Env.hctx Γ Ω) Γ' ∧
    ¬ BC.Forgettable D Δ.toBC Γ' Α' false (Value.mutBorrow ℓD β₀D αD σ0D σD uD).toBC ∧
    (∃ (Γ'' : BC.LftCtx) (Α'' : BC.LftSet) (n : BC.Ty),
      BC.LftCtx.KillDescCkr (Env.hctx Γ Ω) Γ'' ∧ Lb Γ'' Α'' n) ∧
    (αD ≠ none ∨ (¬ HasType D Δ (Env.hctx Γ Ω) ∅ uD σD ∧
      (β₀D ∈ Γ.frozen ∨ (β₀D ∈ Ω.hidden ∧ β₀D ∈ Env.prot Γ Ω ∧ β₀D ∈ Env.frz Γ Ω))))

/-- The FKS clauses, invisibility, outer frame and read (round m30) of the mutable borrows in a
    crossed borrow's content below a visible activated reserved loan, in an outer frame (round
    m28). -/
theorem Env.arlCrossContent_fks {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R₁ : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    {ℓ' : LoanId} {β₀' : Lifetime} {β' : Option Lifetime} {σ_0' σ' : BC.Ty} {u₀ : Value}
    (hcr : Read v R₁ (.mutBorrow ℓ' β₀' β' σ_0' σ' u₀)) (hout : Ω.OutsideCurFrame π) :
    ∀ (T : PathElems) (ℓD : LoanId) (β₀D : Lifetime) (αD : Option Lifetime) (σ0D σD : BC.Ty)
      (uD : Value), Read u₀ T (.mutBorrow ℓD β₀D αD σ0D σD uD) →
      Env.FksAt D Δ Γ Ω ⟨π.pos, (Q ++ .loan :: .loan :: R₁) ++ .deref :: T⟩ β₀D αD σD uD ∧
      ¬ Ω.VisiblePath ⟨π.pos, (Q ++ .loan :: .loan :: R₁) ++ .deref :: T⟩ ∧
      Ω.OutsideCurFrame ⟨π.pos, (Q ++ .loan :: .loan :: R₁) ++ .deref :: T⟩ ∧
      EnvRead Ω ⟨π.pos, (Q ++ .loan :: .loan :: R₁) ++ .deref :: T⟩
        (.mutBorrow ℓD β₀D αD σ0D σD uD) := by
  intro T ℓD β₀D αD σ0D σD uD hT
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hv.get]
  have hrr : Read root ((Q ++ .loan :: .loan :: R₁) ++ .deref :: T)
      (.mutBorrow ℓD β₀D αD σ0D σD uD) := by
    have h₁ : Read (.mutBorrow ℓ' β₀' β' σ_0' σ' u₀) (.deref :: T)
        (.mutBorrow ℓD β₀D αD σ0D σD uD) :=
      Read.cons_iff.mpr ⟨u₀, by simp only [Value.childAt], hT⟩
    have h₃ : Read v (R₁ ++ .deref :: T) (.mutBorrow ℓD β₀D αD σ0D σD uD) := hcr.append h₁
    have h₂ : Read root (Q ++ .loan :: .loan :: (R₁ ++ .deref :: T))
        (.mutBorrow ℓD β₀D αD σ0D σD uD) :=
      hrK.append (Read.cons_iff.mpr ⟨.fakeMutLoan γ v, by simp [Value.childAt],
        Read.cons_iff.mpr ⟨v, by simp [Value.childAt], h₃⟩⟩)
    simpa using h₂
  refine ⟨Env.FksAt.of_fks2_arlShapes hv.inv.frozenKillSteps2 (.base hl hrr), ?_, hout,
    .base hl hrr⟩
  rintro ⟨x', root', hget', hvo⟩
  rw [hv.get] at hget'
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hget')
  change root.VisibleAlong ((Q ++ .loan :: .loan :: R₁) ++ .deref :: T) at hvo
  rw [List.append_assoc] at hvo
  obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvo hrK)
  simp [Value.visibleChildAt] at hd

/-- PIN-D witnesses along a prefix of `M`'s path are witnesses along the path (round m29). -/
theorem Env.ArlCrossPinD.of_prefix {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    {v : Value} {R R_E S_E : PathElems} (hRE : R = R_E ++ S_E)
    (h : Env.ArlCrossPinD D Δ Γ Ω v R_E) : Env.ArlCrossPinD D Δ Γ Ω v R := by
  obtain ⟨R₁, S, ℓ', β₀, σ_0, σ, u, hRS, hS, hr, ht⟩ := h
  refine ⟨R₁, S ++ S_E, ℓ', β₀, σ_0, σ, u, by rw [hRE, hRS, List.append_assoc], ?_, hr, ht⟩
  intro he
  exact hS (List.append_eq_nil_iff.mp he).1

/-- **No folded value above the given-back content of a visible activated reserved loan**
    (round m31): along a visible path `Q` to the loan, then into its given-back value `v` along a
    structural path `P`, no strict prefix reads a folded ADT value; so no such position is inside a
    folded value hiding any lifetime's chain. -/
theorem Env.arlGiven_notIFHC {Ω : Env} {π : Path} {x : String} {root : Value} {Q : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hget : Ω.bindings[π.pos]? = some (.named x, root)) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (P : PathElems) (η : Lifetime) (hP : v.StructAlong P) :
    ¬ Ω.InsideFoldedHidingChain ⟨π.pos, Q ++ .loan :: .loan :: P⟩ η := by
  rintro ⟨π_f, e, S, Tau, n, αs, τs, υs, ηs, ζ, φ, hpos, hproj, hrf, -⟩
  obtain ⟨b, r, hb, hr⟩ := EnvRead.iff_bindings.mp hrf
  rw [hpos, hget] at hb
  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  change Q ++ .loan :: .loan :: P = π_f.projs ++ e :: S at hproj
  rcases List.append_eq_append_iff.mp hproj with ⟨a₁, h₁, h₂⟩ | ⟨c₁, h₁, h₂⟩
  · rw [h₁] at hr
    have hr' := (Read.append_iff_cE2 hrK).mp hr
    cases a₁ with
    | nil => cases Read.det hr' (.base rfl rfl)
    | cons d₁ a₂ =>
      simp only [List.cons_append, List.cons.injEq] at h₂
      obtain ⟨rfl, h₂⟩ := h₂
      obtain ⟨m, hm, hmr⟩ := Read.cons_iff.mp hr'
      simp only [Value.childAt, Option.some.injEq] at hm
      subst hm
      cases a₂ with
      | nil => cases Read.det hmr (.base rfl rfl)
      | cons d₂ a₃ =>
        simp only [List.cons_append, List.cons.injEq] at h₂
        obtain ⟨rfl, h₃⟩ := h₂
        obtain ⟨m', hm', hmr'⟩ := Read.cons_iff.mp hmr
        simp only [Value.childAt, Option.some.injEq] at hm'
        subst hm'
        rw [h₃] at hP
        have hs := (Value.StructAlong.split_fw hP hmr').2
        simp [Value.StructAlong] at hs
  · cases c₁ with
    | nil =>
      simp only [List.append_nil] at h₁
      rw [← h₁] at hr
      cases Read.det hr hrK
    | cons c₀ c₂ =>
      rw [h₁] at hvis
      have hv' := Value.visibleAlong_append_read hvis hr
      simp [Value.VisibleAlong] at hv'

/-- **`BC.SrcNFOf` is `Env.SrcNFRest` when no crossed borrow is pinnable** (round m28): the BC node
    of the gap is the image of a value-level mutable borrow `D` of `u₀`
    (`Value.StructAlong.mutBorrow_of_toBC_wdr`); a dead `D` with its full form is a PIN-D
    witness (`Env.ArlCrossPinD`). -/
theorem Env.srcNFRest_of {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {v : Value}
    {R R₁ S₀ : PathElems} {ℓ' : LoanId} {β₀ : Lifetime} {β' : Option Lifetime} {σ_0 σ : BC.Ty}
    {u₀ : Value} (hR : v.StructAlong R) (hRS : R = R₁ ++ .deref :: S₀)
    (hcr : Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀))
    (hnpd : ¬ Env.ArlCrossPinD D Δ Γ Ω v R) {qE : Path}
    (hD : ∀ (T : PathElems) (ℓD : LoanId) (β₀D : Lifetime) (αD : Option Lifetime)
      (σ0D σD : BC.Ty) (uD : Value), Read u₀ T (.mutBorrow ℓD β₀D αD σ0D σD uD) →
      Env.FksAt D Δ Γ Ω ⟨qE.pos, qE.projs ++ .deref :: T⟩ β₀D αD σD uD ∧
      ¬ Ω.VisiblePath ⟨qE.pos, qE.projs ++ .deref :: T⟩ ∧
      Ω.OutsideCurFrame ⟨qE.pos, qE.projs ++ .deref :: T⟩ ∧
      EnvRead Ω ⟨qE.pos, qE.projs ++ .deref :: T⟩ (.mutBorrow ℓD β₀D αD σ0D σD uD))
    (hopf : Env.OuterProtForms D Δ Γ Ω) {Q₀ : PathElems}
    (hq : qE.projs = Q₀ ++ .loan :: .loan :: R₁)
    (hnfh : ∀ (P : PathElems) (η : Lifetime), v.StructAlong P →
      ¬ Ω.InsideFoldedHidingChain ⟨qE.pos, Q₀ ++ .loan :: .loan :: P⟩ η) {Lb : BC.LftCtx → BC.LftSet → BC.Ty → Prop}
    (h : BC.SrcNFOf D Δ.toBC (Env.hctx Γ Ω) Lb u₀.toBC (PathElems.toBCS S₀)) :
    Env.SrcNFRest D Δ Γ Ω Lb u₀ S₀ := by
  obtain ⟨Q₁, Q₂, a₁, p₁, c₁, Γ', Α', hP, hst, hk, hnf, hlf⟩ := h
  have hsp := Value.StructAlong.split_fw (hRS ▸ hR) hcr
  have hu₀ : u₀.StructAlong S₀ := hsp.2
  obtain ⟨S₁, S₂, ℓD, β₀D, αD, σ0D, σD, uD, rfl, hQ, hrD⟩ := hu₀.mutBorrow_of_toBC_wdr hP hst
  have hS₁ : u₀.StructAlong S₁ := (Value.StructAlong.split_fw hu₀ hrD).1
  have hDst := Read.structAt_toBC hrD hS₁
  rw [hQ] at hDst
  have he := hDst.det hst
  refine ⟨S₁, S₂, ℓD, β₀D, αD, σ0D, σD, uD, Γ', Α', rfl, hrD, hk, he ▸ hnf, hlf, ?_⟩
  by_cases hαD : αD = none
  swap
  · exact .inl hαD
  subst hαD
  have hnfull : ¬ HasType D Δ (Env.hctx Γ Ω) ∅ uD σD := by
    intro hfull
    refine hnpd ⟨R₁ ++ .deref :: S₁, .deref :: S₂, ℓD, β₀D, σ0D, σD, uD, ?_, by simp, ?_, hfull⟩
    · rw [hRS]
      simp
    · have h₁ : Read (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) (.deref :: S₁)
          (.mutBorrow ℓD β₀D none σ0D σD uD) :=
        Read.cons_iff.mpr ⟨u₀, by simp [Value.childAt], hrD⟩
      simpa using hcr.append h₁
  refine .inr ⟨hnfull, ?_⟩
  obtain ⟨hfks, hnv, hout, hrd⟩ := hD S₁ ℓD β₀D none σ0D σD uD hrD
  have hi : ¬ Ω.InsideFoldedHidingChain ⟨qE.pos, qE.projs ++ .deref :: S₁⟩ β₀D := by
    have hrv : Read v (R₁ ++ .deref :: S₁) (.mutBorrow ℓD β₀D none σ0D σD uD) := by
      have h₁ : Read (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) (.deref :: S₁)
          (.mutBorrow ℓD β₀D none σ0D σD uD) :=
        Read.cons_iff.mpr ⟨u₀, by simp [Value.childAt], hrD⟩
      exact hcr.append h₁
    have hRv : v.StructAlong ((R₁ ++ .deref :: S₁) ++ .deref :: S₂) := by
      rw [List.append_assoc]
      simpa [hRS] using hR
    have hsv := (Value.StructAlong.split_fw hRv hrv).1
    have he : (⟨qE.pos, qE.projs ++ .deref :: S₁⟩ : Path) =
        ⟨qE.pos, Q₀ ++ .loan :: .loan :: (R₁ ++ .deref :: S₁)⟩ := by
      rw [hq]
      simp
    rw [he]
    exact hnfh _ β₀D hsv
  by_cases hfz : β₀D ∈ Γ.frozen
  · exact .inl hfz
  refine .inr ?_
  by_cases hh : β₀D ∈ Ω.hidden
  · refine ⟨hh, ?_⟩
    by_cases hp : β₀D ∈ Env.prot Γ Ω
    · by_cases hfr : β₀D ∈ Env.frz Γ Ω
      · exact ⟨hp, hfr⟩
      have hnu : β₀D ∉ Γ.frozen ∪ Env.frz Γ Ω := by
        simp only [Finset.mem_union, not_or]
        exact ⟨hfz, hfr⟩
      exact absurd (hopf _ ℓD β₀D σ0D σD uD hrd hi hout hnv (List.mem_toFinset.mpr hh) hp hnu)
        hnfull
    exfalso
    have hsub : Env.FksSubject Γ Ω ⟨qE.pos, qE.projs ++ .deref :: S₁⟩ β₀D :=
      .inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hh, hp⟩)
    exact hnfull ((hfks.1 hnv hsub hi).1 (.inl rfl))
  · exfalso
    have hsub : Env.FksSubject Γ Ω ⟨qE.pos, qE.projs ++ .deref :: S₁⟩ β₀D := by
      refine .inr ⟨hout, ?_⟩
      simp only [Finset.mem_union, List.mem_toFinset, not_or]
      exact ⟨hfz, hh⟩
    exact hnfull ((hfks.1 hnv hsub hi).1 (.inl rfl))

/-- **The WRAP of a mutable borrow crossed by a current-frame violator's path below a visible
    activated reserved loan** (round m215B, the walk half of the former open item #14): `Y` sits at the
    strict structural prefix `R_E` of `M`'s path `R` in the given-back value `v`; given the
    re-check of `u` after `Y` is replaced by `⊥(some Y) (toBC Y)` and `Y`'s BC forgettability, the
    wrap is an `Env.ExitWrapStep` (`Env.ExitWrapStep.of_arlWrapM_arlShapes`; its crossing clauses
    are outer-only) and the walk's WRAP outcome with `Ω₁ = Ω`. The fresh kill-steps: a borrow below
    the new `⊥` other than `Y` by the position transport (`Env.FksAt.insertBot_arlShapes`); `Y`
    itself and the borrows crossed above it are current-frame borrows crossed strictly above `M`,
    so their hidden initial lifetimes are protected (dead view: `Env.arlCrossed_deadView_prot_exitLive`;
    live or protected view: `Env.prot_of_liveLe`, `Env.prot_of_protLe`; otherwise a violator
    above `M`, `Env.WalkViolator.arlCrossed_notTop_exitLive`): no clause applies to them. -/
theorem Env.exitLiveWalk_arlWrapTop_m215B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hcur : ¬ Ω.OutsideCurFrame π)
    {R_E S_E : PathElems} (hRE : R = R_E ++ S_E) (hSE : S_E ≠ [])
    {ℓE : LoanId} {β₀E : Lifetime} {βE : Option Lifetime} {σ0E σE : BC.Ty} {uE : Value}
    (hrE : Read v R_E (.mutBorrow ℓE β₀E βE σ0E σE uE)) {v' : Value}
    (hwv : Write v R_E (.bot (some (.mutBorrow ℓE β₀E βE σ0E σE uE))
      (Value.mutBorrow ℓE β₀E βE σ0E σE uE).toBC) v')
    {Α₁ : BC.LftSet} {ins₁ : Bool}
    (hfM : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α₁ ins₁ (.mutBorrow βE σE uE.toBC))
    (hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (Value.fakeMutLoan γ v').toBC (.mutLoan β τ_f)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hQs : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
  have hRE' : v.StructAlong R_E := (Value.StructAlong.split_fw (hRE ▸ hR) hrE).1
  have hcurlt : ¬ Ω.curFrame.bindings.length ≤ π.pos := hcur
  obtain ⟨-, -, -, -, -, -, hwM⟩ := Env.arlWrapM_recheckInputs hwfL hget hQs hrK hRE' hrE hwv
  obtain ⟨out, hwAll, hstep, -, -⟩ := Env.ExitWrapStep.of_arlWrapM_arlShapes hwfL hhw hget hQs
    hrK hRE' hrE hwv hfM (by simp only [Value.toBC]; exact .reflOld rfl)
    (by simpa only [Value.toBC] using hwM) hre (fun h => absurd h hcurlt)
    (.of_cf (fun h => absurd h hcurlt) (hv.crossNonSubjCur_m233A (S₁ := S_E) (by rw [hπ, hRE]; simp)))
  obtain ⟨-, -, -, -, -, hhid, hanc, -⟩ := hstep.facts hv.inv.toCore hv.pre
  have hK : Env.hctx Γ (Ω.update π.pos out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hhid]) fun q => by rw [hanc]
  have hPr : Env.prot Γ (Ω.update π.pos out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [hanc]
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hrootE : Read root (Q ++ .loan :: .loan :: R_E) (.mutBorrow ℓE β₀E βE σ0E σE uE) :=
    Read.append hrK (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨v, rfl, hrE⟩⟩)
  have hwE : EnvWrite Ω ⟨π.pos, Q ++ .loan :: .loan :: R_E⟩
      (.bot (some (.mutBorrow ℓE β₀E βE σ0E σE uE)) (Value.mutBorrow ℓE β₀E βE σ0E σE uE).toBC)
      (Ω.update π.pos out) := .base hl hwAll rfl
  have hnvE : ¬ Ω.VisiblePath ⟨π.pos, Q ++ .loan :: .loan :: R_E⟩ := by
    rintro ⟨x', r', hg', hva⟩
    change Ω.bindings[π.pos]? = some (.named x', r') at hg'
    rw [hget] at hg'
    cases hg'
    change root.VisibleAlong (Q ++ .loan :: .loan :: R_E) at hva
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hva hrK)
    simp [Value.visibleChildAt] at hd
  /- a current-frame borrow crossed strictly above `M` has a protected hidden initial lifetime -/
  have hns : ∀ R₁ S₁, R = R₁ ++ S₁ → S₁ ≠ [] → ∀ ℓ' β₀ β' σ_0 σ u,
      Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u) → β₀ ∈ Ω.hidden → β₀ ∈ Env.prot Γ Ω := by
    intro R₁ S₁ hRS hS ℓ' β₀ β' σ_0 σ u hcr hβ₀h
    by_contra hβ₀p
    cases β' with
    | none => exact hβ₀p (Env.arlCrossed_deadView_prot_exitLive hv hπ hvis hrK hR hRS hcr hcur hβ₀h)
    | some b =>
        have hold : EnvRead Ω ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩
            (.mutBorrow ℓ' β₀ (some b) σ_0 σ u) :=
          .base hl (Read.append hrK (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨v, rfl, hcr⟩⟩))
        have hleb := hwfL.toWellFormed.view_le_init hold
        by_cases hbl : b ∈ Γ.live
        · exact hβ₀p (Env.prot_of_liveLe hhw hbl hβ₀h hleb)
        by_cases hbp : b ∈ Env.prot Γ Ω
        · exact hβ₀p (Env.prot_of_protLe hhw hbp hβ₀h hleb)
        exact Env.WalkViolator.arlCrossed_notTop_exitLive hv hπ hvis hrK hR hRS hS hcr hβ₀h hβ₀p
          hbl hbp
  /- the clauses are vacuous at a current-frame borrow whose hidden initial lifetime is protected -/
  have hvac : ∀ (q : Path) (β₀ : Lifetime) (β' : Option Lifetime) (σ : BC.Ty) (u : Value),
      q.pos = π.pos → (β₀ ∈ Ω.hidden → β₀ ∈ Env.prot Γ Ω) →
      Env.FksAt D Δ Γ (Ω.update π.pos out) q β₀ β' σ u := by
    intro q β₀ β' σ u hqpos hprot
    have hcurq : ¬ (Ω.update π.pos out).OutsideCurFrame q := by
      unfold Env.OutsideCurFrame at hcur ⊢
      rw [Env.curFrame_bindings_length_update, hqpos]
      exact hcur
    refine ⟨fun _ hsub' _ => ?_, fun _ _ _ hout => absurd hout hcurq⟩
    exfalso
    rcases hsub' with hhu | ⟨hout, -⟩
    · rw [hhid, hPr] at hhu
      obtain ⟨hβ₀h, hβ₀p⟩ := Finset.mem_sdiff.mp hhu
      exact hβ₀p (hprot (List.mem_toFinset.mp hβ₀h))
    · exact hcurq hout
  refine ⟨Ω, .refl, fun _ h => h, .inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep,
    fun q ℓ' β₀ β' σ_0 σ u hr hnk => ?_⟩))⟩
  rcases EnvWrite.mutBorrow_notKept_cases hwE hl (Q := Q) (e₀ := .loan) (P := .loan :: R_E) rfl
      hrK (Value.actStored_contentContainer (u := .activatedResLoan a τ_p₁ τ_c₁ β τ_f
        (.fakeMutLoan γ v)) rfl (.fakeMutLoan γ v)).1 hr hnk with
    ⟨S', rfl, hn'⟩ | ⟨hqpos, ⟨u₀, hold⟩, S', S'', hSne, hproj, hq'⟩
  · cases S' with
    | nil => cases Read.det hn' (.base rfl rfl)
    | cons e T =>
        obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hn'
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            cases T with
            | nil =>
                /- `Y` itself, now below the `⊥` -/
                have he := Read.det hcT (.base rfl rfl)
                simp only [Value.mutBorrow.injEq] at he
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
                exact hvac _ _ _ _ _ rfl (hns R_E S_E hRE hSE _ _ _ _ _ _ hrE)
            | cons e' T' =>
                exact Env.FksAt.insertBot_arlShapes
                  (show EnvRead Ω ⟨π.pos, Q ++ .loan :: .loan :: R_E⟩ _ from .base hl hrootE)
                  hwE hK hhid hanc hnvE
                  (fun _ _ _ _ _ _ _ hx => Env.FksAt.of_fks2_arlShapes hv.inv.frozenKillSteps2 hx)
                  hr
        | var | loan | cycle | deref | field _ | ifThenElse => simp [Value.childAt] at hc
  · /- strictly above `Y` in the binding: a borrow crossed by `M`'s path -/
    have hrq : Read root q.projs (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) := by
      cases hold with
      | base hl' hr' =>
          rw [hqpos, hl] at hl'
          cases hl'
          exact hr'
    rw [hq'] at hproj hrq
    change Q ++ .loan :: .loan :: R_E = (Q ++ .loan :: S'') ++ S' at hproj
    rw [List.append_assoc, List.cons_append] at hproj
    have hSR := List.append_cancel_left hproj
    simp only [List.cons.injEq] at hSR
    obtain ⟨-, hSR⟩ := hSR
    cases S'' with
    | nil =>
        exfalso
        obtain ⟨y, hy, hyr⟩ := hrq.split
        cases Read.det hy hrK
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hyr
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        cases Read.det hcr (.base rfl rfl)
    | cons e₁ R₁ =>
        simp only [List.cons_append, List.cons.injEq] at hSR
        obtain ⟨rfl, hR₁⟩ := hSR
        obtain ⟨y, hy, hyr⟩ := hrq.split
        cases Read.det hy hrK
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hyr
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        obtain ⟨c', hc', hcr'⟩ := Read.cons_iff.mp hcr
        simp only [Value.childAt, Option.some.injEq] at hc'
        subst hc'
        refine hvac _ _ _ _ _ hqpos (hns R₁ (S' ++ S_E) ?_ ?_ _ _ _ _ _ _ hcr')
        · rw [hRE, hR₁, List.append_assoc]
        · simp [hSne]

/-- **The terminal WRAP of `M` itself in the current frame, with mutable borrows crossed above it**
    (round m217B; the twin of `Env.exitLiveWalk_arlWrapOutcome_x` with its crossing obligation
    discharged in the current frame): `M` written as `⊥(some M) τ_b` by an `Env.ExitWrapStep`,
    with `M`'s killed form; the third outcome with `Ω₁ = Ω`. The fresh kill-steps: `M` by its
    killed form, the borrows below it by the position transport (`Env.FksAt.insertBot_arlShapes`),
    and the borrows crossed above it are current-frame borrows crossed strictly above `M`, whose
    hidden initial lifetimes are protected (as in `Env.exitLiveWalk_arlWrapTop_m215B`): no clause
    applies to them. -/
theorem Env.exitLiveWalk_arlWrapMCur_m217B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hcur : ¬ Ω.OutsideCurFrame π) {τ_b : BC.Ty} {out : Value}
    (hwAll : Write root (Q ++ .loan :: .loan :: R)
      (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)) τ_b) out)
    (hstep : Env.ExitWrapStep D Δ Γ Ω (Ω.update π.pos out))
    (hkill : HasType D Δ ((Env.hctx Γ Ω).killOpt (some α)) ∅ w τ_p)
    (hleα : BC.LftLe (Env.hctx Γ Ω) (some α) (some α₀)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  obtain ⟨-, -, -, -, -, hhid, hanc, -⟩ := hstep.facts hv.inv.toCore hv.pre
  have hK : Env.hctx Γ (Ω.update π.pos out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hhid]) fun q => by rw [hanc]
  have hPr : Env.prot Γ (Ω.update π.pos out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [hanc]
  rw [← hπ] at hwAll
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hwE : EnvWrite Ω π (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)) τ_b)
      (Ω.update π.pos out) := .base hl hwAll rfl
  have hget₁ : (Ω.update π.pos out).bindings[π.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π.pos out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hl₁ : (Ω.update π.pos out).lookup π.pos = some out := by simp [Env.lookup, hget₁]
  have hrb : EnvRead (Ω.update π.pos out) π
      (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)) τ_b) := .base hl₁ (Write.readback hwAll)
  refine ⟨Ω, .refl, fun _ h => h, .inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep,
    fun q ℓ' β₀ β' σ_0 σ u hr hnk => ?_⟩))⟩
  rcases EnvWrite.mutBorrow_notKept_cases hwE hl (Q := Q) (e₀ := .loan) (P := .loan :: R) hπ hrK
      (Value.actStored_contentContainer (u := .activatedResLoan a τ_p₁ τ_c₁ β τ_f
        (.fakeMutLoan γ v)) rfl (.fakeMutLoan γ v)).1 hr hnk with
    ⟨S, rfl, hn⟩ | ⟨hqpos, ⟨u₀, hold⟩, S, S', hSne, hproj, hq'⟩
  · cases S with
    | nil => cases Read.det hn (.base rfl rfl)
    | cons e S =>
        obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hn
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            cases S with
            | nil =>
                /- `M` itself, by its killed form -/
                have he := Read.det hcS (.base rfl rfl)
                simp only [Value.mutBorrow.injEq] at he
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
                refine ⟨fun _ _ _ => ⟨fun hlp => ?_, fun _ => ?_⟩, fun a' ha _ _ _ _ => ?_⟩
                · exfalso
                  rcases hlp with h | hi | hi | ⟨-, hr' | hr'⟩
                  · cases h
                  · exact Env.not_insideFoldedNotHiding_of_bot_mem (by simp) hi
                  · exact Env.not_insideFoldedNotHidingHeld_zero hi
                  · exact Env.not_revealablePath_below_bot hrb .bot [] hr'
                  · exact Env.not_revealablePathHeld_zero hr'
                · rw [hK]
                  exact HasType.kill_le hkill hleα
                · cases ha
                  rw [hK]
                  exact hkill
            | cons e' T =>
                have hnvπ : ¬ Ω.VisiblePath π := fun ⟨x', v', hv', hvis'⟩ => hv.not_visible (by
                  rw [hget] at hv'
                  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
                  exact hvis')
                exact Env.FksAt.insertBot_arlShapes (.base hl hv.read) hwE hK hhid hanc hnvπ
                  (fun _ _ _ _ _ _ _ hx => Env.FksAt.of_fks2_arlShapes hv.inv.frozenKillSteps2 hx)
                  hr
        | var | loan | cycle | deref | field _ | ifThenElse => simp [Value.childAt] at hc
  · /- strictly above `M` in the binding: a current-frame borrow crossed by `M`'s path -/
    have hrq : Read root q.projs (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) := by
      cases hold with
      | base hl' hr' =>
          rw [hqpos, hl] at hl'
          cases hl'
          exact hr'
    rw [hq'] at hproj hrq
    rw [hπ, List.append_assoc, List.cons_append] at hproj
    have hSR := List.append_cancel_left hproj
    simp only [List.cons.injEq] at hSR
    obtain ⟨-, hSR⟩ := hSR
    cases S' with
    | nil =>
        exfalso
        obtain ⟨y, hy, hyr⟩ := hrq.split
        cases Read.det hy hrK
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hyr
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        cases Read.det hcr (.base rfl rfl)
    | cons e₁ R₁ =>
        simp only [List.cons_append, List.cons.injEq] at hSR
        obtain ⟨rfl, hR₁⟩ := hSR
        obtain ⟨y, hy, hyr⟩ := hrq.split
        cases Read.det hy hrK
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hyr
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        obtain ⟨c', hc', hcr'⟩ := Read.cons_iff.mp hcr
        simp only [Value.childAt, Option.some.injEq] at hc'
        subst hc'
        have hcurq : ¬ (Ω.update π.pos out).OutsideCurFrame q := by
          unfold Env.OutsideCurFrame at hcur ⊢
          rw [Env.curFrame_bindings_length_update, hqpos]
          exact hcur
        refine ⟨fun _ hsub' _ => ?_, fun _ _ _ hout => absurd hout hcurq⟩
        exfalso
        rcases hsub' with hhu | ⟨hout, -⟩
        · rw [hhid, hPr] at hhu
          obtain ⟨hβ₀h, hβ₀p⟩ := Finset.mem_sdiff.mp hhu
          have hβ₀h' : β₀ ∈ Ω.hidden := List.mem_toFinset.mp hβ₀h
          cases β' with
          | none =>
              exact hβ₀p (Env.arlCrossed_deadView_prot_exitLive hv hπ hvis hrK hR hR₁ hcr' hcur
                hβ₀h')
          | some b =>
              have hold' : EnvRead Ω ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩
                  (.mutBorrow ℓ' β₀ (some b) σ_0 σ u₀) :=
                .base hl (Read.append hrK (Read.cons_iff.mpr ⟨_, rfl,
                  Read.cons_iff.mpr ⟨v, rfl, hcr'⟩⟩))
              have hleb := hwfL.toWellFormed.view_le_init hold'
              by_cases hbl : b ∈ Γ.live
              · exact hβ₀p (Env.prot_of_liveLe hhw hbl hβ₀h' hleb)
              by_cases hbp : b ∈ Env.prot Γ Ω
              · exact hβ₀p (Env.prot_of_protLe hhw hbp hβ₀h' hleb)
              exact Env.WalkViolator.arlCrossed_notTop_exitLive hv hπ hvis hrK hR hR₁ hSne hcr'
                hβ₀h' hβ₀p hbl hbp
        · exact hcurq hout

/-- **ARL-NS-CROSS-WRAP, ADT slice** (round m217B; formerly the residue
    `Env.exitLiveWalk_crossWrapAdtRes_TODO`, what was left of the former open item #14 after round
    m215B). A current-frame violator `M` at the structural path `R` of the given-back value `v`
    of a visible activated reserved loan; the re-check of `v` against the future type `τ_f` is a
    congruence (`hle`, `hsub`) with no Dead-Right-only crossing above `P₁` (`hndrP`); `τ_f`
    records an ADT type at the prefix `P₁` of `M`'s image path where `v` holds a constructor
    (Subtype-Cons-Adt), `M` sits at `P₂'` in its field `k`, and every instantiated field type has
    a `⊥` at a prefix of `P₂'` (`hF`). Mutable borrows may be crossed anywhere along `R`.
    `BC.SubtypeTF.adtWrap_m217B` reads the actual variant off the constructor and picks the node
    `Z` to wrap inside the field: the first crossing in the field related to the field type only
    by Subtype-MutableBorrow-Dead-Right (`⊥ Z` is again below the dead borrow type by that rule),
    otherwise the topmost mutable borrow at or below the field type's `⊥`. `Z` strictly above `M`
    is wrapped by `Env.exitLiveWalk_arlWrapTop_m215B`; `Z = M` by
    `Env.exitLiveWalk_arlWrapMCur_m217B` (in the current frame the WRAP owes no crossing fact). -/
theorem Env.exitLiveWalk_crossWrapAdt_m217B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hcur : ¬ Ω.OutsideCurFrame π)
    (hrM : Read v R (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
    {P₁ P₂' : BC.PathElems} {k : Nat} {T' : String} {αs : List (Option BC.LftVar)}
    {τs' : List BC.Ty}
    (hP : PathElems.toBCS R = P₁ ++ .field k :: P₂')
    (hτ₁ : BC.Ty.StructAt τ_f P₁ (.adt T' αs τs'))
    (hF : ∀ (T_d : BC.TypeDecl) (αs' : List (Option Lifetime)) (n : Nat) (F : BC.Ty),
      D.HasTypeDecl T' T_d → αs = αs'.map BC.LftVar.ofOpt →
      (T_d.fieldTypes n αs' τs')[k]? = some F →
      ∃ P₃ P₄ A, P₂' = P₃ ++ P₄ ∧ BC.Ty.StructAt F P₃ (.bot A))
    (hle : BC.LftLe (Env.hctx Γ Ω) γ β)
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      v.toBC τ_f)
    (hndrP : ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f P₁) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hQs : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
  have hcurlt : ¬ Ω.curFrame.bindings.length ≤ π.pos := hcur
  obtain ⟨vM, hwvM⟩ := read_write_exists hrM
    (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
      (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC)
  obtain ⟨-, -, hwfv, hτfwf, hσR, hrepM, hwM⟩ :=
    Env.arlWrapM_recheckInputs hwfL hget hQs hrK hR hrM hwvM
  simp only [Value.toBC] at hrepM hwM
  rw [hP] at hσR hrepM
  obtain ⟨Q_Z, b, p, c, hQZ, hσZ, hwrap⟩ :=
    BC.SubtypeTF.adtWrap_m217B hD hwfv hτfwf hσR hτ₁ hF hsub hndrP
  rcases hQZ with rfl | ⟨S', hS'⟩
  · /- `M` itself -/
    cases hσZ.det hσR
    obtain ⟨hnew, Α₁, ins₁, hfM⟩ := hwrap _ hrepM
    obtain ⟨out, hwAll, hstep, hkill, hleα⟩ := Env.ExitWrapStep.of_arlWrapM_arlShapes hwfL hhw
      hget hQs hrK hR hrM hwvM hfM (by simp only [Value.toBC]; exact .reflOld rfl)
      (by simpa only [Value.toBC] using hwM)
      (by simp only [Value.toBC]; exact (BC.SubtypeTF.mutLoan rfl rfl hle hnew).toSubtype)
      (fun h => absurd h hcurlt)
      (.of_cf (fun h => absurd h hcurlt) (hv.crossNonSubjCur_m233A (S₁ := []) (by rw [hπ]; simp)))
    exact Env.exitLiveWalk_arlWrapMCur_m217B hv hπ hvis hrK hR hcur hwAll hstep hkill hleα
  · /- a mutable borrow `Z` crossed strictly above `M` -/
    obtain ⟨R_E, S_E, ℓE, β₀E, βE, σ0E, σE, uE, hRE, hSE, hrE, hPE⟩ :=
      Env.arl_crossAt_m217B hR hrM (Q₂ := S') (by rw [hP, hS']; simp) hσZ
    have hRE' : v.StructAlong R_E := (Value.StructAlong.split_fw (hRE ▸ hR) hrE).1
    obtain ⟨v', hwv⟩ := read_write_exists hrE
      (.bot (some (.mutBorrow ℓE β₀E βE σ0E σE uE)) (Value.mutBorrow ℓE β₀E βE σ0E σE uE).toBC)
    obtain ⟨-, -, -, -, hσE, hrep, -⟩ :=
      Env.arlWrapM_recheckInputs hwfL hget hQs hrK hRE' hrE hwv
    simp only [Value.toBC] at hrep
    rw [hPE] at hσE hrep
    cases hσZ.det hσE
    obtain ⟨hnew, Α₁, ins₁, hfM⟩ := hwrap _ hrep
    exact Env.exitLiveWalk_arlWrapTop_m215B hv hπ hvis hrK hR hcur hRE hSE hrE hwv hfM
      (by simp only [Value.toBC]; exact (BC.SubtypeTF.mutLoan rfl rfl hle hnew).toSubtype)

/-- **ARL-NS-CROSS-WRAP outside the congruence WRAP** (narrowed, round 11) of the non-structural
    image (`Env.exitLiveWalk_arlNonStruct`, `reports/bc3-w3-i3i5.md` §I5.2): a mechanized WRAP shape
    (`Env.ArlNonStructWrapShape`) with `M`'s path `R` in the given-back value `v` crossing a mutable
    borrow. `Env.exitLiveWalk_arlNonStruct_crossWrap` proves the congruence WRAP
    (`Env.ArlCongrWrapShape`, crate VE: `⊥` above `M`, below every crossed borrow, and a
    congruence re-check available).
    **Round m215B: proved (the former open item #14); round m217B: the ADT slice proved too.**
    A re-check of `u` admitting RightForget at a live `β` is WRAP-V-TOP
    (`Env.ExitWrapVStep.of_top`); otherwise it is a congruence (`Env.arlTop_congr`; `τ_f` is a
    `⊥` or a structural head under the shape), so outside the congruence WRAP shape `R` crosses
    a mutable borrow below the `⊥` (slice (n1) below) or inside the constructor's field. At a
    `⊥` of `τ_f`, the topmost such borrow `Y` (`Env.arl_topmostCross`) is wrapped as
    `⊥(some Y) (toBC Y)` (`Env.exitLiveWalk_arlWrapTop_m215B`: in the current frame the WRAP
    needs no crossing fact, and every borrow crossed above `M` has a protected hidden initial
    lifetime), the re-check rebuilt by `BC.SubtypeTF.botAt_replaceBot_m215B`. In the ADT image,
    `Env.exitLiveWalk_crossWrapAdt_m217B` (round m217B, formerly the residue
    `Env.exitLiveWalk_crossWrapAdtRes_TODO`) wraps a borrow of the field at the actual variant:
    the first crossing related to the field type only by Dead-Right, else the topmost borrow at
    or below the field type's `⊥` (possibly `M` itself). The hypotheses `hnpd`, `hn` and
    `hcross` of the former statement are dropped (not needed). History of the former residue:

    Residue **ARL-NS-CROSS-WRAP** (before round m215B). Verdicts:
    * (1) outside `Env.ArlCongrWrapShape` (round 41: the outer F-H slice is closed — PIN-E,
      `Env.exitLiveWalk_arlCross_pinE`, F-H is no longer a conjunct of the shape). The slices of
      (1): (n1) a crossed borrow strictly below the `⊥`:
      **TRUE-argued** (WRAP the topmost borrow under the `⊥`; needs the retarget of
      `Env.WalkOutcome` to its disjuncts 2–4, §I5.0); the `⊥` in a constructor's field type with a
      crossing: mechanized (round 12) for the congruence outcome when every crossing is above the
      constructor (`Env.ArlCongrWrapShape`'s second disjunct); a crossing inside the field below
      its `⊥` (the field-level analogue of (n1)): TRUE-argued as (n1); a crossing inside the field
      above its `⊥` (the field-level analogue of the mechanized first disjunct): TRUE-argued (the
      first disjunct's `structPath_inv` argument inside the field), not mechanized —
      `BC.SubtypeTF.adtField_replaceBot_arlShapes` asks no crossing along the whole field path; the
      **RightForget-only** configuration (no congruence re-check of `u` exists, only
      `kill(Γ^Ω, β) ⊢ toBC v ≤ τ_f`): **UNKNOWN, leaning vacuous** — the WRAPped `v'` has neither
      congruence (same non-`M` parts) nor RightForget (`⊥(toBC M) ≤ σ_i|_S` at the crossed `M_i`,
      not derivable); no BC-reachable state found (`reports/bc3-w3-r11.md` §1);
    * (2) the fresh kill-steps of a crossed borrow `M_i` above `M` after the congruence WRAP, when
      `M_i` is in an **outer frame** (round 28: every current-frame crossed borrow is proved by
      the caller — dead, live and protected views are non-subjects, the dead view since round 12,
      `Env.arlCrossed_deadView_prot_exitLive`; a view neither live nor protected is hidden, C10
      `Env.WellFormedAndLive.viewLiveOrHidden_exitLive`, so `M_i` would be a violator above `M`,
      excluded by the topmost choice `Env.WalkViolator.top`,
      `Env.WalkViolator.arlCrossed_notTop_exitLive`): the same verdict as ARL-NORM-CROSS (B),
      outer frame UNKNOWN (caller-era persistence / arrivals, `reports/bc3-inv-arl.md` §5).
      Round 14: (2) assumes the crossed borrow **lacks its full form** at the target (with it,
      `Env.FksAt.of_full_crw` closes it in the caller). Left (round 28): the outer frame only.
      Round m10 (`reports/bc3-w4-m10.md`, the slice G-out of the census): the caller proves the
      outer crossed borrows with a hidden initial lifetime (protected,
      `Env.WalkViolator.arlCrossed_hiddenInit_prot_exitLive`, `Env.FksAt.of_hiddenProt`) and those
      with a frozen unhidden initial lifetime and a frozen view (`Env.FksAt.of_frozenUnhidden`).
      (2) is left for an **unhidden** `β₀` with `β₀` or the view not frozen: an outer-frame
      subject whose lifetime was not frozen at the call (an arrival, or a callee-hidden view).
      Verdict UNKNOWN (G-out, arrival door).
      Round m12 (`reports/bc3-w4-m12.md` §1, the G-out′ inversion): the caller also proves every
      such borrow whose typings all survive the `⊥` (`Env.arlCrossed_retype_exitLive` with
      `Env.wrapCross_retype_or_gap`); (2) is left only under `Env.CrossKeepGap`: a mutable borrow
      crossed strictly between `E` and `M`, a non-structural non-`⊥` node of `E`'s promise at or
      above `M`'s position, or a promise node `&b mut` at `M` with `b` hidden, unprotected and
      `b ≤ view(M)`.
      Round m13 (`reports/bc3-w4-m13.md`): `BC.SubtypeTF.wrapMB_keep` no longer needs "no
      crossing between `E` and `M`"; `Env.CrossKeepGap` is now: a mutable borrow crossed where
      `σ` has a mutable borrow too, a `⊥` of `σ` above a crossing, a non-structural non-`⊥` node
      of `σ`, or the hidden-unprotected `&b mut` row. The last row additionally carries
      `Env.ArlPromiseOpen` (`Env.arlPromise_open`: `τ_f` is hidden-free by `hidden_wf`, so the
      promise tie `A_f ≤ σ` of the activated reserved loan cannot reach a hidden `b` congruently).
      Round m14 (`reports/bc3-w4-m14.md` §1): the tie exists — the congruence re-check under the
      shape gives `τ_f`'s image `&b' mut (A_f | C_f)` at the crossed borrow with `A_f ≤ σ` in `Γ^Ω`
      (`Env.crossWrap_tie`; a non-structural node of `τ_f` above it or a Dead-Right crossing is
      excluded by the shape and `hndr`), and an empty region of `A_f` at `b`'s position is
      excluded (`BC.LftLe.not_le_none`). Second m14 session: a non-structural node of `A_f`
      above `b`'s position (a dead loan, a subsumed shared loan, a reserved or symbolic node, a
      folded ADT unfolded by Subtype-Adt-Struct) is excluded too — `BC.SubtypeTF.mbTarget_src`
      bounds `b` by a lifetime `A_f` mentions through every left rule. So the tie leaves only a
      mutable borrow of `σ` strictly above `b`'s position (`Env.ArlTieOpen`); with one there,
      the content crosses a mutable borrow at or above it too
      (`BC.SubtypeTF.crossRow_of_targetMB_ck`, inside `Env.wrapCross_retype_or_gap`), which is
      the gap's first row. **The hidden-region row is closed**: (2) is now left only under
      `Env.CrossKeepCore` — a mutable borrow crossed between `E` and `M` where `σ` has one too,
      a `⊥` of `σ` above `M` with a crossing between them, or a non-structural non-`⊥` node of
      `σ` at or above `M`'s position.
      Round m15 (`reports/bc3-w4-m15.md`): **`Env.CrossKeepCore` is gone.** The keep is now the
      derivation-induction keep `BC.KeepCkr.keep` (`Env.wrapCross_retype_or_rec`): it passes
      every crossing (Dead-Right through the crossed borrow's forgettability, `kill(a) ⊢ c ≤ p`
      kept at the shorter path), the right rules and Subtype-Cons-Adt. (2) is left only under
      `Env.CrossRecGap` with `Env.CrossLbW`: a mutable-borrow type `&b mut` with `b` hidden,
      unprotected and `b ≤ view(M)` (in `Γ^Ω`) at a covariant position (`BC.Ty.GAtCkr`: structural
      steps, loans' inner types, reserved types' borrow/loan, instantiated ADT fields) of `σ`, or
      of the promise of a mutable borrow of the content crossed between `E` and `M`. At a
      structural position of `σ` the promise tie (`Env.crossWrap_tie`) leaves only such a `b`
      below a mutable borrow of `σ` dead in `Γ^Ω` (`Env.ArlTieOpen`). Verdict of (2): UNKNOWN —
      the dead-borrow-above configuration and the non-structural / crossed-promise positions need
      the tie through those positions (`BC.SubtypeTF.mbTarget_src` generalized to `GAtCkr`, and
      the crossed borrow's own tie); no counterexample is known.
      Round m16 (`reports/bc3-w4-m16.md`): the promise tie is applied through covariant
      positions (`BC.SubtypeTF.mbTarget_gsrc`, `Env.tgtFail_tie_rest`) for `E` itself and for every
      crossed borrow of the content (`Env.srcFail_tie_rest`, `Env.crossWrap_tie` at the crossed
      borrow). (2) is left only under `Env.CrossTgtRest` (in `σ`) or `Env.CrossSrcRest` (in a
      crossed borrow's promise): the bad `b` is dead in a kill descendant of `Γ^Ω` reached
      through Subtype-MutableLoan-RightForget, or sits below a mutable borrow dead in such a
      context, or below a folded ADT's field step (`BC.SubtypeTF.MbGRest`). Crate DA (BC
      kernel-checked) reaches a dead borrow above `b` in `σ`, but there `b` also heads the crossed
      borrow's promise, which the crossed borrow's tie refutes. Verdict: UNKNOWN.
      Round m26: gap narrowed by the keep's Dead-Right switch (`Env.LivePm`; new disjunct
      `BC.SrcNFOf`, FALSE at crate O3S, `reports/bc3-w4-m26.md`). Round m24a
      (`reports/bc3-w4-m24a.md`): every crossed-borrow obligation also assumes the borrow
      is **outside the good-header gate** (`¬ Env.DrCrossGated_wdr`): inside it the caller retypes
      the borrow (`Env.retype_or_gated_m24a`, w3's `Value.DrCrossGood_m19w3.hasType`).
    * Round m10 (W-DR): a crossing related to `τ_f` only by Subtype-MutableBorrow-Dead-Right under
      the congruence re-check (`Env.ArlTopOK τ_f`) is WRAP-DR'd by the caller
      (`Env.exitLiveWalk_arlNonStruct`, `Env.ExitWrapDRStepAct.of_arlCrossing`); `hndr` excludes
      it from both obligations.
    Round m137A: checked — (1) owes a walk outcome, (2) the crossed borrows' fresh kill-steps
    (the walk's `Env.FksFresh`); neither fed a removed step clause; unchanged.
    **Round m146D (round R1 of `reports/bc3-wI-m143.md`): restated to the current frame.** The
    residue now owes only (1), and only for a violator of the current frame (`hcur`): an
    outer-frame violator of walk branch (b) is excluded by OSV
    (`Env.WalkViolator.not_outer_arlStruct_m146D`, the row `outerStruct_m146D` (deleted in round m151D: OSV now comes from the stored conjunct `outer_anchor`)),
    and (2), whose borrow is outer by its premise, is the theorem
    `Env.exitLiveWalk_arlNonStruct_crossWrapFks_m146D` **under the unproved fact OSV**. Verdict of
    the remaining (1): the current-frame slices above — (n1) and its field analogues TRUE-argued,
    the RightForget-only configuration UNKNOWN (leaning vacuous); unchanged by this round. -/
theorem Env.exitLiveWalk_arlNonStruct_crossWrapRes {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) {P₁ P₂ : BC.PathElems} {τ₁ : BC.Ty}
    (hP : PathElems.toBCS R = P₁ ++ P₂) (hτ₁ : BC.Ty.StructAt τ_f P₁ τ₁)
    (hshape : Env.ArlNonStructWrapShape D τ₁ P₁ P₂)
    (hndr : ¬ (Env.ArlTopOK τ_f ∧ ∃ R₁ R₂, R = R₁ ++ R₂ ∧ v.StructAlong R₁ ∧
      BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f (PathElems.toBCS R₁)))
    (hcur : ¬ Ω.OutsideCurFrame π) :
    ¬ Env.ArlCongrWrapShape D Δ Γ Ω root Q γ β τ_f v P₁ P₂ τ₁ →
      Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  intro hnc
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  /- the re-check of `u` admits RightForget at a live `β`: WRAP-V-TOP (as in
     `Env.exitLiveWalk_arlNonStruct`) -/
  by_cases htop : Env.ArlTopRFLive D Δ Γ Ω root Q β τ_f γ v
  · obtain ⟨hβ, hsv, hγd, hfv⟩ := htop
    obtain ⟨out, hstep⟩ := Env.ExitWrapVStep.of_top hwfL hhw hget hvis hrK hR hrM hsv hγd hfv hβ
    exact ⟨Ω, .refl, fun _ h => h,
      .inr (.inr (.inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep⟩))))⟩
  /- otherwise the re-check is a congruence (`τ_f` is a `⊥` or a structural head) -/
  have hτ : Env.ArlTopOK τ_f := by
    rcases hshape with ⟨A, rfl⟩ | ⟨hP₁, -⟩
    · cases P₁ with
      | nil =>
          cases hτ₁
          exact .inl ⟨A, rfl⟩
      | cons e P₁' => exact .inr (.inl (BC.Ty.StructAt.structHead_cons_arlShapes hτ₁))
    · obtain ⟨e, P₁', rfl⟩ := List.exists_cons_of_ne_nil hP₁
      exact .inr (.inl (BC.Ty.StructAt.structHead_cons_arlShapes hτ₁))
  obtain ⟨hle, hsv⟩ := Env.arlTop_congr hwfL hget hvis hrK hR hrM hτ htop
  have hDR : ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f (PathElems.toBCS R) :=
    fun h => hndr ⟨hτ, R, [], by simp, hR, h⟩
  have hndrP : ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f P₁ := fun h =>
    hDR (by rw [hP]; exact BC.SubtypeTF.DeadRightAlong.append_wdr h P₂)
  have hQs : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
  rcases hshape with ⟨A, rfl⟩ | ⟨hP₁, T', αs, τs', k, P₂', rfl, rfl, hF⟩
  · /- `τ_f` has a `⊥` at `P₁` and, outside the congruence WRAP shape, `R` crosses a mutable
       borrow below it: the topmost one is wrapped -/
    have hb : ∃ (Q₁ Q₂ : BC.PathElems) (b : Option BC.LftVar) (p c : BC.Ty),
        P₂ = Q₁ ++ .deref :: Q₂ ∧ BC.Ty.StructAt v.toBC (P₁ ++ Q₁) (.mutBorrow b p c) := by
      by_contra hno
      exact hnc ⟨.inl ⟨⟨A, rfl⟩, fun Q₁ Q₂ b p c hP₂ hs => hno ⟨Q₁, Q₂, b, p, c, hP₂, hs⟩⟩,
        hle, hsv⟩
    obtain ⟨R_E, S_E, Q₁, ℓE, β₀E, βE, σ0E, σE, uE, hRE, hrE, hPE, hmin⟩ :=
      Env.arl_topmostCross hR hrM hP hb
    have hSE : S_E ≠ [] := by
      rintro rfl
      obtain ⟨Q₁b, Q₂b, b, p, c, hP₂b, hsb⟩ := hb
      rw [List.append_nil] at hRE
      subst hRE
      have hQ : Q₁ = Q₁b ++ .deref :: Q₂b := by
        rw [← hP₂b]
        exact List.append_cancel_left (hPE.symm.trans hP)
      exact hmin Q₁b Q₂b b p c hQ hsb
    have hRE' : v.StructAlong R_E := (Value.StructAlong.split_fw (hRE ▸ hR) hrE).1
    obtain ⟨v', hwv⟩ := read_write_exists hrE
      (.bot (some (.mutBorrow ℓE β₀E βE σ0E σE uE)) (Value.mutBorrow ℓE β₀E βE σ0E σE uE).toBC)
    obtain ⟨-, -, hwfv, -, hσR, hrep, -⟩ :=
      Env.arlWrapM_recheckInputs hwfL hget hQs hrK hRE' hrE hwv
    simp only [Value.toBC] at hrep
    rw [hPE] at hσR hrep
    obtain ⟨hnew, Α₁, ins₁, hfM⟩ := BC.SubtypeTF.botAt_replaceBot_m215B hD hwfv hσR hrep hmin
      hτ₁ hsv hndrP
    exact Env.exitLiveWalk_arlWrapTop_m215B hv hπ hvis hrK hR hcur hRE hSE hrE hwv hfM
      (by simp only [Value.toBC]; exact (BC.SubtypeTF.mutLoan rfl rfl hle hnew).toSubtype)
  · /- an ADT image with a `⊥` in the field type (one constructor layer) and, outside the
       congruence WRAP shape, a mutable borrow crossed inside the field: a borrow in the field
       is wrapped (`Env.exitLiveWalk_crossWrapAdt_m217B`) -/
    exact Env.exitLiveWalk_crossWrapAdt_m217B hv hπ hvis hrK hR hcur hrM hP hτ₁ hF hle hsv
      hndrP

/-- **ARL-NS-CROSS-WRAP (2), the fresh kill-steps of the outer crossed borrows, under OSV**
    (round m146D; the former conjunct (2) of `Env.exitLiveWalk_arlNonStruct_crossWrapRes`): the
    borrow `q` is at the violator's binding (`q.pos = π.pos`) and outside the current frame, so the
    violator is an outer-frame violator of walk branch (b), which OSV excludes
    (`Env.WalkViolator.not_outer_arlStruct_m146D`). A theorem **under the unproved fact OSV**
    (`outerStruct_m146D` (deleted in round m151D: OSV now comes from the stored conjunct `outer_anchor`)). -/
theorem Env.exitLiveWalk_arlNonStruct_crossWrapFks_m146D {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) :
    (∀ (out : Value) (q : Path) (R₁ S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime)
        (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u u₀ : Value),
      Write root (Q ++ .loan :: .loan :: R)
        (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
          (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC) out →
      R = R₁ ++ S → S ≠ [] → Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) →
      q.pos = π.pos → q.projs = Q ++ .loan :: .loan :: R₁ →
      EnvRead (Ω.update π.pos out) q (.mutBorrow ℓ' β₀ β' σ_0 σ u) →
      (Ω.update π.pos out).OutsideCurFrame q →
        (β₀ ∉ Ω.hidden ∧ (β₀ ∉ Γ.frozen ∨ ∃ a, β' = some a ∧ a ∉ Γ.frozen)) →
      ¬ HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ u σ →
      ¬ Env.DrCrossGated_wdr D Δ Γ Ω β' σ u₀ u →
      (∃ S₀, S = .deref :: S₀ ∧
        (Env.CrossTgtRest D Γ Ω α σ ∨
          Env.CrossSrcRest D Γ Ω α (fun _ _ _ => False) u₀.toBC (PathElems.toBCS S₀) ∨
            Env.SrcNFRest D Δ Γ Ω (Env.CrossLbW Γ Ω α) u₀ S₀)) →
      Env.FksAt D Δ Γ (Ω.update π.pos out) q β₀ β' σ u) := by
  rintro out q R₁ S ℓ' β₀ β' σ_0 σ u u₀ - - - - hqpos - - hout
  exact absurd (by
    have h := Env.OutsideCurFrame.of_update_m146D hout
    unfold Env.OutsideCurFrame at h ⊢
    rw [← hqpos]
    exact h) (hv.not_outer_arlStruct_m146D hπ hvis hrK hR)

/-- **PIN-E at ARL-NS-CROSS-WRAP** (round 41, `reports/bc3-inv-d2pp.md` §2, ADOPTED; round 53:
    the guard generalized, `reports/bc3-inv-kc1.md` §6.2): when the congruence WRAP of `M` below
    the fake loan of a visible activated reserved loan would, in an outer frame, break the full
    form (in `Γ^Ω` thawed) of a crossed dead borrow `E` whose full form is an obligation (hidden
    or non-frozen initial lifetime; the failure of F-H, `Env.WrapCrossHAtIn`), `E` has that form:
    it is the pin
    premise (`Env.hctx_le_mono` from the thawed context), so `E` itself is the second outcome of
    the walk — a dead invisible borrow at a pin path (a prefix of `M`'s, below the activated
    loan, so invisible) with its pin premise; the pin then blocks `M`'s pinnability. No cascade
    step (`Ω₁ = Ω`). -/
theorem Env.exitLiveWalk_arlCross_pinE {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hcH : ¬ (Ω.curFrame.bindings.length ≤ π.pos →
      Env.WrapCrossHAtIn D Δ Ω (.fakeMutLoan γ v) (.loan :: R)
        (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)
        (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC (Env.hctx Γ.thaw Ω) Γ.frozen)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨-, hcH⟩ := Classical.not_imp.mp hcH
  simp only [Env.WrapCrossHAtIn, not_forall] at hcH
  obtain ⟨P₁, P₂, ℓ', β₀, σ_0, σ, u, u', hP, hr₁, -, -, ht, -⟩ := hcH
  have hpE : π.projs = (Q ++ .loan :: P₁) ++ .deref :: P₂ := by rw [hπ, hP]; simp
  have hrE : Read root (Q ++ .loan :: P₁) (.mutBorrow ℓ' β₀ none σ_0 σ u) :=
    hrK.append (Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hr₁⟩)
  have hpa : root.PinAlong (Q ++ .loan :: P₁) := by
    have h := hv.pinAlong
    rw [hpE] at h
    exact Value.PinAlong.prefix h
  have hnv : ¬ root.VisibleAlong (Q ++ .loan :: P₁) := fun hvo => by
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvo hrK)
    simp [Value.visibleChildAt] at hd
  have hthaw : BC.Ctx.Le Γ.thaw Γ := ⟨fun _ hc => .assum hc, fun _ hx => .dead rfl hx⟩
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  exact ⟨Ω, .refl, fun _ h => h, .inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω,
    ⟨π.pos, Q ++ .loan :: P₁⟩, x, root, ℓ', β₀, σ_0, σ, u, hv.get, hrE, hpa, hnv,
    .inr (HasType.mono (Env.hctx_le_mono hthaw hhw.not_live hhw.not_live) ht)⟩)⟩


/-- **PIN-E at the WRAP of a crossed borrow `E` above `M`** (round m21; `Env.exitLiveWalk_arlCross_pinE`
    with `E` for `M`): a dead borrow crossed above `E` whose full form the WRAP of `E` would break
    is itself the second outcome (a pin path, a prefix of `M`'s, with its pin premise). -/
theorem Env.exitLiveWalk_arlCross_pinEX {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    {R_E S_E : PathElems} (hRE : R = R_E ++ S_E) {ℓE : LoanId} {β₀E : Lifetime}
    {βE : Option Lifetime} {σ0E σE : BC.Ty} {uE : Value}
    (hcH : ¬ (Ω.curFrame.bindings.length ≤ π.pos →
      Env.WrapCrossHAtIn D Δ Ω (.fakeMutLoan γ v) (.loan :: R_E)
        (.mutBorrow ℓE β₀E βE σ0E σE uE)
        (Value.mutBorrow ℓE β₀E βE σ0E σE uE).toBC (Env.hctx Γ.thaw Ω) Γ.frozen)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨-, hcH⟩ := Classical.not_imp.mp hcH
  simp only [Env.WrapCrossHAtIn, not_forall] at hcH
  obtain ⟨P₁, P₂, ℓ', β₀, σ_0, σ, u, u', hP, hr₁, -, -, ht, -⟩ := hcH
  have hpE : π.projs = (Q ++ .loan :: P₁) ++ .deref :: (P₂ ++ S_E) := by
    rw [hπ, hRE, show PathElem.loan :: (R_E ++ S_E) = (PathElem.loan :: R_E) ++ S_E from rfl, hP]
    simp
  have hrE : Read root (Q ++ .loan :: P₁) (.mutBorrow ℓ' β₀ none σ_0 σ u) :=
    hrK.append (Read.cons_iff.mpr ⟨_, by simp [Value.childAt], hr₁⟩)
  have hpa : root.PinAlong (Q ++ .loan :: P₁) := by
    have h := hv.pinAlong
    rw [hpE] at h
    exact Value.PinAlong.prefix h
  have hnv : ¬ root.VisibleAlong (Q ++ .loan :: P₁) := fun hvo => by
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvo hrK)
    simp [Value.visibleChildAt] at hd
  have hthaw : BC.Ctx.Le Γ.thaw Γ := ⟨fun _ hc => .assum hc, fun _ hx => .dead rfl hx⟩
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  exact ⟨Ω, .refl, fun _ h => h, .inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω,
    ⟨π.pos, Q ++ .loan :: P₁⟩, x, root, ℓ', β₀, σ_0, σ, u, hv.get, hrE, hpa, hnv,
    .inr (HasType.mono (Env.hctx_le_mono hthaw hhw.not_live hhw.not_live) ht)⟩)⟩

/-- **PIN-D** (round m27, `reports/bc3-w4-m27.md`): a dead mutable borrow `D` crossed on `M`'s path
    below a visible activated reserved loan, with its full form, is pinned instead of
    normalizing or wrapping `M` (second outcome: `D`'s path is a prefix of `M`'s pin path, not
    visible below the activated loan; the pin premise is the full form). Pinning `D` takes `M`
    off every pin path (`Value.pinChildAt` does not enter a pinned borrow) and lowers
    `openMbCount` (`Env.exitLivePin`); `E`'s content is untouched (crate O3S's
    `SrcNFOf` configuration, where the NORM / WRAP of `M` breaks `E`'s typing). -/
theorem Env.exitLiveWalk_arlCross_pinD {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hpin : Env.ArlCrossPinD D Δ Γ Ω v R) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨R₁, S₁, ℓ', β₀, σ_0, σ, u, hRS, -, hr₁, ht⟩ := hpin
  have hpE : π.projs = (Q ++ .loan :: .loan :: R₁) ++ S₁ := by rw [hπ, hRS]; simp
  have hrE : Read root (Q ++ .loan :: .loan :: R₁) (.mutBorrow ℓ' β₀ none σ_0 σ u) :=
    hrK.append (Read.cons_iff.mpr ⟨.fakeMutLoan γ v, by simp [Value.childAt],
      Read.cons_iff.mpr ⟨v, by simp [Value.childAt], hr₁⟩⟩)
  have hpa : root.PinAlong (Q ++ .loan :: .loan :: R₁) := by
    have h := hv.pinAlong
    rw [hpE] at h
    exact Value.PinAlong.prefix h
  have hnv : ¬ root.VisibleAlong (Q ++ .loan :: .loan :: R₁) := fun hvo => by
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvo hrK)
    simp [Value.visibleChildAt] at hd
  exact ⟨Ω, .refl, fun _ h => h, .inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω,
    ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩, x, root, ℓ', β₀, σ_0, σ, u, hv.get, hrE, hpa, hnv,
    .inr ht⟩)⟩

/-- **ARL-NS-CROSS-WRAP: the congruence WRAP of `M` at a crossed `⊥`** (round 11, crate VE,
    `reports/bc3-w3-r11.md` §1): in `Env.ArlCongrWrapShape` — `τ_f` has `⊥ A` at the image `P₁` of
    a prefix of `M`'s path, no mutable borrow is crossed between `P₁` and `M`, and a congruence
    re-check `γ ≤ β`, `toBC v ≤ τ_f` exists in `Γ^Ω` — `M` itself is wrapped as
    `⊥(some M) (toBC M)` (`Env.ExitWrapStep.of_arlWrapM_arlShapes`), third outcome with `Ω₁ = Ω`.
    The new re-check is the congruence again: the node `N` of `toBC v` at `P₁` is below `⊥ A` by
    Subtype-Bot (`BC.SubtypeTF.structPath_inv` through the crossed currents above,
    `BC.SubtypeTF.bot_inv_structHead_fw`); its replacement `N'` (with `⊥(toBC M)` at `M`) stays
    forgettable (`BC.Forgettable.replaceAt_bot_pre`, no borrow crossed below the `⊥`) and
    compatible, so the structural replacement closure rebuilds `toBC v' ≤ τ_f`. `M`'s BC
    forgettability descends from `N`'s. The fresh kill-steps: below the `⊥` as in
    `Env.exitLiveWalk_arlNonStruct`; a crossed borrow above `M` with a live or protected view in
    the current frame is not a subject (`Env.prot_of_liveLe`, `Env.prot_of_protLe`; a dead view,
    `Env.arlCrossed_deadView_prot_exitLive`); the other crossed borrows and every configuration
    outside the shape are the residue `Env.exitLiveWalk_arlNonStruct_crossWrapRes`. Round 12: the
    ADT disjunct of the shape (`⊥` in the field type of a constructor recorded as an ADT type, the
    crossings above the constructor) wraps `M` likewise, the re-check rebuilt by
    `BC.SubtypeTF.adtField_replaceBot_arlShapes` (whose `structPath_inv` passes the crossed
    currents above the constructor). -/
theorem Env.exitLiveWalk_arlNonStruct_crossWrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) {P₁ P₂ : BC.PathElems} {τ₁ : BC.Ty}
    (hP : PathElems.toBCS R = P₁ ++ P₂) (hτ₁ : BC.Ty.StructAt τ_f P₁ τ₁)
    (hn : ¬ τ₁.StructHead) (hshape : Env.ArlNonStructWrapShape D τ₁ P₁ P₂)
    (hndr : ¬ (Env.ArlTopOK τ_f ∧ ∃ R₁ R₂, R = R₁ ++ R₂ ∧ v.StructAlong R₁ ∧
      BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f (PathElems.toBCS R₁))) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  by_cases hnpd : Env.ArlCrossPinD D Δ Γ Ω v R
  · exact Env.exitLiveWalk_arlCross_pinD hv hπ hrK hnpd
  have hres1 := Env.exitLiveWalk_arlNonStruct_crossWrapRes hv hπ hvis hrK hR hP hτ₁
    hshape hndr (hv.not_outer_arlStruct_m146D hπ hvis hrK hR)
  have hres2 := Env.exitLiveWalk_arlNonStruct_crossWrapFks_m146D hv hπ hvis hrK hR
  by_cases hsl : Env.ArlCongrWrapShape D Δ Γ Ω root Q γ β τ_f v P₁ P₂ τ₁
  swap
  · exact hres1 hsl
  obtain ⟨hcase, hle, hsub⟩ := hsl
  by_cases hcH : Ω.curFrame.bindings.length ≤ π.pos →
      Env.WrapCrossHAtIn D Δ Ω (.fakeMutLoan γ v) (.loan :: R)
        (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)
        (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC (Env.hctx Γ.thaw Ω) Γ.frozen
  swap
  · exact Env.exitLiveWalk_arlCross_pinE hv hπ hrK hcH
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  have hQs : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
  obtain ⟨v', hwv⟩ := read_write_exists hrM
    (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
      (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC)
  obtain ⟨-, -, hwfv, hτfwf, hσR, hrep, hwM⟩ :=
    Env.arlWrapM_recheckInputs hwfL hget hQs hrK hR hrM hwv
  simp only [Value.toBC] at hrep hwM
  rw [hP] at hσR hrep
  /- W-DR (#24, #34): a mutable borrow crossed by `R` related to `τ_f` only by
     Subtype-MutableBorrow-Dead-Right is WRAP-DR'd (its first crossing), sixth outcome -/
  by_cases hDR : BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f (PathElems.toBCS R)
  · obtain ⟨out, hstep, -⟩ := Env.ExitWrapDRStepAct.of_arlCrossing
        hwfL hhw hget hQs hrK hR hle hsub
      hDR (hv.crossNonSubjCur_m233A (S₁ := []) (by rw [hπ]; simp))
    exact Env.walkOutcome_wdr hv.inv (.inl hstep)
      fun ho => absurd ho (hv.not_outer_arlStruct_m146D hπ hvis hrK hR)
  have hndrP : ¬ BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f P₁ := fun h =>
    hDR (by rw [hP]; exact BC.SubtypeTF.DeadRightAlong.append_wdr h P₂)
  obtain ⟨out, hwAll, hstep, hkill, hleα⟩ : ∃ out, Write root (Q ++ .loan :: .loan :: R)
        (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
          (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC) out ∧
      Env.ExitWrapStep D Δ Γ Ω (Ω.update π.pos out) ∧
      HasType D Δ ((Env.hctx Γ Ω).killOpt (some α)) ∅ w τ_p ∧
      BC.LftLe (Env.hctx Γ Ω) (some α) (some α₀) := by
    rcases hcase with ⟨⟨A, rfl⟩, hnm₂⟩ |
        ⟨hP₁, T', αs, τs', k, P₂', rfl, rfl, hF, hnmF⟩
    swap
    · -- the ADT field (Subtype-Cons-Adt) with the `⊥` above `M`, crossings above the constructor
      obtain ⟨hnew, Α₁, ins₁, hfM⟩ := BC.SubtypeTF.adtField_replaceBot_arlShapes hD hwfv hτfwf
        hσR hrep hnmF hτ₁ hF hsub hndrP
      have hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          (Value.fakeMutLoan γ v').toBC (.mutLoan β τ_f) := by
        simp only [Value.toBC]
        exact (BC.SubtypeTF.mutLoan rfl rfl hle hnew).toSubtype
      exact Env.ExitWrapStep.of_arlWrapM_arlShapes hwfL hhw hget hQs hrK hR hrM hwv hfM
        (by simp only [Value.toBC]; exact .reflOld rfl) (by simpa only [Value.toBC] using hwM) hre
        hcH (.of_cf (fun hi => hv.actCrossKept_outer_m209C hπ hrK hR (.of_visible hvis) hi _ _)
          (hv.crossNonSubjCur_m233A (S₁ := []) (by rw [hπ]; simp)))
    obtain ⟨N, hσN, hNM⟩ := BC.Ty.StructAt.split_arlShapes hσR
    obtain ⟨N₀, N', hrep₁, hrep₂⟩ := BC.Ty.ReplaceAt.split_arlShapes hrep
    cases hσN.det (BC.Ty.ReplaceAt.structAt_crw hrep₁)
    -- the congruence re-check at the `⊥`, through the crossed currents above
    rcases BC.SubtypeTF.structPath_inv hσN hwfv hsub with ⟨τu, hstu, hsubu, hrepc⟩ |
        ⟨Q₁, e, Q₂, τ₂, hQ, hst₂, hn₂⟩ | hdr
    rotate_left
    · rw [hQ] at hτ₁
      exact absurd (hτ₁.prefix_structHead hst₂) hn₂
    · exact (hndrP hdr).elim
    cases hstu.det hτ₁
    have hNsh : N.StructHead := hNM.structHead (by simp [BC.Ty.StructHead])
    obtain ⟨hfN, hcN, hwA⟩ := BC.SubtypeTF.bot_inv_structHead_fw hsubu hNsh
    have hwfN := hσN.wellFormed hwfv
    have hfN' := BC.Forgettable.replaceAt_bot_pre hD (.reflOld rfl) hrep₂ hwfN
      (BC.Ty.botPromisesAlong_noMut_arlShapes hNM fun Q₁ Q₂ b p c hP₂ hs =>
        hnm₂ Q₁ Q₂ b p c hP₂ (BC.Ty.StructAt.append_arlShapes hσN hs)) hfN
    have hcNN' : BC.Compat D N N' := hrep₂.compat hwfN (.symm (.bot rfl (.reflOld rfl)))
    have hnew := hrepc N' _ hrep₁ (.bot rfl rfl hfN' (.trans hcN hcNN') hwA)
    obtain ⟨Α₁, ins₁, hfM⟩ := BC.Forgettable.descend hD hNM.forgetAt hwfN hfN
    have hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (Value.fakeMutLoan γ v').toBC (.mutLoan β τ_f) := by
      simp only [Value.toBC]
      exact (BC.SubtypeTF.mutLoan rfl rfl hle hnew).toSubtype
    exact Env.ExitWrapStep.of_arlWrapM_arlShapes hwfL hhw hget hQs hrK hR hrM hwv hfM
      (by simp only [Value.toBC]; exact .reflOld rfl) (by simpa only [Value.toBC] using hwM) hre hcH
      (.of_cf (fun hi => hv.actCrossKept_outer_m209C hπ hrK hR (.of_visible hvis) hi _ _)
        (hv.crossNonSubjCur_m233A (S₁ := []) (by rw [hπ]; simp)))
  obtain ⟨-, -, -, -, -, hhid, hanc, -⟩ := hstep.facts hv.inv.toCore hv.pre
  have hK : Env.hctx Γ (Ω.update π.pos out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hhid]) fun q => by rw [hanc]
  have hPr : Env.prot Γ (Ω.update π.pos out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [hanc]
  have hwAll' := hwAll
  rw [← hπ] at hwAll
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hwE : EnvWrite Ω π (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
      (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC) (Ω.update π.pos out) :=
    .base hl hwAll rfl
  have hget₁ : (Ω.update π.pos out).bindings[π.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π.pos out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hl₁ : (Ω.update π.pos out).lookup π.pos = some out := by simp [Env.lookup, hget₁]
  have hrb : EnvRead (Ω.update π.pos out) π
      (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
        (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC) :=
    .base hl₁ (Write.readback hwAll)
  refine ⟨Ω, .refl, fun _ h => h, .inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep,
    fun q ℓ' β₀ β' σ_0 σ u hr hnk => ?_⟩))⟩
  rcases EnvWrite.mutBorrow_notKept_cases hwE hl (Q := Q) (e₀ := .loan) (P := .loan :: R) hπ hrK
      (Value.actStored_contentContainer (u := .activatedResLoan a τ_p₁ τ_c₁ β τ_f
        (.fakeMutLoan γ v)) rfl (.fakeMutLoan γ v)).1 hr hnk with
    ⟨S, rfl, hn'⟩ | ⟨hqpos, ⟨u₀, hold⟩, S, S', hSne, hproj, hq'⟩
  · cases S with
    | nil => cases Read.det hn' (.base rfl rfl)
    | cons e S =>
        obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hn'
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            cases S with
            | nil =>
                have he := Read.det hcS (.base rfl rfl)
                simp only [Value.mutBorrow.injEq] at he
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
                refine ⟨fun _ _ _ => ⟨fun hlp => ?_, fun _ => ?_⟩, fun a' ha _ _ _ _ => ?_⟩
                · exfalso
                  rcases hlp with h | hi | hi | ⟨-, hr' | hr'⟩
                  · cases h
                  · exact Env.not_insideFoldedNotHiding_of_bot_mem (by simp) hi
                  · exact Env.not_insideFoldedNotHidingHeld_zero hi
                  · exact Env.not_revealablePath_below_bot hrb .bot [] hr'
                  · exact Env.not_revealablePathHeld_zero hr'
                · rw [hK]
                  exact HasType.kill_le hkill hleα
                · cases ha
                  rw [hK]
                  exact hkill
            | cons e' T =>
                have hnvπ : ¬ Ω.VisiblePath π := fun ⟨x', v'', hv', hvis'⟩ => hv.not_visible (by
                  rw [hget] at hv'
                  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
                  exact hvis')
                exact Env.FksAt.insertBot_arlShapes (.base hl hv.read) hwE hK hhid hanc hnvπ
                  (fun _ _ _ _ _ _ _ hx => Env.FksAt.of_fks2_arlShapes hv.inv.frozenKillSteps2 hx)
                  hr
        | var | loan | cycle | deref | field _ | ifThenElse => simp [Value.childAt] at hc
  · have hrq : Read root q.projs (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) := by
      cases hold with
      | base hl' hr' =>
          rw [hqpos, hl] at hl'
          cases hl'
          exact hr'
    have hq'' := hq'
    rw [hq'] at hproj hrq
    rw [hπ, List.append_assoc, List.cons_append] at hproj
    have hSR := List.append_cancel_left hproj
    simp only [List.cons.injEq] at hSR
    obtain ⟨-, hSR⟩ := hSR
    cases S' with
    | nil =>
        exfalso
        obtain ⟨y, hy, hyr⟩ := hrq.split
        cases Read.det hy hrK
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hyr
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        cases Read.det hcr (.base rfl rfl)
    | cons e₁ R₁ =>
        simp only [List.cons_append, List.cons.injEq] at hSR
        obtain ⟨rfl, hR₁⟩ := hSR
        obtain ⟨y, hy, hyr⟩ := hrq.split
        cases Read.det hy hrK
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hyr
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        obtain ⟨c', hc', hcr'⟩ := Read.cons_iff.mp hcr
        simp only [Value.childAt, Option.some.injEq] at hc'
        subst hc'
        by_cases hcur : (Ω.update π.pos out).OutsideCurFrame q
        · by_cases hfull : HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ u σ
          · exact Env.FksAt.of_full_crw hfull
          by_cases hβh : β₀ ∈ Ω.hidden
          · exact Env.FksAt.of_hiddenProt (by rw [hhid]; exact hβh) (by
              rw [hPr]
              exact hv.arlCrossed_hiddenInit_prot_exitLive hπ hvis hrK hR hR₁ hSne hcr' hβh)
          by_cases hsj : β₀ ∉ Γ.frozen ∨ ∃ a, β' = some a ∧ a ∉ Γ.frozen
          · rcases Env.arlCrossed_retype_exitLive hv hπ hrK hR hR₁ hSne hcr' hwAll' hqpos hq''
                hr hhid hanc (G := fun S₀ =>
                  Env.CrossRecGap D Δ.toBC Γ Ω (Env.CrossLbW Γ Ω α) u₀.toBC (PathElems.toBCS S₀) σ
                  ∧ ¬ Env.DrCrossGated_wdr D Δ Γ Ω β' σ u₀ u)
                (fun _ hwu₀ _ hrep => by
                  simp only [Value.toBC] at hrep
                  exact Env.retype_or_gated_m24a hD (Env.wrapCross_retype_or_rec hD
                    hv.inv.hiddenWf hwu₀ hrep hv.view_hidden hv.view_unprot)) with hk | hgap
            · exact hk
            · obtain ⟨-, -, -, hng⟩ := id hgap
              exact hres2 out q R₁ S ℓ' β₀ β' σ_0 σ u u₀ hwAll' hR₁ hSne hcr' hqpos hq'' hr
                hcur ⟨hβh, hsj⟩ hfull hng (by
                  obtain ⟨S₀, hS₀, hg, -⟩ := hgap
                  refine ⟨S₀, hS₀, ?_⟩
                  have hc := Read.structAt_toBC hcr'
                    (Value.StructAlong.split_fw (hR₁ ▸ hR) hcr').1
                  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hc
                  have hτfh := (Env.arl_loan_hiddenFree hhw hget hvis hrK).2
                  rcases hg with ht | hs
                  · obtain ⟨-, A_f, -, -, hA, hAf⟩ :=
                      Env.crossWrap_tie hτfh hwfv hcase hsub (by rw [← hP]; exact hDR) hτ₁ hn
                        (by rw [← hP, hR₁, hS₀, PathElems.toBCS_append_ck]; rfl) hc
                    rcases Env.tgtFail_tie_rest hhw hA hAf (Q := fun _ _ _ => False)
                        (fun _ _ _ h => .inl h) ht with h | h
                    · exact .inl h
                    · obtain ⟨-, -, -, -, -, -, h⟩ := h
                      exact h.elim
                  rcases hs with hs | hnf
                  swap
                  · exact .inr (.inr (Env.srcNFRest_of hR (by rw [hR₁, hS₀]) hcr' hnpd
                    (Env.arlCrossContent_fks hv hrK hcr' (by unfold Env.OutsideCurFrame at hcur ⊢; rw [Env.curFrame_bindings_length_update, hqpos] at hcur; exact hcur)) hv.outerProtForms
            (qE := ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩) rfl (Env.arlGiven_notIFHC hv.get hvis hrK) hnf))
                  · refine .inr (.inl (Env.srcFail_tie_rest (Δ := Δ) hhw (fun _ _ _ h => .inl h)
                      (fun Q₁ Q₂ a₁ p₁ c₁ hP' hst₁ => ?_) hs))
                    have hc₁ := BC.Ty.StructAt.append_ckr hc (.mutBorrow hst₁)
                    have hcl := (BC.Ty.WellFormed.mutBorrow_iff.mp (hc₁.wellFormed hwfv)).2.2.2
                    rw [← BC.LftVar.Closed.ofOpt_toFree? hcl] at hc₁
                    obtain ⟨-, A, -, -, hA, hAf⟩ :=
                      Env.crossWrap_tie (S₀' := Q₂) hτfh hwfv hcase hsub
                        (by rw [← hP]; exact hDR) hτ₁ hn
                        (by
                          rw [← hP, hR₁, hS₀, PathElems.toBCS_append_ck]
                          simp only [PathElems.toBCS, hP', List.append_assoc, List.cons_append])
                        hc₁
                    exact ⟨A, hA, hAf⟩)
          · push Not at hsj
            exact Env.FksAt.of_frozenUnhidden (by rw [hhid]; exact hβh) hsj.1 hsj.2
        · /- a current-frame crossed borrow: with a dead, live or protected view it is not a
             subject (`Env.arlCrossed_deadView_prot_exitLive`, `Env.prot_of_liveLe` /
             `prot_of_protLe`); with a view neither live nor protected (hidden by C10) it would be
             a violator above `M` (`Env.WalkViolator.arlCrossed_notTop_exitLive`, round 28) -/
          refine ⟨fun _ hsub' _ => ?_, fun _ _ _ hout => absurd hout hcur⟩
          exfalso
          rcases hsub' with hhu | ⟨hout, -⟩
          · rw [hhid, hPr] at hhu
            obtain ⟨hβ₀h, hβ₀p⟩ := Finset.mem_sdiff.mp hhu
            have hβ₀h' : β₀ ∈ Ω.hidden := List.mem_toFinset.mp hβ₀h
            cases β' with
            | none =>
                have hcur₀ : ¬ Ω.OutsideCurFrame ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩ := by
                  unfold Env.OutsideCurFrame at hcur ⊢
                  rw [Env.curFrame_bindings_length_update, hqpos] at hcur
                  exact hcur
                exact hβ₀p (Env.arlCrossed_deadView_prot_exitLive hv hπ hvis hrK hR hR₁ hcr' hcur₀
                  hβ₀h')
            | some b =>
                have hleb := hwfL.toWellFormed.view_le_init hold
                by_cases hbl : b ∈ Γ.live
                · exact hβ₀p (Env.prot_of_liveLe hhw hbl hβ₀h' hleb)
                by_cases hbp : b ∈ Env.prot Γ Ω
                · exact hβ₀p (Env.prot_of_protLe hhw hbp hβ₀h' hleb)
                exact Env.WalkViolator.arlCrossed_notTop_exitLive hv hπ hvis hrK hR hR₁ hSne hcr'
                  hβ₀h' hβ₀p hbl hbp
          · exact hcur hout

/-- Proof-only (round m19): **the crossed borrows' fresh kill-steps after the WRAP of `M`** below a
    visible activated reserved loan's fake loan (`M` at `R` of the given-back value `v`, the root
    rewritten to `out`): every mutable borrow crossed by `R`, read at the target, satisfies its
    `frozen_kill_steps` clauses. -/
def Env.ArlWrapCrossObl (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (π : Path)
    (Q : PathElems) (v : Value) (R : PathElems) (out : Value) : Prop :=
  ∀ (q : Path) (R₁ S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β' : Option Lifetime)
    (σ_0 σ : BC.Ty) (u u₀ : Value),
    R = R₁ ++ S → S ≠ [] → Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) → q.pos = π.pos →
    q.projs = Q ++ .loan :: .loan :: R₁ →
    EnvRead (Ω.update π.pos out) q (.mutBorrow ℓ' β₀ β' σ_0 σ u) →
    Env.FksAt D Δ Γ (Ω.update π.pos out) q β₀ β' σ u

/-- **The walk outcome of a terminal WRAP of `M` below a visible ARL, given the crossed borrows'
    fresh kill-steps** (`hX`; round m19, the generalisation of `Env.exitLiveWalk_arlWrapOutcome_fw`):
    `M` written as
    `⊥(some M) τ_b` at its pin path by an `Env.ExitWrapStep`, with `M`'s killed form; the third
    outcome with `Ω₁ = Ω`, the fresh kill-steps below the `⊥` (`M`'s killed form;
    `Env.FksAt.insertBot_arlShapes` deeper), none above. -/
theorem Env.exitLiveWalk_arlWrapOutcome_x {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hget : Ω.bindings[π.pos]? = some (.named x, root)) {τ_b : BC.Ty} {out : Value}
    (hwAll : Write root (Q ++ .loan :: .loan :: R)
      (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)) τ_b) out)
    (hstep : Env.ExitWrapStep D Δ Γ Ω (Ω.update π.pos out))
    (hkill : HasType D Δ ((Env.hctx Γ Ω).killOpt (some α)) ∅ w τ_p)
    (hleα : BC.LftLe (Env.hctx Γ Ω) (some α) (some α₀))
    (hX : Env.ArlWrapCrossObl D Δ Γ Ω π Q v R out) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨-, -, -, -, -, hhid, hanc, -⟩ := hstep.facts hv.inv.toCore hv.pre
  have hK : Env.hctx Γ (Ω.update π.pos out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hhid]) fun q => by rw [hanc]
  rw [← hπ] at hwAll
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hwE : EnvWrite Ω π (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)) τ_b)
      (Ω.update π.pos out) := .base hl hwAll rfl
  have hget₁ : (Ω.update π.pos out).bindings[π.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π.pos out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hl₁ : (Ω.update π.pos out).lookup π.pos = some out := by simp [Env.lookup, hget₁]
  have hrb : EnvRead (Ω.update π.pos out) π
      (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)) τ_b) := .base hl₁ (Write.readback hwAll)
  refine ⟨Ω, .refl, fun _ h => h, .inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep,
    fun q ℓ' β₀ β' σ_0 σ u hr hnk => ?_⟩))⟩
  rcases EnvWrite.mutBorrow_notKept_cases hwE hl (Q := Q) (e₀ := .loan) (P := .loan :: R) hπ hrK
      (Value.actStored_contentContainer (u := .activatedResLoan a τ_p₁ τ_c₁ β τ_f
        (.fakeMutLoan γ v)) rfl (.fakeMutLoan γ v)).1 hr hnk with
    ⟨S, rfl, hn⟩ | ⟨hqpos, ⟨u₀, hold⟩, S, S', hSne, hproj, hq'⟩
  · cases S with
    | nil => cases Read.det hn (.base rfl rfl)
    | cons e S =>
        obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hn
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            cases S with
            | nil =>
                have he := Read.det hcS (.base rfl rfl)
                simp only [Value.mutBorrow.injEq] at he
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
                refine ⟨fun _ _ _ => ⟨fun hlp => ?_, fun _ => ?_⟩, fun a' ha _ _ _ _ => ?_⟩
                · exfalso
                  rcases hlp with h | hi | hi | ⟨-, hr' | hr'⟩
                  · cases h
                  · exact Env.not_insideFoldedNotHiding_of_bot_mem (by simp) hi
                  · exact Env.not_insideFoldedNotHidingHeld_zero hi
                  · exact Env.not_revealablePath_below_bot hrb .bot [] hr'
                  · exact Env.not_revealablePathHeld_zero hr'
                · rw [hK]
                  exact HasType.kill_le hkill hleα
                · cases ha
                  rw [hK]
                  exact hkill
            | cons e' T =>
                have hnvπ : ¬ Ω.VisiblePath π := fun ⟨x', v', hv', hvis'⟩ => hv.not_visible (by
                  rw [hget] at hv'
                  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
                  exact hvis')
                exact Env.FksAt.insertBot_arlShapes (.base hl hv.read) hwE hK hhid hanc hnvπ
                  (fun _ _ _ _ _ _ _ hx => Env.FksAt.of_fks2_arlShapes hv.inv.frozenKillSteps2 hx)
                  hr
        | var | loan | cycle | deref | field _ | ifThenElse => simp [Value.childAt] at hc
  · have hrq : Read root q.projs (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) := by
      cases hold with
      | base hl' hr' =>
          rw [hqpos, hl] at hl'
          cases hl'
          exact hr'
    have hq'' := hq'
    rw [hq'] at hproj hrq
    rw [hπ, List.append_assoc, List.cons_append] at hproj
    have hSR := List.append_cancel_left hproj
    simp only [List.cons.injEq] at hSR
    obtain ⟨-, hSR⟩ := hSR
    cases S' with
    | nil =>
        exfalso
        obtain ⟨y, hy, hyr⟩ := hrq.split
        cases Read.det hy hrK
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hyr
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        cases Read.det hcr (.base rfl rfl)
    | cons e₁ R₁ =>
        simp only [List.cons_append, List.cons.injEq] at hSR
        obtain ⟨rfl, hR₁⟩ := hSR
        obtain ⟨y, hy, hyr⟩ := hrq.split
        cases Read.det hy hrK
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hyr
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        obtain ⟨c', hc', hcr'⟩ := Read.cons_iff.mp hcr
        simp only [Value.childAt, Option.some.injEq] at hc'
        subst hc'
        exact hX q R₁ S ℓ' β₀ β' σ_0 σ u u₀ hR₁ hSne hcr' hqpos hq'' hr

/-- **The walk outcome of a terminal WRAP of a mutable borrow `E` above `M`** (round m20; the
    twin of `Env.exitLiveWalk_arlWrapOutcome_x` with the wrapped borrow any mutable borrow
    `E = MB(ℓE, β₀E, βE, …, uE)` at a structural path `R_E` of the given-back value, with its
    killed form): the third outcome with `Ω₁ = Ω`; the fresh kill-steps of `E` (now directly below
    the `⊥`) by its killed form, of the borrows below it by the position transport
    (`Env.FksAt.insertBot_arlShapes`), and of the crossed borrows above it by `hX`. -/
theorem Env.exitLiveWalk_arlWrapOutcomeE {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hget : Ω.bindings[π.pos]? = some (.named x, root)) {R_E : PathElems} {ℓE : LoanId}
    {β₀E : Lifetime} {βE : Option Lifetime} {σ0E σE : BC.Ty} {uE : Value}
    (hrE : Read v R_E (.mutBorrow ℓE β₀E βE σ0E σE uE)) {τ_b : BC.Ty} {out : Value}
    (hwAll : Write root (Q ++ .loan :: .loan :: R_E)
      (.bot (some (.mutBorrow ℓE β₀E βE σ0E σE uE)) τ_b) out)
    (hstep : Env.ExitWrapStep D Δ Γ Ω (Ω.update π.pos out))
    (hkill : HasType D Δ ((Env.hctx Γ Ω).killOpt βE) ∅ uE σE)
    (hleα : BC.LftLe (Env.hctx Γ Ω) βE (some β₀E))
    (hX : Env.ArlWrapCrossObl D Δ Γ Ω π Q v R_E out) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨-, -, -, -, -, hhid, hanc, -⟩ := hstep.facts hv.inv.toCore hv.pre
  have hK : Env.hctx Γ (Ω.update π.pos out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hhid]) fun q => by rw [hanc]
  set πE : Path := ⟨π.pos, Q ++ .loan :: .loan :: R_E⟩ with hπEdef
  have hπ : πE.projs = Q ++ .loan :: .loan :: R_E := rfl
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hwE : EnvWrite Ω πE (.bot (some (.mutBorrow ℓE β₀E βE σ0E σE uE)) τ_b)
      (Ω.update π.pos out) := .base hl hwAll rfl
  have hget₁ : (Ω.update π.pos out).bindings[π.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π.pos out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hl₁ : (Ω.update π.pos out).lookup π.pos = some out := by simp [Env.lookup, hget₁]
  have hrb : EnvRead (Ω.update π.pos out) πE
      (.bot (some (.mutBorrow ℓE β₀E βE σ0E σE uE)) τ_b) := .base hl₁ (Write.readback hwAll)
  have hrEall : Read root πE.projs (.mutBorrow ℓE β₀E βE σ0E σE uE) :=
    hrK.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨v, rfl, hrE⟩⟩)
  refine ⟨Ω, .refl, fun _ h => h, .inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep,
    fun q ℓ' β₀ β' σ_0 σ u hr hnk => ?_⟩))⟩
  rcases EnvWrite.mutBorrow_notKept_cases hwE hl (Q := Q) (e₀ := .loan) (P := .loan :: R_E) hπ hrK
      (Value.actStored_contentContainer (u := .activatedResLoan a τ_p₁ τ_c₁ β τ_f
        (.fakeMutLoan γ v)) rfl (.fakeMutLoan γ v)).1 hr hnk with
    ⟨S, rfl, hn⟩ | ⟨hqpos, ⟨u₀, hold⟩, S, S', hSne, hproj, hq'⟩
  · cases S with
    | nil => cases Read.det hn (.base rfl rfl)
    | cons e S =>
        obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hn
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            cases S with
            | nil =>
                have he := Read.det hcS (.base rfl rfl)
                simp only [Value.mutBorrow.injEq] at he
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
                refine ⟨fun _ _ _ => ⟨fun hlp => ?_, fun _ => ?_⟩, fun a' ha _ _ _ _ => ?_⟩
                · rcases hlp with h | hi | hi | ⟨-, hr' | hr'⟩
                  · subst h
                    rw [hK]
                    exact hkill
                  · exfalso
                    exact Env.not_insideFoldedNotHiding_of_bot_mem (by simp) hi
                  · exact (Env.not_insideFoldedNotHidingHeld_zero hi).elim
                  · exact (Env.not_revealablePath_below_bot hrb .bot [] hr').elim
                  · exact (Env.not_revealablePathHeld_zero hr').elim
                · rw [hK]
                  exact HasType.kill_le hkill hleα
                · cases ha
                  rw [hK]
                  exact hkill
            | cons e' T =>
                have hnvπ : ¬ Ω.VisiblePath πE := fun ⟨x', v', hv', hvis'⟩ => by
                  rw [hget] at hv'
                  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
                  have h' := ((Read.visibleAlong_append hrK _).mp hvis').2
                  obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp h'
                  rw [(Value.actStored_contentContainer (u := .activatedResLoan a τ_p₁ τ_c₁ β τ_f
                    (.fakeMutLoan γ v)) rfl (.fakeMutLoan γ v)).1.visibleChildAt_none] at hd
                  cases hd
                exact Env.FksAt.insertBot_arlShapes (π := πE) (.base hl hrEall) hwE hK hhid hanc hnvπ
                  (fun _ _ _ _ _ _ _ hx => Env.FksAt.of_fks2_arlShapes hv.inv.frozenKillSteps2 hx)
                  hr
        | var | loan | cycle | deref | field _ | ifThenElse => simp [Value.childAt] at hc
  · have hrq : Read root q.projs (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) := by
      cases hold with
      | base hl' hr' =>
          rw [hqpos, hl] at hl'
          cases hl'
          exact hr'
    have hq'' := hq'
    rw [hq'] at hproj hrq
    rw [hπ, List.append_assoc, List.cons_append] at hproj
    have hSR := List.append_cancel_left hproj
    simp only [List.cons.injEq] at hSR
    obtain ⟨-, hSR⟩ := hSR
    cases S' with
    | nil =>
        exfalso
        obtain ⟨y, hy, hyr⟩ := hrq.split
        cases Read.det hy hrK
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hyr
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        cases Read.det hcr (.base rfl rfl)
    | cons e₁ R₁ =>
        simp only [List.cons_append, List.cons.injEq] at hSR
        obtain ⟨rfl, hR₁⟩ := hSR
        obtain ⟨y, hy, hyr⟩ := hrq.split
        cases Read.det hy hrK
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hyr
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        obtain ⟨c', hc', hcr'⟩ := Read.cons_iff.mp hcr
        simp only [Value.childAt, Option.some.injEq] at hc'
        subst hc'
        exact hX q R₁ S ℓ' β₀ β' σ_0 σ u u₀ hR₁ hSne hcr' hqpos hq'' hr

/-- **The crossed borrows' fresh kill-steps after a WRAP at a strict prefix `R_E` of `M`'s path,
    at a current-frame root** (round m20): every borrow crossed above the wrapped node is a
    crossed borrow of `M`'s path in the current frame, hence a non-subject (dead view
    `Env.arlCrossed_deadView_prot_exitLive`, live / protected view `Env.prot_of_liveLe` /
    `Env.prot_of_protLe`, else a violator above `M`, `Env.WalkViolator.arlCrossed_notTop_exitLive`);
    its outer clause is vacuous. -/
theorem Env.arlWrapCrossCur_fks {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S' : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S' Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) {R_E S_E : PathElems} (hRE : R = R_E ++ S_E) {out : Value}
    (hstep : Env.ExitWrapStep D Δ Γ Ω (Ω.update π.pos out))
    (hcur : ¬ Ω.OutsideCurFrame π) :
    Env.ArlWrapCrossObl D Δ Γ Ω π Q v R_E out := by
  intro q R₁ S ℓ' β₀ β' σ_0 σ u u₀ hR₁ hSne hcr' hqpos hq'' _
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  obtain ⟨-, -, -, -, -, hhid, hanc, -⟩ := hstep.facts hv.inv.toCore hv.pre
  have hPr : Env.prot Γ (Ω.update π.pos out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [hanc]
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hv.get]
  have hRR : R = R₁ ++ (S ++ S_E) := by rw [hRE, hR₁, List.append_assoc]
  have hSne' : S ++ S_E ≠ [] := by simp [hSne]
  have hold : EnvRead Ω q (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) := by
    obtain ⟨qp, qs⟩ := q
    simp only at hqpos hq''
    subst hqpos hq''
    exact .base hl (hrK.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨v, rfl, hcr'⟩⟩))
  have hcurq : ¬ (Ω.update π.pos out).OutsideCurFrame q := by
    unfold Env.OutsideCurFrame at hcur ⊢
    rw [Env.curFrame_bindings_length_update, hqpos]
    exact hcur
  refine ⟨fun _ hsub' _ => ?_, fun _ _ _ hout => absurd hout hcurq⟩
  exfalso
  rcases hsub' with hhu | ⟨hout, -⟩
  · rw [hhid, hPr] at hhu
    obtain ⟨hβ₀h, hβ₀p⟩ := Finset.mem_sdiff.mp hhu
    have hβ₀h' : β₀ ∈ Ω.hidden := List.mem_toFinset.mp hβ₀h
    cases β' with
    | none =>
        have hcur₀ : ¬ Ω.OutsideCurFrame ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩ := hcur
        exact hβ₀p (Env.arlCrossed_deadView_prot_exitLive hv hπ hvis hrK hR hRR hcr' hcur₀
          hβ₀h')
    | some b =>
        have hleb := hwfL.toWellFormed.view_le_init hold
        by_cases hbl : b ∈ Γ.live
        · exact hβ₀p (Env.prot_of_liveLe hhw hbl hβ₀h' hleb)
        by_cases hbp : b ∈ Env.prot Γ Ω
        · exact hβ₀p (Env.prot_of_protLe hhw hbp hβ₀h' hleb)
        exact Env.WalkViolator.arlCrossed_notTop_exitLive hv hπ hvis hrK hR hRR hSne' hcr'
          hβ₀h' hβ₀p hbl hbp
  · exact hcurq hout

/-- **The walk outcome of a terminal WRAP of `M` below a visible ARL, `R` crossing no mutable
    borrow** (the tail of `Env.exitLiveWalk_arlNonStruct`, shared): `M` written as
    `⊥(some M) τ_b` at its pin path by an `Env.ExitWrapStep`, with `M`'s killed form; the third
    outcome with `Ω₁ = Ω`, the fresh kill-steps below the `⊥` (`M`'s killed form;
    `Env.FksAt.insertBot_arlShapes` deeper), none above. -/
theorem Env.exitLiveWalk_arlWrapOutcome_fw {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hget : Ω.bindings[π.pos]? = some (.named x, root)) {τ_b : BC.Ty} {out : Value}
    (hwAll : Write root (Q ++ .loan :: .loan :: R)
      (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)) τ_b) out)
    (hstep : Env.ExitWrapStep D Δ Γ Ω (Ω.update π.pos out))
    (hkill : HasType D Δ ((Env.hctx Γ Ω).killOpt (some α)) ∅ w τ_p)
    (hleα : BC.LftLe (Env.hctx Γ Ω) (some α) (some α₀))
    (hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w :=
  Env.exitLiveWalk_arlWrapOutcome_x hv hπ hrK hget hwAll hstep hkill hleα
    fun _ R₁ S _ _ _ _ _ _ _ hR₁ hSne hcr _ _ _ => (hnc R₁ S hR₁ hSne _ _ _ _ _ _ hcr).elim

/-- **The crossed borrows' fresh kill-steps after the WRAP of `M`, up to the outer gap** (round
    m19; the per-crossed-borrow argument of `Env.exitLiveWalk_arlNonStruct_crossWrap`, shared):
    a crossed borrow with its full form at the target, a hidden (protected) initial lifetime, or
    a frozen unhidden initial lifetime and view, or whose typings survive the `⊥`
    (`Env.wrapCross_retype_or_rec`), keeps its clauses; a current-frame one is a non-subject
    (dead view `Env.arlCrossed_deadView_prot_exitLive`, live / protected view `Env.prot_of_liveLe`
    / `Env.prot_of_protLe`, else a violator above `M`, `Env.WalkViolator.arlCrossed_notTop_exitLive`).
    The rest — outer frame, `Env.CrossRecGap` with `Env.CrossLbW` — is `hgap`. -/
theorem Env.arlWrapCross_fks {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S' : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S' Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) {out : Value}
    (hwAll : Write root (Q ++ .loan :: .loan :: R)
      (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
        (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC) out)
    (hstep : Env.ExitWrapStep D Δ Γ Ω (Ω.update π.pos out))
    (hgap : ∀ (q : Path) (R₁ S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime)
        (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u u₀ : Value),
      R = R₁ ++ S → S ≠ [] → Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) →
      q.pos = π.pos → q.projs = Q ++ .loan :: .loan :: R₁ →
      EnvRead (Ω.update π.pos out) q (.mutBorrow ℓ' β₀ β' σ_0 σ u) →
      (Ω.update π.pos out).OutsideCurFrame q →
      (β₀ ∉ Ω.hidden ∧ (β₀ ∉ Γ.frozen ∨ ∃ a, β' = some a ∧ a ∉ Γ.frozen)) →
      ¬ HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ u σ →
      ¬ Env.DrCrossGated_wdr D Δ Γ Ω β' σ u₀ u →
      (∃ S₀, S = .deref :: S₀ ∧
        Env.CrossRecGap D Δ.toBC Γ Ω (Env.CrossLbW Γ Ω α) u₀.toBC (PathElems.toBCS S₀) σ) →
      Env.FksAt D Δ Γ (Ω.update π.pos out) q β₀ β' σ u) :
    Env.ArlWrapCrossObl D Δ Γ Ω π Q v R out := by
  intro q R₁ S ℓ' β₀ β' σ_0 σ u u₀ hR₁ hSne hcr' hqpos hq'' hr
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  obtain ⟨-, -, -, -, -, hhid, hanc, -⟩ := hstep.facts hv.inv.toCore hv.pre
  have hPr : Env.prot Γ (Ω.update π.pos out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [hanc]
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hv.get]
  have hold : EnvRead Ω q (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) := by
    obtain ⟨qp, qs⟩ := q
    simp only at hqpos hq''
    subst hqpos hq''
    exact .base hl (hrK.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨v, rfl, hcr'⟩⟩))
  by_cases hcur : (Ω.update π.pos out).OutsideCurFrame q
  · by_cases hfull : HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ u σ
    · exact Env.FksAt.of_full_crw hfull
    by_cases hβh : β₀ ∈ Ω.hidden
    · exact Env.FksAt.of_hiddenProt (by rw [hhid]; exact hβh) (by
        rw [hPr]
        exact hv.arlCrossed_hiddenInit_prot_exitLive hπ hvis hrK hR hR₁ hSne hcr' hβh)
    by_cases hsj : β₀ ∉ Γ.frozen ∨ ∃ a, β' = some a ∧ a ∉ Γ.frozen
    · rcases Env.arlCrossed_retype_exitLive hv hπ hrK hR hR₁ hSne hcr' hwAll hqpos hq''
          hr hhid hanc (G := fun S₀ =>
            Env.CrossRecGap D Δ.toBC Γ Ω (Env.CrossLbW Γ Ω α) u₀.toBC (PathElems.toBCS S₀) σ
            ∧ ¬ Env.DrCrossGated_wdr D Δ Γ Ω β' σ u₀ u)
          (fun _ hwu₀ _ hrep => by
            simp only [Value.toBC] at hrep
            exact Env.retype_or_gated_m24a hv.inv.core.wellFormedAndLive.declsWf
              (Env.wrapCross_retype_or_rec hv.inv.core.wellFormedAndLive.declsWf
                hv.inv.hiddenWf hwu₀ hrep hv.view_hidden hv.view_unprot)) with hk | hg
      · exact hk
      · obtain ⟨-, -, -, hng⟩ := id hg
        exact hgap q R₁ S ℓ' β₀ β' σ_0 σ u u₀ hR₁ hSne hcr' hqpos hq'' hr hcur ⟨hβh, hsj⟩ hfull
          hng (hg.imp fun _ h => ⟨h.1, h.2.1⟩)
    · push Not at hsj
      exact Env.FksAt.of_frozenUnhidden (by rw [hhid]; exact hβh) hsj.1 hsj.2
  · refine ⟨fun _ hsub' _ => ?_, fun _ _ _ hout => absurd hout hcur⟩
    exfalso
    rcases hsub' with hhu | ⟨hout, -⟩
    · rw [hhid, hPr] at hhu
      obtain ⟨hβ₀h, hβ₀p⟩ := Finset.mem_sdiff.mp hhu
      have hβ₀h' : β₀ ∈ Ω.hidden := List.mem_toFinset.mp hβ₀h
      cases β' with
      | none =>
          have hcur₀ : ¬ Ω.OutsideCurFrame ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩ := by
            unfold Env.OutsideCurFrame at hcur ⊢
            rw [Env.curFrame_bindings_length_update, hqpos] at hcur
            exact hcur
          exact hβ₀p (Env.arlCrossed_deadView_prot_exitLive hv hπ hvis hrK hR hR₁ hcr' hcur₀
            hβ₀h')
      | some b =>
          have hleb := hwfL.toWellFormed.view_le_init hold
          by_cases hbl : b ∈ Γ.live
          · exact hβ₀p (Env.prot_of_liveLe hhw hbl hβ₀h' hleb)
          by_cases hbp : b ∈ Env.prot Γ Ω
          · exact hβ₀p (Env.prot_of_protLe hhw hbp hβ₀h' hleb)
          exact Env.WalkViolator.arlCrossed_notTop_exitLive hv hπ hvis hrK hR hR₁ hSne hcr'
            hβ₀h' hβ₀p hbl hbp
    · exact hcur hout


/-- **`Env.arlWrapCross_fks` for the WRAP of a crossed borrow `E` at `R_E` instead of `M`**
    (round m21): the same per-crossed-borrow argument (the retyping through
    `Env.arlCrossed_retype_exitLiveG` and `Env.wrapCross_retype_or_recE`, the gap with
    `Env.CrossLbWE` at `E`'s region), up to the outer gap `hgap`. -/
theorem Env.arlWrapCrossE_fks {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S' : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S' Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) {R_E S_E : PathElems} (hRE : R = R_E ++ S_E) {ℓE : LoanId}
    {β₀E : Lifetime} {βE : Option Lifetime} {σ0E σE : BC.Ty} {uE : Value}
    (hrE : Read v R_E (.mutBorrow ℓE β₀E βE σ0E σE uE)) {out : Value}
    (hwAll : Write root (Q ++ .loan :: .loan :: R_E)
      (.bot (some (.mutBorrow ℓE β₀E βE σ0E σE uE))
        (Value.mutBorrow ℓE β₀E βE σ0E σE uE).toBC) out)
    (hstep : Env.ExitWrapStep D Δ Γ Ω (Ω.update π.pos out))
    (hgap : ∀ (q : Path) (R₁ S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime)
        (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u u₀ : Value),
      R_E = R₁ ++ S → S ≠ [] → Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) →
      q.pos = π.pos → q.projs = Q ++ .loan :: .loan :: R₁ →
      EnvRead (Ω.update π.pos out) q (.mutBorrow ℓ' β₀ β' σ_0 σ u) →
      (Ω.update π.pos out).OutsideCurFrame q →
      (β₀ ∉ Ω.hidden ∧ (β₀ ∉ Γ.frozen ∨ ∃ a, β' = some a ∧ a ∉ Γ.frozen)) →
      ¬ HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ u σ →
      ¬ Env.DrCrossGated_wdr D Δ Γ Ω β' σ u₀ u →
      (∃ S₀, S = .deref :: S₀ ∧
        Env.CrossRecGap D Δ.toBC Γ Ω (Env.CrossLbWE βE) u₀.toBC (PathElems.toBCS S₀) σ) →
      Env.FksAt D Δ Γ (Ω.update π.pos out) q β₀ β' σ u) :
    Env.ArlWrapCrossObl D Δ Γ Ω π Q v R_E out := by
  intro q R₁ S ℓ' β₀ β' σ_0 σ u u₀ hR₁ hSne hcr' hqpos hq'' hr
  have hRR : R = R₁ ++ (S ++ S_E) := by rw [hRE, hR₁, List.append_assoc]
  have hSne' : S ++ S_E ≠ [] := by simp [hSne]
  have hR_E : v.StructAlong R_E := (Value.StructAlong.split_fw (hRE ▸ hR) hrE).1
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  obtain ⟨-, -, -, -, -, hhid, hanc, -⟩ := hstep.facts hv.inv.toCore hv.pre
  have hPr : Env.prot Γ (Ω.update π.pos out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [hanc]
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hv.get]
  have hold : EnvRead Ω q (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) := by
    obtain ⟨qp, qs⟩ := q
    simp only at hqpos hq''
    subst hqpos hq''
    exact .base hl (hrK.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨v, rfl, hcr'⟩⟩))
  by_cases hcur : (Ω.update π.pos out).OutsideCurFrame q
  · by_cases hfull : HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ u σ
    · exact Env.FksAt.of_full_crw hfull
    by_cases hβh : β₀ ∈ Ω.hidden
    · exact Env.FksAt.of_hiddenProt (by rw [hhid]; exact hβh) (by
        rw [hPr]
        exact hv.arlCrossed_hiddenInit_prot_exitLive hπ hvis hrK hR hRR hSne' hcr' hβh)
    by_cases hsj : β₀ ∉ Γ.frozen ∨ ∃ a, β' = some a ∧ a ∉ Γ.frozen
    · rcases Env.arlCrossed_retype_exitLiveG hv hrE hrK hR_E hR₁ hSne hcr' hwAll hqpos hq''
          hr hhid hanc (G := fun S₀ =>
            Env.CrossRecGap D Δ.toBC Γ Ω (Env.CrossLbWE βE) u₀.toBC (PathElems.toBCS S₀) σ
            ∧ ¬ Env.DrCrossGated_wdr D Δ Γ Ω β' σ u₀ u)
          (fun _ hwu₀ _ hrep => by
            simp only [Value.toBC] at hrep
            exact Env.retype_or_gated_m24a hv.inv.core.wellFormedAndLive.declsWf
              (Env.wrapCross_retype_or_recE hv.inv.core.wellFormedAndLive.declsWf hwu₀ hrep))
          with hk | hg
      · exact hk
      · obtain ⟨-, -, -, hng⟩ := id hg
        exact hgap q R₁ S ℓ' β₀ β' σ_0 σ u u₀ hR₁ hSne hcr' hqpos hq'' hr hcur ⟨hβh, hsj⟩ hfull
          hng (hg.imp fun _ h => ⟨h.1, h.2.1⟩)
    · push Not at hsj
      exact Env.FksAt.of_frozenUnhidden (by rw [hhid]; exact hβh) hsj.1 hsj.2
  · refine ⟨fun _ hsub' _ => ?_, fun _ _ _ hout => absurd hout hcur⟩
    exfalso
    rcases hsub' with hhu | ⟨hout, -⟩
    · rw [hhid, hPr] at hhu
      obtain ⟨hβ₀h, hβ₀p⟩ := Finset.mem_sdiff.mp hhu
      have hβ₀h' : β₀ ∈ Ω.hidden := List.mem_toFinset.mp hβ₀h
      cases β' with
      | none =>
          have hcur₀ : ¬ Ω.OutsideCurFrame ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩ := by
            unfold Env.OutsideCurFrame at hcur ⊢
            rw [Env.curFrame_bindings_length_update, hqpos] at hcur
            exact hcur
          exact hβ₀p (Env.arlCrossed_deadView_prot_exitLive hv hπ hvis hrK hR hRR hcr' hcur₀
            hβ₀h')
      | some b =>
          have hleb := hwfL.toWellFormed.view_le_init hold
          by_cases hbl : b ∈ Γ.live
          · exact hβ₀p (Env.prot_of_liveLe hhw hbl hβ₀h' hleb)
          by_cases hbp : b ∈ Env.prot Γ Ω
          · exact hβ₀p (Env.prot_of_protLe hhw hbp hβ₀h' hleb)
          exact Env.WalkViolator.arlCrossed_notTop_exitLive hv hπ hvis hrK hR hRR hSne' hcr'
            hβ₀h' hβ₀p hbl hbp
    · exact hcur hout

/-- **Structural descent of a trans-free subtyping, with the node at the escape** (round 15,
    `BC.SubtypeTF.structAt_descend_arlCases` returning, at the first node of the target without a
    structural head, the source's node there and its subtyping). -/
theorem BC.SubtypeTF.structAt_descend_node_lr {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} :
    ∀ {σ P s}, BC.Ty.StructAt σ P s → ∀ {Α : BC.LftSet} {τ : BC.Ty},
      BC.SubtypeTF D Δ Γ Α σ τ →
      (∃ t Α', BC.Ty.StructAt τ P t ∧ BC.SubtypeTF D Δ Γ Α' s t) ∨
      (∃ P₁ P₂ τ₁ s₁ Α₁, P = P₁ ++ P₂ ∧ P₂ ≠ [] ∧ BC.Ty.StructAt τ P₁ τ₁ ∧
        ¬ τ₁.StructHead ∧ BC.Ty.StructAt σ P₁ s₁ ∧ BC.SubtypeTF D Δ Γ Α₁ s₁ τ₁) ∨
      (∃ (P₁ P₂ : BC.PathElems) (β : Option Lifetime) (τ'_p τ'_c : BC.Ty),
        P = P₁ ++ .deref :: P₂ ∧ BC.Ty.StructAt τ P₁ (.mutBorrow β τ'_p τ'_c) ∧
        BC.LftDead Γ β) := by
  intro σ P s hσ
  induction hσ with
  | nil =>
      intro Α τ h
      exact .inl ⟨τ, Α, .nil, h⟩
  | @box σ₀ s P _ ih =>
      intro Α τ h
      by_cases hτ : τ.StructHead
      · cases h with
        | refl he =>
            subst he
            rcases ih (Α := Α) (.refl rfl) with ⟨t, Α', ht, hst⟩ |
                ⟨P₁, P₂, τ₁, s₁, Α₁, hP, hne, ht, hn, hs₁, hsub₁⟩ |
                ⟨P₁, P₂, β, τ'_p, τ'_c, hP, ht, hd⟩
            · exact .inl ⟨t, Α', .box ht, hst⟩
            · exact .inr (.inl ⟨.deref :: P₁, P₂, τ₁, s₁, Α₁, by rw [hP]; rfl,
                hne, .box ht, hn, .box hs₁, hsub₁⟩)
            · exact .inr (.inr ⟨.deref :: P₁, P₂, β, τ'_p, τ'_c, by rw [hP]; rfl, .box ht, hd⟩)
        | box h0 h1 hc =>
            cases h0
            cases h1
            rcases ih hc with ⟨t, Α', ht, hst⟩ | ⟨P₁, P₂, τ₁, s₁, Α₁, hP, hne, ht, hn, hs₁, hsub₁⟩ |
                ⟨P₁, P₂, β, τ'_p, τ'_c, hP, ht, hd⟩
            · exact .inl ⟨t, Α', .box ht, hst⟩
            · exact .inr (.inl ⟨.deref :: P₁, P₂, τ₁, s₁, Α₁, by rw [hP]; rfl,
                hne, .box ht, hn, .box hs₁, hsub₁⟩)
            · exact .inr (.inr ⟨.deref :: P₁, P₂, β, τ'_p, τ'_c, by rw [hP]; rfl, .box ht, hd⟩)
        | mutBorrowDeadRight _ _ _ _ hc => exact absurd hc.toShape (by simp [BC.Ty.shape])
        | literalValue | symbolicElim | symbolicSubtype | ifThenElse | shrBorrow | mutLoan
          | shrLoan | resLoan | resBorrow | resLoanRight | resBorrowRight | bot
          | mutLoanRightForget | mutLoanRight | shrLoanRight | adt | consAdt | adtStructAdt
          | fnPtr | shrBorrowDeadRight =>
            subst_vars
            exact (hτ : False).elim
        | symbolicLeft | mutBorrow | resLoanLeft | resBorrowLeft | shrLoanSubsumed | tuple
          | mutLoanDeadLeft | shrLoanDeadLeft | cons | adtStruct =>
            simp only [reduceCtorEq] at *
      · exact .inr (.inl ⟨[], .deref :: P, τ, _, Α, rfl, List.cons_ne_nil _ _, .nil, hτ, .nil, h⟩)
  | @tuple σs i σ₀ s P hget _ ih =>
      intro Α τ h
      by_cases hτ : τ.StructHead
      · cases h with
        | refl he =>
            subst he
            rcases ih (Α := Α) (.refl rfl) with ⟨t, Α', ht, hst⟩ |
                ⟨P₁, P₂, τ₁, s₁, Α₁, hP, hne, ht, hn, hs₁, hsub₁⟩ |
                ⟨P₁, P₂, β, τ'_p, τ'_c, hP, ht, hd⟩
            · exact .inl ⟨t, Α', .tuple hget ht, hst⟩
            · exact .inr (.inl ⟨.field i :: P₁, P₂, τ₁, s₁, Α₁, by rw [hP]; rfl,
                hne, .tuple hget ht, hn, .tuple hget hs₁, hsub₁⟩)
            · exact .inr (.inr ⟨.field i :: P₁, P₂, β, τ'_p, τ'_c, by rw [hP]; rfl, .tuple hget ht, hd⟩)
        | tuple h0 h1 hlen hall =>
            cases h0
            cases h1
            have hi : i < σs.length := (List.getElem?_eq_some_iff.mp hget).1
            have e₀ : σs[i] = σ₀ := (List.getElem?_eq_some_iff.mp hget).2
            have h₁ := hall i hi
            rw [e₀] at h₁
            have hget' := List.getElem?_eq_getElem (hlen ▸ hi)
            rcases ih h₁ with ⟨t, Α', ht, hst⟩ | ⟨P₁, P₂, τ₁, s₁, Α₁, hP, hne, ht, hn, hs₁, hsub₁⟩ |
                ⟨P₁, P₂, β, τ'_p, τ'_c, hP, ht, hd⟩
            · exact .inl ⟨t, Α', .tuple hget' ht, hst⟩
            · exact .inr (.inl ⟨.field i :: P₁, P₂, τ₁, s₁, Α₁, by rw [hP]; rfl,
                hne, .tuple hget' ht, hn, .tuple hget hs₁, hsub₁⟩)
            · exact .inr (.inr ⟨.field i :: P₁, P₂, β, τ'_p, τ'_c, by rw [hP]; rfl, .tuple hget' ht, hd⟩)
        | mutBorrowDeadRight _ _ _ _ hc => exact absurd hc.toShape (by simp [BC.Ty.shape])
        | literalValue | symbolicElim | symbolicSubtype | ifThenElse | shrBorrow | mutLoan
          | shrLoan | resLoan | resBorrow | resLoanRight | resBorrowRight | bot
          | mutLoanRightForget | mutLoanRight | shrLoanRight | adt | consAdt | adtStructAdt
          | fnPtr | shrBorrowDeadRight =>
            subst_vars
            exact (hτ : False).elim
        | symbolicLeft | mutBorrow | resLoanLeft | resBorrowLeft | shrLoanSubsumed | box
          | mutLoanDeadLeft | shrLoanDeadLeft | cons | adtStruct =>
            simp only [reduceCtorEq] at *
      · exact .inr (.inl ⟨[], .field i :: P, τ, _, Α, rfl, List.cons_ne_nil _ _, .nil, hτ, .nil, h⟩)
  | @cons T n τs υs k υ s P hget _ ih =>
      intro Α τ h
      by_cases hτ : τ.StructHead
      · cases h with
        | refl he =>
            subst he
            rcases ih (Α := Α) (.refl rfl) with ⟨t, Α', ht, hst⟩ |
                ⟨P₁, P₂, τ₁, s₁, Α₁, hP, hne, ht, hn, hs₁, hsub₁⟩ |
                ⟨P₁, P₂, β, τ'_p, τ'_c, hP, ht, hd⟩
            · exact .inl ⟨t, Α', .cons hget ht, hst⟩
            · exact .inr (.inl ⟨.field k :: P₁, P₂, τ₁, s₁, Α₁, by rw [hP]; rfl,
                hne, .cons hget ht, hn, .cons hget hs₁, hsub₁⟩)
            · exact .inr (.inr ⟨.field k :: P₁, P₂, β, τ'_p, τ'_c, by rw [hP]; rfl, .cons hget ht, hd⟩)
        | cons h0 h1 _ _ hlen hall _ =>
            cases h0
            cases h1
            have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
            have e₀ : υs[k] = υ := (List.getElem?_eq_some_iff.mp hget).2
            have h₁ := hall k hk
            rw [e₀] at h₁
            have hget' := List.getElem?_eq_getElem (hlen ▸ hk)
            rcases ih h₁ with ⟨t, Α', ht, hst⟩ | ⟨P₁, P₂, τ₁, s₁, Α₁, hP, hne, ht, hn, hs₁, hsub₁⟩ |
                ⟨P₁, P₂, β, τ'_p, τ'_c, hP, ht, hd⟩
            · exact .inl ⟨t, Α', .cons hget' ht, hst⟩
            · exact .inr (.inl ⟨.field k :: P₁, P₂, τ₁, s₁, Α₁, by rw [hP]; rfl,
                hne, .cons hget' ht, hn, .cons hget hs₁, hsub₁⟩)
            · exact .inr (.inr ⟨.field k :: P₁, P₂, β, τ'_p, τ'_c, by rw [hP]; rfl, .cons hget' ht, hd⟩)
        | mutBorrowDeadRight _ _ _ _ hc => exact absurd hc.toShape (by simp [BC.Ty.shape])
        | literalValue | symbolicElim | symbolicSubtype | ifThenElse | shrBorrow | mutLoan
          | shrLoan | resLoan | resBorrow | resLoanRight | resBorrowRight | bot
          | mutLoanRightForget | mutLoanRight | shrLoanRight | adt | consAdt | adtStructAdt
          | fnPtr | shrBorrowDeadRight =>
            subst_vars
            exact (hτ : False).elim
        | symbolicLeft | mutBorrow | resLoanLeft | resBorrowLeft | shrLoanSubsumed | box | tuple
          | mutLoanDeadLeft | shrLoanDeadLeft | adtStruct =>
            simp only [reduceCtorEq] at *
      · exact .inr (.inl ⟨[], .field k :: P, τ, _, Α, rfl, List.cons_ne_nil _ _, .nil, hτ, .nil, h⟩)
  | @mutBorrow α τ_p τ_c s P _ ih =>
      intro Α τ h
      by_cases hτ : τ.StructHead
      · cases h with
        | refl he =>
            subst he
            rcases ih (Α := Α) (.refl rfl) with ⟨t, Α', ht, hst⟩ |
                ⟨P₁, P₂, τ₁, s₁, Α₁, hP, hne, ht, hn, hs₁, hsub₁⟩ |
                ⟨P₁, P₂, β, τ'_p, τ'_c, hP, ht, hd⟩
            · exact .inl ⟨t, Α', .mutBorrow ht, hst⟩
            · exact .inr (.inl ⟨.deref :: P₁, P₂, τ₁, s₁, Α₁, by rw [hP]; rfl,
                hne, .mutBorrow ht, hn, .mutBorrow hs₁, hsub₁⟩)
            · exact .inr (.inr ⟨.deref :: P₁, P₂, β, τ'_p, τ'_c, by rw [hP]; rfl, .mutBorrow ht, hd⟩)
        | mutBorrow h0 h1 _ _ hcur _ =>
            simp only [BC.Ty.mutBorrow.injEq] at h0 h1
            obtain ⟨-, rfl, rfl⟩ := h0
            obtain ⟨-, rfl, rfl⟩ := h1
            rcases ih hcur with ⟨t, Α', ht, hst⟩ | ⟨P₁, P₂, τ₁, s₁, Α₁, hP, hne, ht, hn, hs₁, hsub₁⟩ |
                ⟨P₁, P₂, β, τ'_p, τ'_c, hP, ht, hd⟩
            · exact .inl ⟨t, Α', .mutBorrow ht, hst⟩
            · exact .inr (.inl ⟨.deref :: P₁, P₂, τ₁, s₁, Α₁, by rw [hP]; rfl,
                hne, .mutBorrow ht, hn, .mutBorrow hs₁, hsub₁⟩)
            · exact .inr (.inr ⟨.deref :: P₁, P₂, β, τ'_p, τ'_c, by rw [hP]; rfl, .mutBorrow ht, hd⟩)
        | mutBorrowDeadRight h1 hd _ _ _ =>
            subst h1
            exact .inr (.inr ⟨[], P, _, _, _, rfl, .nil, hd⟩)
        | literalValue | symbolicElim | symbolicSubtype | ifThenElse | shrBorrow | mutLoan
          | shrLoan | resLoan | resBorrow | resLoanRight | resBorrowRight | bot
          | mutLoanRightForget | mutLoanRight | shrLoanRight | adt | consAdt | adtStructAdt
          | fnPtr | shrBorrowDeadRight =>
            subst_vars
            exact (hτ : False).elim
        | symbolicLeft | resLoanLeft | resBorrowLeft | shrLoanSubsumed | box | tuple
          | mutLoanDeadLeft | shrLoanDeadLeft | cons | adtStruct =>
            simp only [reduceCtorEq] at *
      · exact .inr (.inl ⟨[], .deref :: P, τ, _, Α, rfl, List.cons_ne_nil _ _, .nil, hτ, .nil, h⟩)

/-- **A structural head below a reserved-loan type** (trans-free, round 15): only the folded
    Subtype-ReservedLoan-Dead-Right (`resLoanRight`) reaches it — the reservation `a` is dead and
    the head is below the mutable-loan type `⌊b mut f⌋` of the reserved loan's future type. So a
    reserved-loan type on `M`'s image path behaves as the mutable-loan type of ARL-NS-LOAN. -/
theorem BC.SubtypeTF.structHead_resLoan_inv_lr {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {s : BC.Ty} {a b : Option Lifetime} {p c f : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α s (.resLoan a p c b f)) (hs : s.StructHead) :
    BC.LftDead Γ a ∧ BC.SubtypeTF D Δ Γ Α s (.mutLoan b f) := by
  cases h with
  | refl he =>
      subst he
      exact (hs : False).elim
  | resLoanRight h1 hd _ _ hsub _ _ =>
      simp only [BC.Ty.resLoan.injEq] at h1
      obtain ⟨e1, rfl, rfl, e2, rfl⟩ := h1
      have e1' := congrArg BC.LftVar.toFree? e1
      have e2' := congrArg BC.LftVar.toFree? e2
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at e1' e2'
      subst e1' e2'
      exact ⟨hd, hsub⟩
  | literalValue | symbolicElim | symbolicSubtype | ifThenElse | symbolicLeft | shrBorrow
    | mutLoan | shrLoan | resLoan | resBorrow | resLoanLeft | resBorrowLeft | shrLoanSubsumed
    | mutLoanDeadLeft | shrLoanDeadLeft | adt | adtStruct | adtStructAdt | fnPtr =>
      subst_vars
      exact (hs : False).elim
  | mutBorrow | resBorrowRight | box | tuple | bot | mutLoanRightForget | mutLoanRight
    | shrLoanRight | cons | consAdt | mutBorrowDeadRight | shrBorrowDeadRight =>
      simp only [reduceCtorEq] at *

/-- **Residue ARL-NORM-CROSS** of the ActNORM of `M` through `u` (`Env.exitLiveWalk_arlNormFull`):
    the obligation of the step that reads a mutable borrow `M_i` crossed by `M`'s path `R` in
    the given-back value `v` (at a strict prefix `R₁`). Everything else of the step (the re-check
    in the congruence outcome through the crossed currents, `BC.SubtypeTF.structPath_inv`; the
    NORM leaf at the dead region; the step's premises; `M`'s own kill-step) is mechanized in
    `Env.exitLiveWalk_arlNormFull` for any `R`.

    TODO(selfref) KI-d, residue **ARL-NORM-CROSS** (`reports/bc3-w3-i3i5.md` §I5.0, §I5.1;
    `reports/bc3-w3-r10.md` §6). Verdict UNKNOWN as stated:
    * (A), the RightForget forgettability of the new content, is **gone** (round 21, R27.35):
      ActNORM is entered only with the re-check in `Γ^Ω` (the RightForget at a live `β` goes to
      WRAP-V, at a dead `β` it is the congruence, `BC.LftCtx.kill_eq_of_dead`), so the step's
      re-check is always Subtype-MutableLoan (`Env.exitLiveWalk_arlNormFull`'s `hle`, `hsv`);
    * (B) the fresh kill-steps (`Env.FksAt`) of each crossed `M_i` after the NORM (its content's BC
      view changed), **narrowed** (round 11): the caller (`Env.exitLiveWalk_arlNormFull`) proves
      the current-frame cases with a live view or a protected hidden view (clause (i) vacuous:
      `α₀_i` is above the view, `Env.prot_of_liveLe`, `Env.prot_of_protLe`; clause (ii) needs an
      outer frame); round 12: also a current-frame dead view `none` (`Env.ExitDeadPinned`
      protects `α₀_i`: `M_i`'s path is a pin path pinnable for any lifetimes,
      `Env.arlCrossed_deadView_prot_exitLive`). Left here (`hres`): an outer frame (clause (ii)
      UNKNOWN, the arrival door of B20, closed for the dead image, `reports/bc3-w3-r11.md` §2).
      Round 28: a current-frame view neither live nor protected is hidden (C10,
      `Env.WellFormedAndLive.viewLiveOrHidden_exitLive`), so `M_i` would be a violator above `M`,
      excluded by the topmost choice (`Env.WalkViolator.top`,
      `Env.WalkViolator.arlCrossed_notTop_exitLive`): the caller proves every current-frame `M_i`.
      Round 15: (B) assumes `M_i` **lacks its full form** at the target (with it,
      `Env.FksAt.of_full_crw` closes it in the caller). Left: the outer frame only.
      Round m10 (`reports/bc3-w4-m10.md`): the caller (`Env.exitLiveWalk_arlNormCore`) also proves
      the outer `M_i` with a hidden initial lifetime (protected,
      `Env.WalkViolator.arlCrossed_hiddenInit_prot_exitLive`) and those with an unhidden frozen
      initial lifetime and a frozen view (`Env.FksAt.of_frozenUnhidden`). Left: an unhidden `β₀`
      with `β₀` or the view not frozen (G-out, the arrival door), UNKNOWN.
      Round m12 (`reports/bc3-w4-m12.md` §1): and every such `M_i` whose typings all survive the
      normalization of `M` (`Env.arlCrossed_retype_exitLive` with `Env.normCross_retype_or_gap`);
      left only under `Env.CrossNormGap` (a non-structural node of the promise at a strict
      prefix of `M`'s position or a non-`⊥` one at it, a mutable borrow crossed where the promise
      has one too, or a promise node `&b mut` at `M` with `b` hidden, unprotected, `b ≤ view(M)`).
      Round m14: a `⊥` of the promise above `M`'s position is no longer a gap unless a mutable
      borrow is crossed between them (`BC.SubtypeTF.normMB_keep`: the normed subtree stays
      forgettable, `BC.Forgettable.replaceAt_noMut_arlShapes` with
      `BC.Forgettable.mutBorrow_none_arlShapes`).
      Round m13/m14: the last row additionally carries the promise tie: `τ_f`'s image
      `&b' mut (A_f | C_f)` at the crossed borrow with `A_f ≤ σ` in `Γ^Ω`, and `Env.ArlTieOpen`
      (`Env.crossNorm_tie`, from the caller's congruence re-check `hsv`: a non-structural node
      of `τ_f` above it contradicts `M`'s structural image, a Dead-Right crossing is excluded by
      the caller's `hDR`; an empty region of `A_f` at `b`'s position is excluded,
      `BC.LftLe.not_le_none`; a non-structural node of `A_f` above it, `BC.SubtypeTF.mbTarget_src`).
      That leaves a mutable borrow of `σ` above `b`'s position (`Env.ArlTieOpen`).
      Round m15 (`reports/bc3-w4-m15.md`): the keep is the derivation-induction keep
      `BC.KeepCkr.keep` with `BC.KeepCkr.norm` (`Env.normCross_retype_or_rec`); the crossing rows
      and the non-structural promise row are gone. (B) is left only under `Env.CrossRecGap` with
      `Env.CrossLbN`: the WRAP failure (`Env.CrossLbW`: a hidden, unprotected `b ≤ view(M)` as the
      region of a mutable-borrow type at a covariant position of `σ` or of a crossed promise), or
      at a dead such type, a hidden, unprotected member below `view(M)` of the index's filter
      (the index is non-empty only below a shared loan of the target). Verdict: UNKNOWN.
      Round m16: as D2 (2), through `Env.tgtFail_tie_rest` / `Env.srcFail_tie_rest` with
      `Env.crossNorm_tie`: left under `Env.CrossTgtRest`, the index failure
      (`Env.CrossLbNIdx`) at a covariant position of `σ`, or `Env.CrossSrcRest`. Verdict:
      UNKNOWN.
      Round m26 (`reports/bc3-w4-m26.md`): the keep switches to Dead-Right at a target mutable
      borrow dead in its context when the old crossed node is forgettable (`BC.KeepCkr.ks_step`); the
      gap's covariant positions now pass only target borrows not dead in `Γ^Ω` (`Env.LivePm`), and
      the switch's failure is the new labelled disjunct `BC.SrcNFOf` (a crossed borrow of the
      content not forgettable in a kill descendant) — FALSE at crate O3S's BC-reachable type
      configuration (kernel-checked: the new content untyped after the NORM / WRAP).
      Round m26: gap narrowed by the keep's Dead-Right switch (`Env.LivePm`; new disjunct
      `BC.SrcNFOf`, FALSE at crate O3S, `reports/bc3-w4-m26.md`). Round m24a
      (`reports/bc3-w4-m24a.md`): every crossed-borrow obligation also assumes the borrow
      is **outside the good-header gate** (`¬ Env.DrCrossGated_wdr`): inside it the caller retypes
      the borrow (`Env.retype_or_gated_m24a`, w3's `Value.DrCrossGood_m19w3.hasType`).
    * **Widened in round 11** (`himg : Env.ArlMBImg img …`): besides the MB image
      `&b mut (τ'_p | τ'_c)` this residue now also receives the **reserved-borrow image**
      `res(a', τ'_c, b, τ'_p)` at `M`'s position with `R ≠ []` (previously sent to the
      non-structural branch by `Env.arlImage_cases`); round 12: also with `R = []`, `τ_f` itself
      that type (`Env.ArlTopOK`; no crossing there, (B) vacuous). Verdict for that image: the same as for the
      MB image, UNKNOWN as stated with the sub-verdicts (A)/(B) above. Argument: neither
      conclusion mentions `img`; the intended proofs of (A) and (B) use `img` only through the
      dead region `b` (`hb`) and the MB type below the image, which `himg.inv` (only
      Subtype-ReservedBorrow-Right reaches a reserved-borrow type from a mutable-borrow type,
      `BC.SubtypeTF.resBorrow_img_arlCases`) gives uniformly. Not crated separately.
    Round m137A: checked — the conclusion is the crossed borrows' fresh kill-steps (the walk's
    `Env.FksFresh`), not a removed step clause; unchanged.
    **Round m146D (round R1 of `reports/bc3-wI-m143.md`): a theorem under the unproved fact OSV**
    (former open residue #15). The crossed borrow `q` is at the violator's binding and outside the
    current frame, so the violator is an outer-frame violator of walk branch (b), excluded by OSV
    (`Env.WalkViolator.not_outer_arlStruct_m146D`; OSV is the row
    `outerStruct_m146D` (deleted in round m151D: OSV now comes from the stored conjunct `outer_anchor`) at the exit pass's start, kept along the pass). The
    premises the former residue carried for its proof (`hnpd`, the image `hst` / `himg` / `hb`,
    `M`'s full form `hfull`) are no longer read and are dropped. -/
theorem Env.exitLiveWalk_arlNormCross {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) :
    (∀ (v' out : Value) (q : Path) (R₁ S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime)
        (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u u₀ : Value),
      Write v R (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) v' →
      Write root Q ((Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).actSet
        (.fakeMutLoan γ v')) out →
      R = R₁ ++ S → S ≠ [] → Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) →
      q.pos = π.pos → q.projs = Q ++ .loan :: .loan :: R₁ →
      EnvRead (Ω.update π.pos out) q (.mutBorrow ℓ' β₀ β' σ_0 σ u) →
      (Ω.update π.pos out).OutsideCurFrame q →
        (β₀ ∉ Ω.hidden ∧ (β₀ ∉ Γ.frozen ∨ ∃ a, β' = some a ∧ a ∉ Γ.frozen)) →
      ¬ HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ u σ →
      ¬ Env.DrCrossGated_wdr D Δ Γ Ω β' σ u₀ u →
      (∃ S₀, S = .deref :: S₀ ∧
        (Env.CrossTgtRest D Γ Ω α σ ∨
          BC.TgtFailQOf D (Env.LivePm Γ Ω) (Env.hctx Γ Ω) (Env.CrossLbNIdx Γ Ω α) σ ∨
          Env.CrossSrcRest D Γ Ω α (Env.CrossLbNIdx Γ Ω α) u₀.toBC (PathElems.toBCS S₀) ∨
            Env.SrcNFRest D Δ Γ Ω (Env.CrossLbN Γ Ω α) u₀ S₀)) →
      Env.FksAt D Δ Γ (Ω.update π.pos out) q β₀ β' σ u) := by
  rintro v' out q R₁ S ℓ' β₀ β' σ_0 σ u u₀ - - - - - hqpos - - hout
  exact absurd (by
    have h := Env.OutsideCurFrame.of_update_m146D hout
    unfold Env.OutsideCurFrame at h ⊢
    rw [← hqpos]
    exact h) (hv.not_outer_arlStruct_m146D hπ hvis hrK hR)

/-- **ActNORM of `M` through `u`, given the rebuilt re-check** (the step of
    `Env.exitLiveWalk_arlNormFull`, round 25: split so that the re-check `hre` of `u` after the
    NORM is an input — `Env.exitLiveWalk_arlNormFull` rebuilds it along a structural image,
    `Env.exitLiveWalk_arlLoanNorm` through loan types): one `Env.ActNormStep` at `u`, content
    path `.loan :: R`, second outcome; `M`'s fresh kill-step is `hfull`, a crossed mutable
    borrow's is `hcross` (the shape of ARL-NORM-CROSS). -/
theorem Env.exitLiveWalk_arlNormCore {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hQs : root.FoldedSpineAlong Q)
    (hvx : root.VisibleAlong Q ∨ (∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) ∨
      ¬ Ω.OutsideCurFrame π)
    (hcrossH : Ω.curFrame.bindings.length ≤ π.pos →
      Env.NormCrossHAt_m105A D Δ Ω (.fakeMutLoan γ v) (.loan :: R)
        (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) (Env.hctx Γ.thaw Ω))
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R)
    (hre : ∀ v', Write v R (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) v' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (Value.fakeMutLoan γ v').toBC (.mutLoan β τ_f))
    (hfull : HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p)
    (hcross : (∀ (v' out : Value) (q : Path) (R₁ S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime)
          (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u u₀ : Value),
        Write v R (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) v' →
        Write root Q ((Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).actSet
          (.fakeMutLoan γ v')) out →
        R = R₁ ++ S → S ≠ [] → Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) →
        q.pos = π.pos → q.projs = Q ++ .loan :: .loan :: R₁ →
        EnvRead (Ω.update π.pos out) q (.mutBorrow ℓ' β₀ β' σ_0 σ u) →
        (Ω.update π.pos out).OutsideCurFrame q →
        (β₀ ∉ Ω.hidden ∧ (β₀ ∉ Γ.frozen ∨ ∃ a, β' = some a ∧ a ∉ Γ.frozen)) →
        ¬ HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ u σ →
        ¬ Env.DrCrossGated_wdr D Δ Γ Ω β' σ u₀ u →
        (∃ S₀, S = .deref :: S₀ ∧
          Env.CrossRecGap D Δ.toBC Γ Ω (Env.CrossLbN Γ Ω α) u₀.toBC (PathElems.toBCS S₀) σ) →
        Env.FksAt D Δ Γ (Ω.update π.pos out) q β₀ β' σ u)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  -- `M` in the given-back value
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ (List.mem_of_getElem? hget))
    hQs
  have hwfK₀ := hwfK
  obtain ⟨-, -, hwfc, -⟩ := hwfK₀
  have hcP : (Value.fakeMutLoan γ v).LoanSpineAlong false (.loan :: R) :=
    Value.StructAlong.loanSpine R hR
  have hrc : Read (.fakeMutLoan γ v) (.loan :: R) (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) :=
    Read.cons_iff.mpr ⟨v, rfl, hrM⟩
  have hnwf : (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (.fakeMutLoan γ v)
        (.loan :: R)) :=
    Value.WellFormed.read_at_spine hrc hwfc (Value.LoanSpineAlong.foldedSpine _ hcP)
  have hwM : (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC :=
    (hnwf.weak hD).toBCWF
  simp only [Value.toBC] at hwM
  have hwτp : τ_p.WellFormed D Δ.toBC := (BC.Ty.WellFormed.mutBorrow_iff.mp hwM).2.1
  obtain ⟨v', hwv⟩ := read_write_exists hrM (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
  have hre := hre v' hwv
  -- the step
  have hwP : Write (.fakeMutLoan γ v) (.loan :: R) (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
      (.fakeMutLoan γ v') := .fakeMutLoan rfl rfl rfl hwv
  obtain ⟨out, hwK⟩ := read_write_exists hrK
    ((Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).actSet (.fakeMutLoan γ v'))
  have hstep : Env.ActNormStep D Δ Γ π.pos Ω (Ω.update π.pos out) :=
    ⟨x, root, out, Q, _, _, _, _, .loan :: R, ℓ, α₀, some α, τ_p_0, τ_p, w, hget, hQs, hrK, hwK,
      rfl, rfl, hwfK, hcP, hrc, hwP,
      fun P' S y hPS hy _ a ha => (Value.fakeMutLoan_struct_hardInit hR hrM P' S y hPS hy a ha).elim,
      hnwf, hre, ⟨fun ho => ⟨hfull,
        fun P' S y hPS _ hy => Finset.eq_empty_of_forall_notMem fun a ha =>
          (Value.fakeMutLoan_struct_hardInit hR hrM P' S y hPS hy a ha).elim, hcrossH ho,
          hv.actCrossKept_outer_m209C hπ hrK hR (by
            rcases hvx with h | h | h
            · exact .of_or (.inl h)
            · exact .of_or (.inr h)
            · exact absurd ho h) ho _ _⟩,
        hv.crossNonSubjCur_m233A (S₁ := []) (by rw [hπ]; simp)⟩, rfl⟩
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK rfl rfl hrc hwP
  rw [← hπ] at hrAll hwAll
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hwE : EnvWrite Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) (Ω.update π.pos out) :=
    .base hl hwAll rfl
  have hrE : EnvRead Ω π (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := .base hl hrAll
  have hK : Env.hctx Γ (Ω.update π.pos out) = Env.hctx Γ Ω :=
    EnvWrite.hctx_eq hwE hrE (by simp [Value.folds])
  have hch : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω (Ω.update π.pos out) :=
    .single ⟨π.pos, .inr (.inr (.inl hstep))⟩
  obtain ⟨hpos, -, -⟩ := Env.exitCascade_pos hch hv.inv.toCore hv.pre
  have hP : Env.prot Γ (Ω.update π.pos out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [hpos.anchors]
  have hch₁ : ∀ a, Env.chain (Ω.update π.pos out) a = Env.chain Ω a :=
    Env.chain_congr_perm (fun z => by rw [hpos.hidden]) fun q => by rw [hpos.anchors]
  have hget₁ : (Ω.update π.pos out).bindings[π.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π.pos out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hl₁ : (Ω.update π.pos out).lookup π.pos = some out := by simp [Env.lookup, hget₁]
  refine ⟨_, hch, fun S hS => ?_, .inr (.inl ⟨fun q ℓ' β₀ β' σ_0 σ u hr hnk => ?_, π, x, out, ℓ,
    α₀, τ_p_0, τ_p, w, hget₁, Write.readback hwAll, Write.pinAlong hwAll hv.pinAlong, ?_,
    .inl ⟨hpos.hidden ▸ hv.init_hidden, hP ▸ hv.init_unprot, fun hi => ?_⟩⟩)⟩
  · have hAn : ∀ p, p ∈ (Ω.update π.pos out).anchors ↔ p ∈ Ω.anchors := fun p => by
      rw [hpos.anchors]
    exact hS.of_sameChildren hl hrAll hv.pinAlong hwE (fun e => (Value.childAt_mutBorrow_view e).symm)
      (fun e => by
        cases e with
        | deref => rfl
        | var | loan | cycle | bot | field _ | ifThenElse => rfl)
      (fun e => by
        cases e with
        | deref => rfl
        | var | loan | cycle | bot | field _ | ifThenElse => rfl)
      (fun _ _ _ _ _ _ he => by simp at he) (fun _ _ _ _ _ _ he => by cases he) hK
      hpos.hidden (Env.prot_congr_perm rfl hAn)
  · by_cases hqπ : q = π
    · subst hqπ
      have he := hr.det (.base hl₁ (Write.readback hwAll))
      simp only [Value.mutBorrow.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      refine ⟨fun _ _ _ => ⟨fun _ => ?_, fun h => absurd rfl h⟩, fun a ha => by cases ha⟩
      rw [hK]
      exact hfull
    · obtain ⟨-, S, S', hSne, hproj, hq'⟩ := EnvWrite.mutBorrow_kept_or_below hwE hl hrAll
        (fun e => Value.childAt_mutBorrow_view e) hπ hrK
        (Value.actStored_contentContainer (u := .activatedResLoan a τ_p₁ τ_c₁ β τ_f
          (.fakeMutLoan γ v)) rfl (.fakeMutLoan γ v)).1 hr hqπ hnk
      obtain ⟨hqpos, -, u₀, -, -, hold⟩ := EnvWrite.mutBorrow_notKept_above hwE hl hrAll
        (fun e => Value.childAt_mutBorrow_view e) hr hqπ hnk
      have hrq : Read root q.projs (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) := by
        cases hold with
        | base hl' hr' =>
            rw [hqpos, hl] at hl'
            cases hl'
            exact hr'
      rw [hq'] at hproj hrq
      rw [hπ, List.append_assoc, List.cons_append] at hproj
      have hSR := List.append_cancel_left hproj
      simp only [List.cons.injEq] at hSR
      obtain ⟨-, hSR⟩ := hSR
      cases S' with
      | nil =>
          obtain ⟨y, hy, hyr⟩ := hrq.split
          cases Read.det hy hrK
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hyr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases Read.det hcr (.base rfl rfl)
      | cons e₁ R₁ =>
          simp only [List.cons_append, List.cons.injEq] at hSR
          obtain ⟨rfl, hR₁⟩ := hSR
          obtain ⟨y, hy, hyr⟩ := hrq.split
          cases Read.det hy hrK
          obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hyr
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨c', hc', hcr'⟩ := Read.cons_iff.mp hcr
          simp only [Value.childAt, Option.some.injEq] at hc'
          subst hc'
          rcases hvx with hvis | hnc | hcurπ
          rotate_left
          · exact (hnc R₁ S hR₁ hSne _ _ _ _ _ _ hcr').elim
          · /- round m233A (CUR-3): a current-frame violator, any `Q`: the crossed borrow's
               clauses are vacuous (`Env.WalkViolator.crossed_fksAt_m230I`) -/
            obtain ⟨qp, qs⟩ := q
            simp only at hqpos hq'
            subst hqpos hq'
            exact hv.crossed_fksAt_m230I (P₁ := Q ++ .loan :: .loan :: R₁) (S := S)
              (by rw [hπ, hR₁]; simp) hSne hrq hcurπ hpos.hidden hP
              Env.OutsideCurFrame.of_update_m146D
              (Env.InsideFoldedHidingChain.transport (fun η hη => by rw [hch₁]; exact hη)
                (hpos.hide _)) σ u
          by_cases hcur : (Ω.update π.pos out).OutsideCurFrame q
          · -- a crossed mutable borrow above `M` in an outer frame: with its full form,
            -- `Env.FksAt.of_full_crw`; otherwise residue ARL-NORM-CROSS (B)
            by_cases hfullᵢ : HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ u σ
            · exact Env.FksAt.of_full_crw hfullᵢ
            by_cases hβh : β₀ ∈ Ω.hidden
            · exact Env.FksAt.of_hiddenProt (by rw [hpos.hidden]; exact hβh) (by
                rw [hP]
                exact hv.arlCrossed_hiddenInit_prot_exitLive hπ hvis hrK hR hR₁ hSne hcr' hβh)
            by_cases hsj : β₀ ∉ Γ.frozen ∨ ∃ a, β' = some a ∧ a ∉ Γ.frozen
            · rcases Env.arlCrossed_retype_exitLive hv hπ hrK hR hR₁ hSne hcr'
                  (by rw [← hπ]; exact hwAll) hqpos hq' hr hpos.hidden hpos.anchors
                  (G := fun S₀ =>
                    Env.CrossRecGap D Δ.toBC Γ Ω (Env.CrossLbN Γ Ω α) u₀.toBC (PathElems.toBCS S₀) σ
                    ∧ ¬ Env.DrCrossGated_wdr D Δ Γ Ω β' σ u₀ u)
                  (fun _ hwu₀ _ hrep => by
                    simp only [Value.toBC] at hrep
                    exact Env.retype_or_gated_m24a hD (Env.normCross_retype_or_rec hD
                      hv.inv.hiddenWf hwu₀ hrep hfull hv.view_hidden hv.view_unprot)) with hk | hgap
              · exact hk
              · obtain ⟨-, -, -, hng⟩ := id hgap
                exact hcross v' out q R₁ S ℓ' β₀ β' σ_0 σ u u₀ hwv hwK hR₁ hSne hcr' hqpos hq'
                  hr hcur ⟨hβh, hsj⟩ hfullᵢ hng (hgap.imp fun _ h => ⟨h.1, h.2.1⟩)
            · push Not at hsj
              exact Env.FksAt.of_frozenUnhidden (by rw [hpos.hidden]; exact hβh) hsj.1 hsj.2
          · /- a current-frame crossed borrow: not a subject (its hidden initial lifetime is
               protected: `Env.arlCrossed_deadView_prot_exitLive` for a dead view; above a live or
               protected view, `Env.prot_of_liveLe`/`prot_of_protLe`), or, with a view neither
               live nor protected, a violator above `M` (`Env.WalkViolator.arlCrossed_notTop_exitLive`,
               round 28) -/
            refine ⟨fun _ hsub _ => ?_, fun _ _ _ hout => absurd hout hcur⟩
            exfalso
            rcases hsub with hhu | ⟨hout, -⟩
            · rw [hpos.hidden, hP] at hhu
              obtain ⟨hβ₀h, hβ₀p⟩ := Finset.mem_sdiff.mp hhu
              have hβ₀h' : β₀ ∈ Ω.hidden := List.mem_toFinset.mp hβ₀h
              cases β' with
              | none =>
                  have hcur₀ : ¬ Ω.OutsideCurFrame ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩ := by
                    unfold Env.OutsideCurFrame at hcur ⊢
                    rw [Env.curFrame_bindings_length_update, hqpos] at hcur
                    exact hcur
                  exact hβ₀p (Env.arlCrossed_deadView_prot_exitLive hv hπ hvis hrK hR hR₁ hcr'
                    hcur₀ hβ₀h')
              | some b =>
                  have hle := hwfL.toWellFormed.view_le_init hold
                  by_cases hbl : b ∈ Γ.live
                  · exact hβ₀p (Env.prot_of_liveLe hhw hbl hβ₀h' hle)
                  by_cases hbp : b ∈ Env.prot Γ Ω
                  · exact hβ₀p (Env.prot_of_protLe hhw hbp hβ₀h' hle)
                  exact Env.WalkViolator.arlCrossed_notTop_exitLive hv hπ hvis hrK hR hR₁ hSne hcr'
                    hβ₀h' hβ₀p hbl hbp
            · exact hcur hout
  · intro hvo
    rw [hπ] at hvo
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp
      (Value.visibleAlong_append_read hvo (Write.readback hwK))
    simp [Value.actSet, Value.visibleChildAt] at hd
  · exact Value.PinnableAlong.not_insideFoldedHidingChain hget hv.pinnable
      (Env.InsideFoldedHidingChain.transport (fun η hη => (hch₁ α₀) ▸ hη)
        (hpos.hideBack π) hi)

/-- **Walk branch (b), the dead image, given `M`'s full form: ActNORM through `u`**
    (`Env.arlImage_cases`, second outcome): `M`'s image in `τ_f` is `&b mut (τ'_p | τ'_c)` (or the
    reserved-borrow type above it, `Env.ArlMBImg`: `himg.inv`/`himg.intro` around the leaf), `b` dead
    in `Γ^Ω`, the re-check of `u` a congruence in `Γ^Ω` (`hle`, `hsv`; round 21: the RightForget
    outcome at a live `β` is WRAP-V, at a dead `β` the congruence), and `Γ^Ω ⊢ toBC w ≤ τ_p`
    (`hfull`).

    **Mechanized** (one `Env.ActNormStep` at `u`, content path `.loan :: R`; second outcome), for
    any `R`, crossed mutable borrows included (their currents are structural,
    `BC.Ty.StructAt.mutBorrow`). The re-check after NORM is the structural replacement
    (`BC.SubtypeTF.structPath_inv`) at the dead region (`Env.arlRegion_dead_of_le`,
    `BC.SubtypeTF.mutBorrow_none_of_deadRegion_alpha` with a hidden-free index,
    `BC.Ty.alphaS_le_arlCases`), under Subtype-MutableLoan. The fresh kill-step of `M` is
    `hfull`.

    The obligation at a crossed mutable borrow is the named residue
    `Env.exitLiveWalk_arlNormCross` (ARL-NORM-CROSS): the crossed borrows' fresh kill-steps. -/
theorem Env.exitLiveWalk_arlNormFull {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) {b : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    {img : BC.Ty} (hst : BC.Ty.StructAt τ_f (PathElems.toBCS R) img)
    (himg : Env.ArlMBImg img b τ'_p τ'_c)
    (hle : BC.LftLe (Env.hctx Γ Ω) γ β)
    (hsv : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC
      τ_f)
    (hfull : HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  have hQs : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ (List.mem_of_getElem? hget))
    hQs
  have hτfwf : τ_f.WellFormed D Δ.toBC :=
    (BC.Ty.WellFormed.resLoan_iff.mp hwfK.2.1).2.2.2.2.1
  obtain ⟨-, -, hwfc, -⟩ := hwfK
  have hwfσc : (Value.fakeMutLoan γ v).toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  simp only [Value.toBC] at hwfσc
  have hσR := Read.structAt_toBC hrM hR
  simp only [Value.toBC] at hσR
  have hwfσ : v.toBC.WellFormed D Δ.toBC := (BC.Ty.WellFormed.mutLoan_iff.mp hwfσc).1
  have hcP : (Value.fakeMutLoan γ v).LoanSpineAlong false (.loan :: R) :=
    Value.StructAlong.loanSpine R hR
  have hrc : Read (.fakeMutLoan γ v) (.loan :: R) (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) :=
    Read.cons_iff.mpr ⟨v, rfl, hrM⟩
  have hnwf : (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (.fakeMutLoan γ v)
        (.loan :: R)) :=
    Value.WellFormed.read_at_spine hrc hwfc (Value.LoanSpineAlong.foldedSpine _ hcP)
  have hwM : (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC :=
    (hnwf.weak hD).toBCWF
  simp only [Value.toBC] at hwM
  have hwτp : τ_p.WellFormed D Δ.toBC := (BC.Ty.WellFormed.mutBorrow_iff.mp hwM).2.1
  by_cases hnpd : Env.ArlCrossPinD D Δ Γ Ω v R
  · exact Env.exitLiveWalk_arlCross_pinD hv hπ hrK hnpd
  /- W-DR (#33): a mutable borrow crossed by `R` related to `τ_f` only by
     Subtype-MutableBorrow-Dead-Right is WRAP-DR'd (its first crossing), sixth outcome -/
  by_cases hDR : BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f (PathElems.toBCS R)
  · obtain ⟨out, hstep, -⟩ := Env.ExitWrapDRStepAct.of_arlCrossing
        hwfL hhw hget hQs hrK hR hle hsv
      hDR (hv.crossNonSubjCur_m233A (S₁ := []) (by rw [hπ]; simp))
    exact Env.walkOutcome_wdr hv.inv (.inl hstep)
      fun ho => absurd ho (hv.not_outer_arlStruct_m146D hπ hvis hrK hR)
  refine Env.exitLiveWalk_arlNormCore hv hπ
    (Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)) (.inl hvis)
    (fun _ => .of_notPinD_m115I hhw hnpd) hrK hR (fun v' hwv => ?_) hfull
    (fun v' out q R₁ S ℓ' β₀ β' σ_0 σ u u₀ hwv hwK hR₁ hSne hcr' hqpos hq' hr hcur hsj hfullᵢ
        hng hgap =>
      Env.exitLiveWalk_arlNormCross hv hπ hvis hrK hR v' out q R₁ S ℓ' β₀ β'
        σ_0 σ u u₀ hwv hwK hR₁ hSne hcr' hqpos hq' hr hcur hsj hfullᵢ hng (by
          obtain ⟨S₀, hS₀, hg⟩ := hgap
          refine ⟨S₀, hS₀, ?_⟩
          have hc := Read.structAt_toBC hcr' (Value.StructAlong.split_fw (hR₁ ▸ hR) hcr').1
          simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hc
          have hτfh := (Env.arl_loan_hiddenFree hhw hget hvis hrK).2
          rcases hg with ht | hs
          · obtain ⟨-, A_f, -, -, hA, hAf⟩ :=
              Env.crossNorm_tie hτfh hwfσ hst hsv hDR
                (by rw [hR₁, hS₀, PathElems.toBCS_append_ck]; rfl) hc
            rcases Env.tgtFail_tie_rest hhw hA hAf (fun _ _ _ h => h) ht with h | h
            · exact .inl h
            · exact .inr (.inl h)
          rcases hs with hs | hnf
          swap
          · exact .inr (.inr (.inr (Env.srcNFRest_of hR (by rw [hR₁, hS₀]) hcr' hnpd
                    (Env.arlCrossContent_fks hv hrK hcr' (by unfold Env.OutsideCurFrame at hcur ⊢; rw [Env.curFrame_bindings_length_update, hqpos] at hcur; exact hcur)) hv.outerProtForms
            (qE := ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩) rfl (Env.arlGiven_notIFHC hv.get hvis hrK) hnf)))
          · refine .inr (.inr (.inl (Env.srcFail_tie_rest (Δ := Δ) hhw (fun _ _ _ h => h)
              (fun Q₁ Q₂ a₁ p₁ c₁ hP' hst₁ => ?_) hs)))
            have hc₁ := BC.Ty.StructAt.append_ckr hc (.mutBorrow hst₁)
            have hcl := (BC.Ty.WellFormed.mutBorrow_iff.mp (hc₁.wellFormed hwfσ)).2.2.2
            rw [← BC.LftVar.Closed.ofOpt_toFree? hcl] at hc₁
            obtain ⟨-, A, -, -, hA, hAf⟩ :=
              Env.crossNorm_tie (S₀' := Q₂) hτfh hwfσ hst hsv hDR
                (by
                  rw [hR₁, hS₀, PathElems.toBCS_append_ck]
                  simp only [PathElems.toBCS, hP', List.append_assoc, List.cons_append])
                hc₁
            exact ⟨A, hA, hAf⟩))
  have hrep := Write.toBC_replaceAt_struct R hR hrM hwv
  simp only [Value.toBC] at hrep
  -- Subtype-MutableLoan (congruence), in `Γ^Ω` (R27.35: ActNORM is entered only from a tie
  -- in `Γ^Ω`, so the RightForget outcome is not reached here)
  rcases BC.SubtypeTF.structPath_inv hσR hwfσ hsv with ⟨τu, hstu, hsubu, hrepc⟩ |
      ⟨Q₁, e, Q₂, τ₁, hQ, hst₁, hn⟩ | hdr
  rotate_left
  · rw [hQ] at hst
    exact absurd (hst.prefix_structHead hst₁) hn
  · exact (hDR hdr).elim
  cases hstu.det hst
  have hsubu' := himg.inv hsubu
  have hle' := BC.SubtypeTF.mutBorrow_lftLe hsubu'
  have hbd := Env.arlRegion_dead_of_le hhw hget hvis hrK hst himg hle' hv.view_hidden
    hv.view_unprot
  have hfilt := Env.filterLe_hiddenUnprot_dead hhw hv.view_hidden hv.view_unprot
    (Env.hiddenFree_of_le_alphaAt hhw hget hvis (BC.Ty.alphaS_le_arlCases _ v.toBC
      (PathElems.toBCS R)))
  have hleaf := himg.intro (hst.wellFormed hτfwf)
    ((BC.SubtypeTF.mutBorrow_none_of_deadRegion_alpha hD hsubu' hbd hfilt
      (by simpa only [Value.toBC] using (hnwf.weak hD).toBCWF)).resolve_right
      fun h => h.2 hfull)
  have hnew := hrepc _ _ hrep hleaf
  simp only [Value.toBC]
  exact (BC.SubtypeTF.mutLoan rfl rfl hle hnew).toSubtype

/-- **The split (i) of `Env.exitLive_arlOther_TODO`** (round m13, `reports/bc3-atk-r2p.md` §3.1):
    a walk violator's initial lifetime is not among the names `Fz` the pass protects
    (`Env.WalkViolator.entryProt`; B8 instantiates `Fz` with the hidden lifetimes protected at the
    End's entry in the killed context, `Env.protKill_exit_m194I`, round m197A; before: the
    frozen-reached ones, `Env.outerProt_exit`): it is unprotected. -/
theorem Env.WalkViolator.init_not_entryFrz {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) : α₀ ∉ Fz :=
  fun h => hv.init_unprot (hv.entryProt α₀ h hv.init_hidden)

/-- **A walk violator's kill-step form at its initial lifetime** (FKS v2's main clause: `M` is not
    visible, its hidden initial lifetime `α₀` is unprotected and its path is pinnable for `α₀`,
    so inside no folded value hiding it). At an outer root whose `α₀` was protected at the End's
    entry but not frozen-reached (the slice (ii) of `Env.exitLive_arlOther_TODO`) this is also
    the entry's `outer_prot_forms` (`Env.OuterProtKillForms`), carried. -/
theorem Env.WalkViolator.initKill {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) :
    HasType D Δ ((Env.hctx Γ Ω).killOpt (some α₀)) ∅ w τ_p := by
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hv.get]
  have hnvP : ¬ Ω.VisiblePath π := by
    rintro ⟨x', r', hg', hvis'⟩
    rw [hv.get] at hg'
    cases hg'
    exact hv.not_visible hvis'
  have hsub : Env.FksSubject Γ Ω π α₀ :=
    .inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hv.init_hidden, hv.init_unprot⟩)
  exact (hv.inv.frozenKillSteps2.real.main π ℓ α₀ (some α) τ_p_0 τ_p w (.base hl hv.read)
    hnvP hsub (Value.PinnableAlong.not_insideFoldedHidingChain hv.get hv.pinnable)).2
    (by simp)

/-- **Sorry #15 closed (round m205B, plan 7c′ steps A–E)** — the former residue
    `Env.exitLive_arlOther_TODO` (the (T) tie at a hard current-frame root of the relaxed End of
    Eval-CallPtr-Body-Return, in the bad-header class at the image): if the violator's root satisfies
    part `mb` of the per-root form of `outer_anchor` against `Γ.live ∪ prot(Γ, Ω)` at the walk's state,
    there is no violator below the fake loan of a visible activated reserved loan at a structural
    path. m198I's `Env.exitLive_arlOther_of_anchStored_m198I` (`Tests/M198IAnchScratch.lean`), ported:
    `M`'s hidden initial lifetime `α₀` is then live (against `hidden_wf`) or protected (against
    `init_unprot`). The form is the walk's field `Env.WalkViolator.curAnch`, for the roots not named in
    `E`; its transport from the End's entry is step F (round m211B: `Env.curAnchStepF_run_m211B`,
    `Env.PostWalkStep.curAnchHard_m211B`). -/
theorem Env.exitLive_arlOther_of_anchStored_m198I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R)
    (hA : root.AnchMB_m207B (Γ.live ∪ Env.prot Γ Ω)) : False := by
  have hrd := hv.read
  rw [hπ] at hrd
  obtain ⟨mid, hmid, hrest⟩ := hrd.split
  obtain rfl := Read.det hmid hrK
  have hrv : Read v R (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := by
    obtain ⟨m₁, h₁, h₁'⟩ := Read.cons_iff.mp hrest
    obtain ⟨m₂, h₂, h₂'⟩ := Read.cons_iff.mp h₁'
    simp only [Value.childAt, Option.some.injEq] at h₁
    subst h₁
    simp only [Value.childAt, Option.some.injEq] at h₂
    subst h₂
    exact h₂'
  have hm := hA Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ (some α) τ_p_0 τ_p w hvis hrK hR hrv
  rcases Finset.mem_union.mp hm with hl | hp
  · exact hv.inv.hiddenWf.not_live α₀ hv.init_hidden hl
  · exact hv.init_unprot hp

/-- **`M`'s full form at a dead image of `u`'s future type, tied in `Γ^Ω`** (R27.35 (T)): from
    `endable` for a current-frame root named in `E` (`Env.arlFull_of_tie_endable_arlPath`, any
    mutable-borrow image), otherwise the residue `Env.exitLive_arlOther_TODO`. Round m4 (W-DR): or
    the WRAP-DR data of a Dead-Right-only tie (`HasType.full_of_deadClause`'s second outcome).
    Round m5: at a root with no `endable` source, the WRAP-DR data when `M` is forgettable and
    compatible with its image, else the residue's full form or walk outcome (third disjunct). -/
theorem Env.exitLiveWalk_arlFull {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) {b : Option Lifetime} {τ'_p τ'_c : BC.Ty} {Α' : BC.LftSet}
    {img : BC.Ty}
    (hst : BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) (PathElems.toBCS R) img)
    (himg : Env.ArlMBImg img b τ'_p τ'_c)
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.mutBorrow (some α) τ_p w.toBC)
      (.mutBorrow b τ'_p τ'_c))
    (hfree : ∀ η, some η ∈ Α' → η ∉ Ω.hidden.toFinset) (hb : BC.LftDead (Env.hctx Γ Ω) b) :
    HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p ∨
      (BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false (.mutBorrow (some α) τ_p w.toBC) ∧
        BC.Compat D (.mutBorrow (some α) τ_p w.toBC) (.mutBorrow b τ'_p τ'_c)) ∨
      Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  by_cases hc : π.pos < Ω.curFrame.bindings.length ∧ E x
  · obtain ⟨hlt, hE⟩ := hc
    have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
    have hcurget : Ω.curFrame.bindings[π.pos]? = some (.named x, root) := by
      have hget := hv.get
      rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_left hlt] at hget
      exact hget
    have hendr : root.toBC.Endable D Δ.toBC Γ := by
      apply hv.endable x root.toBC _ hE
      simp only [Env.toBC, bindingsToBC]
      exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hcurget, rfl⟩
    rcases Env.arlFull_of_tie_endable_arlPath hwfL hv.inv.hiddenWf hv.get hvis hrK hendr hst himg
      hsub hfree hv.view_hidden hv.view_unprot hb with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · by_cases hdr : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false
        (.mutBorrow (some α) τ_p w.toBC) ∧
      BC.Compat D (.mutBorrow (some α) τ_p w.toBC) (.mutBorrow b τ'_p τ'_c)
    · exact .inr (.inl hdr)
    · by_cases hcp : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ'_c τ'_p
      · have hfilt := Env.filterLe_hiddenUnprot_dead hv.inv.hiddenWf hv.view_hidden
          hv.view_unprot hfree
        rcases HasType.full_of_deadClause hsub hfilt hcp with h | h
        · exact .inl h
        · exact absurd h hdr
      /- Round m146D: the root is in the current frame (OSV,
         `Env.WalkViolator.not_outer_arlStruct_m146D`), so it is not named in `E`. Round m205B
         (former open item #15): the current frame's anchor form at the walk's state
         (`Env.WalkViolator.curAnch`) excludes the violator
         (`Env.exitLive_arlOther_of_anchStored_m198I`). -/
      have hcur : π.pos < Ω.curFrame.bindings.length :=
        Nat.lt_of_not_le (hv.not_outer_arlStruct_m146D hπ hvis hrK hR)
      have hcurget : Ω.curFrame.bindings[π.pos]? = some (.named x, root) := by
        have hget := hv.get
        rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_left hcur] at hget
        exact hget
      exact (Env.exitLive_arlOther_of_anchStored_m198I hv hπ hvis hrK hR
        (hv.curAnch x root (List.mem_of_getElem? hcurget)
          (fun hE => hc ⟨hcur, hE⟩)).toMB).elim

/-- **ARL-NS-LOAN through loan types: the WRAP of `M` at a `⊥`** (round 25). The re-check of `u`,
    descended along `M`'s path through the structural heads and the transparent loan layers of
    `⌊β mut τ_f⌋` (`BC.SubtypeTF.arlTop_inv`), meets a `⊥ A` at a prefix `P₁` of `M`'s image path
    (`BC.SubtypeTF.ArlPreTop`: the node `N` of `toBC v` at `P₁` passes it by Subtype-Bot). With
    no mutable borrow crossed on `R`, `M` is wrapped as `⊥(some M) (toBC M)`
    (`Env.ExitWrapStep.of_arlWrapM_arlShapes`), third outcome: `N` with `M` wrapped still passes
    the `⊥` (`BC.SubtypeTF.replaceBot_pre`, `BotPromisesAlong` vacuous without a crossing), the
    descent's rebuild gives the new re-check, and `M`'s BC forgettability descends from `N`'s
    (`BC.SubtypeTF.bot_inv_structHead_fw`, `BC.Forgettable.descend`). The fresh kill-steps as in
    `Env.exitLiveWalk_arlNonStruct` (`Env.exitLiveWalk_arlWrapOutcome_fw`). -/
theorem Env.exitLiveWalk_arlNonStruct_loanBot {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hQs : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R)
    (hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u))
    {P₁ P₂ : BC.PathElems} {N A : BC.Ty} {Α' : BC.LftSet}
    (hP : PathElems.toBCS R = P₁ ++ P₂) (hσN : BC.Ty.StructAt v.toBC P₁ N)
    (hNA : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N (.bot A))
    (hrb : ∀ w σ', BC.Ty.ReplaceAt v.toBC P₁ N w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.bot A) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (.mutLoan (BC.LftVar.ofOpt γ) σ') (.mutLoan (BC.LftVar.ofOpt β) τ_f)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  obtain ⟨v', hwv⟩ := read_write_exists hrM
    (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
      (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC)
  obtain ⟨-, -, hwfv, -, hσR, hrep, hwM⟩ :=
    Env.arlWrapM_recheckInputs hwfL hget hQs hrK hR hrM hwv
  simp only [Value.toBC] at hrep hwM
  have hnm := hR.noMutBC_arlShapes hnc
  rw [hP] at hσR hrep
  obtain ⟨N₁, hσN₁, hNM⟩ := BC.Ty.StructAt.split_arlShapes hσR
  cases hσN.det hσN₁
  obtain ⟨N₀, N', hrep₁, hrep₂⟩ := BC.Ty.ReplaceAt.split_arlShapes hrep
  cases hσN.det (BC.Ty.ReplaceAt.structAt_crw hrep₁)
  have hNsh : N.StructHead := hNM.structHead (by simp [BC.Ty.StructHead])
  have hwfN := hσN.wellFormed hwfv
  have hbpN : BC.Ty.BotPromisesAlong D (BC.Ty.mutBorrow (some α) τ_p w.toBC) N P₂ :=
    BC.Ty.botPromisesAlong_noMut_arlShapes hNM fun Q₁ Q₂ b p c hP₂ hs =>
      hnm (P₁ ++ Q₁) Q₂ b p c (by rw [hP, hP₂, List.append_assoc])
        (BC.Ty.StructAt.append_arlShapes hσN hs)
  obtain ⟨hfN, hcN, hwA⟩ := BC.SubtypeTF.bot_inv_structHead_fw hNA hNsh
  have hpre : (BC.Ty.bot A).BotPrefix D P₂ (BC.Ty.mutBorrow (some α) τ_p w.toBC) := by
    refine ⟨[], P₂, A, rfl, .nil, fun h4 => ?_⟩
    subst h4
    cases hNM
    exact .trans hcN (.symm (.bot rfl (.reflOld rfl)))
  have hnewN := BC.SubtypeTF.replaceBot_pre hD (.reflOld rfl) hrep₂ hwfN hbpN hNA
    (BC.Ty.WellFormed.bot_iff.mpr hwA) hpre
  have hre := hrb N' v'.toBC hrep₁ hnewN
  obtain ⟨Α₁, ins₁, hfM⟩ := BC.Forgettable.descend hD hNM.forgetAt hwfN hfN
  obtain ⟨out, hwAll, hstep, hkill, hleα⟩ :=
    Env.ExitWrapStep.of_arlWrapM_arlShapes hwfL hhw hget hQs hrK hR hrM hwv hfM
      (by simp only [Value.toBC]; exact .reflOld rfl) (by simpa only [Value.toBC] using hwM)
      (by simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using hre.toSubtype)
      (fun _ => Env.WrapCrossHAtIn.fml_of_noCross hnc)
      (.of_kept (.fml_of_noCross_m213A hnc))
  exact Env.exitLiveWalk_arlWrapOutcome_fw hv hπ hrK hget hwAll hstep hkill hleα hnc

/-- **ARL-NS-LOAN, Subtype-Bot at a prefix, across crossings above the `⊥`** (round m19; the
    generalisation of `Env.exitLiveWalk_arlNonStruct_loanBot`): `M` is WRAPped as there; the
    rebuild only reads the absence of a mutable borrow between the `⊥` and `M` (`hnmB`); a failed
    outer crossing fact is PIN-E (`Env.exitLiveWalk_arlCross_pinE`); the crossed borrows' fresh
    kill-steps are `Env.arlWrapCross_fks`, up to the outer gap `hgap`. Rounds m86I–m94A took the
    step's image clause `Env.ActWrapCrossImg_m80I` as a hypothesis `himg`; round m137A removed
    the clause and the hypothesis. -/
theorem Env.exitLiveWalk_arlNonStruct_loanBotX {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R)
    {P₁ P₂ : BC.PathElems} {N A : BC.Ty} {Α' : BC.LftSet}
    (hP : PathElems.toBCS R = P₁ ++ P₂) (hσN : BC.Ty.StructAt v.toBC P₁ N)
    (hnmB : ∀ Q₁ Q₂ (b : Option BC.LftVar) p c, P₂ = Q₁ ++ .deref :: Q₂ →
      BC.Ty.StructAt v.toBC (P₁ ++ Q₁) (.mutBorrow b p c) → False)
    (hgap : ∀ out, Write root (Q ++ .loan :: .loan :: R)
        (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
          (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC) out →
      Env.ExitWrapStep D Δ Γ Ω (Ω.update π.pos out) →
      ∀ (q : Path) (R₁ S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime)
        (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u u₀ : Value),
      R = R₁ ++ S → S ≠ [] → Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) →
      q.pos = π.pos → q.projs = Q ++ .loan :: .loan :: R₁ →
      EnvRead (Ω.update π.pos out) q (.mutBorrow ℓ' β₀ β' σ_0 σ u) →
      (Ω.update π.pos out).OutsideCurFrame q →
      (β₀ ∉ Ω.hidden ∧ (β₀ ∉ Γ.frozen ∨ ∃ a, β' = some a ∧ a ∉ Γ.frozen)) →
      ¬ HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ u σ →
      ¬ Env.DrCrossGated_wdr D Δ Γ Ω β' σ u₀ u →
      (∃ S₀, S = .deref :: S₀ ∧
        Env.CrossRecGap D Δ.toBC Γ Ω (Env.CrossLbW Γ Ω α) u₀.toBC (PathElems.toBCS S₀) σ) →
      Env.FksAt D Δ Γ (Ω.update π.pos out) q β₀ β' σ u)
    (hNA : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N (.bot A))
    (hrb : ∀ w σ', BC.Ty.ReplaceAt v.toBC P₁ N w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.bot A) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (.mutLoan (BC.LftVar.ofOpt γ) σ') (.mutLoan (BC.LftVar.ofOpt β) τ_f)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  by_cases hcH : Ω.curFrame.bindings.length ≤ π.pos →
      Env.WrapCrossHAtIn D Δ Ω (.fakeMutLoan γ v) (.loan :: R)
        (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)
        (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC (Env.hctx Γ.thaw Ω) Γ.frozen
  swap
  · exact Env.exitLiveWalk_arlCross_pinE hv hπ hrK hcH
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  have hQs : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
  obtain ⟨v', hwv⟩ := read_write_exists hrM
    (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
      (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC)
  obtain ⟨-, -, hwfv, -, hσR, hrep, hwM⟩ :=
    Env.arlWrapM_recheckInputs hwfL hget hQs hrK hR hrM hwv
  simp only [Value.toBC] at hrep hwM
  rw [hP] at hσR hrep
  obtain ⟨N₁, hσN₁, hNM⟩ := BC.Ty.StructAt.split_arlShapes hσR
  cases hσN.det hσN₁
  obtain ⟨N₀, N', hrep₁, hrep₂⟩ := BC.Ty.ReplaceAt.split_arlShapes hrep
  cases hσN.det (BC.Ty.ReplaceAt.structAt_crw hrep₁)
  have hNsh : N.StructHead := hNM.structHead (by simp [BC.Ty.StructHead])
  have hwfN := hσN.wellFormed hwfv
  have hbpN : BC.Ty.BotPromisesAlong D (BC.Ty.mutBorrow (some α) τ_p w.toBC) N P₂ :=
    BC.Ty.botPromisesAlong_noMut_arlShapes hNM fun Q₁ Q₂ b p c hP₂ hs =>
      hnmB Q₁ Q₂ b p c hP₂ (BC.Ty.StructAt.append_arlShapes hσN hs)
  obtain ⟨hfN, hcN, hwA⟩ := BC.SubtypeTF.bot_inv_structHead_fw hNA hNsh
  have hpre : (BC.Ty.bot A).BotPrefix D P₂ (BC.Ty.mutBorrow (some α) τ_p w.toBC) := by
    refine ⟨[], P₂, A, rfl, .nil, fun h4 => ?_⟩
    subst h4
    cases hNM
    exact .trans hcN (.symm (.bot rfl (.reflOld rfl)))
  have hnewN := BC.SubtypeTF.replaceBot_pre hD (.reflOld rfl) hrep₂ hwfN hbpN hNA
    (BC.Ty.WellFormed.bot_iff.mpr hwA) hpre
  have hre := hrb N' v'.toBC hrep₁ hnewN
  obtain ⟨Α₁, ins₁, hfM⟩ := BC.Forgettable.descend hD hNM.forgetAt hwfN hfN
  obtain ⟨out, hwAll, hstep, hkill, hleα⟩ :=
    Env.ExitWrapStep.of_arlWrapM_arlShapes hwfL hhw hget hQs hrK hR hrM hwv hfM
      (by simp only [Value.toBC]; exact .reflOld rfl) (by simpa only [Value.toBC] using hwM)
      (by simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using hre.toSubtype)
      hcH (.of_cf (fun hi => hv.actCrossKept_outer_m209C hπ hrK hR (.of_visible hvis) hi _ _)
        (hv.crossNonSubjCur_m233A (S₁ := []) (by rw [hπ]; simp)))
  exact Env.exitLiveWalk_arlWrapOutcome_x hv hπ hrK hget hwAll hstep hkill hleα
    (Env.arlWrapCross_fks hv hπ hvis hrK hR hwAll hstep (hgap out hwAll hstep))

/-- A node a structural path leaves has a BC view with a structural head. -/
theorem Value.toBC_structHead_of_structAlong_wv {m : Value} {e : PathElem} {S : PathElems}
    (hs : m.StructAlong (e :: S)) : m.toBC.StructHead := by
  unfold Value.StructAlong at hs
  split at hs
  next => simp_all
  next => simp [Value.toBC, BC.Ty.StructHead]
  next => simp [Value.toBC, BC.Ty.StructHead]
  next => simp [Value.toBC, BC.Ty.StructHead]
  next => simp [Value.toBC, BC.Ty.StructHead]
  next => exact hs.elim

/-- The inputs of `Env.vmlCross_keep` at a borrow `E` crossed by `M`'s path above the node `N`
    (round m22): `E`'s content `u` is structural down to `N` along `S₀`, `N` has a structural head
    (it is `M` or a node a structural path leaves), and `toBC u` is well formed. -/
theorem Env.vmlCross_inputs {D : BC.DeclCtx} {Δ : TyVarCtx} {v : Value} {R R₁ R_N R₂ S₀ : PathElems}
    (hR : v.StructAlong R) {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    {ℓ' : LoanId} {β₀ : Lifetime} {β' : Option Lifetime} {σ_0 σ : BC.Ty} {u : Value}
    (hcr : Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) (hRN : R_N = R₁ ++ .deref :: S₀)
    (hRR : R = R_N ++ R₂) {N : Value} (hrN : Read v R_N N)
    (hwfv : v.toBC.WellFormed D Δ.toBC) :
    u.StructAlong S₀ ∧ Read u S₀ N ∧ N.toBC.StructHead ∧ u.toBC.WellFormed D Δ.toBC := by
  subst hRN
  have hRR' : R = R₁ ++ .deref :: (S₀ ++ R₂) := by rw [hRR]; simp
  have hsE := (Value.StructAlong.split_fw (hRR' ▸ hR) hcr).2
  simp only [Value.StructAlong] at hsE
  obtain ⟨m, hm, hmN⟩ := hrN.split
  obtain rfl := Read.det hm hcr
  obtain ⟨c, hc, hcN⟩ := Read.cons_iff.mp hmN
  simp only [Value.childAt, Option.some.injEq] at hc
  subst hc
  obtain ⟨hsS₀, hsR₂⟩ := Value.StructAlong.split_fw hsE hcN
  refine ⟨hsS₀, hcN, ?_, ?_⟩
  · cases R₂ with
    | nil =>
        rw [hRR, List.append_nil] at hrM
        obtain rfl := Read.det hrN hrM
        simp [Value.toBC, BC.Ty.StructHead]
    | cons e R₂' => exact Value.toBC_structHead_of_structAlong_wv hsR₂
  · have hrd : Read v (R₁ ++ [.deref]) u := hcr.append (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
    have hR' : v.StructAlong ((R₁ ++ [.deref]) ++ (S₀ ++ R₂)) := by
      rw [hRR'] at hR
      simpa using hR
    exact (Read.structAt_toBC hrd (Value.StructAlong.split_fw hR' hrd).1).wellFormed hwfv

/-- **Subtype-Bot at a prefix, a mutable borrow crossed between the `⊥` and `M`: the WRAP of the
    topmost such borrow `E` instead of `M`, at a current-frame root** (round m20, D2's slice (n1)
    for ARL-NS-CROSS-OTHER): `E = MB(…)` at `R_E` (a strict prefix of `M`'s path) with no mutable
    borrow crossed between the `⊥` at `P₁` and `E` (`hnmB`). `E` is wrapped as `⊥(some E) (toBC E)`
    exactly as `M` in `Env.exitLiveWalk_arlNonStruct_loanBotX` (the rebuild below the `⊥` reads
    only the path down to `E`; `E`'s forgettability descends from the node at `P₁`); the third
    outcome by `Env.exitLiveWalk_arlWrapOutcomeE`, the crossed borrows above `E` non-subjects
    (`Env.arlWrapCrossCur_fks`); the outer crossing fact is vacuous in the current frame. Rounds
    m86I–m94A took the step's image clause `Env.ActWrapCrossImg_m80I` as a hypothesis `himg`;
    round m137A removed the clause and the hypothesis. -/
theorem Env.exitLiveWalk_arlNonStruct_loanBotE {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) {R_E S_E : PathElems}
    (hRE : R = R_E ++ S_E) {ℓE : LoanId} {β₀E : Lifetime} {βE : Option Lifetime}
    {σ0E σE : BC.Ty} {uE : Value} (hrE : Read v R_E (.mutBorrow ℓE β₀E βE σ0E σE uE))
    (hgap : ∀ out, Write root (Q ++ .loan :: .loan :: R_E)
        (.bot (some (.mutBorrow ℓE β₀E βE σ0E σE uE))
          (Value.mutBorrow ℓE β₀E βE σ0E σE uE).toBC) out →
      Env.ExitWrapStep D Δ Γ Ω (Ω.update π.pos out) →
      ∀ (q : Path) (R₁ S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime)
        (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u u₀ : Value),
      R_E = R₁ ++ S → S ≠ [] → Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) →
      q.pos = π.pos → q.projs = Q ++ .loan :: .loan :: R₁ →
      EnvRead (Ω.update π.pos out) q (.mutBorrow ℓ' β₀ β' σ_0 σ u) →
      (Ω.update π.pos out).OutsideCurFrame q →
      (β₀ ∉ Ω.hidden ∧ (β₀ ∉ Γ.frozen ∨ ∃ a, β' = some a ∧ a ∉ Γ.frozen)) →
      ¬ HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ u σ →
      ¬ Env.DrCrossGated_wdr D Δ Γ Ω β' σ u₀ u →
      (∃ S₀, S = .deref :: S₀ ∧
        Env.CrossRecGap D Δ.toBC Γ Ω (Env.CrossLbWE βE) u₀.toBC (PathElems.toBCS S₀) σ) →
      Env.FksAt D Δ Γ (Ω.update π.pos out) q β₀ β' σ u)
    {P₁ P₂ : BC.PathElems} {N A : BC.Ty} {Α' : BC.LftSet}
    (hP : PathElems.toBCS R_E = P₁ ++ P₂) (hσN : BC.Ty.StructAt v.toBC P₁ N)
    (hnmB : ∀ Q₁ Q₂ (b : Option BC.LftVar) p c, P₂ = Q₁ ++ .deref :: Q₂ →
      BC.Ty.StructAt v.toBC (P₁ ++ Q₁) (.mutBorrow b p c) → False)
    (hNA : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N (.bot A))
    (hrb : ∀ w σ', BC.Ty.ReplaceAt v.toBC P₁ N w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.bot A) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (.mutLoan (BC.LftVar.ofOpt γ) σ') (.mutLoan (BC.LftVar.ofOpt β) τ_f)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  by_cases hcH : Ω.curFrame.bindings.length ≤ π.pos →
      Env.WrapCrossHAtIn D Δ Ω (.fakeMutLoan γ v) (.loan :: R_E)
        (.mutBorrow ℓE β₀E βE σ0E σE uE)
        (Value.mutBorrow ℓE β₀E βE σ0E σE uE).toBC (Env.hctx Γ.thaw Ω) Γ.frozen
  swap
  · exact Env.exitLiveWalk_arlCross_pinEX hv hπ hrK hRE hcH
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hR_E : v.StructAlong R_E := (Value.StructAlong.split_fw (hRE ▸ hR) hrE).1
  have hQs : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
  obtain ⟨v', hwv⟩ := read_write_exists hrE
    (.bot (some (.mutBorrow ℓE β₀E βE σ0E σE uE))
      (Value.mutBorrow ℓE β₀E βE σ0E σE uE).toBC)
  obtain ⟨-, -, hwfv, -, hσR, hrep, hwM⟩ :=
    Env.arlWrapM_recheckInputs hwfL hget hQs hrK hR_E hrE hwv
  simp only [Value.toBC] at hrep hwM
  rw [hP] at hσR hrep
  obtain ⟨N₁, hσN₁, hNM⟩ := BC.Ty.StructAt.split_arlShapes hσR
  cases hσN.det hσN₁
  obtain ⟨N₀, N', hrep₁, hrep₂⟩ := BC.Ty.ReplaceAt.split_arlShapes hrep
  cases hσN.det (BC.Ty.ReplaceAt.structAt_crw hrep₁)
  have hNsh : N.StructHead := hNM.structHead (by simp [BC.Ty.StructHead])
  have hwfN := hσN.wellFormed hwfv
  have hbpN : BC.Ty.BotPromisesAlong D (BC.Ty.mutBorrow βE σE uE.toBC) N P₂ :=
    BC.Ty.botPromisesAlong_noMut_arlShapes hNM fun Q₁ Q₂ b p c hP₂ hs =>
      hnmB Q₁ Q₂ b p c hP₂ (BC.Ty.StructAt.append_arlShapes hσN hs)
  obtain ⟨hfN, hcN, hwA⟩ := BC.SubtypeTF.bot_inv_structHead_fw hNA hNsh
  have hpre : (BC.Ty.bot A).BotPrefix D P₂ (BC.Ty.mutBorrow βE σE uE.toBC) := by
    refine ⟨[], P₂, A, rfl, .nil, fun h4 => ?_⟩
    subst h4
    cases hNM
    exact .trans hcN (.symm (.bot rfl (.reflOld rfl)))
  have hnewN := BC.SubtypeTF.replaceBot_pre hD (.reflOld rfl) hrep₂ hwfN hbpN hNA
    (BC.Ty.WellFormed.bot_iff.mpr hwA) hpre
  have hre := hrb N' v'.toBC hrep₁ hnewN
  obtain ⟨Α₁, ins₁, hfM⟩ := BC.Forgettable.descend hD hNM.forgetAt hwfN hfN
  obtain ⟨out, hwAll, hstep, hkill, hleα⟩ :=
    Env.ExitWrapStep.of_arlWrapM_arlShapes hwfL hhw hget hQs hrK hR_E hrE hwv hfM
      (by simp only [Value.toBC]; exact .reflOld rfl) (by simpa only [Value.toBC] using hwM)
      (by simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using hre.toSubtype)
      hcH (.of_cf (fun hi => hv.actCrossKept_outer_m209C hπ hrK hR (.of_visible hvis) hi _ _)
        (hv.crossNonSubjCur_m233A (S₁ := S_E) (by rw [hπ, hRE]; simp)))
  exact Env.exitLiveWalk_arlWrapOutcomeE hv hrK hget hrE hwAll hstep hkill hleα
    (Env.arlWrapCrossE_fks hv hπ hvis hrK hR hRE hrE hwAll hstep (hgap out hwAll hstep))

/-- **Subtype-Bot at a prefix, the topmost crossed borrow `E` below the `⊥`: the WRAP of `E`, no
    borrow crossed above it** (round m52A; `Env.exitLiveWalk_arlNonStruct_loanBotE` when `E` is
    the topmost mutable borrow crossed on the whole path, `hmin`): `E` is wrapped as
    `⊥(some E) (toBC E)` exactly as there, and the fresh kill-steps of the borrows crossed above
    `E` are vacuous (as in `Env.exitLiveWalk_arlNonStruct_loanLoanE_core`). The path to `u` is read
    only through its folded spine, so this also serves inside a fold. -/
theorem Env.exitLiveWalk_arlNonStruct_loanBotETop_m52A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hQs : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) {R_E S_E : PathElems}
    (hRE : R = R_E ++ S_E) {ℓE : LoanId} {β₀E : Lifetime} {βE : Option Lifetime}
    {σ0E σE : BC.Ty} {uE : Value} (hrE : Read v R_E (.mutBorrow ℓE β₀E βE σ0E σE uE))
    (hmin : ∀ Q₁' Q₂' (b : Option BC.LftVar) p c, PathElems.toBCS R_E = Q₁' ++ .deref :: Q₂' →
      BC.Ty.StructAt v.toBC Q₁' (.mutBorrow b p c) → False)
    {P₁ P₂ : BC.PathElems} {N A : BC.Ty} {Α' : BC.LftSet}
    (hP : PathElems.toBCS R_E = P₁ ++ P₂) (hσN : BC.Ty.StructAt v.toBC P₁ N)
    (hNA : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N (.bot A))
    (hrb : ∀ w σ', BC.Ty.ReplaceAt v.toBC P₁ N w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.bot A) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (.mutLoan (BC.LftVar.ofOpt γ) σ') (.mutLoan (BC.LftVar.ofOpt β) τ_f)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  by_cases hcH : Ω.curFrame.bindings.length ≤ π.pos →
      Env.WrapCrossHAtIn D Δ Ω (.fakeMutLoan γ v) (.loan :: R_E)
        (.mutBorrow ℓE β₀E βE σ0E σE uE)
        (Value.mutBorrow ℓE β₀E βE σ0E σE uE).toBC (Env.hctx Γ.thaw Ω) Γ.frozen
  swap
  · exact Env.exitLiveWalk_arlCross_pinEX hv hπ hrK hRE hcH
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hR_E : v.StructAlong R_E := (Value.StructAlong.split_fw (hRE ▸ hR) hrE).1
  obtain ⟨v', hwv⟩ := read_write_exists hrE
    (.bot (some (.mutBorrow ℓE β₀E βE σ0E σE uE))
      (Value.mutBorrow ℓE β₀E βE σ0E σE uE).toBC)
  obtain ⟨-, -, hwfv, -, hσR, hrep, hwM⟩ :=
    Env.arlWrapM_recheckInputs hwfL hget hQs hrK hR_E hrE hwv
  simp only [Value.toBC] at hrep hwM
  rw [hP] at hσR hrep
  obtain ⟨N₁, hσN₁, hNM⟩ := BC.Ty.StructAt.split_arlShapes hσR
  cases hσN.det hσN₁
  obtain ⟨N₀, N', hrep₁, hrep₂⟩ := BC.Ty.ReplaceAt.split_arlShapes hrep
  cases hσN.det (BC.Ty.ReplaceAt.structAt_crw hrep₁)
  have hNsh : N.StructHead := hNM.structHead (by simp [BC.Ty.StructHead])
  have hwfN := hσN.wellFormed hwfv
  have hbpN : BC.Ty.BotPromisesAlong D (BC.Ty.mutBorrow βE σE uE.toBC) N P₂ :=
    BC.Ty.botPromisesAlong_noMut_arlShapes hNM fun Q₁ Q₂ b p c hP₂ hs =>
      hmin (P₁ ++ Q₁) Q₂ b p c (by rw [hP, hP₂, List.append_assoc])
        (BC.Ty.StructAt.append_arlShapes hσN hs)
  obtain ⟨hfN, hcN, hwA⟩ := BC.SubtypeTF.bot_inv_structHead_fw hNA hNsh
  have hpre : (BC.Ty.bot A).BotPrefix D P₂ (BC.Ty.mutBorrow βE σE uE.toBC) := by
    refine ⟨[], P₂, A, rfl, .nil, fun h4 => ?_⟩
    subst h4
    cases hNM
    exact .trans hcN (.symm (.bot rfl (.reflOld rfl)))
  have hnewN := BC.SubtypeTF.replaceBot_pre hD (.reflOld rfl) hrep₂ hwfN hbpN hNA
    (BC.Ty.WellFormed.bot_iff.mpr hwA) hpre
  have hre := hrb N' v'.toBC hrep₁ hnewN
  obtain ⟨Α₁, ins₁, hfM⟩ := BC.Forgettable.descend hD hNM.forgetAt hwfN hfN
  obtain ⟨out, hwAll, hstep, hkill, hleα⟩ :=
    Env.ExitWrapStep.of_arlWrapM_arlShapes hwfL hhw hget hQs hrK hR_E hrE hwv hfM
      (by simp only [Value.toBC]; exact .reflOld rfl) (by simpa only [Value.toBC] using hwM)
      (by simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using hre.toSubtype)
      hcH
      (.of_cf (fun hi => hv.actCrossKept_outer_m209C hπ hrK hR (.of_noCrossBC hR_E hmin) hi _ _)
        (hv.crossNonSubjCur_m233A (S₁ := S_E) (by rw [hπ, hRE]; simp)))
  refine Env.exitLiveWalk_arlWrapOutcomeE hv hrK hget hrE hwAll hstep hkill hleα
    fun q R₁ S ℓ' β₀ β' σ_0 σ u u₀ hR₁ hSne hcr' _ _ _ => ?_
  -- no mutable borrow is crossed above `E`
  exfalso
  obtain ⟨e₁, S', rfl⟩ : ∃ e₁ S', S = e₁ :: S' := by
    cases S with
    | nil => exact absurd rfl hSne
    | cons e₁ S' => exact ⟨e₁, S', rfl⟩
  have hsp := Value.StructAlong.split_fw (hR₁ ▸ hR_E) hcr'
  have he₁ : e₁ = .deref := by
    have h₂ := hsp.2
    cases e₁ with
    | deref => rfl
    | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.StructAlong] at h₂
  subst he₁
  have hc := Read.structAt_toBC hcr' hsp.1
  simp only [Value.toBC] at hc
  refine hmin _ (PathElems.toBCS S') _ _ _ ?_ hc
  rw [hR₁, PathElems.toBCS_append_ck]
  rfl

/-- **WRAP-DR of the violator `M` itself below a visible activated reserved loan** (W-DR, round
    m4): `M = MB(ℓ, α₀, some α, τ_p_0, τ_p, w)` at the structural path `R` of the given-back value
    `v` of `u = ARL(…, β, τ_f, FML(γ, v))`, its image forgettable and compatible with a target node
    `&b mut (τ'_p | τ'_c)` (well formed, valid) with `b` dead in `Γ^Ω`, and the re-check of `u`
    after the rewrite of `M` into `DMB(b, τ'_p, τ'_p, τ'_c, τ'_c, some M)` given (`hre`): sixth
    outcome (`Env.ExitWrapDRStepAct.of_node`, `Ω₁ = Ω`). -/
theorem Env.exitLiveWalk_arlWrapDRM {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hQs : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R)
    (hwg : Env.WdrOuterOK_m280A D Δ Γ Ω π v R) {b : Option Lifetime} {τ'_p τ'_c : BC.Ty} {Α₁ : BC.LftSet}
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α₁ false (.mutBorrow (some α) τ_p w.toBC))
    (hc : BC.Compat D (.mutBorrow (some α) τ_p w.toBC) (.mutBorrow b τ'_p τ'_c))
    (hbd : BC.LftDead (Env.hctx Γ Ω) b)
    (hwT : (BC.Ty.mutBorrow b τ'_p τ'_c).WellFormed D Δ.toBC)
    (hvT : (BC.Ty.mutBorrow b τ'_p τ'_c).ValidLifetimes (Env.hctx Γ Ω))
    (hre : ∀ v', Write v R (.deadMutBorrow b τ'_p τ'_p τ'_c τ'_c
        (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))) v' →
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (.mutLoan (BC.LftVar.ofOpt γ) v'.toBC) (.mutLoan (BC.LftVar.ofOpt β) τ_f)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ (List.mem_of_getElem? hget))
    hQs
  have hvP : v.LoanSpineAlong false R := Value.StructAlong.loanSpine R hR
  have hcP : (Value.fakeMutLoan γ v).LoanSpineAlong false (.loan :: R) := hvP
  obtain ⟨out, hstep, hgate⟩ := Env.ExitWrapDRStepAct.of_node
    hwfL hhw hget hQs hrK rfl rfl hwfK
    hwfK.2.2.1 hcP (Read.cons_iff.mpr ⟨v, rfl, hrM⟩) (Value.fakeMutLoan_struct_hardInit_wdr hR hrM)
    (by simp only [Value.toBC]; exact hf) hbd
    (by simp only [Value.toBC]; exact hc) hwT hvT (fun c' hw => by
      obtain ⟨v', hwv⟩ := read_write_exists hrM (.deadMutBorrow b τ'_p τ'_p τ'_c τ'_c
        (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)))
      obtain rfl := Write.det hw (.fakeMutLoan rfl rfl rfl hwv)
      simpa only [Value.toBC, Value.actStored, BC.LftVar.monadLift_eq_ofOpt] using hre v' hwv)
    (hv.crossNonSubjCur_m233A (S₁ := []) (by rw [hπ]; simp))
  exact Env.walkOutcome_wdr hv.inv (.inl hstep)
    ((hwg.mono fun h => h.fakeLoan γ).gate (.inl hstep) hgate)

/-- **WRAP-DR of `M` at its image in `u`'s future type, from the congruence re-check** (W-DR, round
    m4): as `Env.exitLiveWalk_arlWrapDRM`, the re-check `γ ≤ β`, `toBC v ≤ τ_f` in `Γ^Ω` (`hle`,
    `hsv`) being rebuilt along `M`'s image path (`BC.SubtypeTF.structPath_inv`: the congruence
    above `M`, the leaf the reflexive one at the image `img` above `&b mut (τ'_p | τ'_c)`,
    `Env.ArlMBImg.intro`); a Dead-Right crossing above `M` is WRAP-DR'd instead
    (`Env.ExitWrapDRStepAct.of_arlCrossing`). Either way the sixth outcome. -/
theorem Env.exitLiveWalk_arlVisWrapDR {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hQs : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R)
    (hwg : Env.WdrOuterOK_m280A D Δ Γ Ω π v R) {b : Option Lifetime} {τ'_p τ'_c img : BC.Ty} {Α₁ : BC.LftSet}
    (hst : BC.Ty.StructAt τ_f (PathElems.toBCS R) img) (himg : Env.ArlMBImg img b τ'_p τ'_c)
    (hle : BC.LftLe (Env.hctx Γ Ω) γ β)
    (hsv : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC
      τ_f)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α₁ false (.mutBorrow (some α) τ_p w.toBC))
    (hc : BC.Compat D (.mutBorrow (some α) τ_p w.toBC) (.mutBorrow b τ'_p τ'_c))
    (hbd : BC.LftDead (Env.hctx Γ Ω) b) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ (List.mem_of_getElem? hget))
    hQs
  have hτfwf : τ_f.WellFormed D Δ.toBC :=
    (BC.Ty.WellFormed.resLoan_iff.mp hwfK.2.1).2.2.2.2.1
  have hwfσc : (Value.fakeMutLoan γ v).toBC.WellFormed D Δ.toBC := (hwfK.2.2.1.weak hD).toBCWF
  simp only [Value.toBC] at hwfσc
  have hwfv : v.toBC.WellFormed D Δ.toBC := (BC.Ty.WellFormed.mutLoan_iff.mp hwfσc).1
  have hσR := Read.structAt_toBC hrM hR
  simp only [Value.toBC] at hσR
  rcases BC.SubtypeTF.structPath_inv hσR hwfv hsv with ⟨τu, hstu, -, hreb⟩ |
      ⟨P₁, e, P₂, τ₁, hP, hst₁, hn⟩ | hdr
  rotate_left
  · rw [hP] at hst
    exact absurd (hst.prefix_structHead hst₁) hn
  · obtain ⟨out, hstep, hgate⟩ := Env.ExitWrapDRStepAct.of_arlCrossing
        hwfL hhw hget hQs hrK hR hle hsv
      hdr (hv.crossNonSubjCur_m233A (S₁ := []) (by rw [hπ]; simp))
    exact Env.walkOutcome_wdr hv.inv (.inl hstep) (hwg.gate (.inl hstep) hgate)
  cases hstu.det hst
  have himgwf := hst.wellFormed hτfwf
  have halK : (Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).AllValidLifetimes
      (Env.hctx Γ Ω) :=
    (hwfL.allLive_read_hctx (EnvRead.base (π := ⟨π.pos, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨-, -, -, -, -, hτfv⟩ := halK
  have hvimg := hst.allValid_wvs hτfv
  have hwT : (BC.Ty.mutBorrow b τ'_p τ'_c).WellFormed D Δ.toBC := by
    rcases himg with rfl | ⟨a', rfl⟩
    · simpa only [BC.LftVar.monadLift_eq_ofOpt] using himgwf
    · obtain ⟨hpc, hwp, hwc, -, hbc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp himgwf
      exact BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpc.symm, hwc, hwp,
        by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hbc⟩
  have hvT : (BC.Ty.mutBorrow b τ'_p τ'_c).ValidLifetimes (Env.hctx Γ Ω) := by
    refine BC.Ty.allValidLifetimes_iff_lifetimes.mpr fun z hz =>
      BC.Ty.allValidLifetimes_iff_lifetimes.mp hvimg z ?_
    rcases himg with rfl | ⟨a', rfl⟩
    · simpa only [BC.LftVar.monadLift_eq_ofOpt] using hz
    · simp only [BC.Ty.lifetimes, BC.LftVar.monadLift_eq_ofOpt, Finset.mem_union] at hz ⊢
      rcases hz with (hz | hz) | hz
      · exact .inl (.inr hz)
      · exact .inr hz
      · exact .inl (.inl (.inr hz))
  refine Env.exitLiveWalk_arlWrapDRM hv hπ hQs hrK hR hwg hf hc hbd hwT hvT fun v' hwv => ?_
  have hrep := Write.toBC_replaceAt_struct R hR hrM hwv
  simp only [Value.toBC] at hrep
  have hnew := hreb _ _ hrep (himg.intro himgwf (.refl (by simp)))
  simpa only [BC.LftVar.monadLift_eq_ofOpt] using (BC.SubtypeTF.mutLoan rfl rfl hle hnew).toSubtype

/-- **WRAP-DR of `M` below an activated reserved loan inside a fold** (round m33, ACT-OTHER's
    R-NF slice with a good image header and the tie's Dead-Right outcome): as
    `Env.exitLiveWalk_arlVisWrapDR`, for `u = ARL(…, β, τ_f, FML(γ, v))` at a pinned (not
    necessarily visible) path `Q`. The re-check of `u` is read off its well-formedness at the
    folded spine (`BC.SubtypeTF.mutLoan_botAt_inv_live_arlCases`, `τ_f` top-shaped since `M`'s
    image is a structural mutable-borrow or reserved-borrow image): the congruence in `Γ^Ω`, or
    RightForget at a dead `β` (`kill(Γ^Ω, β) = Γ^Ω`); RightForget at a live `β`
    (`Env.ArlTopRFLive`, WRAP-V-TOP's premises, a step whose definition reads visibility) is
    excluded by `hnrf`. -/
theorem Env.exitLiveWalk_rnfWrapDR {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hpQ : root.PinAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R)
    (hwg : Env.WdrOuterOK_m280A D Δ Γ Ω π v R) {b : Option Lifetime} {τ'_p τ'_c img : BC.Ty} {Α₁ : BC.LftSet}
    (hst : BC.Ty.StructAt τ_f (PathElems.toBCS R) img) (himg : Env.ArlMBImg img b τ'_p τ'_c)
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α₁ false (.mutBorrow (some α) τ_p w.toBC))
    (hc : BC.Compat D (.mutBorrow (some α) τ_p w.toBC) (.mutBorrow b τ'_p τ'_c))
    (hbd : BC.LftDead (Env.hctx Γ Ω) b)
    (hnrf : ¬ Env.ArlTopRFLive D Δ Γ Ω root Q β τ_f γ v) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  have hwfK := Value.WellFormed.read_at_spine hrK
    (hwfL.bindingsWf _ (List.mem_of_getElem? hv.get)) hQs
  obtain ⟨-, -, hwfc, hty⟩ := hwfK
  have hwfσc : (Value.fakeMutLoan γ v).toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  have htf := BC.Subtype.toTransFree hD hwfσc hty
  simp only [Value.toBC] at htf hwfσc
  have hσR := Read.structAt_toBC hrM hR
  simp only [Value.toBC] at hσR
  have hσ : v.toBC.StructHead := hσR.structHead trivial
  have hτ : Env.ArlTopOK τ_f := by
    rcases himg with rfl | ⟨a', rfl⟩
    · exact .inr (.inl (hst.structHead trivial))
    · generalize PathElems.toBCS R = P at hst
      cases hst with
      | nil => exact .inr (.inr ⟨_, _, _, _, rfl⟩)
      | box _ => exact .inr (.inl trivial)
      | tuple _ _ => exact .inr (.inl trivial)
      | cons _ _ => exact .inr (.inl trivial)
      | mutBorrow _ => exact .inr (.inl trivial)
  rcases BC.SubtypeTF.mutLoan_botAt_inv_live_arlCases hD htf hwfσc hσ hτ with
    ⟨hle, hsv⟩ | ⟨hγd, hsv, hfv⟩
  · exact Env.exitLiveWalk_arlVisWrapDR hv hπ hQs hrK hR hwg hst himg hle hsv hf hc hbd
  · by_cases hβ : BC.LftDead (Env.hctx Γ Ω) β
    · rw [BC.LftCtx.kill_eq_of_dead hβ] at hγd hsv
      exact Env.exitLiveWalk_arlVisWrapDR hv hπ hQs hrK hR hwg hst himg (.deadLe hγd) hsv hf hc hbd
    · exact (hnrf ⟨hβ, hsv, hγd, hfv⟩).elim

/-- **ActNORM of `M` below an activated reserved loan inside a fold** (round m35, ACT-OTHER's
    R-NF slice with a good image header and the tie's full-form outcome,
    `Env.ActOtherOpen.rnfNorm`):
    as `Env.exitLiveWalk_arlNormFull`, for `u = ARL(…, β, τ_f, FML(γ, v))` at a pinned (not
    necessarily visible) path `Q`, `M`'s image structural in `τ_f` and no mutable borrow crossed
    on `R` (`hnc`). The re-check of `u` is read off its well-formedness at the folded spine, as in
    `Env.exitLiveWalk_rnfWrapDR` (RightForget at a live `β` excluded by `hnrf`); a Dead-Right
    node judgement along `R` is WRAP-DR'd (`Env.ExitWrapDRStepAct.of_arlCrossing`). NORM's leaf
    comes from the tie at its hidden-free index `Α'` (`hsub`, `hfree`), not from the re-check's
    index (which may hold hidden lifetimes inside a fold): with the region `∅` the leaf does not
    depend on the index (`BC.SubtypeTF.mutBorrow_none_reindex_m35w4`). -/
theorem Env.exitLiveWalk_rnfNorm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hpQ : root.PinAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R)
    (hnc : (∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) ∨ ¬ Ω.OutsideCurFrame π)
    {b : Option Lifetime} {τ'_p τ'_c img : BC.Ty} {Α' : BC.LftSet}
    (hst : BC.Ty.StructAt τ_f (PathElems.toBCS R) img) (himg : Env.ArlMBImg img b τ'_p τ'_c)
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.mutBorrow (some α) τ_p w.toBC)
      (.mutBorrow b τ'_p τ'_c))
    (hfree : ∀ η, some η ∈ Α' → η ∉ Ω.hidden.toFinset) (hb : BC.LftDead (Env.hctx Γ Ω) b)
    (hfull : HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p)
    (hnrf : ¬ Env.ArlTopRFLive D Δ Γ Ω root Q β τ_f γ v) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  have hwfK := Value.WellFormed.read_at_spine hrK
    (hwfL.bindingsWf _ (List.mem_of_getElem? hv.get)) hQs
  have hτfwf : τ_f.WellFormed D Δ.toBC :=
    (BC.Ty.WellFormed.resLoan_iff.mp hwfK.2.1).2.2.2.2.1
  obtain ⟨-, -, hwfc, hty⟩ := hwfK
  have hwfσc : (Value.fakeMutLoan γ v).toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  have htf := BC.Subtype.toTransFree hD hwfσc hty
  simp only [Value.toBC] at htf hwfσc
  have hσR := Read.structAt_toBC hrM hR
  simp only [Value.toBC] at hσR
  have hwfσ : v.toBC.WellFormed D Δ.toBC := (BC.Ty.WellFormed.mutLoan_iff.mp hwfσc).1
  have hσ : v.toBC.StructHead := hσR.structHead trivial
  have hτ : Env.ArlTopOK τ_f := by
    rcases himg with rfl | ⟨a', rfl⟩
    · exact .inr (.inl (hst.structHead trivial))
    · generalize PathElems.toBCS R = P at hst
      cases hst with
      | nil => exact .inr (.inr ⟨_, _, _, _, rfl⟩)
      | box _ => exact .inr (.inl trivial)
      | tuple _ _ => exact .inr (.inl trivial)
      | cons _ _ => exact .inr (.inl trivial)
      | mutBorrow _ => exact .inr (.inl trivial)
  -- the re-check of `u` in `Γ^Ω`: the congruence, or RightForget at a dead `β`
  have hcong : BC.LftLe (Env.hctx Γ Ω) γ β ∧
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f := by
    rcases BC.SubtypeTF.mutLoan_botAt_inv_live_arlCases hD htf hwfσc hσ hτ with
      ⟨hle, hsv⟩ | ⟨hγd, hsv, hfv⟩
    · exact ⟨hle, hsv⟩
    · by_cases hβ : BC.LftDead (Env.hctx Γ Ω) β
      · rw [BC.LftCtx.kill_eq_of_dead hβ] at hγd hsv
        exact ⟨.deadLe hγd, hsv⟩
      · exact (hnrf ⟨hβ, hsv, hγd, hfv⟩).elim
  obtain ⟨hle, hsv⟩ := hcong
  by_cases hDR : BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f (PathElems.toBCS R)
  · obtain ⟨out, hstep, hgate⟩ := Env.ExitWrapDRStepAct.of_arlCrossing
        hwfL hhw hv.get hQs hrK hR hle hsv
      hDR (hv.crossNonSubjCur_m233A (S₁ := []) (by rw [hπ]; simp))
    exact Env.walkOutcome_wdr hv.inv (.inl hstep)
      ((Env.WdrOuterOK_m280A.of_noCross hnc).gate (.inl hstep) hgate)
  have hcP : (Value.fakeMutLoan γ v).LoanSpineAlong false (.loan :: R) :=
    Value.StructAlong.loanSpine R hR
  have hrc : Read (.fakeMutLoan γ v) (.loan :: R) (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) :=
    Read.cons_iff.mpr ⟨v, rfl, hrM⟩
  have hnwf : (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (.fakeMutLoan γ v)
        (.loan :: R)) :=
    Value.WellFormed.read_at_spine hrc hwfc (Value.LoanSpineAlong.foldedSpine _ hcP)
  have hwM := (hnwf.weak hD).toBCWF
  simp only [Value.toBC] at hwM
  have hwM₀ : (BC.Ty.mutBorrow (none : Option Lifetime) τ_p w.toBC).WellFormed D Δ.toBC := by
    obtain ⟨h₁, h₂, h₃, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwM
    exact BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨h₁, h₂, h₃, BC.LftVar.LC_ofOpt [] none⟩
  -- NORM's leaf, at the tie's hidden-free index
  have hfilt := Env.filterLe_hiddenUnprot_dead hhw hv.view_hidden hv.view_unprot hfree
  have hleaf₀ := (BC.SubtypeTF.mutBorrow_none_of_deadRegion_alpha hD hsub hb hfilt hwM).resolve_right
    fun h => h.2 hfull
  refine Env.exitLiveWalk_arlNormCore hv hπ hQs (hnc.elim (fun h => .inr (.inl h)) (.inr ∘ .inr))
    (fun ho => hnc.elim (fun h => .of_noCrossLoan_m118A h) (fun h => absurd ho h)) hrK hR
    (fun v' hwv => ?_) hfull
    (fun _ _ q R₁ S _ _ _ _ _ _ _ _ _ hR₁ hSne hcr' hqpos _ _ hout => hnc.elim
      (fun h => (h R₁ S hR₁ hSne _ _ _ _ _ _ hcr').elim)
      (fun h => absurd (by
        have h' := Env.OutsideCurFrame.of_update_m146D hout
        unfold Env.OutsideCurFrame at h' ⊢
        rw [← hqpos]
        exact h') h))
  have hrep := Write.toBC_replaceAt_struct R hR hrM hwv
  simp only [Value.toBC] at hrep
  rcases BC.SubtypeTF.structPath_inv hσR hwfσ hsv with ⟨τu, hstu, -, hrepc⟩ |
      ⟨Q₁, e, Q₂, τ₁, hQ, hst₁, hn⟩ | hdr
  rotate_left
  · rw [hQ] at hst
    exact absurd (hst.prefix_structHead hst₁) hn
  · exact (hDR hdr).elim
  cases hstu.det hst
  have hleaf := himg.intro (hst.wellFormed hτfwf)
    (BC.SubtypeTF.mutBorrow_none_reindex_m35w4
      (Α' := BC.Ty.alphaS (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC
        (PathElems.toBCS R)) hD hleaf₀ hwM₀)
  have hnew := hrepc _ _ hrep hleaf
  simp only [Value.toBC]
  exact (BC.SubtypeTF.mutLoan rfl rfl hle hnew).toSubtype

/-- **ActNORM or WRAP-DR of `M` below an activated reserved loan inside a fold, through the
    transparent layers** (round m35, ACT-OTHER's R-NF slice with a good image header, the image
    reached through loan layers or an ADT field): the descent of `u`'s re-check
    (`Env.arl_mDescentRes`, at a pinned path) finds `M`'s image `&b mut (τ'_p | τ'_c)` — the one
    the tie relates `M` to — with the rebuild `hrb` at its index `Α''`. With `M`'s full form and no
    mutable borrow crossed on `R`: ActNORM (`Env.exitLiveWalk_arlNormCore`), NORM's leaf built at
    the tie's hidden-free index and moved to `Α''` (`BC.SubtypeTF.mutBorrow_none_reindex_m35w4`).
    With `M` forgettable and compatible: WRAP-DR of `M` (`Env.exitLiveWalk_arlWrapDRM`, the
    reflexive leaf). -/
theorem Env.exitLiveWalk_rnfLayered {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hpQ : root.PinAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R)
    (hwg : Env.WdrOuterOK_m280A D Δ Γ Ω π v R) {b : Option Lifetime} {τ'_p τ'_c : BC.Ty} {Α' Α'' : BC.LftSet}
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.mutBorrow (some α) τ_p w.toBC)
      (.mutBorrow b τ'_p τ'_c))
    (hfree : ∀ η, some η ∈ Α' → η ∉ Ω.hidden.toFinset) (hb : BC.LftDead (Env.hctx Γ Ω) b)
    (hpath : BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) (PathElems.toBCS R)
      (.mutBorrow (BC.LftVar.ofOpt b) τ'_p τ'_c))
    (hrb : ∀ w' σ', BC.Ty.ReplaceAt v.toBC (PathElems.toBCS R)
        (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'' w' (.mutBorrow (BC.LftVar.ofOpt b) τ'_p τ'_c) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (.mutLoan (BC.LftVar.ofOpt γ) σ') (.mutLoan (BC.LftVar.ofOpt β) τ_f))
    (hout : (HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p ∧
        ((∀ R₁ S, R = R₁ ++ S → S ≠ [] →
          ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) ∨
          ¬ Ω.OutsideCurFrame π)) ∨
      (BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false (.mutBorrow (some α) τ_p w.toBC) ∧
        BC.Compat D (.mutBorrow (some α) τ_p w.toBC) (.mutBorrow b τ'_p τ'_c))) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  simp only [Value.toBC] at hrb
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ (List.mem_of_getElem? hget))
    hQs
  have hτfwf : τ_f.WellFormed D Δ.toBC :=
    (BC.Ty.WellFormed.resLoan_iff.mp hwfK.2.1).2.2.2.2.1
  have hXwf : (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hτfwf, BC.LftVar.LC_ofOpt [] β⟩
  obtain ⟨-, -, hwfc, -⟩ := hwfK
  have himgwf := hpath.wellFormed hD hXwf
  rcases hout with ⟨hfull, hnc⟩ | ⟨hfM, hcM⟩
  swap
  · have hXv : (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).ValidLifetimes (Env.hctx Γ Ω) := by
      have halK : (Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).AllValidLifetimes
          (Env.hctx Γ Ω) :=
        (hwfL.allLive_read_hctx (EnvRead.base (π := ⟨π.pos, []⟩)
          (by simp [Env.lookup, hget]) (.base rfl rfl))).read hrK
      obtain ⟨-, hβv, -, -, -, hτfv⟩ := halK
      exact BC.Ty.ValidLifetimes_mutLoan.mpr
        ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt] using BC.LftValidV_ofOpt.mpr hβv, hτfv⟩
    refine Env.exitLiveWalk_arlWrapDRM hv hπ hQs hrK hR hwg hfM hcM hb
      (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using himgwf)
      (BC.Ty.allValidLifetimes_iff_lifetimes.mpr fun z hz =>
        BC.Ty.allValidLifetimes_iff_lifetimes.mp hXv z
          (hpath.lifetimes_subset (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hz)))
      fun v' hwv => ?_
    have hrep := Write.toBC_replaceAt_struct R hR hrM hwv
    simp only [Value.toBC] at hrep
    have hnew := hrb _ _ hrep (.refl (by simp))
    simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using hnew.toSubtype
  have hcP : (Value.fakeMutLoan γ v).LoanSpineAlong false (.loan :: R) :=
    Value.StructAlong.loanSpine R hR
  have hrc : Read (.fakeMutLoan γ v) (.loan :: R) (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) :=
    Read.cons_iff.mpr ⟨v, rfl, hrM⟩
  have hnwf : (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (.fakeMutLoan γ v)
        (.loan :: R)) :=
    Value.WellFormed.read_at_spine hrc hwfc (Value.LoanSpineAlong.foldedSpine _ hcP)
  have hwM := (hnwf.weak hD).toBCWF
  simp only [Value.toBC] at hwM
  have hwM₀ : (BC.Ty.mutBorrow (none : Option Lifetime) τ_p w.toBC).WellFormed D Δ.toBC := by
    obtain ⟨h₁, h₂, h₃, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwM
    exact BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨h₁, h₂, h₃, BC.LftVar.LC_ofOpt [] none⟩
  have hfilt := Env.filterLe_hiddenUnprot_dead hhw hv.view_hidden hv.view_unprot hfree
  have hleaf₀ := (BC.SubtypeTF.mutBorrow_none_of_deadRegion_alpha hD hsub hb hfilt hwM).resolve_right
    fun h => h.2 hfull
  have hleaf := BC.SubtypeTF.mutBorrow_none_reindex_m35w4 (Α' := Α'') hD hleaf₀ hwM₀
  refine Env.exitLiveWalk_arlNormCore hv hπ hQs (hnc.elim (fun h => .inr (.inl h)) (.inr ∘ .inr))
    (fun ho => hnc.elim (fun h => .of_noCrossLoan_m118A h) (fun h => absurd ho h)) hrK hR
    (fun v' hwv => ?_) hfull
    (fun _ _ q R₁ S _ _ _ _ _ _ _ _ _ hR₁ hSne hcr' hqpos _ _ hout => hnc.elim
      (fun h => (h R₁ S hR₁ hSne _ _ _ _ _ _ hcr').elim)
      (fun h => absurd (by
        have h' := Env.OutsideCurFrame.of_update_m146D hout
        unfold Env.OutsideCurFrame at h' ⊢
        rw [← hqpos]
        exact h') h))
  have hrep := Write.toBC_replaceAt_struct R hR hrM hwv
  simp only [Value.toBC] at hrep
  have hnew := hrb _ _ hrep (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hleaf)
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]
  exact hnew.toSubtype

/-- **Walk branch (b), a Dead-Right node judgement at a prefix of `M`'s image path** (#25 of
    `reports/bc3-inv-deadright.md`, the third disjunct of `BC.SubtypeTF.ArlPreJ`, round m4): the
    descent of `u`'s re-check meets, at the prefix `P₁` of `M`'s image path in `toBC v`, a node `u₁`
    related to the target node `t` (a borrow type with a dead region) only by
    Subtype-MutableBorrow/SharedBorrow-Dead-Right. `R` crosses no mutable borrow (`hnc`), so `u₁`
    is `M`'s own image (a strict prefix would be a crossed mutable borrow type, or a box, tuple or
    constructor type, incompatible with a borrow type) and `t` a mutable borrow type: `M` is
    WRAP-DR'd into `DMB(b, τ'_p, τ'_p, τ'_c, τ'_c, some M)` (`Env.ExitWrapDRStepAct.of_node`), the
    re-check rebuilt by `hrb` with the reflexive leaf; sixth outcome. -/
theorem Env.exitLiveWalk_arlNonStruct_loanDR {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hQs : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R)
    (hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u))
    {P₁ P₂ : BC.PathElems} {u₁ t : BC.Ty} {Α' : BC.LftSet}
    (hP : PathElems.toBCS R = P₁ ++ P₂) (hσN : BC.Ty.StructAt v.toBC P₁ u₁)
    (hpath : BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) P₁ t)
    (hj : ((∃ (b : Option Lifetime) (τ'_p τ'_c : BC.Ty), t = .mutBorrow b τ'_p τ'_c ∧
        BC.LftDead (Env.hctx Γ Ω) b) ∨
      (∃ (b : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow b τ' ∧
        BC.LftDead (Env.hctx Γ Ω) b)) ∧
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false u₁ ∧ BC.Compat D u₁ t)
    (hrb : ∀ w σ', BC.Ty.ReplaceAt v.toBC P₁ u₁ w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (.mutLoan (BC.LftVar.ofOpt γ) σ') (.mutLoan (BC.LftVar.ofOpt β) τ_f)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  obtain ⟨hdead, hf, hc⟩ := hj
  have hσR := Read.structAt_toBC hrM hR
  simp only [Value.toBC] at hσR
  rw [hP] at hσR
  obtain ⟨N₁, hσN₁, hNM⟩ := BC.Ty.StructAt.split_arlShapes hσR
  cases hσN.det hσN₁
  -- `u₁` is `M`'s image: `P₂ = []`
  have hnm := hR.noMutBC_arlShapes hnc
  have hts : ∃ (b : Option BC.LftVar) (x y : BC.Ty), t = .mutBorrow b x y ∨ t = .shrBorrow b y := by
    rcases hdead with ⟨b, τ'_p, τ'_c, rfl, -⟩ | ⟨b, τ', rfl, -⟩
    · exact ⟨_, τ'_p, τ'_c, .inl rfl⟩
    · exact ⟨_, τ', τ', .inr rfl⟩
  obtain ⟨tb, tx, ty, htt⟩ := hts
  have hsh := hc.toShape
  obtain rfl : P₂ = [] := by
    cases hNM with
    | nil => rfl
    | box _ =>
        rcases htt with rfl | rfl
        · simp [BC.Ty.shape] at hsh
        · simp [BC.Ty.shape] at hsh
    | tuple _ _ =>
        rcases htt with rfl | rfl
        · simp [BC.Ty.shape] at hsh
        · simp [BC.Ty.shape] at hsh
    | cons _ _ =>
        rcases htt with rfl | rfl
        · simp [BC.Ty.shape] at hsh
        · simp [BC.Ty.shape] at hsh
    | @mutBorrow b' p' c' _ P₂' _ =>
        exact (hnm P₁ P₂' b' p' c' (by rw [hP]) hσN).elim
  cases hNM
  rw [List.append_nil] at hP
  -- `t` is a mutable borrow type (`M`'s image is one)
  obtain ⟨b, τ'_p, τ'_c, rfl, hbd⟩ : ∃ (b : Option Lifetime) (τ'_p τ'_c : BC.Ty),
      t = .mutBorrow b τ'_p τ'_c ∧ BC.LftDead (Env.hctx Γ Ω) b := by
    rcases hdead with h | ⟨b, τ', rfl, -⟩
    · exact h
    · simp [BC.Ty.shape] at hsh
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ (List.mem_of_getElem? hget))
    hQs
  have hτfwf : τ_f.WellFormed D Δ.toBC :=
    (BC.Ty.WellFormed.resLoan_iff.mp hwfK.2.1).2.2.2.2.1
  have hXwf : (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hτfwf, BC.LftVar.LC_ofOpt [] β⟩
  have halK : (Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).AllValidLifetimes
      (Env.hctx Γ Ω) :=
    (hwfL.allLive_read_hctx (EnvRead.base (π := ⟨π.pos, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨-, hβv, -, -, -, hτfv⟩ := halK
  have hXv : (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).ValidLifetimes (Env.hctx Γ Ω) :=
    BC.Ty.ValidLifetimes_mutLoan.mpr
      ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt] using BC.LftValidV_ofOpt.mpr hβv, hτfv⟩
  have hvT : (BC.Ty.mutBorrow b τ'_p τ'_c).ValidLifetimes (Env.hctx Γ Ω) :=
    BC.Ty.allValidLifetimes_iff_lifetimes.mpr fun z hz =>
      BC.Ty.allValidLifetimes_iff_lifetimes.mp hXv z (hpath.lifetimes_subset hz)
  have hvP : v.LoanSpineAlong false R := Value.StructAlong.loanSpine R hR
  have hcP : (Value.fakeMutLoan γ v).LoanSpineAlong false (.loan :: R) := hvP
  obtain ⟨out, hstep, hgate⟩ := Env.ExitWrapDRStepAct.of_node
    hwfL hhw hget hQs hrK rfl rfl hwfK
    hwfK.2.2.1 hcP
    (Read.cons_iff.mpr ⟨v, rfl, hrM⟩) (Value.fakeMutLoan_struct_hardInit_wdr hR hrM)
    (by simpa only [Value.toBC] using hf) hbd
    (by simpa only [Value.toBC] using hc) (hpath.wellFormed hD hXwf) hvT (fun c' hw => by
      obtain ⟨v', hwv⟩ := read_write_exists hrM (.deadMutBorrow b τ'_p τ'_p τ'_c τ'_c
        (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)))
      obtain rfl := Write.det hw (.fakeMutLoan rfl rfl rfl hwv)
      have hrep := Write.toBC_replaceAt_struct R hR hrM hwv
      simp only [Value.toBC] at hrep
      rw [hP] at hrep
      have hre := hrb _ _ hrep (.refl (by simp))
      simpa only [Value.toBC, Value.actStored, BC.LftVar.monadLift_eq_ofOpt] using hre.toSubtype)
    (hv.crossNonSubjCur_m233A (S₁ := []) (by rw [hπ]; simp))
  exact Env.walkOutcome_wdr hv.inv (.inl hstep)
    fun _ => hgate (Value.NoMbCross_m280A.fakeLoan (v := v) (R := R) hnc γ)

/-- **Walk branch (b), a Dead-Right node judgement at a prefix of `M`'s image path, crossings
    allowed** (round m23, row (2) of `Env.exitLiveWalk_arlCrossOther_res`): as
    `Env.exitLiveWalk_arlNonStruct_loanDR` without `hnc`. The node `u₁` at `P₁` is compatible with
    a borrow type, so it is `M`'s own image or the image of a mutable borrow `E` crossed on `R`
    (`Value.StructAlong.mutBorrow_of_toBC_wdr`); that borrow is WRAP-DR'd
    (`Env.ExitWrapDRStepAct.of_node`), the re-check rebuilt by `hrb` with the reflexive leaf. The
    crossed borrows above it keep their FKS clauses in W-DR's facts (good headers; bad headers:
    round m25's row `ungated`, deleted round m280A — the caller's `hwg`,
    `Env.WdrOuterOK_m280A`, gives the gate in an outer frame). -/
theorem Env.exitLiveWalk_arlNonStruct_loanDRX {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hQs : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R)
    (hwg : Env.WdrOuterOK_m280A D Δ Γ Ω π v R)
    {P₁ P₂ : BC.PathElems} {u₁ t : BC.Ty} {Α' : BC.LftSet}
    (hP : PathElems.toBCS R = P₁ ++ P₂) (hσN : BC.Ty.StructAt v.toBC P₁ u₁)
    (hpath : BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) P₁ t)
    (hj : ((∃ (b : Option Lifetime) (τ'_p τ'_c : BC.Ty), t = .mutBorrow b τ'_p τ'_c ∧
        BC.LftDead (Env.hctx Γ Ω) b) ∨
      (∃ (b : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow b τ' ∧
        BC.LftDead (Env.hctx Γ Ω) b)) ∧
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false u₁ ∧ BC.Compat D u₁ t)
    (hrb : ∀ w σ', BC.Ty.ReplaceAt v.toBC P₁ u₁ w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (.mutLoan (BC.LftVar.ofOpt γ) σ') (.mutLoan (BC.LftVar.ofOpt β) τ_f)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  obtain ⟨hdead, hf, hc⟩ := hj
  have hσR := Read.structAt_toBC hrM hR
  simp only [Value.toBC] at hσR
  rw [hP] at hσR
  obtain ⟨N₁, hσN₁, hNM⟩ := BC.Ty.StructAt.split_arlShapes hσR
  cases hσN.det hσN₁
  have hts : ∃ (b : Option BC.LftVar) (x y : BC.Ty), t = .mutBorrow b x y ∨ t = .shrBorrow b y := by
    rcases hdead with ⟨b, τ'_p, τ'_c, rfl, -⟩ | ⟨b, τ', rfl, -⟩
    · exact ⟨_, τ'_p, τ'_c, .inl rfl⟩
    · exact ⟨_, τ', τ', .inr rfl⟩
  obtain ⟨tb, tx, ty, htt⟩ := hts
  have hsh := hc.toShape
  -- the node is a value-level mutable borrow `E` at `R_E` (`M` itself, or a crossed one)
  obtain ⟨R_E, S_E, ℓE, β₀E, βE, σ0E, σE, uE, hRE, hPE, hrE⟩ : ∃ (R_E S_E : PathElems)
      (ℓE : LoanId) (β₀E : Lifetime) (βE : Option Lifetime) (σ0E σE : BC.Ty) (uE : Value),
      R = R_E ++ S_E ∧ PathElems.toBCS R_E = P₁ ∧ Read v R_E (.mutBorrow ℓE β₀E βE σ0E σE uE) := by
    cases hNM with
    | nil =>
        rw [List.append_nil] at hP
        exact ⟨R, [], ℓ, α₀, some α, τ_p_0, τ_p, w, (List.append_nil _).symm, hP, hrM⟩
    | box _ =>
        rcases htt with rfl | rfl
        · simp [BC.Ty.shape] at hsh
        · simp [BC.Ty.shape] at hsh
    | tuple _ _ =>
        rcases htt with rfl | rfl
        · simp [BC.Ty.shape] at hsh
        · simp [BC.Ty.shape] at hsh
    | cons _ _ =>
        rcases htt with rfl | rfl
        · simp [BC.Ty.shape] at hsh
        · simp [BC.Ty.shape] at hsh
    | mutBorrow _ =>
        obtain ⟨R_E, S₀, ℓE, β₀E, βE, σ0E, σE, uE, hRE, hPE, hrE⟩ :=
          hR.mutBorrow_of_toBC_wdr hP hσN
        exact ⟨R_E, _, ℓE, β₀E, βE, σ0E, σE, uE, hRE, hPE, hrE⟩
  have hR_E : v.StructAlong R_E := (Value.StructAlong.split_fw (hRE ▸ hR) hrE).1
  have hσE := Read.structAt_toBC hrE hR_E
  rw [hPE] at hσE
  cases hσN.det hσE
  -- `t` is a mutable borrow type (`E`'s image is one)
  obtain ⟨b, τ'_p, τ'_c, rfl, hbd⟩ : ∃ (b : Option Lifetime) (τ'_p τ'_c : BC.Ty),
      t = .mutBorrow b τ'_p τ'_c ∧ BC.LftDead (Env.hctx Γ Ω) b := by
    rcases hdead with h | ⟨b, τ', rfl, -⟩
    · exact h
    · simp [Value.toBC, BC.Ty.shape] at hsh
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ (List.mem_of_getElem? hget))
    hQs
  have hτfwf : τ_f.WellFormed D Δ.toBC :=
    (BC.Ty.WellFormed.resLoan_iff.mp hwfK.2.1).2.2.2.2.1
  have hXwf : (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hτfwf, BC.LftVar.LC_ofOpt [] β⟩
  have halK : (Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).AllValidLifetimes
      (Env.hctx Γ Ω) :=
    (hwfL.allLive_read_hctx (EnvRead.base (π := ⟨π.pos, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨-, hβv, -, -, -, hτfv⟩ := halK
  have hXv : (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).ValidLifetimes (Env.hctx Γ Ω) :=
    BC.Ty.ValidLifetimes_mutLoan.mpr
      ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt] using BC.LftValidV_ofOpt.mpr hβv, hτfv⟩
  have hvT : (BC.Ty.mutBorrow b τ'_p τ'_c).ValidLifetimes (Env.hctx Γ Ω) :=
    BC.Ty.allValidLifetimes_iff_lifetimes.mpr fun z hz =>
      BC.Ty.allValidLifetimes_iff_lifetimes.mp hXv z (hpath.lifetimes_subset hz)
  have hvP : v.LoanSpineAlong false R_E := Value.StructAlong.loanSpine R_E hR_E
  have hcP : (Value.fakeMutLoan γ v).LoanSpineAlong false (.loan :: R_E) := hvP
  obtain ⟨out, hstep, hgate⟩ := Env.ExitWrapDRStepAct.of_node
    hwfL hhw hget hQs hrK rfl rfl hwfK
    hwfK.2.2.1 hcP
    (Read.cons_iff.mpr ⟨v, rfl, hrE⟩) (Value.fakeMutLoan_struct_hardInit_wdr hR_E hrE)
    hf hbd hc (hpath.wellFormed hD hXwf) hvT (fun c' hw => by
      obtain ⟨v', hwv⟩ := read_write_exists hrE (.deadMutBorrow b τ'_p τ'_p τ'_c τ'_c
        (some (.mutBorrow ℓE β₀E βE σ0E σE uE)))
      obtain rfl := Write.det hw (.fakeMutLoan rfl rfl rfl hwv)
      have hrep := Write.toBC_replaceAt_struct R_E hR_E hrE hwv
      rw [hPE] at hrep
      have hre := hrb _ _ hrep (.refl (by simp [Value.toBC]))
      simpa only [Value.toBC, Value.actStored, BC.LftVar.monadLift_eq_ofOpt] using hre.toSubtype)
    (hv.crossNonSubjCur_m233A (S₁ := S_E) (by rw [hπ, hRE]; simp))
  exact Env.walkOutcome_wdr hv.inv (.inl hstep)
    ((hwg.mono fun h =>
      (Value.NoMbCross_m280A.prefix (R₂ := S_E) (hRE ▸ h)).fakeLoan γ).gate (.inl hstep) hgate)

/-- **ARL-NS-LOAN through loan types: the whole loan judged Dead-Right** (round m5; the loan-level
    remainder of #25 of `reports/bc3-inv-deadright.md`, formerly the residue
    `Env.exitLiveWalk_arlLoanLevelDR_residue`). The descent of `u`'s re-check passes transparent
    -Right layers of `⌊β mut τ_f⌋` down to a borrow type `t` with a dead region that the whole fake
    loan `mut_loan γ (toBC v)` passes by Subtype-MutableBorrow/SharedBorrow-Dead-Right (forgettable,
    compatible with `t`). As for a `⊥` (`Env.exitLiveWalk_arlNonStruct_loanBotLoan`): with no
    mutable borrow crossed on `R`, `M` is wrapped as `⊥(some M) (toBC M)`; the new loan is still
    forgettable and compatible with `t`, so it passes the same Dead-Right rule and the layers
    rebuild the re-check. -/
theorem Env.exitLiveWalk_arlLoanLevelDR {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hQs : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R)
    (hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u))
    {t : BC.Ty} {Α' : BC.LftSet}
    (hpath : BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) [] t)
    (hj : ((∃ (b : Option Lifetime) (τ'_p τ'_c : BC.Ty), t = .mutBorrow b τ'_p τ'_c ∧
        BC.LftDead (Env.hctx Γ Ω) b) ∨
      (∃ (b : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow b τ' ∧
        BC.LftDead (Env.hctx Γ Ω) b)) ∧
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) ∧
      BC.Compat D (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) t)
    (hrb : ∀ s, BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' s t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) s
        (.mutLoan (BC.LftVar.ofOpt β) τ_f)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨hjt, hfL, hcL⟩ := hj
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ (List.mem_of_getElem? hget))
    hQs
  have hτfwf : τ_f.WellFormed D Δ.toBC :=
    (BC.Ty.WellFormed.resLoan_iff.mp hwfK.2.1).2.2.2.2.1
  have hXwf : (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hτfwf, BC.LftVar.LC_ofOpt [] β⟩
  obtain ⟨v', hwv⟩ := read_write_exists hrM
    (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
      (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC)
  obtain ⟨-, hwfσc, hwfv, -, hσR, hrep, hwM⟩ :=
    Env.arlWrapM_recheckInputs hwfL hget hQs hrK hR hrM hwv
  simp only [Value.toBC] at hrep hwM
  simp only [BC.LftVar.monadLift_eq_ofOpt] at hwfσc
  have hnm := hR.noMutBC_arlShapes hnc
  have hbpv : BC.Ty.BotPromisesAlong D (BC.Ty.mutBorrow (some α) τ_p w.toBC) v.toBC
      (PathElems.toBCS R) := BC.Ty.botPromisesAlong_noMut_arlShapes hσR hnm
  have hh := hfL.forgetHead hD hwfσc
  simp only [BC.ForgetHead, BC.LftVar.toFree?_ofOpt] at hh
  obtain ⟨hdead, hfσ, -⟩ := hh
  have hfσ' := BC.Forgettable.replaceAt_bot_pre hD (.reflOld rfl) hrep hwfv hbpv hfσ
  have hcσ : BC.Compat D v.toBC v'.toBC :=
    hrep.compat hwfv (.symm (.bot rfl (.reflOld rfl)))
  have hc₁ : BC.Compat D (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) v'.toBC :=
    .mutLoan (α := γ) (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hcσ
  have hc₂ : BC.Compat D (.mutLoan (BC.LftVar.ofOpt γ) v'.toBC) v'.toBC :=
    .mutLoan (α := γ) (by simp only [BC.LftVar.monadLift_eq_ofOpt]) (.reflOld rfl)
  have hcL' : BC.Compat D (.mutLoan (BC.LftVar.ofOpt γ) v'.toBC) t :=
    hc₂.trans (hc₁.symm.trans hcL)
  have hfL' : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false
      (.mutLoan (BC.LftVar.ofOpt γ) v'.toBC) :=
    .mutLoan (β := γ) (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hfσ' hdead
  have hnew : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.mutLoan (BC.LftVar.ofOpt γ) v'.toBC) t := by
    rcases hjt with ⟨b, τ'_p, τ'_c, rfl, hb⟩ | ⟨b, τ', rfl, hb⟩
    · obtain ⟨hpc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp (hpath.wellFormed hD hXwf)
      exact .mutBorrowDeadRight rfl hb hfL' hpc hcL'
    · exact .shrBorrowDeadRight rfl hb hfL' hcL'
  have hre := hrb _ hnew
  obtain ⟨Α₁, ins₁, hfM⟩ := BC.Forgettable.descend hD hσR.forgetAt hwfv hfσ
  obtain ⟨out, hwAll, hstep, hkill, hleα⟩ :=
    Env.ExitWrapStep.of_arlWrapM_arlShapes hwfL hhw hget hQs hrK hR hrM hwv hfM
      (by simp only [Value.toBC]; exact .reflOld rfl) (by simpa only [Value.toBC] using hwM)
      (by simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using hre.toSubtype)
      (fun _ => Env.WrapCrossHAtIn.fml_of_noCross hnc)
      (.of_kept (.fml_of_noCross_m213A hnc))
  exact Env.exitLiveWalk_arlWrapOutcome_fw hv hπ hrK hget hwAll hstep hkill hleα hnc

/-- Inversion of a mutable loan type below a `⊥` (trans-free): Subtype-Bot, or
    Subtype-MutableLoan-Dead-Left. -/
theorem BC.SubtypeTF.mutLoan_bot_inv_arlLoan {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {γ : Option Lifetime} {σ A : BC.Ty}
    (h : BC.SubtypeTF D Δ Γ Α (.mutLoan (BC.LftVar.ofOpt γ) σ) (.bot A)) :
    (BC.Forgettable D Δ Γ Α false (.mutLoan (BC.LftVar.ofOpt γ) σ) ∧
        BC.Compat D A (.mutLoan (BC.LftVar.ofOpt γ) σ) ∧ A.WellFormed D Δ) ∨
      (BC.LftDead Γ γ ∧ BC.SubtypeTF D Δ Γ Α σ (.bot A)) := by
  cases h with
  | bot h0 h1 hf hc hw =>
      subst h0
      simp only [BC.Ty.bot.injEq] at h1
      subst h1
      exact .inl ⟨hf, hc, hw⟩
  | mutLoanDeadLeft h0 h1 hd hs =>
      simp only [BC.LftVar.monadLift_eq_ofOpt, BC.Ty.mutLoan.injEq, BC.LftVar.ofOpt_inj] at h0
      obtain ⟨rfl, rfl⟩ := h0
      subst h1
      exact .inr ⟨hd, hs⟩
  | _ => simp_all

/-- **ARL-NS-LOAN through loan types: the WRAP of `M` below a `⊥` passed by the whole loan**
    (round 26). The re-check of `u` passes transparent -Right layers of `⌊β mut τ_f⌋` down to a
    `⊥ A` that the whole fake loan `mut_loan γ (toBC v)` passes by Subtype-Bot (forgettable,
    compatible with `A`). With no mutable borrow crossed on `R`, `M` is wrapped as
    `⊥(some M) (toBC M)` (`Env.ExitWrapStep.of_arlWrapM_arlShapes`): the new loan is still
    forgettable (`BC.Forgettable.replaceAt_bot_pre` under Forgettable-MutableLoan) and compatible
    with `A` (`BC.Ty.ReplaceAt.compat`), so it passes the `⊥` and the layers rebuild the
    re-check (any source); `M`'s forgettability descends from the content's. -/
theorem Env.exitLiveWalk_arlNonStruct_loanBotLoan {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hQs : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R)
    (hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u))
    {A : BC.Ty} {Α' : BC.LftSet}
    (hNA : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.mutLoan (BC.LftVar.ofOpt γ) v.toBC)
      (.bot A))
    (hrb : ∀ s, BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' s (.bot A) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) s
        (.mutLoan (BC.LftVar.ofOpt β) τ_f)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  rcases BC.SubtypeTF.mutLoan_bot_inv_arlLoan hNA with ⟨hfL, hcL, hwA⟩ | ⟨hd, hσA⟩
  swap
  · refine Env.exitLiveWalk_arlNonStruct_loanBot hv hπ hQs hrK hR hnc (P₁ := [])
      (List.nil_append _).symm .nil hσA fun w' σ' hrep hw => ?_
    generalize v.toBC = σ₀ at hrep
    cases hrep
    exact hrb _ (.mutLoanDeadLeft (by simp only [BC.LftVar.monadLift_eq_ofOpt]) rfl hd hw)
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  obtain ⟨v', hwv⟩ := read_write_exists hrM
    (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
      (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC)
  obtain ⟨-, hwfσc, hwfv, -, hσR, hrep, hwM⟩ :=
    Env.arlWrapM_recheckInputs hwfL hget hQs hrK hR hrM hwv
  simp only [Value.toBC] at hrep hwM
  simp only [BC.LftVar.monadLift_eq_ofOpt] at hwfσc
  have hnm := hR.noMutBC_arlShapes hnc
  have hbpv : BC.Ty.BotPromisesAlong D (BC.Ty.mutBorrow (some α) τ_p w.toBC) v.toBC
      (PathElems.toBCS R) := BC.Ty.botPromisesAlong_noMut_arlShapes hσR hnm
  have hh := hfL.forgetHead hD hwfσc
  simp only [BC.ForgetHead, BC.LftVar.toFree?_ofOpt] at hh
  obtain ⟨hdead, hfσ, -⟩ := hh
  have hfσ' := BC.Forgettable.replaceAt_bot_pre hD (.reflOld rfl) hrep hwfv hbpv hfσ
  have hcσ : BC.Compat D v.toBC v'.toBC :=
    hrep.compat hwfv (.symm (.bot rfl (.reflOld rfl)))
  have hc₁ : BC.Compat D (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) v'.toBC :=
    .mutLoan (α := γ) (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hcσ
  have hc₂ : BC.Compat D (.mutLoan (BC.LftVar.ofOpt γ) v'.toBC) v'.toBC :=
    .mutLoan (α := γ) (by simp only [BC.LftVar.monadLift_eq_ofOpt]) (.reflOld rfl)
  have hcL' : BC.Compat D A (.mutLoan (BC.LftVar.ofOpt γ) v'.toBC) :=
    hcL.trans (hc₁.trans hc₂.symm)
  have hnew : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.mutLoan (BC.LftVar.ofOpt γ) v'.toBC)
      (.bot A) :=
    .bot rfl rfl (.mutLoan (β := γ) (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hfσ' hdead)
      hcL' hwA
  have hre := hrb _ hnew
  obtain ⟨Α₁, ins₁, hfM⟩ := BC.Forgettable.descend hD hσR.forgetAt hwfv hfσ
  obtain ⟨out, hwAll, hstep, hkill, hleα⟩ :=
    Env.ExitWrapStep.of_arlWrapM_arlShapes hwfL hhw hget hQs hrK hR hrM hwv hfM
      (by simp only [Value.toBC]; exact .reflOld rfl) (by simpa only [Value.toBC] using hwM)
      (by simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using hre.toSubtype)
      (fun _ => Env.WrapCrossHAtIn.fml_of_noCross hnc)
      (.of_kept (.fml_of_noCross_m213A hnc))
  exact Env.exitLiveWalk_arlWrapOutcome_fw hv hπ hrK hget hwAll hstep hkill hleα hnc

/-- **The whole fake loan passes a judgement that only needs it forgettable and compatible,
    crossings below it: the WRAP of the topmost crossed borrow `E` instead of `M`** (round m23,
    the core of `Env.exitLiveWalk_arlNonStruct_loanBotLoanE` / `…_loanDRLoanE`): no mutable borrow
    strictly above `E` (`hmin`), so the new loan stays forgettable
    (`BC.Forgettable.replaceAt_bot_pre`) and compatible with the old one, and `hnewF` re-checks it;
    a failed outer crossing fact is PIN-E at `E` (`Env.exitLiveWalk_arlCross_pinEX`); the outcome
    by `Env.exitLiveWalk_arlWrapOutcomeE`, no crossed borrow above `E`. -/
theorem Env.exitLiveWalk_arlNonStruct_loanLoanE_core {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hQs : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) {R_E S_E : PathElems}
    (hRE : R = R_E ++ S_E) {ℓE : LoanId} {β₀E : Lifetime} {βE : Option Lifetime}
    {σ0E σE : BC.Ty} {uE : Value} (hrE : Read v R_E (.mutBorrow ℓE β₀E βE σ0E σE uE))
    (hmin : ∀ Q₁' Q₂' (b : Option BC.LftVar) p c, PathElems.toBCS R_E = Q₁' ++ .deref :: Q₂' →
      BC.Ty.StructAt v.toBC Q₁' (.mutBorrow b p c) → False)
    {Α' : BC.LftSet}
    (hfL : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false (.mutLoan (BC.LftVar.ofOpt γ) v.toBC))
    (hnewF : ∀ s, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false s →
      BC.Compat D (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) s →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) s
        (.mutLoan (BC.LftVar.ofOpt β) τ_f)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  by_cases hcH : Ω.curFrame.bindings.length ≤ π.pos →
      Env.WrapCrossHAtIn D Δ Ω (.fakeMutLoan γ v) (.loan :: R_E)
        (.mutBorrow ℓE β₀E βE σ0E σE uE)
        (Value.mutBorrow ℓE β₀E βE σ0E σE uE).toBC (Env.hctx Γ.thaw Ω) Γ.frozen
  swap
  · exact Env.exitLiveWalk_arlCross_pinEX hv hπ hrK hRE hcH
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hR_E : v.StructAlong R_E := (Value.StructAlong.split_fw (hRE ▸ hR) hrE).1
  obtain ⟨v', hwv⟩ := read_write_exists hrE
    (.bot (some (.mutBorrow ℓE β₀E βE σ0E σE uE))
      (Value.mutBorrow ℓE β₀E βE σ0E σE uE).toBC)
  obtain ⟨-, hwfσc, hwfv, -, hσR, hrep, hwM⟩ :=
    Env.arlWrapM_recheckInputs hwfL hget hQs hrK hR_E hrE hwv
  simp only [Value.toBC] at hrep hwM
  simp only [BC.LftVar.monadLift_eq_ofOpt] at hwfσc
  have hbpv : BC.Ty.BotPromisesAlong D (BC.Ty.mutBorrow βE σE uE.toBC) v.toBC
      (PathElems.toBCS R_E) := BC.Ty.botPromisesAlong_noMut_arlShapes hσR hmin
  have hh := hfL.forgetHead hD hwfσc
  simp only [BC.ForgetHead, BC.LftVar.toFree?_ofOpt] at hh
  obtain ⟨hdead, hfσ, -⟩ := hh
  have hfσ' := BC.Forgettable.replaceAt_bot_pre hD (.reflOld rfl) hrep hwfv hbpv hfσ
  have hcσ : BC.Compat D v.toBC v'.toBC :=
    hrep.compat hwfv (.symm (.bot rfl (.reflOld rfl)))
  have hc₁ : BC.Compat D (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) v'.toBC :=
    .mutLoan (α := γ) (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hcσ
  have hc₂ : BC.Compat D (.mutLoan (BC.LftVar.ofOpt γ) v'.toBC) v'.toBC :=
    .mutLoan (α := γ) (by simp only [BC.LftVar.monadLift_eq_ofOpt]) (.reflOld rfl)
  have hre := hnewF _
    (.mutLoan (β := γ) (by simp only [BC.LftVar.monadLift_eq_ofOpt]) hfσ' hdead)
    (hc₁.trans hc₂.symm)
  obtain ⟨Α₁, ins₁, hfM⟩ := BC.Forgettable.descend hD hσR.forgetAt hwfv hfσ
  obtain ⟨out, hwAll, hstep, hkill, hleα⟩ :=
    Env.ExitWrapStep.of_arlWrapM_arlShapes hwfL hhw hget hQs hrK hR_E hrE hwv hfM
      (by simp only [Value.toBC]; exact .reflOld rfl) (by simpa only [Value.toBC] using hwM)
      (by simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using hre.toSubtype)
      hcH
      (.of_cf (fun hi => hv.actCrossKept_outer_m209C hπ hrK hR (.of_noCrossBC hR_E hmin) hi _ _)
        (hv.crossNonSubjCur_m233A (S₁ := S_E) (by rw [hπ, hRE]; simp)))
  refine Env.exitLiveWalk_arlWrapOutcomeE hv hrK hget hrE hwAll hstep hkill hleα
    fun q R₁ S ℓ' β₀ β' σ_0 σ u u₀ hR₁ hSne hcr' _ _ _ => ?_
  -- no mutable borrow is crossed above `E`
  exfalso
  obtain ⟨e₁, S', rfl⟩ : ∃ e₁ S', S = e₁ :: S' := by
    cases S with
    | nil => exact absurd rfl hSne
    | cons e₁ S' => exact ⟨e₁, S', rfl⟩
  have hsp := Value.StructAlong.split_fw (hR₁ ▸ hR_E) hcr'
  have he₁ : e₁ = .deref := by
    have h₂ := hsp.2
    cases e₁ with
    | deref => rfl
    | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.StructAlong] at h₂
  subst he₁
  have hc := Read.structAt_toBC hcr' hsp.1
  simp only [Value.toBC] at hc
  refine hmin _ (PathElems.toBCS S') _ _ _ ?_ hc
  rw [hR₁, PathElems.toBCS_append_ck]
  rfl

/-- **Subtype-Bot of the whole fake loan, crossings below it: the WRAP of the topmost crossed
    borrow `E` instead of `M`** (round m20; `Env.exitLiveWalk_arlNonStruct_loanBotLoan` with `E`
    for `M`; round m23: through `Env.exitLiveWalk_arlNonStruct_loanLoanE_core`). -/
theorem Env.exitLiveWalk_arlNonStruct_loanBotLoanE {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hQs : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) {R_E S_E : PathElems}
    (hRE : R = R_E ++ S_E) {ℓE : LoanId} {β₀E : Lifetime} {βE : Option Lifetime}
    {σ0E σE : BC.Ty} {uE : Value} (hrE : Read v R_E (.mutBorrow ℓE β₀E βE σ0E σE uE))
    (hmin : ∀ Q₁' Q₂' (b : Option BC.LftVar) p c, PathElems.toBCS R_E = Q₁' ++ .deref :: Q₂' →
      BC.Ty.StructAt v.toBC Q₁' (.mutBorrow b p c) → False)
    {A : BC.Ty} {Α' : BC.LftSet}
    (hfL : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false (.mutLoan (BC.LftVar.ofOpt γ) v.toBC))
    (hcL : BC.Compat D A (.mutLoan (BC.LftVar.ofOpt γ) v.toBC))
    (hwA : A.WellFormed D Δ.toBC)
    (hrb : ∀ s, BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' s (.bot A) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) s
        (.mutLoan (BC.LftVar.ofOpt β) τ_f)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w :=
  Env.exitLiveWalk_arlNonStruct_loanLoanE_core hv hπ hQs hrK hR hRE hrE hmin hfL
    fun s hfs hcs => hrb s (.bot rfl rfl hfs (hcL.trans hcs) hwA)

/-- **The whole fake loan judged Dead-Right, crossings below it: the WRAP of the topmost crossed
    borrow `E` instead of `M`** (round m23, row (4) of `Env.exitLiveWalk_arlCrossOther_res`;
    `Env.exitLiveWalk_arlLoanLevelDR` with `E` for `M`): the new loan is forgettable and compatible
    with the old one, so it passes the same Dead-Right rule against the dead borrow type `t`. -/
theorem Env.exitLiveWalk_arlNonStruct_loanDRLoanE {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hQs : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) {R_E S_E : PathElems}
    (hRE : R = R_E ++ S_E) {ℓE : LoanId} {β₀E : Lifetime} {βE : Option Lifetime}
    {σ0E σE : BC.Ty} {uE : Value} (hrE : Read v R_E (.mutBorrow ℓE β₀E βE σ0E σE uE))
    (hmin : ∀ Q₁' Q₂' (b : Option BC.LftVar) p c, PathElems.toBCS R_E = Q₁' ++ .deref :: Q₂' →
      BC.Ty.StructAt v.toBC Q₁' (.mutBorrow b p c) → False)
    {t : BC.Ty} {Α' : BC.LftSet}
    (hpath : BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) [] t)
    (hj : ((∃ (b : Option Lifetime) (τ'_p τ'_c : BC.Ty), t = .mutBorrow b τ'_p τ'_c ∧
        BC.LftDead (Env.hctx Γ Ω) b) ∨
      (∃ (b : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow b τ' ∧
        BC.LftDead (Env.hctx Γ Ω) b)) ∧
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) ∧
      BC.Compat D (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) t)
    (hrb : ∀ s, BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' s t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) s
        (.mutLoan (BC.LftVar.ofOpt β) τ_f)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨hjt, hfL, hcL⟩ := hj
  have hD : D.WellFormed := hv.inv.core.wellFormedAndLive.declsWf
  have hXwf : (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).WellFormed D Δ.toBC := by
    have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
      simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
    have hwfK := Value.WellFormed.read_at_spine hrK
      (hwfL.bindingsWf _ (List.mem_of_getElem? hv.get)) hQs
    exact BC.Ty.WellFormed.mutLoan_iff.mpr
      ⟨(BC.Ty.WellFormed.resLoan_iff.mp hwfK.2.1).2.2.2.2.1, BC.LftVar.LC_ofOpt [] β⟩
  refine Env.exitLiveWalk_arlNonStruct_loanLoanE_core hv hπ hQs hrK hR hRE hrE hmin hfL
    fun s hfs hcs => hrb s ?_
  have hcst : BC.Compat D s t := hcs.symm.trans hcL
  rcases hjt with ⟨b, τ'_p, τ'_c, rfl, hb⟩ | ⟨b, τ', rfl, hb⟩
  · obtain ⟨hpc, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp (hpath.wellFormed hD hXwf)
    exact .mutBorrowDeadRight rfl hb hfs hpc hcst
  · exact .shrBorrowDeadRight rfl hb hfs hcst

/-- A type read along an ARL descent path has its lifetimes among the source's. -/
theorem _root_.BorrowCheck.BC.Ty.ArlPathAt.lifetimes_subset_el {D : BC.DeclCtx} {X t : BC.Ty}
    {Q : BC.PathElems} (h : BC.Ty.ArlPathAt D X Q t) : t.lifetimes ⊆ X.lifetimes := by
  induction h with
  | nil => exact Finset.Subset.refl _
  | box _ ih => simpa only [BC.Ty.lifetimes] using ih
  | @tuple τs i τ u P hget _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [BC.Ty.lifetimes]
      exact (BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨τ, List.mem_of_getElem? hget, hx⟩)
  | @cons T n τs υs k υ u P hget _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [BC.Ty.lifetimes]
      exact (BC.Tactics.mem_foldl_union _ _ _ _).mpr (.inr ⟨υ, List.mem_of_getElem? hget, hx⟩)
  | mutBorrow _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | mutLoan _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | shrLoan _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [BC.Ty.lifetimes, Finset.mem_union]
      exact .inr hx
  | resLoan _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      tauto
  | resBorrow _ ih =>
      refine ih.trans fun x hx => ?_
      simp only [BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
      tauto
  | consAdt _ _ hF _ ih =>
      exact ih.trans fun x hx =>
        Env.fieldTypes_lifetimes_subset_arl (List.mem_of_getElem? hF) hx

/-- **ARL-NS-LOAN through loan types: WRAP-V-IN, self-typed** (rounds 26, 28). The descent of the
    re-check of `u` through the transparent layers of `⌊β mut τ_f⌋` (`BC.SubtypeTF.arlTop_inv`)
    ends at a prefix `P₁` of `M`'s image path where the node `N` of `v` passes a mutable loan type
    `⌊ρ mut τ'⌋` at a live `ρ` by Subtype-MutableLoan-RightForget, at any index `Α'` (also below a
    shared loan type: the self-typed VML has no index-sensitive premise, `reports/bc3-inv-arl.md`
    §1). `N` is wrapped as `VML(ρ, ρ, N, toBC N, [])` (`Env.ExitWrapVStep.of_inArl`); the new
    re-check is the descent's rebuild with the leaf `⌊ρ mut toBC N⌋ ≤ ⌊ρ mut τ'⌋`
    (`BC.SubtypeTF.selfRecheck_wrapV`). Fourth outcome, `Ω₁ = Ω`. -/
theorem Env.exitLiveWalk_arlNonStruct_loanVInG_m350B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R)
    {P₁ P₂ : BC.PathElems} {u₁ τ' : BC.Ty} {ρ : Option Lifetime} {Α' : BC.LftSet}
    (hsp : ∀ ρ₀, ρ = some ρ₀ → Env.WrapVSpine_m350B Γ Ω π.pos root Q ρ₀)
    (hP : PathElems.toBCS R = P₁ ++ P₂) (hst : BC.Ty.StructAt v.toBC P₁ u₁)
    (hpt : BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) P₁
      (.mutLoan (BC.LftVar.ofOpt ρ) τ'))
    (hρ : ¬ BC.LftDead (Env.hctx Γ Ω) ρ)
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α' u₁ τ')
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true u₁)
    (hrb : ∀ w σ', BC.Ty.ReplaceAt v.toBC P₁ u₁ w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (.mutLoan (BC.LftVar.ofOpt γ) σ') (.mutLoan (BC.LftVar.ofOpt β) τ_f))
    (hcr : (∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u) →
        ¬ Env.FksSubject Γ Ω ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩ β₀ ∧
          (¬ Ω.OutsideCurFrame ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩ ∨
            ∀ (R_N : PathElems) (N : Value) (ρ₀ : Lifetime) (S₀ R₂ : PathElems) (w' : Value),
              PathElems.toBCS R_N = P₁ → Read v R_N N → ρ = some ρ₀ →
              R_N = R₁ ++ .deref :: S₀ → R = R_N ++ R₂ →
              Write u S₀ (.virtualMutLoan ρ₀ ρ₀ N N.toBC []) w' →
              Value.CrossTransfer D Δ (Env.hctx Γ Ω) u w' σ)) ∨ ¬ Ω.OutsideCurFrame π) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  obtain ⟨ρ₀, rfl, hρl⟩ : ∃ ρ₀, ρ = some ρ₀ ∧ BC.LftLive (Env.hctx Γ Ω) ρ₀ := by
    cases ρ with
    | none => exact absurd (.emptyDead rfl) hρ
    | some ρ₀ =>
        refine ⟨ρ₀, rfl, ?_⟩
        by_contra hn
        exact hρ (.dead rfl hn)
  obtain ⟨R₁, R₂, rfl, hR₁e, -⟩ := PathElems.toBCS_eq_append_arlLoan hP
  subst hR₁e
  obtain ⟨N, hrN, -⟩ := hrM.split
  obtain ⟨hR₁, -⟩ := Value.StructAlong.split_fw hR hrN
  have hσN := Read.structAt_toBC hrN hR₁
  cases hst.det hσN
  have hρτ : ρ₀ ∈ (BC.Ty.mutLoan β τ_f).lifetimes := by
    have h0 : ρ₀ ∈ (BC.Ty.mutLoan (BC.LftVar.ofOpt (some ρ₀)) τ').lifetimes := by
      simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.ofOpt, BC.LftVar.toFree?]
    simpa only [BC.LftVar.monadLift_eq_ofOpt] using hpt.lifetimes_subset_el h0
  obtain ⟨out, hstep⟩ := Env.ExitWrapVStep.of_inArlG_m350B hwfL hhw hget hrK hR hrN hrM
    (hsp ρ₀ rfl) hρl hρτ hf (fun v' hwv => by
      have hrep := Write.toBC_replaceAt_struct R₁ hR₁ hrN hwv
      have hvml : (Value.virtualMutLoan ρ₀ ρ₀ N N.toBC []).toBC =
          .mutLoan (BC.LftVar.ofOpt (some ρ₀)) N.toBC := by
        simp [Value.toBC, latestFuture]
      have hleaf : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'
          (Value.virtualMutLoan ρ₀ ρ₀ N N.toBC []).toBC
          (.mutLoan (BC.LftVar.ofOpt (some ρ₀)) τ') :=
        hvml ▸ BC.SubtypeTF.selfRecheck_wrapV hkill hf
      have hnew := hrb _ _ hrep hleaf
      simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]
      exact hnew.toSubtype)
    (hcr.imp (fun hcr R₀ S h hS ℓ' β₀ β' σ_0 σ u hr => by
      obtain ⟨h₁, h₂⟩ := hcr R₀ S h hS ℓ' β₀ β' σ_0 σ u hr
      exact ⟨h₁, h₂.imp_right fun hx S₀ w' hR hw => hx R₁ N ρ₀ S₀ R₂ w' rfl hrN rfl hR rfl hw⟩)
      fun hcur => ⟨Nat.lt_of_not_le hcur, hv.crossNonSubj_m230I hcur (S₁ := R₂) (by
        rw [hπ]
        simp only [List.append_assoc, List.cons_append])⟩)
  exact ⟨Ω, .refl, fun _ h => h, .inr (.inr (.inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep⟩))))⟩

/-- **ARL-NS-LOAN through loan types: WRAP-V-IN, self-typed** at a visible node (the visible
    instance of `Env.exitLiveWalk_arlNonStruct_loanVInG_m350B`). -/
theorem Env.exitLiveWalk_arlNonStruct_loanVIn {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R)
    {P₁ P₂ : BC.PathElems} {u₁ τ' : BC.Ty} {ρ : Option Lifetime} {Α' : BC.LftSet}
    (hP : PathElems.toBCS R = P₁ ++ P₂) (hst : BC.Ty.StructAt v.toBC P₁ u₁)
    (hpt : BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) P₁
      (.mutLoan (BC.LftVar.ofOpt ρ) τ'))
    (hρ : ¬ BC.LftDead (Env.hctx Γ Ω) ρ)
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α' u₁ τ')
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true u₁)
    (hrb : ∀ w σ', BC.Ty.ReplaceAt v.toBC P₁ u₁ w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (.mutLoan (BC.LftVar.ofOpt γ) σ') (.mutLoan (BC.LftVar.ofOpt β) τ_f))
    (hcr : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u) →
        ¬ Env.FksSubject Γ Ω ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩ β₀ ∧
          (¬ Ω.OutsideCurFrame ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩ ∨
            ∀ (R_N : PathElems) (N : Value) (ρ₀ : Lifetime) (S₀ R₂ : PathElems) (w' : Value),
              PathElems.toBCS R_N = P₁ → Read v R_N N → ρ = some ρ₀ →
              R_N = R₁ ++ .deref :: S₀ → R = R_N ++ R₂ →
              Write u S₀ (.virtualMutLoan ρ₀ ρ₀ N N.toBC []) w' →
              Value.CrossTransfer D Δ (Env.hctx Γ Ω) u w' σ)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w :=
  Env.exitLiveWalk_arlNonStruct_loanVInG_m350B hv hπ hrK hR (fun _ _ => .ofVis hvis) hP hst hpt hρ
    hkill hf hrb (.inl hcr)

/-- **ARL-NS-LOAN through loan types: WRAP-V-TOP, self-typed** (rounds 26, 28). The re-check of
    `u` passes transparent -Right layers of `⌊β mut τ_f⌋` down to a mutable loan type `⌊ρ mut τ'⌋`
    at a live `ρ`, which the whole fake loan passes by Subtype-MutableLoan-RightForget at any index
    `Α'`. The content is wrapped as `VML(ρ, ρ, FML(γ, v), toBC FML(γ, v), [])`
    (`Env.ExitWrapVStep.of_topArl`), its BC view re-checked through the layers with the leaf
    `BC.SubtypeTF.selfRecheck_wrapV`. Fourth outcome, `Ω₁ = Ω`. -/
theorem Env.exitLiveWalk_arlNonStruct_loanVTopG_m350B {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) {τ' : BC.Ty} {ρ : Option Lifetime} {Α' : BC.LftSet}
    (hsp : ∀ ρ₀, ρ = some ρ₀ → Env.WrapVSpine_m350B Γ Ω π.pos root Q ρ₀)
    (hpt : BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) []
      (.mutLoan (BC.LftVar.ofOpt ρ) τ'))
    (hρ : ¬ BC.LftDead (Env.hctx Γ Ω) ρ)
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α'
      (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) τ')
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true (.mutLoan (BC.LftVar.ofOpt γ) v.toBC))
    (hrb : ∀ s, BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' s (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) s
        (.mutLoan (BC.LftVar.ofOpt β) τ_f)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  obtain ⟨ρ₀, rfl, hρl⟩ : ∃ ρ₀, ρ = some ρ₀ ∧ BC.LftLive (Env.hctx Γ Ω) ρ₀ := by
    cases ρ with
    | none => exact absurd (.emptyDead rfl) hρ
    | some ρ₀ =>
        refine ⟨ρ₀, rfl, ?_⟩
        by_contra hn
        exact hρ (.dead rfl hn)
  have hnew := hrb _ (BC.SubtypeTF.selfRecheck_wrapV hkill hf)
  have hρτ : ρ₀ ∈ (BC.Ty.mutLoan β τ_f).lifetimes := by
    have h0 : ρ₀ ∈ (BC.Ty.mutLoan (BC.LftVar.ofOpt (some ρ₀)) τ').lifetimes := by
      simp [BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.ofOpt, BC.LftVar.toFree?]
    simpa only [BC.LftVar.monadLift_eq_ofOpt] using hpt.lifetimes_subset_el h0
  obtain ⟨out, hstep⟩ := Env.ExitWrapVStep.of_topArlG_m350B hwfL hhw hget hrK hR hrM (hsp ρ₀ rfl)
    hρl hρτ (by simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using hf)
    (by
      simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]
      exact hnew.toSubtype)
  exact ⟨Ω, .refl, fun _ h => h, .inr (.inr (.inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep⟩))))⟩

/-- **ARL-NS-LOAN through loan types: WRAP-V-TOP, self-typed** at a visible node (the visible
    instance of `Env.exitLiveWalk_arlNonStruct_loanVTopG_m350B`). -/
theorem Env.exitLiveWalk_arlNonStruct_loanVTop {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) {τ' : BC.Ty} {ρ : Option Lifetime} {Α' : BC.LftSet}
    (hpt : BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) []
      (.mutLoan (BC.LftVar.ofOpt ρ) τ'))
    (hρ : ¬ BC.LftDead (Env.hctx Γ Ω) ρ)
    (hkill : BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α'
      (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) τ')
    (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true (.mutLoan (BC.LftVar.ofOpt γ) v.toBC))
    (hrb : ∀ s, BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' s (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) s
        (.mutLoan (BC.LftVar.ofOpt β) τ_f)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w :=
  Env.exitLiveWalk_arlNonStruct_loanVTopG_m350B hv hπ hrK hR (fun _ _ => .ofVis hvis) hpt hρ hkill
    hf hrb

/-- **The descent of an activated reserved loan's re-check to a structural node of its given-back
    value** (round m19; `BC.SubtypeTF.arlTop_inv` from the stored re-check, trans-free): at a
    structural path `P'` of `toBC v` whose node is a structural head other than a constructor. -/
theorem Env.arl_descentResBC {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwfL : Env.WellFormedAndLive D Δ Γ Ω) {p : Nat} {x : String} {root : Value}
    {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime}
    {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hQs : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    {P' : BC.PathElems} {u : BC.Ty} (hst : BC.Ty.StructAt v.toBC P' u)
    (hsh : u.StructHead) (hnc : ∀ T k τs υs, u ≠ .cons T k τs υs) :
    BC.SubtypeTF.ArlTopRes D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      γ v.toBC (.mutLoan (BC.LftVar.ofOpt β) τ_f) P' u := by
  have hD : D.WellFormed := hwfL.declsWf
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ (List.mem_of_getElem? hget))
    hQs
  obtain ⟨-, -, hwfc, hty⟩ := hwfK
  have hwfσc : (Value.fakeMutLoan γ v).toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  have htf := BC.Subtype.toTransFree hD hwfσc hty
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at htf hwfσc
  have hwfσ : v.toBC.WellFormed D Δ.toBC := (BC.Ty.WellFormed.mutLoan_iff.mp hwfσc).1
  exact BC.SubtypeTF.arlTop_inv hD (BC.Ty.size (.mutLoan (BC.LftVar.ofOpt β) τ_f) + 1)
    (Nat.lt_succ_self _) hst hsh hnc hwfσ htf

/-- `Env.arl_descentResBC` at the walk's violator `M` (a mutable borrow at `R`). -/
theorem Env.arl_mDescentRes {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hQs : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) :
    BC.SubtypeTF.ArlTopRes D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      γ v.toBC (.mutLoan (BC.LftVar.ofOpt β) τ_f) (PathElems.toBCS R)
      (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  exact Env.arl_descentResBC hwfL hv.get hQs hrK (Read.structAt_toBC hrM hR)
    (by simp [Value.toBC, BC.Ty.StructHead]) (fun _ _ _ _ h => by simp [Value.toBC] at h)

/-- Proof-only (round m19): **the crossed-borrow obligation of an ActNORM of `M` through `u`**
    (`Env.exitLiveWalk_arlNormCore`'s `hcross`): the fresh kill-step of an outer-frame mutable
    borrow crossed by `M`'s path, in the gap left by `Env.arlCrossed_retype_exitLive`. -/
def Env.ArlNormCrossObl (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (π : Path)
    (root : Value) (Q : PathElems) (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty)
    (β : Option Lifetime) (τ_f : BC.Ty) (γ : Option Lifetime) (v : Value) (R : PathElems)
    (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) : Prop :=
  ∀ (v' out : Value) (q : Path) (R₁ S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime)
    (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u u₀ : Value),
    Write v R (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) v' →
    Write root Q ((Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).actSet
      (.fakeMutLoan γ v')) out →
    R = R₁ ++ S → S ≠ [] → Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) →
    q.pos = π.pos → q.projs = Q ++ .loan :: .loan :: R₁ →
    EnvRead (Ω.update π.pos out) q (.mutBorrow ℓ' β₀ β' σ_0 σ u) →
    (Ω.update π.pos out).OutsideCurFrame q →
    (β₀ ∉ Ω.hidden ∧ (β₀ ∉ Γ.frozen ∨ ∃ a, β' = some a ∧ a ∉ Γ.frozen)) →
    ¬ HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ u σ →
    ¬ Env.DrCrossGated_wdr D Δ Γ Ω β' σ u₀ u →
    (∃ S₀, S = .deref :: S₀ ∧
      Env.CrossRecGap D Δ.toBC Γ Ω (Env.CrossLbN Γ Ω α) u₀.toBC (PathElems.toBCS S₀) σ) →
    Env.FksAt D Δ Γ (Ω.update π.pos out) q β₀ β' σ u

/-- **ARL-NS-LOAN through loan types, generic in the descent's outcomes** (rounds 25–26; round
    m19: the outcomes that read the crossings are the handlers `hbotP`, `hrfP`, `hdrP`, `hbotL`,
    `hdrL`, `hnorm`, so that `Env.exitLiveWalk_arlNonStruct_loan` (no crossing) and
    `Env.exitLiveWalk_arlNonStruct_crossOther` share the descent). The re-check of `u` descends along `M`'s
    path through the structural heads and the transparent layers of `⌊β mut τ_f⌋` that the source
    passes in the same context (`BC.SubtypeTF.arlTop_inv`: Subtype-MutableLoan-Right,
    -RightForget at a dead region, Subtype-SharedLoan-Right, Subtype-ReservedLoan-Right,
    Subtype-ReservedBorrow-Right, and the structural congruences). Outcomes:
    * `M`'s image, a mutable borrow type: its region is dead (`Env.arlRegion_dead_of_le_arlPath`;
      the index is hidden-free, `Env.hiddenFree_of_arlBound`), NORM's leaf holds there
      (`BC.SubtypeTF.mutBorrow_none_of_deadRegion_alpha`), the re-check is rebuilt through the
      layers, and `M`'s full form comes from `endable` or the residue
      `Env.exitLive_arlOther_TODO` (`Env.exitLiveWalk_arlFull`): one ActNORM
      (`Env.exitLiveWalk_arlNormCore`; with no mutable borrow crossed on `R` the crossed-borrow
      obligation is vacuous);
    * a node judgement at a prefix: Subtype-Bot (`Env.exitLiveWalk_arlNonStruct_loanBot`) or
      RightForget at a live region (`Env.exitLiveWalk_arlNonStruct_loanVIn`);
    * a node judgement of the whole fake loan: Subtype-Bot
      (`Env.exitLiveWalk_arlNonStruct_loanBotLoan`) or RightForget at a live region
      (`Env.exitLiveWalk_arlNonStruct_loanVTop`);
    The descent passes ADT types into instantiated field types (round 30, Subtype-Cons-Adt), so
    there is no other outcome; the full form at an image inside a field type uses
    `Env.arlPath_deadClause_adtField` (proved since round 50). -/
theorem Env.exitLiveWalk_arlNonStruct_loanG {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R)
    (hbotP : ∀ {P₁ P₂ : BC.PathElems} {N A : BC.Ty} {Α' : BC.LftSet},
      PathElems.toBCS R = P₁ ++ P₂ → BC.Ty.StructAt v.toBC P₁ N →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N (.bot A) →
      (∀ w σ', BC.Ty.ReplaceAt v.toBC P₁ N w σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.bot A) →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          (.mutLoan (BC.LftVar.ofOpt γ) σ') (.mutLoan (BC.LftVar.ofOpt β) τ_f)) →
      Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w)
    (hrfP : ∀ {P₁ P₂ : BC.PathElems} {u₁ τ' : BC.Ty} {ρ : Option Lifetime} {Α' : BC.LftSet},
      PathElems.toBCS R = P₁ ++ P₂ → BC.Ty.StructAt v.toBC P₁ u₁ →
      BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) P₁
        (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
      ¬ BC.LftDead (Env.hctx Γ Ω) ρ →
      BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α' u₁ τ' →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true u₁ →
      (∀ w σ', BC.Ty.ReplaceAt v.toBC P₁ u₁ w σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          (.mutLoan (BC.LftVar.ofOpt γ) σ') (.mutLoan (BC.LftVar.ofOpt β) τ_f)) →
      Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w)
    (hdrP : ∀ {P₁ P₂ : BC.PathElems} {u₁ t : BC.Ty} {Α' : BC.LftSet},
      PathElems.toBCS R = P₁ ++ P₂ → BC.Ty.StructAt v.toBC P₁ u₁ →
      BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) P₁ t →
      ((∃ (b : Option Lifetime) (τ'_p τ'_c : BC.Ty), t = .mutBorrow b τ'_p τ'_c ∧
          BC.LftDead (Env.hctx Γ Ω) b) ∨
        (∃ (b : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow b τ' ∧
          BC.LftDead (Env.hctx Γ Ω) b)) ∧
        BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false u₁ ∧ BC.Compat D u₁ t →
      (∀ w σ', BC.Ty.ReplaceAt v.toBC P₁ u₁ w σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w t →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          (.mutLoan (BC.LftVar.ofOpt γ) σ') (.mutLoan (BC.LftVar.ofOpt β) τ_f)) →
      Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w)
    (hbotL : ∀ {A : BC.Ty} {Α' : BC.LftSet},
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) (.bot A) →
      (∀ s, BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' s (.bot A) →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) s
          (.mutLoan (BC.LftVar.ofOpt β) τ_f)) →
      Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w)
    (hdrL : ∀ {t : BC.Ty} {Α' : BC.LftSet},
      BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) [] t →
      ((∃ (b : Option Lifetime) (τ'_p τ'_c : BC.Ty), t = .mutBorrow b τ'_p τ'_c ∧
          BC.LftDead (Env.hctx Γ Ω) b) ∨
        (∃ (b : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow b τ' ∧
          BC.LftDead (Env.hctx Γ Ω) b)) ∧
        BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) ∧
        BC.Compat D (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) t →
      (∀ s, BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' s t →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) s
          (.mutLoan (BC.LftVar.ofOpt β) τ_f)) →
      Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w)
    (hnorm : ∀ {b : Option Lifetime} {τ'_p τ'_c : BC.Ty},
      BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) (PathElems.toBCS R)
        (.mutBorrow (BC.LftVar.ofOpt b) τ'_p τ'_c) →
      BC.LftDead (Env.hctx Γ Ω) b → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p →
      Env.ArlNormCrossObl D Δ Γ Ω π root Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w)
    (hres : BC.SubtypeTF.ArlTopRes D Δ.toBC (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      γ v.toBC (.mutLoan (BC.LftVar.ofOpt β) τ_f) (PathElems.toBCS R)
      (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC)
    (hcrossH : Ω.curFrame.bindings.length ≤ π.pos →
      Env.NormCrossHAt_m105A D Δ Ω (.fakeMutLoan γ v) (.loan :: R)
        (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) (Env.hctx Γ.thaw Ω)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  have hQs : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ (List.mem_of_getElem? hget))
    hQs
  have hτfwf : τ_f.WellFormed D Δ.toBC :=
    (BC.Ty.WellFormed.resLoan_iff.mp hwfK.2.1).2.2.2.2.1
  have hXwf : (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutLoan_iff.mpr ⟨hτfwf, BC.LftVar.LC_ofOpt [] β⟩
  obtain ⟨-, -, hwfc, hty⟩ := hwfK
  have hwfσc : (Value.fakeMutLoan γ v).toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  have htf := BC.Subtype.toTransFree hD hwfσc hty
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at htf hwfσc
  have hσR := Read.structAt_toBC hrM hR
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hσR
  have hwfσ : v.toBC.WellFormed D Δ.toBC := (BC.Ty.WellFormed.mutLoan_iff.mp hwfσc).1
  have hcP : (Value.fakeMutLoan γ v).LoanSpineAlong false (.loan :: R) :=
    Value.StructAlong.loanSpine R hR
  have hrc : Read (.fakeMutLoan γ v) (.loan :: R) (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) :=
    Read.cons_iff.mpr ⟨v, rfl, hrM⟩
  have hnwf : (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (.fakeMutLoan γ v)
        (.loan :: R)) :=
    Value.WellFormed.read_at_spine hrc hwfc (Value.LoanSpineAlong.foldedSpine _ hcP)
  have hwM : (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC :=
    (hnwf.weak hD).toBCWF
  simp only [Value.toBC] at hwM
  have hwτp : τ_p.WellFormed D Δ.toBC := (BC.Ty.WellFormed.mutBorrow_iff.mp hwM).2.1
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hres
  rcases hres with
    ⟨t, Α', hpath, hh, hsubu, hbnd, hrb⟩ |
      ⟨P₁', P₂', u₁, t, Α', hP', hst, hpt, hj, -, hrb⟩ | ⟨t, Α', hpt, hj, -, hrb⟩
  rotate_left
  · -- a node judgement at a prefix: the WRAP of `M` at a `⊥`, WRAP-V-IN through the layers, or
    -- (Dead-Right) WRAP-DR of `M`
    rcases hj with ⟨A, rfl, hNA⟩ | ⟨ρ, τ', rfl, hρ, hkill, hf⟩ | hdr
    · exact hbotP hP' hst hNA hrb
    · exact hrfP hP' hst hpt hρ hkill hf hrb
    · exact hdrP hP' hst hpt hdr hrb
  · -- a node judgement of the whole loan: WRAP-V-TOP through the layers, or (Dead-Right) the
    -- `Env.exitLiveWalk_arlLoanLevelDR`
    rcases hj with ⟨A, rfl, hNA⟩ | ⟨ρ, τ', rfl, hρ, hkill, hf⟩ | hdr
    · exact hbotL hNA hrb
    · exact Env.exitLiveWalk_arlNonStruct_loanVTop hv hπ hvis hrK hR hpt hρ hkill hf hrb
    · exact hdrL hpt hdr hrb
  have hfree := Env.hiddenFree_of_arlBound hhw hget hvis hrK hbnd
  have himgwf := hpath.wellFormed hD hXwf
  obtain ⟨b, τ'_p, τ'_c, rfl, -⟩ := BC.SubtypeTF.mutBorrow_structHead_arlCases hsubu hh
  have himg : Env.ArlMBImg (.mutBorrow (BC.LftVar.ofOpt b) τ'_p τ'_c) b τ'_p τ'_c := .inl rfl
  have hsubu' := himg.inv hsubu
  have hle' := BC.SubtypeTF.mutBorrow_lftLe (α := some α) (β := b) hsubu'
  have hbd := Env.arlRegion_dead_of_le_arlPath hhw hget hvis hrK hpath himg hle' hv.view_hidden
    hv.view_unprot
  have hfilt := Env.filterLe_hiddenUnprot_dead hhw hv.view_hidden hv.view_unprot hfree
  rcases Env.exitLiveWalk_arlFull hv hπ hvis hrK hR hpath himg hsubu' hfree hbd with
    hfull | ⟨hfM, hcM⟩ | hout
  rotate_right
  · exact hout
  swap
  · /- W-DR: `M` is related to its image only by Subtype-MutableBorrow-Dead-Right: WRAP-DR of `M`,
       the re-check rebuilt through the layers (`hrb`) with the reflexive leaf -/
    have hXv : (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).ValidLifetimes (Env.hctx Γ Ω) := by
      have halK : (Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).AllValidLifetimes
          (Env.hctx Γ Ω) :=
        (hwfL.allLive_read_hctx (EnvRead.base (π := ⟨π.pos, []⟩)
          (by simp [Env.lookup, hget]) (.base rfl rfl))).read hrK
      obtain ⟨-, hβv, -, -, -, hτfv⟩ := halK
      exact BC.Ty.ValidLifetimes_mutLoan.mpr
        ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt] using BC.LftValidV_ofOpt.mpr hβv, hτfv⟩
    refine Env.exitLiveWalk_arlWrapDRM hv hπ
      (Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)) hrK hR (.of_cur (hv.not_outer_arlStruct_m146D hπ hvis hrK hR)) hfM hcM hbd
      (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using himgwf)
      (BC.Ty.allValidLifetimes_iff_lifetimes.mpr fun z hz =>
        BC.Ty.allValidLifetimes_iff_lifetimes.mp hXv z
          (hpath.lifetimes_subset (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hz)))
      fun v' hwv => ?_
    have hrep := Write.toBC_replaceAt_struct R hR hrM hwv
    simp only [Value.toBC] at hrep
    have hnew := hrb _ _ hrep (.refl (by simp))
    simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using hnew.toSubtype
  have hleaf := himg.intro himgwf
    ((BC.SubtypeTF.mutBorrow_none_of_deadRegion_alpha hD hsubu' hbd hfilt
      (by simpa only [Value.toBC] using (hnwf.weak hD).toBCWF)).resolve_right
      fun h => h.2 hfull)
  refine Env.exitLiveWalk_arlNormCore hv hπ
    (Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)) (.inl hvis)
    hcrossH hrK hR (fun v' hwv => ?_) hfull
    (hnorm hpath hbd hfull)
  have hrep := Write.toBC_replaceAt_struct R hR hrM hwv
  simp only [Value.toBC] at hrep
  have hnew := hrb _ _ hrep hleaf
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt]
  exact hnew.toSubtype


/-- **ARL-NS-LOAN through loan types** (rounds 25–26): `Env.exitLiveWalk_arlNonStruct_loanG` with
    no mutable borrow crossed on `R`: `Env.exitLiveWalk_arlNonStruct_loanBot`,
    `…_loanVIn`, `…_loanDR`, `…_loanBotLoan`, `Env.exitLiveWalk_arlLoanLevelDR`, and a vacuous
    crossed-borrow obligation for the ActNORM. -/
theorem Env.exitLiveWalk_arlNonStruct_loan {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R)
    (hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w :=
  have hQs : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine _ (Value.PinAlong.of_visibleAlong hvis)
  Env.exitLiveWalk_arlNonStruct_loanG hv hπ hvis hrK hR
    (fun hP hst hNA hrb =>
      Env.exitLiveWalk_arlNonStruct_loanBot hv hπ hQs hrK hR hnc hP hst hNA hrb)
    (fun hP hst hpt hρ hkill hf hrb => Env.exitLiveWalk_arlNonStruct_loanVIn hv hπ hvis hrK hR
      hP hst hpt hρ hkill hf hrb
      (fun R₁ S h hS _ _ _ _ _ _ hr => absurd hr (hnc R₁ S h hS _ _ _ _ _ _)))
    (fun hP hst hpt hdr hrb =>
      Env.exitLiveWalk_arlNonStruct_loanDR hv hπ hQs hrK hR hnc hP hst hpt hdr hrb)
    (fun hNA hrb => Env.exitLiveWalk_arlNonStruct_loanBotLoan hv hπ hQs hrK hR hnc hNA hrb)
    (fun hpt hdr hrb => Env.exitLiveWalk_arlLoanLevelDR hv hπ hQs hrK hR hnc hpt hdr hrb)
    (fun _ _ _ _ _ _ R₁ S _ _ _ _ _ _ u₀ _ _ hR₁ hSne hr₁ _ _ _ _ _ _ _ =>
      (hnc R₁ S hR₁ hSne _ _ _ _ _ u₀ hr₁).elim)
    (Env.arl_mDescentRes hv hπ hQs hrK hR) (fun _ => .of_noCrossLoan_m118A hnc)

/-- Proof-only (round m19): **the promise tie of a mutable borrow crossed by `M`'s path, through
    the transparent layers**: the descent of the re-check (`Env.arl_descentResBC`) reaches the
    crossed borrow type `&β'' mut (σ | c)` of `toBC v` at `P'` itself, its image `t` in
    `⌊β mut τ_f⌋` (along `BC.Ty.ArlPathAt`) a mutable-borrow type `&b mut (A_f | C_f)` with
    `A_f ≤ σ` (the tie). Round m23: the former second disjunct (related only by
    Subtype-MutableBorrow-Dead-Right) is gone — such a crossed borrow is WRAP-DR'd instead
    (`Env.exitLiveWalk_arlNonStruct_loanDRX`). -/
def Env.ArlCrossTieAt (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (β : Option Lifetime) (τ_f : BC.Ty) (P' : BC.PathElems) (β'' : Option Lifetime)
    (σ c : BC.Ty) : Prop :=
  ∃ (t : BC.Ty) (Α' : BC.LftSet),
    BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) P' t ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.mutBorrow (BC.LftVar.ofOpt β'') σ c) t ∧
    ∃ (b : Option BC.LftVar) (A_f C_f : BC.Ty), t = .mutBorrow b A_f C_f ∧
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ A_f σ

/-- Proof-only (round m19): `Env.ArlCrossTieAt` for every mutable-borrow type of `toBC v` crossed
    by `M`'s image path `toBCS R` at a position of length below `n` (above a node judgement at
    depth `n`). -/
def Env.ArlCrossTiesAbove (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (β : Option Lifetime) (τ_f : BC.Ty) (v : Value) (R : PathElems) (n : Nat) : Prop :=
  ∀ (P' Q₂ : BC.PathElems) (β'' : Option Lifetime) (σ c : BC.Ty),
    PathElems.toBCS R = P' ++ .deref :: Q₂ →
    BC.Ty.StructAt v.toBC P' (.mutBorrow (BC.LftVar.ofOpt β'') σ c) → P'.length < n →
    Env.ArlCrossTieAt D Δ Γ Ω β τ_f P' β'' σ c

/-- A split of a list at a point at or beyond a prefix. -/
theorem List.append_split_ge_wv {α : Type} {P₁ P₂ P' T : List α} (h : P₁ ++ P₂ = P' ++ T)
    (hl : P₁.length ≤ P'.length) : ∃ Q₁, P' = P₁ ++ Q₁ ∧ P₂ = Q₁ ++ T := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hP', hT⟩ | ⟨c', hP₁, hT⟩
  · exact ⟨a', hP', hT⟩
  · subst hP₁
    have hc : c' = [] := by
      rw [List.length_append] at hl
      exact List.eq_nil_of_length_eq_zero (by omega)
    subst hc
    exact ⟨[], by simp, by simpa using hT.symm⟩

/-- **The crossed borrows' gap under the ties through the layers** (round m19; the analogue of the
    `Env.crossWrap_tie` step of `Env.exitLiveWalk_arlNonStruct_crossWrap`): a WRAP gap
    (`Env.CrossRecGap` with `Env.CrossLbW`) of a crossed borrow at `P₀`, every crossed borrow of
    the path tied (`hT`, `habove`), is `Env.CrossTgtRest`, the other leaf failures `Q` (`hsplit`),
    or `Env.CrossSrcRest`
    (`Env.tgtFail_tie_rest`, `Env.srcFail_tie_rest`; the image's promise `A_f` is hidden-free:
    its lifetimes are `⌊β mut τ_f⌋`'s, `BC.Ty.ArlPathAt.lifetimes_subset_el`). -/
theorem Env.arlCrossGap_tie {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hhw : Env.HiddenWf Γ Ω) {β : Option Lifetime} {τ_f : BC.Ty} {v : Value} {R : PathElems}
    {n : Nat} (hX : ∀ a ∈ (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).lifetimes, a ∉ Ω.hidden)
    (hwfv : v.toBC.WellFormed D Δ.toBC)
    (hT : Env.ArlCrossTiesAbove D Δ Γ Ω β τ_f v R n)
    (habove : ∀ (P' Q₂ : BC.PathElems) (b : Option BC.LftVar) (p c : BC.Ty),
      PathElems.toBCS R = P' ++ .deref :: Q₂ → BC.Ty.StructAt v.toBC P' (.mutBorrow b p c) →
      P'.length < n)
    {P₀ S₀ : BC.PathElems} (hPE : PathElems.toBCS R = P₀ ++ .deref :: S₀)
    {β'' : Option Lifetime} {σ c : BC.Ty}
    (hc : BC.Ty.StructAt v.toBC P₀ (.mutBorrow (BC.LftVar.ofOpt β'') σ c)) {α : Lifetime}
    {Lb Q : BC.LftCtx → BC.LftSet → BC.Ty → Prop}
    (hsplit : ∀ Γ' Α' n, Lb Γ' Α' n → Env.CrossLbW Γ Ω α Γ' Α' n ∨ Q Γ' Α' n)
    (hg : Env.CrossRecGap D Δ.toBC Γ Ω Lb c S₀ σ) :
    Env.CrossTgtRest D Γ Ω α σ ∨ BC.TgtFailQOf D (Env.LivePm Γ Ω) (Env.hctx Γ Ω) Q σ ∨
      Env.CrossSrcRest D Γ Ω α Q c S₀ ∨ BC.SrcNFOf D Δ.toBC (Env.hctx Γ Ω) Lb c S₀ := by
  have htie : ∀ (P' Q₂ : BC.PathElems) (b₂ : Option Lifetime) (σ₂ c₂ : BC.Ty),
      PathElems.toBCS R = P' ++ .deref :: Q₂ →
      BC.Ty.StructAt v.toBC P' (.mutBorrow (BC.LftVar.ofOpt b₂) σ₂ c₂) →
      ∃ A : BC.Ty, BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) ∅ A σ₂ ∧
        ∀ a ∈ A.lifetimes, a ∉ Ω.hidden := by
    intro P' Q₂ b₂ σ₂ c₂ hPQ hst
    obtain ⟨t, Α', hpath, -, b, A_f, C_f, rfl, hA⟩ :=
      hT P' Q₂ b₂ σ₂ c₂ hPQ hst (habove P' Q₂ _ _ _ hPQ hst)
    refine ⟨A_f, hA, fun a ha => hX a (hpath.lifetimes_subset_el ?_)⟩
    simp only [BC.Ty.lifetimes, Finset.mem_union]
    exact .inl (.inr ha)
  rcases hg with ht | hs
  · obtain ⟨A, hA, hAf⟩ := htie P₀ S₀ β'' σ c hPE hc
    rcases Env.tgtFail_tie_rest hhw hA hAf hsplit ht with h | h
    · exact .inl h
    · exact .inr (.inl h)
  · rcases hs with hs | hnf
    swap
    · exact .inr (.inr (.inr hnf))
    refine .inr (.inr (.inl (Env.srcFail_tie_rest (Δ := Δ) hhw hsplit
      (fun Q₁ Q₂ a₁ p₁ c₁ hP' hst₁ => ?_) hs)))
    have hc₁ := BC.Ty.StructAt.append_ckr hc (.mutBorrow hst₁)
    have hcl := (BC.Ty.WellFormed.mutBorrow_iff.mp (hc₁.wellFormed hwfv)).2.2.2
    rw [← BC.LftVar.Closed.ofOpt_toFree? hcl] at hc₁
    exact htie _ Q₂ _ p₁ c₁ (by rw [hPE, hP']; simp only [List.append_assoc, List.cons_append])
      hc₁

/-- The given-back value of a visible activated reserved loan has a well-formed BC view. -/
theorem Env.arl_recheckWf {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwfL : Env.WellFormedAndLive D Δ Γ Ω) {p : Nat} {x : String} {root : Value}
    {Q : PathElems} {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime}
    {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v))) :
    v.toBC.WellFormed D Δ.toBC := by
  have hD : D.WellFormed := hwfL.declsWf
  have hQs : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ (List.mem_of_getElem? hget))
    hQs
  obtain ⟨-, -, hwfc, -⟩ := hwfK
  have hwfσc : (Value.fakeMutLoan γ v).toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hwfσc
  exact (BC.Ty.WellFormed.mutLoan_iff.mp hwfσc).1

/-- Proof-only (round m19): `Env.ArlNormCrossObl` with its gap narrowed by the ties through the
    layers (`Env.arlCrossGap_tie` with `Env.CrossLbN`): the WRAP failure's rest
    (`Env.CrossTgtRest`), the index failure (`Env.CrossLbNIdx`) at a covariant position of the
    promise, or the source rest (`Env.CrossSrcRest`) — D4's shape at an image reached through loan
    layers (round m23: the former Dead-Right-only crossing disjunct is gone, see
    `Env.ArlCrossTieAt`). -/
def Env.ArlNormCrossOblN (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (π : Path)
    (root : Value) (Q : PathElems) (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty)
    (β : Option Lifetime) (τ_f : BC.Ty) (γ : Option Lifetime) (v : Value) (R : PathElems)
    (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value) : Prop :=
  ∀ (v' out : Value) (q : Path) (R₁ S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime)
    (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u u₀ : Value),
    Write v R (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) v' →
    Write root Q ((Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)).actSet
      (.fakeMutLoan γ v')) out →
    R = R₁ ++ S → S ≠ [] → Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) →
    q.pos = π.pos → q.projs = Q ++ .loan :: .loan :: R₁ →
    EnvRead (Ω.update π.pos out) q (.mutBorrow ℓ' β₀ β' σ_0 σ u) →
    (Ω.update π.pos out).OutsideCurFrame q →
    (β₀ ∉ Ω.hidden ∧ (β₀ ∉ Γ.frozen ∨ ∃ a, β' = some a ∧ a ∉ Γ.frozen)) →
    ¬ HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ u σ →
    ¬ Env.DrCrossGated_wdr D Δ Γ Ω β' σ u₀ u →
    (∃ S₀, S = .deref :: S₀ ∧
      (Env.CrossTgtRest D Γ Ω α σ ∨ BC.TgtFailQOf D (Env.LivePm Γ Ω) (Env.hctx Γ Ω) (Env.CrossLbNIdx Γ Ω α) σ ∨
        Env.CrossSrcRest D Γ Ω α (Env.CrossLbNIdx Γ Ω α) u₀.toBC (PathElems.toBCS S₀) ∨
            Env.SrcNFRest D Δ Γ Ω (Env.CrossLbN Γ Ω α) u₀ S₀)) →
    Env.FksAt D Δ Γ (Ω.update π.pos out) q β₀ β' σ u

/-- **Residue ARL-NS-CROSS-OTHER** of the non-structural image (`Env.exitLiveWalk_arlNonStruct`):
    not a mechanized WRAP shape, and `M`'s path `R` in `v` crosses a mutable borrow.

    TODO(selfref) KI-d, residue **ARL-NS-CROSS-OTHER**. Verdict UNKNOWN: the shapes of the former
    ARL-NS-ADT and ARL-NS-LOAN (closed without crossing since round 30 by
    `Env.exitLiveWalk_arlNonStruct_loan`) with, in addition, a crossed borrow `M_i` on `R`. By §I5.0
    (`reports/bc3-w3-i3i5.md`) a crossed `M_i` is a non-subject (its `FksAt` clause (i) vacuous) or
    itself a walk violator (switch to the topmost subject: TRUE-argued, needs the retarget of
    ARL-NS-CROSS-WRAP); a non-subject crossing inherits the no-crossing dispatch plus
    the crossed promise's re-check (UNKNOWN, as the RightForget item of ARL-NS-CROSS-WRAP).
    Round 22 (`hntop`): when the re-check of `u` admits Subtype-MutableLoan-RightForget at a live
    `β` (`Env.ArlTopRFLive`), the caller WRAP-V-TOPs instead (`Env.ExitWrapVStep.of_top`); that
    slice — which contains the P-c §2 shape, where `M`'s full form is false — is excluded here.
    Round 24: an inner Subtype-MutableLoan-RightForget at a live `ρ` under a congruence re-check
    of `u` (`Env.ArlInRFLive`) is WRAP-V-IN (`Env.ExitWrapVStep.of_in`) only when no mutable
    borrow is crossed between `u` and the wrapped node; round 28 (`hnin`): also across crossings
    at a current-frame root (every crossed borrow is a non-subject there,
    `Env.WalkViolator.arlCrossed_nonSubject_exitLive`; the step's crossing field relaxed, C12–C13),
    so only the outer-frame crossing slice of WRAP-V-IN stays here (**UNKNOWN**, the analogue of
    ARL-NORM-CROSS (B)). Round m10 (W-DR, `reports/bc3-w4-m10.md`): a crossing related to `τ_f`
    only by Subtype-MutableBorrow-Dead-Right under the congruence re-check (`Env.ArlTopOK τ_f`) is
    WRAP-DR'd by the caller (`hndr`). The outer WRAP-V-IN slice needs WRAP-V's crossing field
    (`Env.ExitWrapVStep.of_in`'s `hcr`: current frame and non-subject) relaxed to outer
    non-subjects; m10's `Env.WalkViolator.arlCrossed_hiddenInit_prot_exitLive` and
    `Env.FksAt.of_frozenUnhidden` give non-subjecthood except for the G-out class.
    Round m19 (`reports/bc3-w4-m19.md`): the descent of the re-check through the transparent
    layers (`BC.SubtypeTF.arlTop_inv`) runs here too (`Env.exitLiveWalk_arlNonStruct_crossOther`
    through `Env.exitLiveWalk_arlNonStruct_loanG`), chosen jointly with the crossed borrows'
    promise ties through the layers (`Env.ArlCrossTieAt`: the topmost untied crossed borrow's own
    descent stops at a node judgement above it, which `M`'s descent reuses; every crossed borrow
    above the node judgement is tied, `Env.ArlCrossTiesAbove`). Proved there: RightForget of the
    whole loan (WRAP-V-TOP, any frame); RightForget at a prefix at a current-frame root (WRAP-V-IN,
    the crossed borrows non-subjects); the ActNORM of `M` at a current-frame root; a `⊥` at a
    prefix with no mutable borrow crossed between it and `M` at a current-frame root
    (`Env.exitLiveWalk_arlNonStruct_loanBotX`: the rebuild reads only below the `⊥`, PIN-E for the
    outer crossing fact, `Env.arlWrapCross_fks` for the fresh kill-steps). Left, as the conjuncts:
    (1a) a `⊥` at a prefix with a mutable borrow crossed between it and `M` (D2's slice (n1));
    round m133A note (`reports/bc3-wI-m134.md` Checkpoint 5 item 6): the conclusion of (1a) is
    FALSE at KW-type data (`kw_wrapE_X1_killform_fails`, `kw_gap`, `kw_badHeader`, kernel-checked
    in `Tests/M134IKW*Scratch.lean` of `bcsr-par/int`; its outer half is argued unreachable by
    m134 (G)) — it must not serve as the template for `Env.ActOtherOpen.rest`;
    (1b) the same with no such crossing, outer frame: the gap of a crossed borrow narrowed by the
    ties (`Env.arlCrossGap_tie`) to `Env.CrossTgtRest`, `Env.CrossSrcRest` or a Dead-Right-only
    crossing (`Env.ArlCrossDRAbove`) — D2 (2)'s shape; (2) a Dead-Right node judgement at a prefix;
    (3) a `⊥` and (4) a Dead-Right node judgement of the whole loan; (5) an outer-frame
    RightForget at a prefix (WRAP-V-IN with outer crossings); (6) the outer ActNORM obligation
    narrowed likewise (`Env.ArlNormCrossOblN`, D4's shape through loan layers). Verdict of each:
    UNKNOWN; (1b) and (6) are the D2 (2) / D4 rows (`CrossTgtRest`/`CrossSrcRest`) plus the
    Dead-Right-only crossing (W-DR through the layers, not mechanized).
    Round m20 (`reports/bc3-w4-m20.md`): (1a) and (3) at a current-frame root are proved — the
    topmost borrow crossed below the `⊥` is wrapped instead of `M`
    (`Env.exitLiveWalk_arlNonStruct_loanBotE`, `…_loanBotLoanE`, `Env.arl_topmostCross`), so both
    conjuncts now assume an outer frame; (5) no longer owes a walk outcome: WRAP-V's crossing
    field accepts outer non-subjects with the crossing transfer (`Env.WrapVCrossOk`), so (5) owes,
    per crossed borrow, non-subjecthood and (outer frame) `Value.CrossTransfer` of its content
    across the self-typed VML insertion below it.
    Round m21 (`reports/bc3-w4-m21.md`): (3) is proved in every frame — the topmost crossed borrow
    `E` has no crossed borrow above it, and a failed outer crossing fact for `E`'s WRAP is PIN-E
    at `E` (`Env.exitLiveWalk_arlCross_pinEX`); the conjunct is gone. (1a) in an outer frame owes
    only the fresh kill-step of a borrow crossed above `E`, in the gap `Env.CrossRecGap` with
    `Env.CrossLbWE` at `E`'s region (`Env.arlWrapCrossE_fks`: full form, protected hidden initial
    lifetime, frozen unhidden, retyped through the `⊥`, current-frame non-subjects proved).
    Round m22 (`reports/bc3-w4-m22.md`): (5)'s transfer is restated as the emptiness of the gap of
    the VML keep (`Env.VmlCrossGap`, `BC.KeepGen.vml`; the transfer itself is then proved,
    `Env.vmlCross_keep`): kept wherever `ρ` is dead in the kill descendant reached, through every
    right rule (a RightForget at a region whose kill kills `ρ` — the congruent chain — is closed),
    Subtype-Bot / Dead-Right with `N` forgettable inside. Left as (5): a structural-head node of
    `σ` (or of the promise of a borrow crossed between `E` and `N`) met by `toBC N` in a kill
    descendant where `ρ` is live (the RightForget-chain case lands here), or `N` forgettable only
    outside a box / mutable borrow while `ρ` is live.
    Round m23 (`reports/bc3-w4-m23.md`): (2) and (4) are proved and removed — a Dead-Right node at
    a prefix is `M` or a crossed borrow, WRAP-DR'd at the node
    (`Env.exitLiveWalk_arlNonStruct_loanDRX`); a Dead-Right whole loan wraps the topmost crossed
    borrow `E` (`Env.exitLiveWalk_arlNonStruct_loanDRLoanE`, through
    `Env.exitLiveWalk_arlNonStruct_loanLoanE_core`). The crossed borrows above a W-DR node keep
    their FKS clauses in W-DR's facts (good headers, `Env.DrCrossGated_wdr`; bad headers: round
    m25's row `ungated`, deleted round m280A, OSV here). The Dead-Right-only crossing disjunct of (1b)
    and (6) (formerly `Env.ArlCrossDRAbove`) is gone: the topmost crossed borrow whose own descent
    finds its image related only by Dead-Right is WRAP-DR'd at the node, so the ties
    (`Env.ArlCrossTieAt`) are genuine promise ties. Left: (1a), (1b), (5), (6).
    Round m26: gap narrowed by the keep's Dead-Right switch (`Env.LivePm`; new disjunct
      `BC.SrcNFOf`, FALSE at crate O3S, `reports/bc3-w4-m26.md`). Round m24a
      (`reports/bc3-w4-m24a.md`): every crossed-borrow obligation also assumes the borrow
    is **outside the good-header gate** (`¬ Env.DrCrossGated_wdr`): inside it the caller retypes
    the borrow (`Env.retype_or_gated_m24a`, w3's `Value.DrCrossGood_m19w3.hasType`). (Rows (1a), (1b), (6).)
    Round m86I (`reports/bc3-wI-m86.md`, #19 plan R2) added a fifth conjunct (7) (the clause
    `Env.ActWrapCrossImg_m80I` at the WRAPs `…_loanBotX` / `…_loanBotE`). Round m94A
    (`reports/bc3-wA-m94.md`): (7) was FALSE as stated (crate KL, `reports/bc3-wC-m85.md` (e): a
    `-Right` loan layer above the `⊥`); with the transparent type steps of `Value.CongAt_m80I` and
    the congruence path of the descent (`BC.SubtypeTF.arlTop_invC_m94A`), the clause is proved at
    the call sites (`Env.ActWrapCrossImg_m80I.fml_of_arlCongBot_m94A`) and (7) is **removed**.
    Round m100A (`reports/bc3-wA-m100.md`, plan R3a of `reports/bc3-wC-m96.md`): a new conjunct
    (8), outer frame only, at the ActNORM outcome of the shared descent (`M`'s image a mutable
    borrow type of dead region, reached by `BC.Ty.ArlPathAt`): **every borrow crossed on `R` has a
    congruence image of its current in `τ_f`** (`Env.ActNormCrossImg_m96C`, the image clause of
    `Env.ActNormStep` read by ACT-TU⁺). Round m110A (`reports/bc3-wA-m110.md`, task 3): (8) is
    **proved and removed** — the descent's found outcome now carries the congruence path too
    (`BC.SubtypeTF.ArlFoundTopC_m110A`, `BC.SubtypeTF.ArlFoundC_m110A`, in
    `BC.SubtypeTF.arlTop_invC_m94A`), and `Env.exitLiveWalk_arlNonStruct_loanG` derives the clause
    at its ActNORM outcome (`Env.ActNormCrossImg_m96C.of_arlCongFound_m110A`). Left: (1a), (1b),
    (5), (6). Round m137A: the image clauses and the congruence copy of the descent are deleted
    (no reader since design KEEP); the shared descent is the plain `BC.SubtypeTF.arlTop_inv`.
    Checked: none of (1a), (1b), (5), (6) fed a removed clause — (1a) / (1b) are the crossed
    borrows' fresh kill-steps of the WRAP (`Env.arlWrapCross_fks`, the walk's `Env.FksFresh`),
    (5) the WRAP-V-IN crossing obligation (`Env.WrapVCrossOk`), (6) the ActNORM's
    (`Env.ArlNormCrossOblN`); the statement is unchanged.
    **Round m146D (round R1 of `reports/bc3-wI-m143.md`): a theorem under the unproved fact OSV**
    (former open residue #17; m143's `Env.exitLiveWalk_arlCrossOther_res_of_osv_m143I`, kernel-checked in
    `Tests/M143IOSVScratch.lean`, ported). Its four conjuncts all assume `Ω.OutsideCurFrame π`, an
    outer-frame violator of walk branch (b), which OSV excludes
    (`Env.WalkViolator.not_outer_arlStruct_m146D`; OSV is the row
    `outerStruct_m146D` (deleted in round m151D: OSV now comes from the stored conjunct `outer_anchor`) at the exit pass's start, kept along the pass). (1a)
    stays FALSE as a bare proposition (m134); it is now reachable only if OSV fails. The premises
    of the shape that the former residue carried (`hnpd`, `hP`, `hτ₁`, `hn`, `hshape`, `hcross`,
    `hntop`, `hnin`, `hndr`) are no longer read and are dropped. -/
theorem Env.exitLiveWalk_arlCrossOther_res {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) :
    (Ω.OutsideCurFrame π →
      ∀ {P₁ P₂ : BC.PathElems} {N A : BC.Ty} {Α' : BC.LftSet},
      PathElems.toBCS R = P₁ ++ P₂ → BC.Ty.StructAt v.toBC P₁ N →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N (.bot A) →
      Env.ArlCrossTiesAbove D Δ Γ Ω β τ_f v R P₁.length →
      ∀ (R_E S_E : PathElems) (Q₁ : BC.PathElems) (ℓE : LoanId) (β₀E : Lifetime)
        (βE : Option Lifetime) (σ0E σE : BC.Ty) (uE : Value),
      R = R_E ++ S_E → Read v R_E (.mutBorrow ℓE β₀E βE σ0E σE uE) →
      PathElems.toBCS R_E = P₁ ++ Q₁ →
      (∀ Q₁' Q₂' (b : Option BC.LftVar) p c, Q₁ = Q₁' ++ .deref :: Q₂' →
        BC.Ty.StructAt v.toBC (P₁ ++ Q₁') (.mutBorrow b p c) → False) →
      ∀ out, Write root (Q ++ .loan :: .loan :: R_E)
        (.bot (some (.mutBorrow ℓE β₀E βE σ0E σE uE))
          (Value.mutBorrow ℓE β₀E βE σ0E σE uE).toBC) out →
      Env.ExitWrapStep D Δ Γ Ω (Ω.update π.pos out) →
      ∀ (q : Path) (R₁ S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime)
        (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u u₀ : Value),
      R_E = R₁ ++ S → S ≠ [] → Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) →
      q.pos = π.pos → q.projs = Q ++ .loan :: .loan :: R₁ →
      EnvRead (Ω.update π.pos out) q (.mutBorrow ℓ' β₀ β' σ_0 σ u) →
      (Ω.update π.pos out).OutsideCurFrame q →
      (β₀ ∉ Ω.hidden ∧ (β₀ ∉ Γ.frozen ∨ ∃ a, β' = some a ∧ a ∉ Γ.frozen)) →
      ¬ HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ u σ →
      ¬ Env.DrCrossGated_wdr D Δ Γ Ω β' σ u₀ u →
      (∃ S₀, S = .deref :: S₀ ∧
        (BC.TgtFailQOf D (Env.LivePm Γ Ω) (Env.hctx Γ Ω) (Env.CrossLbWE βE) σ ∨
          BC.SrcFailQOf D (Env.LivePm Γ Ω) (Env.hctx Γ Ω) (Env.CrossLbWE βE) u₀.toBC
            (PathElems.toBCS S₀) ∨
          Env.SrcNFRest D Δ Γ Ω (Env.CrossLbWE βE) u₀ S₀)) →
      Env.FksAt D Δ Γ (Ω.update π.pos out) q β₀ β' σ u) ∧
    (Ω.OutsideCurFrame π →
      ∀ {P₁ P₂ : BC.PathElems} {N A : BC.Ty} {Α' : BC.LftSet},
      PathElems.toBCS R = P₁ ++ P₂ → BC.Ty.StructAt v.toBC P₁ N →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N (.bot A) →
      (∀ Q₁ Q₂ (b : Option BC.LftVar) p c, P₂ = Q₁ ++ .deref :: Q₂ →
        BC.Ty.StructAt v.toBC (P₁ ++ Q₁) (.mutBorrow b p c) → False) →
      Env.ArlCrossTiesAbove D Δ Γ Ω β τ_f v R P₁.length →
      ∀ out, Write root (Q ++ .loan :: .loan :: R)
        (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
          (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC) out →
      Env.ExitWrapStep D Δ Γ Ω (Ω.update π.pos out) →
      ∀ (q : Path) (R₁ S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime)
        (β' : Option Lifetime) (σ_0 σ : BC.Ty) (u u₀ : Value),
      R = R₁ ++ S → S ≠ [] → Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) →
      q.pos = π.pos → q.projs = Q ++ .loan :: .loan :: R₁ →
      EnvRead (Ω.update π.pos out) q (.mutBorrow ℓ' β₀ β' σ_0 σ u) →
      (Ω.update π.pos out).OutsideCurFrame q →
      (β₀ ∉ Ω.hidden ∧ (β₀ ∉ Γ.frozen ∨ ∃ a, β' = some a ∧ a ∉ Γ.frozen)) →
      ¬ HasType D Δ (Env.hctx Γ (Ω.update π.pos out)) ∅ u σ →
      ¬ Env.DrCrossGated_wdr D Δ Γ Ω β' σ u₀ u →
      (∃ S₀, S = .deref :: S₀ ∧
        (Env.CrossTgtRest D Γ Ω α σ ∨
          Env.CrossSrcRest D Γ Ω α (fun _ _ _ => False) u₀.toBC (PathElems.toBCS S₀) ∨
            Env.SrcNFRest D Δ Γ Ω (Env.CrossLbW Γ Ω α) u₀ S₀)) →
      Env.FksAt D Δ Γ (Ω.update π.pos out) q β₀ β' σ u) ∧
    (Ω.OutsideCurFrame π →
      ∀ {P₁ P₂ : BC.PathElems} {u₁ τ' : BC.Ty} {ρ : Option Lifetime} {Α' : BC.LftSet},
      PathElems.toBCS R = P₁ ++ P₂ → BC.Ty.StructAt v.toBC P₁ u₁ →
      BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) P₁
        (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
      ¬ BC.LftDead (Env.hctx Γ Ω) ρ →
      BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α' u₁ τ' →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true u₁ →
      (∀ w σ', BC.Ty.ReplaceAt v.toBC P₁ u₁ w σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          (.mutLoan (BC.LftVar.ofOpt γ) σ') (.mutLoan (BC.LftVar.ofOpt β) τ_f)) →
      Env.ArlCrossTiesAbove D Δ Γ Ω β τ_f v R P₁.length →
      ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u) →
        ¬ Env.FksSubject Γ Ω ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩ β₀ ∧
          (¬ Ω.OutsideCurFrame ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩ ∨
            ∀ (R_N : PathElems) (N : Value) (ρ₀ : Lifetime) (S₀ R₂ : PathElems),
              PathElems.toBCS R_N = P₁ → Read v R_N N → ρ = some ρ₀ →
              R_N = R₁ ++ .deref :: S₀ → R = R_N ++ R₂ →
              ∀ G : BC.LftCtx, BC.Ctx.Le (Env.hctx Γ Ω) G → HasType D Δ G ∅ u σ →
                ¬ Env.VmlCrossGap D Δ.toBC G ρ₀ N.toBC u.toBC (PathElems.toBCS S₀) σ)) ∧
    (Ω.OutsideCurFrame π →
      ∀ {b : Option Lifetime} {τ'_p τ'_c : BC.Ty},
      BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) (PathElems.toBCS R)
        (.mutBorrow (BC.LftVar.ofOpt b) τ'_p τ'_c) →
      BC.LftDead (Env.hctx Γ Ω) b → HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p →
      Env.ArlCrossTiesAbove D Δ Γ Ω β τ_f v R (PathElems.toBCS R).length →
      Env.ArlNormCrossOblN D Δ Γ Ω π root Q a τ_p₁ τ_c₁ β τ_f γ v R ℓ α₀ α τ_p_0 τ_p w) := by
  have hno := hv.not_outer_arlStruct_m146D hπ hvis hrK hR
  exact ⟨fun hout => absurd hout hno, fun hout => absurd hout hno, fun hout => absurd hout hno,
    fun hout => absurd hout hno⟩

/-- **ARL-NS-CROSS-OTHER** (round m19): the shapes of `Env.exitLiveWalk_arlNonStruct_loan` with a
    mutable borrow crossed on `R`: the shared descent `Env.exitLiveWalk_arlNonStruct_loanG`, with
    WRAP-V-TOP, WRAP-V-IN at a current-frame root (`Env.WalkViolator.arlCrossed_nonSubject_exitLive`)
    and the current-frame ActNORM proved; the rest is the residue
    `Env.exitLiveWalk_arlCrossOther_res`. Round m146D: the premises read only by the former residue
    `Env.exitLiveWalk_arlCrossOther_res` (the shape `hP` / `hτ₁` / `hn` / `hshape`, `hnin`, `hndr`)
    are dropped with its proof (a theorem under OSV now). -/
theorem Env.exitLiveWalk_arlNonStruct_crossOther {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R)
    (hcross : ¬ ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u))
    (hntop : ¬ Env.ArlTopRFLive D Δ Γ Ω root Q β τ_f γ v) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  by_cases hnpd : Env.ArlCrossPinD D Δ Γ Ω v R
  · exact Env.exitLiveWalk_arlCross_pinD hv hπ hrK hnpd
  obtain ⟨h1, h1', h5, h6⟩ :=
    Env.exitLiveWalk_arlCrossOther_res hv hπ hvis hrK hR
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hQs : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine _ (Value.PinAlong.of_visibleAlong hvis)
  have habove₁ : ∀ {P₁' P₂' : BC.PathElems}, PathElems.toBCS R = P₁' ++ P₂' →
      (∀ Q₁ Q₂ (b : Option BC.LftVar) p c, P₂' = Q₁ ++ .deref :: Q₂ →
        BC.Ty.StructAt v.toBC (P₁' ++ Q₁) (.mutBorrow b p c) → False) →
      ∀ (P' Q₂ : BC.PathElems) (b : Option BC.LftVar) (p c : BC.Ty),
        PathElems.toBCS R = P' ++ .deref :: Q₂ → BC.Ty.StructAt v.toBC P' (.mutBorrow b p c) →
        P'.length < P₁'.length := by
    intro P₁' P₂' hP' hnmB P' Q₂ b p c hPQ hst
    by_contra hge
    obtain ⟨Q₁, rfl, hP₂⟩ := List.append_split_ge_wv (hP'.symm.trans hPQ) (Nat.le_of_not_lt hge)
    exact hnmB Q₁ Q₂ b p c hP₂ hst
  have hX : ∀ a ∈ (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).lifetimes, a ∉ Ω.hidden := by
    obtain ⟨hβh, hτh⟩ := Env.arl_loan_hiddenFree hv.inv.hiddenWf hv.get hvis hrK
    intro z hz
    simp only [BC.Ty.lifetimes, Finset.mem_union] at hz
    rcases hz with hz | hz
    · cases β with
      | none => simp [BC.LftVar.ofOpt, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hz
      | some b₀ =>
          simp [BC.LftVar.ofOpt, BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hz
          subst hz
          exact hβh _ rfl
    · exact hτh z hz
  have hwfv : v.toBC.WellFormed D Δ.toBC := Env.arl_recheckWf hwfL hv.get hvis hrK
  have hrMv : Read v R (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := by
    have hrr := hv.read
    rw [hπ] at hrr
    obtain ⟨m, hm, hmr⟩ := hrr.split
    obtain rfl := Read.det hm hrK
    obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
    simp only [Value.childAt, Option.some.injEq] at hc₁
    subst hc₁
    obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
    simp only [Value.childAt, Option.some.injEq] at hc₂
    subst hc₂
    exact hrM
  -- the topmost crossed borrow `E` on `R` (round m20; hoisted in round m23)
  have hEtop : ∃ (R_E S_E : PathElems) (ℓE : LoanId) (β₀E : Lifetime) (βE : Option Lifetime)
      (σ0E σE : BC.Ty) (uE : Value), R = R_E ++ S_E ∧
      Read v R_E (.mutBorrow ℓE β₀E βE σ0E σE uE) ∧
      ∀ Q₁' Q₂' (b : Option BC.LftVar) p c, PathElems.toBCS R_E = Q₁' ++ .deref :: Q₂' →
        BC.Ty.StructAt v.toBC Q₁' (.mutBorrow b p c) → False := by
    have hb : ∃ (Q₁ Q₂ : BC.PathElems) (b : Option BC.LftVar) (p c : BC.Ty),
        PathElems.toBCS R = Q₁ ++ .deref :: Q₂ ∧
        BC.Ty.StructAt v.toBC ([] ++ Q₁) (.mutBorrow b p c) := by
      push Not at hcross
      obtain ⟨R₁, S₁, hRS, hS, ℓ', β₀, β', σ_0, σ, u, hcr⟩ := hcross
      have hsp := Value.StructAlong.split_fw (hRS ▸ hR) hcr
      obtain ⟨e₁, S', rfl⟩ : ∃ e₁ S', S₁ = e₁ :: S' := by
        cases S₁ with
        | nil => exact absurd rfl hS
        | cons e₁ S' => exact ⟨e₁, S', rfl⟩
      have he₁ : e₁ = .deref := by
        have h₂ := hsp.2
        cases e₁ with
        | deref => rfl
        | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.StructAlong] at h₂
      subst he₁
      have hc := Read.structAt_toBC hcr hsp.1
      simp only [Value.toBC] at hc
      refine ⟨PathElems.toBCS R₁, PathElems.toBCS S', _, _, _, ?_, by simpa using hc⟩
      rw [hRS, PathElems.toBCS_append_ck]
      rfl
    obtain ⟨R_E, S_E, Q₁, ℓE, β₀E, βE, σ0E, σE, uE, hRE, hrE, hPE, hmin⟩ :=
      Env.arl_topmostCross hR hrMv (P₁ := []) (List.nil_append _).symm hb
    refine ⟨R_E, S_E, ℓE, β₀E, βE, σ0E, σE, uE, hRE, hrE,
      fun Q₁' Q₂' b p c h hs => hmin Q₁' Q₂' b p c ?_ (by rwa [List.nil_append])⟩
    rw [hPE, List.nil_append] at h
    exact h
  -- a Dead-Right node judgement at a prefix: WRAP-DR of the node (round m23, former row (2))
  have h2 : ∀ {P₁' P₂' : BC.PathElems} {u₁ t : BC.Ty} {Α' : BC.LftSet},
      PathElems.toBCS R = P₁' ++ P₂' → BC.Ty.StructAt v.toBC P₁' u₁ →
      BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) P₁' t →
      ((∃ (b : Option Lifetime) (τ'_p τ'_c : BC.Ty), t = .mutBorrow b τ'_p τ'_c ∧
          BC.LftDead (Env.hctx Γ Ω) b) ∨
        (∃ (b : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow b τ' ∧
          BC.LftDead (Env.hctx Γ Ω) b)) ∧
        BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false u₁ ∧ BC.Compat D u₁ t →
      (∀ w σ', BC.Ty.ReplaceAt v.toBC P₁' u₁ w σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w t →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          (.mutLoan (BC.LftVar.ofOpt γ) σ') (.mutLoan (BC.LftVar.ofOpt β) τ_f)) →
      Env.ArlCrossTiesAbove D Δ Γ Ω β τ_f v R P₁'.length →
      Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w :=
    fun hP' hst hpt hdr hrb _ =>
      Env.exitLiveWalk_arlNonStruct_loanDRX hv hπ hQs hrK hR (.of_cur (hv.not_outer_arlStruct_m146D hπ hvis hrK hR)) hP' hst hpt hdr hrb
  -- the whole loan judged Dead-Right: the WRAP of `E` (round m23, former row (4))
  have h4 : ∀ {t : BC.Ty} {Α' : BC.LftSet},
      BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) [] t →
      ((∃ (b : Option Lifetime) (τ'_p τ'_c : BC.Ty), t = .mutBorrow b τ'_p τ'_c ∧
          BC.LftDead (Env.hctx Γ Ω) b) ∨
        (∃ (b : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow b τ' ∧
          BC.LftDead (Env.hctx Γ Ω) b)) ∧
        BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) ∧
        BC.Compat D (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) t →
      (∀ s, BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' s t →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) s
          (.mutLoan (BC.LftVar.ofOpt β) τ_f)) →
      Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
    intro t Α' hpt hdr hrb
    obtain ⟨R_E, S_E, ℓE, β₀E, βE, σ0E, σE, uE, hRE, hrE, hmin⟩ := hEtop
    exact Env.exitLiveWalk_arlNonStruct_loanDRLoanE hv hπ hQs hrK hR hRE hrE hmin hpt hdr hrb
  -- `⊥` at a prefix: with no mutable borrow crossed between the `⊥` and `M`, the WRAP of `M`
  -- (`Env.exitLiveWalk_arlNonStruct_loanBotX`), the outer gap left
  have hbotH : ∀ {P₁' P₂' : BC.PathElems} {N A : BC.Ty} {Α' : BC.LftSet},
      PathElems.toBCS R = P₁' ++ P₂' → BC.Ty.StructAt v.toBC P₁' N →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N (.bot A) →
      (∀ w σ', BC.Ty.ReplaceAt v.toBC P₁' N w σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.bot A) →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          (.mutLoan (BC.LftVar.ofOpt γ) σ') (.mutLoan (BC.LftVar.ofOpt β) τ_f)) →
      Env.ArlCrossTiesAbove D Δ Γ Ω β τ_f v R P₁'.length →
      Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
    intro P₁' P₂' N A Α' hP' hσN hNA hrb hT
    by_cases hb : ∃ (Q₁ Q₂ : BC.PathElems) (b : Option BC.LftVar) (p c : BC.Ty),
        P₂' = Q₁ ++ .deref :: Q₂ ∧ BC.Ty.StructAt v.toBC (P₁' ++ Q₁) (.mutBorrow b p c)
    · -- the topmost borrow crossed below the `⊥` is wrapped instead of `M` (rounds m20–m21)
      obtain ⟨R_E, S_E, Q₁, ℓE, β₀E, βE, σ0E, σE, uE, hRE, hrE, hPE, hmin⟩ :=
        Env.arl_topmostCross hR hrMv hP' hb
      refine Env.exitLiveWalk_arlNonStruct_loanBotE hv hπ hvis hrK hR hRE hrE ?_ hPE hσN hmin
        hNA hrb
      intro out hwAll hstep q R₁ S ℓ' β₀ β' σ_0 σ u u₀ hR₁ hSne hcr hqpos hq hr hcur hsj hfull
        hng hgap
      by_cases hout : Ω.OutsideCurFrame π
      · refine h1 hout hP' hσN hNA hT R_E S_E Q₁ ℓE β₀E βE σ0E σE uE hRE hrE hPE hmin out hwAll hstep
          q R₁ S ℓ' β₀ β' σ_0 σ u u₀ hR₁ hSne hcr hqpos hq hr hcur hsj hfull hng ?_
        obtain ⟨S₀, rfl, hg⟩ := hgap
        refine ⟨S₀, rfl, ?_⟩
        rcases hg with h | h | h
        · exact .inl h
        · exact .inr (.inl h)
        · have hR_E : v.StructAlong R_E := (Value.StructAlong.split_fw (hRE ▸ hR) hrE).1
          exact .inr (.inr (Env.srcNFRest_of hR_E hR₁ hcr
            (fun hp => hnpd (hp.of_prefix hRE)) (Env.arlCrossContent_fks hv hrK hcr hout) hv.outerProtForms
            (qE := ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩) rfl (Env.arlGiven_notIFHC hv.get hvis hrK) h))
      · exfalso
        unfold Env.OutsideCurFrame at hcur hout
        rw [Env.curFrame_bindings_length_update, hqpos] at hcur
        exact hout hcur
    have hnmB : ∀ Q₁ Q₂ (b : Option BC.LftVar) p c, P₂' = Q₁ ++ .deref :: Q₂ →
        BC.Ty.StructAt v.toBC (P₁' ++ Q₁) (.mutBorrow b p c) → False :=
      fun Q₁ Q₂ b p c h₁ h₂ => hb ⟨Q₁, Q₂, b, p, c, h₁, h₂⟩
    refine Env.exitLiveWalk_arlNonStruct_loanBotX hv hπ hvis hrK hR hP' hσN hnmB ?_ hNA hrb
    intro out hwAll hstep q R₁ S ℓ' β₀ β' σ_0 σ u u₀ hR₁ hSne hcr hqpos hq hr hcur hsj hfull
      hng hgapW
    by_cases hout : Ω.OutsideCurFrame π
    · refine h1' hout hP' hσN hNA hnmB hT out hwAll hstep q R₁ S ℓ' β₀ β' σ_0 σ u u₀ hR₁ hSne
        hcr hqpos hq hr hcur hsj hfull hng ?_
      obtain ⟨S₀, rfl, hg⟩ := hgapW
      refine ⟨S₀, rfl, ?_⟩
      have hR₁s : v.StructAlong R₁ := (Value.StructAlong.split_fw (hR₁ ▸ hR) hcr).1
      have hc := Read.structAt_toBC hcr hR₁s
      simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hc
      have hPE : PathElems.toBCS R = PathElems.toBCS R₁ ++ .deref :: PathElems.toBCS S₀ := by
        rw [hR₁, PathElems.toBCS_append_ck]
        rfl
      rcases Env.arlCrossGap_tie hv.inv.hiddenWf hX hwfv hT (habove₁ hP' hnmB) hPE hc
          (Q := fun _ _ _ => False) (fun _ _ _ h => .inl h) hg with h | h | h
      · exact .inl h
      · obtain ⟨-, -, -, -, -, -, h⟩ := h
        exact h.elim
      · rcases h with h | h
        · exact .inr (.inl h)
        · exact .inr (.inr (Env.srcNFRest_of hR hR₁ hcr hnpd
          (Env.arlCrossContent_fks hv hrK hcr hout) hv.outerProtForms
            (qE := ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩) rfl (Env.arlGiven_notIFHC hv.get hvis hrK) h))
    · exfalso
      unfold Env.OutsideCurFrame at hcur hout
      rw [Env.curFrame_bindings_length_update, hqpos] at hcur
      exact hout hcur
  -- RightForget at a prefix: WRAP-V-IN at a current-frame root
  have hrfH : ∀ {P₁' P₂' : BC.PathElems} {u₁ τ' : BC.Ty} {ρ : Option Lifetime}
      {Α' : BC.LftSet},
      PathElems.toBCS R = P₁' ++ P₂' → BC.Ty.StructAt v.toBC P₁' u₁ →
      BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) P₁'
        (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
      ¬ BC.LftDead (Env.hctx Γ Ω) ρ →
      BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α' u₁ τ' →
      BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true u₁ →
      (∀ w σ', BC.Ty.ReplaceAt v.toBC P₁' u₁ w σ' →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
          (.mutLoan (BC.LftVar.ofOpt γ) σ') (.mutLoan (BC.LftVar.ofOpt β) τ_f)) →
      Env.ArlCrossTiesAbove D Δ Γ Ω β τ_f v R P₁'.length →
      Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
    intro P₁' P₂' u₁ τ' ρ Α' hP' hst hpt hρ hkill hf hrb hT
    refine Env.exitLiveWalk_arlNonStruct_loanVIn hv hπ hvis hrK hR hP' hst hpt hρ hkill hf hrb ?_
    by_cases hout : Ω.OutsideCurFrame π
    · -- the outer crossed borrows: non-subjects, and the VML keep's gap is empty (residue (5))
      intro R₁ S hRS hS ℓ' β₀ β' σ_0 σ u hcr
      obtain ⟨h₁, h₂⟩ := h5 hout hP' hst hpt hρ hkill hf hrb hT R₁ S hRS hS ℓ' β₀ β' σ_0 σ u hcr
      refine ⟨h₁, h₂.imp_right fun hng R_N N ρ₀ S₀ R₂ w' hPN hrN hρ₀ hRN hRR hw G hle ht => ?_⟩
      obtain ⟨hsS₀, hrN', hN, hwu⟩ :=
        Env.vmlCross_inputs (D := D) (Δ := Δ) hR hrMv hcr hRN hRR hrN hwfv
      rcases Env.vmlCross_keep hwfL.declsWf hsS₀ hrN' hN hw hwu ht with h | hg
      · exact h
      · exact absurd hg (hng R_N N ρ₀ S₀ R₂ hPN hrN hρ₀ hRN hRR G hle ht)
    · intro R₁ S hRS hS _ _ _ _ _ _ hcr
      obtain ⟨h₁, h₂⟩ :=
        Env.WalkViolator.arlCrossed_nonSubject_exitLive hv hπ hvis hrK hR hRS hS hcr hout
      exact ⟨h₂, .inl h₁⟩
  -- `⊥` of the whole loan: Subtype-MutableLoan-Dead-Left is a `⊥` at the empty prefix; else the
  -- topmost crossed borrow is wrapped instead of `M` at a current-frame root (round m20)
  have hbotLH : ∀ {A : BC.Ty} {Α' : BC.LftSet},
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) (.bot A) →
      (∀ s, BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' s (.bot A) →
        BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) s
          (.mutLoan (BC.LftVar.ofOpt β) τ_f)) →
      Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
    intro A Α' hNA hrb
    rcases BC.SubtypeTF.mutLoan_bot_inv_arlLoan hNA with ⟨hfL, hcL, hwA⟩ | ⟨hd, hσA⟩
    swap
    · refine hbotH (P₁' := []) (List.nil_append _).symm .nil hσA (fun w' σ' hrep hw => ?_)
        (fun _ _ _ _ _ _ _ hlt => absurd hlt (by simp))
      generalize v.toBC = σ₀ at hrep
      cases hrep
      exact hrb _ (.mutLoanDeadLeft (by simp only [BC.LftVar.monadLift_eq_ofOpt]) rfl hd hw)
    obtain ⟨R_E, S_E, ℓE, β₀E, βE, σ0E, σE, uE, hRE, hrE, hmin⟩ := hEtop
    exact Env.exitLiveWalk_arlNonStruct_loanBotLoanE hv hπ hQs hrK hR hRE hrE hmin hfL hcL hwA hrb
  by_cases hall : ∀ (P' Q₂ : BC.PathElems) (β'' : Option Lifetime) (σ c : BC.Ty),
      PathElems.toBCS R = P' ++ .deref :: Q₂ →
      BC.Ty.StructAt v.toBC P' (.mutBorrow (BC.LftVar.ofOpt β'') σ c) →
      Env.ArlCrossTieAt D Δ Γ Ω β τ_f P' β'' σ c
  · -- every crossed borrow has its tie: `M`'s own descent
    have hT : ∀ k, Env.ArlCrossTiesAbove D Δ Γ Ω β τ_f v R k := fun _ P' Q₂ β'' σ c hPQ hst _ => hall P' Q₂ β'' σ c hPQ hst
    refine Env.exitLiveWalk_arlNonStruct_loanG hv hπ hvis hrK hR
      (fun hP' hσN hNA hrb => hbotH hP' hσN hNA hrb (hT _))
      (fun hP' hst hpt hρ hkill hf hrb => hrfH hP' hst hpt hρ hkill hf hrb (hT _))
      (fun hP' hst hpt hdr hrb => h2 hP' hst hpt hdr hrb (hT _)) hbotLH h4 ?_
      (Env.arl_mDescentRes hv hπ hQs hrK hR) (fun _ => .of_notPinD_m115I hv.inv.hiddenWf hnpd)
    intro b τ'_p τ'_c hpath hbd hfull
    by_cases hout : Ω.OutsideCurFrame π
    · intro v' out q R₁ S ℓ' β₀ β' σ_0 σ u u₀ hwv hwK hR₁ hSne hcr hqpos hq hr hcur hsj hfullᵢ
        hng hgap
      refine h6 hout hpath hbd hfull (hT _) v' out q R₁ S ℓ' β₀ β' σ_0 σ u u₀ hwv hwK hR₁ hSne hcr
        hqpos hq hr hcur hsj hfullᵢ hng ?_
      obtain ⟨S₀, rfl, hg⟩ := hgap
      refine ⟨S₀, rfl, ?_⟩
      have hR₁s : v.StructAlong R₁ := (Value.StructAlong.split_fw (hR₁ ▸ hR) hcr).1
      have hc := Read.structAt_toBC hcr hR₁s
      simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hc
      have hPE : PathElems.toBCS R = PathElems.toBCS R₁ ++ .deref :: PathElems.toBCS S₀ := by
        rw [hR₁, PathElems.toBCS_append_ck]
        rfl
      rcases Env.arlCrossGap_tie hv.inv.hiddenWf hX hwfv (hT (PathElems.toBCS R).length)
          (fun P' Q₂ _ _ _ hPQ _ => by rw [hPQ]; simp) hPE hc (fun _ _ _ h => h) hg with
        h | h | h | h
      · exact .inl h
      · exact .inr (.inl h)
      · exact .inr (.inr (.inl h))
      · exact .inr (.inr (.inr (Env.srcNFRest_of hR hR₁ hcr hnpd
          (Env.arlCrossContent_fks hv hrK hcr hout) hv.outerProtForms
            (qE := ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩) rfl (Env.arlGiven_notIFHC hv.get hvis hrK) h)))
    · intro _ out q _ _ _ _ _ _ _ _ _ _ _ _ _ _ hqpos _ _ hcur
      exfalso
      unfold Env.OutsideCurFrame at hcur hout
      rw [Env.curFrame_bindings_length_update, hqpos] at hcur
      exact hout hcur
  · /- the topmost crossed borrow `E` without a tie: its own descent stops at a node judgement
       above it (its found outcome would be the tie, `BC.SubtypeTF.mutBorrow_tie_or_onlyDR`),
       which is also a descent outcome of `M` (the same prefix), every crossed borrow above it
       tied -/
    classical
    have hex : ∃ n, ∃ (P' Q₂ : BC.PathElems) (β'' : Option Lifetime) (σ c : BC.Ty),
        PathElems.toBCS R = P' ++ .deref :: Q₂ ∧
        BC.Ty.StructAt v.toBC P' (.mutBorrow (BC.LftVar.ofOpt β'') σ c) ∧ P'.length = n ∧
        ¬ Env.ArlCrossTieAt D Δ Γ Ω β τ_f P' β'' σ c := by
      push Not at hall
      obtain ⟨P', Q₂, β'', σ, c, hPQ, hst, hnt⟩ := hall
      exact ⟨_, P', Q₂, β'', σ, c, hPQ, hst, rfl, hnt⟩
    obtain ⟨PE, QE, βE, σE, cE, hPQE, hstE, hlen, hnt⟩ := Nat.find_spec hex
    have hT : Env.ArlCrossTiesAbove D Δ Γ Ω β τ_f v R (Nat.find hex) := by
      intro P' Q₂ β'' σ c hPQ hst hlt
      by_contra hnt'
      exact Nat.find_min hex hlt ⟨P', Q₂, β'', σ, c, hPQ, hst, rfl, hnt'⟩
    have hTP : ∀ {P₁' P₂' : BC.PathElems}, PE = P₁' ++ P₂' → Env.ArlCrossTiesAbove D Δ Γ Ω β τ_f v R P₁'.length := by
      intro P₁' P₂' hP' P' Q₂ β'' σ c hPQ hst hlt
      refine hT P' Q₂ β'' σ c hPQ hst (lt_of_lt_of_le hlt ?_)
      rw [← hlen, hP', List.length_append]
      exact Nat.le_add_right _ _
    have hPR : ∀ {P₁' P₂' : BC.PathElems}, PE = P₁' ++ P₂' →
        PathElems.toBCS R = P₁' ++ (P₂' ++ .deref :: QE) := by
      intro P₁' P₂' hP'
      rw [hPQE, hP', List.append_assoc]
    rcases Env.arl_descentResBC hwfL hv.get hQs hrK hstE trivial
        (fun _ _ _ _ h => by cases h) with
      ⟨t, Α', hpath, hh, hsubu, -, hrbE⟩ |
        ⟨P₁', P₂', u₁, t, Α', hP', hst, hpt, hj, -, hrb⟩ |
        ⟨t, Α', hpt, hj, -, hrb⟩
    · rcases BC.SubtypeTF.mutBorrow_tie_or_onlyDR hsubu hh with htie | ⟨b, p', c', rfl, hodr⟩
      · exact absurd ⟨t, Α', hpath, hsubu, htie⟩ hnt
      · -- related only by Dead-Right: WRAP-DR of the crossed borrow (round m23)
        obtain ⟨hfE, hcE⟩ :=
          BC.SubtypeTF.DeadRightAlongF.node
            (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hstE.wellFormed hwfv)
            (by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hsubu) hodr
        refine Env.exitLiveWalk_arlNonStruct_loanDRX hv hπ hQs hrK hR (.of_cur (hv.not_outer_arlStruct_m146D hπ hvis hrK hR)) hPQE hstE hpath
          ⟨.inl ⟨b, p', c', ?_, hodr.1⟩,
            by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hfE,
            by simpa only [BC.LftVar.monadLift_eq_ofOpt] using hcE⟩ hrbE
        simp only [BC.LftVar.monadLift_eq_ofOpt]
    · rcases hj with ⟨A, rfl, hNA⟩ | ⟨ρ, τ', rfl, hρ, hkill, hf⟩ | hdr
      · exact hbotH (hPR hP') hst hNA hrb (hTP hP')
      · exact hrfH (hPR hP') hst hpt hρ hkill hf hrb (hTP hP')
      · exact h2 (hPR hP') hst hpt hdr hrb (hTP hP')
    · rcases hj with ⟨A, rfl, hNA⟩ | ⟨ρ, τ', rfl, hρ, hkill, hf⟩ | hdr
      · exact hbotLH hNA hrb
      · exact Env.exitLiveWalk_arlNonStruct_loanVTop hv hπ hvis hrK hR hpt hρ hkill hf hrb
      · exact h4 hpt hdr hrb

/-- **Walk branch (b), the non-structural image: `u`'s future type `τ_f` has a node without a
    structural head at a prefix `P₁` of `M`'s image path** (`Env.arlImage_cases`, first outcome):
    `M = MB(ℓ, α₀, some α, …)` (`α` hidden and unprotected) sits at the structural path `R` of the
    given-back value `v` of `u = ARL(a, τ_p₁, τ_c₁, β, τ_f, FML(γ, v))`, at a visible path of a
    named binding (any frame), and `τ_f`'s node `τ₁` at `P₁` is a `⊥` or a node other than a box,
    a tuple, a constructor or a mutable borrow type.

    **Mechanized** (the terminal WRAP of `M`, third outcome; Ω₁ = Ω): `τ₁` a `⊥ A` and `R`
    crossing no mutable borrow, any `β`. At `M` (`P₂ = []`): `Env.ExitWrapStep.of_arlBot_live_arlShapes`
    (`of_arlBot_liveP`, `BotPromisesAlong` vacuous); at a strict prefix (`P₂ ≠ []`): `M` itself
    wrapped as `⊥(some M) (toBC M)`, `Env.ExitWrapStep.of_arlBotPre_arlShapes`
    (`BC.SubtypeTF.replaceBot_pre`); below a constructor that `τ_f` records as an ADT type
    (`τ₁ = adt T αs τs`, Subtype-Cons-Adt, `P₁ ≠ []`) whose instantiated field type has a `⊥` at a
    prefix of `M`'s path in the field (one constructor layer): `M` wrapped likewise,
    `Env.ExitWrapStep.of_arlBotAdt_arlShapes` (`BC.SubtypeTF.adtField_replaceBot_arlShapes`).
    The fresh kill-steps: `M`'s killed forms from the WRAP
    (`HasType.kill_le`); every mutable borrow inside `M`'s content `w`, now below the `⊥`, by the
    position transport `Env.FksAt.insertBot_arlShapes` from FKS at its old position
    (`Env.FksAt.of_fks2_arlShapes`); no live-form premise holds below a `⊥`.

    The remaining shapes (the residual branch) (`reports/bc3-w3-i3i5.md` §I5.2):
    * `R` crossing a mutable borrow, at a mechanized WRAP shape: `Env.exitLiveWalk_arlNonStruct_crossWrap`
      (ARL-NS-CROSS-WRAP);
    * `R` crossing a mutable borrow, at another shape: `Env.exitLiveWalk_arlNonStruct_crossOther`
      (ARL-NS-CROSS-OTHER);
    * no crossing, any other node `τ₁` (an ADT type, a loan / reserved / other node): the descent
      of the re-check through the transparent layers, `Env.exitLiveWalk_arlNonStruct_loan`
      (round 30: complete; the former residues ARL-NS-ADT and ARL-NS-LOAN are deleted, the dead
      clause inside an ADT field type being `Env.arlPath_deadClause_adtField`). -/
theorem Env.exitLiveWalk_arlNonStruct {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) {P₁ P₂ : BC.PathElems} {τ₁ : BC.Ty}
    (hP : PathElems.toBCS R = P₁ ++ P₂) (hτ₁ : BC.Ty.StructAt τ_f P₁ τ₁)
    (hn : ¬ τ₁.StructHead) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  by_cases htop : Env.ArlTopRFLive D Δ Γ Ω root Q β τ_f γ v
  · -- the re-check of `u` admits RightForget at a live `β`: WRAP-V-TOP (round 22)
    obtain ⟨hβ, hsv, hγd, hfv⟩ := htop
    obtain ⟨out, hstep⟩ := Env.ExitWrapVStep.of_top hwfL hhw hget hvis hrK hR hrM hsv hγd hfv hβ
    exact ⟨Ω, .refl, fun _ h => h,
      .inr (.inr (.inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep⟩))))⟩
  by_cases hin : Env.ArlTopOK τ_f ∧ Env.ArlInRFLive D Δ Γ Ω root Q τ_f v R ∧
      ((∀ R₁ S, R = R₁ ++ S → S ≠ [] →
        ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) ∨ ¬ Ω.OutsideCurFrame π)
  · -- an inner RightForget at a live `ρ` under a congruence re-check, no mutable borrow crossed
    -- (round 24) or a current-frame root (round 28: the crossed borrows are non-subjects):
    -- WRAP-V-IN
    obtain ⟨hτ, hin, hnc⟩ := hin
    by_cases hdrR : ∃ R₁ R₂, R = R₁ ++ R₂ ∧ v.StructAlong R₁ ∧
        BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
          (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f (PathElems.toBCS R₁)
    · /- W-DR (#16): the typing of `v` crosses, along `R₁`, a borrow related to `τ_f` only by
         Subtype-MutableBorrow-Dead-Right; the congruence re-check exists (no top RightForget at a
         live `β`), so the first crossing is WRAP-DR'd, sixth outcome -/
      obtain ⟨R₁, R₂, hRR₁, hsR₁, hdr⟩ := hdrR
      obtain ⟨hle, hsv⟩ := Env.arlTop_congr hwfL hget hvis hrK hR hrM hτ htop
      have hQs : root.FoldedSpineAlong Q :=
        Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
      obtain ⟨out, hstep, -⟩ := Env.ExitWrapDRStepAct.of_arlCrossing
        hwfL hhw hget hQs hrK hsR₁ hle
        hsv hdr (hv.crossNonSubjCur_m233A (S₁ := R₂) (by rw [hπ, hRR₁]; simp))
      exact Env.walkOutcome_wdr hv.inv (.inl hstep)
        fun ho => absurd ho (hv.not_outer_arlStruct_m146D hπ hvis hrK hR)
    obtain ⟨hle, hsv⟩ := Env.arlTop_congr hwfL hget hvis hrK hR hrM hτ htop
    have hcr : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
        ∀ ℓ' β₀ β' σ_0 σ u, Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u) →
          ¬ Ω.OutsideCurFrame ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩ ∧
            ¬ Env.FksSubject Γ Ω ⟨π.pos, Q ++ .loan :: .loan :: R₁⟩ β₀ := by
      intro R₁ S hRS hS ℓ' β₀ β' σ_0 σ u hcr
      rcases hnc with hnc | hcur
      · exact absurd hcr (hnc R₁ S hRS hS ℓ' β₀ β' σ_0 σ u)
      · exact Env.WalkViolator.arlCrossed_nonSubject_exitLive hv hπ hvis hrK hR hRS hS hcr hcur
    obtain ⟨out, hstep⟩ := Env.ExitWrapVStep.of_in hwfL hhw hget hvis hrK hR hrM hle hsv hin
      (fun R₁ R₂ hRR hs hdr => hdrR ⟨R₁, R₂, hRR, hs, hdr⟩) hcr
    exact ⟨Ω, .refl, fun _ h => h,
      .inr (.inr (.inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep⟩))))⟩
  by_cases hgood : Env.ArlNonStructWrapShape D τ₁ P₁ P₂ ∧
      (∀ R₁ S, R = R₁ ++ S → S ≠ [] →
        ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u))
  swap
  · -- the residual branch: the crossings (two residues) and the transparent descent
    by_cases hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
        ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)
    · exact Env.exitLiveWalk_arlNonStruct_loan hv hπ hvis hrK hR hnc
    · by_cases hdr : Env.ArlTopOK τ_f ∧ ∃ R₁ R₂, R = R₁ ++ R₂ ∧ v.StructAlong R₁ ∧
          BC.SubtypeTF.DeadRightAlong D Δ.toBC (Env.hctx Γ Ω)
            (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) v.toBC τ_f (PathElems.toBCS R₁)
      · /- W-DR (round m10): a crossing related to `τ_f` only by Subtype-MutableBorrow-Dead-Right
             under the congruence re-check (no top RightForget at a live `β`): WRAP-DR of the
             first crossing, sixth outcome -/
        obtain ⟨hτ, R₁, R₂, hRR₁, hsR₁, hdrR⟩ := hdr
        obtain ⟨hle, hsv⟩ := Env.arlTop_congr hwfL hget hvis hrK hR hrM hτ htop
        have hQs : root.FoldedSpineAlong Q :=
          Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
        obtain ⟨out, hstep, -⟩ := Env.ExitWrapDRStepAct.of_arlCrossing
          hwfL hhw hget hQs hrK hsR₁
          hle hsv hdrR (hv.crossNonSubjCur_m233A (S₁ := R₂) (by rw [hπ, hRR₁]; simp))
        exact Env.walkOutcome_wdr hv.inv (.inl hstep)
          fun ho => absurd ho (hv.not_outer_arlStruct_m146D hπ hvis hrK hR)
      by_cases hshape : Env.ArlNonStructWrapShape D τ₁ P₁ P₂
      · exact Env.exitLiveWalk_arlNonStruct_crossWrap hv hπ hvis hrK hR hP hτ₁ hn hshape hdr
      · exact Env.exitLiveWalk_arlNonStruct_crossOther hv hπ hvis hrK hR hnc htop
  obtain ⟨hshape, hnc⟩ := hgood
  have hQs : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
  have hσR := Read.structAt_toBC hrM hR
  have hnm := hR.noMutBC_arlShapes hnc
  /- the WRAP of `M`: at the `⊥` of `τ_f` (`P₂ = []`), below it (`P₂ ≠ []`), or below a `⊥` of
     the field type of a constructor recorded as an ADT type -/
  obtain ⟨A, out, hwAll, hstep, hkill, hle⟩ : ∃ A out,
      Write root (Q ++ .loan :: .loan :: R) (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)) A)
        out ∧ Env.ExitWrapStep D Δ Γ Ω (Ω.update π.pos out) ∧
      HasType D Δ ((Env.hctx Γ Ω).killOpt (some α)) ∅ w τ_p ∧
      BC.LftLe (Env.hctx Γ Ω) (some α) (some α₀) := by
    rcases hshape with ⟨A₁, rfl⟩ | ⟨hP₁, T', αs, τs', k, P₂', rfl, rfl, hF⟩
    swap
    · exact ⟨_, Env.ExitWrapStep.of_arlBotAdt_arlShapes hwfL hhw hget hQs hrK hR hrM hP hP₁ hτ₁
        hF hnm hnc⟩
    by_cases hP₂ : P₂ = []
    · subst hP₂
      rw [List.append_nil] at hP
      rw [← hP] at hτ₁
      exact ⟨A₁, Env.ExitWrapStep.of_arlBot_live_arlShapes hwfL hhw hget hQs hrK hR hrM hτ₁
        (BC.Ty.botPromisesAlong_noMut_arlShapes hσR hnm) hnc⟩
    · exact ⟨_, Env.ExitWrapStep.of_arlBotPre_arlShapes hwfL hhw hget hQs hrK hR hrM hP hP₂ hτ₁
        (BC.Ty.botPromisesAlong_noMut_arlShapes hσR hnm) hnc⟩
  obtain ⟨-, -, -, -, -, hhid, hanc, -⟩ := hstep.facts hv.inv.toCore hv.pre
  have hK : Env.hctx Γ (Ω.update π.pos out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hhid]) fun q => by rw [hanc]
  rw [← hπ] at hwAll
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hwE : EnvWrite Ω π (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)) A)
      (Ω.update π.pos out) := .base hl hwAll rfl
  have hget₁ : (Ω.update π.pos out).bindings[π.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π.pos out hget]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1
  have hl₁ : (Ω.update π.pos out).lookup π.pos = some out := by simp [Env.lookup, hget₁]
  have hrb : EnvRead (Ω.update π.pos out) π
      (.bot (some (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)) A) := .base hl₁ (Write.readback hwAll)
  refine ⟨Ω, .refl, fun _ h => h, .inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep,
    fun q ℓ' β₀ β' σ_0 σ u hr hnk => ?_⟩))⟩
  rcases EnvWrite.mutBorrow_notKept_cases hwE hl (Q := Q) (e₀ := .loan) (P := .loan :: R) hπ hrK
      (Value.actStored_contentContainer (u := .activatedResLoan a τ_p₁ τ_c₁ β τ_f
        (.fakeMutLoan γ v)) rfl (.fakeMutLoan γ v)).1 hr hnk with
    ⟨S, rfl, hn⟩ | ⟨hqpos, ⟨u₀, hold⟩, S, S', hSne, hproj, hq'⟩
  · cases S with
    | nil => cases Read.det hn (.base rfl rfl)
    | cons e S =>
        obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hn
        cases e with
        | bot =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            cases S with
            | nil =>
                have he := Read.det hcS (.base rfl rfl)
                simp only [Value.mutBorrow.injEq] at he
                obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
                refine ⟨fun _ _ _ => ⟨fun hlp => ?_, fun _ => ?_⟩, fun a' ha _ _ _ _ => ?_⟩
                · exfalso
                  rcases hlp with h | hi | hi | ⟨-, hr' | hr'⟩
                  · cases h
                  · exact Env.not_insideFoldedNotHiding_of_bot_mem (by simp) hi
                  · exact Env.not_insideFoldedNotHidingHeld_zero hi
                  · exact Env.not_revealablePath_below_bot hrb .bot [] hr'
                  · exact Env.not_revealablePathHeld_zero hr'
                · rw [hK]
                  exact HasType.kill_le hkill hle
                · cases ha
                  rw [hK]
                  exact hkill
            | cons e' T =>
                have hnvπ : ¬ Ω.VisiblePath π := fun ⟨x', v', hv', hvis'⟩ => hv.not_visible (by
                  rw [hget] at hv'
                  obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
                  exact hvis')
                exact Env.FksAt.insertBot_arlShapes (.base hl hv.read) hwE hK hhid hanc hnvπ
                  (fun _ _ _ _ _ _ _ hx => Env.FksAt.of_fks2_arlShapes hv.inv.frozenKillSteps2 hx)
                  hr
        | var | loan | cycle | deref | field _ | ifThenElse => simp [Value.childAt] at hc
  · exfalso
    have hrq : Read root q.projs (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) := by
      cases hold with
      | base hl' hr' =>
          rw [hqpos, hl] at hl'
          cases hl'
          exact hr'
    rw [hq'] at hproj hrq
    rw [hπ, List.append_assoc, List.cons_append] at hproj
    have hSR := List.append_cancel_left hproj
    simp only [List.cons.injEq] at hSR
    obtain ⟨-, hSR⟩ := hSR
    cases S' with
    | nil =>
        obtain ⟨y, hy, hyr⟩ := hrq.split
        cases Read.det hy hrK
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hyr
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        cases Read.det hcr (.base rfl rfl)
    | cons e₁ R₁ =>
        simp only [List.cons_append, List.cons.injEq] at hSR
        obtain ⟨rfl, hR₁⟩ := hSR
        obtain ⟨y, hy, hyr⟩ := hrq.split
        cases Read.det hy hrK
        obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hyr
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        obtain ⟨c', hc', hcr'⟩ := Read.cons_iff.mp hcr
        simp only [Value.childAt, Option.some.injEq] at hc'
        subst hc'
        exact hnc R₁ S hR₁ hSne _ _ _ _ _ _ hcr'

/-- **The ARL dead-region sub-case closes under `hadr`** (`reports/bc3-inv-run554.md` §6): in
    branch (b), when `M`'s image in `τ_f` is a mutable-borrow region dead in `Γ^Ω`, the fact
    `Env.ArlDeadRegionProt Γ Ω` protects `α₀`, contradicting the violator
    (`Env.ArlDeadRegionProt.absurd_arl`). -/
theorem Env.exitLiveWalk_arlDead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hcur : π.pos < Ω.curFrame.bindings.length)
    (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    {b : Option Lifetime} {τ'_p τ'_c : BC.Ty}
    (hst : BC.Ty.StructAt τ_f (PathElems.toBCS R) (.mutBorrow b τ'_p τ'_c))
    (hb : BC.LftDead (Env.hctx Γ Ω) b) (hS : S x) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hr₂⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  have hpa := hv.pinAlong
  rw [hπ] at hpa
  exact (hv.arl.absurd_arl hcur hv.get hS hvis hrK hr₂ hpa hst hb hv.init_hidden
    hv.init_unprot).elim

/-- **Walk branch (b): the last hidden node is an activated reserved loan `u` at a visible path
    of a named binding (any frame)**, whose content is a fake mutable loan `FML(γ, v)`, and `M`
    sits in `v` along a structural path `R` (the shape of `Env.ActWrapStep.of_arlBot`). By `M`'s
    image in `u`'s future type `τ_f` (`Env.arlImage_cases`; a live region there is impossible):
    * a node without a structural head at a prefix (a `⊥`: WRAP): residue
      `Env.exitLiveWalk_arlNonStruct`;
    * a dead region `b` with the root in the current frame, `S x` and `b` dead in `Γ^Ω`: closed by
      `hadr` (`Env.exitLiveWalk_arlDead`);
    * any other dead region with the re-check in `Γ^Ω` (the congruence, or RightForget at a dead
      `β`, `BC.LftCtx.kill_eq_of_dead`): ActNORM (`Env.exitLiveWalk_arlNormFull`) with `M`'s full
      form from `endable` (`Env.arlFull_of_tie_endable_arlPath`) or the residue
      `Env.exitLive_arlOther_TODO` (`Env.exitLiveWalk_arlFull`);
    * RightForget at a live `β`: WRAP-V (`Env.ExitWrapVStep.of_top`, round 21), the fifth
      outcome; its preservation is `Env.ExitWrapVStep.carry`. -/
theorem Env.exitLiveWalk_arlVisible {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hr₂⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  have hQs₀ : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
  rcases Env.arlImage_cases hwfL hv.inv.hiddenWf hv.get hvis hrK hR hr₂ hv.view_hidden
      hv.view_unprot with ⟨P₁, P₂, τ₁, hP, hτ₁, hn⟩ |
      ⟨b, τ'_p, τ'_c, img, Γ', Α', hst, himg, hτf, hΓ', hsub, hfree, hb, hsv, hcase⟩ |
      ⟨Γ', hΓ', hdr, hsv, hcase⟩
  · exact Env.exitLiveWalk_arlNonStruct hv hπ hvis hrK hR hP hτ₁ hn
  rotate_left
  · /- W-DR (#22): a mutable borrow crossed by `R` related to `τ_f` only by
       Subtype-MutableBorrow-Dead-Right. A congruence re-check (in `Γ^Ω`): WRAP-DR of the first
       crossing (`Env.ExitWrapDRStepAct.of_arlCrossing`), sixth outcome; RightForget at a live
       `β`: WRAP-V-TOP as below (it does not read `M`'s image), fifth outcome. -/
    have hQs : root.FoldedSpineAlong Q :=
      Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
    have hcong : Γ' = Env.hctx Γ Ω ∧ BC.LftLe (Env.hctx Γ Ω) γ β ∨
        (¬ BC.LftDead (Env.hctx Γ Ω) β ∧ Γ' = (Env.hctx Γ Ω).killOpt β ∧ BC.LftDead Γ' γ ∧
          BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) true
            v.toBC) := by
      by_cases hβ : BC.LftDead (Env.hctx Γ Ω) β
      · have hΓe : Γ' = Env.hctx Γ Ω := by
          rcases hΓ' with h | h
          · exact h
          · rw [h, BC.LftCtx.kill_eq_of_dead hβ]
        refine .inl ⟨hΓe, ?_⟩
        rcases hcase with ⟨-, h⟩ | ⟨-, hd, -⟩
        · exact h
        · rw [hΓe] at hd
          exact .deadLe hd
      · rcases hcase with h | ⟨hk, hγd, hfv⟩
        · exact .inl h
        · exact .inr ⟨hβ, hk, hγd, hfv⟩
    rcases hcong with ⟨rfl, hle⟩ | ⟨hβ, rfl, hγd, hfv⟩
    · obtain ⟨out, hstep, -⟩ := Env.ExitWrapDRStepAct.of_arlCrossing
        hwfL hv.inv.hiddenWf hv.get hQs
        hrK hR hle hsv hdr (hv.crossNonSubjCur_m233A (S₁ := []) (by rw [hπ]; simp))
      exact Env.walkOutcome_wdr hv.inv (.inl hstep)
        fun ho => absurd ho (hv.not_outer_arlStruct_m146D hπ hvis hrK hR)
    · obtain ⟨out, hstep⟩ := Env.ExitWrapVStep.of_top hwfL hv.inv.hiddenWf hv.get hvis hrK
        hR hr₂ hsv hγd hfv hβ
      exact ⟨Ω, .refl, fun _ h => h,
        .inr (.inr (.inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep⟩))))⟩
  · by_cases hS : π.pos < Ω.curFrame.bindings.length ∧ S x ∧ BC.LftDead (Env.hctx Γ Ω) b ∧
        img = .mutBorrow (BC.LftVar.ofOpt b) τ'_p τ'_c
    · obtain ⟨hcur, hSx, hbd, rfl⟩ := hS
      exact Env.exitLiveWalk_arlDead hv hπ hcur hvis hrK
        (by simp only [BC.LftVar.monadLift_eq_ofOpt]; exact hst) hbd hSx
    · by_cases hβ : BC.LftDead (Env.hctx Γ Ω) β
      · have hΓe : Γ' = Env.hctx Γ Ω := by
          rcases hΓ' with h | h
          · exact h
          · rw [h, BC.LftCtx.kill_eq_of_dead hβ]
        subst hΓe
        have hle : BC.LftLe (Env.hctx Γ Ω) γ β := by
          rcases hcase with ⟨-, h⟩ | ⟨-, hd, -⟩
          · exact h
          · exact .deadLe hd
        rcases Env.exitLiveWalk_arlFull hv hπ hvis hrK hR (.mutLoan (.of_structAt hst)) himg hsub
            (hfree rfl) hb with hfull | ⟨hfM, hcM⟩ | hout
        · exact Env.exitLiveWalk_arlNormFull hv hπ hvis hrK hR hst himg hle hsv hfull
        · exact Env.exitLiveWalk_arlVisWrapDR hv hπ hQs₀ hrK hR (.of_cur (hv.not_outer_arlStruct_m146D hπ hvis hrK hR)) hst himg hle hsv hfM hcM hb
        · exact hout
      · rcases hΓ' with rfl | rfl
        · have hle : BC.LftLe (Env.hctx Γ Ω) γ β := by
            rcases hcase with ⟨-, h⟩ | ⟨-, hd, -⟩
            · exact h
            · exact .deadLe hd
          rcases Env.exitLiveWalk_arlFull hv hπ hvis hrK hR (.mutLoan (.of_structAt hst)) himg
              hsub (hfree rfl) hb with hfull | ⟨hfM, hcM⟩ | hout
          · exact Env.exitLiveWalk_arlNormFull hv hπ hvis hrK hR hst himg hle hsv hfull
          · exact Env.exitLiveWalk_arlVisWrapDR hv hπ hQs₀ hrK hR (.of_cur (hv.not_outer_arlStruct_m146D hπ hvis hrK hR)) hst himg hle hsv hfM hcM hb
          · exact hout
        · rcases hcase with ⟨hk, hle⟩ | ⟨-, hγd, hfv⟩
          · -- `kill(Γ^Ω, β) = Γ^Ω`: the congruence, ActNORM
            rw [hk] at hsv hsub hb
            rcases Env.exitLiveWalk_arlFull hv hπ hvis hrK hR (.mutLoan (.of_structAt hst)) himg
                hsub (hfree hk) hb with hfull | ⟨hfM, hcM⟩ | hout
            · exact Env.exitLiveWalk_arlNormFull hv hπ hvis hrK hR hst himg hle hsv hfull
            · exact Env.exitLiveWalk_arlVisWrapDR hv hπ hQs₀ hrK hR (.of_cur (hv.not_outer_arlStruct_m146D hπ hvis hrK hR)) hst himg hle hsv hfM hcM hb
            · exact hout
          · -- RightForget at a live `β`: WRAP-V (R-WV-TOP), the fifth outcome with `Ω₁ = Ω`
            obtain ⟨out, hstep⟩ := Env.ExitWrapVStep.of_top hwfL hv.inv.hiddenWf hv.get hvis hrK
              hR hr₂ hsv hγd hfv hβ
            exact ⟨Ω, .refl, fun _ h => h,
              .inr (.inr (.inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep⟩))))⟩

/-- Proof-only (round m52A): **a RightForget node judgement at a live region in the descent of
    `u`'s re-check** (`Env.arl_mDescentRes`'s second and third outcomes with
    Subtype-MutableLoan-RightForget at a region `ρ` not dead): at a prefix `P₁` of `M`'s image path
    (the source's node `u₁` there), or of the whole fake loan, after transparent -Right layers of
    `⌊β mut τ_f⌋`, with the rebuild of the re-check. The visible twins are WRAP-V-IN
    (`Env.exitLiveWalk_arlNonStruct_loanVIn`) and WRAP-V-TOP through the layers
    (`Env.exitLiveWalk_arlNonStruct_loanVTop`), whose steps read `root.VisibleAlong Q`. -/
def Env.RnfRFLive_m52A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (Q : PathElems) (β : Option Lifetime) (τ_f : BC.Ty) (γ : Option Lifetime) (v : Value)
    (R : PathElems) : Prop :=
  (∃ (P₁ P₂ : BC.PathElems) (u₁ τ' : BC.Ty) (ρ : Option Lifetime) (Α' : BC.LftSet),
    PathElems.toBCS R = P₁ ++ P₂ ∧ BC.Ty.StructAt v.toBC P₁ u₁ ∧
    BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) P₁ (.mutLoan (BC.LftVar.ofOpt ρ) τ') ∧
    ¬ BC.LftDead (Env.hctx Γ Ω) ρ ∧
    BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α' u₁ τ' ∧
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true u₁ ∧
    ∀ w σ', BC.Ty.ReplaceAt v.toBC P₁ u₁ w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (.mutLoan (BC.LftVar.ofOpt γ) σ') (.mutLoan (BC.LftVar.ofOpt β) τ_f)) ∨
  (∃ (τ' : BC.Ty) (ρ : Option Lifetime) (Α' : BC.LftSet),
    BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) [] (.mutLoan (BC.LftVar.ofOpt ρ) τ') ∧
    ¬ BC.LftDead (Env.hctx Γ Ω) ρ ∧
    BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α' (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) τ' ∧
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) ∧
    ∀ s, BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' s (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) s
        (.mutLoan (BC.LftVar.ofOpt β) τ_f))

/-- Proof-only (round m52A): **an ADT fork of the transparent descent**: at a prefix `P₁` of `P`,
    `X` reaches an ADT type `T` whose field `k` (the next path element) has different
    instantiated field types in two constructors without existentials (or two declarations) — the
    only way two `BC.Ty.ArlPathAt` derivations to the same path can reach different
    mutable-borrow images (`Env.arlPath_mbDet_m52A`). -/
def Env.ArlAdtFork_m52A (D : BC.DeclCtx) (X : BC.Ty) (P : BC.PathElems) : Prop :=
  ∃ (P₁ P₂ : BC.PathElems) (k : Nat) (T : String) (αs αs' : List (Option Lifetime))
    (τs : List BC.Ty) (T_d T_d' : BC.TypeDecl) (n n' : Nat) (F F' : BC.Ty),
    P = P₁ ++ .field k :: P₂ ∧ BC.Ty.ArlPathAt D X P₁ (.adt T (αs.map BC.LftVar.ofOpt) τs) ∧
    αs'.map BC.LftVar.ofOpt = αs.map BC.LftVar.ofOpt ∧
    D.HasTypeDecl T T_d ∧ D.HasTypeDecl T T_d' ∧ T_d.ctorExists n = [] ∧
    T_d'.ctorExists n' = [] ∧ (T_d.fieldTypes n αs τs)[k]? = some F ∧
    (T_d'.fieldTypes n' αs' τs)[k]? = some F' ∧ F ≠ F'

/-- An ADT fork below a prefix of transparent / structural steps. -/
theorem Env.ArlAdtFork_m52A.lift {D : BC.DeclCtx} {τ X : BC.Ty} {P : BC.PathElems}
    (h : Env.ArlAdtFork_m52A D τ P) (pre : BC.PathElems)
    (hp : ∀ {Q t}, BC.Ty.ArlPathAt D τ Q t → BC.Ty.ArlPathAt D X (pre ++ Q) t) :
    Env.ArlAdtFork_m52A D X (pre ++ P) := by
  obtain ⟨P₁, P₂, k, T, αs, αs', τs, T_d, T_d', n, n', F, F', rfl, hpa, hαs, hd, hd', hex, hex',
    hF, hF', hne⟩ := h
  exact ⟨pre ++ P₁, P₂, k, T, αs, αs', τs, T_d, T_d', n, n', F, F', by simp, hp hpa, hαs, hd, hd',
    hex, hex', hF, hF', hne⟩

/-- **Two transparent descents to the same path reach the same mutable-borrow image, up to an
    ADT fork** (round m52A): a mutable-borrow target and a mutable-borrow or reserved-borrow
    target (`Env.ArlMBImg`'s two forms) of `BC.Ty.ArlPathAt D X P` have the same region and
    contents, unless the descent passes an ADT type into the field types of two different
    constructors (`Env.ArlAdtFork_m52A`). The transparent layers (mutable / shared / reserved
    loan types) cannot stop at a borrow image, and a reserved-borrow image is passed into the
    mutable borrow type it reverses. -/
theorem Env.arlPath_mbDet_m52A {D : BC.DeclCtx} {X : BC.Ty} {P : BC.PathElems} {t₁ : BC.Ty}
    (h₁ : BC.Ty.ArlPathAt D X P t₁) :
    ∀ {β₁ : Option BC.LftVar} {p₁ c₁ : BC.Ty} {t₂ : BC.Ty} {β₂ : Option BC.LftVar} {p₂ c₂ : BC.Ty},
      t₁ = .mutBorrow β₁ p₁ c₁ → BC.Ty.ArlPathAt D X P t₂ →
      (t₂ = .mutBorrow β₂ p₂ c₂ ∨ ∃ α₂, t₂ = .resBorrow α₂ c₂ β₂ p₂) →
      (β₁ = β₂ ∧ p₁ = p₂ ∧ c₁ = c₂) ∨ Env.ArlAdtFork_m52A D X P := by
  induction h₁ with
  | nil =>
      intro β₁ p₁ c₁ t₂ β₂ p₂ c₂ ht₁ h₂ ht₂
      subst ht₁
      cases h₂ with
      | nil =>
          rcases ht₂ with h | ⟨α₂, h⟩
          · simp only [BC.Ty.mutBorrow.injEq] at h
            exact .inl h
          · cases h
  | box _ ih =>
      intro β₁ p₁ c₁ t₂ β₂ p₂ c₂ ht₁ h₂ ht₂
      cases h₂ with
      | box h₂' =>
          exact (ih ht₁ h₂' ht₂).imp id fun hf => hf.lift [.deref] fun hq => .box hq
  | @tuple τs i τ u P hget _ ih =>
      intro β₁ p₁ c₁ t₂ β₂ p₂ c₂ ht₁ h₂ ht₂
      cases h₂ with
      | tuple hget' h₂' =>
          rw [hget] at hget'
          cases hget'
          exact (ih ht₁ h₂' ht₂).imp id fun hf => hf.lift [.field i] fun hq => .tuple hget hq
  | @cons T n τs υs k υ u P hget _ ih =>
      intro β₁ p₁ c₁ t₂ β₂ p₂ c₂ ht₁ h₂ ht₂
      cases h₂ with
      | cons hget' h₂' =>
          rw [hget] at hget'
          cases hget'
          exact (ih ht₁ h₂' ht₂).imp id fun hf => hf.lift [.field k] fun hq => .cons hget hq
  | mutBorrow _ ih =>
      intro β₁ p₁ c₁ t₂ β₂ p₂ c₂ ht₁ h₂ ht₂
      cases h₂ with
      | mutBorrow h₂' =>
          exact (ih ht₁ h₂' ht₂).imp id fun hf => hf.lift [.deref] fun hq => .mutBorrow hq
  | mutLoan _ ih =>
      intro β₁ p₁ c₁ t₂ β₂ p₂ c₂ ht₁ h₂ ht₂
      cases h₂ with
      | nil =>
          rcases ht₂ with h | ⟨α₂, h⟩
          · cases h
          · cases h
      | mutLoan h₂' =>
          exact (ih ht₁ h₂' ht₂).imp id fun hf => hf.lift [] fun hq => .mutLoan hq
  | shrLoan _ ih =>
      intro β₁ p₁ c₁ t₂ β₂ p₂ c₂ ht₁ h₂ ht₂
      cases h₂ with
      | nil =>
          rcases ht₂ with h | ⟨α₂, h⟩
          · cases h
          · cases h
      | shrLoan h₂' =>
          exact (ih ht₁ h₂' ht₂).imp id fun hf => hf.lift [] fun hq => .shrLoan hq
  | resLoan _ ih =>
      intro β₁ p₁ c₁ t₂ β₂ p₂ c₂ ht₁ h₂ ht₂
      cases h₂ with
      | nil =>
          rcases ht₂ with h | ⟨α₂, h⟩
          · cases h
          · cases h
      | resLoan h₂' =>
          exact (ih ht₁ h₂' ht₂).imp id fun hf => hf.lift [] fun hq => .resLoan hq
  | resBorrow h₁' ih =>
      intro β₁ p₁ c₁ t₂ β₂ p₂ c₂ ht₁ h₂ ht₂
      cases h₂ with
      | nil =>
          rcases ht₂ with h | ⟨α₂, h⟩
          · cases h
          · simp only [BC.Ty.resBorrow.injEq] at h
            obtain ⟨-, rfl, rfl, rfl⟩ := h
            subst ht₁
            cases h₁' with
            | nil => exact .inl ⟨rfl, rfl, rfl⟩
      | resBorrow h₂' =>
          exact (ih ht₁ h₂' ht₂).imp id fun hf => hf.lift [] fun hq => .resBorrow hq
  | @consAdt T T_d n k αs τs F u P hd hex hF h₁' ih =>
      intro β₁ p₁ c₁ t₂ β₂ p₂ c₂ ht₁ h₂ ht₂
      generalize hX : BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs = X at h₂
      generalize hP : (BC.PathElem.field k :: P) = P' at h₂
      cases h₂ with
      | @consAdt T' T_d' n' k' αs' τs' F' u' P'' hd' hex' hF' h₂' =>
          simp only [BC.Ty.adt.injEq] at hX
          obtain ⟨rfl, hαs, rfl⟩ := hX
          rw [← hαs]
          simp only [List.cons.injEq, BC.PathElem.field.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          by_cases hFF : F = F'
          · subst hFF
            exact (ih ht₁ h₂' ht₂).imp id fun hf => hf.lift [.field k] fun hq =>
              .consAdt hd hex hF hq
          · exact .inr ⟨[], P, k, T, αs, αs', τs, T_d, T_d', n, n', F, F', rfl, .nil, hαs.symm,
              hd, hd', hex, hex', hF, hF', hFF⟩
      | _ => simp_all

/-- Proof-only (round m53A): **the R-NF tie is taken at the image the re-check's descent
    reaches**: every found outcome of the descent of `u`'s re-check along `M`'s path `R` (the data
    of `BC.SubtypeTF.ArlFoundTop` at `M`'s type: a transparent path of `⌊β mut τ_f⌋` to an
    `ArlHead` image `t`, `M`'s type below `t`, the index bound, and the rebuild of the re-check
    through `t`) whose image is a mutable borrow type has the tie's region and contents. The
    descent passes an ADT type through the value's own constructor (Subtype-Cons-Adt), so this
    fixes the constructor at which `Env.ActRNFShape`'s tie is read; without it the tie could be
    read through another constructor (`Env.ArlAdtFork_m52A`, `Env.arlPath_mbDet_m52A`). -/
def Env.RnfTieAgree_m53A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (β : Option Lifetime) (τ_f : BC.Ty) (γ : Option Lifetime)
    (v : Value) (R : PathElems) (α : Lifetime) (τ_p : BC.Ty) (w : Value) (b : Option Lifetime)
    (τ'_p τ'_c : BC.Ty) : Prop :=
  ∀ (t : BC.Ty) (Α'' : BC.LftSet),
    BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) (PathElems.toBCS R) t → t.ArlHead →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α''
      (.mutBorrow (BC.LftVar.ofOpt (some α)) τ_p w.toBC) t →
    BC.LftSet.ArlBound (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (.mutLoan (BC.LftVar.ofOpt β) τ_f) Α'' →
    (∀ w' σ', BC.Ty.ReplaceAt v.toBC (PathElems.toBCS R)
        (.mutBorrow (BC.LftVar.ofOpt (some α)) τ_p w.toBC) w' σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'' w' t →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (.mutLoan (BC.LftVar.ofOpt γ) σ') (.mutLoan (BC.LftVar.ofOpt β) τ_f)) →
    ∀ (b₁ : Option Lifetime) (p c : BC.Ty), t = .mutBorrow (BC.LftVar.ofOpt b₁) p c →
      b₁ = b ∧ p = τ'_p ∧ c = τ'_c

/-- Proof-only (round m52A): **a Subtype-Bot node judgement at a prefix in the descent of `u`'s
    re-check below a mutable borrow crossed on `R`** (the source's node `N` at the prefix `P₁` of
    `M`'s image path passes a `⊥ A`, with the rebuild of the re-check; a mutable borrow crossed on
    `R` at a path `R₁` whose image is not below `P₁`, i.e. strictly above the `⊥`). The WRAP of
    `M` (or of the topmost borrow crossed below the `⊥`) owes the fresh kill-steps of the borrows
    crossed above it, which the visible twins (`Env.exitLiveWalk_arlNonStruct_loanBotX`,
    `…_loanBotE`) take from visibility-based protection (`Env.arlWrapCross_fks`,
    `Env.arlWrapCrossE_fks`). -/
def Env.RnfBotCross_m52A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (Q : PathElems) (β : Option Lifetime) (τ_f : BC.Ty) (γ : Option Lifetime) (v : Value)
    (R : PathElems) : Prop :=
  ∃ (P₁ P₂ : BC.PathElems) (N A : BC.Ty) (Α' : BC.LftSet),
    PathElems.toBCS R = P₁ ++ P₂ ∧ BC.Ty.StructAt v.toBC P₁ N ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N (.bot A) ∧
    (∀ w σ', BC.Ty.ReplaceAt v.toBC P₁ N w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.bot A) →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (.mutLoan (BC.LftVar.ofOpt γ) σ') (.mutLoan (BC.LftVar.ofOpt β) τ_f)) ∧
    ∃ (R₁ S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β' : Option Lifetime)
      (σ_0 σ : BC.Ty) (u : Value), R = R₁ ++ S ∧ S ≠ [] ∧
      Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u) ∧ ¬ ∃ Q₁, PathElems.toBCS R₁ = P₁ ++ Q₁

/-- **The topmost mutable borrow crossed on `M`'s path** (round m52A; hoisted from
    `Env.exitLiveWalk_arlNonStruct_crossOther`): when `R` crosses a mutable borrow, the topmost
    one `E` at `R_E` (a strict prefix), with no mutable borrow crossed strictly above it. -/
theorem Env.arl_topmostCrossR_m52A {v : Value} {R : PathElems} (hR : v.StructAlong R)
    {m₀ : Value} (hrM : Read v R m₀)
    (hcross : ∃ (R₁ S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β' : Option Lifetime)
      (σ_0 σ : BC.Ty) (u : Value), R = R₁ ++ S ∧ S ≠ [] ∧
      Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) :
    ∃ (R_E S_E : PathElems) (ℓE : LoanId) (β₀E : Lifetime) (βE : Option Lifetime)
      (σ0E σE : BC.Ty) (uE : Value), R = R_E ++ S_E ∧
      Read v R_E (.mutBorrow ℓE β₀E βE σ0E σE uE) ∧
      ∀ Q₁' Q₂' (b : Option BC.LftVar) p c, PathElems.toBCS R_E = Q₁' ++ .deref :: Q₂' →
        BC.Ty.StructAt v.toBC Q₁' (.mutBorrow b p c) → False := by
  have hb : ∃ (Q₁ Q₂ : BC.PathElems) (b : Option BC.LftVar) (p c : BC.Ty),
      PathElems.toBCS R = Q₁ ++ .deref :: Q₂ ∧
      BC.Ty.StructAt v.toBC ([] ++ Q₁) (.mutBorrow b p c) := by
    obtain ⟨R₁, S₁, ℓ', β₀, β', σ_0, σ, u, hRS, hS, hcr⟩ := hcross
    have hsp := Value.StructAlong.split_fw (hRS ▸ hR) hcr
    obtain ⟨e₁, S', rfl⟩ : ∃ e₁ S', S₁ = e₁ :: S' := by
      cases S₁ with
      | nil => exact absurd rfl hS
      | cons e₁ S' => exact ⟨e₁, S', rfl⟩
    have he₁ : e₁ = .deref := by
      have h₂ := hsp.2
      cases e₁ with
      | deref => rfl
      | var | loan | cycle | bot | field _ | ifThenElse => simp [Value.StructAlong] at h₂
    subst he₁
    have hc := Read.structAt_toBC hcr hsp.1
    simp only [Value.toBC] at hc
    refine ⟨PathElems.toBCS R₁, PathElems.toBCS S', _, _, _, ?_, by simpa using hc⟩
    rw [hRS, PathElems.toBCS_append_ck]
    rfl
  obtain ⟨R_E, S_E, Q₁, ℓE, β₀E, βE, σ0E, σE, uE, hRE, hrE, hPE, hmin⟩ :=
    Env.arl_topmostCross hR hrM (P₁ := []) (List.nil_append _).symm hb
  refine ⟨R_E, S_E, ℓE, β₀E, βE, σ0E, σE, uE, hRE, hrE,
    fun Q₁' Q₂' b p c h hs => hmin Q₁' Q₂' b p c ?_ (by rwa [List.nil_append])⟩
  rw [hPE, List.nil_append] at h
  exact h

/-- **The descent of `u`'s re-check below an activated reserved loan inside a fold** (round
    m52A; ACT-OTHER's R-NF slice with a good image header, `rnfNorm` (i) / `rnfWrapOther` (i)):
    for `u = ARL(…, β, τ_f, FML(γ, v))` at a pinned path `Q`, the descent
    `Env.arl_mDescentRes` along `M`'s path `R`, at the folded spine. Its outcomes:
    * `M`'s image, which is the tie's `&b mut (τ'_p | τ'_c)` (`Env.RnfTieAgree_m53A`, round m53A):
      `Env.exitLiveWalk_rnfLayered` (ActNORM with `M`'s full
      form and no crossing, WRAP-DR with `M` forgettable and compatible);
    * Subtype-Bot at a prefix with no mutable borrow crossed on `R`:
      `Env.exitLiveWalk_arlNonStruct_loanBot` (WRAP of `M`);
    * Dead-Right at a prefix: `Env.exitLiveWalk_arlNonStruct_loanDRX` (WRAP-DR of the node, `M` or
      a crossed borrow; any crossings);
    * Subtype-Bot of the whole loan: `Env.exitLiveWalk_arlNonStruct_loanBotLoan` without crossing;
      with a crossing, the WRAP of the topmost crossed borrow `E`
      (`Env.exitLiveWalk_arlNonStruct_loanBotLoanE`), or (Subtype-MutableLoan-Dead-Left) a `⊥` at
      the empty prefix;
    * Dead-Right of the whole loan: `Env.exitLiveWalk_arlLoanLevelDR` without crossing,
      `Env.exitLiveWalk_arlNonStruct_loanDRLoanE` (the WRAP of `E`) with one.
    These lemmas read the path to `u` only through its folded spine (generalised from
    `root.VisibleAlong Q` in round m52A). Left (the second disjunct of the conclusion): a
    RightForget at a live region (`Env.RnfRFLive_m52A`), or a `⊥` at a prefix with a crossing
    (`Env.RnfBotCross_m52A`). (Round m53A: the former third gap, another image than the tie's,
    is excluded by `hagree`.) -/
theorem Env.exitLiveWalk_rnfDescent_m52A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hpQ : root.PinAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R)
    (hwg : Env.WdrOuterOK_m280A D Δ Γ Ω π v R) {b : Option Lifetime} {τ'_p τ'_c : BC.Ty} {Α' : BC.LftSet}
    (hagree : Env.RnfTieAgree_m53A D Δ Γ Ω root Q β τ_f γ v R α τ_p w b τ'_p τ'_c)
    (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.mutBorrow (some α) τ_p w.toBC)
      (.mutBorrow b τ'_p τ'_c))
    (hfree : ∀ η, some η ∈ Α' → η ∉ Ω.hidden.toFinset) (hb : BC.LftDead (Env.hctx Γ Ω) b)
    (hout : (HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p ∧
        ((∀ R₁ S, R = R₁ ++ S → S ≠ [] →
          ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) ∨
          ¬ Ω.OutsideCurFrame π)) ∨
      (BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false (.mutBorrow (some α) τ_p w.toBC) ∧
        BC.Compat D (.mutBorrow (some α) τ_p w.toBC) (.mutBorrow b τ'_p τ'_c))) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w ∨
      Env.RnfRFLive_m52A D Δ Γ Ω root Q β τ_f γ v R ∨
      Env.RnfBotCross_m52A D Δ Γ Ω root Q β τ_f γ v R := by
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  have hrMv : Read v R (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := by
    have hrr := hv.read
    rw [hπ] at hrr
    obtain ⟨m, hm, hmr⟩ := hrr.split
    obtain rfl := Read.det hm hrK
    obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
    simp only [Value.childAt, Option.some.injEq] at hc₁
    subst hc₁
    obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
    simp only [Value.childAt, Option.some.injEq] at hc₂
    subst hc₂
    exact hrM
  have hres := Env.arl_mDescentRes hv hπ hQs hrK hR
  simp only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] at hres
  rcases hres with
    ⟨t, Α'', hpath, hh, hsubu, hbnd, hrb⟩ |
      ⟨P₁', P₂', u₁, t, Α'', hP', hst, hpt, hj, -, hrb⟩ | ⟨t, Α'', hpt, hj, -, hrb⟩
  · -- `M`'s image: the tie's (`Env.RnfTieAgree_m53A`), `Env.exitLiveWalk_rnfLayered`
    obtain ⟨b₁, p', c', rfl, -⟩ := BC.SubtypeTF.mutBorrow_structHead_arlCases hsubu hh
    obtain ⟨rfl, rfl, rfl⟩ := hagree _ _ hpath hh hsubu hbnd
      hrb b₁ p' c' rfl
    exact .inl (Env.exitLiveWalk_rnfLayered hv hπ hpQ hrK hR hwg hsub hfree hb hpath
      (fun w' σ' hrep hw =>
        hrb w' σ' (by simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using hrep) hw)
      hout)
  · -- a node judgement at a prefix
    rcases hj with ⟨A, rfl, hNA⟩ | ⟨ρ, τ', rfl, hρ, hkill, hf⟩ | hdr
    · by_cases hcr : ∃ (R₁ S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β' : Option Lifetime)
          (σ_0 σ : BC.Ty) (u : Value), R = R₁ ++ S ∧ S ≠ [] ∧
          Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)
      · -- the topmost crossed borrow `E`: below the `⊥`, its WRAP; above it, the gap
        obtain ⟨R_E, S_E, ℓE, β₀E, βE, σ0E, σE, uE, hRE, hrE, hmin⟩ :=
          Env.arl_topmostCrossR_m52A hR hrMv hcr
        by_cases hbelow : ∃ Q₁, PathElems.toBCS R_E = P₁' ++ Q₁
        · obtain ⟨Q₁, hQ₁⟩ := hbelow
          exact .inl (Env.exitLiveWalk_arlNonStruct_loanBotETop_m52A hv hπ hQs hrK hR hRE hrE hmin
            hQ₁ hst hNA hrb)
        have hSE : S_E ≠ [] := by
          rintro rfl
          rw [List.append_nil] at hRE
          subst hRE
          exact hbelow ⟨P₂', hP'⟩
        exact .inr (.inr ⟨P₁', P₂', u₁, A, Α'', hP', hst, hNA, hrb,
          R_E, S_E, ℓE, β₀E, βE, σ0E, σE, uE, hRE, hSE, hrE, hbelow⟩)
      have hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
          ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u) :=
        fun R₁ S hR₁ hS ℓ' β₀ β' σ_0 σ u hr => hcr ⟨R₁, S, ℓ', β₀, β', σ_0, σ, u, hR₁, hS, hr⟩
      exact .inl (Env.exitLiveWalk_arlNonStruct_loanBot hv hπ hQs hrK hR hnc hP' hst hNA hrb)
    · exact .inr (.inl (.inl ⟨P₁', P₂', u₁, τ', ρ, Α'', hP', hst, hpt, hρ, hkill, hf, hrb⟩))
    · exact .inl (Env.exitLiveWalk_arlNonStruct_loanDRX hv hπ hQs hrK hR hwg hP' hst hpt hdr hrb)
  · -- a node judgement of the whole loan
    by_cases hcr : ∃ (R₁ S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β' : Option Lifetime)
        (σ_0 σ : BC.Ty) (u : Value), R = R₁ ++ S ∧ S ≠ [] ∧
        Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)
    · obtain ⟨R_E, S_E, ℓE, β₀E, βE, σ0E, σE, uE, hRE, hrE, hmin⟩ :=
        Env.arl_topmostCrossR_m52A hR hrMv hcr
      rcases hj with ⟨A, rfl, hNA⟩ | ⟨ρ, τ', rfl, hρ, hkill, hf⟩ | hdr
      · rcases BC.SubtypeTF.mutLoan_bot_inv_arlLoan hNA with ⟨hfL, hcL, hwA⟩ | ⟨hd, hσA⟩
        · exact .inl (Env.exitLiveWalk_arlNonStruct_loanBotLoanE hv hπ hQs hrK hR hRE hrE hmin
            hfL hcL hwA hrb)
        · refine .inl (Env.exitLiveWalk_arlNonStruct_loanBotETop_m52A hv hπ hQs hrK hR hRE hrE hmin
            (P₁ := []) (List.nil_append _).symm .nil hσA fun w' σ' hrep hw => ?_)
          generalize v.toBC = σ₀ at hrep
          cases hrep
          exact hrb _ (.mutLoanDeadLeft (by simp only [BC.LftVar.monadLift_eq_ofOpt]) rfl hd hw)
      · exact .inr (.inl (.inr ⟨τ', ρ, Α'', hpt, hρ, hkill, hf, hrb⟩))
      · exact .inl (Env.exitLiveWalk_arlNonStruct_loanDRLoanE hv hπ hQs hrK hR hRE hrE hmin hpt
          hdr hrb)
    have hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
        ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u) :=
      fun R₁ S hR₁ hS ℓ' β₀ β' σ_0 σ u hr => hcr ⟨R₁, S, ℓ', β₀, β', σ_0, σ, u, hR₁, hS, hr⟩
    rcases hj with ⟨A, rfl, hNA⟩ | ⟨ρ, τ', rfl, hρ, hkill, hf⟩ | hdr
    · exact .inl (Env.exitLiveWalk_arlNonStruct_loanBotLoan hv hπ hQs hrK hR hnc hNA hrb)
    · exact .inr (.inl (.inr ⟨τ', ρ, Α'', hpt, hρ, hkill, hf, hrb⟩))
    · exact .inl (Env.exitLiveWalk_arlLoanLevelDR hv hπ hQs hrK hR hnc hpt hdr hrb)


/-- Proof-only: **the fold-field WRAP shape above an activated node** (crate EO3,
    `reports/bc3-inv-exitlive-outer.md` §3.2, §5.2): the path `Q` to the activated node `u` enters
    a folded value `K` (at `Q_K`) at its field `k` and continues along a structural path
    `P₁ ++ R₂` to `u`; no mutable borrow is crossed strictly within `P₁`, and the declared field
    type of `k` has `⊥ A` at the image of `P₁`. -/
def Env.ActFoldWrapShape (D : BC.DeclCtx) (root : Value) (Q : PathElems) : Prop :=
  ∃ (Q_K : PathElems) (k : Nat) (P₁ R₂ : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (c : Value) (T_d : BC.TypeDecl)
    (A : BC.Ty),
    Q = Q_K ++ .field k :: (P₁ ++ R₂) ∧
    Read root Q_K (.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ) ∧ vs[k]? = some c ∧
    c.StructAlong (P₁ ++ R₂) ∧
    (∀ R₁ S, P₁ = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read c R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) ∧
    D.HasTypeDecl T T_d ∧
    ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
      BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P₁) (.bot A)

/-- Proof-only (round m33): **the R-NF shape of ACT-OTHER** — an activated reserved loan
    `u = ARL(a, τ_p₁, τ_c₁, β, τ_f, FML(γ, v))` at a path `Q` that is **not visible** (inside a
    fold; the visible case is branch (b)), with `M` at a structural path `R` of the given-back value
    `v`, tied in `Γ^Ω` (a hidden-free index) to a mutable-borrow image `&b mut (τ'_p | τ'_c)` of
    `u`'s future type whose region `b` is dead — `Env.exitLive_arlOther_TODO`'s data inside a fold
    (`reports/bc3-inv-exitlive-outer.md` §3.3). Round m53A: the tie is read at the image the
    re-check's descent reaches (`Env.RnfTieAgree_m53A`: the constructor the descent passes at an
    ADT type), not at an arbitrary transparent path to `M`'s position. -/
def Env.ActRNFShape (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (Q P' : PathElems) (u : Value) (α : Lifetime) (τ_p : BC.Ty) (w : Value) : Prop :=
  ∃ (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
    (γ : Option Lifetime) (v : Value) (R : PathElems) (b : Option Lifetime) (τ'_p τ'_c img : BC.Ty)
    (Α' : BC.LftSet),
    u = .activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v) ∧ P' = .loan :: R ∧
    v.StructAlong R ∧ ¬ root.VisibleAlong Q ∧
    BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) (PathElems.toBCS R) img ∧
    Env.ArlMBImg img b τ'_p τ'_c ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.mutBorrow (some α) τ_p w.toBC)
      (.mutBorrow b τ'_p τ'_c) ∧
    (∀ η, some η ∈ Α' → η ∉ Ω.hidden.toFinset) ∧ BC.LftDead (Env.hctx Γ Ω) b ∧
    Env.RnfTieAgree_m53A D Δ Γ Ω root Q β τ_f γ v R α τ_p w b τ'_p τ'_c

/-! ### Round m233A (rounds CUR-1 / C5 of `reports/bc3-wI-m230.md`): the current-frame (R) candidate.
Ported from the kernel-checked scratch `Tests/M230IQCur{A,B,C}Scratch.lean` / `M230IRowsScratch.lean`
(tree `bcsr-par/int`, investigator m230I). -/

/-- `Env.ActWrapCand_m147D` minus its last conjunct (K): the candidate test of the CURRENT
    frame. -/
def Env.ActWrapCandR_m230I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (c : Value) (τ_s : BC.Ty) (P : PathElems) (n : Value)
    (τ_b : BC.Ty) (c' : Value) : Prop :=
  c.LoanSpineAlong false P ∧ Read c P n ∧ Write c P (.bot (some n) τ_b) c' ∧
  Forgettable D Δ (Env.hctx Γ Ω)
    (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P) false n ∧
  CompatType D n τ_b ∧ BC.Ty.WellFormed D Δ.toBC τ_b ∧
  /- (R) -/
  BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s

/-- The (R) ∧ (K) candidate gives the (R) candidate. -/
theorem Env.ActWrapCand_m147D.toR_m230I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {root : Value} {Q : PathElems} {c : Value} {τ_s : BC.Ty} {P : PathElems}
    {n : Value} {τ_b : BC.Ty} {c' : Value}
    (h : Env.ActWrapCand_m147D D Δ Γ Ω root Q c τ_s P n τ_b c') :
    Env.ActWrapCandR_m230I D Δ Γ Ω root Q c τ_s P n τ_b c' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, -⟩ := h
  exact ⟨h1, h2, h3, h4, h5, h6, h7⟩

/-- **A current-frame (R) candidate is an activated WRAP** (the twin of
    `Env.ExitWrapStepAct.of_cand_m150D` with no (K)): the four outer clauses are vacuous (P37 is
    outer-only since round m233A, so m230I's `Env.ActWrapP37_m230I` is not asked); the crossing
    clause's current-frame half is (CF), `hcf`. -/
theorem Env.ExitWrapStepAct.of_candR_cur_m230I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat}
    {x : String} {root out : Value} {Q : PathElems} {u c c' : Value} {τ_s : BC.Ty}
    {P : PathElems} {n : Value} {τ_b : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q u) (hwK : Write root Q (u.actSet c') out) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c)
    (hcand : Env.ActWrapCandR_m230I D Δ Γ Ω root Q c τ_s P n τ_b c')
    (hcur : ¬ Ω.curFrame.bindings.length ≤ i)
    (hmb : ∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (v : Value),
      Read n R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v) ∧ PathElem.bot ∉ R ∧ n.NoVmlAlong R)
    (hcf : Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ .loan :: P⟩) :
    Env.ExitWrapStepAct D Δ Γ Ω (Ω.update i out) := by
  obtain ⟨hP, hrc, hwP, hforg, hcomp, hτb, hre⟩ := hcand
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK : u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hnwf := Value.WellFormed.read_at_spine hrc (Value.actStored_wellFormed hs hc hwfK)
    (Value.LoanSpineAlong.foldedSpine P hP)
  exact ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, hQ, hrK, hwK, hs, hc, hwfK, hP, hrc,
    hwP, hnwf, hforg, hcomp, hτb, hre, fun h => absurd h hcur, hmb, fun h => absurd h hcur,
    fun h => absurd h hcur,
    ⟨fun h => absurd h hcur, fun _ => .inr hcf⟩, rfl⟩

/-- **The fresh kill-steps of an activated WRAP whose crossed borrows owe nothing** (the twin of
    `Env.fksFresh_actWrapKept_m150D` with (K) replaced by the clauses at the crossed borrows,
    `hcross`): the borrows below the new `⊥` by the position transport. -/
theorem Env.fksFresh_actWrapCross_m230I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {x : String} {root out u c c' n : Value} {Q P : PathElems}
    {τ_s τ_b : BC.Ty}
    (hfks : ∀ (q : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), EnvRead Ω q (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Env.FksAt D Δ Γ Ω q α₀ α τ_p w)
    (hhid : (Ω.update i out).hidden = Ω.hidden) (hanc : (Ω.update i out).anchors = Ω.anchors)
    (hget : Ω.bindings[i]? = some (.named x, root)) (hrK : Read root Q u)
    (hwK : Write root Q (u.actSet c') out) (hs : u.actStored = some τ_s)
    (hc : u.childAt .loan = some c) (hrc : Read c P n) (hwP : Write c P (.bot (some n) τ_b) c')
    (hcross : ∀ (S' S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β' : Option Lifetime)
      (σ_0 σ : BC.Ty) (u₀ w : Value), P = S' ++ S → S ≠ [] →
      Read root (Q ++ .loan :: S') (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) →
      Env.FksAt D Δ Γ (Ω.update i out) ⟨i, Q ++ .loan :: S'⟩ β₀ β' σ w) :
    Env.FksFresh D Δ Γ Ω (Ω.update i out) := by
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hhid]) fun q => by rw [hanc]
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActWrapStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hctK : u.IsContentContainer := And.left (Value.actStored_contentContainer hs c')
  have hwE : EnvWrite Ω ⟨i, Q ++ .loan :: P⟩ (.bot (some n) τ_b) (Ω.update i out) :=
    .base hl hwAll rfl
  have hnvπ : ¬ Ω.VisiblePath ⟨i, Q ++ .loan :: P⟩ := fun ⟨x', v', hv', hvis'⟩ => by
    change Ω.bindings[i]? = _ at hv'
    rw [hget] at hv'
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
    have h' := ((Read.visibleAlong_append hrK _).mp hvis').2
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp h'
    rw [hctK.visibleChildAt_none] at hd
    cases hd
  intro q ℓ' β₀ β' σ_0 σ w hr hnk
  rcases EnvWrite.mutBorrow_notKept_cases hwE hl (Q := Q) (e₀ := .loan) (P := P) rfl hrK hctK hr
      hnk with ⟨S, rfl, hn⟩ | ⟨hqpos, ⟨u₀, hold⟩, S, S', hSne, hproj, hq'⟩
  · /- below the new `⊥` -/
    cases S with
    | nil => cases Read.det hn (.base rfl rfl)
    | cons e T =>
        obtain ⟨d, hd, -⟩ := Read.cons_iff.mp hn
        cases e with
        | bot =>
            exact Env.FksAt.insertBot_arlShapes (.base hl hrAll) hwE hK hhid hanc hnvπ hfks hr
        | var | loan | cycle | deref | field _ | ifThenElse => simp [Value.childAt] at hd
  · /- a crossed borrow -/
    obtain ⟨qp, qs⟩ := q
    simp only at hqpos hproj hq'
    subst hqpos hq'
    have hPS : P = S' ++ S := by
      simp only [List.append_assoc, List.cons_append] at hproj
      exact (List.cons.inj (List.append_cancel_left hproj)).2
    have hrq : Read root (Q ++ .loan :: S') (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) := by
      cases hold with
      | base hl' hr' =>
          rw [hl] at hl'
          cases hl'
          exact hr'
    exact hcross S' S ℓ' β₀ β' σ_0 σ u₀ w hPS hSne hrq

/-- **Q-CUR (b): (R) candidate ⇒ walk outcome, current frame** (the twin of
    `Env.exitLiveWalk_actCand_m150D` with no (K)): a current-frame violator `M` at the loan-spine
    path `P'` of the content `c` of the activated node `u` read at `Q`, and a node `n` at a prefix
    `P` of `P'` whose `⊥`-wrap passes the re-check (R) of `u`, forgettable, with P37 on the
    forget-free prefixes. The wrap is an `Env.ExitWrapStepAct` (outer clauses vacuous) and the
    walk's WRAP outcome with `Ω₁ = Ω`: the crossed borrows owe no kill-step
    (`Env.WalkViolator.crossed_fksAt_m230I`, Q-CUR (a)). -/
theorem Env.exitLiveWalk_actCandR_cur_m230I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems}
    {u c : Value} (hπ : π.projs = Q ++ .loan :: P') (hrK : Read root Q u)
    (hpQ : root.PinAlong Q) (hc : u.childAt .loan = some c) (hlsp : c.LoanSpineAlong false P')
    (hcur : ¬ Ω.OutsideCurFrame π)
    {P S' : PathElems} {τ_s : BC.Ty} {n : Value} {τ_b : BC.Ty} {c' : Value}
    (hPS : P' = P ++ S') (hs : u.actStored = some τ_s)
    (hcand : Env.ActWrapCandR_m230I D Δ Γ Ω root Q c τ_s P n τ_b c') :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
  have hcand₀ := hcand
  obtain ⟨-, hrc, hwP, -, -, -, -⟩ := hcand₀
  have hrM := hv.read
  rw [hπ, hPS] at hrM
  have hrcM : Read c (P ++ S') (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := by
    obtain ⟨y, hy, hyr⟩ := hrM.split
    cases Read.det hy hrK
    obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hyr
    rw [hc] at hc₁
    cases hc₁
    exact hcr
  obtain ⟨n₁, hn₁, hnM⟩ := hrcM.split
  cases Read.det hn₁ hrc
  rw [hPS] at hlsp
  have hnS : n.FoldedSpineAlong S' :=
    Value.LoanSpineAlong.foldedSpine S' (Value.LoanSpineAlong.read_suffix P hlsp hrc)
  have hcurlt : ¬ Ω.curFrame.bindings.length ≤ π.pos := hcur
  have hstep := Env.ExitWrapStepAct.of_candR_cur_m230I hwf hv.get
    (Value.PinAlong.foldedSpine Q hpQ) hrK hwK hs hc hcand hcurlt
    ⟨S', ℓ, α₀, some α, τ_p_0, τ_p, w, hnM, hnS.bot_not_mem', hnS.noVml⟩
    (hv.crossNonSubj_m230I hcur (S₁ := S') (by rw [hπ, hPS]; simp))
  obtain ⟨-, -, -, -, -, hhid, hanc, -⟩ := Env.ExitWrapStep.facts hv.inv.toCore hv.pre (.inl hstep)
  have hPr : Env.prot Γ (Ω.update π.pos out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [hanc]
  have hch : ∀ a, Env.chain Ω a = Env.chain (Ω.update π.pos out) a :=
    Env.chain_congr_perm (fun z => by rw [hhid]) fun q => by rw [hanc]
  obtain ⟨-, hwAll, -, -, -⟩ := Env.ActWrapStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hv.get]
  have hwE : EnvWrite Ω ⟨π.pos, Q ++ .loan :: P⟩ (.bot (some n) τ_b) (Ω.update π.pos out) :=
    .base hl hwAll rfl
  have hfr := Env.fksFresh_actWrapCross_m230I
    (fun _ _ _ _ _ _ _ hx => Env.FksAt.of_fks2_arlShapes hv.inv.frozenKillSteps2 hx) hhid hanc
    hv.get hrK hwK hs hc hrc hwP
    (fun S₁ S₂ ℓ' β₀ β' σ_0 σ u₀ w' hP hS₂ hrq => by
      have hπ' : π.projs = (Q ++ .loan :: S₁) ++ (S₂ ++ S') := by
        rw [hπ, hPS, hP]
        simp
      have hne : S₂ ++ S' ≠ [] := by
        intro h
        exact hS₂ (And.left (List.append_eq_nil_iff.mp h))
      refine hv.crossed_fksAt_m230I hπ' hne hrq hcur hhid hPr (fun ho => ?_) (fun hi => ?_) σ w'
      · unfold Env.OutsideCurFrame at ho ⊢
        rw [Env.curFrame_bindings_length_update] at ho
        exact ho
      · have hpk := Env.posKept_of_write hwE ⟨π.pos, Q ++ .loan :: S₁⟩ fun e' T hqe => by
          have h₁ := congrArg (fun p : Path => p.projs.length) hqe
          simp only [Path.append_projs, List.length_append, List.length_cons] at h₁
          have h₂ := congrArg List.length hP
          simp only [List.length_append] at h₂
          have h₃ := List.length_pos_of_ne_nil hS₂
          omega
        exact Env.InsideFoldedHidingChain.transport (fun η hη => hch β₀ ▸ hη) (And.left (And.right hpk)) hi)
  exact ⟨Ω, .refl, fun _ h => h,
    .inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, .inl hstep, hfr⟩))⟩


/-- Some prefix of the violator's path carries an (R) candidate (no (K), no side clause; round
    m233A: P37 dropped, it is outer-only): the current-frame twin of `Env.ActHasCandAt_m150D`. -/
def Env.ActHasCandRAt_m230I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (u c : Value) (P' : PathElems) : Prop :=
  ∃ (P S : PathElems) (τ_s : BC.Ty) (n : Value) (τ_b : BC.Ty) (c' : Value),
    P' = P ++ S ∧ u.actStored = some τ_s ∧
    Env.ActWrapCandR_m230I D Δ Γ Ω root Q c τ_s P n τ_b c'

/-- An (R) ∧ (K) candidate is an (R) candidate. -/
theorem Env.ActHasCandAt_m150D.toR_m230I {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {root : Value} {Q : PathElems} {u c : Value} {P' : PathElems}
    (h : Env.ActHasCandAt_m150D D Δ Γ Ω i root Q u c P') :
    Env.ActHasCandRAt_m230I D Δ Γ Ω root Q u c P' := by
  obtain ⟨P, S, τ_s, n, τ_b, c', hPS, hs, hcand, -, -⟩ := h
  exact ⟨P, S, τ_s, n, τ_b, c', hPS, hs, hcand.toR_m230I⟩

/-! ### Round m335A (R2 of `reports/bc3-wI-m330.md`): SYNC, then the (R) candidate, current frame -/

/-- Proof-only (round m335A): **SYNC applies at the activated node `u` read at `Q` and the
    post-SYNC state carries an (R) or a W-DR candidate**: the SYNC data (`Env.ActSyncData_m335A`:
    `u` in a fold field, reached by the field typing's Subtype-ReservedLoan congruence at the field
    image's future `F`), the rewritten root `out` (the node with its future re-chosen as `F`,
    content kept), and, on the violator's path `P'` in the content `c` at the post-SYNC state
    `Ω.update i out`, an (R) candidate (`Env.ActHasCandRAt_m230I`) or a W-DR candidate
    (`Env.ActHasWDRCandAt_m157A`), both re-checked against `mut_loan β F`. -/
def Env.ActSyncCand_m335A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (root : Value) (Q : PathElems) (u c : Value) (P' : PathElems) : Prop :=
  ∃ (F : BC.Ty) (out : Value), Env.ActSyncData_m335A D Δ Γ Ω root Q u F ∧
    Write root Q (u.arlSetFuture_m335A F) out ∧
    (Env.ActHasCandRAt_m230I D Δ Γ (Ω.update i out) out Q (u.arlSetFuture_m335A F) c P' ∨
      Env.ActHasWDRCandAt_m157A D Δ Γ (Ω.update i out) out Q (u.arlSetFuture_m335A F) c P')

/-- Proof-only (round m335A): **the facts of a current-frame walk violator that the SYNC outcome
    reads**, at a state `Ω` reached from the violator's state by a cascade prefix (so the
    kill-steps are the FKS-free part plus FKS v2, transported): `sim_inv`'s core and the pin
    premises, FKS v2, the binding and `M`'s read, the current frame, (CF) at every prefix of `M`'s
    path, and Q-CUR (a) (`Env.WalkViolator.crossed_fksAt_m230I`) at the borrows crossed on it. -/
structure Env.WalkVioCore_m335A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ α : Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value) : Prop where
  core : Env.SimInvariantCore D Δ Γ Ω
  pre : Env.EndPinPremises D Δ Γ Ω
  fks : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω
  hiddenWf : Env.HiddenWf Γ Ω
  get : Ω.bindings[π.pos]? = some (.named x, root)
  read : Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)
  cur : ¬ Ω.OutsideCurFrame π
  cf : ∀ (P₁ S₁ : PathElems), π.projs = P₁ ++ S₁ → Env.CrossNonSubj_m230I Γ Ω ⟨π.pos, P₁⟩
  cross : ∀ {Ω' : Env} {P₁ S : PathElems} {ℓ' : LoanId} {β₀ : Lifetime} {β' : Option Lifetime}
    {σ_0 σ : BC.Ty} {u₀ : Value}, π.projs = P₁ ++ S → S ≠ [] →
    Read root P₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) → Ω'.hidden = Ω.hidden →
    Env.prot Γ Ω' = Env.prot Γ Ω →
    (Ω'.OutsideCurFrame ⟨π.pos, P₁⟩ → Ω.OutsideCurFrame ⟨π.pos, P₁⟩) →
    (Ω.InsideFoldedHidingChain ⟨π.pos, P₁⟩ β₀ → Ω'.InsideFoldedHidingChain ⟨π.pos, P₁⟩ β₀) →
    ∀ (σ' : BC.Ty) (u : Value), Env.FksAt D Δ Γ Ω' ⟨π.pos, P₁⟩ β₀ β' σ' u

/-- A current-frame walk violator has the facts (`Env.WalkVioCore_m335A`) at its own state. -/
theorem Env.WalkViolator.toVioCore_m335A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S' : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S' Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w)
    (hcur : ¬ Ω.OutsideCurFrame π) :
    Env.WalkVioCore_m335A D Δ Γ Ω π x root ℓ α₀ α τ_p_0 τ_p w where
  core := hv.inv.toCore
  pre := hv.pre
  fks := hv.inv.frozenKillSteps2
  hiddenWf := hv.inv.hiddenWf
  get := hv.get
  read := hv.read
  cur := hcur
  cf := fun _ _ hπ => hv.crossNonSubj_m230I hcur hπ
  cross := fun hπ hS hcr hh hP hcf hifhc σ' u =>
    hv.crossed_fksAt_m230I hπ hS hcr hcur hh hP hcf hifhc σ' u

/-- **SYNC then the post-SYNC candidate ⇒ walk outcome, after a cascade prefix** (round m335A, R2;
    the core of `Env.exitLiveWalk_syncCand_m335A` and of the NRAISE outcome
    `Env.exitLiveWalk_nraiseSync_m335A`): at a state `Ω` reached from `Ω₀` by a cascade prefix with
    its fresh kill-steps and `Env.ArlDeadRegionProtOn` kept, a current-frame violator `M` (its facts
    `Env.WalkVioCore_m335A` at `Ω`) at the loan-spine path `P'` of the content `c` of the activated
    node `u` read at `Q`, where SYNC applies and the post-SYNC state carries an (R) or a W-DR
    candidate (`Env.ActSyncCand_m335A`). The outcome at `Ω₀`: the cascade prefix, then the one
    ActLOWER of SYNC (`Env.actLower_sync_m335A`), its fresh kill-steps at the borrows crossed above
    `u` vacuous in the current frame (Q-CUR (a)); then, for an (R) candidate, its activated WRAP at
    the post-SYNC state (`Env.ExitWrapStepAct.of_candR_cur_m230I`, walk disjunct 3), with (CF) and
    its own fresh kill-steps transported (the borrows crossed between `u` and the wrapped node are
    `Ω`'s: SYNC keeps the content); for a W-DR candidate, its gated W-DR
    (`Env.ExitWrapDRStepG.of_wdrCandCore_m335A`, walk disjunct 6). -/
theorem Env.exitLiveWalk_syncCandAt_m335A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω₀ Ω : Env} {π : Path} {x : String} {root₀ root : Value} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcas₀ : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω₀ Ω)
    (hfr₀ : Env.FksFresh D Δ Γ Ω₀ Ω)
    (hkeep₀ : ∀ S, Env.ArlDeadRegionProtOn S Γ Ω₀ → Env.ArlDeadRegionProtOn S Γ Ω)
    (hv : Env.WalkVioCore_m335A D Δ Γ Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems}
    {u c : Value} (hπ : π.projs = Q ++ .loan :: P') (hrK : Read root Q u)
    (hpQ : root.PinAlong Q) (hc : u.childAt .loan = some c) (hlsp : c.LoanSpineAlong false P')
    (hsy : Env.ActSyncCand_m335A D Δ Γ Ω π.pos root Q u c P') :
    Env.WalkOutcome D Δ Γ Ω₀ π x root₀ ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨F, out, hsd, hwQ, hcand⟩ := hsy
  have hcur := hv.cur
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.core.core.wellFormedAndLive
  have hlt : π.pos < Ω.curFrame.bindings.length := Nat.lt_of_not_le hcur
  obtain ⟨out', hwQ', hstep⟩ := Env.actLower_sync_m335A hwf hv.hiddenWf hv.get hlt
    (hv.cf _ _ hπ) hsd
  obtain rfl := Write.det hwQ hwQ'
  obtain ⟨Q₀, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, a, τ_p₁, τ_c₁, β, τ_f, c₀, T_d, hk', α', P'',
    C', β', hQ, -, hrK₀, -, -, rfl, -⟩ := hsd
  have hc₀ : c₀ = c := by simpa [Value.childAt] using hc
  subst hc₀
  simp only [Value.arlSetFuture_arl_m335A] at hwQ hcand
  -- the cascade step and its facts
  have hcs : Env.ExitCascadeStep D Δ Γ Ω (Ω.update π.pos out) :=
    ⟨π.pos, .inr (.inr (.inr (.inl hstep)))⟩
  obtain ⟨-, hcore₁, hpre₁, -, -, hhid₁, hanc₁, -, -⟩ := hcs.facts hv.core hv.pre
  have hpos₁ : Env.CascadePos Ω (Ω.update π.pos out) := hcs.pos hhid₁ hanc₁
  have hwf₁ : Env.WellFormedAndLive D Δ Γ (Ω.update π.pos out) := by
    simpa only [Env.consAnonList_nil] using hcore₁.core.wellFormedAndLive
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hv.get]
  have hget₁ : (Ω.update π.pos out).bindings[π.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π.pos out hv.get]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hv.get).1
  have hPr₁ : Env.prot Γ (Ω.update π.pos out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [hanc₁]
  have hK₁ : Env.hctx Γ (Ω.update π.pos out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hhid₁]) fun q => by rw [hanc₁]
  have hch₁ : ∀ a, Env.chain Ω a = Env.chain (Ω.update π.pos out) a :=
    Env.chain_congr_perm (fun z => by rw [hhid₁]) fun q => by rw [hanc₁]
  have hcur₁ : ¬ (Ω.update π.pos out).curFrame.bindings.length ≤ π.pos := by
    rw [Env.curFrame_bindings_length_update]
    exact hcur
  have hwE₁ : EnvWrite Ω ⟨π.pos, Q⟩ (.activatedResLoan a τ_p₁ τ_c₁ β F c₀)
      (Ω.update π.pos out) := .base hl hwQ rfl
  have hch : ∀ e, (Value.activatedResLoan a τ_p₁ τ_c₁ β F c₀).childAt e =
      (Value.activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀).childAt e := fun e => by
    cases e with
    | deref | loan | bot | var | cycle | field | ifThenElse => rfl
  have hnmb : ∀ ℓ' α₀' α' τ_p_0' τ_p' w',
      Value.activatedResLoan a τ_p₁ τ_c₁ β F c₀ ≠ .mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w' :=
    fun _ _ _ _ _ _ h => by cases h
  have hbelow : ∀ {R : PathElems} {y : Value}, R ≠ [] →
      (Read out (Q ++ R) y ↔ Read root (Q ++ R) y) :=
    fun hS => Write.read_below_iff_m335A hrK hwQ hch hS
  have hrK₁ : Read out Q (.activatedResLoan a τ_p₁ τ_c₁ β F c₀) := hwQ.readback
  have hpQ₁ : out.PinAlong Q := Write.pinAlong hwQ hpQ
  -- SYNC's fresh kill-steps: the borrows crossed above `u`, vacuous in the current frame
  have hfr₁ : Env.FksFresh D Δ Γ Ω (Ω.update π.pos out) := by
    rw [hQ] at hrK hwQ
    refine Env.fksFresh_sameChildren_m335A hv.get hrK₀ (by simp [Value.IsContentContainer]) hrK
      hwQ hch hnmb fun q ℓ' β₀ β' σ_0 σ u' S₁ S₂ hqp hS₁ hproj _ _ ⟨u₀, hr₀⟩ => ?_
    have hcr : Read root q.projs (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) := by
      cases hr₀ with
      | base hl' hr' =>
          rw [hqp, hl] at hl'
          cases hl'
          exact hr'
    have hπ' : π.projs = q.projs ++ (S₁ ++ .loan :: P') := by
      rw [hπ, hQ, hproj, List.append_assoc]
    have hne : S₁ ++ .loan :: P' ≠ [] := by simp
    have hq : q = ⟨π.pos, q.projs⟩ := by
      obtain ⟨qp, qs⟩ := q
      simp only at hqp
      rw [hqp]
    rw [hq]
    exact hv.cross hπ' hne hcr hhid₁ hPr₁
      (fun ho => by
        unfold Env.OutsideCurFrame at ho ⊢
        rw [Env.curFrame_bindings_length_update] at ho
        exact ho)
      (fun hi => Env.InsideFoldedHidingChain.transport (fun η hη => hch₁ β₀ ▸ hη)
        (hpos₁.hide _) hi) σ u'
  -- `Env.ArlDeadRegionProtOn`: SYNC writes at an invisible position
  have hnvisQ : ¬ root.VisibleAlong Q := by
    intro hvis
    rw [hQ] at hvis
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvis hrK₀)
    simp [Value.visibleChildAt] at hd
  have hkeep : ∀ S'', Env.ArlDeadRegionProtOn S'' Γ Ω →
      Env.ArlDeadRegionProtOn S'' Γ (Ω.update π.pos out) := fun _ hS =>
    hS.of_sameChildrenInvis_m335A (π := ⟨π.pos, Q⟩) hl hrK hpQ hnvisQ hwE₁ (fun e => (hch e).symm)
      (fun e => by
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ h => by cases h) hK₁ hhid₁ hPr₁
  have hrM := hv.read
  rw [hπ] at hrM
  have hrcM' : Read c₀ P' (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := by
    obtain ⟨y, hy, hyr⟩ := hrM.split
    cases Read.det hy hrK
    obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hyr
    rw [hc] at hc₁
    cases hc₁
    exact hcr
  rcases hcand with hcand | hcand
  swap
  · /- a W-DR candidate at the post-SYNC state: its gated W-DR -/
    obtain ⟨Pn, S', τ_s, n₀, d, c', hPS, hs, hcandW⟩ := hcand
    obtain ⟨out₂, hwK₂⟩ := read_write_exists hrK₁
      ((Value.activatedResLoan a τ_p₁ τ_c₁ β F c₀).actSet c')
    have hcandW₀ := hcandW
    obtain ⟨-, hrc, -⟩ := hcandW₀
    rw [hPS] at hrcM'
    obtain ⟨n₁, hn₁, hnM⟩ := hrcM'.split
    cases Read.det hn₁ hrc
    have hlsp' : c₀.LoanSpineAlong false (Pn ++ S') := hPS ▸ hlsp
    have hnS : n₀.FoldedSpineAlong S' :=
      Value.LoanSpineAlong.foldedSpine S' (Value.LoanSpineAlong.read_suffix Pn hlsp' hrc)
    have hg := Env.ExitWrapDRStepG.of_wdrCandCore_m335A hcore₁ hget₁
      (Value.PinAlong.foldedSpine Q hpQ₁) hrK₁ hwK₂ hs rfl hcandW
      ⟨S', ℓ, α₀, some α, τ_p_0, τ_p, w, hnM, hnS.bot_not_mem', hnS.noVml⟩
    exact ⟨_, hcas₀.tail hcs, fun S'' h => hkeep S'' (hkeep₀ S'' h),
      .inr (.inr (.inr (.inr (.inr ⟨Env.FksFresh.trans hpos₁ hfr₀ hfr₁, _, hg.1, .inl hg.2⟩))))⟩
  /- an (R) candidate at the post-SYNC state: its activated WRAP -/
  have hfks₁ : Env.FrozenKillStepsHeld2 D Δ Γ 0 (Ω.update π.pos out) :=
    Env.FrozenKillStepsHeld2.cascade hv.fks hpos₁ hfr₁
  obtain ⟨Pn, S', τ_s, n₀, τ_b, c', hPS, hs, hcandR⟩ := hcand
  obtain ⟨out₂, hwK₂⟩ := read_write_exists hrK₁
    ((Value.activatedResLoan a τ_p₁ τ_c₁ β F c₀).actSet c')
  have hcandR₀ := hcandR
  obtain ⟨-, hrc, hwP, -, -, -, -⟩ := hcandR₀
  rw [hPS] at hrcM'
  obtain ⟨n₁, hn₁, hnM⟩ := hrcM'.split
  cases Read.det hn₁ hrc
  have hlsp' : c₀.LoanSpineAlong false (Pn ++ S') := hPS ▸ hlsp
  have hnS : n₀.FoldedSpineAlong S' :=
    Value.LoanSpineAlong.foldedSpine S' (Value.LoanSpineAlong.read_suffix Pn hlsp' hrc)
  have hcf₁ : Env.CrossNonSubj_m230I Γ (Ω.update π.pos out) ⟨π.pos, Q ++ .loan :: Pn⟩ := by
    intro q S₀ ℓ' β₀ β' σ_0 σ u₀ hq hS₀ hr hβ₀ hβ₀p
    obtain ⟨u₀', hr₀⟩ := EnvWrite.mutBorrow_back_sameChildren_m335A hwE₁ hl hrK hch hnmb hr
    rw [hhid₁] at hβ₀
    rw [hPr₁] at hβ₀p
    have h := hv.cf (Q ++ .loan :: Pn) S' (by rw [hπ, hPS]; simp) q S₀ ℓ' β₀ β' σ_0 σ u₀' hq hS₀
      hr₀ hβ₀ hβ₀p
    exact Env.InsideFoldedHidingChain.transport (fun η hη => hch₁ β₀ ▸ hη) (hpos₁.hide q) h
  have hstep₂ := Env.ExitWrapStepAct.of_candR_cur_m230I hwf₁ hget₁
    (Value.PinAlong.foldedSpine Q hpQ₁) hrK₁ hwK₂ hs rfl hcandR hcur₁
    ⟨S', ℓ, α₀, some α, τ_p_0, τ_p, w, hnM, hnS.bot_not_mem', hnS.noVml⟩ hcf₁
  obtain ⟨-, -, -, -, -, hhid₂, hanc₂, -⟩ := Env.ExitWrapStep.facts hcore₁ hpre₁ (.inl hstep₂)
  have hPr₂ : Env.prot Γ ((Ω.update π.pos out).update π.pos out₂) = Env.prot Γ Ω :=
    (Env.prot_congr_perm rfl fun q => by rw [hanc₂]).trans hPr₁
  have hch₂ : ∀ a, Env.chain (Ω.update π.pos out) a =
      Env.chain ((Ω.update π.pos out).update π.pos out₂) a :=
    Env.chain_congr_perm (fun z => by rw [hhid₂]) fun q => by rw [hanc₂]
  obtain ⟨-, hwAll, -, -, -⟩ := Env.ActWrapStep.readWrite hrK₁ hwK₂ hs rfl hrc hwP
  have hl₁ : (Ω.update π.pos out).lookup π.pos = some out := by simp [Env.lookup, hget₁]
  have hwE₂ : EnvWrite (Ω.update π.pos out) ⟨π.pos, Q ++ .loan :: Pn⟩ (.bot (some n₀) τ_b)
      ((Ω.update π.pos out).update π.pos out₂) := .base hl₁ hwAll rfl
  have hfr₂ := Env.fksFresh_actWrapCross_m230I
    (fun _ _ _ _ _ _ _ hx => Env.FksAt.of_fks2_arlShapes hfks₁ hx) hhid₂ hanc₂
    hget₁ hrK₁ hwK₂ hs rfl hrc hwP
    (fun S₁ S₂ ℓ' β₀ β' σ_0 σ u₀ w' hP hS₂ hrq => by
      have hπ' : π.projs = (Q ++ .loan :: S₁) ++ (S₂ ++ S') := by
        rw [hπ, hPS, hP]
        simp
      have hne : S₂ ++ S' ≠ [] := by
        intro h
        exact hS₂ (And.left (List.append_eq_nil_iff.mp h))
      have hrq₀ : Read root (Q ++ .loan :: S₁) (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) :=
        (hbelow (R := .loan :: S₁) (by simp)).mp hrq
      refine hv.cross hπ' hne hrq₀ (hhid₂.trans hhid₁) hPr₂
        (fun ho => ?_) (fun hi => ?_) σ w'
      · unfold Env.OutsideCurFrame at ho ⊢
        rw [Env.curFrame_bindings_length_update, Env.curFrame_bindings_length_update] at ho
        exact ho
      · have hpk := Env.posKept_of_write hwE₂ ⟨π.pos, Q ++ .loan :: S₁⟩ fun e' T hqe => by
          have h₁ := congrArg (fun p : Path => p.projs.length) hqe
          simp only [Path.append_projs, List.length_append, List.length_cons] at h₁
          have h₂ := congrArg List.length hP
          simp only [List.length_append] at h₂
          have h₃ := List.length_pos_of_ne_nil hS₂
          omega
        exact Env.InsideFoldedHidingChain.transport (fun η hη => hch₂ β₀ ▸ hη)
          (And.left (And.right hpk))
          (Env.InsideFoldedHidingChain.transport (fun η hη => hch₁ β₀ ▸ hη) (hpos₁.hide _) hi))
  exact ⟨_, hcas₀.tail hcs, fun S'' h => hkeep S'' (hkeep₀ S'' h),
    .inr (.inr (.inl ⟨Env.FksFresh.trans hpos₁ hfr₀ hfr₁, _, .inl hstep₂, hfr₂⟩))⟩

/-- **SYNC then the post-SYNC candidate ⇒ walk outcome, current frame** (round m335A, R2):
    `Env.exitLiveWalk_syncCandAt_m335A` with the empty cascade prefix. -/
theorem Env.exitLiveWalk_syncCand_m335A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems}
    {u c : Value} (hπ : π.projs = Q ++ .loan :: P') (hrK : Read root Q u)
    (hpQ : root.PinAlong Q) (hc : u.childAt .loan = some c) (hlsp : c.LoanSpineAlong false P')
    (hcur : ¬ Ω.OutsideCurFrame π)
    (hsy : Env.ActSyncCand_m335A D Δ Γ Ω π.pos root Q u c P') :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w :=
  Env.exitLiveWalk_syncCandAt_m335A .refl (Env.FksFresh.refl D Δ Γ Ω) (fun _ h => h)
    (hv.toVioCore_m335A hcur) hπ hrK hpQ hc hlsp hsy

/-- Proof-only (round m335A, R2⁺ of `reports/bc3-wI-m334.md`): **NRAISE applies at a folded value
    `K₁` strictly above the activated node `u` read at `Q`, and SYNC with a candidate applies at the
    post-NRAISE state**: `K₁` at `Q₀ ++ field k :: P` with `Q` strictly below it, the NRAISE data
    (`Env.NRaiseData_m335A`), the rewritten root `out₁` (`K₁` with its type arguments re-chosen), and
    `Env.ActSyncCand_m335A` at `Ω.update i out₁` (SYNC re-checks against `K₁`'s raised field types:
    crate KW-AFC-N, gap k). -/
def Env.ActNRaiseSyncCand_m335A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (root : Value) (Q : PathElems) (u c : Value) (P' : PathElems) : Prop :=
  ∃ (Q₀ : PathElems) (k : Nat) (P Q₂ : PathElems) (K₁ : Value) (τs'₁ : List BC.Ty) (out₁ : Value),
    Q = (Q₀ ++ .field k :: P) ++ Q₂ ∧ Q₂ ≠ [] ∧
    Env.NRaiseData_m335A D Δ Γ Ω root Q₀ k P K₁ τs'₁ ∧
    Write root (Q₀ ++ .field k :: P) (K₁.adtSetTys_m335A τs'₁) out₁ ∧
    Env.ActSyncCand_m335A D Δ Γ (Ω.update i out₁) i out₁ Q u c P'

/-- **NRAISE, then SYNC and the post-SYNC candidate ⇒ walk outcome, current frame** (round m335A,
    R2⁺; crate KW-AFC-N of `reports/bc3-wI-m334.md` cp. 5): the NRAISE step
    (`Env.nestedRaise_m335A`, a cascade step) re-chooses the stale nested header strictly above `u`;
    the violator's facts are transported to the post-NRAISE state (the write keeps the children,
    the reads below it, the borrows above it, the positions, FKS v2 by its fresh kill-steps — the
    borrows crossed above `K₁`, vacuous by Q-CUR (a)); then `Env.exitLiveWalk_syncCandAt_m335A`. -/
theorem Env.exitLiveWalk_nraiseSync_m335A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems}
    {u c : Value} (hπ : π.projs = Q ++ .loan :: P') (hrK : Read root Q u)
    (hpQ : root.PinAlong Q) (hc : u.childAt .loan = some c) (hlsp : c.LoanSpineAlong false P')
    (hcur : ¬ Ω.OutsideCurFrame π)
    (hns : Env.ActNRaiseSyncCand_m335A D Δ Γ Ω π.pos root Q u c P') :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨Q₀, k, P, Q₂, K₁, τs'₁, out₁, hQ, hQ₂, hd, hw₁, hsy⟩ := hns
  have hvc := hv.toVioCore_m335A hcur
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hlt : π.pos < Ω.curFrame.bindings.length := Nat.lt_of_not_le hcur
  have hπN : π.projs = (Q₀ ++ .field k :: P) ++ (Q₂ ++ .loan :: P') := by
    rw [hπ, hQ, List.append_assoc]
  obtain ⟨out', hw', hstep⟩ := Env.nestedRaise_m335A hwf hv.inv.hiddenWf hv.get hlt
    (hvc.cf _ _ hπN) hd
  obtain rfl := Write.det hw₁ hw'
  obtain ⟨T, n, αs, θ₀, τs, vs, ηs, φ, hk, T₁, n₁, αs₁, θ₁, τs₁, vs₁, ηs₁, φ₁, T_d, T_d₁, hk',
    hlenτ, rfl, -, hrK₀, -, hrN, -⟩ := hd
  simp only [Value.adtSetTys_adt_m335A] at hw₁
  have hrKN : Read root (Q₀ ++ .field k :: P)
      (.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁) :=
    hrK₀.append (.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl hrN)
  -- the cascade step and its facts
  have hcs : Env.ExitCascadeStep D Δ Γ Ω (Ω.update π.pos out₁) :=
    ⟨π.pos, .inr (.inr (.inr (.inr (.inr (.inl hstep)))))⟩
  obtain ⟨-, hcore₁, hpre₁, -, -, hhid₁, hanc₁, -, -⟩ := hcs.facts hv.inv.toCore hv.pre
  have hpos₁ : Env.CascadePos Ω (Ω.update π.pos out₁) := hcs.pos hhid₁ hanc₁
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hv.get]
  have hget₁ : (Ω.update π.pos out₁).bindings[π.pos]? = some (.named x, out₁) := by
    rw [Env.bindings_update Ω π.pos out₁ hv.get]
    exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hv.get).1
  have hl₁ : (Ω.update π.pos out₁).lookup π.pos = some out₁ := by simp [Env.lookup, hget₁]
  have hPr₁ : Env.prot Γ (Ω.update π.pos out₁) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [hanc₁]
  have hK₁ : Env.hctx Γ (Ω.update π.pos out₁) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hhid₁]) fun q => by rw [hanc₁]
  have hch₁ : ∀ a, Env.chain Ω a = Env.chain (Ω.update π.pos out₁) a :=
    Env.chain_congr_perm (fun z => by rw [hhid₁]) fun q => by rw [hanc₁]
  have hout₁ : ∀ q : Path, (Ω.update π.pos out₁).OutsideCurFrame q → Ω.OutsideCurFrame q :=
    fun q ho => by
      unfold Env.OutsideCurFrame at ho ⊢
      rw [Env.curFrame_bindings_length_update] at ho
      exact ho
  have hwEN : EnvWrite Ω ⟨π.pos, Q₀ ++ .field k :: P⟩
      (.adt T₁ n₁ false (some (αs₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁) (Ω.update π.pos out₁) :=
    .base hl hw₁ rfl
  have hchN : ∀ e, (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁).childAt e =
      (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).childAt e :=
    fun e => Value.childAt_adt_headerTy_m335A e
  have hnmbN : ∀ ℓ' α₀' α' τ_p_0' τ_p' w',
      Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁ ≠
        .mutBorrow ℓ' α₀' α' τ_p_0' τ_p' w' :=
    fun _ _ _ _ _ _ h => by cases h
  have hback : ∀ {P₁ : PathElems} {ℓ' : LoanId} {β₀ : Lifetime} {β' : Option Lifetime}
      {σ_0 σ : BC.Ty} {u₀ : Value}, Read out₁ P₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) →
      ∃ u₀', Read root P₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u₀') := by
    intro P₁ ℓ' β₀ β' σ_0 σ u₀ hr
    obtain ⟨u₀', hr₀⟩ := EnvWrite.mutBorrow_back_sameChildren_m335A (q := ⟨π.pos, P₁⟩) hwEN hl
      hrKN hchN hnmbN (.base hl₁ hr)
    cases hr₀ with
    | base hl' hr' =>
        change Ω.lookup π.pos = _ at hl'
        rw [hl] at hl'
        cases hl'
        exact ⟨u₀', hr'⟩
  -- NRAISE's fresh kill-steps: the borrows crossed above `K₁`, vacuous in the current frame
  have hfr₁ : Env.FksFresh D Δ Γ Ω (Ω.update π.pos out₁) := by
    refine Env.fksFresh_sameChildren_m335A hv.get hrK₀ (by simp [Value.IsContentContainer]) hrKN
      hw₁ hchN hnmbN fun q ℓ' β₀ β' σ_0 σ u' S₁ S₂ hqp hS₁ hproj _ _ ⟨u₀, hr₀⟩ => ?_
    have hcr : Read root q.projs (.mutBorrow ℓ' β₀ β' σ_0 σ u₀) := by
      cases hr₀ with
      | base hl' hr' =>
          rw [hqp, hl] at hl'
          cases hl'
          exact hr'
    have hπ' : π.projs = q.projs ++ (S₁ ++ (Q₂ ++ .loan :: P')) := by
      rw [hπN, hproj, List.append_assoc]
    have hne : S₁ ++ (Q₂ ++ .loan :: P') ≠ [] := by simp
    have hq : q = ⟨π.pos, q.projs⟩ := by
      obtain ⟨qp, qs⟩ := q
      simp only at hqp
      rw [hqp]
    rw [hq]
    exact hvc.cross hπ' hne hcr hhid₁ hPr₁ (hout₁ _)
      (fun hi => Env.InsideFoldedHidingChain.transport (fun η hη => hch₁ β₀ ▸ hη)
        (hpos₁.hide _) hi) σ u'
  -- `Env.ArlDeadRegionProtOn`: NRAISE writes at an invisible position
  have hpQ' : root.PinAlong ((Q₀ ++ .field k :: P) ++ Q₂) := hQ ▸ hpQ
  have hpN : root.PinAlong (Q₀ ++ .field k :: P) := Value.PinAlong.prefix hpQ'
  have hnvisN : ¬ root.VisibleAlong (Q₀ ++ .field k :: P) := by
    intro hvis
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvis hrK₀)
    simp [Value.visibleChildAt] at hd
  have hkeep : ∀ S'', Env.ArlDeadRegionProtOn S'' Γ Ω →
      Env.ArlDeadRegionProtOn S'' Γ (Ω.update π.pos out₁) := fun _ hS =>
    hS.of_sameChildrenInvis_m335A (π := ⟨π.pos, Q₀ ++ .field k :: P⟩) hl hrKN hpN hnvisN hwEN
      (fun e => (hchN e).symm)
      (fun e => by
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun e => by
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
      (fun _ _ _ _ _ _ h => by cases h) hK₁ hhid₁ hPr₁
  -- the violator's facts at the post-NRAISE state
  have hbelow : ∀ {R : PathElems} {y : Value}, R ≠ [] →
      (Read out₁ ((Q₀ ++ .field k :: P) ++ R) y ↔ Read root ((Q₀ ++ .field k :: P) ++ R) y) :=
    fun hS => Write.read_below_iff_m335A hrKN hw₁ hchN hS
  have hvc₁ : Env.WalkVioCore_m335A D Δ Γ (Ω.update π.pos out₁) π x out₁ ℓ α₀ α τ_p_0 τ_p w :=
    { core := hcore₁
      pre := hpre₁
      fks := Env.FrozenKillStepsHeld2.cascade hv.inv.frozenKillSteps2 hpos₁ hfr₁
      hiddenWf := hcore₁.hiddenWf
      get := hget₁
      read := by
        rw [hπN]
        exact (hbelow (by simp)).mpr (hπN ▸ hv.read)
      cur := fun ho => hcur (hout₁ _ ho)
      cf := fun P₁ S₁ hP₁ q S₀ ℓ' β₀ β' σ_0 σ u₀ hq hS₀ hr hβ₀ hβ₀p => by
        obtain ⟨u₀', hr₀⟩ := EnvWrite.mutBorrow_back_sameChildren_m335A hwEN hl hrKN hchN hnmbN hr
        rw [hhid₁] at hβ₀
        rw [hPr₁] at hβ₀p
        exact Env.InsideFoldedHidingChain.transport (fun η hη => hch₁ β₀ ▸ hη) (hpos₁.hide q)
          (hvc.cf P₁ S₁ hP₁ q S₀ ℓ' β₀ β' σ_0 σ u₀' hq hS₀ hr₀ hβ₀ hβ₀p)
      cross := by
        intro Ω' P₁ S₀ ℓ' β₀ β' σ_0 σ u₀ hπ' hS hcr hh hP hcf hifhc σ' u'
        obtain ⟨u₀', hcr₀⟩ := hback hcr
        exact hvc.cross hπ' hS hcr₀ (hh.trans hhid₁) (hP.trans hPr₁)
          (fun ho => hout₁ _ (hcf ho))
          (fun hi => hifhc (Env.InsideFoldedHidingChain.transport (fun η hη => hch₁ β₀ ▸ hη)
            (hpos₁.hide _) hi)) σ' u' }
  have hrK₁ : Read out₁ Q u := by
    rw [hQ]
    exact (hbelow hQ₂).mpr (hQ ▸ hrK)
  have hpQ₁ : out₁.PinAlong Q := by
    have hpK : (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs₁ vs₁ ηs₁ none φ₁).PinAlong Q₂ :=
      hpQ'.append_left hrKN
    have hpK' : (Value.adt T₁ n₁ false (some (αs₁, θ₁)) τs'₁ vs₁ ηs₁ none φ₁).PinAlong Q₂ := by
      cases Q₂ with
      | nil => trivial
      | cons e T' =>
          obtain ⟨d, hd, hdp⟩ := Value.pinAlong_cons.mp hpK
          refine Value.pinAlong_cons.mpr ⟨d, ?_, hdp⟩
          rw [← hd]
          cases e with
          | deref | loan | bot | var | cycle | field | ifThenElse => rfl
    rw [hQ]
    exact Value.PinAlong.append_read hpK' (Write.pinAlong hw₁ hpN) hw₁.readback
  exact Env.exitLiveWalk_syncCandAt_m335A (.single hcs) hfr₁ hkeep hvc₁ hπ hrK₁ hpQ₁ hc hlsp hsy

/-! ### Round m339A (R8a of `reports/bc3-wI-m334.md`): ActDEMOTE at the walk

Class A0 of (R-c′) (crate KW-RC): an activated reserved node `u` on the violator's path whose content
holds, at the end of a holder chain, a live reservation that the node's re-check lets go with its
content kept. ActDEMOTE (`Env.ActDemoteStep_m334I`, a cascade step) de-reserves it; the live
reservations drop by one, which is the walk's fourth outcome. Nothing is crossed (the holder chain
has no mutable borrow), and the write is below `u`, at an invisible position. -/

/- `Env.ArlDeadRegionProtOn.of_fewerChildrenInvis_m339A` moved unchanged before
   `Env.exitLiveWalk_folded_descRes_m350B` (round m348A: also read by the fold-field P-DEMOTE). -/

/-- Proof-only (round m339A): **the ActDEMOTE candidate** at the activated reserved node `u` read at
    `Q` (content `c`) of the binding `i`: a holder chain `P` of `c` to a live reservation whose
    current `v_c` is forgettable and below its promise at `∅`, and whose de-reservation (content
    kept) re-checks against `u`'s stored type — the data of class A0 (m334I's
    `actDemote_core_m334I`: the node's re-check through the activation at an empty filter) — with,
    in an outer frame, P-DEMOTE's outer clauses (`Env.ActDemoteOuter_m339A`). -/
def Env.ActDemoteCand_m339A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (root : Value) (Q : PathElems) (u c : Value) : Prop :=
  ∃ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
    (v_c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
    (τs : List BC.Ty) (c' : Value) (τ_s : BC.Ty),
    u.actStored = some τ_s ∧ c.HoldChainTo_m334I P ∧
    Read c P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs) ∧
    Write c P (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) c' ∧
    Forgettable D Δ (Env.hctx Γ Ω) ∅ true v_c ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC τ_p ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC τ_s ∧
    Env.ActDemoteOuter_m339A D Δ Γ Ω i α₀ β₀ c P
      (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs)

/-- **The ActDEMOTE candidate is an ActDEMOTE step** (round m339A): the node's well-formedness and
    the reservation's at its index by the spine reads. -/
theorem Env.actDemote_of_cand_m339A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root u c c' : Value}
    {Q P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Ty}
    {v_c : Value} {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τ_f τ_s : BC.Ty}
    {τs : List BC.Ty} (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q) (hrK : Read root Q u) (hc : u.childAt .loan = some c)
    (hs : u.actStored = some τ_s)
    (hP : c.HoldChainTo_m334I P) (hrc : Read c P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs))
    (hwP : Write c P (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs) c')
    (hfl : Forgettable D Δ (Env.hctx Γ Ω) ∅ true v_c)
    (hsub : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC τ_p)
    (hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
      τ_s)
    (hout : Env.ActDemoteOuter_m339A D Δ Γ Ω i α₀ β₀ c P
      (.resLoan false ℓ α₀ none τ_p v_c true β₀ β τ_f τs)) :
    ∃ out, Write root Q (u.actSet c') out ∧
      Env.ActDemoteStep_m334I D Δ Γ i Ω (Ω.update i out) := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK : u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfc := Value.actStored_wellFormed hs hc hwfK
  have hPs : c.FoldedSpineAlong P :=
    Value.LoanSpineAlong.foldedSpine P (Value.HoldChainTo_m334I.loanSpine P hP)
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
  exact ⟨out, hwK, x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs,
    hget, hQ, hrK, hwK, hs, hc, hwfK, hP, hrc, hwP, Value.WellFormed.read_at_spine hrc hwfc hPs,
    hfl, hsub, hre, hout, rfl⟩

/-- **ActDEMOTE candidate ⇒ walk outcome** (round m339A, R8a; crate KW-RC of
    `reports/bc3-wI-m334.md`): the ActDEMOTE step is a one-step cascade; its fresh kill-steps are
    the borrows crossed between `u` and the reservation (none: a holder chain,
    `Value.HoldChainTo_m334I.noMbAbove`); it writes at an invisible position (below `u`), so it
    keeps `Env.ArlDeadRegionProtOn`; the live reservations drop by one (the fourth outcome). -/
theorem Env.exitLiveWalk_actDemote_m339A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q : PathElems}
    {u c : Value} (hrK : Read root Q u) (hpQ : root.PinAlong Q) (hc : u.childAt .loan = some c)
    (hcand : Env.ActDemoteCand_m339A D Δ Γ Ω π.pos root Q u c) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨P, ℓ', a₀, a, σ_p, v_c, vis, b₀, b, σ_f, σs, c', τ_s, hs, hP, hrc, hwP, hfl, hsub,
    hre, hout⟩ := hcand
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  obtain ⟨out, hwK, hstep⟩ := Env.actDemote_of_cand_m339A hwf hv.get
    (Value.PinAlong.foldedSpine Q hpQ) hrK hc hs hP hrc hwP hfl hsub hre hout
  have hcs : Env.ExitCascadeStep D Δ Γ Ω (Ω.update π.pos out) :=
    ⟨π.pos, .inr (.inr (.inr (.inr (.inr (.inr (.inl hstep))))))⟩
  obtain ⟨-, -, -, -, -, hhid₁, hanc₁, -, -⟩ := hcs.facts hv.inv.toCore hv.pre
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hv.get]
  have hPr₁ : Env.prot Γ (Ω.update π.pos out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [hanc₁]
  have hK₁ : Env.hctx Γ (Ω.update π.pos out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hhid₁]) fun q => by rw [hanc₁]
  have hwE : EnvWrite Ω ⟨π.pos, Q ++ .loan :: P⟩
      (.resLoan false ℓ' a₀ none σ_p v_c true b₀ b σ_f σs) (Ω.update π.pos out) :=
    .base hl hwAll rfl
  have hch : ∀ e, (Value.resLoan false ℓ' a₀ none σ_p v_c true b₀ b σ_f σs).childAt e =
      (Value.resLoan true ℓ' a₀ a σ_p v_c vis b₀ b σ_f σs).childAt e :=
    fun e => Value.childAt_dresKept_m339A e
  have hnmb : ∀ ℓ₁ α₁ a₁ τ₁ τ₂ w₁,
      Value.resLoan false ℓ' a₀ none σ_p v_c true b₀ b σ_f σs ≠ .mutBorrow ℓ₁ α₁ a₁ τ₁ τ₂ w₁ :=
    fun _ _ _ _ _ _ h => by cases h
  obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
  -- the fresh kill-steps: the borrows crossed between `u` and the reservation, none
  have hfr : Env.FksFresh D Δ Γ Ω (Ω.update π.pos out) := by
    refine Env.fksFresh_sameChildren_m335A hv.get hrK hctK hrAll hwAll hch hnmb
      fun q ℓ₁ β₀ β' σ_0 σ u' S₁ S₂ hqp hS₁ hproj hproj' _ ⟨u₀, hr₀⟩ => ?_
    exfalso
    have hcr : Read root (Q ++ .loan :: S₂) (.mutBorrow ℓ₁ β₀ β' σ_0 σ u₀) := by
      cases hr₀ with
      | base hl' hr' =>
          rw [hqp, hl] at hl'
          cases hl'
          rw [← hproj']
          exact hr'
    obtain ⟨m, hm, hmS⟩ := Read.split hcr
    obtain rfl := Read.det hm hrK
    obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hmS
    rw [hc] at hd
    cases hd
    have hPe : P = S₂ ++ S₁ := by
      rw [hproj'] at hproj
      simpa only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
        List.cons.injEq, true_and] using hproj
    exact hP.noMbAbove hPe hS₁ hdr ℓ₁ β₀ β' σ_0 σ u₀ rfl
  -- `Env.ArlDeadRegionProtOn`: the write is below `u`, at an invisible position
  have hpu : u.PinAlong (.loan :: P) := by
    refine ⟨c, ?_, Value.HoldChainTo_m334I.pinAlong P hP⟩
    cases u with
    | activatedResBorrow => simpa [Value.pinChildAt, Value.childAt] using hc
    | activatedResLoan => simpa [Value.pinChildAt, Value.childAt] using hc
    | _ => simp [Value.actStored] at hs
  have hpN : root.PinAlong (Q ++ .loan :: P) := Value.PinAlong.append_read hpu hpQ hrK
  have hnvisN : ¬ root.VisibleAlong (Q ++ .loan :: P) := by
    intro hvis
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvis hrK)
    rw [Value.actStored_visibleChildAt hs] at hd
    cases hd
  have hkeep : ∀ S'', Env.ArlDeadRegionProtOn S'' Γ Ω →
      Env.ArlDeadRegionProtOn S'' Γ (Ω.update π.pos out) := fun _ hS =>
    hS.of_fewerChildrenInvis_m339A (π := ⟨π.pos, Q ++ .loan :: P⟩) hl hrAll hpN hnvisN hwE
      (fun e => (hch e).symm)
      (fun e d hd => by
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt] at hd)
      (fun e d hd => by
        cases e with
        | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.pinChildAt] at hd)
      (fun _ _ _ _ _ _ h => by cases h) hK₁ hhid₁ hPr₁
  exact ⟨Ω.update π.pos out, .single hcs, hkeep,
    .inr (.inr (.inr (.inl ⟨hfr, hstep.rlTrueCount_lt⟩)))⟩


/-! ### Round m356B (R8a′–R8a⁗ of `reports/bc3-wI-m336.md`): ActDEMOTE-H at the walk

Class A+ of (R-c′) (crate KOA, `reports/bc3-wI-m336.md`): the live reservation at the end of a
holder chain of `u`'s content re-checks only by activation at a NON-empty filter, because its
current is a visible shared loan `SL(true, ℓ₂, γ, w)` whose lifetime is covered by a live member of
the reservation's filtered index. ActHIDE (`Env.ActHideStep_m356B`) hides the loan; then ActDEMOTE
(`Env.ActDemoteStep_m334I`, content kept) de-reserves the reservation, whose hidden current `w` is
forgettable and below its promise at `∅` (class A0's data at the hidden current). Two cascade
steps, nothing crossed (holder chains), the live reservations drop by one: the walk's fourth
outcome, in every frame. -/

/-- The re-check an activated node's well-formedness gives at its content. -/
theorem Value.actStored_hasType_m356B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {u c : Value} {τ : BC.Ty} (h : u.actStored = some τ)
    (hc : u.childAt .loan = some c) (hwf : u.WellFormed D Δ Γ Α ad) : HasType D Δ Γ Α c τ := by
  cases u with
  | activatedResBorrow =>
      simp only [Value.childAt, Option.some.injEq] at hc
      simp only [Value.actStored, Option.some.injEq] at h
      subst hc h
      exact hwf.2.2
  | activatedResLoan =>
      simp only [Value.childAt, Option.some.injEq] at hc
      simp only [Value.actStored, Option.some.injEq] at h
      subst hc h
      exact hwf.2.2.2
  | _ => simp [Value.actStored] at h

/-- A split of `P ++ [e]` with a non-empty right part: the left part is `P` or a strict prefix
    of `P`. -/
theorem pathSplit_snoc_m356B {P S₁ S₂ : PathElems} {e : PathElem} (h : P ++ [e] = S₁ ++ S₂)
    (hS : S₂ ≠ []) : S₁ = P ∨ ∃ T, T ≠ [] ∧ P = S₁ ++ T := by
  rcases List.append_eq_append_iff.mp h with ⟨a', hS₁, he⟩ | ⟨c', hP, -⟩
  · left
    cases a' with
    | nil => simpa using hS₁
    | cons y a' =>
        exfalso
        simp only [List.cons_append, List.cons.injEq] at he
        exact hS (List.append_eq_nil_iff.mp he.2.symm).2
  · cases c' with
    | nil =>
        left
        simpa using hP.symm
    | cons y c' => exact .inr ⟨y :: c', List.cons_ne_nil _ _, hP⟩

/-- A holder chain followed by one more step is a loan spine when the step is. -/
theorem Value.HoldChainTo_m334I.loanSpine_snoc_m356B : ∀ (P : PathElems) {c x : Value}
    {e : PathElem}, c.HoldChainTo_m334I P → Read c P x → x.LoanSpineAlong false [e] →
      c.LoanSpineAlong false (P ++ [e])
  | [], _, _, _, _, hr, hx => by
      obtain rfl := Read.det hr (.base rfl rfl)
      exact hx
  | _ :: P, _, _, e, ⟨_, hm, h⟩, hr, hx => by
      obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hr
      rw [(Value.holdChildAt_m339A.facts hm).1] at hd
      cases hd
      exact (Value.holdChildAt_m339A.facts hm).2.2.2.1 (P ++ [e])
        (Value.HoldChainTo_m334I.loanSpine_snoc_m356B P h hdr hx)

/-- A holder chain followed by a step out of a node that is no mutable borrow crosses no mutable
    borrow. -/
theorem Value.HoldChainTo_m334I.noMbAboveSnoc_m356B {c x : Value} {P : PathElems} {e : PathElem}
    (h : c.HoldChainTo_m334I P) (hr : Read c P x)
    (hx : ∀ ℓ α₀ α τ_p_0 τ_p w, x ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    c.NoMbAbove_m356B (P ++ [e]) := by
  intro S₁ S₂ y hS hne hy
  rcases pathSplit_snoc_m356B hS hne with rfl | ⟨T, hT, hP⟩
  · obtain rfl := Read.det hy hr
    exact hx
  · exact fun ℓ α₀ α τ_p_0 τ_p w => h.noMbAbove hP hT hy ℓ α₀ α τ_p_0 τ_p w

/-- The hard initial lifetimes on a holder chain followed by one more step to a node without
    one: only those of the chain's end. -/
theorem Value.HoldChainTo_m334I.hardInitSnoc_m356B {c x z : Value} {P : PathElems} {e : PathElem}
    {G : Lifetime → Prop} (h : c.HoldChainTo_m334I P) (hr : Read c P x) (hz : Read x [e] z)
    (hx : ∀ a ∈ x.hardInitLfts, G a) (hzh : z.hardInitLfts = ∅) :
    ∀ (S₁ S₂ : PathElems) (y : Value), P ++ [e] = S₁ ++ S₂ → Read c S₁ y →
      ∀ a ∈ y.hardInitLfts, G a := by
  intro S₁ S₂ y hS hy a ha
  by_cases hne : S₂ = []
  · subst hne
    simp only [List.append_nil] at hS
    subst hS
    obtain rfl := Read.det hy (hr.append hz)
    rw [hzh] at ha
    exact absurd ha (Finset.notMem_empty a)
  · rcases pathSplit_snoc_m356B hS hne with rfl | ⟨T, hT, hP⟩
    · obtain rfl := Read.det hy hr
      exact hx a ha
    · subst hP
      obtain ⟨e', T', rfl⟩ := List.exists_cons_of_ne_nil hT
      obtain ⟨m, hm, -⟩ := Value.HoldChainTo_m334I.read_suffix S₁ h hy
      rw [(Value.holdChildAt_m339A.facts hm).2.2.2.2.1] at ha
      exact absurd ha (Finset.notMem_empty a)

/-- **An ActDEMOTE candidate gives one cascade step with its walk facts** (round m356B: the body of
    `Env.exitLiveWalk_actDemote_m339A`, at any state of the cascade): the step, its fresh
    kill-steps (none crossed), `Env.ArlDeadRegionProtOn` kept, the live reservations dropping. -/
theorem Env.actDemote_walkFacts_m356B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root u c : Value}
    {Q : PathElems} (hget : Ω.bindings[i]? = some (.named x, root)) (hrK : Read root Q u)
    (hpQ : root.PinAlong Q) (hc : u.childAt .loan = some c)
    (hcand : Env.ActDemoteCand_m339A D Δ Γ Ω i root Q u c) :
    ∃ out, Env.ExitCascadeStep D Δ Γ Ω (Ω.update i out) ∧
      Env.FksFresh D Δ Γ Ω (Ω.update i out) ∧
      (∀ S, Env.ArlDeadRegionProtOn S Γ Ω → Env.ArlDeadRegionProtOn S Γ (Ω.update i out)) ∧
      (Ω.update i out).rlTrueCount < Ω.rlTrueCount := by
  obtain ⟨P, ℓ', a₀, a, σ_p, v_c, vis, b₀, b, σ_f, σs, c', τ_s, hs, hP, hrc, hwP, hfl, hsub,
    hre, hout⟩ := hcand
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  obtain ⟨out, hwK, hstep⟩ := Env.actDemote_of_cand_m339A hwf hget
    (Value.PinAlong.foldedSpine Q hpQ) hrK hc hs hP hrc hwP hfl hsub hre hout
  have hcs : Env.ExitCascadeStep D Δ Γ Ω (Ω.update i out) :=
    ⟨i, .inr (.inr (.inr (.inr (.inr (.inr (.inl hstep))))))⟩
  have hhid₁ : (Ω.update i out).hidden = Ω.hidden := (hstep.simInvariantCore hinv).2.2.2.1
  have hanc₁ : (Ω.update i out).anchors = Ω.anchors := (hstep.simInvariantCore hinv).2.2.2.2
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hPr₁ : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [hanc₁]
  have hK₁ : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hhid₁]) fun q => by rw [hanc₁]
  have hwE : EnvWrite Ω ⟨i, Q ++ .loan :: P⟩
      (.resLoan false ℓ' a₀ none σ_p v_c true b₀ b σ_f σs) (Ω.update i out) :=
    .base hl hwAll rfl
  have hch : ∀ e, (Value.resLoan false ℓ' a₀ none σ_p v_c true b₀ b σ_f σs).childAt e =
      (Value.resLoan true ℓ' a₀ a σ_p v_c vis b₀ b σ_f σs).childAt e :=
    fun e => Value.childAt_dresKept_m339A e
  have hnmb : ∀ ℓ₁ α₁ a₁ τ₁ τ₂ w₁,
      Value.resLoan false ℓ' a₀ none σ_p v_c true b₀ b σ_f σs ≠ .mutBorrow ℓ₁ α₁ a₁ τ₁ τ₂ w₁ :=
    fun _ _ _ _ _ _ h => by cases h
  obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c'
  have hfr : Env.FksFresh D Δ Γ Ω (Ω.update i out) := by
    refine Env.fksFresh_sameChildren_m335A hget hrK hctK hrAll hwAll hch hnmb
      fun q ℓ₁ β₀ β' σ_0 σ u' S₁ S₂ hqp hS₁ hproj hproj' _ ⟨u₀, hr₀⟩ => ?_
    exfalso
    have hcr : Read root (Q ++ .loan :: S₂) (.mutBorrow ℓ₁ β₀ β' σ_0 σ u₀) := by
      cases hr₀ with
      | base hl' hr' =>
          rw [hqp, hl] at hl'
          cases hl'
          rw [← hproj']
          exact hr'
    obtain ⟨m, hm, hmS⟩ := Read.split hcr
    obtain rfl := Read.det hm hrK
    obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hmS
    rw [hc] at hd
    cases hd
    have hPe : P = S₂ ++ S₁ := by
      rw [hproj'] at hproj
      simpa only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
        List.cons.injEq, true_and] using hproj
    exact hP.noMbAbove hPe hS₁ hdr ℓ₁ β₀ β' σ_0 σ u₀ rfl
  have hpu : u.PinAlong (.loan :: P) := by
    refine ⟨c, ?_, Value.HoldChainTo_m334I.pinAlong P hP⟩
    cases u with
    | activatedResBorrow => simpa [Value.pinChildAt, Value.childAt] using hc
    | activatedResLoan => simpa [Value.pinChildAt, Value.childAt] using hc
    | _ => simp [Value.actStored] at hs
  have hpN : root.PinAlong (Q ++ .loan :: P) := Value.PinAlong.append_read hpu hpQ hrK
  have hnvisN : ¬ root.VisibleAlong (Q ++ .loan :: P) := by
    intro hvis
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvis hrK)
    rw [Value.actStored_visibleChildAt hs] at hd
    cases hd
  refine ⟨out, hcs, hfr, fun _ hS => ?_, hstep.rlTrueCount_lt⟩
  exact hS.of_fewerChildrenInvis_m339A (π := ⟨i, Q ++ .loan :: P⟩) hl hrAll hpN hnvisN hwE
    (fun e => (hch e).symm)
    (fun e d hd => by
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.visibleChildAt] at hd)
    (fun e d hd => by
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => simp [Value.pinChildAt] at hd)
    (fun _ _ _ _ _ _ h => by cases h) hK₁ hhid₁ hPr₁

/-- **An ActHIDE step gives its walk facts** (round m356B): its fresh kill-steps (none crossed,
    the step's `Value.NoMbAbove_m356B`), `Env.ArlDeadRegionProtOn` kept (a write below `u`, at an
    invisible position, of a node with the children, visible and pin children of the old one). -/
theorem Env.actHide_walkFacts_m356B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) {i : Nat} {x : String} {root u c c₁ out : Value}
    {Q S : PathElems} {ℓ : LoanId} {γ : Option Lifetime} {w : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hrK : Read root Q u)
    (hpQ : root.PinAlong Q) (hc : u.childAt .loan = some c) {τ_s : BC.Ty}
    (hs : u.actStored = some τ_s) (hpS : c.PinAlong S) (hnmbS : c.NoMbAbove_m356B S)
    (hrc : Read c S (.shrLoan true ℓ γ w)) (hwP : Write c S (.shrLoan false ℓ γ w) c₁)
    (hwK : Write root Q (u.actSet c₁) out) (hstep : Env.ActHideStep_m356B D Δ Γ i Ω (Ω.update i out)) :
    Env.FksFresh D Δ Γ Ω (Ω.update i out) ∧
      (∀ S', Env.ArlDeadRegionProtOn S' Γ Ω → Env.ArlDeadRegionProtOn S' Γ (Ω.update i out)) := by
  have hhid₁ : (Ω.update i out).hidden = Ω.hidden := (hstep.simInvariantCore hinv).2.2.2.1
  have hanc₁ : (Ω.update i out).anchors = Ω.anchors := (hstep.simInvariantCore hinv).2.2.2.2
  obtain ⟨hrAll, hwAll, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hPr₁ : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω :=
    Env.prot_congr_perm rfl fun q => by rw [hanc₁]
  have hK₁ : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω :=
    Env.hctx_congr (fun z => by rw [hhid₁]) fun q => by rw [hanc₁]
  have hwE : EnvWrite Ω ⟨i, Q ++ .loan :: S⟩ (.shrLoan false ℓ γ w) (Ω.update i out) :=
    .base hl hwAll rfl
  have hch : ∀ e, (Value.shrLoan false ℓ γ w).childAt e = (Value.shrLoan true ℓ γ w).childAt e :=
    fun e => Value.childAt_shrHide_m356B e
  have hnmb : ∀ ℓ₁ α₁ a₁ τ₁ τ₂ w₁, Value.shrLoan false ℓ γ w ≠ .mutBorrow ℓ₁ α₁ a₁ τ₁ τ₂ w₁ :=
    fun _ _ _ _ _ _ h => by cases h
  obtain ⟨hctK, -⟩ := Value.actStored_contentContainer hs c₁
  have hfr : Env.FksFresh D Δ Γ Ω (Ω.update i out) := by
    refine Env.fksFresh_sameChildren_m335A hget hrK hctK hrAll hwAll hch hnmb
      fun q ℓ₁ β₀ β' σ_0 σ u' S₁ S₂ hqp hS₁ hproj hproj' _ ⟨u₀, hr₀⟩ => ?_
    exfalso
    have hcr : Read root (Q ++ .loan :: S₂) (.mutBorrow ℓ₁ β₀ β' σ_0 σ u₀) := by
      cases hr₀ with
      | base hl' hr' =>
          rw [hqp, hl] at hl'
          cases hl'
          rw [← hproj']
          exact hr'
    obtain ⟨m, hm, hmS⟩ := Read.split hcr
    obtain rfl := Read.det hm hrK
    obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hmS
    rw [hc] at hd
    cases hd
    have hPe : S = S₂ ++ S₁ := by
      rw [hproj'] at hproj
      simpa only [List.append_assoc, List.cons_append, List.append_cancel_left_eq,
        List.cons.injEq, true_and] using hproj
    exact hnmbS S₂ S₁ _ hPe hS₁ hdr ℓ₁ β₀ β' σ_0 σ u₀ rfl
  have hpu : u.PinAlong (.loan :: S) := by
    refine ⟨c, ?_, hpS⟩
    cases u with
    | activatedResBorrow => simpa [Value.pinChildAt, Value.childAt] using hc
    | activatedResLoan => simpa [Value.pinChildAt, Value.childAt] using hc
    | _ => simp [Value.actStored] at hs
  have hpN : root.PinAlong (Q ++ .loan :: S) := Value.PinAlong.append_read hpu hpQ hrK
  have hnvisN : ¬ root.VisibleAlong (Q ++ .loan :: S) := by
    intro hvis
    obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp (Value.visibleAlong_append_read hvis hrK)
    rw [Value.actStored_visibleChildAt hs] at hd
    cases hd
  refine ⟨hfr, fun _ hS' => ?_⟩
  exact hS'.of_fewerChildrenInvis_m339A (π := ⟨i, Q ++ .loan :: S⟩) hl hrAll hpN hnvisN hwE
    (fun e => (hch e).symm)
    (fun e d hd => by
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => exact hd)
    (fun e d hd => by
      cases e with
      | deref | loan | bot | var | cycle | field | ifThenElse => exact hd)
    (fun _ _ _ _ _ _ h => by cases h) hK₁ hhid₁ hPr₁

/-- Proof-only (round m356B): **the ActDEMOTE-H candidate** at the activated reserved node `u`
    read at `Q` (content `c`) of the binding `i`: a sequence of ActHIDE data from `c` to some `c₁`
    (`Value.HideSeq_m356B` — each step a visible shared loan covered by a LIVE member of its index,
    the activation's subsumptions of class A+, `reports/bc3-wI-m336.md` cp. 1; in an outer frame
    the hard initial lifetimes on its path frozen or hidden) after which the ActDEMOTE candidate
    holds (`Env.ActDemoteCand_m339A` at `c₁`: a holder chain to a live reservation whose — now
    hidden — current is forgettable and below its promise at `∅`, the de-reservation re-checking;
    P-DEMOTE's outer clauses). The empty sequence is ActDEMOTE's class A0. -/
def Env.ActDemoteHCand_m356B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (i : Nat)
    (root : Value) (Q : PathElems) (u c : Value) : Prop :=
  ∃ c₁, Value.HideSeq_m356B (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (fun a => Ω.curFrame.bindings.length ≤ i → a ∈ Γ.frozen ∨ a ∈ Ω.hidden) c c₁ ∧
    Env.ActDemoteCand_m339A D Δ Γ Ω i root Q u c₁

/-- **UNFILTER at the top of the current** (round m356B, R8a‴'s first layer; crate KOA's class): a
    holder chain to a live reservation whose current is a visible shared loan covered by a LIVE
    member of the reservation's filtered index, whose content is class A0 data at `∅` (forgettable
    once hidden, its view below the promise), and whose de-reservation with the loan hidden
    re-checks, is an ActDEMOTE-H candidate: one ActHIDE datum at `P ++ [loan]` (the hard initial
    lifetimes on the path are the reservation's: P-DEMOTE's outer clause covers them). -/
theorem Env.actDemoteHCand_of_top_m356B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {root u c c₁ c' : Value} {Q P : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p : BC.Ty} {ℓ₂ : LoanId} {γ : Option Lifetime} {w : Value}
    {vis : Bool} {β₀ : Lifetime} {β : Option Lifetime} {τ_f τ_s : BC.Ty} {τs : List BC.Ty}
    (hs : u.actStored = some τ_s) (hP : c.HoldChainTo_m334I P)
    (hrc : Read c P (.resLoan true ℓ α₀ α τ_p (.shrLoan true ℓ₂ γ w) vis β₀ β τ_f τs))
    (hwc : Write c P (.resLoan true ℓ α₀ α τ_p (.shrLoan false ℓ₂ γ w) vis β₀ β τ_f τs) c₁)
    (hP₁ : c₁.HoldChainTo_m334I P)
    (hwP : Write c₁ P (.resLoan false ℓ α₀ none τ_p (.shrLoan false ℓ₂ γ w) true β₀ β τ_f τs) c')
    (hcov : ∃ γ' ∈ BC.LftSet.filterLe (Env.hctx Γ Ω) (some α₀)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c P),
      BC.LftLe (Env.hctx Γ Ω) γ γ' ∧ ¬ BC.LftDead (Env.hctx Γ Ω) γ')
    (hfl : Forgettable D Δ (Env.hctx Γ Ω) ∅ true (.shrLoan false ℓ₂ γ w))
    (hsub : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p)
    (hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c'.toBC
      τ_s)
    (hout : Env.ActDemoteOuter_m339A D Δ Γ Ω i α₀ β₀ c₁ P
      (.resLoan false ℓ α₀ none τ_p (.shrLoan false ℓ₂ γ w) true β₀ β τ_f τs)) :
    Env.ActDemoteHCand_m356B D Δ Γ Ω i root Q u c := by
  have hrl : Read (Value.resLoan true ℓ α₀ α τ_p (.shrLoan true ℓ₂ γ w) vis β₀ β τ_f τs) [.loan]
      (.shrLoan true ℓ₂ γ w) := Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩
  have hpl : (Value.resLoan true ℓ α₀ α τ_p (.shrLoan true ℓ₂ γ w) vis β₀ β τ_f τs).PinAlong
      [.loan] := Value.pinAlong_cons.mpr ⟨_, rfl, by simp [Value.PinAlong]⟩
  refine ⟨c₁, .step (S := P ++ [.loan]) (.refl c)
    (Value.HoldChainTo_m334I.loanSpine_snoc_m356B (e := .loan) P hP hrc trivial)
    (Value.PinAlong.append_read hpl (Value.HoldChainTo_m334I.pinAlong P hP) hrc)
    (hP.noMbAboveSnoc_m356B hrc (fun _ _ _ _ _ _ he => by cases he)) (hrc.append hrl)
    (Write.append hrc (.resLoan rfl rfl rfl (.base rfl rfl)) hwc) ?_
    (hP.hardInitSnoc_m356B hrc hrl (fun a ha hfr => ?_) (by simp [Value.hardInitLfts])),
    P, ℓ, α₀, α, τ_p, .shrLoan false ℓ₂ γ w, vis, β₀, β, τ_f, τs, c', τ_s, hs, hP₁, hwc.readback,
    hwP, hfl, by simpa only [Value.toBC] using hsub, hre, hout⟩
  · rw [Value.alphaAt_append hrc]
    exact hcov
  · simp only [Value.hardInitLfts, if_true, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with rfl | rfl
    · exact (hout hfr).1
    · exact (hout hfr).2.1

/-- **One ActHIDE datum is an ActHIDE step** (round m356B): the node's well-formedness by the
    spine read; the new content re-checks since its BC view only goes down (`Write.hide_image`). -/
theorem Env.actHide_of_datum_m356B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root u c c₂ : Value}
    {Q S : PathElems} {ℓ : LoanId} {γ : Option Lifetime} {w : Value} {τ_s : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hQ : root.FoldedSpineAlong Q) (hrK : Read root Q u) (hc : u.childAt .loan = some c)
    (hs : u.actStored = some τ_s) (hS : c.LoanSpineAlong false S) (hnmb : c.NoMbAbove_m356B S)
    (hrS : Read c S (.shrLoan true ℓ γ w)) (hwS : Write c S (.shrLoan false ℓ γ w) c₂)
    (hcov : ∃ γ' ∈ Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c S,
      BC.LftLe (Env.hctx Γ Ω) γ γ' ∧ ¬ BC.LftDead (Env.hctx Γ Ω) γ')
    (hout : ∀ (S₁ S₂ : PathElems) (y : Value), S = S₁ ++ S₂ → Read c S₁ y →
      ∀ a ∈ y.hardInitLfts, Ω.curFrame.bindings.length ≤ i → a ∈ Γ.frozen ∨ a ∈ Ω.hidden) :
    ∃ out, Write root Q (u.actSet c₂) out ∧
      Env.ActHideStep_m356B D Δ Γ i Ω (Ω.update i out) := by
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfK : u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfc := Value.actStored_wellFormed hs hc hwfK
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c₂)
  have hre : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      c₂.toBC τ_s :=
    BorrowCheck.BC.Subtype.trans (Write.hide_image hrS hwS (hwfc.weak hD) _ _)
      (Value.actStored_hasType_m356B hs hc hwfK)
  exact ⟨out, hwK, x, root, out, Q, u, c, c₂, τ_s, S, ℓ, γ, w, hget, hQ, hrK, hwK, hs, hc, hwfK,
    hS, hnmb, hrS, hwS, hcov, hre, fun hfr S₁ S₂ y hS' hy a ha => hout S₁ S₂ y hS' hy a ha hfr,
    rfl⟩

/-- **A sequence of ActHIDE data is a cascade** (round m356B, by induction on the sequence): from
    a state of the cascade at which `u` (content `c`) is read at `Q` of the binding `i`, the
    hidings give a cascade to a state whose binding reads `u` with the hidden content, at which
    the index, the contexts, the hidden lifetimes and the frame are those of the start, with
    their fresh kill-steps (`Env.FksFresh.trans`), the protections kept and the live reservations
    not increased. -/
theorem Env.hideSeq_walk_m356B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω) {i : Nat}
    {x : String} {root u c c₁ : Value} {Q : PathElems} {τ_s : BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hrK : Read root Q u)
    (hpQ : root.PinAlong Q) (hc : u.childAt .loan = some c) (hs : u.actStored = some τ_s)
    (hseq : Value.HideSeq_m356B (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (fun a => Ω.curFrame.bindings.length ≤ i → a ∈ Γ.frozen ∨ a ∈ Ω.hidden) c c₁) :
    ∃ (Ω₁ : Env) (root₁ : Value), Ω₁.bindings[i]? = some (.named x, root₁) ∧
      Read root₁ Q (u.actSet c₁) ∧ root₁.PinAlong Q ∧
      Value.alphaAt (Env.hctx Γ Ω₁) ∅ root₁ Q = Value.alphaAt (Env.hctx Γ Ω) ∅ root Q ∧
      Env.hctx Γ Ω₁ = Env.hctx Γ Ω ∧ Env.hctx Γ.thaw Ω₁ = Env.hctx Γ.thaw Ω ∧
      Ω₁.hidden = Ω.hidden ∧ Ω₁.curFrame.bindings.length = Ω.curFrame.bindings.length ∧
      Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁ ∧ Env.FksFresh D Δ Γ Ω Ω₁ ∧
      (∀ S, Env.ArlDeadRegionProtOn S Γ Ω → Env.ArlDeadRegionProtOn S Γ Ω₁) ∧
      Ω₁.rlTrueCount ≤ Ω.rlTrueCount ∧ Env.SimInvariantCore D Δ Γ Ω₁ ∧
      Env.EndPinPremises D Δ Γ Ω₁ := by
  induction hseq with
  | refl =>
      exact ⟨Ω, root, hget, (Value.actSet_self_m356B hs hc).symm ▸ hrK, hpQ, rfl, rfl, rfl, rfl,
        rfl, .refl, Env.FksFresh.refl D Δ Γ Ω, fun _ h => h, le_rfl, hinv, hpre⟩
  | @step c₁ c₂ S ℓ γ w _ hS hpS hnmb hrS hwS hcov hout ih =>
      obtain ⟨Ω₁, root₁, hget₁, hrK₁, hpQ₁, hα₁, hK₁, hKt₁, hhid₁, hlen₁, hch₁, hfr₁, hkeep₁,
        hle₁, hinv₁, hpre₁⟩ := ih
      have hwf₁ : Env.WellFormedAndLive D Δ Γ Ω₁ := by
        simpa only [Env.consAnonList_nil] using hinv₁.core.wellFormedAndLive
      have hD : D.WellFormed := hwf₁.declsWf
      obtain ⟨hc₁, hs₁⟩ := Value.actSet_facts_m356B hs c₁
      have hcov₁ : ∃ γ' ∈ Value.alphaAt (Env.hctx Γ Ω₁)
          (Value.alphaAt (Env.hctx Γ Ω₁) ∅ root₁ Q) c₁ S,
          BC.LftLe (Env.hctx Γ Ω₁) γ γ' ∧ ¬ BC.LftDead (Env.hctx Γ Ω₁) γ' := by
        rw [hα₁, hK₁]
        exact hcov
      have hout₁ : ∀ (S₁ S₂ : PathElems) (y : Value), S = S₁ ++ S₂ → Read c₁ S₁ y →
          ∀ a ∈ y.hardInitLfts, Ω₁.curFrame.bindings.length ≤ i →
            a ∈ Γ.frozen ∨ a ∈ Ω₁.hidden := by
        intro S₁ S₂ y hS' hy a ha hfr
        rw [hhid₁]
        exact hout S₁ S₂ y hS' hy a ha (hlen₁ ▸ hfr)
      obtain ⟨out₂, hwK₂, hstep⟩ := Env.actHide_of_datum_m356B hwf₁ hget₁
        (Value.PinAlong.foldedSpine Q hpQ₁) hrK₁ hc₁ hs₁ hS hnmb hrS hwS hcov₁ hout₁
      rw [Value.actSet_actSet_m356B hs] at hwK₂
      have hcs : Env.ExitCascadeStep D Δ Γ Ω₁ (Ω₁.update i out₂) :=
        ⟨i, .inr (.inr (.inr (.inr (.inr (.inr (.inr hstep))))))⟩
      obtain ⟨-, hinv₂, hpre₂, -, -, hhid₂, hanc₂, -, -⟩ := hcs.facts hinv₁ hpre₁
      have hwK₂' : Write root₁ Q (((u.actSet c₁)).actSet c₂) out₂ := by
        rw [Value.actSet_actSet_m356B hs]
        exact hwK₂
      obtain ⟨hfr₂, hkeep₂⟩ := Env.actHide_walkFacts_m356B hinv₁ hget₁ hrK₁ hpQ₁ hc₁ hs₁ hpS hnmb
        hrS hwS hwK₂' hstep
      have hK₂ : Env.hctx Γ (Ω₁.update i out₂) = Env.hctx Γ Ω₁ :=
        Env.hctx_congr (fun z => by rw [hhid₂]) fun q => by rw [hanc₂]
      have hKt₂ : Env.hctx Γ.thaw (Ω₁.update i out₂) = Env.hctx Γ.thaw Ω₁ :=
        Env.hctx_congr (fun z => by rw [hhid₂]) fun q => by rw [hanc₂]
      have hget₂ : (Ω₁.update i out₂).bindings[i]? = some (.named x, out₂) := by
        rw [Env.bindings_update Ω₁ i out₂ hget₁]
        exact List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget₁).1
      refine ⟨Ω₁.update i out₂, out₂, hget₂, hwK₂.readback, Write.pinAlong hwK₂ hpQ₁, ?_,
        hK₂.trans hK₁, hKt₂.trans hKt₁, hhid₂.trans hhid₁,
        (Env.curFrame_bindings_length_update Ω₁ i out₂).trans hlen₁, hch₁.tail hcs,
        Env.FksFresh.trans (hcs.pos hhid₂ hanc₂) hfr₁ hfr₂, fun S' h => hkeep₂ S' (hkeep₁ S' h),
        (hcs.rlTrueCount_le hD).trans hle₁, hinv₂, hpre₂⟩
      rw [hK₂, Value.alphaAt_write_self hwK₂, hα₁]

/-- **ActDEMOTE-H candidate ⇒ walk outcome** (round m356B, R8a⁗; crate KOA of
    `reports/bc3-wI-m336.md`, class A+ of (R-c′), in every frame): the ActHIDE steps of the
    sequence (`Env.hideSeq_walk_m356B`), then the ActDEMOTE of the hidden state
    (`Env.actDemote_walkFacts_m356B`); the fresh kill-steps compose (`Env.FksFresh.trans`), so do
    the protections; the live reservations drop by one (the fourth outcome). -/
theorem Env.exitLiveWalk_actDemoteH_m356B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q : PathElems}
    {u c : Value} (hrK : Read root Q u) (hpQ : root.PinAlong Q) (hc : u.childAt .loan = some c)
    (hcand : Env.ActDemoteHCand_m356B D Δ Γ Ω π.pos root Q u c) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨c₁, hseq, hcd⟩ := hcand
  obtain ⟨P, ℓ', a₀, a, σ_p, v_c, vis, b₀, b, σ_f, σs, c', τ_s, hs, hP, hrc, hwP, hfl, hsub,
    hre, hout⟩ := hcd
  have hinv := hv.inv.toCore
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨Ω₁, root₁, hget₁, hrK₁, hpQ₁, hα₁, hK₁, hKt₁, hhid₁, hlen₁, hch₁, hfr₁, hkeep₁, hle₁,
    hinv₁, hpre₁⟩ := Env.hideSeq_walk_m356B hinv hv.pre hv.get hrK hpQ hc hs hseq
  obtain ⟨hc₁, hs₁⟩ := Value.actSet_facts_m356B hs c₁
  have hcand₂ : Env.ActDemoteCand_m339A D Δ Γ Ω₁ π.pos root₁ Q (u.actSet c₁) c₁ := by
    refine ⟨P, ℓ', a₀, a, σ_p, v_c, vis, b₀, b, σ_f, σs, c', τ_s, hs₁, hP, hrc, hwP, hK₁ ▸ hfl,
      hK₁ ▸ hsub, ?_, fun hfr => ?_⟩
    · rw [hα₁, hK₁]
      exact hre
    · rw [hlen₁] at hfr
      obtain ⟨h1, h2, h3⟩ := hout hfr
      rw [hhid₁, hKt₁]
      exact ⟨h1, h2, h3⟩
  obtain ⟨out₂, hcs₂, hfr₂, hkeep₂, hlt₂⟩ := Env.actDemote_walkFacts_m356B hinv₁ hget₁ hrK₁ hpQ₁
    hc₁ hcand₂
  obtain ⟨-, -, -, -, -, hhid₂, hanc₂, -, -⟩ := hcs₂.facts hinv₁ hpre₁
  exact ⟨_, hch₁.tail hcs₂, fun S' hS' => hkeep₂ S' (hkeep₁ S' hS'),
    .inr (.inr (.inr (.inl ⟨Env.FksFresh.trans (hcs₂.pos hhid₂ hanc₂) hfr₁ hfr₂,
      Nat.lt_of_lt_of_le hlt₂ hle₁⟩)))⟩

/-! ### Round m339A (R8b of `reports/bc3-wI-m334.md`): WRAP-V over the activated node's content

Class RF of (R-c′) (crate KW-RC): the re-check of a visible activated reserved node reaches its
content (a live reservation, possibly under a holder chain) by RightForget — the content is below
the future type in `kill(Γ^Ω, ρ)` and forgettable. The whole content `c` is wrapped as
`VML(ρ, ρ, c, τ_N, [])` (Subtype-VirtualMutableLoan-Right, WRAP-V-TOP with any content); since
round m339A, `Env.ExitWrapVStep` constrains the wrapped node's own hard initial lifetimes (the
reservation's `α₀ β₀`) only in an outer frame (frozen or hidden). -/

/-- Proof-only (round m339A): **the WRAP-V candidate over the whole content** `c` of the visible
    activated reserved node `u` read at `Q`: a live `ρ` of `u`'s stored type `τ_s` and a type
    `τ_N` with the premises of Subtype-VirtualMutableLoan-Right at `c` (the killed typing,
    `c`'s forgettability, `τ_N` well formed, valid and forgettable inside), the re-check of the
    VML against `τ_s`, and, in an outer frame, `c`'s hard initial lifetimes frozen or hidden. -/
def Env.ActWrapVResCand_m339A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (i : Nat) (root : Value) (Q : PathElems) (u c : Value) : Prop :=
  root.VisibleAlong Q ∧
  ∃ (ρ : Lifetime) (τ_N τ_s : BC.Ty),
    u.actStored = some τ_s ∧ ρ ∈ τ_s.lifetimes ∧ BC.LftLive (Env.hctx Γ Ω) ρ ∧
    BC.Subtype D Δ.toBC ((Env.hctx Γ Ω).killOpt (some ρ))
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) c.toBC τ_N ∧
    Forgettable D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) true c ∧
    BC.Ty.WellFormed D Δ.toBC τ_N ∧ τ_N.ValidLifetimes (Env.hctx Γ Ω) ∧
    BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (Value.virtualMutLoan ρ ρ c τ_N []).toBC τ_s ∧
    (∃ Α', BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true τ_N) ∧
    (Ω.curFrame.bindings.length ≤ i → ∀ a ∈ c.hardInitLfts, a ∈ Γ.frozen ∨ a ∈ Ω.hidden)

/-- **The WRAP-V candidate over the content is a WRAP-V step** (round m339A; `P = []`, nothing
    crossed), given a mutable borrow at a loan spine of the content. -/
theorem Env.ExitWrapVStep.of_resCand_m339A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) {i : Nat} {x : String} {root u c : Value}
    {Q : PathElems} (hget : Ω.bindings[i]? = some (.named x, root)) (hrK : Read root Q u)
    (hc : u.childAt .loan = some c)
    (hmb : ∃ (R : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), c.LoanSpineAlong false R ∧
        Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hcand : Env.ActWrapVResCand_m339A D Δ Γ Ω i root Q u c) :
    ∃ Ω₂, Env.ExitWrapVStep D Δ Γ Ω Ω₂ := by
  obtain ⟨hvis, ρ, τ_N, τ_s, hs, hρτ, hρ, hkill, hforg, hτN, hτNal, hre, hτf, hhd⟩ := hcand
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hQ : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
  have hwfK : u.WellFormed D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) :=
    Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hQ
  have hwfc := Value.actStored_wellFormed hs hc hwfK
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet (.virtualMutLoan ρ ρ c τ_N []))
  exact ⟨_, .inl ⟨i, x, root, out, Q, u, c, _, τ_s, [], c, ρ, τ_N, hget, .ofVis hvis, hrK, hwK, hs,
    hc, hwfK, trivial, .base rfl rfl, .base rfl rfl, hwfc, hρ, hkill, hforg, hτN, hτNal, hre, hmb,
    ⟨.inl fun P₁ S hPS hS => by
        simp only [List.nil_eq_append_iff] at hPS
        exact absurd hPS.2 hS, hρτ,
      ⟨fun P' S y hPS hS => by
          simp only [List.nil_eq_append_iff] at hPS
          exact absurd hPS.2 hS, hhd⟩, hτf⟩, rfl⟩⟩

/-- **WRAP-V candidate over the content ⇒ walk outcome** (round m339A, R8b; crate KW-RC): the
    violator `M` is the mutable borrow at the loan spine `P'` of the content; the WRAP-V step is
    the walk's fifth outcome, with no cascade. -/
theorem Env.exitLiveWalk_wrapVRes_m339A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems}
    {u c : Value} (hπ : π.projs = Q ++ .loan :: P') (hrK : Read root Q u)
    (hc : u.childAt .loan = some c) (hlsp : c.LoanSpineAlong false P')
    (hcand : Env.ActWrapVResCand_m339A D Δ Γ Ω π.pos root Q u c) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hrM : Read c P' (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := by
    have hr := hv.read
    rw [hπ] at hr
    obtain ⟨m, hm, hmS⟩ := Read.split hr
    obtain rfl := Read.det hm hrK
    obtain ⟨d, hd, hdr⟩ := Read.cons_iff.mp hmS
    rw [hc] at hd
    cases hd
    exact hdr
  obtain ⟨Ω₂, hstep⟩ := Env.ExitWrapVStep.of_resCand_m339A hwf hv.get hrK hc
    ⟨P', ℓ, α₀, some α, τ_p_0, τ_p, w, hlsp, hrM⟩ hcand
  exact ⟨Ω, .refl, fun _ h => h,
    .inr (.inr (.inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep⟩))))⟩

/-! ### Round m350B (R3 of `reports/bc3-wI-m330.md`): in-fold WRAP-V at the R-NF rows

In the CURRENT frame, the R-NF rows' RightForget at a live region (`rnfNorm` (iii), `rnfWrapOther`
(ii)) is the walk's WRAP-V outcome: the activated arm of `Env.ExitWrapVStep` takes an activated node
inside a fold in the current frame (`Env.WrapVSpine_m350B`), with (CF) at the write position in place
of the crossing field (`Env.WalkViolator.crossNonSubj_m230I`). -/

/-- **R-NF, RightForget at a live `β` itself, current frame: WRAP-V-TOP in the fold** (round m350B;
    the in-fold twin of `Env.ExitWrapVStep.of_top`'s use in `Env.exitLiveWalk_arlStructTop`). -/
theorem Env.exitLiveWalk_rnfTopV_m350B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hpQ : root.PinAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hcur : ¬ Ω.OutsideCurFrame π)
    (hrf : Env.ArlTopRFLive D Δ Γ Ω root Q β τ_f γ v) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  obtain ⟨hβ, hsv, hγd, hfv⟩ := hrf
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  obtain ⟨out, hstep⟩ := Env.ExitWrapVStep.of_topG_m350B hwfL hv.inv.hiddenWf hv.get
    (fun _ _ => ⟨Value.PinAlong.foldedSpine Q hpQ, .inl (Nat.lt_of_not_le hcur)⟩) hrK hR hrM hsv hγd
    hfv hβ
  exact ⟨Ω, .refl, fun _ h => h,
    .inr (.inr (.inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep⟩))))⟩

/-- **R-NF, RightForget at a live region in the descent, current frame: WRAP-V-IN / WRAP-V-TOP in
    the fold** (round m350B; the in-fold twins of `Env.exitLiveWalk_arlNonStruct_loanVIn` /
    `…_loanVTop`, the crossed borrows by (CF)). -/
theorem Env.exitLiveWalk_rnfRFV_m350B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hpQ : root.PinAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hcur : ¬ Ω.OutsideCurFrame π)
    (hrf : Env.RnfRFLive_m52A D Δ Γ Ω root Q β τ_f γ v R) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hsp : ∀ ρ₀ : Lifetime, Env.WrapVSpine_m350B Γ Ω π.pos root Q ρ₀ := fun _ =>
    ⟨Value.PinAlong.foldedSpine Q hpQ, .inl (Nat.lt_of_not_le hcur)⟩
  rcases hrf with ⟨P₁, P₂, u₁, τ', ρ, Α', hP, hst, hpt, hρ, hkill, hf, hrb⟩ |
    ⟨τ', ρ, Α', hpt, hρ, hkill, hf, hrb⟩
  · exact Env.exitLiveWalk_arlNonStruct_loanVInG_m350B hv hπ hrK hR (fun ρ₀ _ => hsp ρ₀) hP hst hpt
      hρ hkill hf hrb (.inr hcur)
  · exact Env.exitLiveWalk_arlNonStruct_loanVTopG_m350B hv hπ hrK hR (fun ρ₀ _ => hsp ρ₀) hpt hρ
      hkill hf hrb

/-- Proof-only (round m350B): **`Env.RnfRFLive_m52A` with the RightForget's region frozen or
    hidden** (in each disjunct), the outer clause of the in-fold WRAP-V's spine. -/
def Env.RnfRFLiveFH_m350B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (Q : PathElems) (β : Option Lifetime) (τ_f : BC.Ty) (γ : Option Lifetime)
    (v : Value) (R : PathElems) : Prop :=
  (∃ (P₁ P₂ : BC.PathElems) (u₁ τ' : BC.Ty) (ρ : Option Lifetime) (Α' : BC.LftSet),
    PathElems.toBCS R = P₁ ++ P₂ ∧ BC.Ty.StructAt v.toBC P₁ u₁ ∧
    BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) P₁ (.mutLoan (BC.LftVar.ofOpt ρ) τ') ∧
    ¬ BC.LftDead (Env.hctx Γ Ω) ρ ∧ (∀ ρ₀, ρ = some ρ₀ → ρ₀ ∈ Γ.frozen ∨ ρ₀ ∈ Ω.hidden) ∧
    BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α' u₁ τ' ∧
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true u₁ ∧
    ∀ w σ', BC.Ty.ReplaceAt v.toBC P₁ u₁ w σ' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' w (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (.mutLoan (BC.LftVar.ofOpt γ) σ') (.mutLoan (BC.LftVar.ofOpt β) τ_f)) ∨
  (∃ (τ' : BC.Ty) (ρ : Option Lifetime) (Α' : BC.LftSet),
    BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) [] (.mutLoan (BC.LftVar.ofOpt ρ) τ') ∧
    ¬ BC.LftDead (Env.hctx Γ Ω) ρ ∧ (∀ ρ₀, ρ = some ρ₀ → ρ₀ ∈ Γ.frozen ∨ ρ₀ ∈ Ω.hidden) ∧
    BC.SubtypeTF D Δ.toBC ((Env.hctx Γ Ω).killOpt ρ) Α' (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) τ' ∧
    BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' true (.mutLoan (BC.LftVar.ofOpt γ) v.toBC) ∧
    ∀ s, BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' s (.mutLoan (BC.LftVar.ofOpt ρ) τ') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) s
        (.mutLoan (BC.LftVar.ofOpt β) τ_f))

/-- **R-NF, RightForget at a live `β`, OUTER frame: WRAP-V-TOP in the fold** (round m350B), when
    `β`'s region is frozen or hidden and a folded value lies above the activated node (the outer
    form of `Env.WrapVSpine_m350B`). -/
theorem Env.exitLiveWalk_rnfTopVO_m350B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hpQ : root.PinAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R)
    (hO : root.FoldAbove_m350B Q ∧ ∀ ρ₀, β = some ρ₀ → ρ₀ ∈ Γ.frozen ∨ ρ₀ ∈ Ω.hidden)
    (hrf : Env.ArlTopRFLive D Δ Γ Ω root Q β τ_f γ v) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  obtain ⟨hβ, hsv, hγd, hfv⟩ := hrf
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  obtain ⟨out, hstep⟩ := Env.ExitWrapVStep.of_topG_m350B hwfL hv.inv.hiddenWf hv.get
    (fun ρ₀ hβ₀ => ⟨Value.PinAlong.foldedSpine Q hpQ, .inr (.inr ⟨hO.2 ρ₀ hβ₀, hO.1⟩)⟩) hrK hR hrM
    hsv hγd hfv hβ
  exact ⟨Ω, .refl, fun _ h => h,
    .inr (.inr (.inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, hstep⟩))))⟩

/-- **R-NF, RightForget at a live region in the descent, OUTER frame: WRAP-V-IN / -TOP in the fold**
    (round m350B), when the region is frozen or hidden (`Env.RnfRFLiveFH_m350B`), a folded value
    lies above the activated node, and no mutable borrow is crossed on `R` (the crossing field is
    vacuous). -/
theorem Env.exitLiveWalk_rnfRFVO_m350B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hpQ : root.PinAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R)
    (hO : root.FoldAbove_m350B Q ∧ Value.NoMbCross_m280A v R ∧
      Env.RnfRFLiveFH_m350B D Δ Γ Ω root Q β τ_f γ v R) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨hfa, hnc, hrf⟩ := hO
  have hQf : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  rcases hrf with ⟨P₁, P₂, u₁, τ', ρ, Α', hP, hst, hpt, hρ, hρc, hkill, hf, hrb⟩ |
    ⟨τ', ρ, Α', hpt, hρ, hρc, hkill, hf, hrb⟩
  · exact Env.exitLiveWalk_arlNonStruct_loanVInG_m350B hv hπ hrK hR
      (fun ρ₀ hρ₀ => ⟨hQf, .inr (.inr ⟨hρc ρ₀ hρ₀, hfa⟩)⟩) hP hst hpt hρ hkill hf hrb
      (.inl fun R₁ S hRS hS ℓ' β₀ β' σ_0 σ u hr => absurd hr (hnc R₁ S hRS hS ℓ' β₀ β' σ_0 σ u))
  · exact Env.exitLiveWalk_arlNonStruct_loanVTopG_m350B hv hπ hrK hR
      (fun ρ₀ hρ₀ => ⟨hQf, .inr (.inr ⟨hρc ρ₀ hρ₀, hfa⟩)⟩) hpt hρ hkill hf hrb

/-- The labelled rows of ACT-OTHER (round m33), discharged by the single
    `Env.ActOtherOpen.residue_TODO`. Each row owes a walk outcome at the violator. -/
inductive Env.ActOtherOpen (D : BC.DeclCtx) : Prop → Prop
  /-- **R-NF-NORM: the in-fold ActNORM after the tie, outside the mechanized shape** (round m33;
      narrowed in rounds m35, m52A and m53A). In the R-NF shape with a good image header, the tie gives
      `M`'s full form (`HasType.full_of_deadClause`, first outcome); `Env.exitLiveWalk_rnfNorm`
      performs the in-fold ActNORM when the image is structural in `τ_f`, no mutable borrow is
      crossed on `R` and the re-check of `u` is not RightForget at a live `β`; when the image is
      reached through loan layers or an ADT field (not `BC.Ty.StructAt`) and no mutable borrow is
      crossed, the in-fold descent of `u`'s re-check (`Env.exitLiveWalk_rnfDescent_m52A`, round
      m52A) ActNORMs `M` at the tie's image (`Env.exitLiveWalk_rnfLayered`), WRAPs `M` at a `⊥`
      (at a prefix or of the whole loan) and WRAP-DRs a Dead-Right node. (Round m53A: the former
      slice (i), the descent's image differing from the tie's by an ADT fork, is gone: the R-NF
      shape now reads the tie at the descent's image, `Env.RnfTieAgree_m53A`.) Left (`hgap`):
      (ii) a mutable borrow `M_i` crossed by `R`: its fresh kill-step after the NORM. The visible
      twin proves the current-frame `M_i` by visibility-based protection
      (`Env.arlCrossed_deadView_prot_exitLive`, `Env.WalkViolator.arlCrossed_notTop_exitLive`,
      `Env.WalkViolator.arlCrossed_hiddenInit_prot_exitLive`) and leaves the outer frame to
      ARL-NORM-CROSS (`Env.exitLiveWalk_arlNormCross`). Verdict: **UNKNOWN** (ARL-NORM-CROSS's
      verdict, plus the in-fold protection facts);
      (iii) a RightForget at a live region: at `β` itself with a structural image
      (`Env.ArlTopRFLive`), or, with the image through the layers and no crossing, in the descent
      at a prefix or of the whole loan (`Env.RnfRFLive_m52A`). The visible twins are WRAP-V-TOP /
      WRAP-V-IN (`Env.ExitWrapVStep.of_top`, `Env.exitLiveWalk_arlNonStruct_loanVIn`,
      `Env.exitLiveWalk_arlNonStruct_loanVTop`), whose steps read `root.VisibleAlong Q`. Verdict:
      **UNKNOWN** (walk-step design, as `rnfWrapOther` (ii)).
      **Round m233A (round CUR-3 of `reports/bc3-wI-m230.md`): (ii) is OUTER-frame only**
      (`Ω.OutsideCurFrame π`): in the current frame the in-fold ActNORM / descent run with
      crossings (`Env.exitLiveWalk_arlNormCore`'s third alternative: the crossed borrows' clauses
      are vacuous, `Env.WalkViolator.crossed_fksAt_m230I`; the descent's `⊥` below a crossing is
      `Env.exitLiveWalk_rnfBotCrossCur_m233A`); (iii)'s descent slice may then come with a
      crossing in the current frame.
      **Round m350B (R3 of `reports/bc3-wI-m330.md`): (iii) is OUTER-frame only** too: in the
      current frame the RightForget at a live region is the walk's WRAP-V outcome inside the fold
      (`Env.exitLiveWalk_rnfTopV_m350B`, `Env.exitLiveWalk_rnfRFV_m350B`: the activated arm of
      `Env.ExitWrapVStep` takes an activated node inside a fold in the current frame,
      `Env.WrapVSpine_m350B`, its crossed borrows by (CF)); (iii)'s descent slice is then "outer and
      no crossing". The whole row is now outer-frame. In an OUTER frame the in-fold WRAP-V applies
      too when a folded value lies above the activated node (`Value.FoldAbove_m350B`: its anchor
      step carries the outer anchors) and the RightForget's region is frozen or hidden (the covers):
      `Env.exitLiveWalk_rnfTopVO_m350B`, `Env.exitLiveWalk_rnfRFVO_m350B` (`Env.RnfRFLiveFH_m350B`);
      (iii) keeps the complement (`¬ (FoldAbove ∧ …)`: the node hidden only by activated nodes, or a
      region neither frozen nor hidden). Verdict **UNKNOWN** (m330I's D-A makes the outer halves
      vacuous, R6). -/
  | rnfNorm {Δ : TyVarCtx} {Γ : BC.LftCtx} {E S : String → Prop} {Fz : Finset Lifetime}
      {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ α : Lifetime}
      {τ_p_0 τ_p : BC.Ty} {w : Value}
      (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
      {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
      {γ : Option Lifetime} {v : Value}
      (hπ : π.projs = Q ++ .loan :: .loan :: R) (hpQ : root.PinAlong Q)
      (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
      (hR : v.StructAlong R) (hnvis : ¬ root.VisibleAlong Q) {b : Option Lifetime}
      {τ'_p τ'_c img : BC.Ty} {Α' : BC.LftSet}
      (hst : BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) (PathElems.toBCS R) img)
      (himg : Env.ArlMBImg img b τ'_p τ'_c)
      (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.mutBorrow (some α) τ_p w.toBC)
        (.mutBorrow b τ'_p τ'_c))
      (hfree : ∀ η, some η ∈ Α' → η ∉ Ω.hidden.toFinset) (hb : BC.LftDead (Env.hctx Γ Ω) b)
      (hfull : HasType D Δ (Env.hctx Γ Ω) ∅ w τ_p)
      (hgap : (Ω.OutsideCurFrame π ∧
          ∃ (R₁ S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β' : Option Lifetime)
          (σ_0 σ : BC.Ty) (u : Value),
          R = R₁ ++ S ∧ S ≠ [] ∧ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) ∨
        (Ω.OutsideCurFrame π ∧ Env.ArlTopRFLive D Δ Γ Ω root Q β τ_f γ v ∧
          ¬ (root.FoldAbove_m350B Q ∧ ∀ ρ₀, β = some ρ₀ → ρ₀ ∈ Γ.frozen ∨ ρ₀ ∈ Ω.hidden)) ∨
        (Ω.OutsideCurFrame π ∧ ¬ BC.Ty.StructAt τ_f (PathElems.toBCS R) img ∧
          (∀ R₁ S, R = R₁ ++ S → S ≠ [] →
            ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) ∧
          Env.RnfRFLive_m52A D Δ Γ Ω root Q β τ_f γ v R ∧
          ¬ (root.FoldAbove_m350B Q ∧ Env.RnfRFLiveFH_m350B D Δ Γ Ω root Q β τ_f γ v R))) :
      Env.ActOtherOpen D (Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w)
  /-- **R-NF-WRAP-OTHER: the in-fold WRAP-DR outside the mechanized shape** (round m33; narrowed
      in rounds m52A and m53A). In the R-NF shape with a good image header, the tie gives `M` forgettable
      and compatible with its image (`HasType.full_of_deadClause`, second outcome);
      `Env.exitLiveWalk_rnfWrapDR` WRAP-DRs `M` when the image is structural in `τ_f` and the
      re-check of `u` is not RightForget at a live `β`; when the image is reached through loan
      layers or an ADT field, the in-fold descent of `u`'s re-check
      (`Env.exitLiveWalk_rnfDescent_m52A`, round m52A) WRAP-DRs `M` at the tie's image
      (`Env.exitLiveWalk_rnfLayered`), WRAP-DRs a Dead-Right node at a prefix (`M` or a crossed
      borrow), WRAPs `M` at a `⊥` at a prefix without crossing, and judges the whole loan
      (Subtype-Bot / Dead-Right: the WRAP of `M`, or of the topmost crossed borrow). Left
      (`hgap`):
      (i) the descent meets a `⊥` at a prefix below a mutable borrow crossed on `R` (`Env.RnfBotCross_m52A`; when every crossed borrow is below the `⊥`,
      the topmost one is wrapped, `Env.exitLiveWalk_arlNonStruct_loanBotETop_m52A`): the WRAP
      owes the fresh kill-steps of the borrows crossed above the wrapped node, which the visible
      twins (`Env.exitLiveWalk_arlNonStruct_loanBotX`, `…_loanBotE`) take from visibility-based
      protection (`Env.arlWrapCross_fks`, `Env.arlWrapCrossE_fks`). Verdict: **UNKNOWN** (the
      in-fold protection facts, as `rnfNorm` (ii)). (Round m53A: the ADT-fork disjunct is gone,
      as in `rnfNorm`: the R-NF tie is read at the descent's image, `Env.RnfTieAgree_m53A`.);
      (ii) a RightForget at a live region: at `β` (`Env.ArlTopRFLive`), or in the descent at a
      prefix or of the whole loan (`Env.RnfRFLive_m52A`): the visible twins are WRAP-V-TOP /
      WRAP-V-IN (`Env.ExitWrapVStep.of_top`, `Env.exitLiveWalk_arlNonStruct_loanVIn`,
      `Env.exitLiveWalk_arlNonStruct_loanVTop`), whose steps read `root.VisibleAlong Q`; in a fold
      it needs an in-fold WRAP-V (**UNKNOWN**: a walk-step design question, not an invariant
      gap).
      **Round m233A (round CUR-2 of `reports/bc3-wI-m230.md`): (i) is OUTER-frame only**
      (`Ω.OutsideCurFrame π`): in the current frame the topmost mutable borrow at or below the
      `⊥` prefix is wrapped (`Env.exitLiveWalk_rnfBotCrossCur_m233A`: its re-check by
      `BC.SubtypeTF.botNode_replaceBot_m230I` and the descent's rebuild; the borrows crossed above
      it owe no kill-step in the current frame).
      **Round m280A: (iii) the former row `Env.ExitWrapDROpen.ungated` at its use in this slice**
      (`Env.WdrUngatedOuter_m280A`, with a mutable borrow crossed on `R`): in an OUTER frame, a
      W-DR step at the violator's binding fails its good-header gate — some mutable borrow
      crossed above the dead-wrapped node, whose BC content the wrap changes, loses the typing of
      its content at its promise in a killed context of `Γ^Ω` (a bad header at its image). The
      W-DR leaves of this slice (`Env.exitLiveWalk_rnfWrapDR`, `…_rnfLayered`, `…_rnfDescent_m52A`
      → `…_arlWrapDRM`, `…_arlVisWrapDR`, `…_arlNonStruct_loanDRX`) take the gate from
      `Env.WdrOuterOK_m280A` (no crossing on `R`, or no ungated step); only "crossing and
      ungated" is routed here. Verdict: **UNKNOWN** (the outer-frame bad-header class, (D3), as
      (i) and `rnfNorm` (ii)).
      **Round m350B (R3 of `reports/bc3-wI-m330.md`): (ii) is OUTER-frame only**: in the current
      frame the RightForget at a live region is the in-fold WRAP-V (`Env.exitLiveWalk_rnfTopV_m350B`,
      `Env.exitLiveWalk_rnfRFV_m350B`). Every disjunct of `hgap` is now outer-frame ((iii) by
      `Env.WdrUngatedOuter_m280A`); in an outer frame (ii) is taken by the in-fold WRAP-V when a
      folded value lies above the activated node, the region is frozen or hidden and (in the
      descent) no mutable borrow is crossed on `R` (`Env.exitLiveWalk_rnfTopVO_m350B`,
      `Env.exitLiveWalk_rnfRFVO_m350B`); (ii) keeps the complement. Verdict **UNKNOWN** (outer, as
      `rnfNorm`). -/
  | rnfWrapOther {Δ : TyVarCtx} {Γ : BC.LftCtx} {E S : String → Prop} {Fz : Finset Lifetime}
      {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ α : Lifetime}
      {τ_p_0 τ_p : BC.Ty} {w : Value}
      (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
      {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
      {γ : Option Lifetime} {v : Value}
      (hπ : π.projs = Q ++ .loan :: .loan :: R) (hpQ : root.PinAlong Q)
      (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
      (hR : v.StructAlong R) (hnvis : ¬ root.VisibleAlong Q) {b : Option Lifetime}
      {τ'_p τ'_c img : BC.Ty} {Α' : BC.LftSet}
      (hst : BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) (PathElems.toBCS R) img)
      (himg : Env.ArlMBImg img b τ'_p τ'_c)
      (hf : BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α' false (.mutBorrow (some α) τ_p w.toBC))
      (hc : BC.Compat D (.mutBorrow (some α) τ_p w.toBC) (.mutBorrow b τ'_p τ'_c))
      (hb : BC.LftDead (Env.hctx Γ Ω) b)
      (hgap : (Ω.OutsideCurFrame π ∧ ¬ BC.Ty.StructAt τ_f (PathElems.toBCS R) img ∧
          Env.RnfBotCross_m52A D Δ Γ Ω root Q β τ_f γ v R) ∨
        (Ω.OutsideCurFrame π ∧ Env.ArlTopRFLive D Δ Γ Ω root Q β τ_f γ v ∧
          ¬ (root.FoldAbove_m350B Q ∧ ∀ ρ₀, β = some ρ₀ → ρ₀ ∈ Γ.frozen ∨ ρ₀ ∈ Ω.hidden)) ∨
        (Ω.OutsideCurFrame π ∧ ¬ BC.Ty.StructAt τ_f (PathElems.toBCS R) img ∧
          Env.RnfRFLive_m52A D Δ Γ Ω root Q β τ_f γ v R ∧
          ¬ (root.FoldAbove_m350B Q ∧ Value.NoMbCross_m280A v R ∧
            Env.RnfRFLiveFH_m350B D Δ Γ Ω root Q β τ_f γ v R)) ∨
        (¬ Value.NoMbCross_m280A v R ∧ Env.WdrUngatedOuter_m280A D Δ Γ Ω π)) :
      Env.ActOtherOpen D (Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w)
  /-- **R-NF-BAD: the bad-header class at the image, inside a fold** (round m33; the in-fold twin
      of `Env.exitLive_arlOther_TODO`): the R-NF shape with the image's dead clause failing in
      `Γ^Ω` (`hbad`). Verdict: **UNKNOWN** (`reports/bc3-inv-exitlive-outer.md` §3.3: no crate
      where the full form fails, "leaning vacuous").
      **Round m256A (round E3 of `reports/bc3-wI-m249.md`): outer frame or root not in `E` only**
      (`hout`). At a current-frame root named in `E` the root's view is endable, so the activated
      node's future type is dead-good in `Γ^Ω` (`Env.deadGood_arlFuture_m256A`: the dead clauses
      along the transparent paths are closed under subtyping, `BC.Ty.DeadGood_m256A.down`, and
      survive every anchor of the pin path), and the image's clause holds
      (`Env.arlImgClause_m256A`), against `hbad`. m249's escapes (`forget`, `rfLive`, `twoState`)
      do not arise. -/
  | rnfBad {Δ : TyVarCtx} {Γ : BC.LftCtx} {E S : String → Prop} {Fz : Finset Lifetime}
      {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ α : Lifetime}
      {τ_p_0 τ_p : BC.Ty} {w : Value}
      (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems}
      {u : Value} (hπ : π.projs = Q ++ .loan :: P') (hrK : Read root Q u)
      (hpQ : root.PinAlong Q) {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime}
      {τ_f : BC.Ty} {γ : Option Lifetime} {v : Value} {R : PathElems} {b : Option Lifetime}
      {τ'_p τ'_c img : BC.Ty} {Α' : BC.LftSet}
      (hu : u = .activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)) (hP' : P' = .loan :: R)
      (hR : v.StructAlong R) (hnvis : ¬ root.VisibleAlong Q)
      (hst : BC.Ty.ArlPathAt D (.mutLoan (BC.LftVar.ofOpt β) τ_f) (PathElems.toBCS R) img)
      (himg : Env.ArlMBImg img b τ'_p τ'_c)
      (hsub : BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' (.mutBorrow (some α) τ_p w.toBC)
        (.mutBorrow b τ'_p τ'_c))
      (hfree : ∀ η, some η ∈ Α' → η ∉ Ω.hidden.toFinset) (hb : BC.LftDead (Env.hctx Γ Ω) b)
      (hbad : ¬ BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ'_c τ'_p)
      (hout : Ω.OutsideCurFrame π ∨ ¬ E x) :
      Env.ActOtherOpen D (Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w)
  /-- **ACT-OTHER-REST: the shapes outside R-NF** (the former residue's other sub-cases, see
      `Env.exitLiveWalk_actOther_res`): the non-direct activated reserved borrow (ActNORM along a
      loan spine, TRUE-argued, missing the spine's fresh kill-steps); the activated reserved loan
      inside a fold outside the R-NF shape (a `⊥` reached non-structurally or across a crossed
      borrow: UNKNOWN; `b` hidden off the path, crate EO1: ActLOWER then ActNORM, TRUE-argued; a
      non-hidden-free index or no dead region: UNKNOWN); content other than `FML` or a
      non-structural path (the loan-spine crossing, R27.12 F2: UNKNOWN). Round m53A: the R-NF
      shape (`hnrnf`) requires the tie at the image the re-check's descent reaches
      (`Env.RnfTieAgree_m53A`), so a state whose only tie is read through an ADT constructor other
      than the value's falls here, in the "no dead region / non-hidden-free index at the
      descent's image" slice (UNKNOWN, unchanged verdict: such a tie gives no information on the
      descent's image). Round m133A (`reports/bc3-wA-m131.md`, corrected by the attack
      `reports/bc3-wI-m134.md` Checkpoints 3, 5): for the loan-spine crossing (the path to `M`
      crosses a loan node; m131's KH-B lands here) the outcome owed is a `⊥`-wrap of a node `n` on
      `M`'s path at or below the `⊥` image (or a W-DR / NORM), chosen so that the re-check holds
      and the crossing clause `Env.ActCrossKeepG_m131A` holds — `n` is `M` when every borrow
      crossed between the `⊥` image and `M` keeps its kill-form under `⊥(M)` (KH-B, m134 KW-A), a
      crossed borrow when one of them is in the gap (m134 KG-A; wrapping `M` there breaks the
      re-check). **No fixed rule works**: "wrap `M` itself" is wrong at KG-A, "the topmost borrow
      crossed below the `⊥`" (the rule of `…_loanBotE`) is wrong at KW-A (`Tests/M134I*Scratch.lean`
      in `bcsr-par/int`); the node must be selected by testing the keep. Existence of such an `n`
      in the bad-header class: UNKNOWN (found in every shape built). Needs the keep through loan
      layers (`BC.Ty.ReplaceAt` / `BC.Ty.StructAt` have no loan step). The same remark applies to
      `fold_pass_residual` (#9). Round m137A: the activated WRAP no longer records the image
      clause `Env.ActWrapCrossImg_m80I` (nor `Env.ActHidBelow_m128C`), so the WRAP of `M` crossing
      a borrow with no `⊥` image (m134's KW-A) is an `Env.ExitWrapStepAct` and the outcome above
      can be stated; the row's statement (a walk outcome) is unchanged.
      **Round m150D (plan P4 of `reports/bc3-wD-m147.md`): narrowed to "no candidate"** (`hnc`).
      When some prefix of `P'` carries a candidate of m147's shared producer
      (`Env.ActHasCandAt_m150D`: a node `n` whose `⊥`-wrap passes (R) the re-check of `u` and (K)
      every crossed mutable borrow keeps its typings in every killed context of `Γ^Ω`, with the
      step's side clauses `Env.ActWrapSide_m150D`), the deepest one is an `Env.ExitWrapStepAct` in
      the kept form and the walk's WRAP outcome (`Env.exitLiveWalk_actCand_m150D`, proved; its
      carry reads no row). What is left here: the shapes where no node of `M`'s path passes
      (R) ∧ (K) ∧ side clauses — m147's bad-header class (a borrow above the slack node whose
      image header is bad, KW-A's `X1`), the side-clause failures (a live reservation strictly
      above the node, in an outer frame, or a hard initial lifetime on the path neither frozen nor
      hidden), and the shapes outside a loan spine below an activated node. Verdict: **UNKNOWN**.
      Existence of a candidate is argued by m147 (Checkpoint 3.5: the slack node `S` — the topmost
      node where the stored type stops describing the content with live regions — passes when
      every header above it is good: (a) nothing below `S` is touched, (b) (R) and `S`'s
      forgettability are the premises of the rule the re-check uses at `S`, (c) a good header
      keeps the kill-form of a borrow above `S`); open at "a bad header above the slack and no
      passing node". Crates (BC side kernel-checked): m134's KW-A (wrap `M`; the topmost crossed
      borrow fails) and KG-A (wrap `X1`; wrapping `M` breaks the re-check) —
      `Tests/M134I*Scratch.lean` in `bcsr-par/int`; m147's KT2 (two failed tests, `M` and `X1`,
      stop at `A`), K2V (two violators under one anchor, one wrap buries both) and K2W (two
      protectors, two successive exits) — `Tests/M147DKT2*Scratch.lean`,
      `Tests/M147DK2V*Scratch.lean` in `w4`. The NORM (`Env.ActNormStep`) is not a candidate kind:
      it loses a crossed borrow whose promise names the view (KG-A, KT2).
      **Round m157A: narrowed to "no WRAP candidate and no W-DR candidate"** (`hncd`). When some
      prefix of `P'` carries a W-DR candidate (`Env.ActHasWDRCandAt_m157A`: a node `n` whose dead
      wrap `d` (`Value.DeadWrapOf`) has the LLBCA leaf `n ≤ d`, is well formed and valid, passes
      (R) and (K), with no hard initial lifetime on the path, the node included — the intended
      instance being a dead-imaged forgettable crossed borrow, KG-A's `X1`), the dead wrap is a
      GATED `Env.ExitWrapDRStepAct` (`Env.ExitWrapDRStepG.of_wdrCand_m157A`: (K) gives
      `Env.ExitWrapDRGate`, `Env.ExitWrapDRGate.of_actKept_m157A`, because the gate's good case is
      the plain crossing typing, `Env.DrCrossGoodAt_wdr.of_hasType_m157A`), the walk's W-DR
      outcome (`Env.exitLiveWalk_actWDRCand_m157A`, no row). Left here: no node of `M`'s path
      passes the WRAP test (with its side clauses) nor the W-DR test. Verdict unchanged:
      **UNKNOWN**.
      **Round m189A (ENCL-WRAP): also no zero-crossing fold-field WRAP candidate at any fold on
      `M`'s path** (`hnce`, `Env.FoldEnclWrapCand_m189A`; such a candidate — e.g. a fold above
      `u` whose field type has `⊥` at a structural prefix, the path from there to `u` being
      non-structural, which `Env.ActFoldWrapShape` does not take — is the WRAP outcome
      `Env.exitLiveWalk_enclWrap_m189A`). Verdict unchanged: **UNKNOWN**.
      **Round m233A (round CUR-1 of `reports/bc3-wI-m230.md`): in the current frame, also no (R)
      candidate** (`hncR`, `Env.ActHasCandRAt_m230I`: a node of `M`'s loan-spine path whose
      `⊥`-wrap passes the re-check (R), forgettable — no (K), no P37, which is outer-only). Such a candidate is the
      walk's WRAP outcome (`Env.exitLiveWalk_actCandR_cur_m230I`: the crossed borrows owe no
      kill-step, `Env.WalkViolator.crossed_fksAt_m230I`). Left in the current frame: no
      (R)-passing forgettable node on the path (m230 Checkpoint 4: the congruence-to-`M` shapes
      owe a NORM / LOWER; the source-loan-spine descent, CUR-6, is not in the build). Outer half
      unchanged. Verdict: **UNKNOWN**.
      **Round m256A (E3, the current half through the NORM-ready bridge):** also not, in the
      current frame, a NORM-ready decomposition of `M`'s pin path (`Value.NormReadyAlong`: a fold on
      the path whose field re-checks after the NORM) with a revealable path or `M`'s full form
      (`hnr`): such a state is one cascade NORM, the walk's outcome
      (`Env.exitLiveWalk_normReady_cur_m254A`, the bridge of round m254A, read for any violator).
      The endable descent (`Env.deadGood_arlFuture_m256A`) gives the dead clause of every
      dead-regioned image along the path (m249's outcome A without escapes), so the bad-header
      sub-class of this row is empty at current-frame roots named in `E`; what is left in the
      current frame is the NORM's re-check / readiness itself (a NORM through an activated node, the
      loan-spine crossing, LOWER first), not a header question. Verdict: **UNKNOWN**.
      **Round m335A (R2 of `reports/bc3-wI-m330.md`, SYNC): in the current frame, also not "SYNC
      applies and the post-SYNC state carries an (R) or a W-DR candidate"** (`hnsync`,
      `Env.ActSyncCand_m335A`): when `u` is an activated reserved loan at a structural path of a
      fold field (anchor `none`) reached by the field typing's Subtype-ReservedLoan congruence at
      the image future `F` (with `τ_f`'s erased shape), the ActLOWER `τ_f := F` (content kept,
      `Env.actLower_sync_m335A`) then the activated WRAP (or the gated W-DR) of the post-SYNC
      candidate is the walk's outcome (`Env.exitLiveWalk_syncCand_m335A`; crate KW-AFC, m264I /
      m331C T9: the `⊥`-wrap of `ee`, `Tests/M335AKWAFCScratch.lean`). **R2⁺ (round m335A, gap k of
      `reports/bc3-wI-m334.md` cp. 5): also not "NRAISE of a stale nested folded header strictly
      above `u`, then SYNC with a candidate"** (`hnnraise`, `Env.ActNRaiseSyncCand_m335A`: the
      inner fold's type arguments re-chosen as their image in the outer field, its lifetime
      arguments and fields kept, `Env.nestedRaise_m335A` / `Env.NestedRaiseStep_m334I`, a new
      current-frame cascade kind; outcome `Env.exitLiveWalk_nraiseSync_m335A`; crate KW-AFC-N,
      `Tests/M335AKWAFCNScratch.lean`). Left in the current frame for the fold-above-node shape:
      no post-SYNC (R) / W-DR candidate (the NORM-ready re-test at the post-SYNC state is not
      run), a field typing reaching the node by another rule (Refl: SYNC is the identity;
      ReservedLoan-Left / -Right; a MutableLoan-Right peel), a non-structural field path (a loan
      spine: gap f / R7), an anchored fold (gap e), a future image of another erased shape, more
      than one stale nested header (one NRAISE only) or a nested header whose image changes its
      lifetime arguments; and every case below another activated node (nested, R7). Outer half unchanged:
      SYNC is not an ActLOWER in an outer frame (`sync_outer_fails_closed_m331C`), and the row is
      FALSE-argued there at the BC-accepted variant KW-AF-P (`reports/bc3-wC-m331.md` cp. 5:
      `variant_crossing_fails_closed_m331C` [K], the exhaustion argued) — a prevention (D-A, R6)
      is required. Verdict: **FALSE-argued in an outer frame (KW-AF-P); UNKNOWN in the current
      frame**.
      **Round m339A (R8a / R8b of `reports/bc3-wI-m334.md`, (R-c′) classes A0 and RF): also not an
      ActDEMOTE candidate (`hndemote`, `Env.ActDemoteCand_m339A`, any frame: a holder chain of
      `u`'s content to a live reservation whose current is forgettable and below its promise at `∅`
      and whose de-reservation, content kept, re-checks; in an outer frame with P-DEMOTE's outer
      clauses — outcome `Env.exitLiveWalk_actDemote_m339A`, the live reservations drop) and not a
      WRAP-V candidate over the whole content (`hnwrapv`, `Env.ActWrapVResCand_m339A`, any frame:
      `u` visible, RightForget data at a live region of its stored type — outcome
      `Env.exitLiveWalk_wrapVRes_m339A`; `Env.ExitWrapVStep`'s path fact is relaxed at the wrapped
      node).** Crate KW-RC (m334I, where this row was FALSE at a use in the current frame) satisfies
      both (`Tests/M339AKRCScratch.lean` [K]), so it no longer lands here. Left of (R-c′): class A0
      in an outer frame whose reservation's hard initial lifetimes are neither frozen nor hidden or
      whose strict holder ancestors lose their forgettability (and RF fails); class B (the stored
      future records the reservation: existing candidates / SYNC / D-A); class A+ (activation only
      at a non-empty filter, ARL-LIFT's class: D-RES with the content retargeted — not a cascade
      kind; outer: open); WRAP-V-RL at an invisible `u` (in a fold) or of a strict part of the
      content; plus everything listed above (m335A). Verdict unchanged: **FALSE-argued in an outer
      frame (KW-AF-P); UNKNOWN in the current frame**.
      **Round m356B (R8a′–R8a⁗ of `reports/bc3-wI-m336.md`, (R-c′) class A+): also not an
      ActDEMOTE-H candidate (`hndemoteH`, `Env.ActDemoteHCand_m356B`, any frame: a finite sequence of
      ActHIDE data — each a visible shared loan of `u`'s content, at a loan spine crossing no mutable
      borrow, covered by a LIVE member of its index, `Value.HideSeq_m356B` — after which the ActDEMOTE
      candidate holds; outcome `Env.exitLiveWalk_actDemoteH_m356B`: ActHIDE^k then ActDEMOTE, the live
      reservations drop; ActHIDE, `Env.ActHideStep_m356B`, is the 8th cascade kind).** Crate KOA
      (m336I, where this row was FALSE at a use in an OUTER frame) satisfies it
      (`Tests/M356BKOAScratch.lean` [K]: one hidden loan `'h2` on top of the reservation's current),
      so it no longer lands here; the top-of-current class of A+ is covered in general
      (`Env.actDemoteHCand_of_top_m356B`). Left of (R-c′) class A+: the states where no such hiding
      sequence exists — m336I's UNFILTER (every index read of the activation's re-check is a
      source-side shared-loan subsumption, realized by hiding that loan) is ARGUED, not proved, and
      two sub-shapes are outside the candidate: (a1) a subsumed loan strictly below a mutable borrow
      of the reservation's current (ActHIDE crosses no mutable borrow: the crossing typing is kept,
      `Write.hide_image`, but the cascade kits' crossing obligations for it are not mechanized);
      (a2) a subsumption read inside a STORED type of the current (an activated node's header, a
      folded value's type arguments, a reservation's promise or future) — no value-level loan to
      hide; argued realizable by a header re-choice at the reservation's index (Subtype-Activated-
      ReservedLoan / Subtype-Adt congruence), not mechanized: UNKNOWN, no UNFILTER counter-shape
      found. Also left: A0 / A+ in an
      outer frame failing P-DEMOTE's outer clauses (the reservation's hard initial lifetimes neither
      frozen nor hidden; a strict holder ancestor losing its forgettability) — the outer design;
      class B and everything above. Verdict unchanged: **FALSE-argued in an outer frame (KW-AF-P);
      UNKNOWN in the current frame**. -/
  | rest {Δ : TyVarCtx} {Γ : BC.LftCtx} {E S : String → Prop} {Fz : Finset Lifetime}
      {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ α : Lifetime}
      {τ_p_0 τ_p : BC.Ty} {w : Value}
      (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems}
      {u c : Value} (hπ : π.projs = Q ++ .loan :: P') (hrK : Read root Q u)
      (hpQ : root.PinAlong Q) (hu : u.IsActivatedReserved) (hc : u.childAt .loan = some c)
      (hvc : c.VisibleAlong P')
      (hndir : ¬ ∃ (a : Option Lifetime) (τ_p₁ : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
        P' = [] ∧ root.VisibleAlong Q ∧
        u = .activatedResBorrow a τ_p₁ β τ_f (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
      (hnarl : ¬ ∃ (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime)
        (τ_f : BC.Ty) (γ : Option Lifetime) (v : Value) (R : PathElems),
        u = .activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v) ∧ P' = .loan :: R ∧
        v.StructAlong R ∧ root.VisibleAlong Q)
      (hns : ¬ Env.ActFoldWrapShape D root Q)
      (hnrnf : ¬ Env.ActRNFShape D Δ Γ Ω root Q P' u α τ_p w)
      (hnc : ¬ Env.ActHasCandAt_m150D D Δ Γ Ω π.pos root Q u c P')
      (hncR : ¬ Ω.OutsideCurFrame π → ¬ Env.ActHasCandRAt_m230I D Δ Γ Ω root Q u c P')
      (hncd : ¬ Env.ActHasWDRCandAt_m157A D Δ Γ Ω root Q u c P')
      (hnce : ¬ Env.FoldEnclWrapCand_m189A D root π.projs)
      (hnr : ¬ (¬ Ω.OutsideCurFrame π ∧
        root.NormReadyAlong D Δ (Env.hctx Γ Ω) (fun _ => True) π.projs
          (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧
        (root.RevealableAlong π.projs ∨ BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p)))
      (hnsync : ¬ Ω.OutsideCurFrame π → ¬ Env.ActSyncCand_m335A D Δ Γ Ω π.pos root Q u c P')
      (hnnraise : ¬ Ω.OutsideCurFrame π → ¬ Env.ActNRaiseSyncCand_m335A D Δ Γ Ω π.pos root Q u c P')
      (hndemote : ¬ Env.ActDemoteCand_m339A D Δ Γ Ω π.pos root Q u c)
      (hnwrapv : ¬ Env.ActWrapVResCand_m339A D Δ Γ Ω π.pos root Q u c)
      (hndemoteH : ¬ Env.ActDemoteHCand_m356B D Δ Γ Ω π.pos root Q u c) :
      Env.ActOtherOpen D (Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w)

/-- The single residue of ACT-OTHER's labelled rows (`Env.ActOtherOpen`). -/
theorem Env.ActOtherOpen.residue_TODO {D : BC.DeclCtx} {p : Prop} (h : Env.ActOtherOpen D p) :
    p := by
  sorry

/-- **Candidate ⇒ walk outcome** (round m150D, plan P4 of `reports/bc3-wD-m147.md`, the first
    mechanized slice of `Env.ActOtherOpen.rest`): a violator `M` at the loan-spine path `P'` of the
    content `c` of the activated node `u` read at `Q` (a pin path), and a candidate on a prefix of
    `P'` (`Env.ActHasCandAt_m150D`; the deepest one is taken, `Env.ActHasCandAt_m150D.deepest`).
    The `⊥`-wrap of the candidate's node `n` is an `Env.ExitWrapStepAct` in the kept form
    (`Env.ExitWrapStepAct.of_cand_m150D`; the measure: `M` is held by `n` off a `⊥`, below it on
    the loan spine) with its fresh kill-steps (`Env.fksFresh_actWrapKept_m150D`): the walk's WRAP
    outcome with `Ω₁ = Ω`. Any wrap on `M`'s path makes `M`'s position non-pinnable (m147 3.4). -/
theorem Env.exitLiveWalk_actCand_m150D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems}
    {u c : Value} (hπ : π.projs = Q ++ .loan :: P') (hrK : Read root Q u)
    (hpQ : root.PinAlong Q) (hc : u.childAt .loan = some c) (hlsp : c.LoanSpineAlong false P')
    (hcd : Env.ActHasCandAt_m150D D Δ Γ Ω π.pos root Q u c P') :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨P, S', τ_s, n, τ_b, c', hPS, hs, hcand, hside, -⟩ := hcd.deepest
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
  have hcand₀ := hcand
  obtain ⟨-, hrc, hwP, -, -, -, -, hkT⟩ := hcand₀
  /- the measure: `M` is held by `n` at `S'`, along the loan spine -/
  have hrM := hv.read
  rw [hπ, hPS] at hrM
  have hrcM : Read c (P ++ S') (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := by
    obtain ⟨y, hy, hyr⟩ := hrM.split
    cases Read.det hy hrK
    obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hyr
    rw [hc] at hc₁
    cases hc₁
    exact hcr
  obtain ⟨n₁, hn₁, hnM⟩ := hrcM.split
  cases Read.det hn₁ hrc
  rw [hPS] at hlsp
  have hnS : n.FoldedSpineAlong S' :=
    Value.LoanSpineAlong.foldedSpine S' (Value.LoanSpineAlong.read_suffix P hlsp hrc)
  have hstep := Env.ExitWrapStepAct.of_cand_m150D hwf hv.inv.hiddenWf hv.get
    (Value.PinAlong.foldedSpine Q hpQ) hrK hwK hs hc hcand hside
    ⟨S', ℓ, α₀, some α, τ_p_0, τ_p, w, hnM, hnS.bot_not_mem', hnS.noVml⟩
  obtain ⟨-, -, -, -, -, hhid, hanc, -⟩ := Env.ExitWrapStep.facts hv.inv.toCore hv.pre (.inl hstep)
  have hfr := Env.fksFresh_actWrapKept_m150D
    (fun _ _ _ _ _ _ _ hx => Env.FksAt.of_fks2_arlShapes hv.inv.frozenKillSteps2 hx) hhid hanc
    hv.get hrK hwK hs hc hrc hwP hkT
  exact ⟨Ω, .refl, fun _ h => h,
    .inr (.inr (.inl ⟨Env.FksFresh.refl D Δ Γ Ω, _, .inl hstep, hfr⟩))⟩

/-- **W-DR candidate ⇒ walk outcome** (round m157A, the W-DR twin of
    `Env.exitLiveWalk_actCand_m150D`): a violator `M` at the loan-spine path `P'` of the content
    `c` of the activated node `u` read at `Q` (a pin path), and a W-DR candidate on a prefix of
    `P'` (`Env.ActHasWDRCandAt_m157A`). The dead wrap of the candidate's node `n` is a gated
    `Env.ExitWrapDRStepAct` (`Env.ExitWrapDRStepG.of_wdrCand_m157A`; the measure: `M` is held by
    `n` off a `⊥`, below it on the loan spine): the walk's sixth outcome with `Ω₁ = Ω`. -/
theorem Env.exitLiveWalk_actWDRCand_m157A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems}
    {u c : Value} (hπ : π.projs = Q ++ .loan :: P') (hrK : Read root Q u)
    (hpQ : root.PinAlong Q) (hc : u.childAt .loan = some c) (hlsp : c.LoanSpineAlong false P')
    (hcd : Env.ActHasWDRCandAt_m157A D Δ Γ Ω root Q u c P') :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨P, S', τ_s, n, d, c', hPS, hs, hcand⟩ := hcd
  obtain ⟨out, hwK⟩ := read_write_exists hrK (u.actSet c')
  have hcand₀ := hcand
  obtain ⟨-, hrc, -⟩ := hcand₀
  /- the measure: `M` is held by `n` at `S'`, along the loan spine -/
  have hrM := hv.read
  rw [hπ, hPS] at hrM
  have hrcM : Read c (P ++ S') (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) := by
    obtain ⟨y, hy, hyr⟩ := hrM.split
    cases Read.det hy hrK
    obtain ⟨c₁, hc₁, hcr⟩ := Read.cons_iff.mp hyr
    rw [hc] at hc₁
    cases hc₁
    exact hcr
  obtain ⟨n₁, hn₁, hnM⟩ := hrcM.split
  cases Read.det hn₁ hrc
  rw [hPS] at hlsp
  have hnS : n.FoldedSpineAlong S' :=
    Value.LoanSpineAlong.foldedSpine S' (Value.LoanSpineAlong.read_suffix P hlsp hrc)
  have hg := Env.ExitWrapDRStepG.of_wdrCand_m157A hv.inv hv.get
    (Value.PinAlong.foldedSpine Q hpQ) hrK hwK hs hc hcand
    ⟨S', ℓ, α₀, some α, τ_p_0, τ_p, w, hnM, hnS.bot_not_mem', hnS.noVml⟩
  exact ⟨Ω, .refl, fun _ h => h,
    .inr (.inr (.inr (.inr (.inr ⟨Env.FksFresh.refl D Δ Γ Ω, _, hg.1, .inl hg.2⟩))))⟩

/-- **CUR-2 (round m233A, plan CUR-2 of `reports/bc3-wI-m230.md`): the in-fold `⊥` at a prefix
    below a crossed borrow, current frame** — the current-frame half of row
    `Env.ActOtherOpen.rnfWrapOther` (i). The descent of the activated reserved loan's re-check
    meets a node judgement `N ≤ ⊥ A` at the prefix `P₁` of `M`'s structural path `R`
    (`Env.RnfBotCross_m52A`, with its rebuild through the target's loan layers). The topmost mutable
    borrow `Z` of `v` at or below `P₁` on `R` (`M` itself when none is crossed there,
    `Env.arl_topmostCross` otherwise) is wrapped: `N[Z := ⊥ Z] ≤ ⊥ A` and `Z` is forgettable
    (`BC.SubtypeTF.botNode_replaceBot_m230I`), the rebuild gives the re-check (R) of the whole
    loan, so the wrap is a current-frame (R) candidate (`Env.ActWrapCandR_m230I`) and the walk's
    WRAP outcome (`Env.exitLiveWalk_actCandR_cur_m230I`: the borrows crossed above `Z` owe no
    kill-step in the current frame). -/
theorem Env.exitLiveWalk_rnfBotCrossCur_m233A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String}
    {root : Value} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q R : PathElems}
    {a : Option Lifetime} {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (hπ : π.projs = Q ++ .loan :: .loan :: R) (hpQ : root.PinAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hcur : ¬ Ω.OutsideCurFrame π)
    (hbc : Env.RnfBotCross_m52A D Δ Γ Ω root Q β τ_f γ v R) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨P₁, P₂, N, A, Α', hP, hσN, hNA, hrb, -⟩ := hbc
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hhw : Env.HiddenWf Γ Ω := hv.inv.hiddenWf
  have hget := hv.get
  have hQs : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpQ
  have hrr := hv.read
  rw [hπ] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrK
  obtain ⟨c₁, hc₁, hr₁⟩ := Read.cons_iff.mp hmr
  simp only [Value.childAt, Option.some.injEq] at hc₁
  subst hc₁
  obtain ⟨c₂, hc₂, hrM⟩ := Read.cons_iff.mp hr₁
  simp only [Value.childAt, Option.some.injEq] at hc₂
  subst hc₂
  /- the topmost mutable borrow `Z` at or below the `⊥` prefix -/
  obtain ⟨R_Z, S_Z, Q₁, ℓZ, β₀Z, βZ, σ0Z, σZ, uZ, hRZ, hrZ, hPZ, hmin⟩ :
      ∃ (R_Z S_Z : PathElems) (Q₁ : BC.PathElems) (ℓZ : LoanId) (β₀Z : Lifetime)
        (βZ : Option Lifetime) (σ0Z σZ : BC.Ty) (uZ : Value),
        R = R_Z ++ S_Z ∧ Read v R_Z (.mutBorrow ℓZ β₀Z βZ σ0Z σZ uZ) ∧
        PathElems.toBCS R_Z = P₁ ++ Q₁ ∧
        ∀ Q₁' Q₂' (b : Option BC.LftVar) p c, Q₁ = Q₁' ++ .deref :: Q₂' →
          BC.Ty.StructAt v.toBC (P₁ ++ Q₁') (.mutBorrow b p c) → False := by
    by_cases hb : ∃ (Q₁ Q₂ : BC.PathElems) (b : Option BC.LftVar) (p c : BC.Ty),
        P₂ = Q₁ ++ .deref :: Q₂ ∧ BC.Ty.StructAt v.toBC (P₁ ++ Q₁) (.mutBorrow b p c)
    · exact Env.arl_topmostCross hR hrM hP hb
    · exact ⟨R, [], P₂, ℓ, α₀, some α, τ_p_0, τ_p, w, by simp, hrM, hP,
        fun Q₁' Q₂' b p c hQ hs => hb ⟨Q₁', Q₂', b, p, c, hQ, hs⟩⟩
  have hRZ' : v.StructAlong R_Z := (Value.StructAlong.split_fw (hRZ ▸ hR) hrZ).1
  obtain ⟨v', hwv⟩ := read_write_exists hrZ
    (.bot (some (.mutBorrow ℓZ β₀Z βZ σ0Z σZ uZ)) (Value.mutBorrow ℓZ β₀Z βZ σ0Z σZ uZ).toBC)
  obtain ⟨-, -, hwfv, -, hσR, hrep, hwM⟩ :=
    Env.arlWrapM_recheckInputs hwfL hget hQs hrK hRZ' hrZ hwv
  simp only [Value.toBC] at hrep hwM
  rw [hPZ] at hσR hrep
  obtain ⟨N₁, hσN₁, hNM⟩ := BC.Ty.StructAt.split_arlShapes hσR
  cases hσN.det hσN₁
  obtain ⟨N₀, N', hrep₁, hrep₂⟩ := BC.Ty.ReplaceAt.split_arlShapes hrep
  cases hσN.det (BC.Ty.ReplaceAt.structAt_crw hrep₁)
  have hwfN := hσN.wellFormed hwfv
  obtain ⟨hnew, Α₁, ins₁, hfZ⟩ := BC.SubtypeTF.botNode_replaceBot_m230I hD hwfN hNM hrep₂
    (fun Q₁' Q₂' b p c hQ hs => hmin Q₁' Q₂' b p c hQ (BC.Ty.StructAt.append_arlShapes hσN hs)) hNA
  have hre := hrb _ _ hrep₁ hnew
  obtain ⟨-, -, -, -, -, hforg⟩ := Env.arlWrapM_pack hwfL hhw hget hQs hrK hRZ' hrZ hwv hfZ
  have hcand : Env.ActWrapCandR_m230I D Δ Γ Ω root Q (.fakeMutLoan γ v)
      (.mutLoan β τ_f) (.loan :: R_Z) (.mutBorrow ℓZ β₀Z βZ σ0Z σZ uZ)
      (Value.mutBorrow ℓZ β₀Z βZ σ0Z σZ uZ).toBC (.fakeMutLoan γ v') :=
    ⟨Value.StructAlong.loanSpine R_Z hRZ', Read.cons_iff.mpr ⟨v, rfl, hrZ⟩,
      .fakeMutLoan rfl rfl rfl hwv, hforg, by unfold CompatType; exact .reflOld rfl,
      by simpa only [Value.toBC] using hwM,
      by simpa only [Value.toBC, BC.LftVar.monadLift_eq_ofOpt] using hre.toSubtype⟩
  exact Env.exitLiveWalk_actCandR_cur_m230I hv (Q := Q) (P' := .loan :: R)
    (by rw [hπ]) hrK hpQ rfl (Value.StructAlong.loanSpine R hR) hcur
    (by rw [hRZ]; rfl) rfl hcand

/-- **Walk branch (c): the last hidden node is an activated node, outside the closed and the
    visible-loan shapes**: an activated reserved borrow above a non-empty spine or at a hidden
    path (not `Env.exitLiveWalkNorm_actDirect`'s visible direct content), or an activated reserved
    loan at a hidden path (inside a fold), with a content other than a fake mutable loan, or with a
    non-structural path to `M`. (A visible activated reserved loan in an outer frame is branch
    (b), `Env.exitLiveWalk_arlVisible`.)

    TODO(selfref) KI-d, residue **ACT-OTHER** (round 12: the fold-field WRAP above `u`, shape
    `Env.ActFoldWrapShape`, is split off and mechanized). Sub-cases and verdicts:
    * activated reserved borrow, non-direct (a non-empty loan spine below its content, or a
      hidden path): TRUE-argued — ActNORM through `u` (`Env.activatedBorrow_region_dead`'s
      argument along the spine, `Env.ActNormStep`), missing the spine's fresh kill-steps
      (`Env.ActNormStep.crossTracked` under the spine premise, UNKNOWN when the spine crosses a
      mutable borrow);
    * activated reserved loan inside a fold (`u` not visible): by the fold's field typing at
      `M`'s image `D_M` (`reports/bc3-inv-exitlive-outer.md` §3.3): `⊥` in `D_M` at a prefix of
      `u`'s structural path in the last fold's field (crate EO3) is mechanized
      (`Env.exitLiveWalk_actFoldWrap`, excluded here by `hns`); a `⊥` reached through a
      non-structural path or across a crossed mutable borrow (also a `⊥` of the activated
      node's own image only, e.g. `τ_f`'s): UNKNOWN, as FOLDED-OTHER's corresponding items;
      `b` hidden off the path (crate EO1): ActLOWER then ActNORM,
      TRUE-argued; `b` dead with a non-`Forget` parameter / nested / outer fold: residue R-NF,
      UNKNOWN (the `exitLive_arlOther_TODO` shape inside a fold);
    * content other than `FML`, or a non-structural path to `M` (shared / fake loans, `RL`
      nodes on the path): UNKNOWN, the loan-spine crossing (R27.12 F2).

    Round m33 (`reports/bc3-w4-m33.md`): the rows are labelled in `Env.ActOtherOpen` (one
    residue, `Env.ActOtherOpen.residue_TODO`). The R-NF shape (`Env.ActRNFShape`: an in-fold
    activated reserved loan whose future-type image of `M` is tied in `Γ^Ω` with a dead region) is
    split off and narrowed like ARL-OTHER: a good image header gives, by the tie
    (`HasType.full_of_deadClause`), the full form (`rnfNorm`: the in-fold ActNORM, TRUE-argued,
    mechanization) or `M`'s forgettability and compatibility, which WRAP-DRs `M` in the fold
    (`Env.exitLiveWalk_rnfWrapDR`) when the image is structural in `τ_f` and the re-check of `u`
    is not RightForget at a live `β` (otherwise `rnfWrapOther`); a bad header is `rnfBad`
    (`hbad`, the bad-header class at the image). The rest is `rest`.
    Round m35 (`reports/bc3-w4-m35.md`): the full form ActNORMs `M` in the fold
    (`Env.exitLiveWalk_rnfNorm`) when the image is structural in `τ_f`, `R` crosses no mutable
    borrow and the re-check of `u` is not RightForget at a live `β`; an image reached through
    loan layers or an ADT field is ActNORMed / WRAP-DR'd in the fold
    (`Env.exitLiveWalk_rnfLayered`) when the descent of `u`'s re-check finds the tie's image.
    Round m52A (`reports/bc3-wA-m52.md`): that descent runs in the fold
    (`Env.exitLiveWalk_rnfDescent_m52A`; the visible node-judgement handlers read only the folded
    spine): its Subtype-Bot and Dead-Right outcomes are WRAP / WRAP-DR, the tie's image
    ActNORM / WRAP-DR; the rest is `rnfNorm` / `rnfWrapOther`.
    Round m53A (`reports/bc3-wA-m53.md`): the R-NF tie is read at the descent's image
    (`Env.RnfTieAgree_m53A`), which removes the ADT-fork slices of both rows. -/
theorem Env.exitLiveWalk_actOther_res {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems}
    {u c : Value} (hπ : π.projs = Q ++ .loan :: P') (hrK : Read root Q u)
    (hpQ : root.PinAlong Q) (hu : u.IsActivatedReserved) (hc : u.childAt .loan = some c)
    (hvc : c.VisibleAlong P')
    (hndir : ¬ ∃ (a : Option Lifetime) (τ_p₁ : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
      P' = [] ∧ root.VisibleAlong Q ∧
      u = .activatedResBorrow a τ_p₁ β τ_f (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
    (hnarl : ¬ ∃ (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime)
      (τ_f : BC.Ty) (γ : Option Lifetime) (v : Value) (R : PathElems),
      u = .activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v) ∧ P' = .loan :: R ∧
      v.StructAlong R ∧ root.VisibleAlong Q)
    (hns : ¬ Env.ActFoldWrapShape D root Q) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  by_cases hsh : Env.ActRNFShape D Δ Γ Ω root Q P' u α τ_p w
  swap
  · /- round m150D: a candidate on a prefix of `P'` (m147's shared producer) is a WRAP outcome;
       the row `rest` is left with "no candidate" -/
    by_cases hcd : Env.ActHasCandAt_m150D D Δ Γ Ω π.pos root Q u c P'
    · exact Env.exitLiveWalk_actCand_m150D hv hπ hrK hpQ hc (Value.VisibleAlong.loanSpine P' hvc)
        hcd
    by_cases hcdr : Env.ActHasWDRCandAt_m157A D Δ Γ Ω root Q u c P'
    · exact Env.exitLiveWalk_actWDRCand_m157A hv hπ hrK hpQ hc
        (Value.VisibleAlong.loanSpine P' hvc) hcdr
    /- round m189A: a zero-crossing fold-field WRAP candidate at a fold on `M`'s path -/
    by_cases hce : Env.FoldEnclWrapCand_m189A D root π.projs
    · exact Env.exitLiveWalk_enclWrap_m189A hv hce
    /- round m233A (CUR-1): in the current frame an (R) candidate is a WRAP outcome -/
    by_cases hcR : ¬ Ω.OutsideCurFrame π ∧ Env.ActHasCandRAt_m230I D Δ Γ Ω root Q u c P'
    · obtain ⟨hcur, P, S₁, τ_s, n, τ_b, c', hPS, hs, hcand⟩ := hcR
      exact Env.exitLiveWalk_actCandR_cur_m230I hv hπ hrK hpQ hc
        (Value.VisibleAlong.loanSpine P' hvc) hcur hPS hs hcand
    /- round m256A (E3): in the current frame a NORM-ready decomposition is the bridge's NORM -/
    by_cases hnr : ¬ Ω.OutsideCurFrame π ∧
        root.NormReadyAlong D Δ (Env.hctx Γ Ω) (fun _ => True) π.projs
          (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧
        (root.RevealableAlong π.projs ∨ BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p)
    · exact Env.exitLiveWalk_normReady_cur_m254A hv hnr.1 hnr.2.1 hnr.2.2
    /- round m335A (R2): in the current frame, SYNC then the post-SYNC (R) / W-DR candidate -/
    by_cases hsy : ¬ Ω.OutsideCurFrame π ∧ Env.ActSyncCand_m335A D Δ Γ Ω π.pos root Q u c P'
    · exact Env.exitLiveWalk_syncCand_m335A hv hπ hrK hpQ hc (Value.VisibleAlong.loanSpine P' hvc)
        hsy.1 hsy.2
    /- round m335A (R2⁺): in the current frame, NRAISE of a stale nested header, then SYNC -/
    by_cases hnra : ¬ Ω.OutsideCurFrame π ∧
        Env.ActNRaiseSyncCand_m335A D Δ Γ Ω π.pos root Q u c P'
    · exact Env.exitLiveWalk_nraiseSync_m335A hv hπ hrK hpQ hc
        (Value.VisibleAlong.loanSpine P' hvc) hnra.1 hnra.2
    /- round m339A (R8a, class A0 of (R-c′)): ActDEMOTE of a live reservation held by `u`'s
       content, any frame -/
    by_cases hdm : Env.ActDemoteCand_m339A D Δ Γ Ω π.pos root Q u c
    · exact Env.exitLiveWalk_actDemote_m339A hv hrK hpQ hc hdm
    /- round m356B (R8a′–R8a⁗, class A+ of (R-c′)): ActHIDE of the subsumed shared loan on top
       of the reservation's current, then ActDEMOTE, any frame -/
    by_cases hdmh : Env.ActDemoteHCand_m356B D Δ Γ Ω π.pos root Q u c
    · exact Env.exitLiveWalk_actDemoteH_m356B hv hrK hpQ hc hdmh
    /- round m339A (R8b, class RF of (R-c′)): WRAP-V over the whole content, any frame -/
    by_cases hwvr : Env.ActWrapVResCand_m339A D Δ Γ Ω π.pos root Q u c
    · exact Env.exitLiveWalk_wrapVRes_m339A hv hπ hrK hc (Value.VisibleAlong.loanSpine P' hvc) hwvr
    · exact Env.ActOtherOpen.residue_TODO
        (.rest hv hπ hrK hpQ hu hc hvc hndir hnarl hns hsh hcd (fun hcur h => hcR ⟨hcur, h⟩)
          hcdr hce hnr (fun hcur h => hsy ⟨hcur, h⟩) (fun hcur h => hnra ⟨hcur, h⟩) hdm hwvr
          hdmh)
  obtain ⟨a, τ_p₁, τ_c₁, β, τ_f, γ, v, R, b, τ'_p, τ'_c, img, Α', hu', hP', hR, hnvis, hst, himg,
    hsub, hfree, hb, hagree⟩ := id hsh
  by_cases hcp : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ τ'_c τ'_p
  · have hfilt := Env.filterLe_hiddenUnprot_dead hv.inv.hiddenWf hv.view_hidden
      hv.view_unprot hfree
    subst hu' hP'
    rcases HasType.full_of_deadClause hsub hfilt hcp with hfull | ⟨hf, hcm⟩
    · by_cases hcr : ∃ (R₁ S : PathElems) (ℓ' : LoanId) (β₀ : Lifetime) (β' : Option Lifetime)
          (σ_0 σ : BC.Ty) (u : Value),
          R = R₁ ++ S ∧ S ≠ [] ∧ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)
      · /- round m233A (CUR-3): a crossing is left to the row in an outer frame only; in the
           current frame the crossed borrows owe no kill-step -/
        by_cases hout : Ω.OutsideCurFrame π
        · exact Env.ActOtherOpen.residue_TODO
            (.rnfNorm hv hπ hpQ hrK hR hnvis hst himg hsub hfree hb hfull (.inl ⟨hout, hcr⟩))
        by_cases hst' : BC.Ty.StructAt τ_f (PathElems.toBCS R) img
        · by_cases hrf : Env.ArlTopRFLive D Δ Γ Ω root Q β τ_f γ v
          · /- round m350B (R3): the in-fold WRAP-V-TOP, current frame -/
            exact Env.exitLiveWalk_rnfTopV_m350B hv hπ hpQ hrK hR hout hrf
          exact Env.exitLiveWalk_rnfNorm hv hπ hpQ hrK hR (.inr hout) hst' himg hsub hfree hb hfull
            hrf
        rcases Env.exitLiveWalk_rnfDescent_m52A hv hπ hpQ hrK hR (.of_cur hout) hagree hsub hfree hb
            (.inl ⟨hfull, .inr hout⟩) with hout' | hrf | hbc
        · exact hout'
        · /- round m350B (R3): the in-fold WRAP-V-IN / -TOP, current frame -/
          exact Env.exitLiveWalk_rnfRFV_m350B hv hπ hpQ hrK hR hout hrf
        · exact Env.exitLiveWalk_rnfBotCrossCur_m233A hv hπ hpQ hrK hR hout hbc
      have hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
          ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u) :=
        fun R₁ S hR₁ hS ℓ' β₀ β' σ_0 σ u hr => hcr ⟨R₁, S, ℓ', β₀, β', σ_0, σ, u, hR₁, hS, hr⟩
      by_cases hst' : BC.Ty.StructAt τ_f (PathElems.toBCS R) img
      · by_cases hrf : Env.ArlTopRFLive D Δ Γ Ω root Q β τ_f γ v
        · /- round m350B (R3): the in-fold WRAP-V-TOP in the current frame -/
          by_cases hout : Ω.OutsideCurFrame π
          · by_cases hO : root.FoldAbove_m350B Q ∧
                ∀ ρ₀, β = some ρ₀ → ρ₀ ∈ Γ.frozen ∨ ρ₀ ∈ Ω.hidden
            · exact Env.exitLiveWalk_rnfTopVO_m350B hv hπ hpQ hrK hR hO hrf
            · exact Env.ActOtherOpen.residue_TODO
                (.rnfNorm hv hπ hpQ hrK hR hnvis hst himg hsub hfree hb hfull
                  (.inr (.inl ⟨hout, hrf, hO⟩)))
          · exact Env.exitLiveWalk_rnfTopV_m350B hv hπ hpQ hrK hR hout hrf
        exact Env.exitLiveWalk_rnfNorm hv hπ hpQ hrK hR (.inl hnc) hst' himg hsub hfree hb hfull hrf
      rcases Env.exitLiveWalk_rnfDescent_m52A hv hπ hpQ hrK hR (.of_noCross (.inl hnc)) hagree hsub hfree hb
          (.inl ⟨hfull, .inl hnc⟩) with
          hout | hrf | ⟨-, -, -, -, -, -, -, -, -, R₁, S, ℓ', β₀, β', σ_0, σ, u, hR₁, hS, hcr', -⟩
      · exact hout
      · /- round m350B (R3): the in-fold WRAP-V-IN / -TOP in the current frame -/
        by_cases hout : Ω.OutsideCurFrame π
        · by_cases hO : root.FoldAbove_m350B Q ∧ Env.RnfRFLiveFH_m350B D Δ Γ Ω root Q β τ_f γ v R
          · exact Env.exitLiveWalk_rnfRFVO_m350B hv hπ hpQ hrK hR ⟨hO.1, hnc, hO.2⟩
          · exact Env.ActOtherOpen.residue_TODO
              (.rnfNorm hv hπ hpQ hrK hR hnvis hst himg hsub hfree hb hfull
                (.inr (.inr ⟨hout, hst', hnc, hrf, hO⟩)))
        · exact Env.exitLiveWalk_rnfRFV_m350B hv hπ hpQ hrK hR hout hrf
      · exact (hnc R₁ S hR₁ hS ℓ' β₀ β' σ_0 σ u hcr').elim
    /- round m280A: an outer-frame W-DR at the violator's binding failing its gate, with a mutable
       borrow crossed on `R` (the former row `Env.ExitWrapDROpen.ungated` at its use) -/
    by_cases hU : ¬ Value.NoMbCross_m280A v R ∧ Env.WdrUngatedOuter_m280A D Δ Γ Ω π
    · exact Env.ActOtherOpen.residue_TODO
        (.rnfWrapOther hv hπ hpQ hrK hR hnvis hst himg hf hcm hb (.inr (.inr (.inr hU))))
    by_cases hst' : BC.Ty.StructAt τ_f (PathElems.toBCS R) img
    · by_cases hrf : Env.ArlTopRFLive D Δ Γ Ω root Q β τ_f γ v
      · /- round m350B (R3): the in-fold WRAP-V-TOP in the current frame -/
        by_cases hout : Ω.OutsideCurFrame π
        · by_cases hO : root.FoldAbove_m350B Q ∧
              ∀ ρ₀, β = some ρ₀ → ρ₀ ∈ Γ.frozen ∨ ρ₀ ∈ Ω.hidden
          · exact Env.exitLiveWalk_rnfTopVO_m350B hv hπ hpQ hrK hR hO hrf
          · exact Env.ActOtherOpen.residue_TODO
              (.rnfWrapOther hv hπ hpQ hrK hR hnvis hst himg hf hcm hb
                (.inr (.inl ⟨hout, hrf, hO⟩)))
        · exact Env.exitLiveWalk_rnfTopV_m350B hv hπ hpQ hrK hR hout hrf
      exact Env.exitLiveWalk_rnfWrapDR hv hπ hpQ hrK hR (.of_not hU) hst' himg hf hcm hb hrf
    rcases Env.exitLiveWalk_rnfDescent_m52A hv hπ hpQ hrK hR (.of_not hU) hagree hsub hfree hb
        (.inr ⟨hf, hcm⟩) with hout | hrf | hbc
    · exact hout
    · /- round m350B (R3): the in-fold WRAP-V-IN / -TOP in the current frame -/
      by_cases hout : Ω.OutsideCurFrame π
      · by_cases hO : root.FoldAbove_m350B Q ∧ Value.NoMbCross_m280A v R ∧
            Env.RnfRFLiveFH_m350B D Δ Γ Ω root Q β τ_f γ v R
        · exact Env.exitLiveWalk_rnfRFVO_m350B hv hπ hpQ hrK hR hO
        · exact Env.ActOtherOpen.residue_TODO
            (.rnfWrapOther hv hπ hpQ hrK hR hnvis hst himg hf hcm hb
              (.inr (.inr (.inl ⟨hout, hst', hrf, hO⟩))))
      · exact Env.exitLiveWalk_rnfRFV_m350B hv hπ hpQ hrK hR hout hrf
    · /- round m233A (CUR-2): in the current frame the `⊥` prefix's topmost borrow is wrapped -/
      by_cases hout : Ω.OutsideCurFrame π
      · exact Env.ActOtherOpen.residue_TODO
          (.rnfWrapOther hv hπ hpQ hrK hR hnvis hst himg hf hcm hb (.inl ⟨hout, hst', hbc⟩))
      · exact Env.exitLiveWalk_rnfBotCrossCur_m233A hv hπ hpQ hrK hR hout hbc
  · /- round m256A (E3): at a current-frame root named in `E` the image's clause holds -/
    by_cases hcE : ¬ Ω.OutsideCurFrame π ∧ E x
    · obtain ⟨hcur, hE⟩ := hcE
      have hlt : π.pos < Ω.curFrame.bindings.length := Nat.lt_of_not_le hcur
      have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
        simpa only [Env.consAnonList_nil] using hv.inv.core.wellFormedAndLive
      have hcurget : Ω.curFrame.bindings[π.pos]? = some (.named x, root) := by
        have hget := hv.get
        rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_left hlt] at hget
        exact hget
      have hendr : root.toBC.Endable D Δ.toBC Γ := by
        apply hv.endable x root.toBC _ hE
        simp only [Env.toBC, bindingsToBC]
        exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hcurget, rfl⟩
      subst hu'
      exact absurd (Env.arlImgClause_m256A hwfL hv.inv.hiddenWf hv.get hendr hpQ hrK hst himg hb)
        hcp
    · exact Env.ActOtherOpen.residue_TODO
        (.rnfBad hv hπ hrK hpQ hu' hP' hR hnvis hst himg hsub hfree hb hcp
          (by
            by_cases hout : Ω.OutsideCurFrame π
            · exact .inl hout
            · exact .inr fun hE => hcE ⟨hout, hE⟩))

/-- **Walk branch (c), the fold-field WRAP above an activated node** (crate EO3, B21 TRUE part;
    `reports/bc3-inv-exitlive-outer.md` §3.2, §5.2): in `Env.ActFoldWrapShape`, the node `c₀` at
    `P₁` in the last fold's field — the activated node `u` itself when `R₂ = []` (no hard initial
    lifetime), otherwise a structural node above it — is wrapped (`Env.exitLiveWalk_foldWrapAt`).
    Its BC forgettability is that of Subtype-Bot's premises at its image whichever rule the field
    typing uses to reach the `⊥` (for a reserved-loan type, Subtype-ReservedLoan-Left included:
    `BC.SubtypeTF.bot_premises`). -/
theorem Env.exitLiveWalk_actFoldWrap {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems}
    {u : Value} (hπ : π.projs = Q ++ .loan :: P') (hrK : Read root Q u)
    (hpQ : root.PinAlong Q) (hu : u.IsActivatedReserved) (hsh : Env.ActFoldWrapShape D root Q) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  obtain ⟨Q_K, k, P₁, R₂, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, c, T_d, A, rfl, hrKK, hk, hR, hnc,
    hT, hk', hτR⟩ := hsh
  have hπ' : π.projs = Q_K ++ .field k :: (P₁ ++ (R₂ ++ .loan :: P')) := by
    rw [hπ]
    simp
  have hpK : root.PinAlong Q_K := Value.PinAlong.prefix hpQ
  have hrr := hv.read
  rw [hπ'] at hrr
  obtain ⟨m, hm, hmr⟩ := hrr.split
  obtain rfl := Read.det hm hrKK
  obtain ⟨c₁, hc₁, hrM⟩ := Read.cons_iff.mp hmr
  have hc₁' : vs[k]? = some c₁ := by simpa [Value.childAt] using hc₁
  rw [hk] at hc₁'
  cases hc₁'
  obtain ⟨c₀, hrc₀, hc₀M⟩ := hrM.split
  obtain ⟨hR₁, -⟩ := Value.StructAlong.split_fw hR hrc₀
  have hhi₀ : c₀.hardInitLfts = ∅ := by
    by_cases hR₂ : R₂ = []
    · subst hR₂
      have hrc : Read c (P₁ ++ []) u := by
        obtain ⟨m', hm', hmr'⟩ := hrK.split
        obtain rfl := Read.det hm' hrKK
        obtain ⟨c₂, hc₂, hr₂⟩ := Read.cons_iff.mp hmr'
        have hc₂' : vs[k]? = some c₂ := by simpa [Value.childAt] using hc₂
        rw [hk] at hc₂'
        cases hc₂'
        exact hr₂
      simp only [List.append_nil] at hrc
      obtain rfl := Read.det hrc₀ hrc
      unfold Value.IsActivatedReserved at hu
      split at hu
      · simp [Value.hardInitLfts]
      · simp [Value.hardInitLfts]
      · exact hu.elim
    · exact Value.StructAlong.hardInit_strict P₁ hR hR₂ hrc₀
  have hbP₂ : PathElem.bot ∉ R₂ ++ .loan :: P' := by
    have hb := hv.pinAlong.bot_not_mem
    rw [hπ'] at hb
    intro hm₂
    exact hb (by simp [hm₂])
  have hvP₂ : c₀.NoVmlAlong (R₂ ++ .loan :: P') := by
    have h := hv.pinAlong.noVml
    rw [hπ'] at h
    have hrc₀' : Read root (Q_K ++ .field k :: P₁) c₀ :=
      hrKK.append (Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hk, hrc₀⟩)
    exact Value.NoVmlAlong.drop (by simpa using h) hrc₀'
  exact Env.exitLiveWalk_foldWrapAt hv hrKK hpK hk hR₁ hnc hrc₀ hc₀M hbP₂ hvP₂ hhi₀ hT hk' hτR

/-- **Walk branch (c): the last hidden node is an activated node, outside the closed and the
    visible-loan shapes** (dispatch): the fold-field WRAP above it (`Env.ActFoldWrapShape`, crate
    EO3) is `Env.exitLiveWalk_actFoldWrap`; the rest is the residue
    `Env.exitLiveWalk_actOther_res` (ACT-OTHER). -/
theorem Env.exitLiveWalk_actOther {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E S : String → Prop} {Fz : Finset Lifetime} {Ω : Env} {π : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w) {Q P' : PathElems}
    {u c : Value} (hπ : π.projs = Q ++ .loan :: P') (hrK : Read root Q u)
    (hpQ : root.PinAlong Q) (hu : u.IsActivatedReserved) (hc : u.childAt .loan = some c)
    (hvc : c.VisibleAlong P')
    (hndir : ¬ ∃ (a : Option Lifetime) (τ_p₁ : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
      P' = [] ∧ root.VisibleAlong Q ∧
      u = .activatedResBorrow a τ_p₁ β τ_f (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
    (hnarl : ¬ ∃ (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime)
      (τ_f : BC.Ty) (γ : Option Lifetime) (v : Value) (R : PathElems),
      u = .activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v) ∧ P' = .loan :: R ∧
      v.StructAlong R ∧ root.VisibleAlong Q) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  by_cases hsh : Env.ActFoldWrapShape D root Q
  · exact Env.exitLiveWalk_actFoldWrap hv hπ hrK hpQ hu hsh
  · exact Env.exitLiveWalk_actOther_res hv hπ hrK hpQ hu hc hvc hndir hnarl hsh

/-- **WRAP-DR at the borrow directly below a visible activated reserved borrow** (W-DR,
    `reports/bc3-atk-fnorm.md` (e); closes #35 of `reports/bc3-inv-deadright.md`, formerly the
    residue `Env.exitLive_directDeadRight_residue`, FALSE in reachable states, CEX-N): when the
    content `M` of `u = ARB(a, τ_p₁, β, τ_f, M)` is related to `u`'s stored type
    `&β mut (τ_f | τ_p₁)` only by Subtype-MutableBorrow-Dead-Right (`hodr`), `M` is rewritten into
    `DMB(β, τ_f, τ_f, τ_p₁, τ_p₁, some M)` (`Env.ExitWrapDRStepAct.of_node`): `β` dead, `M`
    forgettable and compatible (`BC.SubtypeTF.DeadRightAlongF.node`), and the new content's BC view
    is the stored type itself (Subtype-Refl). -/
theorem Env.ExitWrapDRStepAct.of_arbDirect {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariantPending D Δ Γ Ω) {i : Nat} {x : String} {root : Value}
    (hget : Ω.bindings[i]? = some (.named x, root)) {Q : PathElems} {a β : Option Lifetime}
    {τ_p₁ τ_f : BC.Ty} {ℓ : LoanId} {α₀ α : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hvis : root.VisibleAlong Q)
    (hrK : Read root Q (.activatedResBorrow a τ_p₁ β τ_f (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)))
    (hodr : BC.SubtypeTF.OnlyDeadRight D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (some α) β τ_p w.toBC τ_f τ_p₁)
    (hcf : ¬ Ω.curFrame.bindings.length ≤ i → Env.CrossNonSubj_m230I Γ Ω ⟨i, Q ++ [.loan]⟩) :
    ∃ out, Env.ExitWrapDRStepAct D Δ Γ Ω (Ω.update i out) ∧
      Env.ExitWrapDRGate D Δ Γ Ω (Ω.update i out) := by
  have hwfL : Env.WellFormedAndLive D Δ Γ Ω := by
    simpa only [Env.consAnonList_nil] using hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwfL.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hQs : root.FoldedSpineAlong Q :=
    Value.PinAlong.foldedSpine Q (Value.PinAlong.of_visibleAlong hvis)
  have hwfK := Value.WellFormed.read_at_spine hrK (hwfL.bindingsWf _ hmem) hQs
  have hwfK₀ := hwfK
  obtain ⟨hbw, hwfc, hty⟩ := hwfK₀
  have hwfσ : (Value.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w).toBC.WellFormed D Δ.toBC :=
    (hwfc.weak hD).toBCWF
  have htf := BC.Subtype.toTransFree hD hwfσ hty
  simp only [Value.toBC] at htf hwfσ
  obtain ⟨hfB, hcomp⟩ := BC.SubtypeTF.DeadRightAlongF.node hwfσ htf hodr
  obtain ⟨hpf, hwp, hwf, -, hβc⟩ := BC.Ty.WellFormed.resBorrow_iff.mp hbw
  have hwT : (BC.Ty.mutBorrow β τ_f τ_p₁).WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hpf.symm, hwf, hwp, hβc⟩
  have halK : (Value.activatedResBorrow a τ_p₁ β τ_f
      (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)).AllValidLifetimes (Env.hctx Γ Ω) :=
    (hwfL.allLive_read_hctx (EnvRead.base (π := ⟨i, []⟩) hl (.base rfl rfl))).read hrK
  obtain ⟨-, hβv, -, hpv, hfv⟩ := halK
  have hvT : (BC.Ty.mutBorrow β τ_f τ_p₁).ValidLifetimes (Env.hctx Γ Ω) :=
    BC.Ty.ValidLifetimes_mutBorrow.mpr
      ⟨by simpa only [BC.LftVar.monadLift_eq_ofOpt] using BC.LftValidV_ofOpt.mpr hβv, hfv, hpv⟩
  refine Exists.imp (fun _ h => ⟨h.1, h.2 (Value.NoMbCross_m280A.nil _)⟩)
    (Env.ExitWrapDRStepAct.of_node hwfL hinv.hiddenWf hget hQs
    hrK rfl rfl hwfK
    (by simpa only [Value.alphaAt] using hwfc) (P := []) trivial (.base rfl rfl)
    (fun P' S y hPS hy => by
      obtain ⟨rfl, -⟩ := List.append_eq_nil_iff.mp hPS.symm
      cases Read.det hy (.base rfl rfl)
      simp [Value.hardInitLfts])
    (by simpa only [Value.alphaAt, Value.toBC] using hfB) hodr.1
    (by simpa only [Value.toBC] using hcomp) hwT hvT
    (fun c' hw => by
      obtain rfl := Write.det hw (.base rfl rfl)
      simp only [Value.toBC]
      exact .reflOld rfl) hcf)

/-- **The region walk of a live step** (design v17 R16.1 (★), R16.5, R17.1–R17.4,
    R24.3; `reports/bc3-assess-r16h.md` §3, `reports/bc3-assess-r165.md`; KI-d: R27.13 §1 item 1,
    R27.14, R27.11.1, `reports/bc3-inv-exitlive-outer.md`), from a given violator `M₀`
    (pinnable for `α₀`, hidden unprotected view, `α₀` unprotected, not visible:
    `Env.exitLive_violator`). The outcome is "dead at a pin path, or wrapped": a cascade
    (`Env.ExitCascadeStep`: LOWER dead ↦ `∅`, NORM, ActNORM, ActLOWER, P-DEMOTE) that leaves some
    violator dead and invisible at its pin path (then PINned), possibly followed by a terminal
    WRAP (`Env.ExitWrapStep`) that puts it below a `⊥`. Take a violator `M` (possibly `M₀`) with
    no live reborrow through it still to pin (R17.4: such a reborrow `B` is itself a violator, so
    take `B` first; the borrow dependencies are acyclic). `M` is not visible, so its pin path (a
    folded spine) crosses a folded value or an activated reserved node.
    - **No activated node between the last fold `K` and `M`**: the rest of the path is a loan
      spine. R17.1's case analysis: a visible live bound protects `α₀` (`Env.prot_of_liveLe`); a
      hidden bound hidden by a fold on the path blocks pinning (`Value.PinnableAlong.not_hiding_le`,
      `Env.hidden_le_chain`); a dead or `∅` bound (B) is LOWERed (dead ↦ `∅`,
      `Env.LowerStepAtDepthF`), then `M` is NORMed (`Env.NormStepAtDepthF`); a `⊥` region prefix
      (A) is a fold-field WRAP (`Env.WrapStepAtDepthF.of_foldBot`, terminal). A reserved loan with
      a current crossed on the spine is first demoted (P-DEMOTE, `Env.DemoteStepAtDepthF`, from
      `Value.demote_of_fieldTyping`) when no crossed borrow's promise records it; otherwise
      P-RELAX re-types the nested folded headers first (the fold pass, w2; not an exit-cascade
      step: residue **R-RLREC/P-RELAX**, `reports/bc3-inv-rlrec.md`).
    - **An activated reserved borrow `u` after the last fold** (take `u` innermost): `M`'s region
      `b` in `u`'s stored type is dead or `∅` (`Env.activatedBorrow_region_dead`) and `M` is NORMed
      through `u` (`Env.ActNormStep`); closed when `u` is at a visible path and `M` its content
      (`Env.exitLiveWalkNorm_actDirect`).
    - **An activated reserved loan `u`** (R27.13 §1 item 1, `reports/bc3-inv-exitlive-arl.md`):
      a `⊥` of `u`'s future type at `M`'s image gives the terminal WRAP
      (`Env.ActWrapStep.of_arlBot_outcome`, `of_arlBot_liveP`); a dead or `∅` region `b` gives
      ActNORM, with `M`'s full form from BC's `endable` of the root (`hend`,
      `Env.endable_arl_future`, `HasType.full_of_endable_deadRegion`); `u` inside a fold with `b`
      hidden off the path (crate EO1) is ActLOWERed first (`Env.ActLowerStep`: `τ_f`'s region at
      `M` set to `∅`), then ActNORMed; a `⊥` of the fold's header at `M` (crate EO3) is the
      fold-field WRAP of `u` itself (`Env.WrapStepAtDepthF.of_foldBot_arl`).

    The fresh kill-steps (`Env.FksFresh`, the borrows whose content's BC view the cascade or the
    WRAP moved, and the wrapped ones) are re-derived from the dead or `∅` bound of the walk, from
    the WRAP's crossing facts (`Env.ActWrapStep.crossTracked_img`) and, below a `⊥`, from the
    source's forms. At `M` itself, when `M₀`'s pin path is revealable, FKS v2's revealable clause
    gives the full form (`Env.fksAt_normed_revealable`, used by `Env.exitLiveWalkFrom`).
    Mechanized: the dispatch by the last hidden node of the pin path; closed:
    `Env.exitLiveWalkNorm_actDirect`, and the ARL dead-region sub-case under `hadr`
    (`Env.exitLiveWalk_arlDead`). The branches are the named obligations `Env.exitLiveWalk_folded`
    (pin path / fold WRAP / Demote), `Env.exitLiveWalk_arlVisible` (closed dispatch, any frame:
    live region vacuous, `hadr`; residues `Env.exitLiveWalk_arlNonStruct`,
    `Env.exitLiveWalk_arlNormFull`, `Env.exitLive_arlOther_TODO`,
    WRAP-V) and `Env.exitLiveWalk_actOther`
    (the other activated nodes). -/
theorem Env.exitLiveWalkNorm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} (Ω : Env)
    (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    {E : String → Prop} (hend : Env.ExitEndable D Δ Γ E Ω)
    (hdead : Env.ExitDeadPinned Γ Ω) (hod : Env.ExitOuterDeadPinned Γ Ω)
    {π : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hrr : Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
    (hpa : root.PinAlong π.projs)
    (hal : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs)
    (hα₀ : α₀ ∈ Ω.hidden) (hα : α ∈ Ω.hidden) (hαp : α ∉ Env.prot Γ Ω)
    (hα₀p : α₀ ∉ Env.prot Γ Ω) (hnv : ¬ root.VisibleAlong π.projs)
    {S : String → Prop} (hadr : Env.ArlDeadRegionProtOn S Γ Ω) (htop : Env.ExitLiveTop Γ Ω π)
    {Fz : Finset Lifetime} (hfz : ∀ a ∈ Fz, a ∈ Ω.hidden → a ∈ Env.prot Γ Ω)
    (hopf : Env.OuterProtForms D Δ Γ Ω) (hosv : Env.OuterStructViews_m146D Γ Ω)
    (hca : Env.CurAnchHard_m205B Γ E Ω) (hmb : Env.OuterMbSyn_m353I Γ Ω) :
    Env.WalkOutcome D Δ Γ Ω π x root ℓ α₀ τ_p_0 τ_p w := by
  have hv : Env.WalkViolator D Δ Γ E S Fz Ω π x root ℓ α₀ α τ_p_0 τ_p w :=
    ⟨hinv, hpre, hend, hdead, hod, hget, hrr, hpa, hal, hα₀, hα, hαp, hα₀p, hnv, hadr, htop, hfz,
      hopf, hosv, hca, hmb⟩
  by_cases hdir : ∃ (Q : PathElems) (a : Option Lifetime) (τ_p₁ : BC.Ty) (β : Option Lifetime)
      (τ_f : BC.Ty), π.projs = Q ++ [.loan] ∧ root.VisibleAlong Q ∧
      Read root Q (.activatedResBorrow a τ_p₁ β τ_f (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
  · obtain ⟨Q, a, τ_p₁, β, τ_f, hπ, hvis, hrK⟩ := hdir
    by_cases hodr : BC.SubtypeTF.OnlyDeadRight D Δ.toBC (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (some α) β τ_p w.toBC τ_f τ_p₁
    · obtain ⟨out, hstep, hgate⟩ := Env.ExitWrapDRStepAct.of_arbDirect hinv hget hvis hrK hodr
        (hv.crossNonSubjCur_m233A (S₁ := []) (by rw [hπ]; simp))
      exact Env.walkOutcome_wdr hinv (.inl hstep) fun _ => hgate
    obtain ⟨Ω₁, hch, hkeep, hrev, h⟩ :=
      Env.exitLiveWalkNorm_actDirect Ω hinv hget hπ hvis hrK hα hαp (fun h => absurd h hodr)
        (Env.fullForm_revealable_m105A hinv hget hrr (by
          rw [hπ]
          exact (Read.revealableAlong_append hrK [.loan]).mpr
            ⟨hvis.revealable, by simp [Value.RevealableAlong]⟩) hal hα₀ hα₀p hnv)
        (hv.crossNonSubjCur_m233A (S₁ := []) (by rw [hπ]; simp))
    exact ⟨Ω₁, hch, hkeep, .inl ⟨hrev, h⟩⟩
  · /- The rest of the walk, by the last hidden node of the pin path (`Value.PinAlong.lastHidden`,
       `Value.pinChildAt_hidden`): a folded value (branch (a)), an activated reserved loan at a
       visible path (any frame) in the `of_arlBot` shape (branch (b)), any other activated node
       (branch (c)). -/
    obtain ⟨Q, e, P', u, c, hπ, hrQ, hpQ, hpc, hvn, hvc⟩ :=
      Value.PinAlong.lastHidden π.projs hpa hnv
    rcases Value.pinChildAt_hidden hpc hvn with
      ⟨T, n, hdr, τs, vs, ηs, ζ, φ, k, rfl, rfl, hk⟩ | ⟨hu, rfl, hc⟩
    · exact Env.exitLiveWalk_folded hv hπ hrQ hpQ hk hvc
    · by_cases harl : ∃ (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime)
          (τ_f : BC.Ty) (γ : Option Lifetime) (v : Value) (R : PathElems),
          u = .activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v) ∧ P' = .loan :: R ∧
          v.StructAlong R ∧ root.VisibleAlong Q
      · obtain ⟨a, τ_p₁, τ_c₁, β, τ_f, γ, v, R, rfl, rfl, hR, hvis⟩ := harl
        exact Env.exitLiveWalk_arlVisible hv hπ hvis hrQ hR
      · refine Env.exitLiveWalk_actOther hv hπ hrQ hpQ hu hc hvc ?_ harl
        rintro ⟨a, τ_p₁, β, τ_f, rfl, hvis, rfl⟩
        exact hdir ⟨Q, a, τ_p₁, β, τ_f, by rw [hπ], hvis, hrQ⟩

/-- **The region walk of a live step, from a given violator** (design v17 R16.1 (★), R16.5,
    R17.1–R17.4, R24.3; KI-d): the walk of `Env.exitLiveWalkNorm`. When it NORMs `M₀` itself at a
    revealable pin path, the fresh kill-steps at `M₀` are FKS v2's full form at the start
    (`Env.fksAt_normed_revealable`), the positions being kept along the cascade
    (`Env.exitCascade_pos`). -/
theorem Env.exitLiveWalkFrom {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} (Ω : Env)
    (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    {E : String → Prop} (hend : Env.ExitEndable D Δ Γ E Ω)
    (hdead : Env.ExitDeadPinned Γ Ω) (hod : Env.ExitOuterDeadPinned Γ Ω)
    {π : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hrr : Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
    (hpa : root.PinAlong π.projs)
    (hal : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs)
    (hα₀ : α₀ ∈ Ω.hidden) (hα : α ∈ Ω.hidden) (hαp : α ∉ Env.prot Γ Ω)
    (hα₀p : α₀ ∉ Env.prot Γ Ω) (hnv : ¬ root.VisibleAlong π.projs)
    {S : String → Prop} (hadr : Env.ArlDeadRegionProtOn S Γ Ω) (htop : Env.ExitLiveTop Γ Ω π)
    {Fz : Finset Lifetime} (hfz : ∀ a ∈ Fz, a ∈ Ω.hidden → a ∈ Env.prot Γ Ω)
    (hopf : Env.OuterProtForms D Δ Γ Ω) (hosv : Env.OuterStructViews_m146D Γ Ω)
    (hca : Env.CurAnchHard_m205B Γ E Ω) (hmb : Env.OuterMbSyn_m353I Γ Ω) :
    ∃ Ω₁, Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁ ∧
      Env.FksFresh D Δ Γ Ω Ω₁ ∧
      (∀ S, Env.ArlDeadRegionProtOn S Γ Ω → Env.ArlDeadRegionProtOn S Γ Ω₁) ∧
      ((∃ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
        (τ_p_0 τ_p : BC.Ty) (v_c : Value),
        Ω₁.bindings[π.pos]? = some (.named x, root) ∧
        Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) ∧ root.PinAlong π.projs ∧
        ¬ root.VisibleAlong π.projs ∧
        ((α₀ ∈ Ω₁.hidden ∧ α₀ ∉ Env.prot Γ Ω₁ ∧ ¬ Ω₁.InsideFoldedHidingChain π α₀) ∨
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω₁) ∅ v_c.toBC τ_p)) ∨
        (∃ Ω₂, Env.ExitWrapStep D Δ Γ Ω₁ Ω₂ ∧ Env.FksFresh D Δ Γ Ω₁ Ω₂) ∨
        Ω₁.rlTrueCount < Ω.rlTrueCount ∨ (∃ Ω₂, Env.ExitWrapVStep D Δ Γ Ω₁ Ω₂) ∨
        ∃ Ω₂, Env.ExitWrapDRStepG D Δ Γ Ω₁ Ω₂) := by
  obtain ⟨Ω₁, hch, hkeep, ⟨hrev, root₁, v_c, hget₁, hrr₁, hpa₁, hnv₁, hto, hfr⟩ | ⟨hfr, h⟩ |
      ⟨hfr, h⟩ | ⟨hfr, h⟩ | ⟨hfr, h⟩ | ⟨hfr, h⟩⟩ :=
    Env.exitLiveWalkNorm Ω hinv hpre hend hdead hod hget hrr hpa hal hα₀ hα hαp hα₀p hnv hadr htop
      hfz hopf hosv hca hmb
  · obtain ⟨hpos, -, -⟩ := Env.exitCascade_pos hch hinv.toCore hpre
    have hP : Env.prot Γ Ω₁ = Env.prot Γ Ω :=
      Env.prot_congr_perm rfl fun q => by rw [hpos.anchors]
    have hch₁ : ∀ a, Env.chain Ω₁ a = Env.chain Ω a :=
      Env.chain_congr_perm (fun z => by rw [hpos.hidden]) fun q => by rw [hpos.anchors]
    have hx₁ : ¬ Ω₁.InsideFoldedHidingChain π α₀ := fun hi =>
      Value.PinnableAlong.not_insideFoldedHidingChain hget hal
        (Env.InsideFoldedHidingChain.transport (fun η hη => (hch₁ α₀) ▸ hη)
          (hpos.hideBack π) hi)
    refine ⟨Ω₁, hch, fun q ℓ' β₀ β σ_0 σ u hq hnk => ?_, hkeep, .inl ⟨π, x, root₁, ℓ, α₀,
      τ_p_0, τ_p, v_c, hget₁, hrr₁, hpa₁, hnv₁, .inl ⟨hpos.hidden ▸ hα₀, hP ▸ hα₀p, hx₁⟩⟩⟩
    by_cases hqπ : q = π
    · subst hqπ
      have hl₁ : Ω₁.lookup q.pos = some root₁ := by simp [Env.lookup, hget₁]
      have he := hq.det (.base hl₁ hrr₁)
      simp only [Value.mutBorrow.injEq] at he
      obtain ⟨-, rfl, rfl, -, rfl, rfl⟩ := he
      exact Env.fksAt_normed_revealable hinv hpos hget hrr hrev hal hα₀ hα₀p hnv hto
    · exact hfr q ℓ' β₀ β σ_0 σ u hqπ hq hnk
  · exact ⟨Ω₁, hch, hfr, hkeep, .inl h⟩
  · exact ⟨Ω₁, hch, hfr, hkeep, .inr (.inl h)⟩
  · exact ⟨Ω₁, hch, hfr, hkeep, .inr (.inr (.inl h))⟩
  · exact ⟨Ω₁, hch, hfr, hkeep, .inr (.inr (.inr (.inl h)))⟩
  · exact ⟨Ω₁, hch, hfr, hkeep, .inr (.inr (.inr (.inr h)))⟩

/-- **The region walk of a live step** (design v17 R16.1 (★), R16.5, R17.1–R17.4, R24.3; KI-d):
    from the violator of `Env.exitLive_violator`, the cascade of `Env.exitLiveWalkFrom`, with the
    W-DR outcome (`Env.ExitWrapDRStep`, round m3). -/
theorem Env.exitLiveWalkDR {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} (Ω : Env)
    (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    {E : String → Prop} (hend : Env.ExitEndable D Δ Γ E Ω)
    (hdead : Env.ExitDeadPinned Γ Ω) (hod : Env.ExitOuterDeadPinned Γ Ω)
    (hstar : ¬ Env.ExitLiveHiddenViewAll Γ Ω)
    {S : String → Prop} (hadr : Env.ArlDeadRegionProtOn S Γ Ω)
    {Fz : Finset Lifetime} (hfz : ∀ a ∈ Fz, a ∈ Ω.hidden → a ∈ Env.prot Γ Ω)
    (hopf : Env.OuterProtForms D Δ Γ Ω) (hosv : Env.OuterStructViews_m146D Γ Ω)
    (hca : Env.CurAnchHard_m205B Γ E Ω) (hmb : Env.OuterMbSyn_m353I Γ Ω) :
    ∃ Ω₁, Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁ ∧
      Env.FksFresh D Δ Γ Ω Ω₁ ∧
      (∀ S, Env.ArlDeadRegionProtOn S Γ Ω → Env.ArlDeadRegionProtOn S Γ Ω₁) ∧
      ((∃ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
        (τ_p_0 τ_p : BC.Ty) (v_c : Value),
        Ω₁.bindings[π.pos]? = some (.named x, root) ∧
        Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) ∧ root.PinAlong π.projs ∧
        ¬ root.VisibleAlong π.projs ∧
        ((α₀ ∈ Ω₁.hidden ∧ α₀ ∉ Env.prot Γ Ω₁ ∧ ¬ Ω₁.InsideFoldedHidingChain π α₀) ∨
          BC.Subtype D Δ.toBC (Env.hctx Γ Ω₁) ∅ v_c.toBC τ_p)) ∨
        (∃ Ω₂, Env.ExitWrapStep D Δ Γ Ω₁ Ω₂ ∧ Env.FksFresh D Δ Γ Ω₁ Ω₂) ∨
        Ω₁.rlTrueCount < Ω.rlTrueCount ∨ (∃ Ω₂, Env.ExitWrapVStep D Δ Γ Ω₁ Ω₂) ∨
        ∃ Ω₂, Env.ExitWrapDRStepG D Δ Γ Ω₁ Ω₂) := by
  obtain ⟨π, x, root, ℓ, α₀, α, τ_p_0, τ_p, w, hget, hrr, hpa, hal, hα₀, hα, hαp, hα₀p, hnv,
    htop⟩ := Env.exitLive_violator hinv hstar
  exact Env.exitLiveWalkFrom Ω hinv hpre hend hdead hod hget hrr hpa hal hα₀ hα hαp hα₀p hnv hadr
    htop hfz hopf hosv hca hmb

/-- **The terminal WRAP keeps `sim_inv` with pins pending, given its fresh kill-steps**
    (`Env.ExitWrapStep.facts` for everything but `frozen_kill_steps`, and
    `Env.FrozenKillStepsHeld2.botWrite` for FKS v2, hence v1), and the End-exit kit
    (`Env.ExitKit.exitWrapStep`). -/
theorem Env.exitWrap_simInvariantPending {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.ExitWrapStep D Δ Γ Ω Ω')
    (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (hfr : Env.FksFresh D Δ Γ Ω Ω') :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantPending D Δ Γ Ω' ∧ Env.EndPinPremises D Δ Γ Ω' ∧
      Ω'.toBC = Ω.toBC ∧ Call.FrameTransport Ω.outFrames Ω'.outFrames ∧ Ω'.hidden = Ω.hidden ∧
      Ω'.anchors = Ω.anchors ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω' ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w)) ∧
      Ω'.openMbCount < Ω.openMbCount ∧ (Env.ExitKit D Δ Γ Ω → Env.ExitKit D Δ Γ Ω') := by
  obtain ⟨hr, hcore, hpre', hto, hft, hhid, hanc, hvar, hom, π, x, root, c, τ_b, Α, hget, hrc,
    hw, hf, hcwf, hcb, -⟩ := h.facts hinv.toCore hpre
  have h2 : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω' :=
    Env.FrozenKillStepsHeld2.botWrite hinv.frozenKillSteps2.real hrc hw hcb hhid hanc hfr
  exact ⟨hr, hcore.toPending h2.1.v1 (.ofReal h2), hpre', hto, hft, hhid, hanc, hvar, hom,
    fun hk => hk.exitWrapStep hinv.toCore hpre h⟩

/-- **The cascade of a live step exists** (design v17 R16.1 (★), R16.5, R17.1–R17.4, R24.3;
    KI-d): the region walk (`Env.exitLiveWalk`); the cascade keeps `sim_inv` with pins pending
    given its fresh kill-steps (`Env.exitCascade_simInvariantPending`), and everything else
    (`Env.exitCascade_chain`); a terminal WRAP likewise (`Env.exitWrap_simInvariantPending`),
    and removes a mutable borrow. -/
theorem Env.exitLiveCascade {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    Env.ExitLiveCascade D Δ Γ := by
  intro E S Ω hinv hpre hend hdead hod hstar hadr hopf hosv hca hmb
  obtain ⟨Ω₁, hch, hfr, hkeep, hM⟩ := Env.exitLiveWalkDR Ω hinv hpre hend hdead hod hstar hadr
    (Fz := ∅) (fun _ h => absurd h (Finset.notMem_empty _)) hopf hosv hca hmb
  obtain ⟨hr, hinv₁, hpre₁, hto, hft, hhid, hanc, hvar, hom⟩ :=
    Env.exitCascade_simInvariantPending hch hinv hpre hfr
  have hD := hinv.core.wellFormedAndLive.declsWf
  have hrl := Env.exitCascade_rlTrueCount_le hD hch
  rcases hM with hM | ⟨Ω₂, hw, hfr₂⟩ | hlt
  · exact ⟨Ω₁, hr, hinv₁, hpre₁, hto, hft, hhid, hanc ▸ List.Perm.refl _,
      fun hx => ⟨_, hvar hx⟩, hom.le, fun hk => hk.exitCascade hD hch, hrl, hkeep, .inl hM⟩
  · obtain ⟨hr₂, hinv₂, hpre₂, hto₂, hft₂, hhid₂, hanc₂, hvar₂, hom₂, hk₂⟩ :=
      Env.exitWrap_simInvariantPending hw hinv₁ hpre₁ hfr₂
    obtain ⟨-, -, -, -, -, hhidw, hancw, -, -, π, x, root, c, τ_b, Α, hget, hrw, hww, -, -, -,
      -⟩ := hw.facts hinv₁.toCore hpre₁
    have hrl₂ : Ω₂.rlTrueCount = Ω₁.rlTrueCount := EnvWrite.rlTrueCount_wrap hrw hww
    have hAn : ∀ p, p ∈ Ω₂.anchors ↔ p ∈ Ω₁.anchors := fun p => by rw [hancw]
    refine ⟨Ω₂, hr.trans hr₂, hinv₂, hpre₂, hto₂.trans hto, hft.trans hft₂, hhid₂.trans hhid,
      (hanc₂.trans hanc) ▸ List.Perm.refl _, fun hx => ?_, by omega,
      fun hk => hk₂ (hk.exitCascade hD hch), by omega,
      fun S' h => (hkeep S' h).of_write hrw hww (fun _ => rfl)
        (fun _ _ _ _ _ _ he => by cases he) (hww.hctx_eq hrw (by simp [Value.folds])) hhidw
        (Env.prot_congr_perm rfl hAn), .inr (.inl (by omega))⟩
    obtain ⟨ρ', hρ'⟩ := hvar₂ hx
    exact ⟨ρ', hvar hρ'⟩
  · rcases hlt with hlt | ⟨Ω₂, hwv⟩ | ⟨Ω₂, hwd⟩
    · exact ⟨Ω₁, hr, hinv₁, hpre₁, hto, hft, hhid, hanc ▸ List.Perm.refl _,
        fun hx => ⟨_, hvar hx⟩, hom.le, fun hk => hk.exitCascade hD hch, hrl, hkeep,
        .inr (.inr hlt)⟩
    swap
    · -- WRAP-DR (W-DR): `Env.ExitWrapDRStep.facts` and the measure
      obtain ⟨hr₂, hinv₂, hpre₂, hto₂, hft₂, hhid₂, hanc₂, hvar₂, hk₂, hkeep₂, -, -⟩ :=
        hwd.1.facts hinv₁ hpre₁ hwd.2
      obtain ⟨hom₂, hrl₂⟩ := hwd.1.measure
      refine ⟨Ω₂, hr.trans hr₂, hinv₂, hpre₂, hto₂.trans hto, hft.trans hft₂, hhid₂.trans hhid,
        (hanc₂.trans hanc) ▸ List.Perm.refl _, fun hx => ?_, by omega,
        fun hk => hk₂ (hk.exitCascade hD hch), by omega, fun S' h => hkeep₂ S' (hkeep S' h),
        .inr (.inl (by omega))⟩
      obtain ⟨ρ', hρ'⟩ := hvar₂ hx
      exact ⟨ρ', hvar hρ'⟩
    · -- WRAP-V (R27.35 §2): `Env.ExitWrapVStep.facts` and the measure
      obtain ⟨hr₂, hinv₂, hpre₂, hto₂, hft₂, hhid₂, hanc₂, hvar₂, hk₂, hkeep₂, -, -⟩ :=
        hwv.facts hinv₁ hpre₁
      have hom₂ := hwv.openMbCount_lt
      have hrl₂ := hwv.rlTrueCount_eq
      refine ⟨Ω₂, hr.trans hr₂, hinv₂, hpre₂, hto₂.trans hto, hft.trans hft₂, hhid₂.trans hhid,
        (hanc₂.trans hanc) ▸ List.Perm.refl _, fun hx => ?_, by omega,
        fun hk => hk₂ (hk.exitCascade hD hch), by omega, fun S' h => hkeep₂ S' (hkeep S' h),
        .inr (.inl (by omega))⟩
      obtain ⟨ρ', hρ'⟩ := hvar₂ hx
      exact ⟨ρ', hvar hρ'⟩

/-- **`no_dead_bad_header_cur` from `Env.ExitEndable`** (`Env.NoDeadBadHeaderCur.of_endable` for
    the roots named in `E` only): a header-ful dead borrow of a root named in `E` has its form
    (`Env.deadHeaderForm_of_endable`) or is in the residue (`Env.PinHeaderResidue`); the forms of
    the residue and of the roots not named in `E` are the hypothesis `hres`. -/
theorem Env.NoDeadBadHeaderCur.of_exitEndable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω : Env} {ad : Bool} (hD : D.WellFormed)
    (hbw : ∀ p ∈ Ω.bindings, p.2.WellFormed D Δ (Env.hctx Γ Ω) ∅ ad)
    (hhw : Env.HiddenWf Γ Ω) (hend : Env.ExitEndable D Δ Γ E Ω)
    (hres : Env.DeadHeaderFormsOn D Δ Γ
      (fun π x => π.pos < Ω.curFrame.bindings.length ∧ (¬ E x ∨ Env.PinHeaderResidue D Ω π)) Ω) :
    Env.NoDeadBadHeaderCur D Δ Γ Ω := by
  intro π_b x u ℓ α₀ τ_p_0 τ_p w β P C hget hlt hr hh
  by_cases hE : E x
  · have hcurget : Ω.curFrame.bindings[π_b.pos]? = some (.named x, u) := by
      rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_left hlt] at hget
      exact hget
    have hendr : u.toBC.Endable D Δ.toBC Γ := by
      apply hend x u.toBC _ hE
      simp only [Env.toBC, bindingsToBC]
      exact List.mem_filterMap.mpr ⟨_, List.mem_of_getElem? hcurget, rfl⟩
    rcases Env.deadHeaderForm_of_endable hD hbw hhw hget hendr hr hh with hf | hresid
    · exact hf
    · exact hres π_b x u ℓ α₀ τ_p_0 τ_p w β P C hget ⟨hlt, .inr hresid⟩ hr hh
  · exact hres π_b x u ℓ α₀ τ_p_0 τ_p w β P C hget ⟨hlt, .inl hE⟩ hr hh

/-- **The live step of P-NP at the End exit exists, in every frame** (design v17 R16.1 (★),
    R16.5, R17.1–R17.5; KI-d): the cascade (`Env.exitLiveCascade`), then, when it left a dead
    invisible borrow, its PIN (`Env.exitLivePin`), which removes a mutable borrow; a cascade ended
    by a WRAP has already removed one. -/
theorem Env.exitLiveStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    Env.ExitLiveStep D Δ Γ := by
  intro E S Ω hinv hpre hend hdead hod hstar hadr hopf hosv hca hmb
  obtain ⟨Ω₁, hr₁, hinv₁, hpre₁, hto₁, hft₁, hhid₁, hanc₁, hvar₁, hom₁, hk₁, hrl₁, hkeep₁,
    hM⟩ := Env.exitLiveCascade E S Ω hinv hpre hend hdead hod hstar hadr hopf hosv hca hmb
  rcases hM with ⟨π, x, root, ℓ, α₀, τ_p_0, τ_p, v_c, hget, hrr, hpa, hnv, hpin⟩ | hlt |
    hlt
  · obtain ⟨Ω₂, hr₂, hinv₂, hpre₂, hto₂, hft₂, hhid₂, hanc₂, hvar₂, hom₂, hK₂, -⟩ :=
      Env.exitLivePin hinv₁ hpre₁ hget hrr hpa hnv hpin
    have hrl₂ : Ω₂.rlTrueCount = Ω₁.rlTrueCount :=
      hK₂ _ (Env.rlTrueCount_pinStable Γ Ω₁.rlTrueCount) rfl
    exact ⟨Ω₂, hr₁.trans hr₂, hinv₂, hpre₂, hto₂.trans hto₁, hft₁.trans hft₂,
      hhid₂.trans hhid₁, hanc₂.trans hanc₁, fun hx => hvar₁ (hvar₂ hx),
      Env.WalkLt.of_om (by omega) (by omega),
      fun hk => hK₂ _ (Env.ExitKit.pinStable D Δ Γ) (hk₁ hk),
      fun S' h => hK₂ _ (Env.ArlDeadRegionProtOn.pinStable S' Γ) (hkeep₁ S' h)⟩
  · exact ⟨Ω₁, hr₁, hinv₁, hpre₁, hto₁, hft₁, hhid₁, hanc₁, hvar₁, Env.WalkLt.of_om hrl₁ hlt,
      hk₁, hkeep₁⟩
  · exact ⟨Ω₁, hr₁, hinv₁, hpre₁, hto₁, hft₁, hhid₁, hanc₁, hvar₁, Env.WalkLt.of_rl hlt, hk₁,
      hkeep₁⟩

/-- **`outer_prot_forms` from the carried outer forms** (R-PDF-OUT, the `KillCarry` `outer`-field
    route, `reports/bc3-w3-r20.md` §4): the depth-`1` outer forms `Env.OuterFormsF`, typed in the
    thawed hidden extension (`thaw` only forgets the frozen set, so the two extensions are
    equivalent) with an escape `F ⊆ Γ.frozen`, give `Env.OuterProtForms`:
    a subject of the latter is not frozen-reached, so it is not in the escape
    (`Env.reach_subset_frz`). -/
theorem Env.OuterProtForms.of_outerFormsF {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {F : Finset Lifetime} (hhw : Env.HiddenWf Γ Ω) (hF : F ⊆ Γ.frozen)
    (h : Env.OuterFormsF D Δ (Env.hctx Γ.thaw Ω) F 1 Ω) : Env.OuterProtForms D Δ Γ Ω := by
  intro π ℓ α₀ τ_p_0 τ_p w hr hex hout _ hh _ hfz
  rcases h π ℓ α₀ τ_p_0 τ_p w (Env.depth_of_outsideCurFrame hr hout) hr hex
      (List.mem_toFinset.mp hh) with ht | hesc
  · have hthaw : BC.Ctx.Le Γ.thaw Γ := ⟨fun _ hc => .assum hc, fun _ hx => .dead rfl hx⟩
    exact HasType.mono (Env.hctx_le_mono hthaw hhw.not_live hhw.not_live) ht
  · exfalso
    apply hfz
    rcases Finset.mem_union.mp hesc with h₁ | h₁
    · exact Finset.mem_union_left _ (hF h₁)
    · exact Finset.mem_union_right _ (Env.reach_subset_frz hF h₁)

/-- **The invariant kit at the End exit** (R-PDF-OUT by the `outer`-field route): `pmb_anchors_hidden`
    and `phi_fold_exists` from the exit form `Env.ExitKit`, and `outer_prot_forms` from the carried
    outer forms (`Env.OuterProtForms.of_outerFormsF`). Used by the End exit pass
    (`end_pins_exit_carry_of`, `Env.KillCarry.endPinsExitOF`). -/
theorem Env.ExitKit.toSimKitH_of_outerForms {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {F : Finset Lifetime} (hinv : Env.SimInvariantPending D Δ Γ Ω)
    (hk : Env.ExitKit D Δ Γ Ω) (hF : F ⊆ Γ.frozen)
    (hof : Env.OuterFormsF D Δ (Env.hctx Γ.thaw Ω) F 1 Ω) : Env.SimKitH D Δ Γ [] Ω := by
  have hcons : Env.consAnonList [] Ω = Ω := Env.consAnonList_nil Ω
  have hhw : Env.HiddenWf Γ Ω := by simpa only [Env.consAnonList_nil] using hinv.hiddenWf
  exact ⟨hcons ▸ hk.pmbAnchorsHidden, hcons ▸ hk.phiFoldExists,
    hcons ▸ Env.OuterProtForms.of_outerFormsF hhw hF hof⟩

/-- **P3-X is kept by the pins of policy P** (`Env.PinStable`; w4's round m34, moved here from
    `ExitP3X.lean` in round m50 so that the exit pass can thread P3-X): the pinned borrow is
    passed by no box/borrow path and no folded spine, and is neither a folded value nor a mutable
    borrow (`Env.TrackedUncrossableX.envWrite_leaf_m23`). -/
theorem Env.TrackedUncrossableX.pinStable (D : BC.DeclCtx) (Γ : BC.LftCtx)
    (L Φ : Nat → Finset Lifetime) : Env.PinStable Γ (Env.TrackedUncrossableX D L Φ) := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c _ _ _ _ hw hk
  exact hk.envWrite_leaf_m23 hw (fun _ _ h => by simp [Value.BoxBorrowIteAlong] at h)
    (fun _ _ h => by simp [Value.FoldedSpineAlong] at h)
    (fun _ _ _ _ _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h)

/-- Proof-only (round m207B, plan 7c′ step F, the exit pass): **the steps of a live step of the
    exit pass keep the current frame's anchor form** (`Env.CurAnchHard_m205B`): the LOWER/NORM
    cascade (`Env.ExitCascadeStep`, from a state of `sim_inv` with pins pending, with the fresh
    kill-steps of the walk), the terminal WRAP (`Env.ExitWrapStep`), WRAP-V (`Env.ExitWrapVStep`)
    and W-DR (`Env.ExitWrapDRStepG`), each from a state of `sim_inv` with pins pending, and the
    pins of policy P (`Env.PinStable`). Read by
    `Env.exitLiveStepCarryE_all`; proved in round m211B (`Env.curAnchPassStable_m211B`,
    `Reorg/EndLifetimes/CurAnchStepF.lean`). -/
structure Env.CurAnchPassStable_m207B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (E : String → Prop) : Prop where
  cascade : ∀ {Ω Ω₁ : Env}, Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁ →
    Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω → Env.FksFresh D Δ Γ Ω Ω₁ →
    Env.CurAnchHard_m205B Γ E Ω → Env.CurAnchHard_m205B Γ E Ω₁
  wrap : ∀ {Ω Ω₁ : Env}, Env.ExitWrapStep D Δ Γ Ω Ω₁ → Env.SimInvariantPending D Δ Γ Ω →
    Env.EndPinPremises D Δ Γ Ω → Env.FksFresh D Δ Γ Ω Ω₁ →
    Env.CurAnchHard_m205B Γ E Ω → Env.CurAnchHard_m205B Γ E Ω₁
  wrapV : ∀ {Ω Ω₁ : Env}, Env.ExitWrapVStep D Δ Γ Ω Ω₁ → Env.SimInvariantPending D Δ Γ Ω →
    Env.EndPinPremises D Δ Γ Ω → Env.CurAnchHard_m205B Γ E Ω → Env.CurAnchHard_m205B Γ E Ω₁
  wrapDR : ∀ {Ω Ω₁ : Env}, Env.ExitWrapDRStepG D Δ Γ Ω Ω₁ → Env.SimInvariantPending D Δ Γ Ω →
    Env.EndPinPremises D Δ Γ Ω → Env.CurAnchHard_m205B Γ E Ω → Env.CurAnchHard_m205B Γ E Ω₁
  /-- the pins of policy P (the pass's pins and the live step's PIN) -/
  pin : Env.PinStable Γ (Env.CurAnchHard_m205B Γ E)

/-- **The live step of P-NP at the End exit, carrying the caller kill-steps** (design v17 R18.1,
    R18.4 (2)): `Env.ExitLiveStep`, whose step moreover carries `Call.Env.KillCarry` in `Γ` for
    every tracked set of frozen lifetimes satisfying `Ar k` at each depth `k` (the arrivals of the
    call body, the only tracked lifetimes the carry's consumer reads, `reports/bc3-assess-g17.md`
    §2, §4 (i) 2; depth-indexed as `Env.postPhaseWrap`'s, `reports/bc3-swap-l7l8-aliases.md`
    Round 64), and which keeps the invariant kit in its End-exit form (`Env.ExitKit`, as
    `Env.exitLiveStep`'s step does).
    Proof-side; used only as an explicit hypothesis of
    `end_pins_exit_carry_of`, never assumed by a placeholder proof. Its outer NORM case needs R18.2's Cross_live,
    argued by persistence from the call entry and give-back typing, i.e. by reachability, not from
    `sim_inv` (`reports/bc3-migrate-P3.md` Round 77).
    Round m118A (`reports/bc3-wI-m115.md` Checkpoint 3.1, the split of the step contract; the
    former `Env.ExitLiveStepCarryE`): the step gives (1) the outer forms
    (`Call.Env.OuterFormsCarry`) for every family, with no trackedness premise (the only field
    `end_pins_exit_carry_of` reads, at the escape's family), and (2) the full carry for the
    families where ACT-TU⁺ held at the step's source, returning it at its target, so that the
    pass threads it from its entry; the first conjunct is the fact across the pins of policy P
    (`Env.PinStable`), which the pass also runs. Round m128C (`reports/bc3-wA-m124.md` plan Q1):
    the threaded fact is ACT-HF (`Env.TrackedActHiddenFree_m124A`), the weakening of ACT-TU⁺
    (`Env.TrackedActUnimaged_m96C`, FALSE at m124's argued-reachable state DRS). Round m133A
    (design KEEP, `reports/bc3-wA-m131.md` Checkpoint 5): **no fact is threaded**; the full carry is
    given for every family of frozen lifetimes with P3-X at the step's source (the crossing steps
    carry it from their crossing clause; round m213A: the kept form, the former residue row
    `crossGapTracked_m131A` is deleted); the first conjunct (ACT-HF across the pins) is
    gone. Round m146D: OSV (`Env.OuterStructViews_m146D`) at the step's source is a premise (the walk
    reads it, `Env.WalkViolator.osv`) and the step returns it at its target (`ExitOSV.lean`).
    Round m216A: the step carries the End kit (`Env.EndKit_m196C … Ω → Env.EndKit_m196C … Ω'`), so
    that `end_pins_exit_carry_of` reads it from the rows `Env.SimKitOpen.bridge` / `fksVA` at the
    pass's START only (`Env.exitLiveStepCarryE_all`, `EndKitExit216.lean`). Round m252B (m238I's
    R4): the step carries the member fact `outer_unexposed` (`Env.MembersUnexposed_m210C`), which
    the pass's end supplies to `sim_inv`'s field `outerUnexposed`. Round m315B (T2 of
    `reports/bc3-wA-m312.md`): the step carries the tracked-free fact `Env.TrackedFree_m312A` for
    every family (`Call/Frame/TrackedFreeExit315.lean`), so that B8 returns it at the End's exit;
    and (R2-rest of `reports/bc3-wI-m311.md`) the gated reach-tracked forms
    (`Env.RFormsGE_m315B`, i.e. `Env.RFormsG_m297A`) for every selection `S` of hidden lifetimes
    unexposed by P3-N, in the pass's fixed context (`Call/Frame/RFormsExit315.lean`). Round m360A
    (`reports/bc3-wA-m360.md`): the step carries the stored clause `outer_nf_syn`
    (`Env.OuterNFSyn_m349I`, `Call/Frame/OuterNFSynExit360.lean`), which the pass's end supplies to
    `sim_inv`'s field `outerNFSyn`. Round m364A (round I3 of way I, `reports/bc3-wI-m357.md`,
    `reports/bc3-wC-m358.md`): the tracked-free conjunct (round m315B) is REMOVED — its only reader
    was B8's walk reader, which no longer needs it (the walk's W / AL steps are current-frame).
    Round m367B (`reports/bc3-wB-m367.md`): the step carries the stored clause `outer_mb_syn`
    (`Env.OuterMbSyn_m353I`, `Call/Frame/OuterMbSynExit367B.lean`) likewise. Round m372B
    (`reports/bc3-wB-m372.md`): at a state of `outer_mb_syn`, the step carries the per-depth
    clauses from depth `1` on (`Env.SynStep_m372B`, `Call/Frame/SynKit372.lean`; read by B8's
    per-depth carry, the Return payload). -/
def Env.ExitLiveStepCarryE_m115I (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (E : String → Prop) (Ar : Nat → Lifetime → Prop) : Prop :=
  ∀ Ω : Env, Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω →
    Env.ExitEndable D Δ Γ E Ω →
    Env.ExitDeadPinned Γ Ω → Env.ExitOuterDeadPinned Γ Ω → ¬ Env.ExitLiveHiddenViewAll Γ Ω →
    ∀ Fz : Finset Lifetime, (∀ a ∈ Fz, a ∈ Ω.hidden → a ∈ Env.prot Γ Ω) →
    Env.OuterProtForms D Δ Γ Ω → Env.OuterStructViews_m146D Γ Ω →
    Env.CurAnchHard_m205B Γ E Ω → Env.OuterMbSyn_m353I Γ Ω →
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantPending D Δ Γ Ω' ∧
      Env.EndPinPremises D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Call.FrameTransport Ω.outFrames Ω'.outFrames ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors.Perm Ω.anchors ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω' ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w)) ∧
      Env.WalkLt Ω' Ω ∧ (Env.ExitKit D Δ Γ Ω → Env.ExitKit D Δ Γ Ω') ∧
      (Env.EndKit_m196C D Δ Γ Ω → Env.EndKit_m196C D Δ Γ Ω') ∧
      (∀ L Φ : Nat → Finset Lifetime,
        Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ Ω') ∧
      (Env.OuterNFSyn_m349I Γ Ω → Env.OuterNFSyn_m349I Γ Ω') ∧
      (Env.OuterMbSyn_m353I Γ Ω → Env.OuterMbSyn_m353I Γ Ω') ∧
      (Env.OuterMbSyn_m353I Γ Ω → Env.SynStep_m372B Ω Ω') ∧
      (∀ (k : Nat) (S H : Finset Lifetime), (∀ x ∈ S, x ∈ Ω.hidden) →
        Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω →
        Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω →
        Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω') ∧
      Env.OuterStructViews_m146D Γ Ω' ∧ Env.CurAnchHard_m205B Γ E Ω' ∧
      (∀ L : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen ∧ Ar k a) →
        Call.Env.OuterFormsCarry D Δ L Γ Ω Γ Ω') ∧
      (∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen ∧ Ar k a) →
        Env.TrackedUncrossableX D L Φ Ω → Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω') ∧
      ∀ L Φ : Nat → Finset Lifetime,
        Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω'

/-- The exit pass carrying the caller kill-steps, with the final invariant kit supplied by `hkh`
    from the outer forms reached. Round m118A (`reports/bc3-wI-m115.md` Checkpoint 3.1): the
    outer forms for every family, and the full carry (round m133A: for the families with P3-X at
    the pass's entry, carried by the pins and the contract; no ACT-HF threaded). Round m146D: OSV
    at the pass's entry (`Env.OuterStructViews_m146D`, the row `outerStruct_m146D` (deleted in round m151D: OSV now comes from the stored conjunct `outer_anchor`)
    at B8) is threaded to every state of the pass: across the pins
    (`Env.OuterStructViews_m146D.pinStable`) and the live steps (the step contract). Round m252B:
    the member fact `outer_unexposed` at the pass's entry (`hou`) is threaded likewise (the pins:
    `Env.MembersUnexposed_m210C.pinStable_m243A`) and gives `sim_inv`'s field at its end. Round
    m315B: the tracked-free fact `Env.TrackedFree_m312A` for every family was threaded likewise
    (removed in round m364A, way I). Round m360A:
    the stored clause `outer_nf_syn` at the pass's entry (`hnf`) is threaded likewise (the pins:
    `Env.OuterNFSyn_m349I.pinStable_m360A`; the live steps: the step contract) and gives `sim_inv`'s
    field `outerNFSyn` at its end. Round m367B: the stored clause `outer_mb_syn` at the pass's entry
    (`hmb`) likewise (`Env.OuterMbSyn_m353I.pinStable_m367B`), giving the field `outerMbSyn`.
    Round m372B (`reports/bc3-wB-m372.md`): the per-depth clauses from depth `1` on
    (`Env.SynStep_m372B`) are carried from the pass's entry to its end (the pins:
    `Env.SynStep_m372B.of_pins_m372B`; the live steps: the contract's conjunct, at the step's
    state of `outer_mb_syn`). -/
theorem end_pins_exit_carry_with {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ar : Nat → Lifetime → Prop}
    (hlc : Env.ExitLiveStepCarryE_m115I D Δ Γ E Ar)
    (hpin : Env.PinStable Γ (Env.CurAnchHard_m205B Γ E)) :
    ∀ (n : Nat) (Ω : Env), Ω.openMbCount = n →
      Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω → Env.ExitKit D Δ Γ Ω →
      Env.EndKit_m196C D Δ Γ Ω → Env.MembersUnexposed_m210C D Γ Ω → Env.OuterNFSyn_m349I Γ Ω →
      Env.OuterMbSyn_m353I Γ Ω → Env.ExitEndable D Δ Γ E Ω →
      ∀ {Fz : Finset Lifetime}, (∀ a ∈ Fz, a ∈ Ω.hidden → a ∈ Env.prot Γ Ω) →
      Env.OuterStructViews_m146D Γ Ω → Env.CurAnchHard_m205B Γ E Ω →
      (∀ Ω' : Env, (∀ L : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen ∧ Ar k a) →
          Call.Env.OuterFormsCarry D Δ L Γ Ω Γ Ω') →
        Env.SimInvariantPending D Δ Γ Ω' → Env.ExitKit D Δ Γ Ω' → Env.SimKitH D Δ Γ [] Ω') →
      ∃ Ω₁, Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
        Call.FrameTransport Ω.outFrames Ω₁.outFrames ∧ Ω₁.hidden = Ω.hidden ∧
        Ω₁.anchors.Perm Ω.anchors ∧
        (∀ {ρ : Path} {name : String} {w : Value},
          EnvRead Ω₁ ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w)) ∧
        (∀ L : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen ∧ Ar k a) →
          Call.Env.OuterFormsCarry D Δ L Γ Ω Γ Ω₁) ∧
        (∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen ∧ Ar k a) →
          Env.TrackedUncrossableX D L Φ Ω → Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω₁) ∧
        (∀ L Φ : Nat → Finset Lifetime,
          Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω₁) ∧
        (∀ L Φ : Nat → Finset Lifetime,
          Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ Ω₁) ∧
        (∀ (k : Nat) (S H : Finset Lifetime), (∀ x ∈ S, x ∈ Ω.hidden) →
          Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω →
          Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω →
          Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω₁) ∧
        Env.SynStep_m372B Ω Ω₁ := by
  intro n Ω hn
  clear hn n
  induction Ω using Env.walkLt_wf.induction with
  | h Ω ih =>
  intro hinv hpre hk hE hou hnf hmb hend Fz hfz hosv hcr hkh
  obtain ⟨Ω₁, hr₁, hinv₁, hpre₁, hto₁, hhid₁, hanc₁, hod₁, -, -, hom₁, hft₁, hvar₁, hkc₁, hK₁⟩ :=
    end_pins_outer _ Ω rfl hinv hpre
  obtain ⟨Ω₂, hr₂, hinv₂, hpre₂, hto₂, hout₂, hhid₂, hanc₂, hvar₂, hdead₂, -, hom₂, hod₂, hK₂⟩ :=
    end_pins_dead_pending _ Ω₁ rfl hinv₁ hpre₁
  /- round m216A: the End kit, carried across the pins of policy P -/
  have hE₂ : Env.EndKit_m196C D Δ Γ Ω₂ :=
    hE.endPins_m216A hinv.toCore (fun K hK h => hK₂ K hK (hK₁ K hK h))
  /- round m252B: the member fact, carried across the pins of policy P -/
  have hou₂ : Env.MembersUnexposed_m210C D Γ Ω₂ :=
    hK₂ _ (Env.MembersUnexposed_m210C.pinStable_m243A Γ)
      (hK₁ _ (Env.MembersUnexposed_m210C.pinStable_m243A Γ) hou)
  /- round m360A: the stored clause `outer_nf_syn`, carried across the pins of policy P -/
  have hnf₂ : Env.OuterNFSyn_m349I Γ Ω₂ :=
    hK₂ _ (Env.OuterNFSyn_m349I.pinStable_m360A Γ Γ)
      (hK₁ _ (Env.OuterNFSyn_m349I.pinStable_m360A Γ Γ) hnf)
  /- round m367B: the stored clause `outer_mb_syn`, carried across the pins of policy P -/
  have hmb₂ : Env.OuterMbSyn_m353I Γ Ω₂ :=
    hK₂ _ (Env.OuterMbSyn_m353I.pinStable_m367B Γ Γ)
      (hK₁ _ (Env.OuterMbSyn_m353I.pinStable_m367B Γ Γ) hmb)
  /- round m372B: the per-depth clauses, carried across the pins of policy P -/
  have hS₂ : Env.SynStep_m372B Ω Ω₂ :=
    (Env.SynStep_m372B.of_pins_m372B hK₁).trans (Env.SynStep_m372B.of_pins_m372B hK₂)
  have hrl₂ : Ω₂.rlTrueCount = Ω.rlTrueCount :=
    hK₂ _ (Env.rlTrueCount_pinStable Γ Ω.rlTrueCount)
      (hK₁ _ (Env.rlTrueCount_pinStable Γ Ω.rlTrueCount) rfl)
  have hk₂ : Env.ExitKit D Δ Γ Ω₂ :=
    hK₂ _ (Env.ExitKit.pinStable D Δ Γ) (hK₁ _ (Env.ExitKit.pinStable D Δ Γ) hk)
  have hod := hod₂ hod₁
  have hosv₂ : Env.OuterStructViews_m146D Γ Ω₂ :=
    hK₂ _ (Env.OuterStructViews_m146D.pinStable Γ)
      (hK₁ _ (Env.OuterStructViews_m146D.pinStable Γ) hosv)
  have hft₂ : Call.FrameTransport Ω.outFrames Ω₂.outFrames :=
    hft₁.trans (Call.FrameTransport.of_outFrames_eq hout₂)
  have hkc₂ : ∀ L Φ : Nat → Finset Lifetime, Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω₂ :=
    fun L Φ => (hkc₁ L Φ Γ).trans (Call.Env.KillCarry.of_outFrames_eq hout₂
      (fun a ha => by rwa [hhid₂] at ha) fun q hq => hanc₂.mem_iff.mpr hq)
  have htu₂ : ∀ L Φ : Nat → Finset Lifetime,
      Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω₂ := fun L Φ h =>
    hK₂ _ (Env.TrackedUncrossableX.pinStable D Γ L Φ)
      (hK₁ _ (Env.TrackedUncrossableX.pinStable D Γ L Φ) h)
  /- round m262B: P3-N for every family, across the pins -/
  have htuN₂ : ∀ L Φ : Nat → Finset Lifetime,
      Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ Ω₂ := fun L Φ h =>
    hK₂ _ (Env.TrackedUnexposed.pinStable_m243A Γ L Φ)
      (hK₁ _ (Env.TrackedUnexposed.pinStable_m243A Γ L Φ) h)
  /- round m315B (R2-rest): the gated forms with their premises, across the pins; the context is
     kept (hidden lifetimes and anchor pairs) -/
  have hctx₂ : Env.hctx Γ Ω₂ = Env.hctx Γ Ω :=
    Env.hctx_congr (fun x => by rw [hhid₂, hhid₁]) fun p => (hanc₂.trans hanc₁).mem_iff
  have hrf₂ : ∀ (k : Nat) (S H : Finset Lifetime), (∀ x ∈ S, x ∈ Ω.hidden) →
      Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω →
      Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω →
      Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω₂ ∧ (∀ x ∈ S, x ∈ Ω₂.hidden) ∧
        Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω₂) Ω₂ := fun k S H hSh hU hR =>
    hK₂ _ (Env.RFormsGE_m315B.pinStable_m315B D Δ Γ k S H)
      (hK₁ _ (Env.RFormsGE_m315B.pinStable_m315B D Δ Γ k S H) ⟨hU, hSh, hR⟩)
  by_cases hstar : Env.ExitLiveHiddenViewAll Γ Ω₂
  · have hp2 : Env.HiddenPinned2Pending Γ Ω₂ :=
      Env.HiddenPinned2Pending.of_outerPending hinv₂.hiddenPinnedPending hinv₂.varFrozen
        hinv₂.hiddenWf hod (hinv₂.outerLivePending hstar)
    /- round m216A: the End kit carried along the pass (round m200B read it here, from the rows
       `Env.SimKitOpen.bridge` / `fksVA`; it is now read at the pass's START,
       `end_pins_exit_carry_of`) -/
    exact ⟨Ω₂, hr₁.trans hr₂, hinv₂.toSimInvariant_exit_m196C hp2 hdead₂
        (hinv₂.exitLivePinned hstar.cur) hk₂.toSimKit
        (hkh Ω₂ (fun L _ => (hkc₂ L L).outer) hinv₂ hk₂) hE₂ hou₂ hnf₂ hmb₂,
      hto₂.trans hto₁, hft₂, hhid₂.trans hhid₁, hanc₂.trans hanc₁,
      fun hx => ⟨_, hvar₁ (hvar₂ hx)⟩, fun L _ => (hkc₂ L L).outer,
      fun L Φ _ _ => hkc₂ L Φ, htu₂, htuN₂,
      fun k S H hSh hU hR => hctx₂ ▸ (hrf₂ k S H hSh hU hR).2.2, hS₂⟩
  · have hfz₂ : ∀ a ∈ Fz, a ∈ Ω₂.hidden → a ∈ Env.prot Γ Ω₂ := fun a ha hh => by
      rw [Env.prot_congr_perm rfl fun p => (hanc₂.trans hanc₁).mem_iff]
      exact hfz a ha (by rwa [hhid₂, hhid₁] at hh)
    have hcr₂ : Env.CurAnchHard_m205B Γ E Ω₂ := hK₂ _ hpin (hK₁ _ hpin hcr)
    obtain ⟨Ω₃, hr₃, hinv₃, hpre₃, hto₃, hft₃, hhid₃, hanc₃, hvar₃, hom₃, hK₃, hE₃, htuN₃,
        hnf₃, hmb₃, hS₃, hrf₃, hosv₃, hcr₃, hof₃, hkc₃, htu₃⟩ :=
      hlc Ω₂ hinv₂ hpre₂ (hend.of_toBC (hto₂.trans hto₁)) hdead₂ hod hstar Fz hfz₂
        (by simpa only [Env.consAnonList_nil] using
          (hkh Ω₂ (fun L _ => (hkc₂ L L).outer) hinv₂ hk₂).outerProtForms) hosv₂
        hcr₂ hmb₂
    have hfz₃ : ∀ a ∈ Fz, a ∈ Ω₃.hidden → a ∈ Env.prot Γ Ω₃ := fun a ha hh => by
      rw [Env.prot_congr_perm rfl fun p => hanc₃.mem_iff]
      exact hfz₂ a ha (by rwa [hhid₃] at hh)
    have hou₃ : Env.MembersUnexposed_m210C D Γ Ω₃ :=
      hou₂.of_tracked htuN₃ fun a ha' => by
        rwa [Env.memLfts_congr_m243A (Ω := Ω₂) (Ω' := Ω₃) Γ fun p => hanc₃.mem_iff] at ha'
    obtain ⟨Ω₄, hr₄, hinv₄, hto₄, hft₄, hhid₄, hanc₄, hvar₄, hof₄, hkc₄, htu₄, htuN₄, hrf₄, hS₄⟩ :=
      ih Ω₃ (hom₃.trans_le (by omega) (by omega)) hinv₃ hpre₃ (hK₃ hk₂) (hE₃ hE₂) hou₃
        (hnf₃ hnf₂) (hmb₃ hmb₂)
        (hend.of_toBC (hto₃.trans (hto₂.trans hto₁))) hfz₃ hosv₃
        hcr₃
        (fun Ω' hc => hkh Ω' fun L hL => ((hkc₂ L L).outer.trans (hof₃ L hL)).trans (hc L hL))
    refine ⟨Ω₄, hr₁.trans (hr₂.trans (hr₃.trans hr₄)), hinv₄,
      hto₄.trans (hto₃.trans (hto₂.trans hto₁)), (hft₂.trans hft₃).trans hft₄,
      hhid₄.trans (hhid₃.trans (hhid₂.trans hhid₁)),
      hanc₄.trans (hanc₃.trans (hanc₂.trans hanc₁)), fun hx => ?_,
      fun L hL => ((hkc₂ L L).outer.trans (hof₃ L hL)).trans (hof₄ L hL),
      fun L Φ hL hP3 => ((hkc₂ L Φ).trans (hkc₃ L Φ hL (htu₂ L Φ hP3))).trans
        (hkc₄ L Φ hL (htu₃ L Φ (htu₂ L Φ hP3))),
      fun L Φ h => htu₄ L Φ (htu₃ L Φ (htu₂ L Φ h)),
      fun L Φ h => htuN₄ L Φ (htuN₃ L Φ (htuN₂ L Φ h)), fun k S H hSh hU hR => ?_,
      hS₂.trans ((hS₃ hmb₂).trans hS₄)⟩
    swap
    · /- round m315B (R2-rest): the pins, the live step, the rest of the pass, the context kept -/
      obtain ⟨hU₂, hSh₂, hR₂⟩ := hrf₂ k S H hSh hU hR
      have hctx₃ : Env.hctx Γ Ω₃ = Env.hctx Γ Ω₂ :=
        Env.hctx_congr (fun x => by rw [hhid₃]) fun p => hanc₃.mem_iff
      have hR₃ := hrf₃ k S H hSh₂ hU₂ hR₂
      rw [← hctx₃] at hR₃
      have hR₄ := hrf₄ k S H (fun x hx => by rw [hhid₃]; exact hSh₂ x hx) (htuN₃ _ _ hU₂) hR₃
      rwa [hctx₃, hctx₂] at hR₄
    obtain ⟨ρ₃, h₃⟩ := hvar₄ hx
    obtain ⟨ρ₂, h₂⟩ := hvar₃ h₃
    exact ⟨ρ₂, hvar₁ (hvar₂ h₂)⟩

/-- **The End exit's pass carrying the caller kill-steps, with its kit from the carried outer forms** (R-PDF-OUT,
    `reports/bc3-w3-r20.md` §5): given the depth-`1` outer forms at the exit pass's entry for an
    escape `F ⊆ Γ.frozen` whose lifetimes satisfy `Ar` (`hof`, `hAr`), the outer forms are carried
    to every state of the pass by the `outer` field of its `KillCarry` (`L := fun _ => F`), and the
    final kit is `Env.ExitKit.toSimKitH_of_outerForms`. Round m118A: the outer forms are the
    pass's first carry (every family, no ACT-HF premise); round m133A: the full carry is given for
    the families with P3-X at the pass's entry (no ACT-HF threaded). Round m252B: the member fact
    `outer_unexposed` at the pass's entry (`hou`), threaded to its end. Round m294A (END-KS): the
    landing half (`hlo`) and the kill-step half (`hks`) of the End kit at the pass's entry are
    premises (B8 carries them along the post-phase walk). Round m309A (END-FVH-WIRE): F‴ₕ at the
    pass's entry (`hfv`) is a premise too. Round m321A (EL-5): the promise half (`hplo`) is a
    premise too (B8's `Env.TrackedCrossPromise.postWalkStep_m321A` carry); the row `bridge` is no
    longer read here (`Env.SimInvariantPending.endKit_bridge_m200B` takes all four halves). Round
    m360A: the stored clause `outer_nf_syn` at the pass's entry (`hnf`) is a premise too (B8's
    carry, `Env.OuterNFSyn_m349I.walkStart_m360A` and `.postWalkStep_m360A`). Round m367B: the
    stored clause `outer_mb_syn` at the pass's entry (`hmb`) is a premise too (B8's walk-state fact,
    round B4). -/
theorem end_pins_exit_carry_of {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ar : Nat → Lifetime → Prop}
    (hlc : Env.ExitLiveStepCarryE_m115I D Δ Γ E Ar)
    (hpin : Env.PinStable Γ (Env.CurAnchHard_m205B Γ E)) :
    ∀ (n : Nat) (Ω : Env), Ω.openMbCount = n →
      Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω → Env.ExitKit D Δ Γ Ω →
      Env.MembersUnexposed_m210C D Γ Ω → Env.OuterNFSyn_m349I Γ Ω → Env.OuterMbSyn_m353I Γ Ω →
      Env.LoansLandedOuter D Γ Ω → Env.PromiseLandedOuter D Γ Ω →
      Env.SimKitKS D Δ Γ [] Ω → Env.FksViewHidUnprot_m112D D Δ Γ Ω → Env.ExitEndable D Δ Γ E Ω →
      ∀ {F : Finset Lifetime}, F ⊆ Γ.frozen → (∀ k a, a ∈ F → Ar k a) →
      Env.OuterFormsF D Δ (Env.hctx Γ.thaw Ω) F 1 Ω →
      ∀ {Fz : Finset Lifetime}, (∀ a ∈ Fz, a ∈ Ω.hidden → a ∈ Env.prot Γ Ω) →
      Env.OuterStructViews_m146D Γ Ω → Env.CurAnchHard_m205B Γ E Ω →
      ∃ Ω₁, Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
        Call.FrameTransport Ω.outFrames Ω₁.outFrames ∧ Ω₁.hidden = Ω.hidden ∧
        Ω₁.anchors.Perm Ω.anchors ∧
        (∀ {ρ : Path} {name : String} {w : Value},
          EnvRead Ω₁ ρ (.var name w) → ∃ ρ', EnvRead Ω ρ' (.var name w)) ∧
        (∀ L : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen ∧ Ar k a) →
          Call.Env.OuterFormsCarry D Δ L Γ Ω Γ Ω₁) ∧
        (∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen ∧ Ar k a) →
          Env.TrackedUncrossableX D L Φ Ω → Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω₁) ∧
        (∀ L Φ : Nat → Finset Lifetime,
          Env.TrackedUncrossableX D L Φ Ω → Env.TrackedUncrossableX D L Φ Ω₁) ∧
        (∀ L Φ : Nat → Finset Lifetime,
          Env.TrackedUnexposed D L Φ Ω → Env.TrackedUnexposed D L Φ Ω₁) ∧
        (∀ (k : Nat) (S H : Finset Lifetime), (∀ x ∈ S, x ∈ Ω.hidden) →
          Env.TrackedUnexposed D (fun _ => S) (Env.exAt_m342 k S) Ω →
          Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω →
          Env.RFormsGE_m315B D Δ k S H (Env.hctx Γ Ω) Ω₁) ∧
        Env.SynStep_m372B Ω Ω₁ :=
  fun n Ω hn hinv hpre hk hou hnf hmb hlo hplo hks hfv hend F hF hAr hof _ hfz hosv hcr =>
    /- round m216A: the End kit is read from the rows `Env.SimKitOpen.bridge` / `fksVA` HERE, at
       the START of the exit pass (`Env.SimInvariantPending.endKit_bridge_m200B`), and carried
       along it by the pins and the live steps (`Env.ExitLiveStepCarryE_m115I`); round m294A:
       its landing and kill-step halves are the premises `hlo`, `hks`; round m309A: F‴ₕ is the
       premise `hfv` (row `fksVA` deleted); round m321A: the promise half is the premise `hplo`,
       the row `bridge` is not read any more -/
    end_pins_exit_carry_with hlc hpin n Ω hn hinv hpre hk
      (Env.SimInvariantPending.endKit_bridge_m200B hlo hplo hks hfv)
      hou hnf hmb
      hend hfz hosv hcr fun _ hc hinv' hk' =>
      hk'.toSimKitH_of_outerForms hinv' hF
        (hc (fun _ => F) (fun k a ha => ⟨hF ha, hAr k a ha⟩) 0 F subset_rfl hof)

end BorrowCheck.LLBCA

end
