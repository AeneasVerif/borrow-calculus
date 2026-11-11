module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCascadeFks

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

`end_pins_exit` runs the dead pins and the live steps until all are done, and closes `sim_inv`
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

/-- **One live step of P-NP at the End exit, in any frame** (design v17 R16.1 (★), R16.5, R17):
    while the dead pins are done in every frame and some live mutable borrow, pinnable for its
    hidden unprotected initial lifetime, has a hidden unprotected view, a reorganization in `Γ`
    (LOWER, NORM, PIN) keeps `sim_inv` with pins pending, the pin premises, the BC view, the outer
    frames up to `Call.FrameTransport`, the hidden lifetimes, the anchor pairs and the variable
    payloads, and removes a mutable borrow not below a `⊥`. -/
def Env.ExitLiveStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Prop :=
  ∀ Ω : Env, Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω →
    Env.ExitDeadPinned Γ Ω → Env.ExitOuterDeadPinned Γ Ω → ¬ Env.ExitLiveHiddenViewAll Γ Ω →
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantPending D Δ Γ Ω' ∧
      Env.EndPinPremises D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Call.FrameTransport Ω.outFrames Ω'.outFrames ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors.Perm Ω.anchors ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω' ρ (.var name w) → EnvRead Ω ρ (.var name w)) ∧
      Ω'.openMbCount < Ω.openMbCount

/-- **The LOWER/NORM cascade of a live step** (design v17 R16.5, R17.1–R17.4): while the dead
    pins are done in every frame and some live mutable borrow, pinnable for its hidden unprotected
    initial lifetime, has a hidden unprotected view, a reorganization in `Γ` (the LOWERs and the
    NORM of the cascade) keeps `sim_inv` with pins pending, the pin premises, the BC view, the
    outer frames up to `Call.FrameTransport`, the hidden lifetimes, the anchor pairs, the variable
    payloads and the number of mutable borrows, and leaves some mutable borrow at a pin path of a
    named binding dead and invisible, with a hidden, unprotected initial lifetime (the borrow the
    cascade NORMed, to be PINned, `Env.exitLivePin`). -/
def Env.ExitLiveCascade (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) : Prop :=
  ∀ Ω : Env, Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω →
    Env.ExitDeadPinned Γ Ω → Env.ExitOuterDeadPinned Γ Ω → ¬ Env.ExitLiveHiddenViewAll Γ Ω →
    ∃ Ω₁, Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariantPending D Δ Γ Ω₁ ∧
      Env.EndPinPremises D Δ Γ Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
      Call.FrameTransport Ω.outFrames Ω₁.outFrames ∧
      Ω₁.hidden = Ω.hidden ∧ Ω₁.anchors.Perm Ω.anchors ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω₁ ρ (.var name w) → EnvRead Ω ρ (.var name w)) ∧
      Ω₁.openMbCount ≤ Ω.openMbCount ∧
      ∃ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
        (τ_p_0 τ_p : BC.Ty) (v_c : Value),
        Ω₁.bindings[π.pos]? = some (.named x, root) ∧
        Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) ∧ root.PinAlong π.projs ∧
        ¬ root.VisibleAlong π.projs ∧ α₀ ∈ Ω₁.hidden ∧ α₀ ∉ Env.prot Γ Ω₁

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
      ¬ root.VisibleAlong π.projs := by
  unfold Env.ExitLiveHiddenViewAll at hstar
  push Not at hstar
  obtain ⟨π, x, root, ℓ, α₀, α, τ_p_0, τ_p, w, hget, hrr, hpa, hal, hα₀, hα, hαp, hα₀p⟩ := hstar
  refine ⟨π, x, root, ℓ, α₀, α, τ_p_0, τ_p, w, hget, hrr, hpa, hal, hα₀, hα, hαp, hα₀p,
    fun hva => ?_⟩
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
    hnvP hsub (.inr (Value.PinnableAlong.not_insideFoldedHidingChain hget hal))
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

/-- A visible path is a loan spine crossing no activated node. -/
theorem Value.VisibleAlong.loanSpine : ∀ (P : PathElems) {v : Value}, v.VisibleAlong P →
    v.LoanSpineAlong false P
  | [], _, _ => trivial
  | e :: P, v, h => by
      obtain ⟨c, hc, hp⟩ := Value.visibleAlong_cons.mp h
      have ih := Value.VisibleAlong.loanSpine P hp
      unfold Value.visibleChildAt at hc
      split at hc
      next vs i => exact ⟨c, hc, ih⟩
      next => cases hc; exact ih
      next => cases hc; exact ih
      next => cases hc; exact ih
      next => cases hc; exact ih
      next => cases hc; exact ih
      next vs i => exact ⟨c, hc, ih⟩
      next => cases hc; exact ih
      next => cases hc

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

/-- **The index along a visible path avoids an upward-closed set** (the re-check at a non-empty
    index): if the upper bounds of `H` in `Γ` lie in `H`, the BC view of `v` mentions no member of
    `H`, and neither does the starting index `Α`, then no member of `H` is in the index
    `Value.alphaAt` reaches along a visible path of `v`. A visible shared loan inserts its region,
    which is in the BC view; a filter below an initial lifetime keeps only lifetimes below a
    member of the index. -/
theorem Value.alphaAt_visible_notMem {Γ : BC.LftCtx} {H : Finset Lifetime}
    (hup : ∀ γ δ, γ ∈ H → BC.LftLe Γ (some γ) δ → ∃ z, δ = some z ∧ z ∈ H) :
    ∀ (Q : PathElems) (Α : BC.LftSet) (v : Value), v.VisibleAlong Q →
      (∀ a ∈ v.toBC.lifetimes, a ∉ H) → (∀ γ, some γ ∈ Α → γ ∉ H) →
      ∀ γ, some γ ∈ Value.alphaAt Γ Α v Q → γ ∉ H
  | [], Α, _, _, _, hΑ => by
      simpa only [Value.alphaAt] using hΑ
  | e :: Q, Α, v, hv, hlt, hΑ => by
      obtain ⟨c, hc, hvc⟩ := Value.visibleAlong_cons.mp hv
      have hltc : ∀ a ∈ c.toBC.lifetimes, a ∉ H := fun a ha =>
        hlt a (Value.toBC_lifetimes_visibleChildAt hc ha)
      have hfilt : ∀ (α₀ : Lifetime) γ, some γ ∈ BC.LftSet.filterLe Γ (some α₀) Α → γ ∉ H := by
        intro α₀ γ hγ hγH
        obtain ⟨-, -, δ, hδ, hγδ⟩ := BC.LftSet.mem_filterLe.mp hγ
        obtain ⟨z, rfl, hz⟩ := hup γ δ hγH hγδ
        exact hΑ z hδ hz
      have ih := Value.alphaAt_visible_notMem hup Q
      unfold Value.visibleChildAt at hc
      split at hc
      next vs i =>
          simp only [Value.alphaAt, hc]
          exact ih Α c hvc hltc hΑ
      next =>
          cases hc
          simp only [Value.alphaAt]
          exact ih _ _ hvc hltc (hfilt _)
      next =>
          cases hc
          simp only [Value.alphaAt]
          exact ih Α _ hvc hltc hΑ
      next vis _ a _ =>
          cases hc
          simp only [Value.alphaAt]
          refine ih _ _ hvc hltc ?_
          cases vis with
          | false => simpa only [Bool.false_eq_true, ↓reduceIte] using hΑ
          | true =>
              intro γ hγ hγH
              simp only [↓reduceIte, Finset.mem_insert] at hγ
              rcases hγ with hγ | hγ
              · subst hγ
                exact hlt γ (by simp [Value.toBC, BC.Ty.lifetimes]) hγH
              · exact hΑ γ hγ hγH
      next =>
          cases hc
          simp only [Value.alphaAt]
          exact ih _ _ hvc hltc (hfilt _)
      next =>
          cases hc
          simp only [Value.alphaAt]
          exact ih Α _ hvc hltc hΑ
      next vs i =>
          simp only [Value.alphaAt, hc]
          exact ih Α c hvc hltc hΑ
      next =>
          cases hc
          simp only [Value.alphaAt]
          exact ih Α _ hvc hltc hΑ
      next => cases hc

/-- **The index at a visible path of a named binding has no hidden lifetime** (`hidden_wf`: the
    binding's BC view has none, and in `Γ^Ω` the upper bounds of a hidden lifetime are hidden). -/
theorem Env.alphaAt_visible_notHidden {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {p : Nat} {x : String} {root : Value} {Q : PathElems}
    (hget : Ω.bindings[p]? = some (.named x, root)) (hvis : root.VisibleAlong Q) :
    ∀ γ, some γ ∈ Value.alphaAt (Env.hctx Γ Ω) ∅ root Q → γ ∉ Ω.hidden.toFinset := by
  refine Value.alphaAt_visible_notMem ?_ Q ∅ root hvis ?_ (by simp)
  · intro γ δ hγ hle
    rcases Env.hctx_lftLe_hidden_up hhw.2.1 hle γ rfl (List.mem_toFinset.mp hγ) with
      h | ⟨z, hz, hzh, -⟩
    · exact ⟨γ, h, hγ⟩
    · exact ⟨z, hz, List.mem_toFinset.mpr hzh⟩
  · intro a ha hah
    have h0 := hhw.2.2.1 x root (List.mem_of_getElem? hget)
    have : a ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes := Finset.mem_inter.mpr ⟨hah, ha⟩
    rw [h0] at this
    exact Finset.notMem_empty a this

/-- **The filter below a hidden, unprotected lifetime of a hidden-free index is dead**: a live
    member `γ ≤ α` of `Γ` would protect `α` (`Env.prot_of_liveLe`), and a hidden one has only
    hidden upper bounds, none of which is in the index. -/
theorem Env.filterLe_hiddenUnprot_dead {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {α : Lifetime} (hα : α ∈ Ω.hidden) (hαp : α ∉ Env.prot Γ Ω) {Α : BC.LftSet}
    (hΑ : ∀ γ, some γ ∈ Α → γ ∉ Ω.hidden.toFinset) :
    ∀ γ ∈ BC.LftSet.filterLe (Env.hctx Γ Ω) (some α) Α, BC.LftDead (Env.hctx Γ Ω) γ := by
  intro γ hγ
  exfalso
  obtain ⟨hl, hle, δ, hδ, hγδ⟩ := BC.LftSet.mem_filterLe.mp hγ
  obtain ⟨g, rfl, hg⟩ := BC.LftLiveOpt.iff_exists.mp hl
  rcases (Env.hctx_live_mem_iff Γ Ω g).mp hg with hgl | hgh
  · exact hαp (Env.prot_of_liveLe hhw hgl hα hle)
  · rcases Env.hctx_lftLe_hidden_up hhw.2.1 hγδ g rfl hgh with h | ⟨z, rfl, hzh, -⟩
    · subst h
      exact hΑ g hδ (List.mem_toFinset.mpr hgh)
    · exact hΑ z hδ (List.mem_toFinset.mpr hzh)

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

/-- A pin path to a node, then a pin path from it. -/
theorem Value.PinAlong.append_read {v w : Value} {S : PathElems} (hS : w.PinAlong S) :
    ∀ {Q : PathElems}, v.PinAlong Q → Read v Q w → v.PinAlong (Q ++ S)
  | [], hQ, hr => by
      cases hr.det (.base rfl rfl)
      exact hS
  | q :: Q, hQ, hr => by
      obtain ⟨c, hc, hp⟩ := Value.pinAlong_cons.mp hQ
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      rw [Value.pinChildAt_childAt hc] at hc'
      cases hc'
      exact Value.pinAlong_cons.mpr ⟨c, hc, Value.PinAlong.append_read hS hp hr'⟩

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
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p) :
    ∃ Ω₁, Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁ ∧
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
      rfl, rfl, hwfK, trivial, .base rfl rfl, .base rfl rfl, ?_, ?_, hre, rfl⟩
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
  refine ⟨_, .single ⟨π.pos, .inr (.inr hstep)⟩, ?_, out, w, hget₁, Write.readback hwAll,
    hpa₁, ?_, rfl, ?_⟩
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

/-- TODO(selfref): **the region walk of a live step** (design v17 R16.1 (★), R16.5, R17.1–R17.4,
    R24.3; `reports/bc3-assess-r16h.md` §3, `reports/bc3-assess-r165.md`), from a given violator
    `M₀` (pinnable for `α₀`, hidden unprotected view, `α₀` unprotected, not visible:
    `Env.exitLive_violator`). TRUE: take a violator `M` (possibly `M₀`) with no live reborrow
    through it still to pin (R17.4: such a reborrow `B` is itself a violator, so take `B` first;
    the borrow dependencies are acyclic). `M` is not visible (`Env.exitLive_violator`), so its pin
    path (a folded spine) crosses a folded value or an activated reserved node (`Value.PinAlong`
    against `Value.VisibleAlong`).
    - **No activated node between the last fold `K` and `M`**: the rest of the path is a loan
      spine (`Value.LoanSpineAlong false`). By R17.1's case analysis from `sim_inv` alone, walking
      up the headers and promises carrying its region: a visible live bound protects `α₀`
      (`Env.prot_of_liveLe`); a hidden bound hidden by a fold on the path blocks pinning
      (`Value.PinnableAlong.not_hiding_le`, via `Env.hidden_le_chain`); a `⊥` region prefix (A)
      or a dead or `∅` bound (B) is LOWERed (nested header to `∅`, `Env.LowerStepAtDepthF`),
      then `M` is NORMed (`Env.NormStepAtDepthF`); the kill-typed-current residue (E) is vacuous
      (`Env.exitLive_killTypedCurrent`).
    - **An activated node `u` after the last fold** (R24.3; take `u` innermost, so the rest of
      the path is a loan spine): `M`'s region `b` in `u`'s stored type (`Value.actStored`) is not
      hidden at a fold-free path (`Env.activated_region_visible`) and, inside a fold, a hidden
      one blocks pinning as above; a live `b` protects `α₀` (`Env.prot_of_liveLe`, from
      `LftGe α b` in the re-check); a dead or `∅` `b` gives the re-check `&∅ mut ≤ &b mut`, and
      `M` is NORMed through `u` (`Env.ActNormStep`, header kept).

    Either way `M` is left dead and invisible at the same pin path, with `α₀` still hidden and
    unprotected (the cascade keeps the hidden lifetimes and the anchor pairs). The fresh
    kill-steps (`Env.FksFresh`, the borrows whose content's BC view the cascade moved) are
    re-derived from the dead or `∅` bound of the walk. At `M` itself FKS v1's dead clause is
    R17.4's full form: when `M₀`'s pin path is revealable (it crosses no activated reserved
    loan), FKS v2's revealable clause gives it for `M₀` at the start
    (`Env.fksAt_normed_revealable`, used by `Env.exitLiveWalkFrom`), so there the walk NORMs `M₀`
    itself, no minimal violator needed, and its fresh kill-steps are not asked at `M₀`'s path;
    otherwise (first disjunct false) it is R17.4's minimal violator and `pinned_loan_types_full`.
    Mechanized pieces: the split of the pin path at its last hidden node
    (`Value.PinAlong.lastHidden`, `Value.pinChildAt_hidden`; below it a loan spine,
    `Value.VisibleAlong.loanSpine`); the borrows a step moves, which are only the written one and
    the spine borrows between the container's content and it
    (`EnvWrite.mutBorrow_kept_or_below`); R24.3's region at an activated reserved borrow at a
    visible path (`Env.activatedBorrow_region_dead`); the re-check of a NORM through it at a
    non-empty index (`Env.activatedBorrow_recheck_norm`: the index at a visible path is
    hidden-free, `Env.alphaAt_visible_notHidden`, so its filter below the hidden, unprotected view
    is dead, `Env.filterLe_hiddenUnprot_dead`). Closed: `M` the content of an activated reserved
    borrow at a visible path (`Env.exitLiveWalkNorm_actDirect`). Missing (left open): a folded
    last hidden node (the field re-check of `Env.NormStepAtDepthF` against the header's field
    type, and the LOWERs of R17.1); an activated node at a non-visible path (its region and the
    index inside a fold) or above a non-empty spine (the fresh kill-steps of the spine borrows,
    which compose along the cascade, `Env.FksFresh.trans`); an activated reserved loan (R17.4). -/
theorem Env.exitLiveWalkNorm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} (Ω : Env)
    (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (hdead : Env.ExitDeadPinned Γ Ω) (hod : Env.ExitOuterDeadPinned Γ Ω)
    {π : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hrr : Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
    (hpa : root.PinAlong π.projs)
    (hal : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs)
    (hα₀ : α₀ ∈ Ω.hidden) (hα : α ∈ Ω.hidden) (hαp : α ∉ Env.prot Γ Ω)
    (hα₀p : α₀ ∉ Env.prot Γ Ω) (hnv : ¬ root.VisibleAlong π.projs) :
    ∃ Ω₁, Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁ ∧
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
            ¬ root.VisibleAlong π.projs ∧ α₀ ∈ Ω₁.hidden ∧ α₀ ∉ Env.prot Γ Ω₁)) := by
  by_cases hdir : ∃ (Q : PathElems) (a : Option Lifetime) (τ_p₁ : BC.Ty) (β : Option Lifetime)
      (τ_f : BC.Ty), π.projs = Q ++ [.loan] ∧ root.VisibleAlong Q ∧
      Read root Q (.activatedResBorrow a τ_p₁ β τ_f (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w)) ∧
      (BC.SubtypeTF.OnlyDeadRight D Δ.toBC (Env.hctx Γ Ω)
          (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) (some α) β τ_p w.toBC τ_f τ_p₁ →
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ w.toBC τ_p)
  · obtain ⟨Q, a, τ_p₁, β, τ_f, hπ, hvis, hrK, hdr⟩ := hdir
    obtain ⟨Ω₁, hch, hrev, h⟩ := Env.exitLiveWalkNorm_actDirect Ω hinv hget hπ hvis hrK hα hαp hdr
    exact ⟨Ω₁, hch, .inl ⟨hrev, h⟩⟩
  · /- The rest of the walk (see the docstring): a folded last hidden node, an
       activated node at a non-visible path or above a non-empty loan spine, an activated
       reserved loan, and (merge with `main`) a direct activated node whose borrow is related to
       its stored type only by Subtype-MutableBorrow-Dead-Right (`BC.SubtypeTF.OnlyDeadRight`)
       while its current is not below its promise in `Γ^Ω`
       (`BC.SubtypeTF.mutBorrow_none_of_deadRegion_alpha`). -/
    sorry

/-- **The region walk of a live step, from a given violator** (design v17 R16.1 (★), R16.5,
    R17.1–R17.4, R24.3): the walk of `Env.exitLiveWalkNorm`. When it NORMs `M₀` itself at a
    revealable pin path, the fresh kill-steps at `M₀` are FKS v2's full form at the start
    (`Env.fksAt_normed_revealable`), the positions being kept along the cascade
    (`Env.exitCascade_pos`). -/
theorem Env.exitLiveWalkFrom {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} (Ω : Env)
    (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (hdead : Env.ExitDeadPinned Γ Ω) (hod : Env.ExitOuterDeadPinned Γ Ω)
    {π : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ α : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hrr : Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w))
    (hpa : root.PinAlong π.projs)
    (hal : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs)
    (hα₀ : α₀ ∈ Ω.hidden) (hα : α ∈ Ω.hidden) (hαp : α ∉ Env.prot Γ Ω)
    (hα₀p : α₀ ∉ Env.prot Γ Ω) (hnv : ¬ root.VisibleAlong π.projs) :
    ∃ Ω₁, Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁ ∧
      Env.FksFresh D Δ Γ Ω Ω₁ ∧
      ∃ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
        (τ_p_0 τ_p : BC.Ty) (v_c : Value),
        Ω₁.bindings[π.pos]? = some (.named x, root) ∧
        Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) ∧ root.PinAlong π.projs ∧
        ¬ root.VisibleAlong π.projs ∧ α₀ ∈ Ω₁.hidden ∧ α₀ ∉ Env.prot Γ Ω₁ := by
  obtain ⟨Ω₁, hch, ⟨hrev, root₁, v_c, hget₁, hrr₁, hpa₁, hnv₁, hto, hfr⟩ | h⟩ :=
    Env.exitLiveWalkNorm Ω hinv hpre hdead hod hget hrr hpa hal hα₀ hα hαp hα₀p hnv
  · obtain ⟨hpos, -, -⟩ := Env.exitCascade_pos hch hinv.toCore hpre
    have hP : Env.prot Γ Ω₁ = Env.prot Γ Ω :=
      Env.prot_congr_perm rfl fun q => by rw [hpos.anchors]
    refine ⟨Ω₁, hch, fun q ℓ' β₀ β σ_0 σ u hq hnk => ?_, π, x, root₁, ℓ, α₀, τ_p_0, τ_p, v_c,
      hget₁, hrr₁, hpa₁, hnv₁, hpos.hidden ▸ hα₀, hP ▸ hα₀p⟩
    by_cases hqπ : q = π
    · subst hqπ
      have hl₁ : Ω₁.lookup q.pos = some root₁ := by simp [Env.lookup, hget₁]
      have he := hq.det (.base hl₁ hrr₁)
      simp only [Value.mutBorrow.injEq] at he
      obtain ⟨-, rfl, rfl, -, rfl, rfl⟩ := he
      exact Env.fksAt_normed_revealable hinv hpos hget hrr hrev hal hα₀ hα₀p hnv hto
    · exact hfr q ℓ' β₀ β σ_0 σ u hqπ hq hnk
  · exact ⟨Ω₁, hch, h⟩

/-- **The region walk of a live step** (design v17 R16.1 (★), R16.5, R17.1–R17.4, R24.3): from
    the violator of `Env.exitLive_violator`, the cascade of `Env.exitLiveWalkFrom`. -/
theorem Env.exitLiveWalk {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} (Ω : Env)
    (hinv : Env.SimInvariantPending D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (hdead : Env.ExitDeadPinned Γ Ω) (hod : Env.ExitOuterDeadPinned Γ Ω)
    (hstar : ¬ Env.ExitLiveHiddenViewAll Γ Ω) :
    ∃ Ω₁, Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁ ∧
      Env.FksFresh D Δ Γ Ω Ω₁ ∧
      ∃ (π : Path) (x : String) (root : Value) (ℓ : LoanId) (α₀ : Lifetime)
        (τ_p_0 τ_p : BC.Ty) (v_c : Value),
        Ω₁.bindings[π.pos]? = some (.named x, root) ∧
        Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) ∧ root.PinAlong π.projs ∧
        ¬ root.VisibleAlong π.projs ∧ α₀ ∈ Ω₁.hidden ∧ α₀ ∉ Env.prot Γ Ω₁ := by
  obtain ⟨π, x, root, ℓ, α₀, α, τ_p_0, τ_p, w, hget, hrr, hpa, hal, hα₀, hα, hαp, hα₀p, hnv⟩ :=
    Env.exitLive_violator hinv hstar
  exact Env.exitLiveWalkFrom Ω hinv hpre hdead hod hget hrr hpa hal hα₀ hα hαp hα₀p hnv

/-- **The LOWER/NORM cascade of a live step exists** (design v17 R16.1 (★), R16.5, R17.1–R17.4,
    R24.3): the region walk (`Env.exitLiveWalk`); the cascade keeps `sim_inv` with pins pending given its fresh kill-steps (`Env.exitCascade_simInvariantPending`), and everything
    else (`Env.exitCascade_chain`). -/
theorem Env.exitLiveCascade {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    Env.ExitLiveCascade D Δ Γ := by
  intro Ω hinv hpre hdead hod hstar
  obtain ⟨Ω₁, hch, hfr, hM⟩ := Env.exitLiveWalk Ω hinv hpre hdead hod hstar
  obtain ⟨hr, hinv₁, hpre₁, hto, hft, hhid, hanc, hvar, hom⟩ :=
    Env.exitCascade_simInvariantPending hch hinv hpre hfr
  exact ⟨Ω₁, hr, hinv₁, hpre₁, hto, hft, hhid, hanc ▸ List.Perm.refl _, hvar, hom.le, hM⟩

/-- **The live step of P-NP at the End exit exists, in every frame** (design v17 R16.1 (★),
    R16.5, R17.1–R17.5): the LOWER/NORM cascade (`Env.exitLiveCascade`), then the PIN of the borrow
    it left dead and invisible (`Env.exitLivePin`), which removes a mutable borrow. -/
theorem Env.exitLiveStep {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    Env.ExitLiveStep D Δ Γ := by
  intro Ω hinv hpre hdead hod hstar
  obtain ⟨Ω₁, hr₁, hinv₁, hpre₁, hto₁, hft₁, hhid₁, hanc₁, hvar₁, hom₁, π, x, root, ℓ, α₀,
    τ_p_0, τ_p, v_c, hget, hrr, hpa, hnv, hα₀, hnp⟩ :=
    Env.exitLiveCascade Ω hinv hpre hdead hod hstar
  obtain ⟨Ω₂, hr₂, hinv₂, hpre₂, hto₂, hft₂, hhid₂, hanc₂, hvar₂, hom₂⟩ :=
    Env.exitLivePin hinv₁ hpre₁ hget hrr hpa hnv hα₀ hnp
  exact ⟨Ω₂, hr₁.trans hr₂, hinv₂, hpre₂, hto₂.trans hto₁, hft₁.trans hft₂,
    hhid₂.trans hhid₁, hanc₂.trans hanc₁, fun hx => hvar₁ (hvar₂ hx), by omega⟩

/-- **P-NP's pins at the End exit in every frame, with L7.2 on its real body** (design v17 §3.4,
    R15.1, R16.1, R16.5, R17.5), by induction on the number of mutable borrows not below a `⊥`:
    run the outer dead pins (`end_pins_outer`) and the current-frame dead pins
    (`end_pins_dead_pending`); while a live pin is pending in some frame, take a live step
    (`Env.exitLiveStep`). When all are done, the pending form of L7.2 holds
    (`Env.HiddenPinned2Pending.of_outerPending`, `Env.SimInvariantPending.outerLivePending`) and
    `sim_inv` holds with L7.2 on its real body
    (`Env.SimInvariantPending.toSimInvariant_exit`). This is the replacement of `end_pins_aux`
    (whose L7.2 is the stage-7 alias); the outer frames are kept up to `Call.FrameTransport`. -/
theorem end_pins_exit {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (n : Nat) (Ω : Env), Ω.openMbCount = n →
      Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω →
      ∃ Ω₁, Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
        Call.FrameTransport Ω.outFrames Ω₁.outFrames ∧ Ω₁.hidden = Ω.hidden ∧
        Ω₁.anchors.Perm Ω.anchors ∧
        ∀ {ρ : Path} {name : String} {w : Value},
          EnvRead Ω₁ ρ (.var name w) → EnvRead Ω ρ (.var name w) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Ω hn hinv hpre
  obtain ⟨Ω₁, hr₁, hinv₁, hpre₁, hto₁, hhid₁, hanc₁, hod₁, -, -, hom₁, hft₁, hvar₁, -⟩ :=
    end_pins_outer _ Ω rfl hinv hpre
  obtain ⟨Ω₂, hr₂, hinv₂, hpre₂, hto₂, hout₂, hhid₂, hanc₂, hvar₂, hdead₂, -, hom₂, hod₂⟩ :=
    end_pins_dead_pending _ Ω₁ rfl hinv₁ hpre₁
  have hod := hod₂ hod₁
  have hft₂ : Call.FrameTransport Ω.outFrames Ω₂.outFrames :=
    hft₁.trans (Call.FrameTransport.of_outFrames_eq hout₂)
  by_cases hstar : Env.ExitLiveHiddenViewAll Γ Ω₂
  · have hp2 : Env.HiddenPinned2Pending Γ Ω₂ :=
      Env.HiddenPinned2Pending.of_outerPending hinv₂.hiddenPinnedPending hinv₂.varFrozen
        hinv₂.hiddenWf hod (hinv₂.outerLivePending hstar)
    exact ⟨Ω₂, hr₁.trans hr₂, hinv₂.toSimInvariant_exit hp2 hdead₂ (hinv₂.exitLivePinned hstar.cur),
      hto₂.trans hto₁, hft₂, hhid₂.trans hhid₁, hanc₂.trans hanc₁, fun hx => hvar₁ (hvar₂ hx)⟩
  · obtain ⟨Ω₃, hr₃, hinv₃, hpre₃, hto₃, hft₃, hhid₃, hanc₃, hvar₃, hom₃⟩ :=
      Env.exitLiveStep Ω₂ hinv₂ hpre₂ hdead₂ hod hstar
    obtain ⟨Ω₄, hr₄, hinv₄, hto₄, hft₄, hhid₄, hanc₄, hvar₄⟩ :=
      ih _ (by omega) Ω₃ rfl hinv₃ hpre₃
    exact ⟨Ω₄, hr₁.trans (hr₂.trans (hr₃.trans hr₄)), hinv₄,
      hto₄.trans (hto₃.trans (hto₂.trans hto₁)), (hft₂.trans hft₃).trans hft₄,
      hhid₄.trans (hhid₃.trans (hhid₂.trans hhid₁)),
      hanc₄.trans (hanc₃.trans (hanc₂.trans hanc₁)),
      fun hx => hvar₁ (hvar₂ (hvar₃ (hvar₄ hx)))⟩

/-- **The live step of P-NP at the End exit, carrying the caller kill-steps** (design v17 R18.1,
    R18.4 (2)): `Env.ExitLiveStep`, whose step moreover carries `Call.Env.KillCarry` in `Γ` for
    every tracked set of frozen lifetimes satisfying `Ar k` at each depth `k` (the arrivals of the
    call body, the only tracked lifetimes the carry's consumer reads, `reports/bc3-assess-g17.md`
    §2, §4 (i) 2; depth-indexed as `Env.postPhaseWrap`'s, `reports/bc3-swap-l7l8-aliases.md`
    Round 64).
    Proof-side; used only as an explicit hypothesis of
    `end_pins_exit_carry`, never assumed by a placeholder proof. Its outer NORM case needs R18.2's Cross_live,
    argued by persistence from the call entry and give-back typing, i.e. by reachability, not from
    `sim_inv` (`reports/bc3-migrate-P3.md` Round 77). -/
def Env.ExitLiveStepCarry (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx)
    (Ar : Nat → Lifetime → Prop) : Prop :=
  ∀ Ω : Env, Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω →
    Env.ExitDeadPinned Γ Ω → Env.ExitOuterDeadPinned Γ Ω → ¬ Env.ExitLiveHiddenViewAll Γ Ω →
    ∃ Ω', Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantPending D Δ Γ Ω' ∧
      Env.EndPinPremises D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC ∧
      Call.FrameTransport Ω.outFrames Ω'.outFrames ∧
      Ω'.hidden = Ω.hidden ∧ Ω'.anchors.Perm Ω.anchors ∧
      (∀ {ρ : Path} {name : String} {w : Value},
        EnvRead Ω' ρ (.var name w) → EnvRead Ω ρ (.var name w)) ∧
      Ω'.openMbCount < Ω.openMbCount ∧
      ∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen ∧ Ar k a) →
        Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω'

/-- **`end_pins_exit` carrying the caller kill-steps** (`Env.KillCarry.endPinsExit` of design v17
    R18.4 (1)): the pass of `end_pins_exit`, with its live steps taken from `hlc`, carries
    `Call.Env.KillCarry` in `Γ` for every tracked set `L` of frozen lifetimes satisfying `Ar k` at
    each depth `k` (the
    restricted carry of `Env.postPhaseWrap`, `reports/bc3-assess-g17.md` §4 (i) 2) and any caller
    frozen sets `Φ`: the outer dead pins by `Call.Env.KillCarry.pin` (`end_pins_outer`), the
    current-frame dead pins by `Call.Env.KillCarry.of_outFrames_eq` (outer frames, hidden
    lifetimes and anchor pairs kept), the live steps by `hlc`. -/
theorem end_pins_exit_carry {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ar : Nat → Lifetime → Prop} (hlc : Env.ExitLiveStepCarry D Δ Γ Ar) :
    ∀ (n : Nat) (Ω : Env), Ω.openMbCount = n →
      Env.SimInvariantPending D Δ Γ Ω → Env.EndPinPremises D Δ Γ Ω →
      ∃ Ω₁, Reorg D Δ Γ Ω Γ Ω₁ ∧ Env.SimInvariant D Δ Γ [] Ω₁ ∧ Ω₁.toBC = Ω.toBC ∧
        Call.FrameTransport Ω.outFrames Ω₁.outFrames ∧ Ω₁.hidden = Ω.hidden ∧
        Ω₁.anchors.Perm Ω.anchors ∧
        (∀ {ρ : Path} {name : String} {w : Value},
          EnvRead Ω₁ ρ (.var name w) → EnvRead Ω ρ (.var name w)) ∧
        ∀ L Φ : Nat → Finset Lifetime, (∀ k a, a ∈ L k → a ∈ Γ.frozen ∧ Ar k a) →
          Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω₁ := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Ω hn hinv hpre
  obtain ⟨Ω₁, hr₁, hinv₁, hpre₁, hto₁, hhid₁, hanc₁, hod₁, -, -, hom₁, hft₁, hvar₁, hkc₁⟩ :=
    end_pins_outer _ Ω rfl hinv hpre
  obtain ⟨Ω₂, hr₂, hinv₂, hpre₂, hto₂, hout₂, hhid₂, hanc₂, hvar₂, hdead₂, -, hom₂, hod₂⟩ :=
    end_pins_dead_pending _ Ω₁ rfl hinv₁ hpre₁
  have hod := hod₂ hod₁
  have hft₂ : Call.FrameTransport Ω.outFrames Ω₂.outFrames :=
    hft₁.trans (Call.FrameTransport.of_outFrames_eq hout₂)
  have hkc₂ : ∀ L Φ : Nat → Finset Lifetime, Call.Env.KillCarry D Δ L Φ Γ Ω Γ Ω₂ :=
    fun L Φ => (hkc₁ L Φ Γ).trans (Call.Env.KillCarry.of_outFrames_eq hout₂
      (fun a ha => by rwa [hhid₂] at ha) fun q hq => hanc₂.mem_iff.mpr hq)
  by_cases hstar : Env.ExitLiveHiddenViewAll Γ Ω₂
  · have hp2 : Env.HiddenPinned2Pending Γ Ω₂ :=
      Env.HiddenPinned2Pending.of_outerPending hinv₂.hiddenPinnedPending hinv₂.varFrozen
        hinv₂.hiddenWf hod (hinv₂.outerLivePending hstar)
    exact ⟨Ω₂, hr₁.trans hr₂, hinv₂.toSimInvariant_exit hp2 hdead₂ (hinv₂.exitLivePinned hstar.cur),
      hto₂.trans hto₁, hft₂, hhid₂.trans hhid₁, hanc₂.trans hanc₁, fun hx => hvar₁ (hvar₂ hx),
      fun L Φ _ => hkc₂ L Φ⟩
  · obtain ⟨Ω₃, hr₃, hinv₃, hpre₃, hto₃, hft₃, hhid₃, hanc₃, hvar₃, hom₃, hkc₃⟩ :=
      hlc Ω₂ hinv₂ hpre₂ hdead₂ hod hstar
    obtain ⟨Ω₄, hr₄, hinv₄, hto₄, hft₄, hhid₄, hanc₄, hvar₄, hkc₄⟩ :=
      ih _ (by omega) Ω₃ rfl hinv₃ hpre₃
    exact ⟨Ω₄, hr₁.trans (hr₂.trans (hr₃.trans hr₄)), hinv₄,
      hto₄.trans (hto₃.trans (hto₂.trans hto₁)), (hft₂.trans hft₃).trans hft₄,
      hhid₄.trans (hhid₃.trans (hhid₂.trans hhid₁)),
      hanc₄.trans (hanc₃.trans (hanc₂.trans hanc₁)),
      fun hx => hvar₁ (hvar₂ (hvar₃ (hvar₄ hx))),
      fun L Φ hL => ((hkc₂ L Φ).trans (hkc₃ L Φ hL)).trans (hkc₄ L Φ hL)⟩

end BorrowCheck.LLBCA

end
