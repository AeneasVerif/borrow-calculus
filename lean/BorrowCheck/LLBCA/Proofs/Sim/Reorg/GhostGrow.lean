module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedTransportGrow
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Sim.Core.Monotonicity

@[expose] public section

/-!
# Adding ghosts below the frozen lifetimes (B18, WP1-ghost)

The pre-call ghost `γ` of a pointer call turns a live lifetime of the caller's context into a
ghost (`Reorg-FreshGhost`, then `Reorg-AddConstraint` below every live lifetime). The underlying
BC context does not change; only the set of ghosts grows. `LftCtx.GhostGrow Γ Γ'` is this
situation: same BC context and anchors, `Γ.ghosts ⊆ Γ'.ghosts`, and every new ghost is a
lifetime of `Γ` that no frozen lifetime of `Γ` is below.

The weakening lemmas of the invariant (`Env.WellFormedAndLive.mono`, `Value.WellFormed.mono`,
…) keep the ghosts or shrink them (their O1, `TransSub`, asks `G′ ⊆ G`). Growing the ghosts is
sound for the links read at `±Γ` when the new ghosts are lifetimes of `Γ` (the binders opened by
`-FnPtr-Pos` are fresh for them: `Polarity.TransRelG`) and no frozen lifetime is below a new
ghost (the anchors of `Safe-Anchor`, live in `kill(Γ, G)`, stay live in `kill(Γ, G′)`:
`ProtT.grow`). The typings at `∘` follow `kill(Γ, G) ≤ kill(Γ, G′)` (`Ctx.Le.killSet_subset`).
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Lifetime LftLe LftLive LftDead)

/-- `Γ'` is `Γ` with more ghosts (proof-only): same BC context and anchors, and every new ghost
    is a lifetime of `Γ` below which no frozen lifetime of `Γ` lies. -/
structure LftCtx.GhostGrow (Γ Γ' : LftCtx) : Prop where
  bc : Γ'.toLftCtx = Γ.toLftCtx
  anchors : Γ'.anchors = Γ.anchors
  sub : Γ.ghosts ⊆ Γ'.ghosts
  newLft : ∀ g ∈ Γ'.ghosts, g ∉ Γ.ghosts → g ∈ Γ.toLftCtx.lifetimes
  newFrozen : ∀ g ∈ Γ'.ghosts, g ∉ Γ.ghosts → ∀ r ∈ Γ.frozen,
    ¬ LftLe Γ.toLftCtx (some r) (some g)

/-- A reading context `X'` of the grown context (`Γ'` itself, or a killed context): the same BC
    context as `X`, with the ghosts of `X` and possibly new ghosts of `Γ'` (proof-only). -/
structure LftCtx.ReadGrow (Γ Γ' X X' : LftCtx) : Prop where
  bc : X'.toLftCtx = X.toLftCtx
  sub : X.ghosts ⊆ X'.ghosts
  new : ∀ g ∈ X'.ghosts, g ∈ X.ghosts ∨ (g ∈ Γ'.ghosts ∧ g ∉ Γ.ghosts)

theorem LftCtx.GhostGrow.read {Γ Γ' : LftCtx} (h : Γ.GhostGrow Γ') : LftCtx.ReadGrow Γ Γ' Γ Γ' :=
  ⟨h.bc, h.sub, fun g hg => by
    by_cases hgΓ : g ∈ Γ.ghosts
    · exact Or.inl hgΓ
    · exact Or.inr ⟨hg, hgΓ⟩⟩

theorem LftCtx.ReadGrow.kill {Γ Γ' X X' : LftCtx} (h : LftCtx.ReadGrow Γ Γ' X X')
    (α : Option Lifetime) : LftCtx.ReadGrow Γ Γ' (X.kill α) (X'.kill α) := by
  have hk : (X'.kill α).toLftCtx = (X.kill α).toLftCtx := by
    change X'.toLftCtx.kill α = X.toLftCtx.kill α
    rw [h.bc]
  refine ⟨hk, fun g hg => ?_, fun g hg => ?_⟩
  · obtain ⟨hgX, hgl⟩ := Finset.mem_inter.mp hg
    refine Finset.mem_inter.mpr ⟨h.sub hgX, ?_⟩
    rw [h.bc]
    exact hgl
  · obtain ⟨hgX, hgl⟩ := Finset.mem_inter.mp hg
    rcases h.new g hgX with hg' | hg'
    · refine Or.inl (Finset.mem_inter.mpr ⟨hg', ?_⟩)
      rw [← h.bc]
      exact hgl
    · exact Or.inr hg'

theorem LftCtx.ReadGrow.ctxLe {Γ Γ' X X' : LftCtx} (h : LftCtx.ReadGrow Γ Γ' X X') :
    BC.Ctx.Le X.toLftCtx X'.toLftCtx := by
  rw [h.bc]
  exact BC.Ctx.Le.refl _

theorem LftCtx.ReadGrow.killGhostsLe {Γ Γ' X X' : LftCtx} (h : LftCtx.ReadGrow Γ Γ' X X') :
    BC.Ctx.Le X.killGhosts X'.killGhosts := by
  change BC.Ctx.Le (X.toLftCtx.killSet X.ghosts) (X'.toLftCtx.killSet X'.ghosts)
  rw [h.bc]
  exact BC.Ctx.Le.killSet_subset _ h.sub

/-- The per-subset weakening of a reading context of the grown context (RC-22: a leaf keeps its
    subset of ghosts). -/
theorem LftCtx.ReadGrow.killSub {Γ Γ' X X' : LftCtx} (h : LftCtx.ReadGrow Γ Γ' X X')
    (ε : Polarity) : KillSubPol ε X.toLftCtx X'.toLftCtx X.ghosts X'.ghosts :=
  KillSubPol.of_killSub (KillSub.of_le_sub h.ctxLe h.sub)

theorem LftCtx.GhostGrow.anchorT {Γ Γ' : LftCtx} (h : Γ.GhostGrow Γ') : AnchorT Γ Γ' :=
  fun _ _ _ ha => h.anchors ▸ ha

theorem LftCtx.GhostGrow.frozen_eq {Γ Γ' : LftCtx} (h : Γ.GhostGrow Γ') :
    Γ'.frozen = Γ.frozen :=
  congrArg BC.LftCtx.frozen h.bc

/-- The protection of the links moves to the grown context: same BC context and anchors, and a
    leaf keeps its subset of ghosts (RC-22), so no new ghost is protected against. -/
theorem ProtT.grow {Γ Γ' : LftCtx} {G G' : Finset Lifetime} (hgr : Γ.GhostGrow Γ') :
    ProtT Γ Γ' G G' := by
  refine ⟨fun r hl => hgr.bc ▸ hl, fun G₀ _ _ r hr hanc hk => ⟨hgr.frozen_eq ▸ hr,
    fun g hg => hgr.anchors ▸ hanc g (Finset.mem_inter.mp hg).1, ?_⟩⟩
  rw [BC.LftLive.killSet_iff] at hk ⊢
  rw [hgr.bc]
  exact ⟨hk.1, fun ⟨g, hg, hle⟩ => hk.2 ⟨g, (Finset.mem_inter.mp hg).1, hle⟩⟩

/-- The polarity `±Γ` moves to `±Γ'` for a reading context of the grown context. -/
theorem Polarity.TransRelG.grow_pm {Γ Γ' X X' : LftCtx} (hgr : Γ.GhostGrow Γ')
    (hX : LftCtx.ReadGrow Γ Γ' X X') :
    Polarity.TransRelG X.ghosts X'.ghosts (.pm Γ) (.pm Γ') := by
  refine ⟨Γ', rfl, ProtT.grow hgr, fun g hg => ?_⟩
  rcases hX.new g hg with hg | ⟨hg₁, hg₂⟩
  · exact Finset.mem_union_left _ hg
  · exact Finset.mem_union_right _ (hgr.newLft g hg₁ hg₂)

theorem Polarity.TransRelG.grow_pos {Γ Γ' X X' : LftCtx} (hgr : Γ.GhostGrow Γ')
    (hX : LftCtx.ReadGrow Γ Γ' X X') :
    Polarity.TransRelG X.ghosts X'.ghosts (.pos Γ) (.pos Γ') := by
  refine ⟨Γ', rfl, ProtT.grow hgr, fun g hg => ?_⟩
  rcases hX.new g hg with hg | ⟨hg₁, hg₂⟩
  · exact Finset.mem_union_left _ hg
  · exact Finset.mem_union_right _ (hgr.newLft g hg₁ hg₂)

/-- **A link grows with the ghosts**: read in a reading context of `Γ` at its ghosts and
    protected in `Γ`, it is read in the corresponding reading context of `Γ'` at its ghosts and
    protected in `Γ'`. -/
theorem SubtypeMixed.grow_pm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' X X' : LftCtx}
    {Α : BC.LftSet} {τ τ' : BC.Value} (hgr : Γ.GhostGrow Γ') (hX : LftCtx.ReadGrow Γ Γ' X X')
    (h : SubtypeMixed D Δ X X.ghosts (.pm Γ) Α τ τ') :
    SubtypeMixed D Δ X' X'.ghosts (.pm Γ') Α τ τ' :=
  h.transport_polG hX.ctxLe (hX.killSub _) (AlphaRetargetIn.refl _ _)
    (Polarity.TransRelG.grow_pm hgr hX)

theorem SharedSubtypeMixed.grow_pos {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' X X' : LftCtx}
    {τ τ' : BC.Value} (hgr : Γ.GhostGrow Γ') (hX : LftCtx.ReadGrow Γ Γ' X X')
    (h : SharedSubtypeMixed D Δ X X.ghosts (.pos Γ) τ τ') :
    SharedSubtypeMixed D Δ X' X'.ghosts (.pos Γ') τ τ' :=
  h.transport_polG hX.ctxLe (hX.killSub _) (Polarity.TransRelG.grow_pos hgr hX)

theorem SharedSubtypeMixed.grow_pm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' X X' : LftCtx}
    {τ τ' : BC.Value} (hgr : Γ.GhostGrow Γ') (hX : LftCtx.ReadGrow Γ Γ' X X')
    (h : SharedSubtypeMixed D Δ X X.ghosts (.pm Γ) τ τ') :
    SharedSubtypeMixed D Δ X' X'.ghosts (.pm Γ') τ τ' :=
  h.transport_polG hX.ctxLe (hX.killSub _) (Polarity.TransRelG.grow_pm hgr hX)

/-- **LLBCα forgettability at `±` grows with the ghosts** (RC-16a): its premises move as the
    links do (`SubtypeMixed.grow_pm`), the killed ones at the ghosts of the context. -/
theorem ForgettablePol.grow_pm {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Α : BC.LftSet} {inside : Bool} {v : Value} (hgr : Γ.GhostGrow Γ')
    (h : ForgettablePol D Δ Γ (.pm Γ) Α inside v) :
    ForgettablePol D Δ Γ' (.pm Γ') Α inside v :=
  h.map
    (fun hf => hf.transport_polG hgr.read.ctxLe (hgr.read.killSub _) (AlphaRetargetIn.refl _ _)
      (Polarity.TransRelG.grow_pm hgr hgr.read))
    (fun hs => hs.transport_polG hgr.read.ctxLe (hgr.read.killSub _) (AlphaRetargetIn.refl _ _)
      (Polarity.TransRelG.grow_pm hgr hgr.read))
    (fun hs => hs.transport_polG (hgr.read.ctxLe.kill _) (KillSubPol.kill_both (hgr.read.killSub _) _)
      (AlphaRetargetIn.refl _ _) (Polarity.TransRelG.grow_pm hgr hgr.read))
    hgr.read.ctxLe.lftDead hgr.read.ctxLe.lftLe

theorem subtypeSequence.grow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {τ_f : BC.Value} {τs : List BC.Value} (hgr : Γ.GhostGrow Γ')
    (h : subtypeSequence D Δ Γ Α τ_f τs) : subtypeSequence D Δ Γ' Α τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih => exact ⟨h.1.grow_pm hgr hgr.read, ih h.2⟩

/-- **A pin grows with the ghosts** (read in a reading context `X` of `Γ`, protected in `Γ`). -/
theorem PinProt.grow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' X X' : LftCtx} {f : String}
    {τs : List BC.Value} {τ : BC.Value} {allowDead : Bool} (hgr : Γ.GhostGrow Γ')
    (hX : LftCtx.ReadGrow Γ Γ' X X') (h : PinProt D Δ X Γ f τs τ allowDead) :
    PinProt D Δ X' Γ' f τs τ allowDead := by
  obtain ⟨f_d, n, C, τs_k, τ_o, βs, κs, τs', hf, rfl, hfr, hlenκ, hlen, hre, hsub, hcall⟩ := h
  have hXb : X'.toLftCtx = X.toLftCtx := hX.bc
  have hΓb : Γ'.toLftCtx = Γ.toLftCtx := hgr.bc
  have hgb : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts := hgr.read.killGhostsLe
  refine ⟨f_d, n, C, τs_k, τ_o, βs, κs, τs', hf, rfl, ?_, hlenκ, hlen, ?_,
    hsub.grow_pm hgr hX, ?_⟩
  · rw [hXb, hΓb]
    exact hfr
  · intro j hj
    refine BC.Value.LftRel.mono (fun x x' hx => ?_) (hre j hj)
    rcases hx with rfl | ⟨hx, hx'⟩
    · exact Or.inl rfl
    · refine Or.inr ⟨fun hl => ?_, ?_⟩
      · rcases x with _ | a
        · exact hl
        · exact hl.not_dead (hgb.lftDead (BC.LftDead.some_iff.mpr hx))
      · simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_image] at hx' ⊢
        rcases hx' with h | ⟨a, ha, h⟩
        · exact Or.inl h
        · exact Or.inr ⟨a, hgr.sub ha, h⟩
  · rw [hXb]
    exact hcall

theorem Pin.grow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {f : String}
    {τs : List BC.Value} {τ : BC.Value} {allowDead : Bool} (hgr : Γ.GhostGrow Γ')
    (h : Pin D Δ Γ f τs τ allowDead) : Pin D Δ Γ' f τs τ allowDead :=
  PinProt.grow hgr hgr.read h

/-- `Value.WellFormed.fnPtr_mono` when the ghosts grow (`LftCtx.GhostGrow`). -/
theorem Value.WellFormed.fnPtr_grow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LLBCA.LftCtx}
    {Α : BC.LftSet} {allowDead : Bool} {f : String}
    {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value} (hD : D.WellFormed) (hgr : Γ.GhostGrow Γ')
    (hwf : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α allowDead) :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ' Α allowDead := by
  have hΓΓ' : BC.Ctx.Le Γ Γ' := hgr.read.ctxLe
  have hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α := fun _ α hd => by
    have hb : Γ'.toLftCtx = Γ.toLftCtx := hgr.bc
    change BC.LftDead Γ'.toLftCtx α at hd
    rw [hb] at hd
    exact hd
  obtain ⟨f_d, hf, -⟩ := id hwf
  have hstar := Value.WellFormed.fnPtr_star hf hwf
  have hwτs : ∀ τ ∈ (if allowDead then τs.map (BC.Value.endDeadLifetimes Γ) else τs),
      BC.Value.WellFormed D Δ.toBC τ := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hwfs, -⟩ := id hwf
    intro τ hτ
    cases allowDead with
    | false => exact hwfs τ (by simpa using hτ)
    | true =>
        obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (by simpa using hτ)
        exact BC.Value.wellFormed_mapOptLifetimesNoLayout hD _ (hwfs u hu)
  refine Value.WellFormed.fnPtr_of_star hf hwf (Pin.grow hgr hwf.fnPtr_pin.1)
    (fun n C₀ τs_fn τ' heq j τ_j hj hF => hF.mono hΓΓ' (fun x hx => ?_) (fun x hx => ?_)) ?_
    (Pin.grow hgr hwf.fnPtr_pinVisible)
  · exact Finset.mem_union_right _ (BC.Values.mem_foldl_allLifetimes_iff.mpr
      (Or.inr ⟨τ_j, List.mem_of_getElem? hj, hx⟩))
  · subst heq
    simp only [BC.Value.allLifetimes, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl hx))
  have hS : (if allowDead then τs.map (BC.Value.endDeadLifetimes Γ') else τs) =
      (if allowDead then τs.map (BC.Value.endDeadLifetimes Γ) else τs).map
        (BC.Value.endDeadLifetimes Γ') := by
    cases allowDead with
    | false =>
        simp only [Bool.false_eq_true, if_false] at hstar ⊢
        exact (fnPtrArgs_endDead_self fun τ hτ =>
          (hstar.1 τ hτ).mono (live_of_deadBack (hDeadBack rfl))).symm
    | true =>
        simp only [if_true, List.map_map, Function.comp_def]
        exact List.map_congr_left fun τ _ =>
          (endDead_endDead_of fun x _ hd => hΓΓ'.lftDead hd).symm
  rw [hS]
  exact hstar.mono hD hΓΓ' hwτs


/-- `Value.WellFormed.mono` when the ghosts grow (`LftCtx.GhostGrow`): the typings at `∘`
    follow `kill(Γ, G) ≤ kill(Γ, G′)`, the links at `±Γ` and the pins move by
    `SubtypeMixed.grow_pm` and `Pin.grow`. -/
theorem Value.WellFormed.grow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Α : BC.LftSet}
    {allowDead : Bool} {v : Value} (hD : D.WellFormed) (hgr : Γ.GhostGrow Γ')
    (hwf : v.WellFormed D Δ Γ Α allowDead) :
    v.WellFormed D Δ Γ' Α allowDead := by
  have hΓΓ' : BC.Ctx.Le Γ Γ' := hgr.read.ctxLe
  have hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts := hgr.read.killGhostsLe
  have hFrozenSubset : Γ.frozen ⊆ Γ'.frozen := fun _ h => hgr.frozen_eq ▸ h
  have hDeadBack : allowDead = false →
      ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α := fun _ α hd => by
    have hb : Γ'.toLftCtx = Γ.toLftCtx := hgr.bc
    change BC.LftDead Γ'.toLftCtx α at hd
    rw [hb] at hd
    exact hd
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet} {allowDead : Bool},
      (allowDead = false →
        ∀ α : Option Lifetime, BC.LftDead Γ' α → BC.LftDead Γ α) →
      v.WellFormed D Δ Γ Α allowDead →
      sizeOf v < n → v.WellFormed D Δ Γ' Α allowDead := by
    intro n
    induction n with
    | zero =>
        intro v Α allowDead hDeadBack hwf hsize
        omega
    | succ n ih =>
        intro v Α allowDead hDeadBack hwf hsize
        cases v with
        | lit q lv => trivial
        | fnPtr f τs τ_fn => exact Value.WellFormed.fnPtr_grow hD hgr hwf
        | ifThenElse s b v τ_i_0 τ =>
            exact ⟨ih hDeadBack hwf.1 (by simp at hsize; omega), hwf.2.1, hwf.2.2.1,
              hwf.2.2.2.1.mono hΓΓ' hg, hwf.2.2.2.2⟩
        | var name v =>
            obtain ⟨τ, hlookup, hwfInner, htype, hvalueFrozen, hwfτ,
              hforget⟩ := hwf
            exact ⟨τ, hlookup,
              ih (fun h => absurd h (by simp)) hwfInner (by simp_all; omega),
              htype.mono hΓΓ' hg, hvalueFrozen.mono hFrozenSubset, hwfτ,
              fun hconstraint => (hforget hconstraint).mono hΓΓ' hg⟩
        | tuple vs =>
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf (Value.tuple vs) < n + 1 →
                Values.WellFormed D Δ Γ' Α vs allowDead := by
              intro vs
              induction vs with
              | nil =>
                  intro hwf hsize
                  trivial
              | cons v vs ihTail =>
                  intro hwf hsize
                  exact ⟨ih hDeadBack hwf.1 (by simp at hsize; omega),
                    ihTail hwf.2 (by simp at hsize ⊢; omega)⟩
            exact listKey vs hwf hsize
        | mutLoan _ _ _ _ _ _ =>
            exact ⟨hΓΓ'.lftLe hwf.1,
              fun hvis => hΓΓ'.lftDead (hwf.2.1 hvis),
              hwf.2.2.1.grow hgr,
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | mutBorrow _ _ _ _ _ v =>
            exact ⟨hΓΓ'.lftLe hwf.1, hwf.2.1, hwf.2.2.1.mono hΓΓ' hg,
              (ih hDeadBack hwf.2.2.2.1 (by simp_all; omega)).change_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'), hwf.2.2.2.2⟩
        | resLoan =>
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            exact ⟨hΓΓ'.lftLe ha, hΓΓ'.lftLe hb, hΓΓ'.lftLe hab,
              (ih hDeadBack hc (by simp at hsize; omega)).change_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'), hcp, hpf, hs.grow hgr,
              fun hv => ⟨hΓΓ'.lftDead (hh hv).1, (hh hv).2.1.grow_pm hgr hgr.read,
                (hh hv).2.2.grow_pm hgr⟩, fun hv => hΓΓ'.lftDead (hvis hv), hp, hf, hts⟩
        | resBorrow =>
            obtain ⟨ha, hb, hab, hres, hs, hc, hpin, hp, hf, hts⟩ := hwf
            exact ⟨hΓΓ'.lftLe ha, hΓΓ'.lftLe hb, hΓΓ'.lftLe hab,
              fun hr => hΓΓ'.lftDead (hres hr),
              (hs.grow hgr).retarget_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hc, hpin.grow_pm hgr hgr.read, hp, hf, hts⟩
        | activatedResLoan =>
            exact ⟨hΓΓ'.lftDead hwf.1, hwf.2.1,
              ih hDeadBack hwf.2.2.1 (by simp at hsize; omega), hwf.2.2.2.grow_pm hgr hgr.read⟩
        | activatedResBorrow =>
            exact ⟨hwf.1, ih hDeadBack hwf.2.1 (by simp at hsize; omega),
              hwf.2.2.grow_pm hgr hgr.read⟩
        | cyclicResLoan =>
            exact ⟨hΓΓ'.lftLe hwf.1, fun hv => hΓΓ'.lftDead (hwf.2.1 hv),
              hwf.2.2.1.grow hgr,
              ih (fun h => absurd h (by simp)) hwf.2.2.2.1 (by simp at hsize; omega),
              hwf.2.2.2.2.1.grow_pm hgr, hwf.2.2.2.2.2⟩
        | cyclicResBorrow =>
            exact ⟨hΓΓ'.lftLe hwf.1,
              (CyclicCover.mono hΓΓ' hDeadBack hwf.2.1).retarget
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hwf.2.2.1, hwf.2.2.2.1.grow_pm hgr hgr.read,
              (hwf.2.2.2.2.1.grow hgr).retarget_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hwf.2.2.2.2.2⟩
        | deadMutBorrow _ _ _ _ _ =>
            exact ⟨hwf.1, hΓΓ'.lftDead hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
              hwf.2.2.2.2.1.mono hΓΓ' hg, hwf.2.2.2.2.2.1.mono hΓΓ' hg, hwf.2.2.2.2.2.2⟩
        | cyclicMutLoan _ _ _ _ _ _ =>
            exact ⟨fun hvis => hΓΓ'.lftDead (hwf.1 hvis),
              CyclicCover.mono hΓΓ' hDeadBack hwf.2.1,
              hwf.2.2.1.grow hgr,
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | cyclicMutBorrow _ _ _ _ _ _ _ v =>
            exact ⟨hwf.1, hΓΓ'.lftDead hwf.2.1,
              hwf.2.2.1.grow_pm hgr hgr.read,
              ih (fun h => absurd h (by simp)) hwf.2.2.2.1 (by simp_all; omega),
              hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1.mono hΓΓ' hg,
              hwf.2.2.2.2.2.2.2.1.mono hΓΓ' hg, hwf.2.2.2.2.2.2.2.2⟩
        | virtualMutLoan _ _ v _ _ =>
            exact ⟨ih hDeadBack hwf.1 (by simp_all; omega),
              hΓΓ'.lftLe hwf.2.1,
              SubtypeMixed.grow_pm hgr (hgr.read.kill _) hwf.2.2.1,
              hwf.2.2.2.1.grow hgr,
              hwf.2.2.2.2.1.grow_pm hgr,
              hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        | fakeMutLoan α v =>
            change v.WellFormed D Δ Γ Α allowDead at hwf
            apply ih hDeadBack hwf
            have hvBound :
                sizeOf v + 1 ≤ sizeOf (Value.fakeMutLoan α v) := by
              simp only [Value.fakeMutLoan.sizeOf_spec]
              omega
            have hvSucc := lt_of_le_of_lt hvBound hsize
            omega
        | shrLoan vis ℓ α v =>
            have hvSize : sizeOf v < n := by
              have hvBound :
                  sizeOf v + 1 ≤ sizeOf (Value.shrLoan vis ℓ α v) := by
                simp only [Value.shrLoan.sizeOf_spec]
                omega
              have hvSucc := lt_of_le_of_lt hvBound hsize
              omega
            refine ⟨fun hvis => ?_, ih hDeadBack hwf.2 hvSize⟩
            rcases hwf.1 hvis with hdead | ⟨γ, hγ, hle, hnd⟩
            · exact Or.inl ⟨hdead.1, hΓΓ'.lftDead hdead.2⟩
            · by_cases hdγ : BC.LftDead Γ' γ
              · by_cases hAD : allowDead = true
                · exact Or.inl ⟨hAD, BC.LftDead.leDead hdγ (hΓΓ'.lftLe hle)⟩
                · exact absurd (hDeadBack (by simpa using hAD) γ hdγ) hnd
              · exact Or.inr ⟨γ, hγ, hΓΓ'.lftLe hle, hdγ⟩
        | shrBorrow _ _ _ _ _ =>
            exact ⟨hΓΓ'.lftLe hwf.1, hwf.2.1.grow_pm hgr hgr.read,
              hwf.2.2.1, hwf.2.2.2⟩
        | deadShrBorrow _ _ _ =>
            exact ⟨hΓΓ'.lftDead hwf.1, hwf.2.1, hwf.2.2.1.grow_pm hgr hgr.read, hwf.2.2.2⟩
        | box v =>
            change v.WellFormed D Δ Γ Α allowDead at hwf
            apply ih hDeadBack hwf
            have hvBound : sizeOf v + 1 ≤ sizeOf (Value.box v) := by
              simp only [Value.box.sizeOf_spec]
              omega
            have hvSucc := lt_of_le_of_lt hvBound hsize
            omega
        | bot vopt _ =>
            cases vopt with
            | none => exact hwf
            | some v =>
                exact ⟨hwf.1.grow_pm hgr, hwf.2.1,
                  ih hDeadBack hwf.2.2.1 (by simp_all; omega), hwf.2.2.2⟩
        | adt T n? cons αs τs vs =>
            simp only [Value.WellFormed] at hwf ⊢
            obtain ⟨⟨T_d, hd, hshape, hα, hτ, hmatch⟩, hvs, hwfa⟩ := hwf
            have listKey : ∀ vs : List Value,
                Values.WellFormed D Δ Γ Α vs allowDead →
                sizeOf vs < n + 1 →
                Values.WellFormed D Δ Γ' Α vs allowDead := by
              intro vs
              induction vs with
              | nil =>
                  intro hwf hsize
                  trivial
              | cons v vs ihTail =>
                  intro hwf hsize
                  exact ⟨ih hDeadBack hwf.1 (by simp at hsize; omega),
                    ihTail hwf.2 (by simp at hsize ⊢; omega)⟩
            have hvsSize : sizeOf vs < n + 1 := by
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            refine ⟨⟨T_d, hd, hshape, hα, hτ, ?_⟩,
              listKey vs hvs hvsSize, hwfa⟩
            obtain ⟨hmlt, hrest⟩ := hmatch
            refine ⟨hmlt, fun τf hτf => ?_⟩
            obtain ⟨hlen, hcompat, htype⟩ := hrest τf hτf
            exact ⟨hlen, hcompat,
              fun hc k hk hk' => (htype hc k hk hk').grow_pm hgr hgr.read⟩
  exact key (sizeOf v + 1) hDeadBack hwf (Nat.lt_succ_self _)

/-- `SharedSubtypeVT.mono` when the ghosts grow. -/
theorem SharedSubtypeVT.grow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {v : Value}
    {τ : BC.Value} (hgr : Γ.GhostGrow Γ') (h : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ Γ' v τ :=
  SharedSubtypeVTP.mono_gen (Γ_b := Γ) (Γ_b' := Γ') (fun X X' => LftCtx.ReadGrow Γ Γ' X X')
    (fun α _ hP => hP.kill α) (fun _ _ hP hpin => PinProt.grow hgr hP hpin)
    (fun _ _ hP hs => hs.grow_pm hgr hP)
    hgr.read.ctxLe hgr.read.killGhostsLe hgr.read h

/-- `Env.WellFormedAndLive.mono` when the ghosts grow (`LftCtx.GhostGrow`). -/
theorem Env.WellFormedAndLive.grow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    (hgr : Γ.GhostGrow Γ') (h : Env.WellFormedAndLive D Δ Γ Ω) :
    Env.WellFormedAndLive D Δ Γ' Ω := by
  have hΓΓ' : BC.Ctx.Le Γ Γ' := hgr.read.ctxLe
  refine
    { declsWf := h.declsWf
      tyVarsWf := by rw [hgr.bc]; exact h.tyVarsWf
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := by
        intro π res vis ℓ a₀ b₀ β α p f ts c hr
        obtain ⟨ρ, res_b, a, b, p', f₀', f', ts', hb, hp, hf⟩ := h.rlToRb hr
        exact ⟨ρ, res_b, a, b, p', f₀', f', ts', hb, hp.grow_pm hgr hgr.read, hf.grow_pm hgr hgr.read⟩
      rbToRl := by
        intro π res_b ℓ a₀ a b₀ b p f_0 f ts hr
        obtain ⟨ρ, res, vis, α, β, p', f', ts', c, hl, hp, hf⟩ := h.rbToRl hr
        exact ⟨ρ, res, vis, α, β, p', f', ts', c, hl, hp.grow_pm hgr hgr.read, hf.grow_pm hgr hgr.read⟩
      crlToCrb := by
        intro π vis ℓ A b₀ b f ts c hr
        obtain ⟨ρ, β, f₀', f', p, ts', hb, ht, hf⟩ := h.crlToCrb hr
        exact ⟨ρ, β, f₀', f', p, ts', hb, ht.grow_pm hgr hgr.read, hf.grow_pm hgr hgr.read⟩
      crbToCrl := by
        intro π ℓ A b₀ β f_0 f p ts hr
        obtain ⟨ρ, vis, b, f', ts', c, hl, ht, hf⟩ := h.crbToCrl hr
        exact ⟨ρ, vis, b, f', ts', c, hl, ht.grow_pm hgr hgr.read, hf.grow_pm hgr hgr.read⟩
      loanUnique := h.loanUnique
      borrowUnique := h.borrowUnique
      symbolicAgreement := fun hr hr' => h.symbolicAgreement hr hr'
      symbolicConditionalAgreement := fun hr hr' => h.symbolicConditionalAgreement hr hr'
      conditionalAgreement := fun hr hr' => h.conditionalAgreement hr hr'
      sbToSl := ?_
      allLive := ?_ }
  · intro p hp
    exact (h.bindingsWf p hp).grow h.declsWf hgr
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel⟩ := h.mlToMb hread
    exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur,
      hborrow, hrel.1, hrel.2.grow_pm hgr hgr.read⟩
  · intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hread
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel⟩ := h.mbToMl hread
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs,
      hloan, hrel.1, hrel.2.grow_pm hgr hgr.read⟩
  · intro π_l vis ℓ A α τ_f τs hread
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype⟩ := h.cmlToCmb hread
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, htype.grow_pm hgr hgr.read⟩
  · intro π_b ℓ A β τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨π_l, vis, α, τ_f, τs, hloan, htype⟩ := h.cmbToCml hread
    exact ⟨π_l, vis, α, τ_f, τs, hloan, htype.grow_pm hgr hgr.read⟩
  · intro π_b ℓ α₀ τ₀ α τ hread
    obtain ⟨π_l, vis, β, v_l, hloan, hle, hsub⟩ := h.sbToSl hread
    exact ⟨π_l, vis, β, v_l, hloan, hΓΓ'.lftLe hle, hsub.grow hgr⟩
  · intro p hp
    rw [hgr.bc]
    exact h.allLive p hp

/-- The core simulation invariant when the ghosts grow. -/
theorem Env.CoreSimInvariant.grow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {held : List Value} {Ω : Env} (hgr : Γ.GhostGrow Γ')
    (h : Env.CoreSimInvariant D Δ Γ held Ω) : Env.CoreSimInvariant D Δ Γ' held Ω :=
  ⟨h.wellFormedAndLive.grow hgr,
    fun hmem hb => (h.anonDroppable hmem hb).grow_pm hgr,
    Env.OuterFramesFrozen.mono (fun _ hr => hgr.frozen_eq ▸ hr) h.outerFrozen⟩

/-- `Copy` when the ghosts grow: `Copy-SharedBorrow` reads `⊢_ghost` at `±` (RC-18), `Copy-FnPtr`
    a pin. -/
theorem Copy.grow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {v v' : Value}
    (h : Copy D Δ Γ v v') : Γ.GhostGrow Γ' → Copy D Δ Γ' v v' := by
  induction h with
  | var hv hv' hc _ ih => exact fun hgr => .var hv hv' hc (ih hgr)
  | lit hv hv' => exact fun _ => .lit hv hv'
  | literalValue hv hv' hq => exact fun _ => .literalValue hv hv' hq
  | shrBorrow hv hv' hs hge =>
      intro hgr
      refine .shrBorrow hv hv' (hs.grow_pm hgr hgr.read) ?_
      rw [hgr.bc]
      exact hge
  | tuple hv hv' hlen _ ih => exact fun hgr => .tuple hv hv' hlen (fun i hi => ih i hi hgr)
  | shrLoan hv _ ih => exact fun hgr => .shrLoan hv (ih hgr)
  | virtualMutLoanSkip hv _ ih => exact fun hgr => .virtualMutLoanSkip hv (ih hgr)
  | fakeMutLoanSkip hv _ ih => exact fun hgr => .fakeMutLoanSkip hv (ih hgr)
  | activatedResBorrowSkip hv _ ih => exact fun hgr => .activatedResBorrowSkip hv (ih hgr)
  | activatedResLoanSkip hv _ ih => exact fun hgr => .activatedResLoanSkip hv (ih hgr)
  | botSkip hv _ ih => exact fun hgr => .botSkip hv (ih hgr)
  | symbolicElim hv hv' _ ih => exact fun hgr => .symbolicElim hv hv' (ih hgr)
  | ifThenElseSkip hv _ ih => exact fun hgr => .ifThenElseSkip hv (ih hgr)
  | ifThenElse hs ht _ hc hval ih =>
      intro hgr
      refine .ifThenElse hs ht (ih hgr) hc ?_
      rw [hgr.bc]
      exact hval
  | fnPtr hv hv' hτ hpin hval =>
      intro hgr
      refine .fnPtr hv hv' hτ (Pin.grow hgr hpin) ?_
      rw [hgr.bc]
      exact hval

/-- **Operand evaluation when the ghosts grow**: the places are read in the unchanged BC
    context, the copies move by `Copy.grow`. -/
theorem EvalOp.grow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω Ω' : Env}
    {op : BC.Operand} {v : Value} (h : EvalOp D Δ Γ Ω op v Ω') :
    Γ.GhostGrow Γ' → EvalOp D Δ Γ' Ω op v Ω' := by
  induction h with
  | move hop hp hm hc hw =>
      intro hgr
      refine .move hop ?_ hm hc hw
      rw [hgr.bc]
      exact hp
  | copy hop hp hc hΩ =>
      intro hgr
      rw [← hgr.bc] at hp
      exact .copy hop hp (hc.grow hgr) hΩ
  | lit hop hv hΩ => exact fun _ => .lit hop hv hΩ
  | literalValue hop hv hΩ => exact fun _ => .literalValue hop hv hΩ
  | tuple hop hv henvs h0 hlast hvalues _ ih =>
      exact fun hgr => .tuple hop hv henvs h0 hlast hvalues (fun i hi => ih i hi hgr)
  | cons hop hv hd hn hlα hlτ hαs hwτ henvs h0 hlast hvalues _ hf hlenf hcompat ih =>
      intro hgr
      refine .cons hop hv hd hn hlα hlτ (fun α hα => ?_) hwτ henvs h0 hlast hvalues
        (fun k hk => ih k hk hgr) hf hlenf hcompat
      rw [hgr.bc]
      exact hαs α hα

end BorrowCheck.LLBCA

end
