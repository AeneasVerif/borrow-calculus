module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FreshBelowGhost
public import BorrowCheck.LLBCA.Proofs.Ghost.MixedTransportLocal

@[expose] public section

/-!
# Transport of the well-formedness to a context without ghosts (B18, WP5-end)

RC-11b argument (iii): after a pointer call outside any other one, the environment is
well formed in the body context `Γ₁ = freeze_ptr(Γ₀)` (ghost `γ`, every live lifetime frozen and
an anchor) and must be well formed in `Γ₂ = kill(Γ₀, {γ})`, which has no ghost. The generic
weakening `Value.WellFormed.mono` does not apply: the frozen anchors of `Γ₁` are neither frozen
nor anchors in `Γ₂` (`TransSub`, `AnchorT`), and `Γ₁.frozen ⊄ Γ₂.frozen`.

`Value.WellFormed.monoL` is the weakening to a target `Γ′` with `Γ′.ghosts = ∅`, in the
permissive mode:
- the links read at `±Γ` become links read at `±Γ′`, whose `-FnPtr-Neg-Kill` leaves, BC in
  `kill(Γ, Γ.ghosts) ≤ Γ′`, become `-FnPtr-Neg-Local` ones (`SubtypeMixed.transport_polL`);
- the frozen variables are read in `Γ′` from a hypothesis on the values (`Value.VarsFrozen`);
- the pins (of the function-pointer values and of the shared views) move along a pin transport
  `EndGhostPinTransport`, taken as a hypothesis: the pin definition is being revised (RC-19,
  RC-21), and the re-instantiations targeting a ghost of `Γ` must be re-chosen in `Γ′`.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Lifetime)

/-- The pin transport of `Value.WellFormed.monoL` (proof-only): a pin read in `X` and protected in
    `Γ` (permissive mode) is a pin read in `X′` and protected in `Γ′`, along a weakening `X ≤ X′`
    (and of the typing contexts) towards a reading context `X′` without ghosts in which the
    ghosts of `Γ` are dead. For `Γ = freeze_ptr(Γ₀)`, `Γ′ = kill(Γ₀, {γ})`, a re-instantiation
    of the dead lifetimes of the type arguments targeting the ghost `γ` (`ReinstDead`, targets
    `{∅} ∪ ghosts`) has to be re-chosen with `∅` in place of `γ` (`γ` is dead in `X′`). -/
def EndGhostPinTransport (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ Γ' : LftCtx) : Prop :=
  ∀ {X X' : LftCtx} {f : String} {τs : List BC.Value} {τ : BC.Value},
    BC.Ctx.Le X.toLftCtx X'.toLftCtx → BC.Ctx.Le X.killGhosts X'.killGhosts →
    X'.ghosts = ∅ → (∀ g ∈ Γ.ghosts, ¬ BC.LftLive X'.toLftCtx g) →
    PinProt D Δ X Γ f τs τ true → PinProt D Δ X' Γ' f τs τ true

/-- A link read at `±Γ` is a link read at `±Γ′` for a target without ghosts. -/
theorem SubtypeMixed.pm_monoL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ Γ Γ.ghosts (.pm Γ) Α τ τ')
    (hΓΓ' : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hng : Γ'.ghosts = ∅) (hlt : Γ'.toLftCtx.lifetimes ⊆ Γ.toLftCtx.lifetimes) :
    SubtypeMixed D Δ Γ' Γ'.ghosts (.pm Γ') Α τ τ' :=
  h.transport_polL hΓΓ' hg (AlphaRetargetIn.refl _ _) ⟨Γ', rfl, hlt, hng⟩

/-- A link read in `kill(Γ, α)` at `±Γ` (RC-8) is one read in `kill(Γ′, α)` at `±Γ′`, for a
    target without ghosts. -/
theorem SubtypeMixed.pm_kill_monoL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {α : Option Lifetime} {Α : BC.LftSet} {τ τ' : BC.Value}
    (h : SubtypeMixed D Δ (Γ.kill α) (Γ.kill α).ghosts (.pm Γ) Α τ τ')
    (hΓΓ' : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hng : Γ'.ghosts = ∅) (hlt : Γ'.toLftCtx.lifetimes ⊆ Γ.toLftCtx.lifetimes) :
    SubtypeMixed D Δ (Γ'.kill α) (Γ'.kill α).ghosts (.pm Γ') Α τ τ' := by
  have hΓk : BC.Ctx.Le (Γ.kill α).toLftCtx (Γ'.kill α).toLftCtx := by
    rw [LftCtx.toLftCtx_kill, LftCtx.toLftCtx_kill]
    exact hΓΓ'.kill _
  have hgk : (Γ'.kill α).ghosts = ∅ :=
    Finset.subset_empty.mp (hng ▸ LftCtx.ghosts_kill_sub Γ' α)
  exact h.transport_polL hΓk (LftCtx.killGhosts_kill_mono hg _) (AlphaRetargetIn.refl _ _)
    ⟨Γ', rfl, hlt, hgk⟩

/-- The LLBCα forgettability read at `±Γ` (RC-16a) is read at `±Γ′` for a target without
    ghosts, its premises moved as the links are (`SubtypeMixed.pm_monoL`). -/
theorem ForgettablePol.pm_monoL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Α : BC.LftSet} {inside : Bool} {v : Value}
    (h : ForgettablePol D Δ Γ (.pm Γ) Α inside v)
    (hΓΓ' : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hng : Γ'.ghosts = ∅) (hlt : Γ'.toLftCtx.lifetimes ⊆ Γ.toLftCtx.lifetimes) :
    ForgettablePol D Δ Γ' (.pm Γ') Α inside v :=
  ForgettablePol.map (ε := .pm Γ) (ε' := .pm Γ')
    (fun hf => hf.transport_polL hΓΓ' hg (AlphaRetargetIn.refl _ _) ⟨Γ', rfl, hlt, hng⟩)
    (fun hs => hs.transport_polL hΓΓ' hg (AlphaRetargetIn.refl _ _) ⟨Γ', rfl, hlt, hng⟩)
    (fun hs => hs.transport_polL (hΓΓ'.kill _) (hg.killSet_kill_both _) (AlphaRetargetIn.refl _ _)
      ⟨Γ', rfl, hlt, hng⟩)
    hΓΓ'.lftDead hΓΓ'.lftLe h

/-- Future-view sequences move to a target without ghosts. -/
theorem subtypeSequence.monoL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Α : BC.LftSet} {τ_f : BC.Value} {τs : List BC.Value}
    (hΓΓ' : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hng : Γ'.ghosts = ∅) (hlt : Γ'.toLftCtx.lifetimes ⊆ Γ.toLftCtx.lifetimes)
    (h : subtypeSequence D Δ Γ Α τ_f τs) :
    subtypeSequence D Δ Γ' Α τ_f τs := by
  induction τs generalizing τ_f with
  | nil => trivial
  | cons τ τs ih => exact ⟨h.1.pm_monoL hΓΓ' hg hng hlt, ih h.2⟩

/-- `relatedMutb` moves to a target without ghosts. -/
theorem relatedMutb.monoL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {α_l₀ α_b₀ : Lifetime} {τ_f τ_p : BC.Value}
    (hΓΓ' : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hng : Γ'.ghosts = ∅) (hlt : Γ'.toLftCtx.lifetimes ⊆ Γ.toLftCtx.lifetimes)
    (h : relatedMutb D Δ Γ α_l₀ α_b₀ τ_f τ_p) :
    relatedMutb D Δ Γ' α_l₀ α_b₀ τ_f τ_p :=
  ⟨h.1, h.2.pm_monoL hΓΓ' hg hng hlt⟩

/-- A shared view moves to a target without ghosts, its pins along the pin transport. -/
theorem SharedSubtypeVT.monoL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {v : Value}
    {τ : BC.Value}
    (hΓΓ' : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hng : Γ'.ghosts = ∅) (hlt : Γ'.toLftCtx.lifetimes ⊆ Γ.toLftCtx.lifetimes)
    (hgd : ∀ g ∈ Γ.ghosts, ¬ BC.LftLive Γ'.toLftCtx g)
    (hpin : EndGhostPinTransport D Δ Γ Γ')
    (h : SharedSubtypeVT D Δ Γ v τ) :
    SharedSubtypeVT D Δ Γ' v τ :=
  SharedSubtypeVTP.mono_gen
    (fun _ X' => X'.ghosts = ∅ ∧ ∀ g ∈ Γ.ghosts, ¬ BC.LftLive X'.toLftCtx g)
    (fun {_ X'} α _ hP => ⟨Finset.subset_empty.mp (hP.1 ▸ LftCtx.ghosts_kill_sub X' α),
      fun g hgΓ hl => hP.2 g hgΓ (by
        by_contra hn
        have hd := (BC.Ctx.Le.kill_self X'.toLftCtx α).lftDead (BC.LftDead.some_iff.mpr hn)
        rw [LftCtx.toLftCtx_kill] at hl
        exact BC.LftDead.some_iff.mp hd hl)⟩)
    (fun hle hgX hP hp => hpin hle hgX hP.1 hP.2 hp)
    (fun hle hgX hP hs => hs.transport_polL hle hgX ⟨Γ', rfl, hlt, hP.1⟩)
    hΓΓ' hg ⟨hng, hgd⟩ h

/-- The function-pointer case of `Value.WellFormed.monoL`: the two pins move along the pin
    transport; the (*) conditions and the forget clauses survive any weakening
    (`FnPtrStar.mono`, `FnPtrForget.mono`). -/
theorem Value.WellFormed.fnPtr_monoL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Α : BC.LftSet} {f : String} {τs : List BC.Value} {τ_fn τ_fn_0 : BC.Value}
    (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hng : Γ'.ghosts = ∅) (hgd : ∀ g ∈ Γ.ghosts, ¬ BC.LftLive Γ'.toLftCtx g)
    (hpin : EndGhostPinTransport D Δ Γ Γ')
    (hwf : (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ Α true) :
    (Value.fnPtr f τs τ_fn τ_fn_0).WellFormed D Δ Γ' Α true := by
  obtain ⟨f_d, hf, -⟩ := id hwf
  have hstar := Value.WellFormed.fnPtr_star hf hwf
  have hwτs : ∀ τ ∈ (if true then τs.map (BC.Value.endDeadLifetimes Γ) else τs),
      BC.Value.WellFormed D Δ.toBC τ := by
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, hwfs, -⟩ := id hwf
    intro τ hτ
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (by simpa using hτ)
    exact BC.Value.wellFormed_mapOptLifetimesNoLayout hD _ (hwfs u hu)
  refine Value.WellFormed.fnPtr_of_star hf hwf (hpin hΓΓ' hg hng hgd hwf.fnPtr_pin.1)
    (fun n C₀ τs_fn τ' heq j τ_j hj hF => hF.mono hΓΓ' (fun x hx => ?_) (fun x hx => ?_)) ?_
    (hpin hΓΓ' hg hng hgd hwf.fnPtr_pinVisible)
  · exact Finset.mem_union_right _ (BC.Values.mem_foldl_allLifetimes_iff.mpr
      (Or.inr ⟨τ_j, List.mem_of_getElem? hj, hx⟩))
  · subst heq
    simp only [BC.Value.allLifetimes, Finset.mem_union]
    exact Or.inl (Or.inl (Or.inl hx))
  have hS : (if true then τs.map (BC.Value.endDeadLifetimes Γ'.toLftCtx) else τs) =
      (if true then τs.map (BC.Value.endDeadLifetimes Γ.toLftCtx) else τs).map
        (BC.Value.endDeadLifetimes Γ'.toLftCtx) := by
    simp only [if_true, List.map_map, Function.comp_def]
    exact List.map_congr_left fun τ _ =>
      (endDead_endDead_of fun x _ hd => hΓΓ'.lftDead hd).symm
  rw [hS]
  exact hstar.mono hD hΓΓ' hwτs

/-- **Weakening of the well-formedness to a context without ghosts** (RC-11b argument (iii),
    permissive mode): the counterpart of `Value.WellFormed.mono` for a target `Γ′` without
    ghosts. The links read at `±Γ` are read at `±Γ′` (`SubtypeMixed.transport_polL`, with no
    protection obligation: the protection contexts only need `lifetimes(Γ′) ⊆ lifetimes(Γ)`),
    the frozen variables of `v` are frozen in `Γ′` (`hvars`) and the pins move along the pin
    transport `hpin`. -/
theorem Value.WellFormed.monoL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Α : BC.LftSet} {v : Value} (hD : D.WellFormed)
    (hΓΓ' : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hng : Γ'.ghosts = ∅) (hlt : Γ'.toLftCtx.lifetimes ⊆ Γ.toLftCtx.lifetimes)
    (hgd : ∀ g ∈ Γ.ghosts, ¬ BC.LftLive Γ'.toLftCtx g)
    (hpin : EndGhostPinTransport D Δ Γ Γ')
    (hvars : v.VarsFrozen Γ'.toLftCtx)
    (hwf : v.WellFormed D Δ Γ Α true) :
    v.WellFormed D Δ Γ' Α true := by
  have hnoDeadBack : true = false → ∀ α : Option Lifetime,
      BC.LftDead Γ'.toLftCtx α → BC.LftDead Γ.toLftCtx α := fun h => nomatch h
  have key : ∀ n, ∀ {v : Value} {Α : BC.LftSet},
      v.VarsFrozen Γ'.toLftCtx → v.WellFormed D Δ Γ Α true →
      sizeOf v < n → v.WellFormed D Δ Γ' Α true := by
    intro n
    induction n with
    | zero =>
        intro v Α hvars hwf hsize
        omega
    | succ n ih =>
        intro v Α hvars hwf hsize
        cases v with
        | lit q lv => trivial
        | fnPtr f τs τ_fn => exact Value.WellFormed.fnPtr_monoL hD hΓΓ' hg hng hgd hpin hwf
        | ifThenElse s b v τ_i_0 τ =>
            exact ⟨ih (hvars.sub (Read.ifThenElse rfl rfl (Read.base rfl rfl))) hwf.1
                (by simp at hsize; omega), hwf.2.1, hwf.2.2.1,
              hwf.2.2.2.1.mono hΓΓ' hg, hwf.2.2.2.2⟩
        | var name v =>
            obtain ⟨τ, hlookup, hwfInner, htype, -, hwfτ, hforget⟩ := hwf
            exact ⟨τ, hlookup,
              ih (hvars.sub (Read.var rfl rfl (Read.base rfl rfl))) hwfInner
                (by simp_all; omega),
              htype.mono hΓΓ' hg, hvars [] name v (Read.base rfl rfl), hwfτ,
              fun hconstraint => (hforget hconstraint).mono hΓΓ' hg⟩
        | tuple vs =>
            have listKey : ∀ ws : List Value, (∀ w ∈ ws, w ∈ vs) →
                Values.WellFormed D Δ Γ Α ws true →
                sizeOf ws < n + 1 →
                Values.WellFormed D Δ Γ' Α ws true := by
              intro ws
              induction ws with
              | nil =>
                  intro _ hwf _
                  trivial
              | cons w ws ihTail =>
                  intro hmem hwf hsize
                  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hmem w List.mem_cons_self)
                  exact ⟨ih (hvars.sub (Read.fieldTuple rfl hi rfl (Read.base rfl rfl))) hwf.1
                      (by simp at hsize; omega),
                    ihTail (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) hwf.2
                      (by simp at hsize ⊢; omega)⟩
            exact listKey vs (fun _ h => h) hwf (by simp at hsize; omega)
        | mutLoan _ _ _ _ _ _ =>
            exact ⟨hΓΓ'.lftLe hwf.1,
              fun hvis => hΓΓ'.lftDead (hwf.2.1 hvis),
              hwf.2.2.1.monoL hΓΓ' hg hng hlt,
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | mutBorrow _ _ _ _ _ v =>
            exact ⟨hΓΓ'.lftLe hwf.1, hwf.2.1, hwf.2.2.1.mono hΓΓ' hg,
              (ih (hvars.sub (Read.derefMutBorrow rfl rfl (Read.base rfl rfl))) hwf.2.2.2.1
                (by simp_all; omega)).change_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'), hwf.2.2.2.2⟩
        | resLoan _ _ _ _ _ c _ _ _ _ _ =>
            obtain ⟨ha, hb, hab, hc, hcp, hpf, hs, hh, hvis, hp, hf, hts⟩ := hwf
            exact ⟨hΓΓ'.lftLe ha, hΓΓ'.lftLe hb, hΓΓ'.lftLe hab,
              (ih (hvars.sub (Read.resLoan rfl rfl (Read.base rfl rfl))) hc
                (by simp at hsize; omega)).change_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'), hcp, hpf, hs.monoL hΓΓ' hg hng hlt,
              fun hv => ⟨hΓΓ'.lftDead (hh hv).1, (hh hv).2.1.pm_monoL hΓΓ' hg hng hlt,
                (hh hv).2.2.pm_monoL hΓΓ' hg hng hlt⟩, fun hv => hΓΓ'.lftDead (hvis hv), hp, hf, hts⟩
        | resBorrow =>
            obtain ⟨ha, hb, hab, hres, hs, hc, hpin', hp, hf, hts⟩ := hwf
            exact ⟨hΓΓ'.lftLe ha, hΓΓ'.lftLe hb, hΓΓ'.lftLe hab,
              fun hr => hΓΓ'.lftDead (hres hr),
              (hs.monoL hΓΓ' hg hng hlt).retarget_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hc, hpin'.pm_monoL hΓΓ' hg hng hlt, hp, hf, hts⟩
        | activatedResLoan _ _ _ _ _ v_l =>
            exact ⟨hΓΓ'.lftDead hwf.1, hwf.2.1,
              ih (hvars.sub (Read.activatedResLoan rfl rfl (Read.base rfl rfl))) hwf.2.2.1
                (by simp at hsize; omega),
              hwf.2.2.2.pm_monoL hΓΓ' hg hng hlt⟩
        | activatedResBorrow _ _ _ _ v_b =>
            exact ⟨hwf.1,
              ih (hvars.sub (Read.activatedResBorrow rfl rfl (Read.base rfl rfl))) hwf.2.1
                (by simp at hsize; omega),
              hwf.2.2.pm_monoL hΓΓ' hg hng hlt⟩
        | cyclicResLoan _ _ _ _ _ _ _ v_c =>
            exact ⟨hΓΓ'.lftLe hwf.1, fun hv => hΓΓ'.lftDead (hwf.2.1 hv),
              hwf.2.2.1.monoL hΓΓ' hg hng hlt,
              ih (hvars.sub (Read.cyclicResLoan rfl rfl (Read.base rfl rfl))) hwf.2.2.2.1
                (by simp at hsize; omega),
              hwf.2.2.2.2.1.pm_monoL hΓΓ' hg hng hlt, hwf.2.2.2.2.2⟩
        | cyclicResBorrow =>
            exact ⟨hΓΓ'.lftLe hwf.1,
              (CyclicCover.mono hΓΓ' hnoDeadBack hwf.2.1).retarget
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hwf.2.2.1, hwf.2.2.2.1.pm_monoL hΓΓ' hg hng hlt,
              (hwf.2.2.2.2.1.monoL hΓΓ' hg hng hlt).retarget_alpha
                (BC.LftSet.filterLe_ctxLe_retarget hΓΓ'),
              hwf.2.2.2.2.2⟩
        | deadMutBorrow _ _ _ _ _ =>
            exact ⟨hwf.1, hΓΓ'.lftDead hwf.2.1, hwf.2.2.1, hwf.2.2.2.1,
              hwf.2.2.2.2.1.mono hΓΓ' hg, hwf.2.2.2.2.2.1.mono hΓΓ' hg, hwf.2.2.2.2.2.2⟩
        | cyclicMutLoan _ _ _ _ _ _ =>
            exact ⟨fun hvis => hΓΓ'.lftDead (hwf.1 hvis),
              CyclicCover.mono hΓΓ' hnoDeadBack hwf.2.1,
              hwf.2.2.1.monoL hΓΓ' hg hng hlt,
              hwf.2.2.2.1, hwf.2.2.2.2⟩
        | cyclicMutBorrow _ _ _ _ _ _ _ v =>
            exact ⟨hwf.1, hΓΓ'.lftDead hwf.2.1,
              hwf.2.2.1.pm_monoL hΓΓ' hg hng hlt,
              ih (hvars.sub (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))) hwf.2.2.2.1
                (by simp_all; omega),
              hwf.2.2.2.2.1, hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2.1.mono hΓΓ' hg,
              hwf.2.2.2.2.2.2.2.1.mono hΓΓ' hg, hwf.2.2.2.2.2.2.2.2⟩
        | virtualMutLoan _ _ v _ _ =>
            exact ⟨ih (hvars.sub (Read.virtualMutLoan rfl rfl (Read.base rfl rfl))) hwf.1
                (by simp_all; omega),
              hΓΓ'.lftLe hwf.2.1,
              SubtypeMixed.pm_kill_monoL hwf.2.2.1 hΓΓ' hg hng hlt,
              hwf.2.2.2.1.monoL hΓΓ' hg hng hlt,
              hwf.2.2.2.2.1.pm_monoL hΓΓ' hg hng hlt,
              hwf.2.2.2.2.2.1, hwf.2.2.2.2.2.2⟩
        | fakeMutLoan α v =>
            change v.WellFormed D Δ Γ Α true at hwf
            apply ih (hvars.sub (Read.fakeMutLoan rfl rfl (Read.base rfl rfl))) hwf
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
            refine ⟨fun hvis => ?_,
              ih (hvars.sub (Read.shrLoan rfl rfl (Read.base rfl rfl))) hwf.2 hvSize⟩
            rcases hwf.1 hvis with hdead | ⟨γ, hγ, hle, hnd⟩
            · exact Or.inl ⟨hdead.1, hΓΓ'.lftDead hdead.2⟩
            · by_cases hdγ : BC.LftDead Γ'.toLftCtx γ
              · exact Or.inl ⟨rfl, BC.LftDead.leDead hdγ (hΓΓ'.lftLe hle)⟩
              · exact Or.inr ⟨γ, hγ, hΓΓ'.lftLe hle, hdγ⟩
        | shrBorrow _ _ _ _ _ =>
            exact ⟨hΓΓ'.lftLe hwf.1, hwf.2.1.transport_polL hΓΓ' hg ⟨Γ', rfl, hlt, hng⟩,
              hwf.2.2.1, hwf.2.2.2⟩
        | deadShrBorrow _ _ _ =>
            exact ⟨hΓΓ'.lftDead hwf.1, hwf.2.1,
              hwf.2.2.1.transport_polL hΓΓ' hg ⟨Γ', rfl, hlt, hng⟩, hwf.2.2.2⟩
        | box v =>
            change v.WellFormed D Δ Γ Α true at hwf
            apply ih (hvars.sub (Read.derefBox rfl rfl (Read.base rfl rfl))) hwf
            have hvBound : sizeOf v + 1 ≤ sizeOf (Value.box v) := by
              simp only [Value.box.sizeOf_spec]
              omega
            have hvSucc := lt_of_le_of_lt hvBound hsize
            omega
        | bot vopt _ =>
            cases vopt with
            | none => exact hwf
            | some v =>
                exact ⟨hwf.1.pm_monoL hΓΓ' hg hng hlt, hwf.2.1,
                  ih (hvars.sub (Read.bot rfl rfl (Read.base rfl rfl))) hwf.2.2.1
                    (by simp_all; omega), hwf.2.2.2⟩
        | adt T n? cons αs τs vs =>
            simp only [Value.WellFormed] at hwf ⊢
            obtain ⟨⟨T_d, hd, hshape, hα, hτ, hmatch⟩, hvs, hwfa⟩ := hwf
            have listKey : ∀ ws : List Value, (∀ w ∈ ws, w ∈ vs) →
                Values.WellFormed D Δ Γ Α ws true →
                sizeOf ws < n + 1 →
                Values.WellFormed D Δ Γ' Α ws true := by
              intro ws
              induction ws with
              | nil =>
                  intro _ hwf _
                  trivial
              | cons w ws ihTail =>
                  intro hmem hwf hsize
                  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.mp (hmem w List.mem_cons_self)
                  exact ⟨ih (hvars.sub (Read.fieldAdt rfl hi rfl (Read.base rfl rfl))) hwf.1
                      (by simp at hsize; omega),
                    ihTail (fun x hx => hmem x (List.mem_cons_of_mem _ hx)) hwf.2
                      (by simp at hsize ⊢; omega)⟩
            have hvsSize : sizeOf vs < n + 1 := by
              simp only [Value.adt.sizeOf_spec] at hsize
              omega
            refine ⟨⟨T_d, hd, hshape, hα, hτ, ?_⟩,
              listKey vs (fun _ h => h) hvs hvsSize, hwfa⟩
            obtain ⟨hmlt, hrest⟩ := hmatch
            refine ⟨hmlt, fun τf hτf => ?_⟩
            obtain ⟨hlen, hcompat, htype⟩ := hrest τf hτf
            exact ⟨hlen, hcompat,
              fun hc k hk hk' => (htype hc k hk hk').pm_monoL hΓΓ' hg hng hlt⟩
  exact key (sizeOf v + 1) hvars hwf (Nat.lt_succ_self _)

/-- **The environment well-formedness moves to a context without ghosts** (RC-11b argument
    (iii), permissive mode): `Value.WellFormed.monoL` binding by binding, the cross-value links
    read at `±Γ′` (`SubtypeMixed.pm_monoL`), the shared views by `SharedSubtypeVT.monoL`. The
    type-variable context invariant is read in `Γ′` (`htv`). -/
theorem Env.WellFormed.monoL {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ω : Env}
    (hΓΓ' : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx) (hg : BC.Ctx.Le Γ.killGhosts Γ'.killGhosts)
    (hng : Γ'.ghosts = ∅) (hlt : Γ'.toLftCtx.lifetimes ⊆ Γ.toLftCtx.lifetimes)
    (hgd : ∀ g ∈ Γ.ghosts, ¬ BC.LftLive Γ'.toLftCtx g)
    (hpin : EndGhostPinTransport D Δ Γ Γ')
    (htv : TyVarCtx.WellFormed D Δ Γ'.toLftCtx)
    (hvars : ∀ b ∈ Ω.bindings, b.2.VarsFrozen Γ'.toLftCtx)
    (h : Env.WellFormed D Δ Γ Ω true) :
    Env.WellFormed D Δ Γ' Ω true := by
  refine
    { declsWf := h.declsWf
      tyVarsWf := htv
      bindingsWf := ?_
      mlToMb := ?_
      mbToMl := ?_
      cmlToCmb := ?_
      cmbToCml := ?_
      rlToRb := ?_
      rbToRl := ?_
      crlToCrb := ?_
      crbToCrl := ?_
      loanUnique := h.loanUnique
      borrowUnique := h.borrowUnique
      symbolicAgreement := h.symbolicAgreement
      symbolicConditionalAgreement := h.symbolicConditionalAgreement
      conditionalAgreement := h.conditionalAgreement
      sbToSl := ?_ }
  · intro p hp
    exact (h.bindingsWf p hp).monoL h.declsWf hΓΓ' hg hng hlt hgd hpin (hvars p hp)
  · intro π_l vis ℓ α_l₀ α_l τ_f τs hread
    obtain ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur, hborrow, hrel⟩ := h.mlToMb hread
    exact ⟨π_b, α_b₀, α_b, τ_p_0, τ_p, v_cur, hborrow, hrel.monoL hΓΓ' hg hng hlt⟩
  · intro π_b ℓ α_b₀ α_b τ_p_0 τ_p v_cur hread
    obtain ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hloan, hrel⟩ := h.mbToMl hread
    exact ⟨π_l, vis, α_l₀, α_l, τ_f, τs, hloan, hrel.monoL hΓΓ' hg hng hlt⟩
  · intro π_l vis ℓ Α_c α τ_f τs hread
    obtain ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, hty⟩ := h.cmlToCmb hread
    exact ⟨π_b, β, τ_p_0, τ_p, τ_c_0, τ_c, v_c, hborrow, hty.pm_monoL hΓΓ' hg hng hlt⟩
  · intro π_b ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c v_c hread
    obtain ⟨π_l, vis, α, τ_f, τs, hloan, hty⟩ := h.cmbToCml hread
    exact ⟨π_l, vis, α, τ_f, τs, hloan, hty.pm_monoL hΓΓ' hg hng hlt⟩
  · intro π res vis ℓ α₀ β₀ β α p f ts c hr
    obtain ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hb, hp, hf⟩ := h.rlToRb hr
    exact ⟨π_b, res_b, α_b, β_b, p_b, f_b_0, f_b, ts_b, hb, hp.pm_monoL hΓΓ' hg hng hlt,
      hf.pm_monoL hΓΓ' hg hng hlt⟩
  · intro π res_b ℓ α₀ α β₀ β p f₀ f ts hr
    obtain ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, hp, hf⟩ := h.rbToRl hr
    exact ⟨π_l, res, vis, α_l, β_l, p_l, f_l, ts_l, c, hl, hp.pm_monoL hΓΓ' hg hng hlt,
      hf.pm_monoL hΓΓ' hg hng hlt⟩
  · intro π vis ℓ Α_c β₀ β f ts c hr
    obtain ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, ht, hf⟩ := h.crlToCrb hr
    exact ⟨π_b, β_b, f_b_0, f_b, p, ts_b, hb, ht.pm_monoL hΓΓ' hg hng hlt,
      hf.pm_monoL hΓΓ' hg hng hlt⟩
  · intro π ℓ Α_c β₀ β f₀ f p ts hr
    obtain ⟨π_l, vis, β_l, f_l, ts_l, c, hl, ht, hf⟩ := h.crbToCrl hr
    exact ⟨π_l, vis, β_l, f_l, ts_l, c, hl, ht.pm_monoL hΓΓ' hg hng hlt,
      hf.pm_monoL hΓΓ' hg hng hlt⟩
  · intro π_b ℓ α₀ τ₀ α τ hread
    obtain ⟨π_l, vis, β, v_l, hloan, hle, hsub⟩ := h.sbToSl hread
    exact ⟨π_l, vis, β, v_l, hloan, hΓΓ'.lftLe hle, hsub.monoL hΓΓ' hg hng hlt hgd hpin⟩

end BorrowCheck.LLBCA

end
