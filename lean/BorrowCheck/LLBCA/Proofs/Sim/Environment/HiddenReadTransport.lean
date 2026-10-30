/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenReadTransport — transporting the logical reads
  of `hidden_constraints_valid(Γ, Ω)` (`doc/Proofs/llbca.typ`, § Lifetime contexts) along an
  environment change which may turn a jump into an ordinary read (the dissolution of a cyclic
  pair, the resolution of a cyclic reserved pair), and the positional bounds `Value.BoundAtLoan`
  along a change which only keeps the reads below live lifetimes (the end-lifetime transforms).

  Proof-only toolkit, shared by the bounds relocations (`Env.WellFormedAndLive.sbToSl`) and the
  preservation of `hidden_constraints_valid` along the lifetime ending:
  - `HiddenLogicalRead.transportK`: segment-by-segment transport, every jump of the source read
    being replaced by an arbitrary logical read prefix of the target;
  - `HiddenLogicalRead.restrict`: a logical read starting at a value of `Ω` only depends on the
    orderings from its shorter lifetime to the lifetimes of `Ω`;
  - `HiddenLogicalRead.decouple`: a family of logical reads indexed by every lifetime bounded by
    `U` has, for each such lifetime `ρ` of a context `Γ`, a member whose path conditions hold
    both for `ρ` in `Γ` and for a given live lifetime `α₀` below `U` in a fixed context `Γk`
    (built in a star context `BC.LftCtx.star`: one fresh lifetime below a finite set);
  - `Value.BoundAtLoan.relocateLive`: the relocation of the positional bounds of a shared loan,
    given the image of the bounding loan and a transport of the logical reads whose path
    conditions hold for a live lifetime of the context of the change.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.Typing.BoundAtBasic
public import BorrowCheck.LLBCA.Proofs.Typing.SegLive
public import BorrowCheck.LLBCA.Proofs.Typing.HiddenTrack

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### Transport with jumps replaced by logical read prefixes -/

/-- **Transporting a logical read, jumps as prefixes.** Along a relation `R` between the values
    of `Ω` and of `Ω'` at the start of the segments: the last segment, ending at a value
    satisfying `E`, has an image logical read ending at an `R'`-related value (`hfin`); a segment
    ending at a jump (a cyclic mutable loan whose cyclic mutable borrow is in `Ω`, a cyclic
    reserved borrow whose cyclic reserved loan is in `Ω`) gives an `R`-related image of the jump
    target's content, every logical read from which extends to one from the image of the
    segment's start (`hcml`, `hcrb`). The image of a jump may thus be a jump of `Ω'` as well as an
    ordinary read (after a dissolution or a resolution). -/
theorem HiddenLogicalRead.transportK {Γ Γ' : BC.LftCtx} {Ω Ω' : Env} {«λ» μ : Lifetime}
    (R R' : Value → Value → Prop) (E : Value → Prop)
    (hfin : ∀ {v v' w : Value} {P : PathElems}, R v v' → Read v P w →
      HiddenPathConds Γ «λ» v P → E w → ∃ w', HiddenLogicalRead Γ' Ω' μ v' w' ∧ R' w w')
    (hcml : ∀ {v v' : Value} {P : PathElems} {vis : Bool} {ℓ : LoanId} {Α Α' : BC.LftSet}
      {α β : Option Lifetime} {τ_f τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {τs : List BC.Value}
      {π : Path} {v_c : Value}, R v v' →
      Read v P (.cyclicMutLoan vis ℓ Α α τ_f τs) → HiddenPathConds Γ «λ» v P →
      EnvRead Ω π (.cyclicMutBorrow ℓ Α' β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ c', R v_c c' ∧ ∀ x, HiddenLogicalRead Γ' Ω' μ c' x → HiddenLogicalRead Γ' Ω' μ v' x)
    (hcrb : ∀ {v v' : Value} {P : PathElems} {vis : Bool} {ℓ : LoanId} {Α Α' : BC.LftSet}
      {β₀ β' : Lifetime} {β : Option Lifetime} {τ_f_0 τ_f τ_p τ'_f : BC.Value}
      {τs τs' : List BC.Value} {π : Path} {v_c : Value}, R v v' →
      Read v P (.cyclicResBorrow ℓ Α β₀ β τ_f_0 τ_f τ_p τs) → HiddenPathConds Γ «λ» v P →
      EnvRead Ω π (.cyclicResLoan vis ℓ Α' β₀ β' τ'_f τs' v_c) →
      BC.LftLe Γ (some «λ») (some β₀) →
      ∃ c', R v_c c' ∧ ∀ x, HiddenLogicalRead Γ' Ω' μ c' x → HiddenLogicalRead Γ' Ω' μ v' x)
    {v v' w : Value} (h : HiddenLogicalRead Γ Ω «λ» v w) (hE : E w) (hR : R v v') :
    ∃ w', HiddenLogicalRead Γ' Ω' μ v' w' ∧ R' w w' := by
  induction h generalizing v' with
  | read hr hP => exact hfin hR hr hP hE
  | cml hr hP hb _ ih =>
      obtain ⟨c', hRc, hk⟩ := hcml hR hr hP hb
      obtain ⟨x, hx, hRx⟩ := ih hE hRc
      exact ⟨x, hk x hx, hRx⟩
  | crb hr hP hl hβ _ ih =>
      obtain ⟨c', hRc, hk⟩ := hcrb hR hr hP hl hβ
      obtain ⟨x, hx, hRx⟩ := ih hE hRc
      exact ⟨x, hk x hx, hRx⟩

/-! ### Only the orderings to the lifetimes of the environment matter -/

/-- The initial lifetime of a mutable borrow read in `Ω` is a lifetime of `Ω`. -/
theorem EnvRead.mutBorrow_mem_lifetimesNL {Ω : Env} {π : Path} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Value} {v_c : Value}
    (h : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p v_c)) : α₀ ∈ Ω.lifetimesNL :=
  h.lifetimesNL_subset (by simp [Value.lifetimesNL])

/-- The initial lifetime of a reserved loan read in `Ω` is a lifetime of `Ω`. -/
theorem EnvRead.resLoan_mem_lifetimesNL {Ω : Env} {π : Path} {res : Bool} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p : BC.Value} {v_c : Value} {vis : Bool}
    {β₀ : Lifetime} {β : Option Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (h : EnvRead Ω π (.resLoan res ℓ α₀ α τ_p v_c vis β₀ β τ_f τs)) : α₀ ∈ Ω.lifetimesNL :=
  h.lifetimesNL_subset (by simp [Value.lifetimesNL])

/-- The initial lifetime of a cyclic reserved loan read in `Ω` is a lifetime of `Ω`. -/
theorem EnvRead.cyclicResLoan_mem_lifetimesNL {Ω : Env} {π : Path} {vis : Bool} {ℓ : LoanId}
    {Α : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value} {v_c : Value}
    (h : EnvRead Ω π (.cyclicResLoan vis ℓ Α β₀ β τ_f τs v_c)) : β₀ ∈ Ω.lifetimesNL :=
  h.lifetimesNL_subset (by simp [Value.lifetimesNL])

/-- The path conditions below a value of `Ω` only depend on the orderings from the shorter
    lifetime to the lifetimes of `Ω`. -/
theorem HiddenPathConds.restrict {Γ₁ Γ₂ : BC.LftCtx} {lam₁ lam₂ : Lifetime} {Ω : Env} {π : Path}
    {v : Value} {P : PathElems} (hv : EnvRead Ω π v)
    (hmono : ∀ y ∈ Ω.lifetimesNL, BC.LftLe Γ₁ (some lam₁) (some y) →
      BC.LftLe Γ₂ (some lam₂) (some y))
    (h : HiddenPathConds Γ₁ lam₁ v P) : HiddenPathConds Γ₂ lam₂ v P :=
  ⟨h.1, h.2.1, fun P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hP hr =>
      hmono _ (hv.append hr).mutBorrow_mem_lifetimesNL
        (h.2.2.1 P₁ P₂ ℓ' α₀ α τ_p_0 τ_p v_c hP hr),
    fun P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hP hr =>
      hmono _ (hv.append hr).resLoan_mem_lifetimesNL
        (h.2.2.2 P₁ P₂ res ℓ' α₀ α τ_p v_c vis' β₀ β τ_f τs hP hr)⟩

/-- A logical read starting at a value of `Ω` only depends on the orderings from its shorter
    lifetime to the lifetimes of `Ω`. -/
theorem HiddenLogicalRead.restrict {Γ₁ Γ₂ : BC.LftCtx} {lam₁ lam₂ : Lifetime} {Ω : Env}
    (hmono : ∀ y ∈ Ω.lifetimesNL, BC.LftLe Γ₁ (some lam₁) (some y) →
      BC.LftLe Γ₂ (some lam₂) (some y))
    {v w : Value} {π : Path} (hv : EnvRead Ω π v) (h : HiddenLogicalRead Γ₁ Ω lam₁ v w) :
    HiddenLogicalRead Γ₂ Ω lam₂ v w := by
  induction h generalizing π with
  | read hr hP => exact .read hr (hP.restrict hv hmono)
  | cml hr hP hb _ ih =>
      exact .cml hr (hP.restrict hv hmono) hb
        (ih (hb.append (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))))
  | crb hr hP hl hβ _ ih =>
      exact .crb hr (hP.restrict hv hmono) hl (hmono _ hl.cyclicResLoan_mem_lifetimesNL hβ)
        (ih (hl.append (Read.cyclicResLoan rfl rfl (Read.base rfl rfl))))

/-! ### Decoupling the bounded families of logical reads -/

/-- Lean-only: the star context with one lifetime `ρ` below each lifetime of a finite set `S`
    not containing it, all live, and no other constraint. -/
noncomputable def BC.LftCtx.star (ρ : Lifetime) (S : Finset Lifetime) : BC.LftCtx where
  live := insert ρ S
  frozen := ∅
  constraints := S.image (fun x => (⟨ρ, x⟩ : BC.LftConstraint))
  frozenLive := Finset.empty_subset _
  liveValid := by
    intro c hc
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem hx⟩

/-- In the star context, the lifetimes above `ρ` are `ρ` and the elements of `S`, and those
    above an element of `S` are itself. -/
theorem BC.LftCtx.star_le {ρ : Lifetime} {S : Finset Lifetime} (hρ : ρ ∉ S)
    {a b : Option Lifetime} (h : BC.LftLe (BC.LftCtx.star ρ S) a b) :
    (a = some ρ → b = some ρ ∨ ∃ x ∈ S, b = some x) ∧
      (∀ x ∈ S, a = some x → b = some x) := by
  induction h with
  | refl heq =>
      subst heq
      exact ⟨fun ha => Or.inl ha, fun _ _ ha => ha⟩
  | assum hc =>
      obtain ⟨x, hx, hxe⟩ := Finset.mem_image.mp hc
      cases hxe
      refine ⟨fun _ => Or.inr ⟨_, hx, rfl⟩, ?_⟩
      intro y hy hya
      cases hya
      exact (hρ hy).elim
  | trans _ _ ih₁ ih₂ =>
      refine ⟨fun ha => ?_, fun x hx ha => ih₂.2 x hx (ih₁.2 x hx ha)⟩
      rcases ih₁.1 ha with hm | ⟨x, hx, hm⟩
      · exact ih₂.1 hm
      · exact Or.inr ⟨x, hx, ih₂.2 x hx hm⟩
  | deadLe hd =>
      refine ⟨fun ha => ?_, fun x hx ha => ?_⟩
      · subst ha
        cases hd with
        | mem hn => exact (hn (Finset.mem_insert_self _ _)).elim
      · subst ha
        cases hd with
        | mem hn => exact (hn (Finset.mem_insert_of_mem hx)).elim

/-- A live lifetime is not below the empty lifetime, and every lifetime above it is live. -/
theorem BC.LftLe.live_of_live {Γ : BC.LftCtx} {α₀ : Lifetime} {u : Option Lifetime}
    (hα₀ : BC.LftLive Γ α₀) (h : BC.LftLe Γ (some α₀) u) : ∃ x, u = some x ∧ BC.LftLive Γ x := by
  cases u with
  | none =>
      have hd := BC.LftDead.leDead BC.LftDead.empty h
      cases hd with
      | mem hn => exact (hn hα₀).elim
  | some x =>
      refine ⟨x, rfl, ?_⟩
      by_contra hx
      have hd := BC.LftDead.leDead (BC.LftDead.mem hx) h
      cases hd with
      | mem hn => exact (hn hα₀).elim

/-- **Decoupling.** A family of logical reads of `Ω` indexed by every lifetime bounded by `U` (in
    every context) has, for each lifetime `ρ` bounded by `U` in `Γ`, a member whose path
    conditions (on the lifetimes of `Ω`) hold both for `ρ` in `Γ` and for `α₀` in `Γk`, when
    `α₀` is live in `Γk` and below `U`. The member is the one of a fresh lifetime of the star
    context below the lifetimes of `Γk` above `α₀` and above `ρ` in `Γ`. -/
theorem HiddenLogicalRead.decouple {Ω : Env} {U : List (Option Lifetime)} {L l : Value}
    (hlog : ∀ (Γ : BC.LftCtx) (ρ : Lifetime), (∀ u ∈ U, BC.LftLe Γ (some ρ) u) →
      HiddenLogicalRead Γ Ω ρ L l)
    {Γk : BC.LftCtx} {α₀ : Lifetime} (hα₀ : BC.LftLive Γk α₀)
    (hαU : ∀ u ∈ U, BC.LftLe Γk (some α₀) u)
    {Γ : BC.LftCtx} {ρ : Lifetime} (hρ : ∀ u ∈ U, BC.LftLe Γ (some ρ) u) :
    ∃ (Γs : BC.LftCtx) (ρs : Lifetime), HiddenLogicalRead Γs Ω ρs L l ∧
      ∀ y ∈ Ω.lifetimesNL, BC.LftLe Γs (some ρs) (some y) →
        BC.LftLe Γ (some ρ) (some y) ∧ BC.LftLe Γk (some α₀) (some y) := by
  classical
  let S : Finset Lifetime :=
    Γk.live.filter (fun x => BC.LftLe Γ (some ρ) (some x) ∧ BC.LftLe Γk (some α₀) (some x))
  obtain ⟨ρs, hρs⟩ := Infinite.exists_notMem_finset (S ∪ Ω.lifetimesNL)
  have hρS : ρs ∉ S := fun h => hρs (Finset.mem_union_left _ h)
  have hρΩ : ρs ∉ Ω.lifetimesNL := fun h => hρs (Finset.mem_union_right _ h)
  refine ⟨BC.LftCtx.star ρs S, ρs, hlog _ _ ?_, ?_⟩
  · intro u hu
    obtain ⟨x, rfl, hx⟩ := BC.LftLe.live_of_live hα₀ (hαU u hu)
    exact BC.LftLe.assum (Finset.mem_image.mpr
      ⟨x, Finset.mem_filter.mpr ⟨hx, hρ _ hu, hαU _ hu⟩, rfl⟩)
  · intro y hy hle
    rcases (BC.LftCtx.star_le hρS hle).1 rfl with hyρ | ⟨x, hx, hyx⟩
    · cases hyρ
      exact (hρΩ hy).elim
    · cases hyx
      exact (Finset.mem_filter.mp hx).2

/-! ### Relocating the positional bounds along a change keeping the live reads -/

/-- **Relocation of the positional bounds** of a shared loan along an environment change
    `Ω ↦ Ω'` in a context `Γk` where `α₀ ≤ U` is live. Given: the image of the bounding shared
    loans (of a lifetime in `U`, hence above `α₀`): a shared loan of `Ω'` with the same identifier
    and a larger lifetime, with an `R`-related content (`himage`); and a transport of the logical
    reads from an `R`-related content to a shared loan of identifier `ℓ`, for the reads whose
    path conditions on the lifetimes of `Ω` hold for `ρ` in `Γ` and for `α₀` in `Γk` (`htr`);
    the shared loan `ℓ` of `Ω'` being unique (`hslUnique`) and its lifetime `β` in `Ω` not dead
    in `Γk`. -/
theorem Value.BoundAtLoan.relocateLive {Ω Ω' : Env} {Γk : BC.LftCtx} {α₀ : Lifetime}
    (hα₀ : BC.LftLive Γk α₀) {U : List (Option Lifetime)}
    (hαU : ∀ u ∈ U, BC.LftLe Γk (some α₀) u)
    (R : Value → Value → Prop)
    (himage : ∀ {π_o : Path} {vis_o : Bool} {ℓ_o : LoanId} {ρ_o : Option Lifetime} {w : Value},
      EnvRead Ω π_o (.shrLoan vis_o ℓ_o ρ_o w) → ρ_o ∈ U →
      ∃ π_o' vis_o' x w', EnvRead Ω' π_o' (.shrLoan vis_o' ℓ_o x w') ∧
        BC.LftLe Γk ρ_o x ∧ R w w')
    {ℓ : LoanId}
    (htr : ∀ {Γ Γs : BC.LftCtx} {ρ ρs : Lifetime} {π : Path} {w w' : Value} {vis₁ : Bool}
      {α₁ : Option Lifetime} {c₁ : Value},
      (∀ y ∈ Ω.lifetimesNL, BC.LftLe Γs (some ρs) (some y) →
        BC.LftLe Γ (some ρ) (some y) ∧ BC.LftLe Γk (some α₀) (some y)) →
      EnvRead Ω π w → R w w' → ¬ BC.LftDead Γk α₁ →
      HiddenLogicalRead Γs Ω ρs w (.shrLoan vis₁ ℓ α₁ c₁) →
      ∃ vis₂ α₂ c₂, HiddenLogicalRead Γ Ω' ρ w' (.shrLoan vis₂ ℓ α₂ c₂))
    (hslUnique : ∀ {π π' : Path} {vis vis' : Bool} {α α' : Option Lifetime} {v v' : Value},
      EnvRead Ω' π (.shrLoan vis ℓ α v) → EnvRead Ω' π' (.shrLoan vis' ℓ α' v') → π' = π)
    {vis vis' : Bool} {β γ : Option Lifetime} {v_l v_l' : Value} {π_l' : Path}
    (hβ : ¬ BC.LftDead Γk β)
    (hloan' : EnvRead Ω' π_l' (.shrLoan vis' ℓ γ v_l'))
    (hU : Value.BoundAtLoan Ω U (.shrLoan vis ℓ β v_l)) :
    ∃ x u₀, u₀ ∈ U ∧ BC.LftLe Γk u₀ x ∧
      Value.BoundAtLoan Ω' (x :: U) (.shrLoan vis' ℓ γ v_l') := by
  obtain ⟨π_o, vis_o, ℓ_o, ρ_o, w, hro, hρo, hlog⟩ := hU
  obtain ⟨π_o', vis_o', x, w', hro', hρx, hRw⟩ := himage hro hρo
  refine ⟨x, ρ_o, hρo, hρx, π_o', vis_o', ℓ_o, x, w', hro', List.mem_cons_self, ?_⟩
  intro Γ ρ hρ
  have hρU : ∀ u ∈ U, BC.LftLe Γ (some ρ) u := fun u hu => hρ u (List.mem_cons_of_mem _ hu)
  have hfin : ∀ {vis₁ : Bool} {α₁ : Option Lifetime} {c₁ : Value},
      HiddenLogicalRead Γ Ω' ρ (.shrLoan vis_o' ℓ_o x w') (.shrLoan vis₁ ℓ α₁ c₁) →
      HiddenLogicalRead Γ Ω' ρ (.shrLoan vis_o' ℓ_o x w') (.shrLoan vis' ℓ γ v_l') := by
    intro vis₁ α₁ c₁ hy
    obtain ⟨π', hπ'⟩ := hy.envRead hro'
    have hπ : π' = π_l' := hslUnique hloan' hπ'
    subst hπ
    rw [EnvRead.det hπ' hloan'] at hy
    exact hy
  obtain ⟨Γs, ρs, hlogs, hconds⟩ := HiddenLogicalRead.decouple hlog hα₀ hαU hρU
  rcases hlogs.of_shrLoan with heq | hlog'
  · cases heq
    exact hfin (.read (Read.base rfl rfl) ShcPath.nil)
  · obtain ⟨vis₂, α₂, c₂, hy⟩ :=
      htr hconds (hro.append (Read.shrLoan rfl rfl (Read.base rfl rfl))) hRw hβ hlog'
    exact hfin (HiddenLogicalRead.step (e := .loan) rfl
      (fun _ _ _ _ _ _ _ _ he _ => by cases he) (fun _ _ _ _ _ _ _ _ _ hv => by cases hv)
      (fun _ _ _ _ _ _ he _ => by cases he)
      (fun _ _ _ _ _ _ _ _ _ _ _ _ hv => by cases hv) hy)

/-! ### Transport of the logical reads with live path conditions -/

/-- **Transport of a logical read whose path conditions hold for a live lifetime** along an
    environment change `Ω ↦ Ω'` relating the contents of the cyclic mutable borrows and of the
    cyclic reserved loans of `Ω` to those of their images by `Value.SegLive Γk` (`hcmb`, `hcrl`;
    the latter only for a live initial lifetime `β₀`, the condition of the jumps into them):
    a logical read from `w` (read in `Ω`) for `ρs` in `Γs`, whose conditions on the lifetimes of
    `Ω` hold for `ρ` in `Γ` and for `α₀` live in `Γk` (`hconds`, as produced by
    `HiddenLogicalRead.decouple`), ending at a key, has an image from any `Value.SegLive Γk`-image
    of `w`, for `ρ` in `Γ`, ending at the corresponding key. -/
theorem HiddenLogicalRead.transportLive {Ω Ω' : Env} {Γk : BC.LftCtx} {α₀ : Lifetime}
    (hα₀ : BC.LftLive Γk α₀)
    (hcmb : ∀ {π : Path} {ℓ : LoanId} {Α : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ π' Α' β' τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c,
        EnvRead Ω' π' (.cyclicMutBorrow ℓ Α' β' τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c) ∧
        Value.SegLive Γk v_c v'_c)
    (hcrl : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {c : Value},
      EnvRead Ω π (.cyclicResLoan vis ℓ Α β₀ β τ_f τs c) → BC.LftLive Γk β₀ →
      ∃ π' vis' Α' β' τ'_f τs' c',
        EnvRead Ω' π' (.cyclicResLoan vis' ℓ Α' β₀ β' τ'_f τs' c') ∧ Value.SegLive Γk c c')
    {Γ Γs : BC.LftCtx} {ρ ρs : Lifetime}
    (hconds : ∀ y ∈ Ω.lifetimesNL, BC.LftLe Γs (some ρs) (some y) →
      BC.LftLe Γ (some ρ) (some y) ∧ BC.LftLe Γk (some α₀) (some y))
    {ℓk : LoanId} {w x : Value} (h : HiddenLogicalRead Γs Ω ρs w x)
    (hkey : Value.SegKey Γk ℓk x x) (hkl : Value.KeyLive Γk x) :
    ∀ {π : Path} {w' : Value}, EnvRead Ω π w → Value.SegLive Γk w w' →
      ∃ x', HiddenLogicalRead Γ Ω' ρ w' x' ∧ Value.SegKey Γk ℓk x x' := by
  have hc₁ : ∀ y ∈ Ω.lifetimesNL, BC.LftLe Γs (some ρs) (some y) → BC.LftLe Γ (some ρ) (some y) :=
    fun y hy hle => (hconds y hy hle).1
  have hc₂ : ∀ y ∈ Ω.lifetimesNL, BC.LftLe Γs (some ρs) (some y) →
      BC.LftLe Γk (some α₀) (some y) :=
    fun y hy hle => (hconds y hy hle).2
  induction h with
  | read hr hP =>
      intro π w' hw hR
      obtain ⟨P', x', hr', hk', hc'⟩ := hR.read hα₀ (hP.restrict hw hc₂) hr hkey hkl
      exact ⟨x', .read hr' (hc' Γ ρ (hP.restrict hw hc₁)), hk'⟩
  | @cml v₀ v v_i P_i vis ℓ_i Α Α' α β τ_f τ_p_0 τ_p τ_c_0 τ_c τs π_b hr hP hb _ ih =>
      intro π w' hw hR
      obtain ⟨P', w₁, hr', hk', hc'⟩ := hR.read (ℓk := ℓk) hα₀ (hP.restrict hw hc₂) hr
        ⟨vis, Α, α, τ_f, τs, rfl⟩ (fun _ _ _ _ _ _ _ _ heq => by cases heq)
      obtain ⟨vis₁, Α₁, α₁, τ_f₁, τs₁, rfl⟩ := hk'
      obtain ⟨π', Α'', β', τ'_p_0, τ'_p, τ'_c_0, τ'_c, v'_i, hb', hseg⟩ := hcmb hb
      obtain ⟨x', hx', hkx⟩ := ih hkey hkl
        (hb.append (Read.cyclicMutBorrow rfl rfl (Read.base rfl rfl))) hseg
      exact ⟨x', .cml hr' (hc' Γ ρ (hP.restrict hw hc₁)) hb' hx', hkx⟩
  | @crb v₀ v v_i P_i vis ℓ_i Α Α' β_i β' β τ_f_0 τ_f τ_p τ'_f τs τs' π_l hr hP hl hβ _ ih =>
      intro π w' hw hR
      have hβmem := hl.cyclicResLoan_mem_lifetimesNL
      obtain ⟨b, hb, hblive⟩ := BC.LftLe.live_of_live hα₀ (hc₂ _ hβmem hβ)
      cases hb
      obtain ⟨P', w₁, hr', hk', hc'⟩ := hR.read (ℓk := ℓk) hα₀ (hP.restrict hw hc₂) hr
        ⟨Α, β, τ_f_0, τ_f, τ_p, τs, rfl⟩ (fun _ _ _ _ _ _ _ _ heq => by cases heq; exact hblive)
      obtain ⟨Α₁, β₁, τ_f_0₁, τ_f₁, τ_p₁, τs₁, rfl⟩ := hk'
      obtain ⟨π', vis', Α'', β'', τ''_f, τs'', v'_i, hl', hseg⟩ := hcrl hl hblive
      obtain ⟨x', hx', hkx⟩ := ih hkey hkl
        (hl.append (Read.cyclicResLoan rfl rfl (Read.base rfl rfl))) hseg
      exact ⟨x', .crb hr' (hc' Γ ρ (hP.restrict hw hc₁)) hl' (hc₁ _ hβmem hβ) hx', hkx⟩

/-- **Relocation of the positional bounds along a change keeping the live segments**
    (`Value.BoundAtLoan.relocateLive` with `R := Value.SegLive Γk`, the logical reads being
    transported by `HiddenLogicalRead.transportLive`). -/
theorem Value.BoundAtLoan.relocateSegLive {Ω Ω' : Env} {Γk : BC.LftCtx} {α₀ : Lifetime}
    (hα₀ : BC.LftLive Γk α₀) {U : List (Option Lifetime)}
    (hαU : ∀ u ∈ U, BC.LftLe Γk (some α₀) u)
    (himage : ∀ {π_o : Path} {vis_o : Bool} {ℓ_o : LoanId} {ρ_o : Option Lifetime} {w : Value},
      EnvRead Ω π_o (.shrLoan vis_o ℓ_o ρ_o w) → ρ_o ∈ U →
      ∃ π_o' vis_o' x w', EnvRead Ω' π_o' (.shrLoan vis_o' ℓ_o x w') ∧
        BC.LftLe Γk ρ_o x ∧ Value.SegLive Γk w w')
    (hcmb : ∀ {π : Path} {ℓ : LoanId} {Α : BC.LftSet} {β : Option Lifetime}
      {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value},
      EnvRead Ω π (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c) →
      ∃ π' Α' β' τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c,
        EnvRead Ω' π' (.cyclicMutBorrow ℓ Α' β' τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c) ∧
        Value.SegLive Γk v_c v'_c)
    (hcrl : ∀ {π : Path} {vis : Bool} {ℓ : LoanId} {Α : BC.LftSet} {β₀ β : Lifetime}
      {τ_f : BC.Value} {τs : List BC.Value} {c : Value},
      EnvRead Ω π (.cyclicResLoan vis ℓ Α β₀ β τ_f τs c) → BC.LftLive Γk β₀ →
      ∃ π' vis' Α' β' τ'_f τs' c',
        EnvRead Ω' π' (.cyclicResLoan vis' ℓ Α' β₀ β' τ'_f τs' c') ∧ Value.SegLive Γk c c')
    {ℓ : LoanId}
    (hslUnique : ∀ {π π' : Path} {vis vis' : Bool} {α α' : Option Lifetime} {v v' : Value},
      EnvRead Ω' π (.shrLoan vis ℓ α v) → EnvRead Ω' π' (.shrLoan vis' ℓ α' v') → π' = π)
    {vis vis' : Bool} {β γ : Option Lifetime} {v_l v_l' : Value} {π_l' : Path}
    (hβ : ¬ BC.LftDead Γk β)
    (hloan' : EnvRead Ω' π_l' (.shrLoan vis' ℓ γ v_l'))
    (hU : Value.BoundAtLoan Ω U (.shrLoan vis ℓ β v_l)) :
    ∃ x u₀, u₀ ∈ U ∧ BC.LftLe Γk u₀ x ∧
      Value.BoundAtLoan Ω' (x :: U) (.shrLoan vis' ℓ γ v_l') := by
  refine Value.BoundAtLoan.relocateLive hα₀ hαU (Value.SegLive Γk) himage ?_ hslUnique hβ
    hloan' hU
  intro Γ Γs ρ ρs π w w' vis₁ α₁ c₁ hconds hw hR hnd hlog
  obtain ⟨x', hx', hk⟩ := hlog.transportLive hα₀ hcmb hcrl hconds
    (ℓk := ℓ) ⟨rfl, hnd, vis₁, α₁, c₁, rfl, .refl rfl⟩ (fun _ _ _ _ _ _ _ _ heq => by cases heq)
    hw hR
  obtain ⟨-, -, vis₂, α₂, c₂, rfl, -⟩ := hk
  exact ⟨vis₂, α₂, c₂, hx'⟩

/-! ### Cyclic contents along `subtyped_val_sequence` -/

/-- **The anchors moved by `subtyped_val_sequence` in `ext(Γ)` keep their live segments**: every
    live shared loan, cyclic mutable borrow and cyclic reserved loan has an image whose content
    is related by `Value.SegLive Γ` (`Subtype.anchorTargets` at each step). -/
theorem subtypedValSequence.anchorSegLive {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} :
    ∀ {τs : List BC.Value} {Λ : Finset LoanId} {v v_f : Value},
      subtypedValSequence D Δ (.ext Γ) Α Λ v τs v_f →
      Value.AnchorTargets Γ (Value.SegLive Γ) v v_f := by
  intro τs
  induction τs with
  | nil =>
      intro Λ v v_f h
      have he : v = v_f := h
      subst he
      exact Value.AnchorTargets.refl (fun _ => Value.SegLive.refl)
  | cons τ τs ih =>
      intro Λ v v_f h
      obtain ⟨v', hs, -, -, hrest⟩ := h
      have hstep : Value.AnchorTargets Γ (Value.SegLive Γ) v v' :=
        hs.anchorTargets (Γx := .ext Γ) (T := Value.SegLive Γ)
          (fun h => Value.SegLive.of_subtype h) (fun _ => Value.SegLive.refl)
          (fun h₁ h₂ => Value.SegLive.trans h₁ h₂)
      exact Value.AnchorTargets.trans (T := Value.SegLive Γ)
        (fun h₁ h₂ => Value.SegLive.trans h₁ h₂) hstep (ih hrest)

/-- The image of a cyclic mutable borrow along `Value.AnchorTargets`. -/
theorem Value.AnchorTargets.cyclicMutBorrow {Γ : BC.LftCtx} {T : Value → Value → Prop}
    {v v' : Value} (h : Value.AnchorTargets Γ T v v') {Q : PathElems} {ℓ : LoanId}
    {Α : BC.LftSet} {β : Option Lifetime} {τ_p_0 τ_p τ_c_0 τ_c : BC.Value} {v_c : Value}
    (hr : Read v Q (.cyclicMutBorrow ℓ Α β τ_p_0 τ_p τ_c_0 τ_c v_c)) :
    ∃ Q' Α' β' τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c,
      Read v' Q' (.cyclicMutBorrow ℓ Α' β' τ'_p_0 τ'_p τ'_c_0 τ'_c v'_c) ∧ T v_c v'_c := by
  obtain ⟨Q', w', hr', ha⟩ := h.read hr trivial
  obtain ⟨Α', β', a₁, a₂, a₃, a₄, c', rfl, hc⟩ := ha
  exact ⟨Q', Α', β', a₁, a₂, a₃, a₄, c', hr', hc⟩

/-- The image of a cyclic reserved loan along `Value.AnchorTargets`. -/
theorem Value.AnchorTargets.cyclicResLoan {Γ : BC.LftCtx} {T : Value → Value → Prop}
    {v v' : Value} (h : Value.AnchorTargets Γ T v v') {Q : PathElems} {vis : Bool} {ℓ : LoanId}
    {Α : BC.LftSet} {β₀ β : Lifetime} {τ_f : BC.Value} {τs : List BC.Value} {c : Value}
    (hr : Read v Q (.cyclicResLoan vis ℓ Α β₀ β τ_f τs c)) :
    ∃ Q' vis' Α' β' τ'_f τs' c',
      Read v' Q' (.cyclicResLoan vis' ℓ Α' β₀ β' τ'_f τs' c') ∧ T c c' := by
  obtain ⟨Q', w', hr', ha⟩ := h.read hr trivial
  obtain ⟨vis', Α', β', τ_f', τs', c', rfl, hc⟩ := ha
  exact ⟨Q', vis', Α', β', τ_f', τs', c', hr', hc⟩

end BorrowCheck.LLBCA

end
