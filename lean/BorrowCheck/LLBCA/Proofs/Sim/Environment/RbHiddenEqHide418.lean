module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant
public import BorrowCheck.LLBCA.Proofs.WfCtxP2
public import BorrowCheck.LLBCA.Proofs.Typing.ReservedEndTransport

/-!
# `rb_hidden_eq` across the hides and the reserved-record relations (round m418B)

Proof-only (`reports/bc3-wB-m418.md`; port of m415C's kernel-checked scratch
`Tests/M415CRbScratch.lean`). The only steps that hide lifetimes are Reorg-Fold and
Reorg-Forget-MB; their side conditions (the hidden lifetimes are live, no constraint of `Γ` with
distinct ends mentions them) together with the reserved borrow's well-formedness (`α₀ ≤ β₀` in
`Γ^Ω`) and validity (`α₀` live in `Γ^Ω`) in the PRE-state force `α₀ = β₀` for a reserved borrow
whose initial lifetime becomes hidden (`Env.RbHiddenEq.hide`). Reorg-Subtype and the metadata End
keep every reserved borrow's initial lifetimes (`Env.RbHiddenEq.ofReservedRel(R)`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! ### Reserved-record relations -/

/-- **Reorg-Subtype / environment refinement** (`Env.ReservedRecordsRel`). -/
theorem Env.RbHiddenEq.ofReservedRel {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.RbHiddenEq Ω) (hR : Env.ReservedRecordsRel D Δ Γ Ω Ω')
    (hhid : ∀ y ∈ Ω'.hidden, y ∈ Ω.hidden) : Env.RbHiddenEq Ω' := by
  refine h.mono ?_ hhid
  intro π' res' ℓ' a₀ α' τ_p' τs' b₀ β' g' f' hr
  obtain ⟨ρ, res₀, α₀, ts₀, β₀, g₀, f₀, hr₀, -⟩ := hR.resBorrow_origin hr
  exact .inr ⟨ρ, res₀, ℓ', α₀, τ_p', ts₀, β₀, g₀, f₀, hr₀⟩

/-- **The End's metadata step and the other `R`-coupled steps** (`Env.ReservedRecordsRelR`). -/
theorem Env.RbHiddenEq.ofReservedRelR {R : Value → Value → Prop} {D : BC.DeclCtx}
    {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (h : Env.RbHiddenEq Ω) (hR : Env.ReservedRecordsRelR R D Δ Γ Ω Ω')
    (hhid : ∀ y ∈ Ω'.hidden, y ∈ Ω.hidden) : Env.RbHiddenEq Ω' := by
  refine h.mono ?_ hhid
  intro π' res' ℓ' a₀ α' τ_p' τs' b₀ β' g' f' hr
  obtain ⟨ρ, res₀, α₀, ts₀, β₀, g₀, f₀, hr₀, -⟩ := hR.resBorrow_origin hr
  exact .inr ⟨ρ, res₀, ℓ', α₀, τ_p', ts₀, β₀, g₀, f₀, hr₀⟩

/-- **A subtyped value keeps the value-level form** (`Subtype.reserved_origin`: every reserved
    borrow of the target is one of the source with the same initial lifetimes). -/
theorem Value.RbEqOn.subtype {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet}
    {Λ : Finset LoanId} {H : List Lifetime} {v w : Value} (h : v.RbEqOn H)
    (hs : Subtype D Δ Γ Α Λ v w) : w.RbEqOn H := by
  refine h.back fun P res ℓ a₀ α τ_p τs b₀ β g f hr => ?_
  obtain ⟨Q, source, d₀, hq, hd, hrel, -⟩ := hs.reserved_origin hr rfl
  have hk : d₀.key = (1, ℓ, [a₀, b₀], τ_p, none, ∅) := hrel.1
  rw [d₀.eq_of_key hk] at hd
  obtain ⟨r, a, ss, b, g', rfl⟩ := Value.reservedDescriptor_resBorrow hd
  exact ⟨Q, r, ℓ, a, τ_p, ss, b, g', d₀.contract, hq⟩

/-! ### The hide (Reorg-Fold / Reorg-Forget-MB) -/

/-- Below a dead lifetime only dead lifetimes. -/
theorem BC.lftLe_dead_m418B {G : LftCtx} :
    ∀ {a b : Option Lifetime}, BC.LftLe G a b → BC.LftDead G b → BC.LftDead G a := by
  intro a b h
  induction h using BC.LftLe.rec with
  | refl => exact id
  | @assum α β hc =>
      intro hd
      cases hd with
      | dead he hn =>
          cases he
          exact absurd (G.liveValid _ hc).2 hn
      | emptyDead he => cases he
  | trans _ _ ih₁ ih₂ => exact fun hd => ih₁ (ih₂ hd)
  | deadLe hd => exact fun _ => hd

theorem BC.lftLe_into_m418B {G : LftCtx} {y : Lifetime}
    (hno : ∀ c ∈ G.constraints, c.longer = y → c.shorter = y) :
    ∀ {a b : Option Lifetime}, BC.LftLe G a b → b = some y → a = some y ∨ BC.LftDead G a := by
  intro a b h
  induction h using BC.LftLe.rec with
  | refl => exact fun hb => .inl hb
  | @assum α β hc =>
      intro hb
      cases hb
      exact .inl (by rw [show α = y from hno _ hc rfl])
  | @trans a m b h₁ _ ih₁ ih₂ =>
      intro hb
      rcases ih₂ hb with hm | hd
      · exact ih₁ hm
      · exact .inr (BC.lftLe_dead_m418B h₁ hd)
  | deadLe hd => exact fun _ => .inr hd

theorem BC.lftLe_from_m418B {G : LftCtx} {S : Finset Lifetime} {x : Lifetime}
    (hS : ∀ c ∈ G.constraints, (c.shorter = x ∨ c.shorter ∈ S) →
      c.shorter = c.longer ∨ c.longer ∈ S)
    (hx : x ∈ G.live) (hSl : S ⊆ G.live) :
    ∀ {a b : Option Lifetime}, BC.LftLe G a b → (a = some x ∨ ∃ s ∈ S, a = some s) →
      (b = some x ∨ ∃ s ∈ S, b = some s) := by
  intro a b h
  induction h using BC.LftLe.rec with
  | refl => exact id
  | @assum α β hc =>
      intro ha
      have hα : α = x ∨ α ∈ S := by
        rcases ha with h | ⟨s, hs, h⟩
        · cases h; exact .inl rfl
        · cases h; exact .inr hs
      rcases hS _ hc hα with heq | hm
      · have heq' : α = β := heq
        subst heq'
        rcases hα with rfl | hs
        · exact .inl rfl
        · exact .inr ⟨α, hs, rfl⟩
      · exact .inr ⟨β, hm, rfl⟩
  | trans _ _ ih₁ ih₂ => exact fun ha => ih₂ (ih₁ ha)
  | deadLe hd =>
      intro ha
      exfalso
      cases hd with
      | dead he hn =>
          rcases ha with h | ⟨s, hs, h⟩
          · rw [h] at he; cases he; exact hn hx
          · rw [h] at he; cases he; exact hn (hSl hs)
      | emptyDead he =>
          rcases ha with h | ⟨s, hs, h⟩
          · rw [h] at he; cases he
          · rw [h] at he; cases he

theorem Env.hctx_constraint_m418B {Γ : BC.LftCtx} {Ω : Env} {c : BC.LftConstraint}
    (hc : c ∈ (Env.hctx Γ Ω).constraints) :
    c ∈ Γ.constraints ∨ c.longer ∈ Ω.hidden := by
  simp only [Env.hctx, Finset.mem_union] at hc
  rcases hc with hc | hc
  · exact .inl hc
  · right
    simp only [Env.hctxAnchors, Finset.mem_filter, List.mem_toFinset, List.mem_map,
      List.mem_filter, decide_eq_true_eq] at hc
    obtain ⟨⟨p, ⟨-, hp⟩, rfl⟩, -⟩ := hc
    exact hp

/-- m363I's value-level hide lemma: a reserved borrow with `α₀ ≤ β₀` in `Γ^Ω`, `α₀` not dead,
    one of whose initial lifetimes is newly hidden (`H`, live, no constraint of `Γ` with distinct
    ends on it), has `α₀ = β₀`. -/
theorem Env.rbHiddenEq_hide_m418B {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω)
    {H : Finset Lifetime} (hHl : H ⊆ Γ.live)
    (hside : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H)
    {α₀ β₀ : Lifetime} (hle : BC.LftLe (Env.hctx Γ Ω) (some α₀) (some β₀))
    (hpre : α₀ ∈ Ω.hidden ∨ β₀ ∈ Ω.hidden → α₀ = β₀)
    (hα : ¬ BC.LftDead (Env.hctx Γ Ω) (some α₀))
    (hnew : α₀ ∈ H ∨ β₀ ∈ H) : α₀ = β₀ := by
  have hnh : ∀ z, z ∈ Γ.live → z ∉ Ω.hidden := fun z hz hzh => by
    have hi : z ∈ Ω.hidden.toFinset ∩ Γ.lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hzh, Finset.mem_union_left _ hz⟩
    rw [hhw.2.1] at hi
    simp at hi
  by_contra hne
  rcases hnew with hαH | hβH
  · have hS : ∀ c ∈ (Env.hctx Γ Ω).constraints, (c.shorter = α₀ ∨ c.shorter ∈ Ω.hidden.toFinset) →
        c.shorter = c.longer ∨ c.longer ∈ Ω.hidden.toFinset := by
      intro c hc hsh
      rcases Env.hctx_constraint_m418B hc with hcΓ | hlh
      · rcases hsh with hsx | hsh
        · by_cases heq : c.shorter = c.longer
          · exact .inl heq
          · exact absurd (hsx ▸ hαH) (hside c hcΓ heq).1
        · exact absurd (List.mem_toFinset.mp hsh) (hnh _ (Γ.liveValid c hcΓ).1)
      · exact .inr (List.mem_toFinset.mpr hlh)
    have hx : α₀ ∈ (Env.hctx Γ Ω).live := Finset.mem_union_left _ (hHl hαH)
    have hSl : Ω.hidden.toFinset ⊆ (Env.hctx Γ Ω).live := fun _ h => Finset.mem_union_right _ h
    rcases BC.lftLe_from_m418B hS hx hSl hle (.inl rfl) with h | ⟨s, hs, h⟩
    · cases h
      exact hne rfl
    · cases h
      exact hne (hpre (.inr (List.mem_toFinset.mp hs)))
  · have hno : ∀ c ∈ (Env.hctx Γ Ω).constraints, c.longer = β₀ → c.shorter = β₀ := by
      intro c hc hl
      rcases Env.hctx_constraint_m418B hc with hcΓ | hlh
      · by_cases heq : c.shorter = c.longer
        · rw [heq, hl]
        · exact absurd (hl ▸ hβH) (hside c hcΓ heq).2
      · exact absurd (hl ▸ hlh) (hnh _ (hHl hβH))
    rcases BC.lftLe_into_m418B hno hle rfl with h | hd
    · cases h
      exact hne rfl
    · exact hα hd

/-- **The hide, environment level**: a step from a well-formed, valid, `hidden_wf` state `Ω` (in
    `Γ`) to `Ω'` whose reserved borrows are reserved borrows of `Ω` (same initial lifetimes) and whose
    hidden lifetimes are those of `Ω` or newly hidden ones `H` (Reorg-Fold: `H = γ⃗`;
    Reorg-Forget-MB: `H`), under the rules' side conditions. -/
theorem Env.RbHiddenEq.hide {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {allowDead : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead) (hhw : Env.HiddenWf Γ Ω)
    (h : Env.RbHiddenEq Ω)
    {H : Finset Lifetime} (hHl : H ⊆ Γ.live)
    (hside : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H)
    (hrb : ∀ (π' : Path) (res' : Bool) (ℓ' : LoanId) (a₀ α' : Lifetime) (τ_p' : BC.Ty)
      (τs' : List BC.Ty) (b₀ : Lifetime) (β' : Option Lifetime) (g' f' : BC.Ty),
      EnvRead Ω' π' (.resBorrow res' ℓ' a₀ α' τ_p' τs' b₀ β' g' f') →
      ∃ (π : Path) (res : Bool) (ℓ : LoanId) (α : Lifetime) (τ_p : BC.Ty) (τs : List BC.Ty)
        (β : Option Lifetime) (g f : BC.Ty),
        EnvRead Ω π (.resBorrow res ℓ a₀ α τ_p τs b₀ β g f))
    (hhid : ∀ y ∈ Ω'.hidden, y ∈ Ω.hidden ∨ y ∈ H) :
    Env.RbHiddenEq Ω' := by
  intro π' res' ℓ' a₀ α' τ_p' τs' b₀ β' g' f' hr hh
  obtain ⟨π, res, ℓ, α, τ_p, τs, β, g, f, hr₀⟩ := hrb π' res' ℓ' a₀ α' τ_p' τs' b₀ β' g' f' hr
  have hpre := h π res ℓ a₀ α τ_p τs b₀ β g f hr₀
  obtain ⟨Α, hw⟩ := hwf.toWellFormed.readValue_hctx hr₀
  have hle : BC.LftLe (Env.hctx Γ Ω) (some a₀) (some b₀) := hw.2.2.1
  have hv := hwf.allLive_read_hctx hr₀
  have hα : ¬ BC.LftDead (Env.hctx Γ Ω) (some a₀) := by
    intro hd
    cases hd with
    | dead he hn =>
        cases he
        exact hn hv.1
    | emptyDead he => cases he
  by_cases hold : a₀ ∈ Ω.hidden ∨ b₀ ∈ Ω.hidden
  · exact hpre hold
  · have hnew : a₀ ∈ H ∨ b₀ ∈ H := by
      rcases hh with h' | h'
      · exact .inl ((hhid _ h').resolve_left fun e => hold (.inl e))
      · exact .inr ((hhid _ h').resolve_left fun e => hold (.inr e))
    exact Env.rbHiddenEq_hide_m418B hhw hHl hside hle hpre hα hnew

/-! ### Reserved borrows across a child-preserving write (Reorg-Fold's write) -/

/-- A write at a strict suffix never produces a reserved borrow (no `Write` rule builds one). -/
theorem Write.not_resBorrow_m418B {old new : Value} {S : PathElems} (hS : S ≠ [])
    {res : Bool} {ℓ : LoanId} {a₀ α : Lifetime} {τ_p : BC.Ty} {τs : List BC.Ty} {b₀ : Lifetime}
    {β : Option Lifetime} {g f : BC.Ty}
    (hw : Write old S new (.resBorrow res ℓ a₀ α τ_p τs b₀ β g f)) : False := by
  cases hw with
  | base hp _ => exact hS hp
  | _ => simp_all

/-- **A write of a node with the same children, no reserved borrow, keeps every reserved
    borrow**: every one of `Ω'` is read in `Ω` at the same path. -/
theorem EnvWrite.rbBack_m418B {Ω Ω' : Env} {π : Path} {old new : Value}
    (hrπ : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hc : ∀ e, old.childAt e = new.childAt e)
    (hnew : ∀ res ℓ a₀ α τ_p τs b₀ β g f, new ≠ .resBorrow res ℓ a₀ α τ_p τs b₀ β g f)
    {q : Path} {res : Bool} {ℓ : LoanId} {a₀ α : Lifetime} {τ_p : BC.Ty} {τs : List BC.Ty}
    {b₀ : Lifetime} {β : Option Lifetime} {g f : BC.Ty}
    (hr : EnvRead Ω' q (.resBorrow res ℓ a₀ α τ_p τs b₀ β g f)) :
    EnvRead Ω q (.resBorrow res ℓ a₀ α τ_p τs b₀ β g f) := by
  rcases EnvWrite.read_cases hw hr with ⟨-, h⟩ | ⟨S, rfl, hR⟩ | ⟨S, -, hne, old', -, hW⟩
  · exact h
  · cases S with
    | nil =>
        have := Read.det hR (.base rfl rfl)
        exact absurd this.symm (hnew _ _ _ _ _ _ _ _ _ _)
    | cons e S =>
        obtain ⟨c, hce, hcS⟩ := Read.cons_iff.mp hR
        rw [← hc e] at hce
        exact hrπ.append (Read.cons_iff.mpr ⟨c, hce, hcS⟩)
  · exact (Write.not_resBorrow_m418B hne hW).elim

/-- **Reorg-Fold, instance**: from the pre-state's invariant (well-formed and valid, `hidden_wf`),
    the fold's side conditions, the fold's write (`v₀ ↦ v₁`, same children) and the hidden
    relation (`Ω'.hidden = Ω.hidden ∪ γ⃗`). -/
theorem Env.RbHiddenEq.fold {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {v₀ v₁ : Value} {γs : List Lifetime} {allowDead : Bool}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω allowDead) (hhw : Env.HiddenWf Γ Ω)
    (h : Env.RbHiddenEq Ω)
    (hHl : γs.toFinset ⊆ Γ.live)
    (hside : ∀ c ∈ Γ.constraints, c.shorter ≠ c.longer →
      c.shorter ∉ γs.toFinset ∧ c.longer ∉ γs.toFinset)
    (hrπ : EnvRead Ω π v₀) (hw : EnvWrite Ω π v₁ Ω')
    (hc : ∀ e, v₀.childAt e = v₁.childAt e)
    (hv₁ : ∀ res ℓ a₀ α τ_p τs b₀ β g f, v₁ ≠ .resBorrow res ℓ a₀ α τ_p τs b₀ β g f)
    (hhid : ∀ a ∈ Ω'.hidden, a ∈ Ω.hidden ∨ a ∈ γs) :
    Env.RbHiddenEq Ω' := by
  refine h.hide hwf hhw hHl hside ?_ ?_
  · intro π' res' ℓ' a₀ α' τ_p' τs' b₀ β' g' f' hr
    exact ⟨π', res', ℓ', α', τ_p', τs', β', g', f', EnvWrite.rbBack_m418B hrπ hw hc hv₁ hr⟩
  · intro y hy
    rcases hhid y hy with h' | h'
    · exact .inl h'
    · exact .inr (List.mem_toFinset.mpr h')

end BorrowCheck.LLBCA

end
