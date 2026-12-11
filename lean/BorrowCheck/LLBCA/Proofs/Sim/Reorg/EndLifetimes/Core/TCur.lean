module

public import BorrowCheck.LLBCA.Proofs.WfCtxP2
public import BorrowCheck.LLBCA.Proofs.WfCtxP3
public import BorrowCheck.LLBCA.Proofs.ProtW
public import BorrowCheck.LLBCA.Proofs.ProtWP2

/-!
# Weak T-cur

`reports/bc3-assess-tcur.md` §2.1, §3.1–3.2. The current lifetime of a mutable borrow with a hidden
initial lifetime `α₀` is `∅`, `α₀`, a lifetime of `chain_Ω(α₀)`, or `α₀` is protected. This is
design v16's (S) corollary (§5.3–5.5). It follows from local well-formedness, under both alias
bodies:
- `Γ ∪ {hidden(Ω), ∅}` with `prot = chain = ∅`: only the first two cases;
- `Γ^Ω` with `prot = prot` and `chain = chain`: all four.

`Env.hctx_lftLe_into_hidden` is the body-independent statement. Its proof reads the current body
of `Env.hctx`. The twin `Env.hctx_lftLe_into_hidden`, on the real bodies, is what `bodies.diff`
proves it from at the flip.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-- Above a live lifetime, a derivation of `≤` only reaches live lifetimes. -/
private theorem BC.LftLe.live_of_live {Ξ : LftCtx} {x : Lifetime} {b : Option Lifetime}
    (h : BC.LftLe Ξ (some x) b) (hx : x ∈ Ξ.live) : ∃ y, b = some y ∧ y ∈ Ξ.live := by
  cases b with
  | none =>
      cases (BC.LftDead.emptyDead (Γ := Ξ) rfl).leDead h with
      | dead hdeq hn => cases hdeq; exact absurd hx hn
      | emptyDead hdeq => cases hdeq
  | some y =>
      by_cases hy : y ∈ Ξ.live
      · exact ⟨y, rfl, hy⟩
      · cases (BC.LftDead.dead rfl hy).leDead h with
        | dead hdeq hn => cases hdeq; exact absurd hx hn
        | emptyDead hdeq => cases hdeq

/-- A hidden anchor chain is a chain of anchor steps. -/
private theorem Env.anchorStep_of_chainStep {Ω : Env} {a b : Lifetime}
    (h : Relation.TransGen (Env.ChainStep Ω) a b) : Relation.TransGen (Env.AnchorStep Ω) a b := by
  induction h with
  | single h => exact .single ⟨h.1, Env.mem_hidden_of_mem_anchors h.1⟩
  | tail _ h ih => exact ih.tail ⟨h.1, Env.mem_hidden_of_mem_anchors h.1⟩

/-- (S) into a hidden lifetime in `Γ^Ω`, generalised over the endpoints for the induction. -/
private theorem Env.hctx_lftLe_into_hidden_aux {Γ : LftCtx} {Ω : Env}
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) {a b : Option Lifetime} (h : BC.LftLe (Env.hctx Γ Ω) a b) :
    ∀ x η, a = some x → b = some η → η ∈ Ω.hidden → x ∈ (Env.hctx Γ Ω).live →
      x = η ∨ Relation.TransGen (Env.ChainStep Ω) x η ∨
        (x ∉ Ω.hidden ∧ Env.Reaches Ω (· ∈ Γ.live) η) := by
  induction h with
  | refl heq =>
      intro x η ha hb _ _
      subst heq
      exact .inl (Option.some.inj (ha.symm.trans hb))
  | @assum α β hc =>
      intro x η ha hb hη _
      cases ha
      cases hb
      rcases Env.mem_hctx_constraints.mp hc with hc | ⟨hanc, hsh⟩
      · exact absurd (Γ.liveValid _ hc).2 (hX _ hη)
      · rcases hsh with hl | hh
        · exact .inr (.inr ⟨fun hh => hX _ hh hl, _, hl, .single ⟨hanc, hη⟩⟩)
        · exact .inr (.inl (.single ⟨hanc, hh⟩))
  | @trans α β γ h₁ h₂ ih₁ ih₂ =>
      intro x η ha hc hη hxl
      subst ha
      obtain ⟨y, rfl, hyl⟩ := BC.LftLe.live_of_live h₁ hxl
      by_cases hy : y ∈ Ω.hidden
      · rcases ih₂ y η rfl hc hη hyl with rfl | hch | ⟨hn, -⟩
        · exact ih₁ x y rfl rfl hy hxl
        · rcases ih₁ x y rfl rfl hy hxl with rfl | hch' | ⟨hxn, ζ, hζ, hr⟩
          · exact .inr (.inl hch)
          · exact .inr (.inl (hch'.trans hch))
          · exact .inr (.inr ⟨hxn, ζ, hζ, hr.trans (Env.anchorStep_of_chainStep hch)⟩)
        · exact absurd hy hn
      · rcases ih₂ y η rfl hc hη hyl with rfl | hch | ⟨-, hr⟩
        · exact absurd hη hy
        · obtain ⟨_, hstep, -⟩ := Relation.TransGen.head'_iff.mp hch
          exact absurd hstep.2 hy
        · refine .inr (.inr ⟨fun hxh => ?_, hr⟩)
          obtain ⟨y', hy', hy'h⟩ := Env.hctx_lftLe_hidden hX h₁ x rfl hxh
          cases hy'
          exact hy hy'h
  | deadLe hd =>
      intro x η ha _ _ hxl
      subst ha
      cases hd with
      | dead hdeq hn => cases hdeq; exact absurd hxl hn
      | emptyDead hdeq => cases hdeq

/-- **(S) into a hidden lifetime, real bodies**: in `Γ^Ω`,
    a live lifetime below a hidden `η` is `η`, a lifetime of `chain_Ω(η)`, or visible with `η`
    protected. -/
theorem Env.hctx_lftLe_into_hidden {Γ : LftCtx} {Ω : Env} (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    {x η : Lifetime} (h : BC.LftLe (Env.hctx Γ Ω) (some x) (some η)) (hη : η ∈ Ω.hidden)
    (hx : x ∈ (Env.hctx Γ Ω).live) :
    x = η ∨ x ∈ Env.chain Ω η ∨ (x ∉ Ω.hidden ∧ η ∈ Env.prot Γ Ω) := by
  rcases Env.hctx_lftLe_into_hidden_aux hX h x η rfl rfl hη hx with h | h | ⟨hn, hr⟩
  · exact .inl h
  · exact .inr (.inl (Env.mem_chain.mpr h))
  · exact .inr (.inr ⟨hn, Env.mem_reach.mpr hr⟩)

/-- (S) into a hidden lifetime in `Γ ∪ {hidden(Ω), ∅}`: only the lifetime itself. -/
private theorem BC.LftLe.extend_into_hidden_aux {Γ : LftCtx} {Ω : Env}
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live) {a b : Option Lifetime}
    (h : BC.LftLe (Γ.extend Ω.hidden []) a b) :
    ∀ x η, a = some x → b = some η → η ∈ Ω.hidden → x ∈ (Γ.extend Ω.hidden []).live → x = η := by
  induction h with
  | refl heq =>
      intro x η ha hb _ _
      subst heq
      exact Option.some.inj (ha.symm.trans hb)
  | assum hc =>
      intro x η ha hb hη _
      cases ha
      cases hb
      exact absurd (Γ.liveValid _ (BC.LftCtx.mem_extend_nil_constraints.mp hc)).2 (hX _ hη)
  | trans h₁ _ ih₁ ih₂ =>
      intro x η ha hc hη hxl
      subst ha
      obtain ⟨y, rfl, hyl⟩ := BC.LftLe.live_of_live h₁ hxl
      obtain rfl := ih₂ y η rfl hc hη hyl
      exact ih₁ x y rfl rfl hη hxl
  | deadLe hd =>
      intro x η ha _ _ hxl
      subst ha
      cases hd with
      | dead hdeq hn => cases hdeq; exact absurd hxl hn
      | emptyDead hdeq => cases hdeq

/-- The frozen lifetimes of `Γ^Ω` are frozen in `Γ` or protected: `frz(Γ, Ω)` is reached from frozen, hence live, lifetimes. -/
theorem Env.hctx_frozen_sub_prot {Γ : LftCtx} {Ω : Env} {x : Lifetime}
    (hx : x ∈ (Env.hctx Γ Ω).frozen) : x ∈ Γ.frozen ∨ x ∈ Env.prot Γ Ω := by
  rw [Env.hctx_frozen, Finset.mem_union] at hx
  refine hx.imp id fun h => ?_
  obtain ⟨ζ, hζ, hr⟩ := Env.mem_reach.mp h
  exact Env.mem_reach.mpr ⟨ζ, Γ.frozenLive hζ, hr⟩

/-- `frz(Γ, Ω)` is protected in any context whose live lifetimes contain the frozen lifetimes of
    `Γ` (real bodies; twin of `Env.prot_frz_subset`). -/
theorem Env.frz_subset_prot_of {Γ K : LftCtx} {Ω : Env} (h : Γ.frozen ⊆ K.live) :
    Env.frz Γ Ω ⊆ Env.prot K Ω := by
  intro a ha
  obtain ⟨ζ, hζ, hr⟩ := Env.mem_reach.mp ha
  exact Env.mem_reach.mpr ⟨ζ, h hζ, hr⟩

/-- **A protected lifetime of `frz(Γ, Ω)` stays protected in a context whose live lifetimes contain
    the frozen lifetimes of `Γ`** (body-independent, through the glue `Env.prot_filter_of_prot`;
    twin `Env.frz_subset_prot_of`). -/
theorem Env.prot_frz_subset {Γ K : LftCtx} {Ω : Env} (h : Γ.frozen ⊆ K.live) :
    ∀ a ∈ Env.prot Γ Ω, a ∈ Env.frz Γ Ω → a ∈ Env.prot K Ω :=
  Env.prot_filter_of_prot fun _ _ hy => Env.frz_subset_prot_of h hy

variable {D : BC.DeclCtx}

/-- **Weak T-cur** (`reports/bc3-assess-tcur.md` §3.2): a mutable borrow with a hidden initial
    lifetime `α₀` has current lifetime `∅`, `α₀` or a lifetime of `chain Ω α₀`, unless `α₀` is
    protected. -/
theorem Env.mutBorrow_current_weak {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormedAndLive D Δ Γ Ω ad) (hhw : Env.HiddenWf Γ Ω)
    {π : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead Ω π (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hα₀ : α₀ ∈ Ω.hidden) :
    α = none ∨ α = some α₀ ∨ (∃ x, α = some x ∧ x ∈ Env.chain Ω α₀) ∨
      α₀ ∈ Env.prot Γ Ω := by
  obtain ⟨Α, hw⟩ := hwf.toWellFormed.readValue_hctx hr
  have hval := hwf.allLive_read_hctx hr
  cases α with
  | none => exact .inl rfl
  | some x =>
      rcases Env.hctx_lftLe_into_hidden hhw.not_live hw.1 hα₀
          (BC.LftValid_some.mp hval.2.1) with rfl | h | ⟨-, h⟩
      · exact .inr (.inl rfl)
      · exact .inr (.inr (.inl ⟨x, rfl, h⟩))
      · exact .inr (.inr (.inr h))

end BorrowCheck.LLBCA

end
