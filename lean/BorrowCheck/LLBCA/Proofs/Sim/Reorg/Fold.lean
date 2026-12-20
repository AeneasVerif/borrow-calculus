module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqHide418
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitPhi
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PmbAnchorsHiddenFold
public import BorrowCheck.LLBCA.Proofs.ProtWP2
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Pin
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldContext
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.InitLfts
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLandingKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OuterLandingHide
public import BorrowCheck.LLBCA.Proofs.Sim.Core.TypeInversion
public import BorrowCheck.LLBCA.Proofs.Sim.Operand.HeldPinned2
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.NotSubject
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.FoldFormTransfer

/-!
# Reorg-Fold with hidden lifetimes

The simulation of BC Reorg-Fold hiding `γ⃗ ≠ []` (`reports/bc3-phase2-design.md` §3.1, policy
P): Reorg-Equiv to `Γ₀ = kill(Γ, γ⃗) ∪ {γ⃗, ∅}` (`FoldContext`), Reorg-PinDeadMutableBorrow on
the visible dead mutable borrows whose initial lifetime is in `γ⃗` (`Pin`), then LLBCα
Reorg-Fold. The extended context `Γ ∪ {hidden(Ω), ∅}` is unchanged by the hide, so the fold
is a write that keeps the children of the written node in a fixed context.
-/


@[expose] public section

namespace BorrowCheck.LLBCA

/-- A write of a value with the anchor pairs of the overwritten one keeps the anchor pairs of the
    environment, up to order. -/
theorem EnvWrite.anchors_perm_of_anchorList_eq {Ω Ω' : Env} {π : Path} {old new : Value}
    (hw : EnvWrite Ω π new Ω') (hr : EnvRead Ω π old) (h : new.anchorList = old.anchorList) :
    Ω'.anchors.Perm Ω.anchors := by
  have hp := hw.anchors_perm hr
  rw [h] at hp
  exact (List.perm_append_right_iff _).mp hp

/-- **A write replacing an ADT node by an ADT node with the same children keeps
    `Env.WellFormedAndLive`**, at a mutable path, into a context `Γ'` whose extension weakens the
    one of `Γ` with the same live lifetimes, keeping the anchor pairs (`Env.hctx_le`). -/
theorem Env.WellFormedAndLive.writeAdt {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {root ov nv : Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hl : Ω.lookup π.pos = some root) (hm : MutRead root π.projs ov)
    (hu : root.UnfoldedPath π.projs) (hn : PathElem.bot ∉ π.projs)
    (hw : EnvWrite Ω π nv Ω') (hc : ∀ e, ov.childAt e = nv.childAt e)
    (hov : ∃ T n c a τs vs ηs ζ φ, ov = .adt T n c a τs vs ηs ζ φ)
    (hnv : ∃ T n c a τs vs ηs ζ φ, nv = .adt T n c a τs vs ηs ζ φ)
    (hW : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω'))
    (hlive : ∀ a, a ∈ Γ'.live ∨ a ∈ Ω'.hidden ↔ a ∈ Γ.live ∨ a ∈ Ω.hidden)
    (hfr : Γ.frozen ⊆ Γ'.frozen) (hanch : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors)
    (hty : TyVarCtx.WellFormed D Δ Γ')
    (hnew : nv.WellFormed D Δ (Env.hctx Γ Ω) ∅)
    (hshape : nv.toBC.shape = ov.toBC.shape)
    (hval : nv.AllValidLifetimes (Γ.extend Ω.hidden [])) :
    Env.WellFormedAndLive D Δ Γ' Ω' := by
  have hfrW := Env.hctx_frozen_mono_of_anchors (Ω := Ω) (Ω' := Ω') hfr hanch
  have hliveW : ∀ a, a ∈ (Env.hctx Γ' Ω').live ↔ a ∈ (Env.hctx Γ Ω).live := fun a => by
    rw [Env.hctx_live_mem_iff, Env.hctx_live_mem_iff]; exact hlive a
  have hdeadW : ∀ α : Option Lifetime,
      BC.LftDead (Env.hctx Γ' Ω') α → BC.LftDead (Env.hctx Γ Ω) α := by
    intro α hd
    cases hd with
    | dead hdeq hn => cases hdeq; exact .dead rfl fun h => hn ((hliveW _).mpr h)
    | emptyDead hdeq => cases hdeq; exact .emptyDead rfl
  obtain ⟨T₀, n₀, c₀, a₀, t₀, vs₀, e₀, z₀, f₀, rfl⟩ := hov
  obtain ⟨T₁, n₁, c₁, a₁, t₁, vs₁, e₁, z₁, f₁, rfl⟩ := hnv
  have hr : EnvRead Ω π (.adt T₀ n₀ c₀ a₀ t₀ vs₀ e₀ z₀ f₀) := .base hl hm.toRead
  have backLeaf {ρ : Path} {x : Value} (hs : x.mutableSpineHead = false)
      (hx : EnvRead Ω' ρ x) : EnvRead Ω ρ x := by
    rcases EnvWrite.keep_read_back hl hm hw hc hx with ⟨_, he⟩ | hx | ⟨e, S, y, _, _, _, hwy, hy⟩
    · subst he; simp [Value.mutableSpineHead] at hs
    · exact hx
    · rw [← hwy.mutableSpineHead_eq (by simp), hy] at hs
      cases hs
  have fwdLeaf {ρ : Path} {x : Value} (hs : x.mutableSpineHead = false)
      (hx : EnvRead Ω ρ x) : EnvRead Ω' ρ x := by
    rcases EnvWrite.keep_read_fwd hl hm hw hc hx with ⟨_, he⟩ | hx | ⟨e, S, y, _, _, _, _, hy⟩
    · subst he; simp [Value.mutableSpineHead] at hs
    · exact hx
    · rw [hy] at hs
      cases hs
  have backMb {ρ : Path} {ℓ' : LoanId} {a₀ : Lifetime} {a : Option Lifetime}
      {p₀ p : BC.Ty} {c : Value} (hx : EnvRead Ω' ρ (.mutBorrow ℓ' a₀ a p₀ p c)) :
      ∃ c', EnvRead Ω ρ (.mutBorrow ℓ' a₀ a p₀ p c') := by
    rcases EnvWrite.keep_read_back hl hm hw hc hx with ⟨_, he⟩ | hx | ⟨e, S, y, _, _, hy, hwy, _⟩
    · cases he
    · exact ⟨c, hx⟩
    · obtain ⟨w, rfl, _, _⟩ := Write.cons_inv_mutBorrow hwy
      exact ⟨w, hy⟩
  have fwdMb {ρ : Path} {ℓ' : LoanId} {a₀ : Lifetime} {a : Option Lifetime}
      {p₀ p : BC.Ty} {c : Value} (hx : EnvRead Ω ρ (.mutBorrow ℓ' a₀ a p₀ p c)) :
      ∃ c', EnvRead Ω' ρ (.mutBorrow ℓ' a₀ a p₀ p c') := by
    rcases EnvWrite.keep_read_fwd hl hm hw hc hx with ⟨_, he⟩ | hx | ⟨e, S, y, _, _, hy, hwy, _⟩
    · cases he
    · exact ⟨c, hx⟩
    · obtain ⟨w, rfl⟩ := Write.mutBorrow_target_inv hwy
      exact ⟨w, hy⟩
  have backRl {ρ : Path} {res vis : Bool} {ℓ' : LoanId} {a₀ b₀ : Lifetime}
      {a b : Option Lifetime} {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
      (hx : EnvRead Ω' ρ (.resLoan res ℓ' a₀ a p c vis b₀ b f ts)) :
      ∃ c', EnvRead Ω ρ (.resLoan res ℓ' a₀ a p c' vis b₀ b f ts) := by
    rcases EnvWrite.keep_read_back hl hm hw hc hx with ⟨_, he⟩ | hx | ⟨e, S, y, _, _, hy, hwy, _⟩
    · cases he
    · exact ⟨c, hx⟩
    · obtain ⟨w, rfl⟩ := Write.resLoan_source_inv hwy
      exact ⟨w, hy⟩
  have fwdRl {ρ : Path} {res vis : Bool} {ℓ' : LoanId} {a₀ b₀ : Lifetime}
      {a b : Option Lifetime} {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
      (hx : EnvRead Ω ρ (.resLoan res ℓ' a₀ a p c vis b₀ b f ts)) :
      ∃ c', EnvRead Ω' ρ (.resLoan res ℓ' a₀ a p c' vis b₀ b f ts) := by
    rcases EnvWrite.keep_read_fwd hl hm hw hc hx with ⟨_, he⟩ | hx | ⟨e, S, y, _, _, hy, hwy, _⟩
    · cases he
    · exact ⟨c, hx⟩
    · obtain ⟨w, rfl⟩ := Write.resLoan_target_inv hwy
      exact ⟨w, hy⟩
  have backLoan {ρ : Path} {r : Value} {ℓ' : LoanId}
      (hx : EnvRead Ω' ρ r) (hid : r.loanId = some ℓ') :
      ∃ r₀, EnvRead Ω ρ r₀ ∧ r₀.loanId = some ℓ' := by
    rcases Value.loanId_eq_some_iff.mp hid with ⟨vis, a₀, a, f, fs, rfl⟩ |
      ⟨vis, A, a, f, fs, rfl⟩ | ⟨vis, a, c, rfl⟩ |
      ⟨res, a₀, a, p, c, vis, b₀, b, f, fs, rfl⟩ | ⟨vis, A, b₀, b, f, fs, c, rfl⟩
    · exact ⟨_, backLeaf rfl hx, rfl⟩
    · exact ⟨_, backLeaf rfl hx, rfl⟩
    · exact ⟨_, backLeaf rfl hx, rfl⟩
    · obtain ⟨c₀, hx₀⟩ := backRl hx
      exact ⟨_, hx₀, rfl⟩
    · exact ⟨_, backLeaf rfl hx, rfl⟩
  have backBorrow {ρ : Path} {r : Value} {ℓ' : LoanId}
      (hx : EnvRead Ω' ρ r) (hid : r.mutBorrowId = some ℓ') :
      ∃ r₀, EnvRead Ω ρ r₀ ∧ r₀.mutBorrowId = some ℓ' := by
    rcases Value.mutBorrowId_eq_some_iff.mp hid with ⟨a₀, a, p₀, p, c, rfl⟩ |
      ⟨A, b, p₀, p, c₀, c, v, rfl⟩ | ⟨res, a₀, a, p, ts, b₀, b, f₀, f, rfl⟩ |
      ⟨A, b₀, b, f₀, f, p, ts, rfl⟩ | ⟨a₀, _, p₀, p, c, v, rfl⟩
    · obtain ⟨c₀, hx₀⟩ := backMb hx
      exact ⟨_, hx₀, rfl⟩
    · exact ⟨_, backLeaf rfl hx, rfl⟩
    · exact ⟨_, backLeaf rfl hx, rfl⟩
    · exact ⟨_, backLeaf rfl hx, rfl⟩
    · exact ⟨_, backLeaf rfl hx, rfl⟩
  have hbindings : ∀ q ∈ Ω'.bindings,
      Value.WellFormed D Δ (Env.hctx Γ Ω) ∅ q.2 := by
    cases hw with
    | @base old out hlook hwrite he =>
        cases Option.some.inj (hlook.symm.trans hl)
        subst Ω'
        obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hl
        obtain ⟨binder, root'⟩ := q
        change root' = root at he
        subst root'
        have hrw := hwf.bindingsWf (binder, root) (List.mem_of_getElem? hq)
        exact update_forall (P := fun v => Value.WellFormed D Δ (Env.hctx Γ Ω) ∅ v) hq
          hwf.bindingsWf (hrw.write_pres hwrite hm hnew hshape hn hu hwf.declsWf)
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hty
    bindingsWf := fun q hq => (hbindings q hq).mono hwf.declsWf hW hfrW (fun _ => hdeadW)
      fun η _ h => (hliveW η).mpr h
    mlToMbH := ?_
    mbToMlH := ?_
    cmlToCmbH := ?_
    cmbToCmlH := ?_
    rlToRbH := ?_
    rbToRlH := ?_
    crlToCrbH := ?_
    crbToCrlH := ?_
    loanUnique := ?_
    borrowUnique := ?_
    sbToSlH := ?_
    symbolicAgreement := ?_
    symbolicConditionalAgreement := ?_
    conditionalAgreement := ?_
    allLive := ?_ }
  · intro π_l vis ℓ' a₀ a f fs hx
    obtain ⟨π_b, b₀, b, p₀, p, c, hb, hrel⟩ := hwf.mlToMbH (backLeaf rfl hx)
    rcases hb with hb | ⟨τ_c, hb⟩
    · obtain ⟨c', hb'⟩ := fwdMb hb
      exact ⟨π_b, b₀, b, p₀, p, c', .inl hb', ⟨hrel.1, hrel.2.mono hW⟩⟩
    · exact ⟨π_b, b₀, b, p₀, p, c, .inr ⟨τ_c, fwdLeaf rfl hb⟩, ⟨hrel.1, hrel.2.mono hW⟩⟩
  · intro π_b ℓ' a₀ a p₀ p c hx
    obtain ⟨c₀, hx₀⟩ := backMb hx
    obtain ⟨π_l, vis, b₀, b, f, fs, hl', hrel⟩ := hwf.mbToMlH hx₀
    exact ⟨π_l, vis, b₀, b, f, fs, fwdLeaf rfl hl', ⟨hrel.1, hrel.2.mono hW⟩⟩
  · intro π_l vis ℓ' A a f fs hx
    obtain ⟨π_b, b, p₀, p, c₀, c, v, hb, hty⟩ := hwf.cmlToCmbH (backLeaf rfl hx)
    exact ⟨π_b, b, p₀, p, c₀, c, v, fwdLeaf rfl hb, hty.mono hW⟩
  · intro π_b ℓ' A b p₀ p c₀ c v hx
    obtain ⟨π_l, vis, a, f, fs, hl', hty⟩ := hwf.cmbToCmlH (backLeaf rfl hx)
    exact ⟨π_l, vis, a, f, fs, fwdLeaf rfl hl', hty.mono hW⟩
  · intro π_l res vis ℓ' a₀ b₀ b a p f fs c hx
    obtain ⟨c₀, hx₀⟩ := backRl hx
    obtain ⟨π_b, res', a', b', p', f₀', f', fs', hb, hp, hf⟩ := hwf.rlToRbH hx₀
    exact ⟨π_b, res', a', b', p', f₀', f', fs', fwdLeaf rfl hb, hp.mono hW, hf.mono hW⟩
  · intro π_b res ℓ' a₀ a b₀ b p f₀ f fs hx
    obtain ⟨π_l, res', vis, a', b', p', f', fs', c, hl', hp, hf⟩ :=
      hwf.rbToRlH (backLeaf rfl hx)
    obtain ⟨c', hl''⟩ := fwdRl hl'
    exact ⟨π_l, res', vis, a', b', p', f', fs', c', hl'', hp.mono hW, hf.mono hW⟩
  · intro π_l vis ℓ' A b₀ b f fs c hx
    obtain ⟨π_b, b', f₀', f', p, fs', hb, hty, hf⟩ := hwf.crlToCrbH (backLeaf rfl hx)
    exact ⟨π_b, b', f₀', f', p, fs', fwdLeaf rfl hb, hty.mono hW, hf.mono hW⟩
  · intro π_b ℓ' A b₀ b f₀ f p fs hx
    obtain ⟨π_l, vis, b', f', fs', c, hl', hty, hf⟩ := hwf.crbToCrlH (backLeaf rfl hx)
    exact ⟨π_l, vis, b', f', fs', c, fwdLeaf rfl hl', hty.mono hW, hf.mono hW⟩
  · intro ρ ρ' ℓ' v v' hx hx' hi hi'
    obtain ⟨v₀, hx₀, hi₀⟩ := backLoan hx hi
    obtain ⟨v₁, hx₁, hi₁⟩ := backLoan hx' hi'
    exact hwf.loanUnique hx₀ hx₁ hi₀ hi₁
  · intro ρ ρ' ℓ' v v' hx hx' hi hi'
    obtain ⟨v₀, hx₀, hi₀⟩ := backBorrow hx hi
    obtain ⟨v₁, hx₁, hi₁⟩ := backBorrow hx' hi'
    exact hwf.borrowUnique hx₀ hx₁ hi₀ hi₁
  · intro π_b ℓ' a₀ τ₀ a τ hx
    obtain ⟨π_l, vis, β, v_l, hl', hle, hsub⟩ := hwf.sbToSlH (backLeaf rfl hx)
    exact ⟨π_l, vis, β, v_l, fwdLeaf rfl hl', hW.lftLe hle, hsub.mono hW⟩
  · intro ρ ρ' t lit lit' vis vis' hx hx'
    exact hwf.symbolicAgreement (backLeaf rfl hx) (backLeaf rfl hx')
  · intro ρ ρ' t lit vis bit v τ₀ τ hx hx'
    exact hwf.symbolicConditionalAgreement (backLeaf rfl hx) (backLeaf rfl hx')
  · intro ρ ρ' t bit bit' v v' τ₀ τ τ₀' τ' hx hx'
    exact hwf.conditionalAgreement (backLeaf rfl hx) (backLeaf rfl hx')
  · have hliveE : ∀ a, BC.LftLive (Γ.extend Ω.hidden []) a →
        BC.LftLive (Γ'.extend Ω'.hidden []) a := fun a h =>
      (BC.LftCtx.extend_nil_live _ _ a).mpr ((hlive a).mpr ((BC.LftCtx.extend_nil_live _ _ a).mp h))
    unfold Env.AllValidLifetimes
    simp only [Value.AllValidLifetimes.hctx_iff]
    suffices h : ∀ q ∈ Ω'.bindings, Value.AllValidLifetimes (Γ.extend Ω.hidden []) q.2 from
      fun q hq => Value.AllValidLifetimes.monoLive hliveE (h q hq)
    cases hw with
    | @base old out hlook hwrite he =>
        cases Option.some.inj (hlook.symm.trans hl)
        subst Ω'
        obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hl
        obtain ⟨binder, root'⟩ := q
        change root' = root at he
        subst root'
        exact update_forall (P := Value.AllValidLifetimes (Γ.extend Ω.hidden [])) hq
          (fun r hr => Value.AllValidLifetimes.hctx_iff.mp (hwf.allLive r hr))
          ((Value.AllValidLifetimes.hctx_iff.mp
            (hwf.allLive (binder, root) (List.mem_of_getElem? hq))).write hwrite hval)

/-- The value at a mutable place whose BC view is a constructor application is an LLBCα
    constructor application. -/
theorem cons_of_mutable_image {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {π : Path} {v : Value} {T : String} {n : Nat}
    {τs fields : List BC.Ty}
    (hwf : v.WellFormed D Δ Γ ∅) (hal : v.AllValidLifetimes Γ)
    (hc : Ω.ClosedCycles) (hnc : PathElem.cycle ∉ π.projs)
    (hr : EnvRead Ω π v) (hto : v.toBC = .cons T n τs fields) :
    ∃ υs, v = .adt T n true none τs υs [] none false ∧ υs.map Value.toBC = fields := by
  apply Value.toBC_cases hto
  case cons =>
    intro T' n' αs? τs' vs ηs ζ φ fields' he hlen hel ht
    subst he
    simp only [BC.Ty.cons.injEq] at ht
    obtain ⟨rfl, rfl, rfl, rfl⟩ := ht
    obtain ⟨T_d, -, hcons, -, -, -, hnil, -⟩ := hwf
    obtain ⟨rfl, rfl, rfl⟩ := hnil rfl
    have hα : αs? = none := hcons.mp rfl
    subst hα
    refine ⟨vs, rfl, List.ext_getElem (by simpa using hlen) fun i h₁ h₂ => ?_⟩
    simpa using hel i (by simpa using h₁)
  case mutLoanHidden =>
    intro ℓ a₀ a f fs he ht
    exact (hidden_absurd_empty hc hnc hr hwf hal
      (Or.inl ⟨ℓ, a₀, a, f, fs, he, ht.symm⟩)).elim
  case cyclicMutLoanHidden =>
    intro ℓ A a f fs he ht
    exact (hidden_absurd_empty hc hnc hr hwf hal
      (Or.inr (Or.inl ⟨ℓ, A, a, f, fs, he, ht.symm⟩))).elim
  case shrLoanHidden =>
    intro ℓ a inner τ_inner he hinner ht
    subst ht
    exact (hidden_absurd_empty hc hnc hr hwf hal
      (Or.inr (Or.inr ⟨ℓ, a, inner, he, hinner⟩))).elim
  case resLoanHidden =>
    intro ℓ a₀ a p inner b₀ b f fs he ht
    subst he
    have hres : (Value.resLoan false ℓ a₀ a p inner false b₀ b f fs).ReservedImage
        (.cons T n τs fields) :=
      ⟨by simpa only [Value.toBC] using ht.symm, trivial⟩
    exact (hres.not_plain hwf hal trivial).elim
  case cyclicResLoanHidden =>
    intro ℓ Α_c b₀ b f fs inner he ht
    subst he
    have hres : (Value.cyclicResLoan false ℓ Α_c b₀ b f fs inner).ReservedImage
        (.cons T n τs fields) :=
      ⟨by simpa only [Value.toBC] using ht.symm, trivial⟩
    exact (hres.not_plain hwf hal trivial).elim
  case fnPtr =>
    intro f τs τ_fn τ_fn_0 hv he
    subst hv
    exact (Value.WellFormed.fnPtr_visible_absurd hwf (by simp [← he, fnPtrForeignHead])).elim
  case var | tuple | mutLoanVisible | mutBorrow | deadMutBorrow | cyclicMutLoanVisible
    | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoanVisible | shrBorrow
    | deadShrBorrow | resLoanReserved | resLoanVisible | resBorrowReserved
    | resBorrowMutable | activatedResLoan | activatedResBorrow | cyclicResLoanVisible
    | cyclicResBorrow | box | adt | bot | litUntagged | litHidden | litVisible | ifThenElseTrue
    | ifThenElseFalse | variants =>
      intros
      simp only [reduceCtorEq] at *

/-- Getting an element of a well-formed value list. -/
theorem Values.WellFormed.getElem {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} :
    ∀ {vs : List Value}, Values.WellFormed D Δ Γ Α vs ad →
      ∀ k (hk : k < vs.length), vs[k].WellFormed D Δ Γ Α ad
  | [], _, k, hk => by simp at hk
  | v :: vs, h, 0, _ => h.1
  | v :: vs, h, k + 1, hk => Values.WellFormed.getElem h.2 k (by simpa using hk)

/-- **The local well-formedness of the folded value** (the `W` clause of a folded ADT), from
    that of the constructor application and the field typing of Fold-Value. -/
theorem Value.WellFormed.foldNode {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat} {τs τs' : List BC.Ty}
    {αs' : List (Option Lifetime)} {υs : List Value} {γs : List Lifetime} {T_d : BC.TypeDecl}
    (hD : D.WellFormed)
    (hold : (Value.adt T n true none τs υs [] none false).WellFormed D Δ Γ Α ad)
    (hT : D.HasTypeDecl T T_d) (hlenα : αs'.length = T_d.lifetimes.length)
    (hlenτ : τs.length = τs'.length)
    (hγ : γs.length = (T_d.ctorExists n).length) (hnd : γs.Nodup)
    (hτs' : ∀ τ ∈ τs', BC.Ty.WellFormed D Δ.toBC τ)
    (hty : ∀ k (hk : k < υs.length) (hk' : k < (T_d.fieldTypesExists n αs' τs' (γs.map some)).length),
      HasType D Δ Γ Α υs[k] (T_d.fieldTypesExists n αs' τs' (γs.map some))[k]) :
    (Value.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs none
      false).WellFormed D Δ Γ Α ad := by
  obtain ⟨T_d', hT', -, -, hτl, hn, -, -, hlen, -, -, hvs, -⟩ := hold
  obtain rfl := hT.unique hT'
  refine ⟨T_d, hT, ?_, ?_, ?_, hn, ?_, ?_, ?_⟩
  · simp
  · -- Fold-Value pins the header it folds at
    intro a t ha
    simp only [Option.some.injEq, Prod.mk.injEq] at ha
    obtain ⟨rfl, rfl⟩ := ha
    have hτl' : τs'.length = T_d.typeVars.length := hlenτ ▸ hτl
    exact ⟨hlenα, ⟨αs', τs', rfl, hlenα, hτl'⟩, adtHeader_wellFormed hT hlenα hτl' hτs',
      BC.SubtypeM.reflOld rfl⟩
  · rw [← hlenτ]
    exact hτl
  · intro h
    cases h
  · intro _
    exact ⟨hγ, hnd, fun h => (h rfl).elim⟩
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
  have hlen' : υs.length = (T_d.fieldTypesExists n αs' τs' (γs.map some)).length := by
    rw [hlen]
    simp [BC.TypeDecl.length_fieldTypesExists]
  refine ⟨hlen', fun k hk hk' => ?_, fun _ k hk hk' => hty k hk hk', hvs, hτs'⟩
  have hw := Values.WellFormed.getElem hvs k hk
  exact BC.SubtypeM.toCompat hD (hty k hk hk') ((hw.weak hD).toBCWF)

private theorem flatMap_set_perm_append {α β : Type} (f : α → List β) (L : List β) :
    ∀ {l : List α} {i : Nat} {x y : α}, l[i]? = some y → (f x).Perm (f y ++ L) →
      ((l.set i x).flatMap f).Perm (l.flatMap f ++ L)
  | [], _, _, _, h, _ => by simp at h
  | a :: l, 0, x, y, h, he => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.flatMap_cons, List.append_assoc]
      refine he.append_right (l.flatMap f) |>.trans ?_
      simp only [List.append_assoc]
      exact List.Perm.append_left _ List.perm_append_comm
  | a :: l, i + 1, x, y, h, he => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, List.flatMap_cons, List.append_assoc]
      exact (flatMap_set_perm_append f L h he).append_left (f a)

/-- Extending with lifetimes that are live anyway does not change a context. -/
theorem extend_nil_eq_of_live {Γ : BC.LftCtx} {X Y : List Lifetime}
    (h : ∀ a, a ∈ X ↔ a ∈ Y ∨ (a ∈ Γ.live ∧ a ∈ X)) : Γ.extend X [] = Γ.extend Y [] := by
  apply BC.LftCtx.ext
  · ext a
    rw [BC.LftCtx.extend_nil_live, BC.LftCtx.extend_nil_live]
    constructor
    · rintro (ha | ha)
      · exact .inl ha
      · rcases (h a).mp ha with ha | ⟨ha, -⟩
        · exact .inr ha
        · exact .inl ha
    · rintro (ha | ha)
      · exact .inl ha
      · exact .inr ((h a).mpr (.inl ha))
  · rw [BC.LftCtx.extend_nil_frozen, BC.LftCtx.extend_nil_frozen]
  · ext c
    rw [BC.LftCtx.mem_extend_nil_constraints, BC.LftCtx.mem_extend_nil_constraints]

theorem bind_pure_ofOpt (l : List (Option Lifetime)) :
    (do let a ← l; pure (BC.LftVar.ofOpt a)) = l.map BC.LftVar.ofOpt := by
  induction l with
  | nil => rfl
  | cons a l ih =>
      simp only [List.map_cons, ← ih]
      rfl

/-- **Protection across Reorg-Fold** (`Env.prot_or_chain`): a lifetime protected before the
    fold is protected after it, or a lifetime of `γ⃗` (now hidden by the new folded value) is a
    chain member of it. No hypothesis on the anchors: anchors in `γ⃗` below bottoms are allowed
    (CE-HL, `bc3-assess-s7-foldunfold.md` §2). -/
theorem fold_prot_or_chain {Γ : BC.LftCtx} {γs : List Lifetime} {Ω₁ Ω' : Env} {π : Path}
    {old new : Value} {α₀ : Lifetime} (hh : HideCtx Γ γs) (hrπ : EnvRead Ω₁ π old)
    (hw : EnvWrite Ω₁ π new Ω') (hmemH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω₁.hidden ∨ a ∈ γs)
    (hal : new.anchorList = old.anchorList) (h : α₀ ∈ Env.prot (hideBase Γ γs) Ω₁) :
    α₀ ∈ Env.prot (Γ.kill γs.toFinset) Ω' ∨ ∃ γ ∈ γs, γ ∈ Env.chain Ω' α₀ := by
  have hγof : ∀ z ∈ (hideBase Γ γs).live, z ∉ (Γ.kill γs.toFinset).live → z ∈ γs :=
    fun z hz hz' => by
      by_contra hn
      exact hz' (hh.mem_kill_live.mpr ⟨hh.base_live.mp hz, hn⟩)
  refine (Env.prot_or_chain (fun p hp => (hw.anchors_iff_of_anchorList hrπ hal p).mpr hp)
    (fun a ha => (hmemH a).mpr (.inl ha)) (fun z hz hz' => (hmemH z).mpr (.inr (hγof z hz hz')))
    h).imp_right ?_
  rintro ⟨γ, hγl, hγk, hγc⟩
  exact ⟨γ, hγof γ hγl hγk, hγc⟩

/-- Below a written path whose old and new values have the same children, the reads before
    and after the write agree. -/
theorem EnvWrite.read_below_iff {Ω Ω' : Env} {π : Path} {old new x : Value}
    (hrπ : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω')
    (hc : ∀ e, old.childAt e = new.childAt e) {S : PathElems} (hS : S ≠ []) :
    EnvRead Ω (π ++ S) x ↔ EnvRead Ω' (π ++ S) x := by
  constructor
  · intro h
    cases S with
    | nil => exact absurd rfl hS
    | cons e S =>
        cases hrπ with
        | base hl hrd =>
            cases h with
            | base hl' hrd' =>
                change Ω.lookup π.pos = _ at hl'
                rw [hl] at hl'
                cases hl'
                obtain ⟨y, hy, hyS⟩ := Read.split hrd'
                obtain rfl := Read.det hy hrd
                obtain ⟨c, hce, hcS⟩ := Read.cons_iff.mp hyS
                rw [hc e] at hce
                exact hw.read_written.append (Read.cons_iff.mpr ⟨c, hce, hcS⟩)
  · intro h
    rcases EnvWrite.read_cases hw h with ⟨hd, -⟩ | ⟨S₂, hS₂, hR⟩ | ⟨S₃, hπ, hne, -⟩
    · exact absurd ⟨rfl, List.prefix_append _ _⟩ hd.1
    · have hS₂' : S = S₂ := by
        have h' : π.projs ++ S = π.projs ++ S₂ := congrArg Path.projs hS₂
        exact List.append_cancel_left h'
      subst hS₂'
      cases S with
      | nil => exact absurd rfl hS
      | cons e S =>
          obtain ⟨c, hce, hcS⟩ := Read.cons_iff.mp hR
          rw [← hc e] at hce
          exact hrπ.append (Read.cons_iff.mpr ⟨c, hce, hcS⟩)
    · have h' : π.projs = π.projs ++ S ++ S₃ := congrArg Path.projs hπ
      have hl := congrArg List.length h'
      simp only [List.length_append] at hl
      cases S with
      | nil => exact absurd rfl hS
      | cons e S => simp at hl; omega

/-- **The fold's pin pass is done, before the fold** (`reports/bc3-hcs-design-v17.md` §3.1, P-PIN
    with the eager wrap of §3.2): every mutable borrow at a position BC does not see, pinnable for
    its initial lifetime, whose initial lifetime is in `A` (the lifetimes the fold hides or may
    unprotect), lies inside the value to fold (`inU`). The others were pinned (dead, LOWER/NORM
    first) or wrapped below a `⊥` (no longer pinnable). -/
def Env.FoldPassDone (A : Lifetime → Prop) (inU : Path → Prop) (Ω : Env) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    ((A α₀ ∧ Ω.PinnablePath α₀ π_b) ∨
     (∃ a, α = some a ∧ A a ∧ Ω.PinnablePath a π_b)) →
    inU π_b

/-- **The fold's pin pass, after the fold**: a mutable borrow at a position BC does not see,
    pinnable for its hidden, unprotected initial or view lifetime, lies inside the new folded value
    at `π` (`Env.FoldPassDone` transported across the fold). -/
def Env.FoldPinnedOutside (Γ : BC.LftCtx) (Ω : Env) (π : Path) : Prop :=
  ∀ (π_b : Path) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value), EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → ¬ Ω.VisiblePath π_b →
    ((α₀ ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∧ Ω.PinnablePath α₀ π_b) ∨
     (∃ a, α = some a ∧ a ∈ Ω.hidden.toFinset \ Env.prot Γ Ω ∧ Ω.PinnablePath a π_b)) →
    ∃ S : PathElems, π_b = π ++ S

open Classical in
/-- **P2-K's protection gate pulls back across Reorg-Fold** (round m17; the fold twin of
    `Env.prot_killSet_forget_pullback`): the anchor pairs are kept, and a live lifetime of
    `kill(kill(Γ, γ⃗), {a})` is live in `kill(Γ₀, {a})`. -/
theorem Env.prot_killSet_fold_pullback_m17 {Γ : BC.LftCtx} {γs : List Lifetime} {Ω Ω' : Env}
    {α₀ a : Lifetime} (hh : HideCtx Γ γs) (hA : ∀ q ∈ Ω'.anchors, q ∈ Ω.anchors)
    (hp : α₀ ∈ Env.prot ((Γ.kill γs.toFinset).kill {a}) Ω') :
    α₀ ∈ Env.prot ((hideBase Γ γs).kill {a}) Ω := by
  refine Env.prot_mono_of_anchors (fun s hs => ?_) hA hp
  obtain ⟨hs₁, hs₂⟩ := Finset.mem_filter.mp hs
  refine Finset.mem_filter.mpr ⟨hh.base_live.mpr (hh.mem_kill_live.mp hs₁).1,
    fun ⟨b, hb, hle⟩ => hs₂ ⟨b, hb, ?_⟩⟩
  have := BC.LftLe.killSet_mono γs.toFinset hle
  rwa [hh.base_kill] at this

/-- **P2-K-H after a current-frame hide of `γ⃗`** (round m287A; port of m283C's kernel-checked
    `hide_outerProtKillFormsH_m283C`, `reports/bc3-wC-m283.md` fact 3, correction 2): Reorg-Fold
    of `γ⃗` (`fold_hide_sim`) and Forget-MB with `γ⃗ = H`, from P2-K-H, P2-K-W and FKS's outer clause
    `Env.FksOuter` at the source. The hypotheses are facts both sites derive: `hWK`, `hmemH`,
    `hγnh`, `hγfr₀`, `hfzK`, the read-back `hrb`, and the protection pull-back `hpb` for old hidden
    lifetimes. No vacuity is used: `α₀ ∈ γ⃗` → `Env.FksOuter` at the view; view `∈ γ⃗` → P2-K-W; both
    old → P2-K-H. -/
theorem hide_outerProtKillFormsH_m287A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ Γ₁ : BC.LftCtx}
    {Ω Ω' : Env} {γs : List Lifetime}
    (hWK : BC.Ctx.Le (Env.hctx Γ₀ Ω) (Env.hctx Γ₁ Ω'))
    (hmemH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden ∨ a ∈ γs)
    (hγnh : ∀ a ∈ γs, a ∉ Ω.hidden) (hγfr₀ : ∀ a ∈ γs, a ∉ Γ₀.frozen)
    (hfrzK : Env.frz Γ₀ Ω ⊆ Env.frz Γ₁ Ω')
    (hpb : ∀ a, a ∈ Ω.hidden → a ∈ Env.prot Γ₁ Ω' → a ∈ Env.prot Γ₀ Ω)
    (hrb : ∀ {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
      {w : Value}, Ω'.OutsideCurFrame π_b → EnvRead Ω' π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ Ω'.VisiblePath π_b →
      EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ Ω.OutsideCurFrame π_b ∧
        ¬ Ω.VisiblePath π_b)
    (hO : Env.FksOuter D Δ Γ₀ Ω) (hW : Env.FksViewKillProt D Δ Γ₀ Ω)
    (hH : Env.OuterProtKillFormsH_m281I D Δ Γ₀ Ω) :
    Env.OuterProtKillFormsH_m281I D Δ Γ₁ Ω' := by
  classical
  intro π_b ℓ α₀ a τ_p_0 τ_p w hr hout hnv ha hp hfz hne
  obtain ⟨hr₀, ho₀, hnv₀⟩ := hrb hout hr hnv
  have hfz₀ : a ∉ Env.frz Γ₀ Ω := fun hm => hfz (hfrzK hm)
  rcases (hmemH a).mp (List.mem_toFinset.mp ha) with ha' | ha'
  · exact HasType.mono (hWK.kill _) (hH π_b ℓ α₀ a τ_p_0 τ_p w hr₀ ho₀ hnv₀
      (List.mem_toFinset.mpr ha') (hpb a ha' hp) hfz₀ hne)
  · by_cases hα : α₀ ∈ Ω.hidden.toFinset
    · exact HasType.mono (hWK.kill _) (hW π_b ℓ α₀ a τ_p_0 τ_p w hr₀ hnv₀ ho₀ hα
        (fun h => hγnh a ha' (List.mem_toFinset.mp h)) (hγfr₀ a ha'))
    · exact HasType.mono (hWK.kill _) (hO π_b ℓ α₀ a τ_p_0 τ_p w
        ⟨hr₀, hnv₀, ho₀, hα, fun h => hγnh a ha' (List.mem_toFinset.mp h), .inl (hγfr₀ a ha')⟩)

/-- **N1 at the source** (round m287A; port of m283C's kernel-checked `hN1_source_m283C`,
    `reports/bc3-wC-m283.md` fact 4): a mutable borrow whose initial lifetime `α₀ ∈ γ⃗` is not
    hidden and only reflexively constrained (the hide's context) has its view at `α₀` (its view is
    live and `≤ α₀`). So a borrow of a newly hidden `α₀` is no subject of F‴ₕ (`a ≠ α₀`). -/
theorem hN1_source_m287A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {Ω : Env}
    {γs : List Lifetime} (hwf : Env.WellFormedAndLive D Δ Γ₀ Ω)
    (hγX : ∀ a ∈ γs, a ∉ Ω.hidden)
    (hunc : ∀ γ ∈ γs, ∀ c ∈ Γ₀.constraints, c.shorter ≠ c.longer → c.longer ≠ γ)
    (hup : ∀ γ ∈ γs, ∀ c ∈ Ω.upConstraints, c.longer ≠ γ)
    {π_b : Path} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) (hα : α₀ ∈ γs) : a = α₀ := by
  have hle := hwf.toWellFormed.view_le_init hr
  have hval := hwf.allLive_of_envRead hr
  simp only [Value.AllValidLifetimes] at hval
  have hlive : BC.LftLive (Env.hctx Γ₀ Ω) a :=
    BC.LftLive.hctx_iff.mpr (BC.LftValid_some.mp hval.2.1)
  rcases Env.hctx_lftLe_into_visible_unconstrained (hγX α₀ hα) (hunc α₀ hα) (hup α₀ hα) hle with
      h | hd
  · exact Option.some.inj h
  · exfalso
    cases hd with
    | dead he hn =>
        obtain rfl := Option.some.inj he
        exact hn hlive
    | emptyDead he => cases he

private theorem fold_envRead_withUp_iff {Ω : Env} {U' : Finset BC.LftConstraint}
    {π : Path} {v : Value} : EnvRead (Ω.withUp U') π v ↔ EnvRead Ω π v :=
  ⟨fun h => by cases h with | base hl hrd => exact .base hl hrd,
   fun h => by cases h with | base hl hrd => exact .base hl hrd⟩

private theorem fold_insideFoldedHidingChain_withUp_iff {Ω : Env} {U' : Finset BC.LftConstraint}
    {π : Path} {a : Lifetime} :
    (Ω.withUp U').InsideFoldedHidingChain π a ↔ Ω.InsideFoldedHidingChain π a := by
  constructor
  · rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hp, hpr, hrf, hm⟩
    exact ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hp, hpr, fold_envRead_withUp_iff.mp hrf, hm⟩
  · rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hp, hpr, hrf, hm⟩
    exact ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hp, hpr, fold_envRead_withUp_iff.mpr hrf, hm⟩

private theorem fold_borrowDep_withUp_iff {Ω : Env} {U' : Finset BC.LftConstraint}
    {a b : LoanId} {k : Nat} : BorrowDep (Ω.withUp U') a b k → BorrowDep Ω a b k := by
  intro h
  induction h with
  | single hd =>
      cases hd with
      | borrow hr hb hread hmb hn =>
          exact .single (.borrow (fold_envRead_withUp_iff.mp hr) hb hread hmb hn)
      | loan hr hb hread hml hn =>
          exact .single (.loan (fold_envRead_withUp_iff.mp hr) hb hread hml hn)
  | trans hn _ _ ih₁ ih₂ => exact .trans hn ih₁ ih₂

private theorem fold_wf_withUp_of_hctx_eq {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ₁ Γ₂ : BC.LftCtx} {Ω : Env} {U' : Finset BC.LftConstraint}
    (hwf : Env.WellFormedAndLive D Δ Γ₁ Ω) (hty : TyVarCtx.WellFormed D Δ Γ₂)
    (hctx : Env.hctx Γ₂ (Ω.withUp U') = Env.hctx Γ₁ Ω) :
    Env.WellFormedAndLive D Δ Γ₂ (Ω.withUp U') where
  declsWf := hwf.declsWf
  tyVarsWf := hty
  bindingsWf := fun q hq => by rw [hctx]; exact hwf.bindingsWf q hq
  mlToMbH := fun hx => by
    obtain ⟨π_b, b₀, b, p₀, p, c, hb, hrel⟩ := hwf.mlToMbH (fold_envRead_withUp_iff.mp hx)
    refine ⟨π_b, b₀, b, p₀, p, c, ?_, by rw [hctx]; exact hrel⟩
    rcases hb with hb | ⟨τ_c, hb⟩
    · exact .inl (fold_envRead_withUp_iff.mpr hb)
    · exact .inr ⟨τ_c, fold_envRead_withUp_iff.mpr hb⟩
  mbToMlH := fun hx => by
    obtain ⟨π_l, vis, b₀, b, f, fs, hl, hrel⟩ := hwf.mbToMlH (fold_envRead_withUp_iff.mp hx)
    exact ⟨π_l, vis, b₀, b, f, fs, fold_envRead_withUp_iff.mpr hl, by rw [hctx]; exact hrel⟩
  cmlToCmbH := fun hx => by
    obtain ⟨π_b, b, p₀, p, c₀, c, v, hb, hty⟩ := hwf.cmlToCmbH (fold_envRead_withUp_iff.mp hx)
    exact ⟨π_b, b, p₀, p, c₀, c, v, fold_envRead_withUp_iff.mpr hb, by rw [hctx]; exact hty⟩
  cmbToCmlH := fun hx => by
    obtain ⟨π_l, vis, a, f, fs, hl, hty⟩ := hwf.cmbToCmlH (fold_envRead_withUp_iff.mp hx)
    exact ⟨π_l, vis, a, f, fs, fold_envRead_withUp_iff.mpr hl, by rw [hctx]; exact hty⟩
  rlToRbH := fun hx => by
    obtain ⟨π_b, res', a', b', p', f₀', f', fs', hb, hp, hf⟩ :=
      hwf.rlToRbH (fold_envRead_withUp_iff.mp hx)
    exact ⟨π_b, res', a', b', p', f₀', f', fs', fold_envRead_withUp_iff.mpr hb,
      by rw [hctx]; exact hp, by rw [hctx]; exact hf⟩
  rbToRlH := fun hx => by
    obtain ⟨π_l, res', vis, a', b', p', f', fs', c, hl, hp, hf⟩ :=
      hwf.rbToRlH (fold_envRead_withUp_iff.mp hx)
    exact ⟨π_l, res', vis, a', b', p', f', fs', c, fold_envRead_withUp_iff.mpr hl,
      by rw [hctx]; exact hp, by rw [hctx]; exact hf⟩
  crlToCrbH := fun hx => by
    obtain ⟨π_b, b', f₀', f', p, fs', hb, hty, hf⟩ := hwf.crlToCrbH (fold_envRead_withUp_iff.mp hx)
    exact ⟨π_b, b', f₀', f', p, fs', fold_envRead_withUp_iff.mpr hb,
      by rw [hctx]; exact hty, by rw [hctx]; exact hf⟩
  crbToCrlH := fun hx => by
    obtain ⟨π_l, vis, b', f', fs', c, hl, hty, hf⟩ := hwf.crbToCrlH (fold_envRead_withUp_iff.mp hx)
    exact ⟨π_l, vis, b', f', fs', c, fold_envRead_withUp_iff.mpr hl,
      by rw [hctx]; exact hty, by rw [hctx]; exact hf⟩
  loanUnique := fun hx hx' hi hi' =>
    hwf.loanUnique (fold_envRead_withUp_iff.mp hx) (fold_envRead_withUp_iff.mp hx') hi hi'
  borrowUnique := fun hx hx' hi hi' =>
    hwf.borrowUnique (fold_envRead_withUp_iff.mp hx) (fold_envRead_withUp_iff.mp hx') hi hi'
  sbToSlH := fun hx => by
    obtain ⟨π_l, vis, β, v_l, hl, hle, hsub⟩ := hwf.sbToSlH (fold_envRead_withUp_iff.mp hx)
    exact ⟨π_l, vis, β, v_l, fold_envRead_withUp_iff.mpr hl,
      by rw [hctx]; exact hle, by rw [hctx]; exact hsub⟩
  symbolicAgreement := fun hx hx' =>
    hwf.symbolicAgreement (fold_envRead_withUp_iff.mp hx) (fold_envRead_withUp_iff.mp hx')
  symbolicConditionalAgreement := fun hx hx' =>
    hwf.symbolicConditionalAgreement (fold_envRead_withUp_iff.mp hx) (fold_envRead_withUp_iff.mp hx')
  conditionalAgreement := fun hx hx' =>
    hwf.conditionalAgreement (fold_envRead_withUp_iff.mp hx) (fold_envRead_withUp_iff.mp hx')
  allLive := fun q hq => by rw [hctx]; exact hwf.allLive q hq

/-- **LLBCα Reorg-Fold hiding `γ⃗`, from `Γ₀ = hideBase Γ γ⃗`, keeps `sim_inv`** in BC's
    `kill(Γ, γ⃗)`, given the facts that the hide needs about the rest of the environment: the
    BC views of the current frame are valid after the hide (BC's premise), no initial lifetime
    that BC sees in the current frame is hidden (`hidden_pinned` for `γ⃗`, after the pins), and
    `frozen_kill_steps` of the new environment. The kit of the target: `dead_forms_outer` from the
    source's along the fold (`Env.form_fold_transfer`; R27.26 §1.2), `pinned_dead_forms` from the
    target's `frozen_kill_steps` (`Env.PinnedDeadForms.of_fksV1`). -/
theorem fold_hide_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {π : Path} {T : String} {n : Nat} {τs τs' : List BC.Ty}
    {αs' : List (Option Lifetime)} {υs : List Value} {γs : List Lifetime}
    (hh : HideCtx Γ γs)
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hp : Place (hideBase Γ γs) Ω p .mut (.adt T n true none τs υs [] none false) π)
    (hm : Ω.MutablePath π (.adt T n true none τs υs [] none false))
    (hu : Ω.UnfoldedPath π) (hn : PathElem.bot ∉ π.projs)
    (hfold : FoldValue D Δ (hideBase Γ γs) none γs (.adt T n true none τs υs [] none false)
      (.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs none false))
    (hw : EnvWrite Ω π (.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs none false) Ω')
    (hυv : ∀ k (hk : k < υs.length), υs[k].toBC.ValidLifetimes Γ)
    (hτ'v : (BC.Ty.adt T (αs'.map BC.LftVar.ofOpt) τs').ValidLifetimes
      (Γ.kill γs.toFinset))
    (hτs' : ∀ τ ∈ τs', BC.Ty.WellFormed D Δ.toBC τ)
    (hviews : ∀ x w, (BC.Binder.named x, w) ∈ Ω'.curFrame.bindings →
      ∀ a ∈ w.toBC.lifetimes, a ∉ γs)
    (hdvp : Env.DeadVisiblePinned γs Ω)
    (hfks : (∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden ∨ a ∈ γs) → Ω.VisiblePath π →
      (∀ b v, (b, v) ∈ Ω'.bindings → v.ConsHidesNothing) →
      Env.FrozenKillStepsV1 D Δ (Γ.kill γs.toFinset)
        (Ω'.withUp (Ω.upConstraints ∪ HideCtx.upOut Γ γs)))
    (A : Lifetime → Prop) (hpA : Env.DeadVisiblePinnedP A Ω)
    (hAc : ∀ a γ, γ ∈ γs → Relation.TransGen
      (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) γ a → A a)
    (hpass : (∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden ∨ a ∈ γs) →
      Env.FoldPinnedOutside (Γ.kill γs.toFinset) Ω' π)
    (hfvh : (∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden ∨ a ∈ γs) → Ω.VisiblePath π →
      (∀ b v, (b, v) ∈ Ω'.bindings → v.ConsHidesNothing) →
      ∀ (π_b : Path) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
        EnvRead Ω' π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) → ¬ Ω'.OutsideCurFrame π_b →
        ¬ Ω'.VisiblePath π_b → a ≠ α₀ →
        ((α₀ ∈ Ω.hidden ∧ α₀ ∈ Env.prot (hideBase Γ γs) Ω ∧
            α₀ ∉ Env.prot (Γ.kill γs.toFinset) Ω' ∧ ¬ Ω'.InsideFoldedHidingChain π_b α₀) ∨
         (a ∈ Ω.hidden ∧ a ∈ Env.prot (hideBase Γ γs) Ω ∧
            a ∉ Env.prot (Γ.kill γs.toFinset) Ω' ∧ ¬ Ω'.InsideFoldedHidingChain π_b a) ∨
         (a ∈ γs ∧ ¬ Ω'.InsideFoldedHidingChain π_b a)) →
        HasType D Δ
          ((Env.hctx (Γ.kill γs.toFinset)
            (Ω'.withUp (Ω.upConstraints ∪ HideCtx.upOut Γ γs))).killOpt (some a)) ∅ w τ_p)
    (hupγ : ∀ c ∈ Ω.upConstraints, c.longer ∉ γs.toFinset)
    (hU_vis : ∀ c ∈ HideCtx.upOut Γ γs, ∀ β, BC.LftLe (hideBase Γ γs) (some c.longer) (some β) →
      ∀ x v, (BC.Binder.named x, v) ∈ Ω.bindings → β ∉ v.toBC.lifetimes)
    (hτ'up : ∀ c ∈ Ω.upConstraints ∪ HideCtx.upOut Γ γs, ∀ β,
      BC.LftLe (Γ.kill γs.toFinset) (some c.longer) (some β) →
      β ∉ (BC.Ty.adt T (αs'.map BC.LftVar.ofOpt) τs').lifetimes)
    (hpin2V : Env.CurHiddenPinned2V (Γ.kill γs.toFinset) Ω') :
    Reorg D Δ (hideBase Γ γs) Ω (Γ.kill γs.toFinset)
        (Ω'.withUp (Ω.upConstraints ∪ HideCtx.upOut Γ γs)) ∧
      Env.SimInvariant D Δ (Γ.kill γs.toFinset) []
        (Ω'.withUp (Ω.upConstraints ∪ HideCtx.upOut Γ γs)) := by
  have hD : D.WellFormed := hinv.core.wellFormedAndLive.declsWf
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hinv.hiddenWf
  have hcc : Ω.ClosedCycles := hinv.closedCycles
  have hpos := hp.findVarPos_of_closed hcc
  have hr : EnvRead Ω π (.adt T n true none τs υs [] none false) := by
    cases hp with
    | base hf hl hi => exact placeEval_mut_envRead (.base hl (.base rfl rfl)) hi rfl
  obtain ⟨root, hl, hrd⟩ : ∃ root, Ω.lookup π.pos = some root ∧
      Read root π.projs (.adt T n true none τs υs [] none false) := by
    cases hr with
    | base hl hrd => exact ⟨_, hl, hrd⟩
  have hmr := hm root hl
  have hur := hu root hl
  obtain ⟨⟨b, root₀⟩, hget, he⟩ := Option.map_eq_some_iff.mp hl
  change root₀ = root at he
  subst he
  have hb : b = .named p.var := Env.binder_of_findVarPos hpos hget
  subst hb
  have hc : ∀ e, (Value.adt T n true none τs υs [] none false).childAt e =
      (Value.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs
          none false).childAt e := by
    intro e
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse => rfl
  -- the facts of Fold-Value
  obtain ⟨T_d, hT, hn', hlenα, hlenτ, hcomp, hγ, hnd, hτf, hlenυ, hty⟩ :
      ∃ T_d, D.HasTypeDecl T T_d ∧ n < T_d.constructors.length ∧
        αs'.length = T_d.lifetimes.length ∧ τs.length = τs'.length ∧
        (∀ j (hj : j < τs.length) (hj' : j < τs'.length), BC.Compat D τs[j] τs'[j]) ∧
        γs.length = (T_d.ctorExists n).length ∧ γs.Nodup ∧
        T_d.fieldTypesExists n αs' τs' (γs.map some) = T_d.fieldTypesExists n αs' τs' (γs.map some) ∧
        υs.length = (T_d.ctor n).fields.length ∧
        (∀ k (hk : k < υs.length) (hk' : k < (T_d.fieldTypesExists n αs' τs' (γs.map some)).length),
          HasType D Δ (hideBase Γ γs) ∅ υs[k] (T_d.fieldTypesExists n αs' τs' (γs.map some))[k]) := by
    cases hfold with
    | value hv₀ hv₁ hT hn' hlenα hlenτ hcomp hγ hnd hτf hlenυ hty _ =>
        cases hv₀
        cases hv₁
        subst hτf
        exact ⟨_, hT, hn', hlenα, hlenτ, fun j hj _ => hcomp j hj, hγ, hnd, rfl, hlenυ,
          fun k hk hk' => hty k hk hk'⟩
  -- the contexts
  have h₀ := hh.base_hide
  have hγlive : ∀ a ∈ γs, a ∈ (hideBase Γ γs).live :=
    fun a ha => h₀.live (List.mem_toFinset.mpr ha)
  have hhidΓ₀ : ∀ a ∈ Ω.hidden, a ∉ (hideBase Γ γs).live := by
    intro a ha hl'
    have : a ∈ Ω.hidden.toFinset ∩ (hideBase Γ γs).lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha,
        BC.LftCtx.live_sub_lifetimes _ a hl'⟩
    rw [hhw.2.1] at this
    simp at this
  have hγnh : ∀ a ∈ γs, a ∉ Ω.hidden := fun a ha hh' => hhidΓ₀ a hh' (hγlive a ha)
  have hKΓ₀ : ∀ a, a ∈ (Γ.kill γs.toFinset).live → a ∈ (hideBase Γ γs).live :=
    fun a ha => hh.base_live.mpr (hh.mem_kill_live.mp ha).1
  -- the written environment
  obtain ⟨root', hwr, hΩ'⟩ : ∃ root', Write root₀ π.projs
      (.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs none false) root' ∧ Ω' = Ω.update π.pos root' := by
    cases hw with
    | base hl' hwr hΩ' =>
        rw [hl] at hl'
        cases hl'
        exact ⟨_, hwr, hΩ'⟩
  subst hΩ'
  have hbind : (Ω.update π.pos root').bindings =
      Ω.bindings.set π.pos (.named p.var, root') := Env.bindings_update Ω π.pos root' hget
  have hperm : (Ω.update π.pos root').hidden.Perm (Ω.hidden ++ γs) := by
    obtain ⟨r, hrr, hp'⟩ := hwr.hidden_perm
    have hre := hrr.det hrd
    subst hre
    have hroot : root'.hidden.Perm (root₀.hidden ++ γs) := by
      simp only [Value.hidden, List.nil_append] at hp'
      have h' : (root'.hidden ++ Values.hidden υs).Perm ((root₀.hidden ++ γs) ++ Values.hidden υs) := by
        simpa only [List.append_assoc] using hp'
      exact List.perm_append_right_iff _ |>.mp h'
    rw [Env.hidden, Env.hidden, hbind]
    exact flatMap_set_perm_append (fun q : BC.Binder × Value => q.2.hidden) γs hget hroot
  have hmemH : ∀ a, a ∈ (Ω.update π.pos root').hidden ↔ a ∈ Ω.hidden ∨ a ∈ γs := by
    intro a
    rw [hperm.mem_iff, List.mem_append]
  have hext₀ : (hideBase Γ γs).extend (Ω.update π.pos root').hidden [] =
      (hideBase Γ γs).extend Ω.hidden [] :=
    extend_nil_eq_of_live fun a => by
      rw [hmemH]
      constructor
      · rintro (ha | ha)
        · exact .inl ha
        · exact .inr ⟨hγlive a ha, .inr ha⟩
      · rintro (ha | ⟨-, ha⟩)
        · exact .inl ha
        · exact ha
  let Ω_f := (Ω.update π.pos root').withUp (Ω.upConstraints ∪ HideCtx.upOut Γ γs)
  have hreorg : Reorg D Δ (hideBase Γ γs) Ω (Γ.kill γs.toFinset) Ω_f :=
    .single (.fold hp hfold h₀.live h₀.notFrozen h₀.noIn hupγ hw hh.upOut_base.symm rfl
      hh.base_kill.symm)
  have hΓh : ∀ a, BC.LftLive (hideBase Γ γs) a →
      BC.LftLive ((hideBase Γ γs).extend Ω.hidden []) a :=
    fun a ha => (BC.LftCtx.extend_nil_live _ _ a).mpr (.inl ha)
  have hτ'v' := BC.Ty.ValidLifetimes_adt.mp hτ'v
  have hαs : ∀ α ∈ αs', BC.LftValid (hideBase Γ γs) α := by
    intro α hα
    have h := BC.LftValidV_ofOpt.mp (hτ'v'.1 _ (List.mem_map_of_mem hα))
    cases α with
    | none => exact Or.inl rfl
    | some a => exact BC.LftValid_some.mpr (hKΓ₀ a (BC.LftValid_some.mp h))
  have hτsv : ∀ τ ∈ τs', τ.ValidLifetimes (hideBase Γ γs) :=
    fun τ hτ => BC.Ty.ValidLifetimes.monoLive hKΓ₀ (hτ'v'.2 τ hτ)
  have hτf_valid : ∀ τ ∈ T_d.fieldTypesExists n αs' τs' (γs.map some),
      τ.ValidLifetimes (hideBase Γ γs) := fun τ hτ =>
    BC.TypeDecl.fieldTypesExists_allLive hαs hτsv n
      (fun γ hγ => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hγ
        exact BC.LftValid_some.mpr (hγlive a ha)) hτ
  have hold := (hwf.bindingsWf (_, root₀) (List.mem_of_getElem? hget)).mutRead hmr
  have hvs : Values.WellFormed D Δ (Env.hctx (hideBase Γ γs) Ω) ∅ υs := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hvs, _⟩ := hold
    exact hvs
  have hty' : ∀ k (hk : k < υs.length)
      (hk' : k < (T_d.fieldTypesExists n αs' τs' (γs.map some)).length),
      HasType D Δ ((hideBase Γ γs).extend Ω.hidden []) ∅ υs[k]
        (T_d.fieldTypesExists n αs' τs' (γs.map some))[k] := by
    intro k hk hk'
    have hwk := Values.WellFormed.getElem hvs k hk
    refine BC.Subtype.extend_nil_of_not_mem hD (fun x hx hxl => ?_) (fun x hx hxl => ?_)
      hwk.toBC hwk.toBC_closed
      (BC.TypeDecl.fieldTypesExists_closed hD hT
        (fun τ hτ => BC.Ty.WellFormed.closed τ (hτs' τ hτ)) _ (List.getElem_mem hk'))
      (hty k hk hk')
    · exact hhidΓ₀ x hx (hh.base_live.mpr (BC.Ty.lifetimes_allLive (hυv k hk) x hxl))
    · exact hhidΓ₀ x hx (BC.Ty.lifetimes_allLive (hτf_valid _ (List.getElem_mem hk')) x hxl)
  have hnew := Value.WellFormed.foldNode hD hold hT hlenα hlenτ hγ hnd hτs'
    fun k hk hk' => (hty' k hk hk').mono (Env.extend_le_hctx _ _)
  have hshape : (Value.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs
      none false).toBC.shape =
      (Value.adt T n true none τs υs [] none false).toBC.shape := by
    simp only [Value.toBC, BC.Ty.shape]
    congr 1
    refine List.ext_getElem (by simp [hlenτ]) fun j h₁ h₂ => ?_
    simp only [List.getElem_map]
    exact ((hcomp j (by simpa using h₂) (by simpa using h₁)).toShape).symm
  have hval : (Value.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs
      none false).AllValidLifetimes
      ((hideBase Γ γs).extend Ω.hidden []) := by
    have hov := hwf.allLive_of_envRead hr
    have hα' : ∀ α ∈ αs', BC.LftValid ((hideBase Γ γs).extend Ω.hidden []) α := by
      intro α hα
      have h := hαs α hα
      cases α with
      | none => exact Or.inl rfl
      | some a => exact BC.LftValid_some.mpr (hΓh a (BC.LftValid_some.mp h))
    refine ⟨hα', fun τ hτ => BC.Ty.ValidLifetimes.monoLive hΓh (hτsv τ hτ),
      BC.Ty.ValidLifetimes_adt.mpr ⟨fun x hx => ?_,
        fun τ hτ => BC.Ty.ValidLifetimes.monoLive hΓh (hτsv τ hτ)⟩, hov.1, hov.2⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact BC.LftValidV_ofOpt.mpr (hα' b hb)
  have hanch : ∀ q ∈ Ω.anchors, q ∈ (Ω.update π.pos root').anchors :=
    hw.anchors_sub hr (List.Subperm.refl _)
  have hanch' : ∀ q ∈ (Ω.update π.pos root').anchors, q ∈ Ω.anchors := fun q hq =>
    (hw.anchors_perm_of_anchorList_eq hr (by simp [Value.anchorList, Value.folds, foldAnchors])).subset hq
  have hlive₀ : ∀ a, a ∈ (hideBase Γ γs).live ∨ a ∈ (Ω.update π.pos root').hidden ↔
      a ∈ (hideBase Γ γs).live ∨ a ∈ Ω.hidden := fun a => by
    rw [← BC.LftCtx.extend_nil_live, ← BC.LftCtx.extend_nil_live, hext₀]
  have hliveK : ∀ a, a ∈ (Γ.kill γs.toFinset).live ∨ a ∈ (Ω.update π.pos root').hidden ↔
      a ∈ (hideBase Γ γs).live ∨ a ∈ Ω.hidden := fun a => by
    have h := congrArg (fun S => a ∈ S) (hh.kill_extend_live hmemH)
    simp only [BC.LftCtx.extend_nil_live] at h
    exact iff_of_eq h
  have hfrK : (hideBase Γ γs).frozen ⊆ (Γ.kill γs.toFinset).frozen := by
    rw [hh.kill_frozen, hh.base_frozen]
  have hup₀ : Env.UpWf (hideBase Γ γs) Ω := by simpa only [Env.consAnonList_nil] using hinv.upWf
  have hctx_f : Env.hctx (Γ.kill γs.toFinset) Ω_f = Env.hctx (hideBase Γ γs) Ω :=
    Env.hctx_fold_eq hh (fun a ha hl => hhidΓ₀ a ha (hh.base_live.mpr hl))
      (fun c hc => List.mem_toFinset.mp (hup₀.1 c hc).1) hmemH
      (fun q => ⟨hanch' q, hanch q⟩) rfl (fun c hc hm => hupγ c hc (List.mem_toFinset.mpr hm))
  have hWK : BC.Ctx.Le (Env.hctx (hideBase Γ γs) Ω) (Env.hctx (Γ.kill γs.toFinset) Ω_f) :=
    hctx_f ▸ BC.Ctx.Le.refl _
  have hctx_w : Env.hctx (hideBase Γ γs) (Ω.update π.pos root') = Env.hctx (hideBase Γ γs) Ω := by
    have hstep : ∀ a b, Env.AnchorStep (Ω.update π.pos root') a b ↔ Env.AnchorStep Ω a b :=
      fun a b => by
        constructor
        · rintro ⟨ha, _⟩
          exact ⟨hanch' _ ha, Env.mem_hidden_of_mem_anchors (hanch' _ ha)⟩
        · rintro ⟨ha, hb⟩
          exact ⟨hanch _ ha, (hmemH _).mpr (.inl hb)⟩
    apply BC.LftCtx.ext
    · ext x; rw [Env.hctx_live_mem_iff, Env.hctx_live_mem_iff]; exact hlive₀ x
    · ext x
      simp only [Env.hctx_frozen, Finset.mem_union, Env.frz, Env.reach, Finset.mem_filter,
        List.mem_toFinset]
      constructor
      · rintro (hf | ⟨_, ζ, hζ, ht⟩)
        · exact .inl hf
        · have ht' := Relation.TransGen.mono (fun a b h => (hstep a b).mp h) ζ x ht
          have hxΩ : x ∈ Ω.hidden := by
            cases ht' with
            | single hs => exact hs.2
            | tail _ hs => exact hs.2
          exact .inr ⟨hxΩ, ζ, hζ, ht'⟩
      · rintro (hf | ⟨hxΩ, ζ, hζ, ht⟩)
        · exact .inl hf
        · exact .inr ⟨(hmemH x).mpr (.inl hxΩ), ζ, hζ,
            Relation.TransGen.mono (fun a b h => (hstep a b).mpr h) ζ x ht⟩
    · ext c
      rw [Env.mem_hctx_constraints, Env.mem_hctx_constraints]
      constructor
      · rintro (hc | ⟨hpa, hs⟩ | ⟨hcu, _, hlg, hnh⟩)
        · exact .inl hc
        · exact .inr (.inl ⟨hanch' _ hpa, (hlive₀ c.shorter).mp hs⟩)
        · rw [Env.upConstraints_update] at hcu
          exact .inr (.inr ⟨hcu, List.mem_toFinset.mp (hup₀.1 c hcu).1, hlg,
            fun hm => hnh ((hmemH _).mpr (.inl hm))⟩)
      · rintro (hc | ⟨hpa, hs⟩ | ⟨hcu, hsh, hlg, hnh⟩)
        · exact .inl hc
        · exact .inr (.inl ⟨hanch _ hpa, (hlive₀ c.shorter).mpr hs⟩)
        · exact .inr (.inr ⟨by rw [Env.upConstraints_update]; exact hcu,
            (hmemH _).mpr (.inl hsh), hlg,
            fun hm => ((hmemH _).mp hm).elim hnh (fun hγ' => hupγ c hcu (List.mem_toFinset.mpr hγ'))⟩)
  have hwf₀ := hwf.writeAdt hl hmr hur hn hw hc ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    ⟨_, _, _, _, _, _, _, _, _, rfl⟩ (hctx_w ▸ BC.Ctx.Le.refl _) hlive₀ subset_rfl
    hanch hwf.tyVarsWf hnew hshape hval
  have hwf' : Env.WellFormedAndLive D Δ (Γ.kill γs.toFinset) Ω_f :=
    fold_wf_withUp_of_hctx_eq hwf₀ (hh.tyVarCtx_kill hwf.tyVarsWf) (hctx_f.trans hctx_w.symm)
  have hmemb {b : BC.Binder} {w : Value} (h : (b, w) ∈ (Ω.update π.pos root').bindings) :
      (b, w) ∈ Ω.bindings ∨ (b = .named p.var ∧ w = root') := by
    rw [hbind] at h
    rcases List.mem_or_eq_of_mem_set h with h | h
    · exact .inl h
    · simp only [Prod.mk.injEq] at h
      exact .inr h
  have hlt : π.pos < Ω.curFrame.bindings.length := Env.lt_curFrame_length_of_findVarPos hpos
  have hframe {x : String} {w : Value}
      (h : (BC.Binder.named x, w) ∈ (Ω.update π.pos root').bindings) :
      (BC.Binder.named x, w) ∈ (Ω.update π.pos root').curFrame.bindings ∨
        (BC.Binder.named x, w) ∈ Ω.outFrames.bindings := by
    rw [Env.bindings_eq_curFrame_append, List.mem_append] at h
    rcases h with h | h
    · exact .inl h
    · right
      rw [← Env.outFrames_bindings_update_of_lt Ω π.pos root' hlt, Env.outFrames_bindings]
      exact h
  have hfrz₀ : Env.OuterFramesFrozen (Env.hctx (hideBase Γ γs) Ω) Ω :=
    hinv.core.outerFrozen.stored
  have hγfrz : ∀ a ∈ γs, a ∉ (Env.hctx (hideBase Γ γs) Ω).frozen := by
    intro a ha hf
    rcases Finset.mem_union.mp hf with hf | hf
    · have : a ∈ γs.toFinset ∩ (hideBase Γ γs).frozen :=
        Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, hf⟩
      rw [h₀.notFrozen] at this
      simp at this
    · exact hγnh a ha (List.mem_toFinset.mp (Env.frz_subset_hidden _ Ω hf))
  have hdrop : Env.AnonDroppable D Δ
      (Env.hctx (Γ.kill γs.toFinset) Ω_f) Ω_f := by
    intro b w hw' hb
    rcases hmemb hw' with hw' | ⟨rfl, _⟩
    · exact (hinv.core.anonDroppable hw' hb).mono hWK fun η _ h => by
        rw [Env.hctx_live_mem_iff] at h ⊢; exact (hliveK η).mpr h
    · cases hb
  have hout : Env.OuterFrozen (Γ.kill γs.toFinset) Ω_f :=
    (Env.OuterFramesFrozen.write_place hfrz₀ hp hcc hw).toOuterFrozen
      (Env.hctx_frozen_mono_of_sub (fun a ha => by rw [hh.kill_frozen, ← hh.base_frozen]; exact ha)
        (fun a ha => (hmemH a).mpr (.inl ha)) (hw.anchors_sub hr (List.Subperm.refl _)))
  have houtA : Env.OuterAnchStoredP_m155I (Γ.kill γs.toFinset) Ω_f :=
    (Env.OuterAnchAtP_m160A.write_place
      (hinv.core.outerAnch.stored : Env.OuterAnchAtP_m160A (Env.hctx (hideBase Γ γs) Ω).frozen Ω)
      hp hcc hw).toStored
      (Env.hctx_frozen_mono_of_sub (fun a ha => by rw [hh.kill_frozen, ← hh.base_frozen]; exact ha)
        (fun a ha => (hmemH a).mpr (.inl ha)) (hw.anchors_sub hr (List.Subperm.refl _)))
  have hcc' : Ω_f.ClosedCycles := by
    apply Env.ClosedCycles.of_roots
    intro i v hlv
    by_cases hi : i = π.pos
    · subst hi
      rw [show Ω_f.lookup π.pos = (Ω.update π.pos root').lookup π.pos from rfl,
        Env.lookup_update_self hl] at hlv
      cases hlv
      exact (hcc.root hl).write_sameShape hrd hwr rfl hc
    · rw [show Ω_f.lookup i = (Ω.update π.pos root').lookup i from rfl,
        Env.lookup_update_ne (Ne.symm hi)] at hlv
      exact hcc.root hlv
  have hbd : Ω_f.BorrowDepAcyclic := by
    have hbound : Ω.BorrowBound (fun a b => BorrowDep Ω a b 0) := Env.borrowBound_self Ω
    have hnewb : (Value.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs
        none false).BorrowBound
        (fun a b => BorrowDep Ω a b 0) := by
      simpa only [Value.BorrowBound] using Env.BorrowBound.read hbound hr
    have hzero : ∀ ℓ', (Value.adt T n true none τs υs [] none false).ZeroBound
        (fun a b => BorrowDep Ω a b 0) ℓ' →
        (Value.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs
            none false).ZeroBound
          (fun a b => BorrowDep Ω a b 0) ℓ' := by
      intro ℓ' hz
      simpa only [Value.ZeroBound, Value.zeroLoans] using hz
    intro ℓ' k hd
    exact Env.BorrowBound.acyclic_of_origin (Env.BorrowBound.write hbound hw hr hzero hnewb)
      hinv.borrowDepAcyclic (fold_borrowDep_withUp_iff hd)
  -- the lifetimes BC sees in the named bindings avoid the hidden lifetimes
  have hnv_lft : ∀ a ∈ (Value.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs
      none false).toBC.lifetimes,
      a ∈ (Γ.kill γs.toFinset).live := by
    intro a ha
    simp only [Value.toBC] at ha
    rw [bind_pure_ofOpt] at ha
    exact BC.Ty.lifetimes_allLive hτ'v a ha
  have hviewsH : ∀ x w, (BC.Binder.named x, w) ∈ (Ω.update π.pos root').bindings →
      ∀ a ∈ w.toBC.lifetimes, a ∉ Ω.hidden ∧ a ∉ γs := by
    intro x w hm' a ha
    refine ⟨fun hah => ?_, fun haγ => ?_⟩
    · rcases hmemb hm' with hm' | ⟨_, rfl⟩
      · exact hhw.not_mem_named hm' a ha hah
      · rcases Finset.mem_union.mp (hwr.toBC_lifetimes_subset ha) with ha | ha
        · exact hhw.not_mem_named (List.mem_of_getElem? hget) a ha hah
        · exact hhidΓ₀ a hah (hKΓ₀ a (hnv_lft a ha))
    · rcases hframe hm' with hm' | hm'
      · exact hviews x w hm' a ha haγ
      · exact hγfrz a haγ (hfrz₀ x w hm' (Finset.mem_union_left _ ha))
  have hup' : Env.UpWf (Γ.kill γs.toFinset) Ω_f := by
    have hfold_up := Env.UpWf.fold (Ω_w := Ω.update π.pos root') hup₀ hhidΓ₀ h₀.live h₀.noIn hupγ
      (fun x hx => (hmemH x).mpr (.inl hx)) (fun x hx => (hmemH x).mpr (.inr hx))
      (fun q => ⟨hanch' q, hanch q⟩) ?_
    · rw [hh.base_kill] at hfold_up
      have hU_eq : (hideBase Γ γs).constraints.filter
          (fun c => c.shorter ∈ γs.toFinset ∧ c.longer ≠ c.shorter) = HideCtx.upOut Γ γs :=
        hh.upOut_base
      rwa [hU_eq] at hfold_up
    · intro c hc β hle x v hm' hβ
      have hU_eq : (hideBase Γ γs).constraints.filter
          (fun c => c.shorter ∈ γs.toFinset ∧ c.longer ≠ c.shorter) = HideCtx.upOut Γ γs :=
        hh.upOut_base
      rw [hU_eq] at hc
      rw [hh.base_kill] at hle
      have hclK : c.longer ∈ ((hideBase Γ γs).kill γs.toFinset).live := by
        rw [hh.base_kill]
        rcases Finset.mem_union.mp hc with hΩ | hU
        · exact hh.mem_kill_live.mpr ⟨hh.base_live.mp (hup₀.1 c hΩ).2,
            fun hm => hupγ c hΩ (List.mem_toFinset.mpr hm)⟩
        · exact (hh.upOut_valid c hU).2
      have hle₀ : BC.LftLe (hideBase Γ γs) (some c.longer) (some β) :=
        BC.LftLe.killSet_live_inv (by rwa [hh.base_kill]) hclK
      rcases hmemb hm' with hm' | ⟨_, rfl⟩
      · rcases Finset.mem_union.mp hc with hΩ | hU
        · exact hup₀.2.1 c hΩ β hle₀ x v hm' hβ
        · exact hU_vis c hU β hle₀ x v hm' hβ
      · rcases Finset.mem_union.mp (hwr.toBC_lifetimes_subset hβ) with hβ | hβ
        · rcases Finset.mem_union.mp hc with hΩ | hU
          · exact hup₀.2.1 c hΩ β hle₀ p.var root₀ (List.mem_of_getElem? hget) hβ
          · exact hU_vis c hU β hle₀ p.var root₀ (List.mem_of_getElem? hget) hβ
        · simp only [Value.toBC] at hβ
          rw [bind_pure_ofOpt] at hβ
          exact hτ'up c hc β hle hβ
  have hinit : ∀ x w, (BC.Binder.named x, w) ∈ (Ω.update π.pos root').curFrame.bindings →
      ∀ a ∈ w.initLfts, a ∉ γs := by
    have hdvp' : Env.DeadVisiblePinned γs (Ω.update π.pos root') :=
      hdvp.write_opaque hw (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ he => by cases he)
    exact Env.initLfts_avoid hwf₀ hγlive h₀.noIn hhidΓ₀ hup₀ hmemH (hctx_w ▸ BC.Ctx.Le.refl _)
      (fun x w hm a ha =>
        (hviewsH x w (Env.mem_bindings_of_mem_curFrame hm) a ha).symm)
      (fun x w hm a ha c hc hle => by
        rw [hh.upOut_base] at hc
        exact hup'.2.1 c hc a
          (by rw [← hh.base_kill]; exact BC.LftLe.killSet_mono γs.toFinset hle) x w
          (Env.mem_bindings_of_mem_curFrame hm) ha)
      hdvp'
  have hhw' : Env.HiddenWf (Γ.kill γs.toFinset) Ω_f := by
    refine ⟨hperm.nodup_iff.mpr (List.nodup_append.mpr ⟨hhw.1, hnd, ?_⟩), ?_, ?_, ?_⟩
    · intro a ha b hb hab
      subst hab
      exact hγnh a hb ha
    · apply Finset.eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨haH, haK⟩ := Finset.mem_inter.mp ha
      have haK' := BC.LftCtx.lifetimes_sub_live _ a haK
      rcases (hmemH a).mp (List.mem_toFinset.mp haH) with hah | haγ
      · exact hhidΓ₀ a hah (hKΓ₀ a haK')
      · exact hh.not_live_kill haγ haK'
    · intro x w hm'
      apply Finset.eq_empty_of_forall_notMem
      intro a ha
      obtain ⟨haH, haL⟩ := Finset.mem_inter.mp ha
      obtain ⟨h₁, h₂⟩ := hviewsH x w hm' a haL
      rcases (hmemH a).mp (List.mem_toFinset.mp haH) with hah | haγ
      · exact h₁ hah
      · exact h₂ haγ
    · intro b w hm'
      rcases hmemb hm' with hm' | ⟨_, rfl⟩
      · exact hhw.2.2.2 b w hm'
      · have hroot := hhw.2.2.2 _ _ (List.mem_of_getElem? hget)
        have hov := hrd.anchorsHidden hn hroot
        exact hwr.anchorsHidden ⟨rfl, hov.2⟩ hroot
  have hlinks' : Env.PinnedLinks D Δ (Γ.kill γs.toFinset) Ω_f := by
    have hlinks₀ : Env.PinnedLinks D Δ (hideBase Γ γs) Ω := hinv.pinnedLinks
    unfold Env.PinnedLinks at hlinks₀ ⊢
    intro π_b ℓ' a₀ β_c p₀ p' t c hx
    have hx_w := fold_envRead_withUp_iff.mp hx
    have hx₀ : EnvRead Ω π_b (.pinnedMutBorrow ℓ' a₀ β_c p₀ p' t c) := by
      rcases EnvWrite.keep_read_back hl hmr hw hc hx_w with ⟨_, he⟩ | hx | ⟨e, S, y, _, _, _, hwy, hy⟩
      · cases he
      · exact hx
      · rw [hwy.mutableSpineHead_eq (by simp)] at hy
        simp [Value.mutableSpineHead] at hy
    obtain ⟨π_l, vis, a_l, f, fs, hml, hle, hty₀⟩ := hlinks₀ π_b ℓ' a₀ β_c p₀ p' t c hx₀
    refine ⟨π_l, vis, a_l, f, fs, fold_envRead_withUp_iff.mpr ?_, hle.mono hWK, hty₀.mono hWK⟩
    rcases EnvWrite.keep_read_fwd hl hmr hw hc hml with ⟨_, he⟩ | hml | ⟨e, S, y, _, _, _, _, hy⟩
    · cases he
    · exact hml
    · simp [Value.mutableSpineHead] at hy
  have horc : Env.OuterRevealedCovered D Δ (Γ.kill γs.toFinset) Ω_f :=
    Env.OuterRevealedCovered.of_outFrames (Ω := Ω) hinv.outerRevealedCovered
      (fun q hq => by
        change q ∈ (Ω.update π.pos root').outFrames.bindings at hq
        rwa [Env.outFrames_bindings_update_of_lt Ω π.pos root' hlt] at hq)
      (by rw [hh.kill_frozen, hh.base_frozen])
      (fun a ha => .inl ((hmemH a).mpr (.inl ha))) hWK
  -- the folded value keeps the fields, and its anchor is `∅`
  have hac' : Env.AnchorsContained (Γ.kill γs.toFinset) Ω_f := by
    have hac : Env.AnchorsContained (hideBase Γ γs) Ω := hinv.anchorsContained
    intro b w hm'
    exact (hw.anchorsContained hr (hr.anchorsContained hac) (fun _ h => h) hac b w hm').ctxLe hWK
  have hvf' : Env.VarPayloadsFrozen (Γ.kill γs.toFinset)
      (Env.consAnonList [] Ω_f) := by
    have hvf : Env.VarPayloadsFrozen (hideBase Γ γs) Ω := hinv.varFrozen
    refine (hvf.write hw hmr.var_not_mem fun w hw' => hvf.read hr w ?_).mono
      (by rw [hh.kill_frozen, hh.base_frozen])
    simpa [Call.varPayloads] using hw'
  /- `hidden_pinned` up to the pending pins in the target (`bc3-hcs-design-v17.md` §2.9: `hlostVis`
     over target-visible positions): Lemma P in `Γ^Ω'` (`Env.HiddenPinnedPending.of_wf`). A hidden
     initial lifetime of an outer binding is frozen in `Γ^Ω'`, so in `frz ⊆ prot`. -/
  have houterP : Env.OuterPinned (Γ.kill γs.toFinset) Ω_f := by
    intro x v hm a ha
    obtain ⟨hah, hai⟩ := Finset.mem_inter.mp ha
    rcases Finset.mem_union.mp (hout x v hm (Finset.mem_union_right _ hai)) with hf | hf
    · have h' : a ∈ Ω_f.hidden.toFinset ∩ (Γ.kill γs.toFinset).lifetimes :=
        Finset.mem_inter.mpr ⟨hah, by simp [BC.LftCtx.lifetimes, hf]⟩
      rw [hhw'.2.1] at h'
      simp at h'
    · exact Env.frz_subset_prot _ _ hf
  have hpend : Ω_f.HiddenPinnedPending (Γ.kill γs.toFinset) :=
    Env.HiddenPinnedPending.of_wf hwf' hhw' hup' houterP
  -- a target-visible node with a hidden initial lifetime that loses its protection is a dead
  -- mutable borrow of the current frame, visible in the source
  have hlostVis : ∀ (ρ : Path) (N : Value) (a : Lifetime),
      EnvRead (Ω.update π.pos root') ρ N → (Ω.update π.pos root').VisiblePath ρ →
      a ∈ N.ownInitLfts → a ∈ (Ω.update π.pos root').hidden →
      a ∉ Env.prot (Γ.kill γs.toFinset) (Ω.update π.pos root') →
      ∃ ℓ τ_p_0 τ_p v_c, EnvRead Ω ρ (.mutBorrow ℓ a none τ_p_0 τ_p v_c) ∧ Ω.VisiblePath ρ ∧
        ¬ Ω.OutsideCurFrame ρ := by
    intro ρ N a hrN hvis hN hah hnp
    obtain ⟨hcur, ℓ, τ0, τp, vc, rfl⟩ :=
      hpend ρ N (fold_envRead_withUp_iff.mpr hrN) hvis a hN hah hnp
    have hcur₀ : ¬ Ω.OutsideCurFrame ρ := by
      unfold Env.OutsideCurFrame at hcur ⊢
      change ¬ (Ω.update π.pos root').curFrame.bindings.length ≤ ρ.pos at hcur
      rwa [hw.curFrame_bindings_length] at hcur
    rcases EnvWrite.read_cases hw hrN with ⟨hd, hr₀⟩ | ⟨S, rfl, hS⟩ |
        ⟨S, hπ, hne, old, hold, hW⟩
    · have hqext : ∀ (e : PathElem) (S : PathElems), ρ ≠ π ++ (e :: S) := fun e S he =>
        hd.1 ⟨by rw [he]; rfl, by
          rw [he]
          exact List.prefix_append _ _⟩
      exact ⟨ℓ, τ0, τp, vc, hr₀, (hw.visiblePath_iff ρ hqext).mp hvis, hcur₀⟩
    · cases S with
      | nil => cases Read.det hS (.base rfl rfl)
      | cons e S' =>
          have h2 := ((hw.visiblePath_append (e :: S')).mp hvis).2
          obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp h2
          cases e <;> simp [Value.visibleChildAt] at hc
    · cases S with
      | nil => exact absurd rfl hne
      | cons e S' =>
          obtain ⟨w, rfl, -, -⟩ := Write.cons_inv_mutBorrow hW
          have hqext : ∀ (e' : PathElem) (T : PathElems), ρ ≠ π ++ (e' :: T) := by
            intro e' T he
            have h1 := congrArg (fun r : Path => r.projs.length) he
            have h2 := congrArg (fun r : Path => r.projs.length) hπ
            simp only [Path.append_projs, List.length_append, List.length_cons] at h1 h2
            omega
          exact ⟨ℓ, τ0, τp, w, hold, (hw.visiblePath_iff ρ hqext).mp hvis, hcur₀⟩
  have hconv : ∀ y z, Relation.TransGen (Env.ChainStep (Ω.update π.pos root')) y z →
      Relation.TransGen (fun x y => (x, y) ∈ Ω.anchors ∧ (x ∈ Ω.hidden ∨ x ∈ γs)) y z := by
    intro y z h
    induction h with
    | single hxy => exact .single ⟨hanch' _ hxy.1, (hmemH _).mp hxy.2⟩
    | tail _ hxy ih => exact ih.tail ⟨hanch' _ hxy.1, (hmemH _).mp hxy.2⟩
  have hpinK : (Ω.update π.pos root').HiddenPinned (Γ.kill γs.toFinset) := by
    have hpin₀ : Ω.HiddenPinned (hideBase Γ γs) := hinv.hiddenPinned
    intro x w hm' a ha
    obtain ⟨haH, haI⟩ := Finset.mem_inter.mp ha
    rcases (hmemH a).mp (List.mem_toFinset.mp haH) with hah | haγ
    · have hold' : ∃ w₀, (BC.Binder.named x, w₀) ∈ Ω.bindings ∧ a ∈ w₀.initLfts := by
        rcases hmemb hm' with hm' | ⟨hx, rfl⟩
        · exact ⟨w, hm', haI⟩
        · injection hx with hx
          subst hx
          refine ⟨root₀, List.mem_of_getElem? hget, ?_⟩
          have h := hwr.initLfts_subset_new haI
          simpa [Value.initLfts] using h
      obtain ⟨w₀, hm₀, haI₀⟩ := hold'
      have hprot := hpin₀ x w₀ hm₀ (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, haI₀⟩)
      by_contra hnp
      rcases fold_prot_or_chain hh hr hw hmemH
          (by simp [Value.anchorList, Value.folds, foldAnchors]) hprot with
        hp' | ⟨γ, hγs, hγc⟩
      · exact hnp hp'
      · have hAa : A a := hAc a γ hγs (hconv _ _ (Env.mem_chain.mp hγc))
        obtain ⟨P, N, hread, hva, hN⟩ := Value.mem_initLfts_visible w haI
        obtain ⟨i, hgeti⟩ := List.mem_iff_getElem?.mp hm'
        have hrN : EnvRead (Ω.update π.pos root') ⟨i, P⟩ N :=
          .base (by simp [Env.lookup, hgeti]) hread
        have hvis : (Ω.update π.pos root').VisiblePath ⟨i, P⟩ := ⟨x, w, hgeti, hva⟩
        obtain ⟨ℓ, τ0, τp, vc, hrN₀, hvis₀, hcurN⟩ := hlostVis _ N a hrN hvis hN ((hmemH a).mpr (.inl hah)) hnp
        exact hpA _ ℓ a τ0 τp vc hrN₀ hvis₀ hcurN hAa
    · rcases hframe hm' with hm' | hm'
      · exact (hinit x w hm' a haI haγ).elim
      · exact (hγfrz a haγ (hfrz₀ x w hm' (Finset.mem_union_right _ haI))).elim
  -- L7.2 of the target: a hidden, unprotected initial lifetime at a pinnable position is at a
  -- visible position (a dead borrow, pinned by the pass: `hlostVis`), or inside the new folded
  -- value (`hpass`), where the fold would hide a lifetime of its anchor chain (`fold_prot_or_chain`)
  have hp2' : Env.HiddenPinned2 (Γ.kill γs.toFinset) (Ω.update π.pos root') := by
    have hp2₀ : Env.HiddenPinned2 (hideBase Γ γs) Ω := hinv.hiddenPinned2.real
    have hlost : ∀ a, a ∈ Env.prot (hideBase Γ γs) Ω →
        a ∉ Env.prot (Γ.kill γs.toFinset) (Ω.update π.pos root') →
        ∃ γ ∈ γs, γ ∈ Env.chain (Ω.update π.pos root') a := fun a hp hnp =>
      (fold_prot_or_chain hh hr hw hmemH (by simp [Value.anchorList, Value.folds, foldAnchors])
        hp).resolve_left hnp
    intro π_b ℓ α₀ α τ0 τp w hrb hpin hα₀
    by_contra hnp
    by_cases hvis : (Ω.update π.pos root').VisiblePath π_b
    · obtain ⟨ℓ', τ0', τp', vc, hrN₀, hvis₀, hcurN⟩ :=
        hlostVis π_b _ α₀ hrb hvis (by simp [Value.ownInitLfts]) hα₀ hnp
      rcases (hmemH α₀).mp hα₀ with hah | hγ
      · obtain ⟨x, u, hu, hvu⟩ := hvis₀
        have hcl : u.UnfoldedClean :=
          UnfoldedClean.of_wellFormed hD (hwf.bindingsWf _ (List.mem_of_getElem? hu))
        have hp := hp2₀ π_b ℓ' α₀ none τ0' τp' vc hrN₀ ⟨x, u, hu, hvu.pinnableAlong hcl⟩ hah
        obtain ⟨γ, hγs, hγc⟩ := hlost α₀ hp hnp
        exact hpA _ ℓ' α₀ τ0' τp' vc hrN₀ ⟨x, u, hu, hvu⟩ hcurN
          (hAc α₀ γ hγs (hconv _ _ (Env.mem_chain.mp hγc)))
      · exact hdvp _ ℓ' α₀ τ0' τp' vc hrN₀ hvis₀ hcurN hγ
    · obtain ⟨S, hS⟩ := hpass hmemH π_b ℓ α₀ α τ0 τp w hrb hvis
        (.inl ⟨Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hα₀, hnp⟩, hpin⟩)
      subst hS
      obtain ⟨x, rt, hrt, hal⟩ := hpin
      have hrt' : (Ω.update π.pos root').bindings[π.pos]? = some (.named p.var, root') := by
        rw [hbind]
        simp [(List.getElem?_eq_some_iff.mp hget).1]
      simp only [Path.append_pos] at hrt
      rw [hrt'] at hrt
      cases hrt
      have hU : Read root' π.projs (.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs'))
          τs' υs γs none false) := by
        cases hw.read_written with
        | base hl' hrd' =>
            rw [Env.lookup_update_self hl] at hl'
            cases hl'
            exact hrd'
      cases S with
      | nil =>
          have hπ0 : π ++ ([] : PathElems) = π := by
            cases π with
            | mk pos projs =>
                change (⟨pos, projs ++ []⟩ : Path) = ⟨pos, projs⟩
                rw [List.append_nil]
          rw [hπ0] at hrb
          cases EnvRead.det hrb hw.read_written
      | cons e S =>
          have hnU := hal π.projs e S _ (by simp) hU
          have hfree : ∀ γ ∈ γs, ¬ (γ = α₀ ∨ γ ∈ Env.chain (Ω.update π.pos root') α₀) :=
            fun γ hγ hH => hnU ⟨γ, by simpa [Value.ownHidden, Value.foldInfo] using hγ, hH⟩
          have hah : α₀ ∈ Ω.hidden := ((hmemH α₀).mp hα₀).resolve_right fun hγ =>
            hfree α₀ hγ (.inl rfl)
          have hr₀ : EnvRead Ω (π ++ e :: S) (.mutBorrow ℓ α₀ α τ0 τp w) :=
            (EnvWrite.read_below_iff hr hw hc (by simp)).mpr hrb
          have hchain : ∀ η, (η = α₀ ∨ η ∈ Env.chain Ω α₀) →
              (η = α₀ ∨ η ∈ Env.chain (Ω.update π.pos root') α₀) := by
            rintro η (rfl | hη)
            · exact .inl rfl
            · exact .inr (Env.chain_mono (fun z hz => (hmemH z).mpr (.inl hz)) hanch α₀ hη)
          have hpin₀ : Ω.PinnablePath α₀ (π ++ e :: S) := by
            refine ⟨p.var, root₀, hget, fun P₁ e₁ P₂ u hP hu hblk => ?_⟩
            have hblk' := hblk.of_imp hchain
            have hu₀ : EnvRead Ω ⟨π.pos, P₁⟩ u := .base (by simp [Env.lookup, hget]) hu
            have hrbR : Read root' (P₁ ++ e₁ :: P₂) (.mutBorrow ℓ α₀ α τ0 τp w) := by
              rw [← (show (π ++ e :: S).projs = P₁ ++ e₁ :: P₂ from hP)]
              cases hrb with
              | base hl' hrd' =>
                  simp only [Path.append_pos] at hl'
                  rw [Env.lookup_update_self hl] at hl'
                  cases hl'
                  exact hrd'
            obtain ⟨u'', hu'', -⟩ := Read.split hrbR
            have hr₁ : EnvRead (Ω.update π.pos root') ⟨π.pos, P₁⟩ u'' :=
              .base (Env.lookup_update_self hl) hu''
            rcases EnvWrite.read_cases hw hr₁ with ⟨-, hrr⟩ | ⟨S', hS', hRS⟩ |
                ⟨S', -, hne, old', hold', hW⟩
            · rw [EnvRead.det hrr hu₀] at hu''
              exact hal P₁ e₁ P₂ u hP hu'' hblk'
            · cases S' with
              | nil =>
                  have hS'' : (⟨π.pos, P₁⟩ : Path) = π := by
                    rw [hS']
                    cases π with
                    | mk pos projs =>
                        change (⟨pos, projs ++ []⟩ : Path) = ⟨pos, projs⟩
                        rw [List.append_nil]
                  rw [hS''] at hu₀
                  cases EnvRead.det hu₀ hr
                  obtain ⟨η, hη, -⟩ := hblk
                  simp [Value.ownHidden, Value.foldInfo] at hη
              | cons e' S'' =>
                  have hsrc' : EnvRead Ω ⟨π.pos, P₁⟩ u'' := by
                    rw [hS'] at hr₁ ⊢
                    exact (EnvWrite.read_below_iff hr hw hc (by simp)).mpr hr₁
                  rw [EnvRead.det hsrc' hu₀] at hu''
                  exact hal P₁ e₁ P₂ u hP hu'' hblk'
            · obtain ⟨e', S'', rfl⟩ := List.exists_cons_of_ne_nil hne
              rw [← EnvRead.det hold' hu₀] at hblk'
              exact hal P₁ e₁ P₂ u'' hP hu'' ((Write.head_cons hW).1 _ |>.mpr hblk')
          obtain ⟨γ, hγs, hγc⟩ := hlost α₀ (hp2₀ _ ℓ α₀ α τ0 τp w hr₀ hpin₀ hah) hnp
          exact hfree γ hγs (.inr hγc)
  have hpinK_f : Ω_f.HiddenPinned (Γ.kill γs.toFinset) := hpinK
  have hp2_f : Env.HiddenPinned2 (Γ.kill γs.toFinset) Ω_f := fun π_b ℓ α₀ α τ0 τp w hrb hpin hα₀ =>
    hp2' π_b ℓ α₀ α τ0 τp w (fold_envRead_withUp_iff.mp hrb) hpin hα₀
  have hv1 := hfks hmemH (Env.visiblePath_of_mutable hpos hm hu hn) hwf'.consHidesNothing
  have hO₀ : Env.FksOuter D Δ (hideBase Γ γs) Ω := by
    have h := hinv.fks2.outer
    simpa only [Env.consAnonList_nil] using h
  have hO : Env.FksOuter D Δ (Γ.kill γs.toFinset) Ω_f :=
    hO₀.of_outer_eq hw.curFrame_bindings_length
      (fun i hi => hw.bindings_getElem?_ne (by omega)) (fun a ha => (hmemH a).mpr (.inl ha))
      hWK hfrK
  have hheld : Env.FrozenKillStepsHeld2 D Δ (Γ.kill γs.toFinset) 0 Ω_f :=
    .of_v1_zero hv1 (hp2_f.revealLive hwf'.consHidesNothing) hO
  -- the invariant kit of the target (route (K), R27.26 §1.2): the E2 subjects read their form
  -- before the Fold (route (P)) and transfer it (`Env.form_fold_transfer`)
  have hvisπ : Ω.VisiblePath π := Env.visiblePath_of_mutable hpos hm hu hn
  have hhid₁ : ∀ a ∈ Ω.hidden, a ∈ (Ω.update π.pos root').hidden :=
    fun a ha => (hmemH a).mpr (.inl ha)
  have hchain : ∀ α₀, ∀ η ∈ Env.chain Ω α₀, η ∈ Env.chain (Ω.update π.pos root') α₀ :=
    fun α₀ η hη => Env.chain_mono hhid₁ hanch α₀ hη
  have hfzK : (hideBase Γ γs).frozen ∪ Env.frz (hideBase Γ γs) Ω ⊆
      (Γ.kill γs.toFinset).frozen ∪ Env.frz (Γ.kill γs.toFinset) (Ω.update π.pos root') :=
    Finset.union_subset_union hfrK (Env.frz_mono_of_sub hfrK hhid₁ hanch)
  have hout' : ∀ q : Path, (Ω.update π.pos root').OutsideCurFrame q ↔ Ω.OutsideCurFrame q := by
    intro q
    unfold Env.OutsideCurFrame
    rw [hw.curFrame_bindings_length]
  -- a subject of the target is one of the source (read and exemption), unless it lies strictly
  -- above the folded place
  have hback : ∀ {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {w : Value} {y : Lifetime},
      EnvRead (Ω.update π.pos root') π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      ¬ (Ω.update π.pos root').InsideFoldedHidingChain π_b y →
      (∃ S : PathElems, π = π_b ++ S) ∨
        (EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ ¬ Ω.InsideFoldedHidingChain π_b y) := by
    intro π_b ℓ α₀ α τ_p_0 τ_p w y hrb hnifhc
    rcases EnvWrite.read_cases hw hrb with ⟨hd, hr₀⟩ | ⟨S, rfl, hS⟩ | ⟨S, hπ, -⟩
    · exact .inr ⟨hr₀, fun hi => hnifhc (Env.InsideFoldedHidingChain.transport (hchain y)
        (fun β hiβ => hiβ.write_disjoint hw hvisπ hd) hi)⟩
    · cases S with
      | nil => cases Read.det hS (.base rfl rfl)
      | cons e S =>
          refine .inr ⟨(EnvWrite.read_below_iff hr hw hc (by simp)).mpr hrb, fun hi => hnifhc ?_⟩
          refine Env.InsideFoldedHidingChain.of_prefixReadsHeader (hchain y)
            (fun Q e' S' T' n' αs₁ τs₁ υs₁ ηs ζ φ hP hrQ => ?_) hi
          refine ⟨Q, e', S', αs₁, τs₁, υs₁, hP, ?_⟩
          change π.projs ++ e :: S = Q ++ e' :: S' at hP
          change EnvRead Ω ⟨π.pos, Q⟩ _ at hrQ
          change EnvRead (Ω.update π.pos root') ⟨π.pos, Q⟩ _
          rcases List.append_eq_append_iff.mp hP with ⟨a', hQ, -⟩ | ⟨c', hπQ, -⟩
          · cases a' with
            | nil =>
                simp only [List.append_nil] at hQ
                subst hQ
                cases EnvRead.det hrQ hr
            | cons x a'' =>
                have hQ' : (⟨π.pos, Q⟩ : Path) = π ++ (x :: a'') := by
                  rw [hQ]
                  rfl
                rw [hQ'] at hrQ ⊢
                exact (EnvWrite.read_below_iff hr hw hc (by simp)).mp hrQ
          · cases c' with
            | nil =>
                simp only [List.append_nil] at hπQ
                have hQπ : (⟨π.pos, Q⟩ : Path) = π := by
                  rw [← hπQ]
                rw [hQπ] at hrQ
                cases EnvRead.det hrQ hr
            | cons y c'' =>
                exfalso
                obtain ⟨x, v, hxv, hvv⟩ := hvisπ
                obtain ⟨b, root, hb, hrd⟩ := EnvRead.iff_bindings.mp hrQ
                rw [hxv] at hb
                cases hb
                rw [hπQ] at hvv
                exact Value.VisibleAlong.not_cross_folded hvv hrd
    · exact .inl ⟨S, hπ⟩
  have hkh : Env.SimKitH D Δ (Γ.kill γs.toFinset) [] Ω_f := by
    have hpmb₀ : Env.PmbAnchorsHidden (hideBase Γ γs) Ω := hinv.pmbAnchorsHidden
    have hpfe₀ : Env.PhiFoldExists Ω := hinv.phiFoldExists
    have hpmb_w : Env.PmbAnchorsHidden (Γ.kill γs.toFinset) (Ω.update π.pos root') :=
      hh.base_kill ▸ hpmb₀.fold hr hfold h₀.live hw
    have hpmb' : Env.PmbAnchorsHidden (Γ.kill γs.toFinset) Ω_f :=
      fun π_b ℓ α₀ β τ_p_0 τ_p τ_c v_c hr' hnd' =>
        Value.AnchorsDead.hctx_iff.mpr ((Value.AnchorsDead.hctx_iff (Ω := Ω.update π.pos root')).mp
          (hpmb_w π_b ℓ α₀ β τ_p_0 τ_p τ_c v_c (fold_envRead_withUp_iff.mp hr')
            (fun hd => hnd' (by
              cases hd with
              | emptyDead he => exact .emptyDead he
              | dead he hn => exact .dead he hn))))
    have hpfe_w : Env.PhiFoldExists (Ω.update π.pos root') :=
      Env.PhiFoldExists.envWrite hpfe₀ hw
        (Value.PhiOk.phiFoldExists ⟨fun h => absurd h (by simp),
          ((Env.PhiFoldExists.envRead hpfe₀ hr).phiOk).2⟩)
    have hpfe' : Env.PhiFoldExists Ω_f := fun hr' => hpfe_w (fold_envRead_withUp_iff.mp hr')
    refine ⟨hpmb', hpfe', .of_deadFormsOuter ?_⟩
    · -- `dead_forms_outer`: the source's, along the weakening
      intro π_b ℓ α₀ τ_p_0 τ_p w hrb hnifhc hob
      rcases hback (fold_envRead_withUp_iff.mp hrb)
          (fun hi => hnifhc (fold_insideFoldedHidingChain_withUp_iff.mpr hi)) with
          ⟨S, hπS⟩ | ⟨hr₀, hnifhc₀⟩
      · exfalso
        have hpos' : π.pos = π_b.pos := by rw [hπS]; rfl
        have hob' : Ω.OutsideCurFrame π_b := (hout' _).mp hob
        unfold Env.OutsideCurFrame at hob'
        omega
      · rcases (hinv.deadFormsOuter : Env.DeadFormsOuter D Δ (hideBase Γ γs) Ω) π_b ℓ α₀ τ_p_0
            τ_p w hr₀ hnifhc₀ ((hout' _).mp hob) with h | h
        · exact .inl (h.mono hWK)
        · exact .inr (hfzK h)
  /- round m90I (LL-HS/EC): `sim_inv` stores only the landing clauses of the frames below the
     current one; the fold writes in the current frame, so they are transported
     (`Reorg/OuterLandingHide.lean`); the current-frame clauses are derived from well-formedness,
     so the former typing residue `Env.FoldedSubjectsAvoid_m59D` (row `foldHide`, FALSE) is not
     needed any more. -/
  have hlen' : (Ω.update π.pos root').curFrame.bindings.length = Ω.curFrame.bindings.length :=
    Env.curFrame_bindings_length_update Ω π.pos root'
  have hout'' : ∀ j, Ω.curFrame.bindings.length ≤ j →
      (Ω.update π.pos root').bindings[j]? = Ω.bindings[j]? := fun j hj => by
    rw [hbind, List.getElem?_set_ne (by omega)]
  have hγfr₀ : ∀ a ∈ γs, a ∉ (hideBase Γ γs).frozen := fun a ha hf => by
    rw [hh.base_frozen] at hf
    exact (Finset.eq_empty_iff_forall_notMem.mp hh.notFrozen a)
      (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha, hf⟩)
  have hfr' : ∀ a, a ∉ (Γ.kill γs.toFinset).frozen → a ∉ (hideBase Γ γs).frozen :=
    fun a h h' => h (hfrK h')
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update π.pos root') a := fun a η hη =>
    hchain a η hη
  have hlo : Env.LoansLandedOuter D (Γ.kill γs.toFinset) Ω_f := by
    have hlo₀ : Env.LoansLandedOuter D (hideBase Γ γs) Ω := by
      simpa only [Env.consAnonList_nil] using hinv.loansLandedOuter
    exact hlo₀.of_outer_m90I (Ω' := Ω_f) hlen' hout'' (fun a ha => by
        rcases (hmemH a).mp ha with h' | h'
        · exact .inl h'
        · exact .inr (hγfr₀ a h'))
      hfr' hC
  have hplo : Env.PromiseLandedOuter D (Γ.kill γs.toFinset) Ω_f := by
    have hplo₀ : Env.PromiseLandedOuter D (hideBase Γ γs) Ω := by
      simpa only [Env.consAnonList_nil] using hinv.promiseLandedOuter
    exact hplo₀.of_outer_m90I (Ω' := Ω_f) hlen' hout'' (fun a ha => by
        rcases (hmemH a).mp ha with h' | h'
        · exact .inl h'
        · exact .inr ⟨hγlive a h', hγfr₀ a h'⟩)
      hfr' hKΓ₀ hC
  /- the kill-step kit (round m17): the fold writes in the current frame, so an outer subject of
     the target is one of the source at the same path; an old hidden initial lifetime keeps its
     gates (the anchors are kept), a newly hidden one (in `γ⃗`) takes FKS's outer clause -/
  have hlt := Env.lt_curFrame_length_of_findVarPos hpos
  have hne : ∀ {q : Path}, (Ω.update π.pos root').OutsideCurFrame q → q.pos ≠ π.pos := by
    intro q ho he
    have ho₀ := (hout' q).mp ho
    unfold Env.OutsideCurFrame at ho₀
    omega
  have hrback : ∀ {q : Path} {u : Value}, q.pos ≠ π.pos →
      EnvRead (Ω.update π.pos root') q u → EnvRead Ω q u := by
    intro q u hq hr
    cases hr with
    | base hl' hr' =>
        rw [Env.lookup_update_ne (Ne.symm hq)] at hl'
        exact .base hl' hr'
  have hnvback : ∀ {q : Path}, q.pos ≠ π.pos → ¬ (Ω.update π.pos root').VisiblePath q →
      ¬ Ω.VisiblePath q := fun hq hnv ⟨x, u, hu, hv⟩ =>
    hnv ⟨x, u, by rw [hbind, List.getElem?_set_ne (Ne.symm hq)]; exact hu, hv⟩
  have hks : Env.SimKitKS D Δ (Γ.kill γs.toFinset) [] Ω_f := by
    have hc0 : ∀ E : Env, Env.consAnonList [] E = E := Env.consAnonList_nil
    have hk₀ : Env.OuterProtKillForms D Δ (hideBase Γ γs) Ω := by
      simpa only [hc0] using hinv.outerProtKillForms
    have hv₀ : Env.FksViewKillProt D Δ (hideBase Γ γs) Ω := by
      simpa only [hc0] using hinv.fksViewKillProt
    have hO₀ : Env.FksOuter D Δ (hideBase Γ γs) Ω := hc0 Ω ▸ hinv.fks2.outer
    refine ⟨?_, ?_, ?_⟩
    · rw [hc0]
      intro π_b ℓ' α₀ a τ_p_0 τ_p w hr hnifhc ho hnv hhα hp' hnf
      have hr_w := fold_envRead_withUp_iff.mp hr
      have hnifhc_w : ¬ (Ω.update π.pos root').InsideFoldedHidingChain π_b α₀ :=
        fun hi => hnifhc (fold_insideFoldedHidingChain_withUp_iff.mpr hi)
      have hq := hne ho
      have ho₀ := (hout' π_b).mp ho
      have hr₀ := hrback hq hr_w
      have hnv₀ := hnvback hq hnv
      have hnf₀ : α₀ ∉ (hideBase Γ γs).frozen ∪ Env.frz (hideBase Γ γs) Ω := fun hm => hnf (hfzK hm)
      rcases (hmemH α₀).mp (List.mem_toFinset.mp hhα) with hα | hα
      · rcases hback hr_w hnifhc_w with ⟨S, hπS⟩ | ⟨-, hnifhc₀⟩
        · exact absurd (by rw [hπS]; rfl : π.pos = π_b.pos) (Ne.symm hq)
        · exact HasType.mono (hWK.kill _) (hk₀ π_b ℓ' α₀ a τ_p_0 τ_p w hr₀ hnifhc₀ ho₀ hnv₀
            (List.mem_toFinset.mpr hα) (Env.prot_mono_of_anchors hKΓ₀ hanch' hp') hnf₀)
      · have hfz : α₀ ∉ (hideBase Γ γs).frozen ∪ Ω.hidden.toFinset := fun hm =>
          (Finset.mem_union.mp hm).elim (fun h => hnf₀ (Finset.mem_union_left _ h))
            (fun h => hγnh α₀ hα (List.mem_toFinset.mp h))
        have hifhc₀ : ¬ Ω.InsideFoldedHidingChain π_b α₀ := by
          rintro ⟨π_f, _, _, _, _, _, _, _, ηs, _, _, _, _, hrf, hη⟩
          rcases hη with hη | ⟨η, _, hch⟩
          · exact hγnh α₀ hα (EnvRead.hidden_subset hrf α₀ (by simp [Value.hidden, hη]))
          · exact hγnh α₀ hα (Env.hidden_of_mem_chain_kst hch)
        have hf1 : Env.FrozenKillStepsV2 D Δ (hideBase Γ γs) Ω := hc0 Ω ▸ hinv.fks2.1
        have ht := (hf1.1 π_b ℓ' α₀ (some a) τ_p_0 τ_p w
          ⟨hr₀, hnv₀, .inr ⟨ho₀, hfz⟩, hifhc₀⟩).2 (Option.some_ne_none _)
        exact HasType.mono (hWK.kill _) ht
    · rw [hc0]
      intro π_b ℓ' α₀ a τ_p_0 τ_p w hr hnv ho hhα ha hfa
      have hr_w := fold_envRead_withUp_iff.mp hr
      have hq := hne ho
      have ho₀ := (hout' π_b).mp ho
      have hr₀ := hrback hq hr_w
      have hnv₀ := hnvback hq hnv
      rcases (hmemH α₀).mp (List.mem_toFinset.mp hhα) with hα | hα
      · exact HasType.mono (hWK.kill _) (hv₀ π_b ℓ' α₀ a τ_p_0 τ_p w hr₀ hnv₀ ho₀
          (List.mem_toFinset.mpr hα)
          (fun h => ha (List.mem_toFinset.mpr (hhid₁ a (List.mem_toFinset.mp h))))
          (fun h => hfa (hfrK h)))
      · have hfz : α₀ ∉ (hideBase Γ γs).frozen := fun h => by
          have : α₀ ∈ γs.toFinset ∩ (hideBase Γ γs).frozen :=
            Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hα, h⟩
          rw [h₀.notFrozen] at this
          simp at this
        exact HasType.mono (hWK.kill _) (hO₀ π_b ℓ' α₀ a τ_p_0 τ_p w
          ⟨hr₀, hnv₀, ho₀, fun hm => hγnh α₀ hα (List.mem_toFinset.mp hm),
            fun hm => ha (List.mem_toFinset.mpr (hhid₁ a (List.mem_toFinset.mp hm))), .inr hfz⟩)
    · /- round m287A: P2-K-H (`hide_outerProtKillFormsH_m287A`, m283C's hide lemma) -/
      rw [hc0]
      have hrb : ∀ {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
          {τ_p_0 τ_p : BC.Ty} {w : Value}, Ω_f.OutsideCurFrame π_b →
          EnvRead Ω_f π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
          ¬ Ω_f.VisiblePath π_b →
          EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ Ω.OutsideCurFrame π_b ∧
            ¬ Ω.VisiblePath π_b := by
        intro π_b ℓ' α₀ α τ_p_0 τ_p w ho hr hnv
        have hq := hne ho
        exact ⟨hrback hq (fold_envRead_withUp_iff.mp hr), (hout' π_b).mp ho, hnvback hq hnv⟩
      exact hide_outerProtKillFormsH_m287A hWK hmemH hγnh hγfr₀
        (Env.frz_mono_of_sub hfrK hhid₁ hanch)
        (fun _ _ hp' => Env.prot_mono_of_anchors hKΓ₀ hanch' hp') hrb hO₀ hv₀
        (by simpa only [hc0] using hinv.outerProtKillFormsH)
  /- round m287A (FOLD-FVH): F‴ₕ of the target, no row `Env.SimKitOpen.fksVA`. -/
  have hfva : Env.FksViewHidUnprot_m112D D Δ (Γ.kill γs.toFinset) Ω_f := by
    have hF₀ : Env.FksViewHidUnprot_m112D D Δ (hideBase Γ γs) Ω := by
      simpa only [Env.consAnonList_nil] using hinv.fksViewHidUnprot
    have hW₀ : Env.FksViewKillProt D Δ (hideBase Γ γs) Ω := by
      simpa only [Env.consAnonList_nil] using hinv.fksViewKillProt
    have hH₀ : Env.OuterProtKillFormsH_m281I D Δ (hideBase Γ γs) Ω := by
      simpa only [Env.consAnonList_nil] using hinv.outerProtKillFormsH
    have hO₀ : Env.FksOuter D Δ (hideBase Γ γs) Ω := by
      simpa only [Env.consAnonList_nil] using hinv.fks2.outer
    have hpin₀ : Env.HiddenPinned (hideBase Γ γs) Ω := by
      simpa only [Env.consAnonList_nil] using hinv.hiddenPinned
    have hunc : ∀ γ ∈ γs, ∀ c ∈ (hideBase Γ γs).constraints, c.shorter ≠ c.longer →
        c.longer ≠ γ := fun γ hγ c hc hne => hh.base_hide.noIn_mem hγ c hc hne
    have hfrzK' : Env.frz (hideBase Γ γs) Ω ⊆ Env.frz (Γ.kill γs.toFinset) Ω_f :=
      Env.frz_mono_of_sub hfrK hhid₁ hanch
    intro π_b ℓ' α₀ a τ_p_0 τ_p w hr_f hnv hneα hnp_f
    have hr' := fold_envRead_withUp_iff.mp hr_f
    have hnp : (α₀ ∈ (Ω.update π.pos root').hidden.toFinset ∧
          α₀ ∉ Env.prot (Γ.kill γs.toFinset) (Ω.update π.pos root') ∧
          ¬ (Ω.update π.pos root').InsideFoldedHidingChain π_b α₀) ∨
        (a ∈ (Ω.update π.pos root').hidden.toFinset ∧
          a ∉ Env.prot (Γ.kill γs.toFinset) (Ω.update π.pos root') ∧
          ¬ (Ω.update π.pos root').InsideFoldedHidingChain π_b a) := by
      rcases hnp_f with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
      · exact .inl ⟨h1, h2, fun hi => h3 (fold_insideFoldedHidingChain_withUp_iff.mpr hi)⟩
      · exact .inr ⟨h1, h2, fun hi => h3 (fold_insideFoldedHidingChain_withUp_iff.mpr hi)⟩
    have hnotAbove : ∀ S : PathElems, π = π_b ++ S → False := by
      intro S hπS
      have hvis' : (Ω.update π.pos root').VisiblePath π :=
        (hw.visiblePath_iff π fun e' S' he => by
          have h' : π.projs = π.projs ++ e' :: S' := congrArg Path.projs he
          simp at h').mpr hvisπ
      have key : ∀ q, q = π_b ++ S → (Ω.update π.pos root').VisiblePath q → False :=
        fun q hq hv => by
          subst hq
          exact hnv ((hr'.visiblePath_append S).mp hv).1
      exact key π hπS hvis'
    rcases hnp with ⟨hhα, hnp, hnifhc⟩ | ⟨hha, hnp, hnifhc⟩
    · rcases hback hr' hnifhc with ⟨S, hπS⟩ | ⟨hr₀, hnifhc₀⟩
      · exact (hnotAbove S hπS).elim
      rcases (hmemH α₀).mp (List.mem_toFinset.mp hhα) with hα | hα
      · by_cases hp₀ : α₀ ∈ Env.prot (hideBase Γ γs) Ω
        · rcases fold_prot_or_chain hh hr hw hmemH
              (by simp [Value.anchorList, Value.folds, foldAnchors]) hp₀ with hp' | -
          · exact absurd hp' hnp
          by_cases ho : (Ω.update π.pos root').OutsideCurFrame π_b
          · have hq := hne ho
            have ho₀ := (hout' π_b).mp ho
            have hnv₀ := hnvback hq hnv
            have hv : a ∈ (Ω.update π.pos root').hidden ∧
                a ∉ Env.prot (Γ.kill γs.toFinset) (Ω.update π.pos root') := by
              have hle' := hwf'.toWellFormed.view_le_init hr_f
              have hval' := hwf'.allLive_of_envRead hr_f
              simp only [Value.AllValidLifetimes] at hval'
              have hnd' : ¬ BC.LftDead (Env.hctx (Γ.kill γs.toFinset) Ω_f)
                  (some a) := by
                intro hd
                cases hd with
                | emptyDead h => cases h
                | dead h hn =>
                    cases h
                    exact hn (BC.LftLive.hctx_iff.mpr (BC.LftValid_some.mp hval'.2.1))
              by_contra hn
              have hor : a ∉ Ω_f.hidden ∨
                  a ∈ Env.prot (Γ.kill γs.toFinset) Ω_f := by
                by_cases hh' : a ∈ Ω_f.hidden
                · right
                  by_contra hnp'
                  exact hn ⟨hh', hnp'⟩
                · exact .inl hh'
              obtain ⟨-, z', hz', hpr'⟩ :=
                Env.hctx_lftLe_inv hhw'.2.1 hle' hnd' a rfl hor
              cases hz'
              rcases hpr' with hnh' | hp'
              · exact hnh' (List.mem_toFinset.mp hhα)
              · exact hnp hp'
            rcases (hmemH a).mp hv.1 with ha | ha
            · by_cases hpa₀ : a ∈ Env.prot (hideBase Γ γs) Ω
              · have hfz : a ∉ Env.frz (hideBase Γ γs) Ω := fun hf =>
                  hv.2 (Env.frz_subset_prot _ _ (hfrzK' hf))
                exact HasType.mono (hWK.kill _) (hH₀ π_b ℓ' α₀ a τ_p_0 τ_p w hr₀ ho₀ hnv₀
                  (List.mem_toFinset.mpr ha) hpa₀ hfz hneα)
              · have hnifhca : ¬ Ω.InsideFoldedHidingChain π_b a := by
                  classical
                  have hle' := hwf'.toWellFormed.view_le_init hr_f
                  have hch' : a = α₀ ∨ a ∈ Env.chain Ω_f α₀ := by
                    have haux : ∀ {u v : Option Lifetime},
                        BC.LftLe (Env.hctx (Γ.kill γs.toFinset) Ω_f) u v →
                        ∀ x, u = some x → x ∈ Ω_f.hidden →
                        v = some x ∨
                        (∃ z, v = some z ∧ z ∈ Ω_f.hidden ∧
                          Relation.TransGen (Env.ChainStep Ω_f) x z) ∨
                        (∃ y, v = some y ∧
                          ¬ BC.LftDead (Env.hctx (Γ.kill γs.toFinset) Ω_f) (some y) ∧
                          (y ∉ Ω_f.hidden ∨
                            y ∈ Env.prot (Γ.kill γs.toFinset) Ω_f)) := by
                      intro u v hle
                      induction hle with
                      | refl heq => intro x hx _; exact .inl (heq ▸ hx)
                      | @assum a' b' hc =>
                          intro x hx hxh
                          cases hx
                          rcases Env.mem_hctx_constraints.mp hc with hcΓ | ⟨hanc', -⟩ | ⟨-, -, hlg, hnh⟩
                          · exact absurd (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hxh,
                              BC.LftCtx.live_sub_lifetimes _ _ ((Γ.kill γs.toFinset).liveValid _ hcΓ).1⟩)
                              (by rw [hhw'.2.1]; exact Finset.notMem_empty _)
                          · exact .inr (.inl ⟨b', rfl, Env.mem_hidden_of_mem_anchors hanc',
                              .single ⟨hanc', hxh⟩⟩)
                          · refine .inr (.inr ⟨b', rfl, fun hd => ?_, .inl hnh⟩)
                            cases hd with
                            | emptyDead h => cases h
                            | dead h hn =>
                                cases h
                                exact hn ((Env.hctx_live_mem_iff _ _ _).mpr (.inl hlg))
                      | @trans a' b' c' h₁ h₂ ih₁ ih₂ =>
                          intro x hx hxh
                          rcases ih₁ x hx hxh with rfl | ⟨z, rfl, hzh, hxz⟩ | ⟨y, rfl, hnd_y, hy⟩
                          · exact ih₂ x rfl hxh
                          · rcases ih₂ z rfl hzh with rfl | ⟨w', rfl, hwh, hzw⟩ | ⟨y, rfl, hnd_y, hy⟩
                            · exact .inr (.inl ⟨z, rfl, hzh, hxz⟩)
                            · exact .inr (.inl ⟨w', rfl, hwh, hxz.trans hzw⟩)
                            · exact .inr (.inr ⟨y, rfl, hnd_y, hy⟩)
                          · obtain ⟨hnd_c, z', hz', hpr'⟩ :=
                              Env.hctx_lftLe_inv hhw'.2.1 h₂ hnd_y y rfl hy
                            subst hz'
                            exact .inr (.inr ⟨z', rfl, hnd_c, hpr'⟩)
                      | deadLe hd =>
                          intro x hx hxh
                          exfalso
                          cases hd with
                          | emptyDead h => rw [hx] at h; cases h
                          | dead h hn =>
                              rw [hx] at h; cases h
                              exact hn ((Env.hctx_live_mem_iff _ _ _).mpr (.inr hxh))
                    rcases haux hle' a rfl hv.1 with he | ⟨z, hz, -, haz⟩ | ⟨y, hy, -, hy'⟩
                    · exact .inl (Option.some.inj he).symm
                    · cases hz
                      exact .inr (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hv.1, haz⟩)
                    · cases hy
                      rcases hy' with hnh | hp'
                      · exact absurd (List.mem_toFinset.mp hhα) hnh
                      · exact absurd hp' hnp
                  have hca : a ∈ Env.chain (Ω.update π.pos root') α₀ := hch'.resolve_left hneα
                  intro hi
                  have hi' : (Ω.update π.pos root').InsideFoldedHidingChain π_b a :=
                    Env.InsideFoldedHidingChain.transport (hchain a)
                      (fun β hiβ => hiβ.write_disjoint hw hvisπ (by
                        refine ⟨fun h => hq h.1.symm, fun h => hq h.1⟩)) hi
                  obtain ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrf, hη⟩ := hi'
                  refine hnifhc ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrf, ?_⟩
                  rcases hη with hm | ⟨η, hm, hηc⟩
                  · exact .inr ⟨a, hm, hca⟩
                  · exact .inr ⟨η, hm, Env.mem_chain.mpr
                      ((Env.mem_chain.mp hηc).trans (Env.mem_chain.mp hca))⟩
                exact HasType.mono (hWK.kill _) (hF₀ π_b ℓ' α₀ a τ_p_0 τ_p w hr₀ hnv₀ hneα
                  (.inr ⟨List.mem_toFinset.mpr ha, hpa₀, hnifhca⟩))
            · exact HasType.mono (hWK.kill _) (hW₀ π_b ℓ' α₀ a τ_p_0 τ_p w hr₀ hnv₀ ho₀
                (List.mem_toFinset.mpr hα) (fun h => hγnh a ha (List.mem_toFinset.mp h))
                (hγfr₀ a ha))
          · exact hfvh hmemH hvisπ hwf'.consHidesNothing π_b ℓ' α₀ a τ_p_0 τ_p w hr' ho hnv hneα
              (.inl ⟨hα, hp₀, hnp, hnifhc⟩)
        · have hnv₀ : ¬ Ω.VisiblePath π_b := by
            rintro ⟨x, v, hb, hva⟩
            obtain ⟨b', v', hb', hrv⟩ := EnvRead.iff_bindings.mp hr₀
            rw [hb] at hb'
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
            exact hp₀ (hpin₀ x v (List.mem_of_getElem? hb) (Finset.mem_inter.mpr
              ⟨List.mem_toFinset.mpr hα,
                Read.initLfts_subset hrv hva (by simp [Value.initLfts])⟩))
          exact HasType.mono (hWK.kill _) (hF₀ π_b ℓ' α₀ a τ_p_0 τ_p w hr₀ hnv₀ hneα
            (.inl ⟨List.mem_toFinset.mpr hα, hp₀, hnifhc₀⟩))
      · exact absurd (hN1_source_m287A hwf hγnh hunc
          (fun γ hγ c hc he => hupγ c hc (he ▸ List.mem_toFinset.mpr hγ)) hr₀ hα) hneα
    · rcases hback hr' hnifhc with ⟨S, hπS⟩ | ⟨hr₀, hnifhc₀⟩
      · exact (hnotAbove S hπS).elim
      rcases (hmemH a).mp (List.mem_toFinset.mp hha) with ha | ha
      · by_cases hpa₀ : a ∈ Env.prot (hideBase Γ γs) Ω
        · by_cases ho : (Ω.update π.pos root').OutsideCurFrame π_b
          · have hq := hne ho
            have ho₀ := (hout' π_b).mp ho
            have hnv₀ := hnvback hq hnv
            have hfz : a ∉ Env.frz (hideBase Γ γs) Ω := fun hf =>
              hnp (Env.frz_subset_prot _ _ (hfrzK' hf))
            exact HasType.mono (hWK.kill _) (hH₀ π_b ℓ' α₀ a τ_p_0 τ_p w hr₀ ho₀ hnv₀
              (List.mem_toFinset.mpr ha) hpa₀ hfz hneα)
          · exact hfvh hmemH hvisπ hwf'.consHidesNothing π_b ℓ' α₀ a τ_p_0 τ_p w hr' ho hnv hneα
              (.inr (.inl ⟨ha, hpa₀, hnp, hnifhc⟩))
        · have hnv₀ : ¬ Ω.VisiblePath π_b := by
            rintro ⟨x, v, hb, hva⟩
            obtain ⟨b', v', hb', hrv⟩ := EnvRead.iff_bindings.mp hr₀
            rw [hb] at hb'
            obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
            have hin : a ∈ Ω.hidden.toFinset ∩ v.toBC.lifetimes :=
              Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr ha,
                Read.toBC_lifetimes_subset hrv hva (by simp [Value.toBC, BC.Ty.lifetimes])⟩
            rw [hhw.2.2.1 x v (List.mem_of_getElem? hb)] at hin
            exact Finset.notMem_empty a hin
          exact HasType.mono (hWK.kill _) (hF₀ π_b ℓ' α₀ a τ_p_0 τ_p w hr₀ hnv₀ hneα
            (.inr ⟨List.mem_toFinset.mpr ha, hpa₀, hnifhc₀⟩))
      · by_cases ho : (Ω.update π.pos root').OutsideCurFrame π_b
        · have hq := hne ho
          have ho₀ := (hout' π_b).mp ho
          have hnv₀ := hnvback hq hnv
          by_cases hα : α₀ ∈ Ω.hidden.toFinset
          · exact HasType.mono (hWK.kill _) (hW₀ π_b ℓ' α₀ a τ_p_0 τ_p w hr₀ hnv₀ ho₀ hα
              (fun h => hγnh a ha (List.mem_toFinset.mp h)) (hγfr₀ a ha))
          · exact HasType.mono (hWK.kill _) (hO₀ π_b ℓ' α₀ a τ_p_0 τ_p w
              ⟨hr₀, hnv₀, ho₀, hα, fun h => hγnh a ha (List.mem_toFinset.mp h), .inl (hγfr₀ a ha)⟩)
        · exact hfvh hmemH hvisπ hwf'.consHidesNothing π_b ℓ' α₀ a τ_p_0 τ_p w hr' ho hnv hneα
            (.inr (.inr ⟨ha, hnifhc⟩))
  exact ⟨hreorg, Env.SimInvariant.PreFlip.toSimHO_m90I
    ⟨⟨by rw [Env.consAnonList_nil]; exact hwf',
      by rw [Env.consAnonList_nil]; exact hdrop,
      by rw [Env.consAnonList_nil]; exact hout,
      by rw [Env.consAnonList_nil]; exact houtA⟩,
      by rw [Env.consAnonList_nil]; exact hcc',
      by rw [Env.consAnonList_nil]; exact hbd,
      by rw [Env.consAnonList_nil]; exact hhw',
      by rw [Env.consAnonList_nil]; exact hpinK_f,
      by rw [Env.consAnonList_nil]; exact hlinks',
      Env.frozenKillStepsHeld_zero.mpr (by rw [Env.consAnonList_nil]; exact hv1),
      by rw [Env.consAnonList_nil]; exact horc,
      by rw [Env.consAnonList_nil]; exact hac',
      Env.HiddenPinned2W.ofReal (by rw [Env.consAnonList_nil]; exact hp2_f),
      Env.AnchorsAcyclicW.ofReal (by
        rw [Env.consAnonList_nil]
        exact (show Env.AnchorsAcyclic Ω from hinv.anchorsAcyclic.real).of_subset hanch'),
      Env.FrozenKillSteps2W.ofReal (by rw [Env.consAnonList_nil]; exact hheld),
      by rw [Env.consAnonList_nil]; exact hup'⟩ hvf' hkh
    (by simpa only [Env.consAnonList_nil] using hlo)
    (by simpa only [Env.consAnonList_nil] using hplo) (hks := hks)
    /- round m248B (R3 of `reports/bc3-wI-m238.md`): `outer_unexposed` across the hide: the fold
       is written in the current frame, the anchor pairs are kept, the live set shrinks
       (`γs` killed) and the frozen set is kept -/
    (hou := by
      have hcurL : Ω_f.curFrame.bindings.length = Ω.curFrame.bindings.length :=
        Env.curFrame_bindings_length_update Ω π.pos root'
      rw [Env.consAnonList_nil]
      exact (show Env.MembersUnexposed_m210C D (hideBase Γ γs) Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerUnexposed).of_outerSub_m248B
          (Ω' := Ω_f)
          (fun j hj => ⟨hcurL ▸ hj, by
            change (Ω.update π.pos root').bindings[j]? = Ω.bindings[j]?
            rw [hbind, List.getElem?_set_ne (by rw [hcurL] at hj; omega)]⟩)
          (Env.memLfts_m210C_subset_m244B hKΓ₀ (by rw [hh.kill_frozen, hh.base_frozen])
            fun q => ⟨hanch' q, hanch q⟩))
    /- round m354A: `outer_nf_syn` across the hide likewise (the fold is written in the current
       frame; the hidden lifetimes grow by `γs`, the anchor pairs are kept, the frozen set is kept) -/
    (hnf := by
      have hcurL : Ω_f.curFrame.bindings.length = Ω.curFrame.bindings.length :=
        Env.curFrame_bindings_length_update Ω π.pos root'
      rw [Env.consAnonList_nil]
      exact (show Env.OuterNFSyn_m349I (hideBase Γ γs) Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerNFSyn).of_outerMap
          (Ω' := Ω_f)
          (fun j hj => ⟨j, hcurL ▸ hj, by
            change (Ω.update π.pos root').bindings[j]? = Ω.bindings[j]?
            rw [hbind, List.getElem?_set_ne (by rw [hcurL] at hj; omega)]⟩)
          (by rw [hh.kill_frozen, hh.base_frozen])
          (Env.frz_mono_of_anchors (by rw [hh.kill_frozen, hh.base_frozen]) hanch)
          (Env.chain_sub_m354A (fun a ha => (hmemH a).mpr (.inl ha)) hanch))
    /- round m367B: `outer_mb_syn` across the hide likewise (`frz` grows with the kept anchor
       pairs; a newly hidden lifetime was not hidden, hence not frozen-reached, before) -/
    /- round m418B: `rb_hidden_eq` across the hide (`Env.RbHiddenEq.fold`: the fold keeps the
       fields, the newly hidden `γs` are live and have no incoming constraints in the hide base,
       so a reserved borrow of the source with a newly hidden initial lifetime has `α₀ = β₀` by
       its well-formedness and validity) -/
    (hrb := by
      rw [Env.consAnonList_nil]
      have hrb_w := hinv.rbNil_m418B.fold hwf hhw h₀.live h₀.noIn
        hupγ hr (.base hl hwr rfl) hc
        (fun _ _ _ _ _ _ _ _ _ _ he => by cases he) fun a ha => (hmemH a).mp ha
      intro π_b res ℓ α₀ α τ_p τs' β₀ β τ_f_0 τ_f hr' hβ
      exact hrb_w π_b res ℓ α₀ α τ_p τs' β₀ β τ_f_0 τ_f (fold_envRead_withUp_iff.mp hr') hβ)
    (hmb := by
      have hcurL : Ω_f.curFrame.bindings.length = Ω.curFrame.bindings.length :=
        Env.curFrame_bindings_length_update Ω π.pos root'
      rw [Env.consAnonList_nil]
      exact (show Env.OuterMbSyn_m353I (hideBase Γ γs) Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerMbSyn).of_outerMap
          (Ω' := Ω_f)
          (fun j hj => ⟨j, hcurL ▸ hj, by
            change (Ω.update π.pos root').bindings[j]? = Ω.bindings[j]?
            rw [hbind, List.getElem?_set_ne (by rw [hcurL] at hj; omega)]⟩)
          (by rw [hh.kill_frozen, hh.base_frozen])
          (Env.frz_mono_of_anchors (by rw [hh.kill_frozen, hh.base_frozen]) hanch)
          (Env.chain_sub_m354A (fun a ha => (hmemH a).mpr (.inl ha)) hanch))
    (hfva := by simpa only [Env.consAnonList_nil] using hfva)
    (hpin2V := by
      rw [Env.consAnonList_nil]
      intro π_b ℓ α₀ a τ_p_0 τ_p w hr' hcur hpin ha
      exact hpin2V π_b ℓ α₀ a τ_p_0 τ_p w (fold_envRead_withUp_iff.mp hr') hcur hpin ha)⟩

end BorrowCheck.LLBCA
