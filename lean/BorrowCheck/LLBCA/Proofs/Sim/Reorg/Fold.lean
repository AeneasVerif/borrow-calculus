module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarFrozen
public import BorrowCheck.LLBCA.Proofs.ProtWP2
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.Pin
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldContext
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.InitLfts
public import BorrowCheck.LLBCA.Proofs.Sim.Core.TypeInversion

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
    (hext : BC.Ctx.Le (Γ.extend Ω.hidden []) (Γ'.extend Ω'.hidden []))
    (hlive : ∀ a, a ∈ Γ'.live ∨ a ∈ Ω'.hidden ↔ a ∈ Γ.live ∨ a ∈ Ω.hidden)
    (hfr : Γ.frozen ⊆ Γ'.frozen) (hanch : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors)
    (hty : TyVarCtx.WellFormed D Δ Γ')
    (hnew : nv.WellFormed D Δ (Env.hctx Γ Ω) ∅)
    (hshape : nv.toBC.shape = ov.toBC.shape)
    (hval : nv.AllValidLifetimes (Γ.extend Ω.hidden [])) :
    Env.WellFormedAndLive D Δ Γ' Ω' := by
  have hW : BC.Ctx.Le (Env.hctx Γ Ω) (Env.hctx Γ' Ω') :=
    Env.hctx_le hext fun _ _ h _ => .inl (hanch _ h)
  have hfrW := Env.hctx_frozen_mono_of_anchors (Ω := Ω) (Ω' := Ω') hfr hanch
  have hliveW : ∀ a, a ∈ (Env.hctx Γ' Ω').live ↔ a ∈ (Env.hctx Γ Ω).live := fun a => by
    rw [Env.hctx_live_mem_iff, Env.hctx_live_mem_iff]; exact hlive a
  have hdeadW : ∀ α : Option Lifetime,
      BC.LftDead (Env.hctx Γ' Ω') α → BC.LftDead (Env.hctx Γ Ω) α := by
    intro α hd
    cases hd with
    | mem hn => exact .mem fun h => hn ((hliveW _).mpr h)
    | empty => exact .empty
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
      {p₀ p : BC.Value} {c : Value} (hx : EnvRead Ω' ρ (.mutBorrow ℓ' a₀ a p₀ p c)) :
      ∃ c', EnvRead Ω ρ (.mutBorrow ℓ' a₀ a p₀ p c') := by
    rcases EnvWrite.keep_read_back hl hm hw hc hx with ⟨_, he⟩ | hx | ⟨e, S, y, _, _, hy, hwy, _⟩
    · cases he
    · exact ⟨c, hx⟩
    · obtain ⟨w, rfl, _, _⟩ := Write.cons_inv_mutBorrow hwy
      exact ⟨w, hy⟩
  have fwdMb {ρ : Path} {ℓ' : LoanId} {a₀ : Lifetime} {a : Option Lifetime}
      {p₀ p : BC.Value} {c : Value} (hx : EnvRead Ω ρ (.mutBorrow ℓ' a₀ a p₀ p c)) :
      ∃ c', EnvRead Ω' ρ (.mutBorrow ℓ' a₀ a p₀ p c') := by
    rcases EnvWrite.keep_read_fwd hl hm hw hc hx with ⟨_, he⟩ | hx | ⟨e, S, y, _, _, hy, hwy, _⟩
    · cases he
    · exact ⟨c, hx⟩
    · obtain ⟨w, rfl⟩ := Write.mutBorrow_target_inv hwy
      exact ⟨w, hy⟩
  have backRl {ρ : Path} {res vis : Bool} {ℓ' : LoanId} {a₀ b₀ : Lifetime}
      {a b : Option Lifetime} {p f : BC.Value} {ts : List BC.Value} {c : Value}
      (hx : EnvRead Ω' ρ (.resLoan res ℓ' a₀ a p c vis b₀ b f ts)) :
      ∃ c', EnvRead Ω ρ (.resLoan res ℓ' a₀ a p c' vis b₀ b f ts) := by
    rcases EnvWrite.keep_read_back hl hm hw hc hx with ⟨_, he⟩ | hx | ⟨e, S, y, _, _, hy, hwy, _⟩
    · cases he
    · exact ⟨c, hx⟩
    · obtain ⟨w, rfl⟩ := Write.resLoan_source_inv hwy
      exact ⟨w, hy⟩
  have fwdRl {ρ : Path} {res vis : Bool} {ℓ' : LoanId} {a₀ b₀ : Lifetime}
      {a b : Option Lifetime} {p f : BC.Value} {ts : List BC.Value} {c : Value}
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
    {τs fields : List BC.Value}
    (hwf : v.WellFormed D Δ Γ ∅) (hal : v.AllValidLifetimes Γ)
    (hc : Ω.ClosedCycles) (hnc : PathElem.cycle ∉ π.projs)
    (hr : EnvRead Ω π v) (hto : v.toBC = .cons T n τs fields) :
    ∃ υs, v = .adt T n true none τs υs [] none false ∧ υs.map Value.toBC = fields := by
  apply Value.toBC_cases hto
  case cons =>
    intro T' n' αs? τs' vs ηs ζ φ fields' he hlen hel ht
    subst he
    simp only [BC.Value.cons.injEq] at ht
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
    | ifThenElseFalse =>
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
    {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat} {τs τs' : List BC.Value}
    {αs' : List (Option Lifetime)} {υs : List Value} {γs : List Lifetime} {T_d : BC.TypeDecl}
    (hD : D.WellFormed)
    (hold : (Value.adt T n true none τs υs [] none false).WellFormed D Δ Γ Α ad)
    (hT : D.HasTypeDecl T T_d) (hlenα : αs'.length = T_d.lifetimes.length)
    (hlenτ : τs.length = τs'.length)
    (hγ : γs.length = (T_d.ctorExists n).length) (hnd : γs.Nodup)
    (hτs' : ∀ τ ∈ τs', BC.Value.WellFormed D Δ.toBC τ)
    (hty : ∀ k (hk : k < υs.length) (hk' : k < (T_d.fieldTypes n αs' τs' (γs.map some)).length),
      HasType D Δ Γ Α υs[k] (T_d.fieldTypes n αs' τs' (γs.map some))[k]) :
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
      BC.SubtypeM.refl rfl⟩
  · rw [← hlenτ]
    exact hτl
  · intro h
    cases h
  · intro _
    exact ⟨hγ, hnd, fun h => (h rfl).elim⟩
  simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
  have hlen' : υs.length = (T_d.fieldTypes n αs' τs' (γs.map some)).length := by
    rw [hlen]
    simp [BC.TypeDecl.length_fieldTypes]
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

/-- **LLBCα Reorg-Fold hiding `γ⃗`, from `Γ₀ = hideBase Γ γ⃗`, keeps `sim_inv`** in BC's
    `kill(Γ, γ⃗)`, given the facts that the hide needs about the rest of the environment: the
    BC views of the current frame are valid after the hide (BC's premise), no initial lifetime
    that BC sees in the current frame is hidden (`hidden_pinned` for `γ⃗`, after the pins), and
    `frozen_kill_steps` of the new environment. -/
theorem fold_hide_sim {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {p : BC.Place} {π : Path} {T : String} {n : Nat} {τs τs' : List BC.Value}
    {αs' : List (Option Lifetime)} {υs : List Value} {γs : List Lifetime}
    (hh : HideCtx Γ γs)
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hp : Place (hideBase Γ γs) Ω p .mut (.adt T n true none τs υs [] none false) π)
    (hm : Ω.MutablePath π (.adt T n true none τs υs [] none false))
    (hu : Ω.UnfoldedPath π) (hn : PathElem.bot ∉ π.projs)
    (hfold : FoldValue D Δ (hideBase Γ γs) none γs (.adt T n true none τs υs [] none false)
      (.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs none false))
    (hw : EnvWrite Ω π (.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs none false) Ω')
    (hυv : ∀ k (hk : k < υs.length), υs[k].toBC.AllValidLifetimes Γ)
    (hτ'v : (BC.Value.adt T (αs'.map BC.LftVar.ofOpt) τs').AllValidLifetimes
      (Γ.killSet γs.toFinset))
    (hτs' : ∀ τ ∈ τs', BC.Value.WellFormed D Δ.toBC τ)
    (hviews : ∀ x w, (BC.Binder.named x, w) ∈ Ω'.curFrame.bindings →
      ∀ a ∈ w.toBC.lifetimes, a ∉ γs)
    (hdvp : Env.DeadVisiblePinned γs Ω)
    (hfks : (∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden ∨ a ∈ γs) → Ω.VisiblePath π →
      Env.FrozenKillSteps D Δ (Γ.killSet γs.toFinset) Ω') :
    Reorg D Δ (hideBase Γ γs) Ω (Γ.killSet γs.toFinset) Ω' ∧
      Env.SimInvariant D Δ (Γ.killSet γs.toFinset) [] Ω' := by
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
        T_d.fieldTypes n αs' τs' (γs.map some) = T_d.fieldTypes n αs' τs' (γs.map some) ∧
        υs.length = (T_d.ctor n).fields.length ∧
        (∀ k (hk : k < υs.length) (hk' : k < (T_d.fieldTypes n αs' τs' (γs.map some)).length),
          HasType D Δ (hideBase Γ γs) ∅ υs[k] (T_d.fieldTypes n αs' τs' (γs.map some))[k]) := by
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
  have hKΓ₀ : ∀ a, a ∈ (Γ.killSet γs.toFinset).live → a ∈ (hideBase Γ γs).live :=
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
  have hextK : (Γ.killSet γs.toFinset).extend (Ω.update π.pos root').hidden [] =
      (hideBase Γ γs).extend Ω.hidden [] := hh.kill_extend hmemH
  have hreorg : Reorg D Δ (hideBase Γ γs) Ω (Γ.killSet γs.toFinset) (Ω.update π.pos root') :=
    .single (.fold hp hfold h₀.live h₀.notFrozen h₀.unconstrained hw hh.base_kill.symm)
  have hΓh : ∀ a, BC.LftLive (hideBase Γ γs) a →
      BC.LftLive ((hideBase Γ γs).extend Ω.hidden []) a :=
    fun a ha => (BC.LftCtx.extend_nil_live _ _ a).mpr (.inl ha)
  have hτ'v' := BC.Value.AllValidLifetimes_adt.mp hτ'v
  have hαs : ∀ α ∈ αs', BC.LftLiveOpt (hideBase Γ γs) α := by
    intro α hα
    have h := BC.LftLiveOptV_ofOpt.mp (hτ'v'.1 _ (List.mem_map_of_mem hα))
    cases α with
    | none => trivial
    | some a => exact hKΓ₀ a h
  have hτsv : ∀ τ ∈ τs', τ.AllValidLifetimes (hideBase Γ γs) :=
    fun τ hτ => BC.Value.AllValidLifetimes.monoLive hKΓ₀ (hτ'v'.2 τ hτ)
  have hτf_valid : ∀ τ ∈ T_d.fieldTypes n αs' τs' (γs.map some),
      τ.AllValidLifetimes (hideBase Γ γs) := fun τ hτ =>
    BC.TypeDecl.fieldTypes_allLive hD hT hαs hτsv n
      (fun γ hγ => by
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hγ
        exact hγlive a ha) hτ
  have hold := (hwf.bindingsWf (_, root₀) (List.mem_of_getElem? hget)).mutRead hmr
  have hvs : Values.WellFormed D Δ (Env.hctx (hideBase Γ γs) Ω) ∅ υs := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hvs, _⟩ := hold
    exact hvs
  have hty' : ∀ k (hk : k < υs.length)
      (hk' : k < (T_d.fieldTypes n αs' τs' (γs.map some)).length),
      HasType D Δ ((hideBase Γ γs).extend Ω.hidden []) ∅ υs[k]
        (T_d.fieldTypes n αs' τs' (γs.map some))[k] := by
    intro k hk hk'
    have hwk := Values.WellFormed.getElem hvs k hk
    refine BC.Subtype.extend_nil_of_not_mem hD (fun x hx hxl => ?_) (fun x hx hxl => ?_)
      hwk.toBC hwk.toBC_closed
      (BC.TypeDecl.fieldTypes_getElem_closed hD hT
        (BC.Values.LC_iff.mpr fun τ hτ => BC.Value.WellFormed.closed τ (hτs' τ hτ)) k hk')
      (hty k hk hk')
    · exact hhidΓ₀ x hx (hh.base_live.mpr (BC.Value.lifetimes_allLive (hυv k hk) x hxl))
    · exact hhidΓ₀ x hx (BC.Value.lifetimes_allLive (hτf_valid _ (List.getElem_mem hk')) x hxl)
  have hnew := Value.WellFormed.foldNode hD hold hT hlenα hlenτ hγ hnd hτs'
    fun k hk hk' => (hty' k hk hk').mono (Env.extend_le_hctx _ _)
  have hshape : (Value.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs
      none false).toBC.shape =
      (Value.adt T n true none τs υs [] none false).toBC.shape := by
    simp only [Value.toBC, BC.Value.shape]
    congr 1
    refine List.ext_getElem (by simp [hlenτ]) fun j h₁ h₂ => ?_
    simp only [List.getElem_map]
    exact ((hcomp j (by simpa using h₂) (by simpa using h₁)).toShape).symm
  have hval : (Value.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs
      none false).AllValidLifetimes
      ((hideBase Γ γs).extend Ω.hidden []) := by
    have hov := hwf.allLive_of_envRead hr
    have hα' : ∀ α ∈ αs', BC.LftLiveOpt ((hideBase Γ γs).extend Ω.hidden []) α := by
      intro α hα
      have h := hαs α hα
      cases α with
      | none => trivial
      | some a => exact hΓh a h
    refine ⟨hα', fun τ hτ => BC.Value.AllValidLifetimes.monoLive hΓh (hτsv τ hτ),
      BC.Value.AllValidLifetimes_adt.mpr ⟨fun x hx => ?_,
        fun τ hτ => BC.Value.AllValidLifetimes.monoLive hΓh (hτsv τ hτ)⟩, hov.1, hov.2⟩
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp hx
    exact BC.LftLiveOptV_ofOpt.mpr (hα' b hb)
  have hanch : ∀ q ∈ Ω.anchors, q ∈ (Ω.update π.pos root').anchors :=
    hw.anchors_sub hr (List.Subperm.refl _)
  have hanch' : ∀ q ∈ (Ω.update π.pos root').anchors, q ∈ Ω.anchors := fun q hq =>
    (hw.anchors_perm_of_anchorList_eq hr (by simp [Value.anchorList, Value.folds, foldAnchors])).subset hq
  have hlive₀ : ∀ a, a ∈ (hideBase Γ γs).live ∨ a ∈ (Ω.update π.pos root').hidden ↔
      a ∈ (hideBase Γ γs).live ∨ a ∈ Ω.hidden := fun a => by
    rw [← BC.LftCtx.extend_nil_live, ← BC.LftCtx.extend_nil_live, hext₀]
  have hliveK : ∀ a, a ∈ (Γ.killSet γs.toFinset).live ∨ a ∈ (Ω.update π.pos root').hidden ↔
      a ∈ (hideBase Γ γs).live ∨ a ∈ Ω.hidden := fun a => by
    rw [← BC.LftCtx.extend_nil_live, ← BC.LftCtx.extend_nil_live, hextK]
  have hfrK : (hideBase Γ γs).frozen ⊆ (Γ.killSet γs.toFinset).frozen := by
    rw [hh.kill_frozen, hh.base_frozen]
  have hWK : BC.Ctx.Le (Env.hctx (hideBase Γ γs) Ω)
      (Env.hctx (Γ.killSet γs.toFinset) (Ω.update π.pos root')) :=
    Env.hctx_le (by rw [hextK]; exact BC.Ctx.Le.refl _) fun _ _ h _ => .inl (hanch _ h)
  have hwf₀ := hwf.writeAdt hl hmr hur hn hw hc ⟨_, _, _, _, _, _, _, _, _, rfl⟩
    ⟨_, _, _, _, _, _, _, _, _, rfl⟩ (by rw [hext₀]; exact BC.Ctx.Le.refl _) hlive₀ subset_rfl
    hanch hwf.tyVarsWf hnew hshape hval
  have hwf' : Env.WellFormedAndLive D Δ (Γ.killSet γs.toFinset) (Ω.update π.pos root') := by
    have htyK : TyVarCtx.WellFormed D Δ (Γ.killSet γs.toFinset) :=
      (TyVarCtx.WellFormed.extend_nil_iff (fun x hx => hh.not_live_kill hx)).mp hwf.tyVarsWf
    exact hwf.writeAdt hl hmr hur hn hw hc ⟨_, _, _, _, _, _, _, _, _, rfl⟩
      ⟨_, _, _, _, _, _, _, _, _, rfl⟩ (by rw [hextK]; exact BC.Ctx.Le.refl _) hliveK hfrK
      hanch htyK hnew hshape hval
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
      (Env.hctx (Γ.killSet γs.toFinset) (Ω.update π.pos root'))
      (Ω.update π.pos root') := by
    intro b w hw' hb
    rcases hmemb hw' with hw' | ⟨rfl, _⟩
    · exact (hinv.core.anonDroppable hw' hb).mono hWK fun η _ h => by
        rw [Env.hctx_live_mem_iff] at h ⊢; exact (hliveK η).mpr h
    · cases hb
  have hout : Env.OuterFrozen (Γ.killSet γs.toFinset) (Ω.update π.pos root') :=
    (Env.OuterFramesFrozen.write_place hfrz₀ hp hcc hw).toOuterFrozen
      (Env.hctx_frozen_mono_of_sub (fun a ha => by rw [hh.kill_frozen, ← hh.base_frozen]; exact ha)
        (fun a ha => (hmemH a).mpr (.inl ha)) (hw.anchors_sub hr (List.Subperm.refl _)))
  have hcc' : (Ω.update π.pos root').ClosedCycles := by
    apply Env.ClosedCycles.of_roots
    intro i v hlv
    by_cases hi : i = π.pos
    · subst hi
      rw [Env.lookup_update_self hl] at hlv
      cases hlv
      exact (hcc.root hl).write_sameShape hrd hwr rfl hc
    · rw [Env.lookup_update_ne (Ne.symm hi)] at hlv
      exact hcc.root hlv
  have hbd : (Ω.update π.pos root').BorrowDepAcyclic := by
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
      hinv.borrowDepAcyclic hd
  -- the lifetimes BC sees in the named bindings avoid the hidden lifetimes
  have hnv_lft : ∀ a ∈ (Value.adt T n false (some (αs', .adt T (αs'.map BC.LftVar.ofOpt) τs')) τs' υs γs
      none false).toBC.lifetimes,
      a ∈ (Γ.killSet γs.toFinset).live := by
    intro a ha
    simp only [Value.toBC] at ha
    rw [bind_pure_ofOpt] at ha
    exact BC.Value.lifetimes_allLive hτ'v a ha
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
  have hinit : ∀ x w, (BC.Binder.named x, w) ∈ (Ω.update π.pos root').curFrame.bindings →
      ∀ a ∈ w.initLfts, a ∉ γs := by
    have hdvp' : Env.DeadVisiblePinned γs (Ω.update π.pos root') :=
      hdvp.write_opaque hw (fun e => by cases e with | _ => rfl)
        (fun _ _ _ _ _ _ he => by cases he)
    have hle₀ : BC.Ctx.Le (Env.hctx (hideBase Γ γs) (Ω.update π.pos root'))
        (Env.hctx (hideBase Γ γs) Ω) :=
      Env.hctx_le (by rw [hext₀]; exact BC.Ctx.Le.refl _) fun _ _ h _ => .inl (hanch' _ h)
    exact Env.initLfts_avoid hwf₀ hγlive (fun γ hγ => h₀.unc hγ) hhidΓ₀ hmemH hle₀
      (fun x w hm a ha =>
        (hviewsH x w (Env.mem_bindings_of_mem_curFrame hm) a ha).symm) hdvp'
  have hhw' : Env.HiddenWf (Γ.killSet γs.toFinset) (Ω.update π.pos root') := by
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
  have hpin' : (Ω.update π.pos root').HiddenPinned Γ := by
    have hlive : (hideBase Γ γs).live = Γ.live := Finset.ext fun _ => hh.base_live
    have hpin₀ : Ω.HiddenPinned Γ := fun x v hm =>
      (hinv.hiddenPinned x v hm).trans (Env.prot_congr hlive rfl rfl).subset
    have hP : Env.prot Γ Ω ⊆ Env.prot Γ (Ω.update π.pos root') :=
      Env.prot_mono_of_anchors subset_rfl (hw.anchors_sub hr (List.Subperm.refl _))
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
      exact hP (hpin₀ x w₀ hm₀ (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hah, haI₀⟩))
    · rcases hframe hm' with hm' | hm'
      · exact (hinit x w hm' a haI haγ).elim
      · exact (hγfrz a haγ (hfrz₀ x w hm' (Finset.mem_union_right _ haI))).elim
  have hlinks' : Env.PinnedLinks D Δ (Γ.killSet γs.toFinset) (Ω.update π.pos root') := by
    have hlinks₀ : Env.PinnedLinks D Δ (hideBase Γ γs) Ω := hinv.pinnedLinks
    unfold Env.PinnedLinks at hlinks₀ ⊢
    intro π_b ℓ' a₀ β_c p₀ p' t c hx
    have hx₀ : EnvRead Ω π_b (.pinnedMutBorrow ℓ' a₀ β_c p₀ p' t c) := by
      rcases EnvWrite.keep_read_back hl hmr hw hc hx with ⟨_, he⟩ | hx | ⟨e, S, y, _, _, _, hwy, hy⟩
      · cases he
      · exact hx
      · rw [hwy.mutableSpineHead_eq (by simp)] at hy
        simp [Value.mutableSpineHead] at hy
    obtain ⟨π_l, vis, a_l, f, fs, hml, hle, hty₀⟩ := hlinks₀ π_b ℓ' a₀ β_c p₀ p' t c hx₀
    refine ⟨π_l, vis, a_l, f, fs, ?_, hle.mono hWK, hty₀.mono hWK⟩
    rcases EnvWrite.keep_read_fwd hl hmr hw hc hml with ⟨_, he⟩ | hml | ⟨e, S, y, _, _, _, _, hy⟩
    · cases he
    · exact hml
    · simp [Value.mutableSpineHead] at hy
  have horc : Env.OuterRevealedCovered D Δ (Γ.killSet γs.toFinset) (Ω.update π.pos root') :=
    Env.OuterRevealedCovered.of_outFrames (Ω := Ω) hinv.outerRevealedCovered
      (fun q hq => by rwa [Env.outFrames_bindings_update_of_lt Ω π.pos root' hlt] at hq)
      (by rw [hh.kill_frozen, hh.base_frozen])
      (fun a ha => .inl ((hmemH a).mpr (.inl ha))) hWK
  -- the folded value keeps the fields, and its anchor is `∅`
  have hac' : Env.AnchorsContained (Γ.killSet γs.toFinset) (Ω.update π.pos root') := by
    have hac : Env.AnchorsContained (hideBase Γ γs) Ω := hinv.anchorsContained
    intro b w hm'
    exact (hw.anchorsContained hr (hr.anchorsContained hac) (fun _ h => h) hac b w hm').ctxLe
      (Env.hctx_le (by rw [hextK]; exact BC.Ctx.Le.refl _) fun _ _ h _ =>
        .inl (hw.anchors_sub hr (List.Subperm.refl _) _ h))
  have hvf' : Env.VarPayloadsFrozen (Γ.killSet γs.toFinset)
      (Env.consAnonList [] (Ω.update π.pos root')) := by
    have hvf : Env.VarPayloadsFrozen (hideBase Γ γs) Ω := hinv.varFrozen
    refine (hvf.write hw hmr.var_not_mem fun w hw' => hvf.read hr w ?_).mono
      (by rw [hh.kill_frozen, hh.base_frozen])
    simpa [Call.varPayloads] using hw'
  -- TODO(selfref): stage 7 (WP7c, O3): no live anchor source of the folded environment is in `γ⃗` (P-ζ).
  have hA : ∀ p ∈ (Ω.update π.pos root').anchors, p.1 ∈ Γ.live →
      p.1 ∈ (Γ.killSet γs.toFinset).live := by sorry
  have hpinK : (Ω.update π.pos root').HiddenPinned (Γ.killSet γs.toFinset) := hpin'.killSet hA
  exact ⟨hreorg, Env.SimInvariant.PreFlip.toSimV (hvf := hvf') ⟨⟨hwf', hdrop, hout⟩, hcc', hbd, hhw',
    hpinK, hlinks',
    Env.frozenKillStepsHeld_zero.mpr (hfks hmemH (Env.visiblePath_of_mutable hpos hm hu hn)),
    horc, hac'⟩⟩

end BorrowCheck.LLBCA
