module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.RbHiddenEqInv418
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.VarFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.MembersUnexposedWriteKit248
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorsContained
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PinAlong
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.PinsPending
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterRevealedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Stage7Env
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitOuterWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KillStepTransports
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterAnchPeel
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterNFSynWrite354
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.OuterMbSynWrite367B

/-!
# Reorg-PinDeadMutableBorrow keeps the simulation invariant

Pinning a dead mutable borrow `MB(ℓ, α₀, ∅, τ_(p,0), τ_p, v_c)` writes
`PMB(ℓ, α₀, τ_(p,0), (τ_p | toBC(v_c)), v_c)` at the same path: the node keeps its children, its
BC view (`&∅ mut (τ_p | toBC(v_c))`), its shared core and its hidden lifetimes, and drops its
initial lifetimes from `init_lfts`. This file shows that the step keeps `sim_inv` when the
borrow sits at a pin path of a named binding (`Value.PinAlong`: visible positions, including
below shared loans and conditionals, and fields of folded values), which covers the visible dead
borrows that policy P pins at a hide (`reports/bc3-phase2-design.md` §3.1) and the borrows
pinned inside folded values before they are exposed. It also keeps `sim_inv` with pins pending
(`Env.SimInvariantPending`), for the pins after Reorg-EndLifetimes.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A write through a mutable borrow produces a mutable borrow with the same fields. -/
theorem Write.mutBorrow_target_inv {nv out : Value} {e : PathElem} {S : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (h : Write (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) (e :: S) nv out) :
    ∃ w', out = .mutBorrow ℓ α₀ α τ_p_0 τ_p w' := by
  cases h with
  | derefMutBorrow hv hP hout hinner =>
      injection hv with h1 h2 h3 h4 h5 h6
      subst h1 h2 h3 h4 h5 h6
      exact ⟨_, hout⟩
  | _ => simp_all

/-- A write through a reserved loan keeps its fields. -/
theorem Write.resLoan_target_inv {nv out : Value} {e : PathElem} {S : PathElems}
    {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {w : Value}
    (h : Write (.resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs) (e :: S) nv out) :
    ∃ w', out = .resLoan res ℓ α₀ α τ_p w' vis β₀ β τ_f τs := by
  cases h with
  | resLoan hv hP hout hinner =>
      injection hv with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      subst h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      exact ⟨_, hout⟩
  | _ => simp_all

/-- A write producing a reserved loan writes through a reserved loan with the same fields. -/
theorem Write.resLoan_source_inv {old nv : Value} {e : PathElem} {S : PathElems}
    {res vis : Bool} {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {τs : List BC.Ty} {w' : Value}
    (h : Write old (e :: S) nv (.resLoan res ℓ α₀ α τ_p w' vis β₀ β τ_f τs)) :
    ∃ w, old = .resLoan res ℓ α₀ α τ_p w vis β₀ β τ_f τs := by
  cases h with
  | resLoan hv hP hout hinner =>
      subst hv
      injection hout with h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11
      subst h1 h2 h3 h4 h5 h7 h8 h9 h10 h11
      exact ⟨_, rfl⟩
  | _ => simp_all

/-- **Reads after a write that keeps the children of the written node**, at a mutable path:
    a read of the new environment is the written node, a read of the old environment, or a
    strict ancestor of the written node, which is a container on the mutable spine. -/
theorem EnvWrite.keep_read_back {Ω Ω' : Env} {π ρ : Path} {root ov nv x : Value}
    (hl : Ω.lookup π.pos = some root) (hm : MutRead root π.projs ov)
    (hw : EnvWrite Ω π nv Ω') (hc : ∀ e, ov.childAt e = nv.childAt e)
    (hx : EnvRead Ω' ρ x) :
    (ρ = π ∧ x = nv) ∨ EnvRead Ω ρ x ∨
      (∃ e S y, ρ.pos = π.pos ∧ π.projs = ρ.projs ++ e :: S ∧ EnvRead Ω ρ y ∧
        Write y (e :: S) nv x ∧ y.mutableSpineHead = true) := by
  obtain ⟨hl', hwv, hΩ⟩ := hw
  rename_i v₁ out
  have he : v₁ = root := Option.some.inj (hl'.symm.trans hl)
  subst he hΩ
  obtain ⟨hlx, hrx⟩ := hx
  rename_i r
  by_cases hpos : π.pos = ρ.pos
  · rw [← hpos, Env.lookup_update_self hl] at hlx
    cases hlx
    rcases hwv.read_cases hrx with ⟨_, hs⟩ | ⟨S, hR, hn⟩ | ⟨S, hS, hSne, old, hold, hwo⟩
    · exact .inr (.inl (.base (hpos ▸ hl) hs))
    · cases S with
      | nil =>
          left
          refine ⟨?_, hn.det (.base rfl rfl)⟩
          cases ρ
          cases π
          simp only at hpos hR ⊢
          subst hpos
          simp [hR]
      | cons e S =>
          obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hn
          rw [← hc e] at hce
          refine .inr (.inl (.base (hpos ▸ hl) ?_))
          rw [hR]
          exact hm.toRead.append (Read.cons_iff.mpr ⟨c, hce, hcs⟩)
    · cases S with
      | nil => exact (hSne rfl).elim
      | cons e S =>
          refine .inr (.inr ⟨e, S, old, hpos.symm, hS, .base (hpos ▸ hl) hold, hwo, ?_⟩)
          exact hm.ancestor_head hold ⟨_, hS.symm⟩ (by simp [hS])
  · rw [Env.lookup_update_ne hpos] at hlx
    exact .inr (.inl (.base hlx hrx))

/-- **Reads before a write that keeps the children of the written node**, at a mutable path. -/
theorem EnvWrite.keep_read_fwd {Ω Ω' : Env} {π ρ : Path} {root ov nv x : Value}
    (hl : Ω.lookup π.pos = some root) (hm : MutRead root π.projs ov)
    (hw : EnvWrite Ω π nv Ω') (hc : ∀ e, ov.childAt e = nv.childAt e)
    (hx : EnvRead Ω ρ x) :
    (ρ = π ∧ x = ov) ∨ EnvRead Ω' ρ x ∨
      (∃ e S y, ρ.pos = π.pos ∧ π.projs = ρ.projs ++ e :: S ∧ EnvRead Ω' ρ y ∧
        Write x (e :: S) nv y ∧ x.mutableSpineHead = true) := by
  obtain ⟨hl', hwv, hΩ⟩ := hw
  rename_i v₁ out
  have he : v₁ = root := Option.some.inj (hl'.symm.trans hl)
  subst he hΩ
  obtain ⟨hlx, hrx⟩ := hx
  rename_i r
  by_cases hpos : π.pos = ρ.pos
  · rw [← hpos, hl] at hlx
    cases hlx
    have hl₂ : (Ω.update π.pos out).lookup ρ.pos = some out := hpos ▸ Env.lookup_update_self hl
    by_cases hPR : π.projs <+: ρ.projs
    · obtain ⟨S, hS⟩ := hPR
      rw [← hS] at hrx
      obtain ⟨m, hmr, hms⟩ := hrx.split
      have hme := hmr.det hm.toRead
      subst hme
      cases S with
      | nil =>
          left
          refine ⟨?_, hms.det (.base rfl rfl)⟩
          cases ρ
          cases π
          simp only at hpos hS ⊢
          subst hpos
          simp [← hS]
      | cons e S =>
          obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hms
          rw [hc e] at hce
          refine .inr (.inl (.base hl₂ ?_))
          rw [← hS]
          exact hwv.readback.append (Read.cons_iff.mpr ⟨c, hce, hcs⟩)
    · by_cases hRP : ρ.projs <+: π.projs
      · obtain ⟨S, hS⟩ := hRP
        cases S with
        | nil => exact (hPR (by simp [← hS])).elim
        | cons e S =>
            rw [← hS] at hwv
            obtain ⟨v₁, v₁', hv₁, hw₁, hw₀⟩ := Write.split hwv
            have he := hv₁.det hrx
            subst he
            refine .inr (.inr ⟨e, S, v₁', hpos.symm, hS.symm, .base hl₂ hw₀.readback, hw₁, ?_⟩)
            exact hm.ancestor_head hrx ⟨_, hS⟩ (by simp [← hS])
      · exact .inr (.inl (.base hl₂ ((hwv.read_disjoint_value ⟨hPR, hRP⟩).mpr hrx)))
  · exact .inr (.inl (.base (by rw [Env.lookup_update_ne hpos]; exact hlx) hrx))

/-- The pinned borrow keeps the children of the dead borrow it replaces. -/
theorem pin_childAt {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value} (e : PathElem) :
    (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).childAt e =
      (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c).childAt e := by
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => rfl

/-- **Reorg-PinDeadMutableBorrow keeps `Env.WellFormedAndLive`** along a pin path. -/
theorem Env.WellFormedAndLive.pin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {root : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hl : Ω.lookup π.pos = some root)
    (hm : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hpa : root.PinAlong π.projs)
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) Ω') :
    Env.WellFormedAndLive D Δ Γ Ω' := by
  have hc := pin_childAt (ℓ := ℓ) (α₀ := α₀) (τ_p_0 := τ_p_0) (τ_p := τ_p) (v_c := v_c)
  have hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := .base hl hm
  have hrnew : EnvRead Ω' π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) := hw.read_written
  have hhid : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
  have hE : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    id (EnvWrite.hctx_eq hw hr (by simp [Value.folds]))
  have backLeaf {ρ : Path} {x : Value} (hs : x.pinSpineHead = false)
      (hne : x ≠ .pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) (hx : EnvRead Ω' ρ x) :
      EnvRead Ω ρ x := by
    rcases EnvWrite.keepPin_read_back hl hm hpa hw hc hx with ⟨_, he⟩ | hx | ⟨e, S, y, _, _, _, hwy, hy⟩
    · exact (hne he).elim
    · exact hx
    · rw [← hwy.pinSpineHead_eq (by simp), hy] at hs
      cases hs
  have fwdLeaf {ρ : Path} {x : Value} (hs : x.pinSpineHead = false)
      (hne : x ≠ .mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) (hx : EnvRead Ω ρ x) :
      EnvRead Ω' ρ x := by
    rcases EnvWrite.keepPin_read_fwd hl hm hpa hw hc hx with ⟨_, he⟩ | hx | ⟨e, S, y, _, _, _, _, hy⟩
    · exact (hne he).elim
    · exact hx
    · rw [hy] at hs
      cases hs
  have backMb {ρ : Path} {ℓ' : LoanId} {a₀ : Lifetime} {a : Option Lifetime}
      {p₀ p : BC.Ty} {c : Value} (hx : EnvRead Ω' ρ (.mutBorrow ℓ' a₀ a p₀ p c)) :
      ∃ c', EnvRead Ω ρ (.mutBorrow ℓ' a₀ a p₀ p c') := by
    rcases EnvWrite.keepPin_read_back hl hm hpa hw hc hx with ⟨_, he⟩ | hx | ⟨e, S, y, _, _, hy, hwy, _⟩
    · cases he
    · exact ⟨c, hx⟩
    · obtain ⟨w, rfl, _, _⟩ := Write.cons_inv_mutBorrow hwy
      exact ⟨w, hy⟩
  have fwdMb {ρ : Path} {ℓ' : LoanId} {a₀ : Lifetime} {a : Option Lifetime}
      {p₀ p : BC.Ty} {c : Value} (hx : EnvRead Ω ρ (.mutBorrow ℓ' a₀ a p₀ p c)) :
      (ρ = π ∧ Value.mutBorrow ℓ' a₀ a p₀ p c = .mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) ∨
        ∃ c', EnvRead Ω' ρ (.mutBorrow ℓ' a₀ a p₀ p c') := by
    rcases EnvWrite.keepPin_read_fwd hl hm hpa hw hc hx with he | hx | ⟨e, S, y, _, _, hy, hwy, _⟩
    · exact .inl he
    · exact .inr ⟨c, hx⟩
    · obtain ⟨w, rfl⟩ := Write.mutBorrow_target_inv hwy
      exact .inr ⟨w, hy⟩
  have backRl {ρ : Path} {res vis : Bool} {ℓ' : LoanId} {a₀ b₀ : Lifetime}
      {a b : Option Lifetime} {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
      (hx : EnvRead Ω' ρ (.resLoan res ℓ' a₀ a p c vis b₀ b f ts)) :
      ∃ c', EnvRead Ω ρ (.resLoan res ℓ' a₀ a p c' vis b₀ b f ts) := by
    rcases EnvWrite.keepPin_read_back hl hm hpa hw hc hx with ⟨_, he⟩ | hx | ⟨e, S, y, _, _, hy, hwy, _⟩
    · cases he
    · exact ⟨c, hx⟩
    · obtain ⟨w, rfl⟩ := Write.resLoan_source_inv hwy
      exact ⟨w, hy⟩
  have fwdRl {ρ : Path} {res vis : Bool} {ℓ' : LoanId} {a₀ b₀ : Lifetime}
      {a b : Option Lifetime} {p f : BC.Ty} {ts : List BC.Ty} {c : Value}
      (hx : EnvRead Ω ρ (.resLoan res ℓ' a₀ a p c vis b₀ b f ts)) :
      ∃ c', EnvRead Ω' ρ (.resLoan res ℓ' a₀ a p c' vis b₀ b f ts) := by
    rcases EnvWrite.keepPin_read_fwd hl hm hpa hw hc hx with ⟨_, he⟩ | hx | ⟨e, S, y, _, _, hy, hwy, _⟩
    · cases he
    · exact ⟨c, hx⟩
    · obtain ⟨w, rfl⟩ := Write.resLoan_target_inv hwy
      exact ⟨w, hy⟩
  have backSl {ρ : Path} {vis : Bool} {ℓ' : LoanId} {a : Option Lifetime} {c : Value}
      (hx : EnvRead Ω' ρ (.shrLoan vis ℓ' a c)) :
      ∃ c', EnvRead Ω ρ (.shrLoan vis ℓ' a c') := by
    rcases EnvWrite.keepPin_read_back hl hm hpa hw hc hx with
      ⟨_, he⟩ | hx | ⟨e, S, y, _, _, hy, hwy, _⟩
    · cases he
    · exact ⟨c, hx⟩
    · obtain ⟨w, rfl⟩ := Write.shrLoan_source_inv hwy
      exact ⟨w, hy⟩
  have backIte {ρ : Path} {s : SymbolicId} {b : Bool} {c : Value} {τ₀ τ : BC.Ty}
      (hx : EnvRead Ω' ρ (.ifThenElse s b c τ₀ τ)) :
      ∃ c', EnvRead Ω ρ (.ifThenElse s b c' τ₀ τ) := by
    rcases EnvWrite.keepPin_read_back hl hm hpa hw hc hx with
      ⟨_, he⟩ | hx | ⟨e, S, y, _, _, hy, hwy, _⟩
    · cases he
    · exact ⟨c, hx⟩
    · obtain ⟨w, rfl⟩ := Write.ifThenElse_source_inv hwy
      exact ⟨w, hy⟩
  have fwdSl {ρ : Path} {vis : Bool} {ℓ' : LoanId} {a : Option Lifetime} {v_l : Value}
      {τ₀ : BC.Ty} (hx : EnvRead Ω ρ (.shrLoan vis ℓ' a v_l))
      (hs : SharedSubtypeVT D Δ (Env.hctx Γ Ω) v_l τ₀) :
      ∃ v_l', EnvRead Ω' ρ (.shrLoan vis ℓ' a v_l') ∧
        SharedSubtypeVT D Δ (Env.hctx Γ Ω) v_l' τ₀ := by
    rcases EnvWrite.keepPin_read_fwd hl hm hpa hw hc hx with
      ⟨_, he⟩ | hx' | ⟨e, S, y, hpos, hS, hy, hwy, _⟩
    · cases he
    · exact ⟨v_l, hx', hs⟩
    · cases hwy with
      | shrLoan hv hP hout hinner =>
          injection hv with h1 h2 h3 h4
          subst h1 h2 h3 h4 hout
          injection hP with he hS'
          subst he hS'
          have hread : Read v_l S (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := by
            cases hx with
            | base hlx hrx =>
                rw [hpos, hl] at hlx
                cases hlx
                have h := hm
                rw [hS] at h
                obtain ⟨m, hm₁, hm₂⟩ := h.split
                have := hm₁.det hrx
                subst this
                exact hm₂.after_child rfl
          exact ⟨_, hy, SharedSubtypeVT.pin hs hread hinner⟩
      | _ => simp_all
  have backPmb {ρ : Path} {ℓ' : LoanId} {a₀ : Lifetime} {β_c : Option Lifetime} {p₀ p t : BC.Ty} {c : Value}
      (hx : EnvRead Ω' ρ (.pinnedMutBorrow ℓ' a₀ β_c p₀ p t c)) :
      (ρ = π ∧ Value.pinnedMutBorrow ℓ' a₀ β_c p₀ p t c =
        .pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) ∨
        EnvRead Ω ρ (.pinnedMutBorrow ℓ' a₀ β_c p₀ p t c) := by
    rcases EnvWrite.keepPin_read_back hl hm hpa hw hc hx with he | hx | ⟨e, S, y, _, _, _, hwy, hy⟩
    · exact .inl he
    · exact .inr hx
    · rw [hwy.pinSpineHead_eq (by simp)] at hy
      simp [Value.pinSpineHead] at hy
  have backLoan {ρ : Path} {r : Value} {ℓ' : LoanId}
      (hx : EnvRead Ω' ρ r) (hid : r.loanId = some ℓ') :
      ∃ r₀, EnvRead Ω ρ r₀ ∧ r₀.loanId = some ℓ' := by
    rcases Value.loanId_eq_some_iff.mp hid with ⟨vis, a₀, a, f, fs, rfl⟩ |
      ⟨vis, A, a, f, fs, rfl⟩ | ⟨vis, a, c, rfl⟩ |
      ⟨res, a₀, a, p, c, vis, b₀, b, f, fs, rfl⟩ | ⟨vis, A, b₀, b, f, fs, c, rfl⟩
    · exact ⟨_, backLeaf rfl (by simp) hx, rfl⟩
    · exact ⟨_, backLeaf rfl (by simp) hx, rfl⟩
    · obtain ⟨c₀, hx₀⟩ := backSl hx
      exact ⟨_, hx₀, rfl⟩
    · obtain ⟨c₀, hx₀⟩ := backRl hx
      exact ⟨_, hx₀, rfl⟩
    · exact ⟨_, backLeaf rfl (by simp) hx, rfl⟩
  have backBorrow {ρ : Path} {r : Value} {ℓ' : LoanId}
      (hx : EnvRead Ω' ρ r) (hid : r.mutBorrowId = some ℓ') :
      ∃ r₀, EnvRead Ω ρ r₀ ∧ r₀.mutBorrowId = some ℓ' := by
    rcases Value.mutBorrowId_eq_some_iff.mp hid with ⟨a₀, a, p₀, p, c, rfl⟩ |
      ⟨A, b, p₀, p, c₀, c, v, rfl⟩ | ⟨res, a₀, a, p, ts, b₀, b, f₀, f, rfl⟩ |
      ⟨A, b₀, b, f₀, f, p, ts, rfl⟩ | ⟨a₀, _, p₀, p, c, v, rfl⟩
    · obtain ⟨c₀, hx₀⟩ := backMb hx
      exact ⟨_, hx₀, rfl⟩
    · exact ⟨_, backLeaf rfl (by simp) hx, rfl⟩
    · exact ⟨_, backLeaf rfl (by simp) hx, rfl⟩
    · exact ⟨_, backLeaf rfl (by simp) hx, rfl⟩
    · rcases backPmb hx with ⟨hρ, he⟩ | hx₀
      · injection he with h1
        subst h1
        exact ⟨_, hρ ▸ hr, rfl⟩
      · exact ⟨_, hx₀, rfl⟩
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
          hwf.bindingsWf
          (Value.WellFormed.write_pinAlong hwrite (by simp [Value.toBC])
            (fun _ _ h => h.pin_node hwf.declsWf) hrw hm hpa)
  refine {
    declsWf := hwf.declsWf
    tyVarsWf := hwf.tyVarsWf
    bindingsWf := by rw [hE]; exact hbindings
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
  · rw [hE]
    intro π_l vis ℓ' a₀ a f fs hx
    obtain ⟨π_b, b₀, b, p₀, p, c, hb, hrel⟩ := hwf.mlToMbH (backLeaf rfl (by simp) hx)
    rcases hb with hb | ⟨τ_c, hb⟩
    · rcases fwdMb hb with ⟨hπ, he⟩ | ⟨c', hb'⟩
      · injection he with h1 h2 h3 h4 h5 h6
        subst h1 h2 h3 h4 h5 h6
        exact ⟨π_b, b₀, none, p₀, p, c, .inr ⟨c.toBC, hπ ▸ hrnew⟩, hrel⟩
      · exact ⟨π_b, b₀, b, p₀, p, c', .inl hb', hrel⟩
    · exact ⟨π_b, b₀, b, p₀, p, c, .inr ⟨τ_c, fwdLeaf rfl (by simp) hb⟩, hrel⟩
  · rw [hE]
    intro π_b ℓ' a₀ a p₀ p c hx
    obtain ⟨c₀, hx₀⟩ := backMb hx
    obtain ⟨π_l, vis, b₀, b, f, fs, hl', hrel⟩ := hwf.mbToMlH hx₀
    exact ⟨π_l, vis, b₀, b, f, fs, fwdLeaf rfl (by simp) hl', hrel⟩
  · rw [hE]
    intro π_l vis ℓ' A a f fs hx
    obtain ⟨π_b, b, p₀, p, c₀, c, v, hb, hty⟩ := hwf.cmlToCmbH (backLeaf rfl (by simp) hx)
    exact ⟨π_b, b, p₀, p, c₀, c, v, fwdLeaf rfl (by simp) hb, hty⟩
  · rw [hE]
    intro π_b ℓ' A b p₀ p c₀ c v hx
    obtain ⟨π_l, vis, a, f, fs, hl', hty⟩ := hwf.cmbToCmlH (backLeaf rfl (by simp) hx)
    exact ⟨π_l, vis, a, f, fs, fwdLeaf rfl (by simp) hl', hty⟩
  · rw [hE]
    intro π_l res vis ℓ' a₀ b₀ b a p f fs c hx
    obtain ⟨c₀, hx₀⟩ := backRl hx
    obtain ⟨π_b, res', a', b', p', f₀', f', fs', hb, hp, hf⟩ := hwf.rlToRbH hx₀
    exact ⟨π_b, res', a', b', p', f₀', f', fs', fwdLeaf rfl (by simp) hb, hp, hf⟩
  · rw [hE]
    intro π_b res ℓ' a₀ a b₀ b p f₀ f fs hx
    obtain ⟨π_l, res', vis, a', b', p', f', fs', c, hl', hp, hf⟩ :=
      hwf.rbToRlH (backLeaf rfl (by simp) hx)
    obtain ⟨c', hl''⟩ := fwdRl hl'
    exact ⟨π_l, res', vis, a', b', p', f', fs', c', hl'', hp, hf⟩
  · rw [hE]
    intro π_l vis ℓ' A b₀ b f fs c hx
    obtain ⟨π_b, b', f₀', f', p, fs', hb, hty, hf⟩ := hwf.crlToCrbH (backLeaf rfl (by simp) hx)
    exact ⟨π_b, b', f₀', f', p, fs', fwdLeaf rfl (by simp) hb, hty, hf⟩
  · rw [hE]
    intro π_b ℓ' A b₀ b f₀ f p fs hx
    obtain ⟨π_l, vis, b', f', fs', c, hl', hty, hf⟩ := hwf.crbToCrlH (backLeaf rfl (by simp) hx)
    exact ⟨π_l, vis, b', f', fs', c, fwdLeaf rfl (by simp) hl', hty, hf⟩
  · intro ρ ρ' ℓ' v v' hx hx' hi hi'
    obtain ⟨v₀, hx₀, hi₀⟩ := backLoan hx hi
    obtain ⟨v₁, hx₁, hi₁⟩ := backLoan hx' hi'
    exact hwf.loanUnique hx₀ hx₁ hi₀ hi₁
  · intro ρ ρ' ℓ' v v' hx hx' hi hi'
    obtain ⟨v₀, hx₀, hi₀⟩ := backBorrow hx hi
    obtain ⟨v₁, hx₁, hi₁⟩ := backBorrow hx' hi'
    exact hwf.borrowUnique hx₀ hx₁ hi₀ hi₁
  · rw [hE]
    intro π_b ℓ' a₀ τ₀ a τ hx
    obtain ⟨π_l, vis, β, v_l, hl', hle, hsub⟩ := hwf.sbToSlH (backLeaf rfl (by simp) hx)
    obtain ⟨v_l', hl'', hsub'⟩ := fwdSl hl' hsub
    exact ⟨π_l, vis, β, v_l', hl'', hle, hsub'⟩
  · intro ρ ρ' t lit lit' vis vis' hx hx'
    exact hwf.symbolicAgreement (backLeaf rfl (by simp) hx) (backLeaf rfl (by simp) hx')
  · intro ρ ρ' t lit vis bit v τ₀ τ hx hx'
    obtain ⟨c₀, hx₀⟩ := backIte hx'
    exact hwf.symbolicConditionalAgreement (backLeaf rfl (by simp) hx) hx₀
  · intro ρ ρ' t bit bit' v v' τ₀ τ τ₀' τ' hx hx'
    obtain ⟨c₀, hx₀⟩ := backIte hx
    obtain ⟨c₁, hx₁⟩ := backIte hx'
    exact hwf.conditionalAgreement hx₀ hx₁
  · unfold Env.AllValidLifetimes
    simp only [Value.AllValidLifetimes.hctx_iff]
    rw [hhid]
    cases hw with
    | @base old out hlook hwrite he =>
        cases Option.some.inj (hlook.symm.trans hl)
        subst Ω'
        obtain ⟨q, hq, he⟩ := Option.map_eq_some_iff.mp hl
        obtain ⟨binder, root'⟩ := q
        change root' = root at he
        subst root'
        have hv := hwf.allLive_of_envRead hr
        have hwv := (hwf.bindingsWf (binder, root) (List.mem_of_getElem? hq)).read_at hm
          hwf.declsWf
        obtain ⟨hα₀, -, hp₀, hp, hcv⟩ := hv
        have hτc : v_c.toBC.ValidLifetimes (Γ.extend Ω.hidden []) :=
          toBC_allLive (hwv.2.2.2.1.weak hwf.declsWf) hcv rfl
        exact update_forall (P := Value.AllValidLifetimes (Γ.extend Ω.hidden [])) hq
          (fun r hr => Value.AllValidLifetimes.hctx_iff.mp (hwf.allLive r hr))
          ((Value.AllValidLifetimes.hctx_iff.mp
            (hwf.allLive (binder, root) (List.mem_of_getElem? hq))).write hwrite
            ⟨hα₀, Or.inl rfl, hp₀, hp, hτc, hcv⟩)

/-- A mutable path does not cross a retained cyclic owner. -/
theorem MutRead.cycleFreePath {v r : Value} {P : PathElems} (h : MutRead v P r) :
    v.CycleFreePath P := by
  induction h with
  | base hP _ => subst hP; trivial
  | derefBox hv hP _ ih | derefMutBorrow hv hP _ ih | fakeMutLoan hv hP _ ih
  | resLoan hv hP _ ih | virtualBottom hv hP _ ih =>
      subst hv hP
      exact ⟨trivial, fun c hc => by
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        exact ih⟩
  | fieldTuple hv hget hP _ ih | fieldAdt hv hget hP _ ih =>
      subst hv hP
      exact ⟨trivial, fun c hc => by
        simp only [Value.childAt] at hc
        rw [hget] at hc
        cases hc
        exact ih⟩

private theorem filterMap_set_of_eq {α β : Type} (f : α → Option β) :
    ∀ {l : List α} {i : Nat} {x y : α}, l[i]? = some x → f y = f x →
      (l.set i y).filterMap f = l.filterMap f
  | [], _, _, _, h, _ => by simp at h
  | a :: l, 0, x, y, h, he => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.filterMap_cons, he]
  | a :: l, i + 1, x, y, h, he => by
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, List.filterMap_cons, filterMap_set_of_eq f h he]

/-- Replacing a binding by a value with the same BC view keeps the BC view of the environment. -/
theorem Env.toBC_update_of_toBC {Ω : Env} {i : Nat} {root new : Value}
    (hl : Ω.lookup i = some root) (he : new.toBC = root.toBC) :
    (Ω.update i new).toBC = Ω.toBC := by
  unfold Env.toBC
  cases hcur : Ω.curFrame.bindings[i]? with
  | none => rw [Env.curFrame_bindings_update_of_none Ω i new hcur]
  | some p =>
      obtain ⟨b, w⟩ := p
      have hw : w = root := by
        have h := Env.lookup_of_curFrame (Ω := Ω) (i := i) (v := w)
          (by simp [Env.lookup, hcur])
        exact Option.some.inj (h.symm.trans hl)
      subst hw
      rw [Env.curFrame_bindings_update Ω i new hcur]
      congr 1
      unfold bindingsToBC
      exact filterMap_set_of_eq _ hcur (by cases b with | named | anon => simp [he])

/-- A binding at a position outside the current frame is a binding of an outer frame. -/
theorem Env.mem_outFrames_of_ge {Ω : Env} {i : Nat} {p : BC.Binder × Value}
    (hi : Ω.curFrame.bindings.length ≤ i) (hp : Ω.bindings[i]? = some p) :
    p ∈ Ω.outFrames.bindings := by
  rw [Ω.bindings_eq_curFrame_append, List.getElem?_append_right hi] at hp
  rw [Env.outFrames_bindings]
  exact List.mem_of_getElem? hp

/-- A write strictly below a node keeps the node's own initial lifetimes. -/
theorem Write.ownInitLfts_cons {y nv x : Value} {e : PathElem} {S : PathElems}
    (h : Write y (e :: S) nv x) : x.ownInitLfts = y.ownInitLfts := by
  cases h with
  | base hP _ => cases hP
  | var | derefBox | derefMutBorrow | cyclicMutBorrow | pinnedMutBorrow | virtualMutLoan
    | fakeMutLoan | bot | deadMutBorrow | deadShrBorrow | shrLoan | activatedResBorrow | resLoan | activatedResLoan
    | cyclicResLoan | fieldTuple | fieldAdt | fieldVariants | ifThenElse =>
      simp_all [Value.ownInitLfts]

/-- **Reorg-PinDeadMutableBorrow is simulated, with pins pending**: at a pin path of a named
    binding, pinning a dead mutable borrow whose kill-step holds in `Γ ∪ {hidden(Ω), ∅}` is an
    LLBCα reorganization that keeps `sim_inv` with pins pending and the BC view. The pin makes
    the paths below it invisible: a pending dead mutable borrow there (visible, with a hidden
    initial lifetime) needs the live form of `frozen_kill_steps`, `hnest`. The pinned path is in
    the current frame or invisible (`hloc`): a pin at a visible outer path would make a typed
    container whose content `outer_revealed_covered` does not cover. -/
theorem Env.SimInvariantPending.pinDeadMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hinv : Env.SimInvariantPending D Δ Γ Ω)
    (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hm : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hpa : root.PinAlong π.projs)
    (hsub : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC τ_p)
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) Ω')
    (hloc : π.pos < Ω.curFrame.bindings.length ∨ ¬ root.VisibleAlong π.projs)
    (hnest : ∀ (π_b : Path) (ℓ' : LoanId) (a₀ : Lifetime) (p₀ p : BC.Ty) (w : Value),
      EnvRead Ω π_b (.mutBorrow ℓ' a₀ none p₀ p w) → Ω.VisiblePath π_b → a₀ ∈ Ω.hidden →
        a₀ ∉ Env.prot Γ Ω → HasType D Δ (Env.hctx Γ Ω) ∅ w p) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariantPending D Δ Γ Ω' ∧ Ω'.toBC = Ω.toBC := by
  have hcons : ∀ Ω₀ : Env, Env.consAnonList [] Ω₀ = Ω₀ := fun _ => by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ Ω := hcons Ω ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ Ω := hinv.hiddenWf
  have hlinks : Env.PinnedLinks D Δ Γ Ω := hinv.pinnedLinks
  have hfks : Env.FrozenKillStepsV1 D Δ Γ Ω := hinv.frozenKillSteps
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := .base hl hm
  have hc := pin_childAt (ℓ := ℓ) (α₀ := α₀) (τ_p_0 := τ_p_0) (τ_p := τ_p) (v_c := v_c)
  have hhid : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
  have hE : Env.hctx Γ Ω' = Env.hctx Γ Ω :=
    id (EnvWrite.hctx_eq hw hr (by simp [Value.folds]))
  have hAn : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := hw.anchors_iff_of_folds hr (by simp [Value.folds])
  have hP : Env.prot Γ Ω' = Env.prot Γ Ω := Env.prot_congr_perm rfl hAn
  have hch : ∀ a₀, ∀ η ∈ Env.chain Ω a₀, η ∈ Env.chain Ω' a₀ := fun a₀ η hη => by
    rwa [Env.chain_congr_perm (fun x => by rw [hhid]) (fun p => (hAn p).symm) a₀] at hη
  have hE₀ : Env.hctx Γ (Env.consAnonList [] Ω') = Env.hctx Γ (Env.consAnonList [] Ω) := by
    simpa only [Env.consAnonList_nil] using hE
  have hwf' := hwf.pin hl hm hpa hw
  have hreorg : Reorg D Δ Γ Ω Γ Ω' :=
    .single (.pinDeadMutBorrow hr (BC.Subtype.mono (Env.hctx_le_hctx Γ Ω) hsub) hw rfl)
  have hrnew : EnvRead Ω' π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) := hw.read_written
  have hvf' : Env.VarPayloadsFrozen Γ Ω' := by
    have hvf : Env.VarPayloadsFrozen Γ Ω := hcons Ω ▸ hinv.varFrozen
    exact hvf.write hw hpa.var_not_mem fun w hw' => hvf.read hr w (by
      simpa [Call.varPayloads] using hw')
  have hw₀ := hw
  obtain ⟨hl', hwr, hΩ'⟩ := hw₀
  rename_i root₀ root'
  have hroot : root₀ = root := Option.some.inj (hl'.symm.trans hl)
  subst hroot hΩ'
  have hto : root'.toBC = root₀.toBC := hwr.toBC_congr hm (by simp [Value.toBC])
  have hinit : root'.initLfts ⊆ root₀.initLfts := by
    intro a ha
    have h := hwr.initLfts_subset_new ha
    simpa [Value.initLfts] using h
  have hbind : (Ω.update π.pos root').bindings = Ω.bindings.set π.pos (.named x, root') :=
    Env.bindings_update Ω π.pos root' hget
  have hmem {b : BC.Binder} {v : Value} (h : (b, v) ∈ (Ω.update π.pos root').bindings) :
      (b, v) ∈ Ω.bindings ∨ (b = .named x ∧ v = root') := by
    rw [hbind] at h
    rcases List.mem_or_eq_of_mem_set h with h | h
    · exact .inl h
    · simp only [Prod.mk.injEq] at h
      exact .inr h
  have hmem₀ : (BC.Binder.named x, root₀) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hout' : ∀ ρ : Path,
      ((Ω.update π.pos root').OutsideCurFrame ρ ↔ Ω.OutsideCurFrame ρ) := by
    intro ρ
    unfold Env.OutsideCurFrame
    rw [Env.curFrame_bindings_length_update]
  have hvis : ∀ ρ : Path, (∀ (e : PathElem) (S : PathElems), ρ ≠ π ++ (e :: S)) →
      ((Ω.update π.pos root').VisiblePath ρ ↔ Ω.VisiblePath ρ) :=
    fun ρ hρ => hw.visiblePath_iff ρ hρ
  have hancestor : ∀ {ρ : Path} {e : PathElem} {S : PathElems},
      π.projs = ρ.projs ++ e :: S → ∀ (e' : PathElem) (S' : PathElems), ρ ≠ π ++ (e' :: S') := by
    intro ρ e S hS e' S' he'
    have h := congrArg Path.projs he'
    simp only [Path.append_projs] at h
    rw [h] at hS
    have := congrArg List.length hS
    simp at this
  have horc : Env.OuterRevealedCovered D Δ Γ (Ω.update π.pos root') := by
    have hhid' : ∀ a, a ∈ (Ω.update π.pos root').hidden ↔ a ∈ Ω.hidden := fun a => by
      rw [hhid]
    rcases hloc with hlt | hnv
    · exact hinv.outerRevealedCovered.envWrite_of_lt_hctx hw hlt hhid' hE
    · exact hinv.outerRevealedCovered.swap_hctx hl hm hwr (.inl hnv) (fun e => (hc e).symm)
        (fun e _ => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (by simp [Value.hardInitLfts])
        (by simp [Value.toBC]) hhid' hE
  have hac' : Env.AnchorsContained Γ (Ω.update π.pos root') :=
    Env.AnchorsContained.envWrite hinv.anchorsContained hw hr (fun a => by rw [hhid])
      (List.Subperm.refl _)
      (hr.anchorsContained hinv.anchorsContained) (fun _ h => h)
  have hfks1 : Env.FrozenKillStepsV1 D Δ Γ (Ω.update π.pos root') := by
    -- frozen kill-steps: the pin only makes paths below it invisible, where every borrow was
    -- visible, hence has an initial lifetime that is neither hidden nor unfrozen outside
    unfold Env.FrozenKillStepsV1
    rw [hE, hhid, hP]
    have hπself : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
      intro e S he
      have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
      simp at h'
    have hbelowIFH : ∀ (e : PathElem) (S : PathElems) (a₀ : Lifetime),
        Ω.InsideFoldedHiding (π ++ (e :: S)) a₀ →
        (Ω.update π.pos root').InsideFoldedHiding (π ++ (e :: S)) a₀ := by
      intro e S a₀ h
      rcases Env.InsideFoldedHiding.append_cases hr h with hi | ⟨b, e', S', r, hT, hrb, hf⟩
      · exact ((hw.insideFoldedHiding_iff π hπself).mpr hi).append (e :: S)
      · cases b with
        | nil =>
            obtain ⟨_, _, _, _, _, _, _, _, he, _⟩ := hf
            rw [Read.det hrb (.base rfl rfl)] at he
            cases he
        | cons e₀ b' =>
            obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hrb
            have hrb' : Read (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) (e₀ :: b') r :=
              Read.cons_iff.mpr ⟨c, (hc e₀) ▸ hce, hcs⟩
            rw [hT]
            exact Env.InsideFoldedHiding.of_read hrnew hrb' hf
    have hbelowIFNH : ∀ (e : PathElem) (S : PathElems) (a₀ : Lifetime),
        (Ω.update π.pos root').InsideFoldedNotHiding (π ++ (e :: S)) a₀ →
        Ω.InsideFoldedNotHiding (π ++ (e :: S)) a₀ := by
      intro e S a₀ h
      obtain ⟨⟨ρp, Q⟩, k, S', T, n, αs, τs, υs, ηs, ζ, φ, υ, hpos, hQ, hvf, hrQ, hη, hυ, hvυ⟩ := h
      obtain ⟨πp, πP⟩ := π
      change ρp = πp at hpos
      change πP ++ e :: S = Q ++ PathElem.field k :: S' at hQ
      subst hpos
      rcases List.append_eq_append_iff.mp hQ with ⟨a', hQa, hrest⟩ | ⟨c', hπc, hc'⟩
      · cases a' with
        | nil =>
            simp only [List.append_nil] at hQa
            subst hQa
            have he := EnvRead.det hrQ hrnew
            cases he
        | cons a₀' a'' =>
            simp only [List.cons_append, List.cons.injEq] at hrest
            obtain ⟨rfl, rfl⟩ := hrest
            subst hQa
            exfalso
            have hpv := ((hrnew.visiblePathUpToFolded_append (e :: a'')).mp hvf).2
            obtain ⟨c, hce, -⟩ := Value.visibleAlongUpToFolded_cons.mp hpv
            simp [Value.upToFoldedChildAt] at hce
      · cases c' with
        | nil =>
            simp only [List.append_nil, List.nil_append] at hπc hc'
            subst hπc
            have he := EnvRead.det hrQ hrnew
            cases he
        | cons c₀ c'' =>
            simp only [List.cons_append, List.cons.injEq] at hc'
            obtain ⟨rfl, rfl⟩ := hc'
            subst hπc
            exfalso
            obtain ⟨m, hm', hmr⟩ := EnvRead.split (π₀ := Q) (π₁ := PathElem.field k :: c'') hrnew
            have he := EnvRead.det hm' hrQ
            subst he
            obtain ⟨c, hce, hcr⟩ := Read.cons_iff.mp hmr
            simp only [Value.childAt, hυ, Option.some.injEq] at hce
            subst hce
            have h2 := ((Read.visibleAlong_append hcr (e :: S)).mp hvυ).2
            obtain ⟨_, hvc, _⟩ := Value.visibleAlong_cons.mp h2
            cases e with
            | _ => simp [Value.visibleChildAt] at hvc
    rintro π_b ℓ' a₀ a p₀ p w ⟨hx, hnv, hcond, hfold⟩
    rcases EnvWrite.keepPin_read_back hl hm hpa hw hc hx with ⟨_, he⟩ | hx₀ | ⟨e, S, y, hpos, hS, hy, hwy, _⟩
    · cases he
    · by_cases hbelow : ∃ (e : PathElem) (S : PathElems), π_b = π ++ (e :: S)
      · obtain ⟨e, S, rfl⟩ := hbelow
        by_cases hvis₀ : Ω.VisiblePath (π ++ (e :: S))
        · rcases hcond with hα | ⟨hoc, hfr⟩
          · -- a pending pin below the new one: dead, with the live form of `hnest`
            obtain ⟨hα, hnp⟩ := Finset.mem_sdiff.mp hα
            rw [List.mem_toFinset] at hα
            obtain ⟨-, ℓ₁, q₀, q, w₁, he₁⟩ := hinv.hiddenPinnedPending _ _ hx₀ hvis₀ a₀
              (by simp [Value.ownInitLfts]) hα hnp
            simp only [Value.mutBorrow.injEq] at he₁
            obtain ⟨-, -, rfl, -, -, -⟩ := he₁
            exact ⟨fun _ => hnest _ ℓ' a₀ p₀ p w hx₀ hvis₀ hα hnp, fun hne => absurd rfl hne⟩
          · exfalso
            obtain ⟨y', u, hu, hvu⟩ := hvis₀
            have hu' : u = root₀ := by
              have : Ω.bindings[π.pos]? = some (BC.Binder.named y', u) := hu
              rw [hget] at this
              injection this with h
              injection h with _ h
              exact h.symm
            subst hu'
            have hroot : (BC.Binder.named x, u) ∈ Ω.outFrames.bindings :=
              Env.mem_outFrames_of_ge ((hout' _).mp hoc) hget
            have hfrz := (hinv.core.outerFrozen : Env.OuterFrozen Γ Ω) x u hroot
            cases hx₀ with
            | base hlx hrx =>
                change Ω.lookup π.pos = some _ at hlx
                change Read _ (π.projs ++ e :: S) _ at hrx
                rw [hl] at hlx
                cases hlx
                exact hfr (Finset.union_subset_union subset_rfl (Env.frz_subset_hidden Γ Ω)
                  (hfrz (Finset.mem_union_right _ (hrx.mutBorrow_initLft hvu))))
        · obtain ⟨hn, hs⟩ := hfks _ ℓ' a₀ a p₀ p w ⟨hx₀, hvis₀, hcond.imp_right (fun h =>
            ⟨(hout' _).mp h.1, h.2⟩), fun hi =>
              hfold (hi.transport (hch a₀) fun β h => hbelowIFH e S β h)⟩
          exact ⟨fun hα => hn (hα.imp_right (hbelowIFNH e S a₀)), hs⟩
      · simp only [not_exists] at hbelow
        obtain ⟨hn, hs⟩ := hfks _ ℓ' a₀ a p₀ p w ⟨hx₀, fun h => hnv ((hvis _ hbelow).mpr h),
          hcond.imp_right (fun h => ⟨(hout' _).mp h.1, h.2⟩),
          fun hi => hfold (hi.transport (hch a₀)
            fun β h => (hw.insideFoldedHiding_iff _ hbelow).mpr h)⟩
        exact ⟨fun hα => hn (hα.imp_right (hw.insideFoldedNotHiding_iff _ hbelow).mp), hs⟩
    · obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
      have hρ := hancestor hS
      have hread₀ : Read w₀ S (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := by
        cases hy with
        | base hly hry =>
            rw [hpos, hl] at hly
            cases hly
            have h := hm
            rw [hS] at h
            obtain ⟨m, hm₁, hm₂⟩ := h.split
            have := hm₁.det hry
            subst this
            obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hm₂
            simp only [Value.childAt, Option.some.injEq] at hce
            subst hce
            exact hcs
      have hto₀ : w.toBC = w₀.toBC := hw₀.toBC_congr hread₀ (by simp [Value.toBC])
      obtain ⟨hn₀, hs₀⟩ := hfks _ ℓ' a₀ a p₀ p w₀ ⟨hy, fun h => hnv ((hvis _ hρ).mpr h),
        hcond.imp_right (fun h => ⟨(hout' _).mp h.1, h.2⟩),
        fun hi => hfold (hi.transport (hch a₀)
          fun β h => (hw.insideFoldedHiding_iff _ hρ).mpr h)⟩
      refine ⟨fun ha => ?_, fun ha => ?_⟩
      · unfold HasType
        rw [hto₀]
        exact hn₀ (ha.imp_right (hw.insideFoldedNotHiding_iff _ hρ).mp)
      · unfold HasType
        rw [hto₀]
        exact hs₀ ha
  have hfks2 : Env.FrozenKillStepsHeld2 D Δ Γ 0 (Ω.update π.pos root') := by
    have H : Env.FrozenKillStepsHeld2 D Δ Γ 0 Ω := hinv.frozenKillSteps2.real
    have hPMBrev : ∀ {S : PathElems}, S ≠ [] →
        ¬ (Ω.update π.pos root').RevealablePath (π ++ S) := by
      intro S hS ⟨x', u, hu, hR⟩
      have hrd : Read u π.projs (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) := by
        cases hrnew with
        | base hlx hrx =>
            change (Ω.update π.pos root').bindings[π.pos]? = _ at hu
            simp only [Env.lookup, hu, Option.map_some, Option.some.injEq] at hlx
            subst hlx
            exact hrx
      have h2 := ((hrd.revealableAlong_append S).mp hR).2
      cases S with
      | nil => exact hS rfl
      | cons e S => simp [Value.RevealableAlong] at h2
    refine .of_v1_zero hfks1 (fun π_b ℓ' a₀ a p₀ p w hx hnv hcond hfold hrev => ?_)
      (fun π_b ℓ' a₀ a p₀ p w ⟨hx, hnv, ho, hh, hfr⟩ => ?_)
    · rw [hE]
      rw [hhid, hP] at hcond
      rcases EnvWrite.keepPin_read_back hl hm hpa hw hc hx with
        ⟨_, he⟩ | hx₀ | ⟨e, S, y, hpos, hS, hy, hwy, _⟩
      · cases he
      · by_cases hbelow : ∃ (e : PathElem) (S : PathElems), π_b = π ++ (e :: S)
        · obtain ⟨e, S, rfl⟩ := hbelow
          exact absurd hrev (hPMBrev (List.cons_ne_nil e S))
        · simp only [not_exists] at hbelow
          exact (H.main _ ℓ' a₀ a p₀ p w hx₀ (fun h => hnv ((hvis _ hbelow).mpr h)) (.inl hcond)
            (fun hi => hfold (hi.transport (hch a₀)
              fun β h => (hw.insideFoldedHiding_iff _ hbelow).mpr h))).1
            (.inr (.inr (.inr ⟨(Finset.mem_sdiff.mp hcond).1,
              .inl ((hw.revealablePath_iff _ hbelow).mp hrev)⟩)))
      · obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
        have hρ := hancestor hS
        have hread₀ : Read w₀ S (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := by
          cases hy with
          | base hly hry =>
              rw [hpos, hl] at hly
              cases hly
              have h := hm
              rw [hS] at h
              obtain ⟨m, hm₁, hm₂⟩ := h.split
              have := hm₁.det hry
              subst this
              obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hm₂
              simp only [Value.childAt, Option.some.injEq] at hce
              subst hce
              exact hcs
        have hto₀ : w.toBC = w₀.toBC := hw₀.toBC_congr hread₀ (by simp [Value.toBC])
        have ht := (H.main _ ℓ' a₀ a p₀ p w₀ hy (fun h => hnv ((hvis _ hρ).mpr h)) (.inl hcond)
          (fun hi => hfold (hi.transport (hch a₀)
            fun β h => (hw.insideFoldedHiding_iff _ hρ).mpr h))).1
          (.inr (.inr (.inr ⟨(Finset.mem_sdiff.mp hcond).1,
            .inl ((hw.revealablePath_iff _ hρ).mp hrev)⟩)))
        unfold HasType
        rw [hto₀]
        exact ht
    · rw [hE]
      rcases hfr with ⟨hah, hfr⟩
      rw [hhid] at hh hah
      rcases EnvWrite.keepPin_read_back hl hm hpa hw hc hx with
        ⟨_, he⟩ | hx₀ | ⟨e, S, y, hpos, hS, hy, hwy, _⟩
      · cases he
      · by_cases hbelow : ∃ (e : PathElem) (S : PathElems), π_b = π ++ (e :: S)
        · obtain ⟨e, S, rfl⟩ := hbelow
          by_cases hvis₀ : Ω.VisiblePath (π ++ (e :: S))
          · exfalso
            obtain ⟨y', u, hu, hvu⟩ := hvis₀
            have hu' : u = root₀ := by
              have : Ω.bindings[π.pos]? = some (BC.Binder.named y', u) := hu
              rw [hget] at this
              injection this with h
              injection h with _ h
              exact h.symm
            subst hu'
            have hroot : (BC.Binder.named x, u) ∈ Ω.outFrames.bindings :=
              Env.mem_outFrames_of_ge ((hout' _).mp ho) hget
            have hfrz := (hinv.core.outerFrozen : Env.OuterFrozen Γ Ω) x u hroot
            cases hx₀ with
            | base hlx hrx =>
                change Ω.lookup π.pos = some _ at hlx
                change Read _ (π.projs ++ e :: S) _ at hrx
                rw [hl] at hlx
                cases hlx
                rcases hfr with hfr | hfr
                · have ha : a ∈ u.toBC.lifetimes := Read.toBC_lifetimes_subset hrx hvu
                    (by simp [Value.toBC, BC.Ty.lifetimes])
                  have hfa := hfrz (Finset.mem_union_left _ ha)
                  rcases Finset.mem_union.mp hfa with hg | hz
                  · exact hfr hg
                  · have h : a ∈ Ω.hidden.toFinset ∩ u.toBC.lifetimes :=
                      Finset.mem_inter.mpr ⟨Env.frz_subset_hidden Γ Ω hz, ha⟩
                    rw [hhw.2.2.1 x u hmem₀] at h
                    simp at h
                · rcases Finset.mem_union.mp
                      (hfrz (Finset.mem_union_right _ (hrx.mutBorrow_initLft hvu))) with hg | hz
                  · exact hfr hg
                  · exact hh (Env.frz_subset_hidden Γ Ω hz)
          · exact H.outer _ ℓ' a₀ a p₀ p w ⟨hx₀, hvis₀, (hout' _).mp ho, hh, hah, hfr⟩
        · simp only [not_exists] at hbelow
          exact H.outer _ ℓ' a₀ a p₀ p w ⟨hx₀, fun h => hnv ((hvis _ hbelow).mpr h),
            (hout' _).mp ho, hh, hah, hfr⟩
      · obtain ⟨w₀, rfl, hw₀, rfl⟩ := Write.cons_inv_mutBorrow hwy
        have hρ := hancestor hS
        have hread₀ : Read w₀ S (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := by
          cases hy with
          | base hly hry =>
              rw [hpos, hl] at hly
              cases hly
              have h := hm
              rw [hS] at h
              obtain ⟨m, hm₁, hm₂⟩ := h.split
              have := hm₁.det hry
              subst this
              obtain ⟨c, hce, hcs⟩ := Read.cons_iff.mp hm₂
              simp only [Value.childAt, Option.some.injEq] at hce
              subst hce
              exact hcs
        have hto₀ : w.toBC = w₀.toBC := hw₀.toBC_congr hread₀ (by simp [Value.toBC])
        have ht := H.outer _ ℓ' a₀ a p₀ p w₀ ⟨hy, fun h => hnv ((hvis _ hρ).mpr h),
          (hout' _).mp ho, hh, hah, hfr⟩
        unfold HasType
        rw [hto₀]
        exact ht
  have hup' : Env.UpWf Γ (Ω.update π.pos root') := by
    have hAw := hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds])
    refine hinv.upWf.envWrite hw
      (fun c hc => by rw [hhid]; exact List.mem_toFinset.mp (hinv.upWf.1 c hc).1)
      (fun p hp => (hAw p).mp hp)
      fun x' v' hv' c hc β hle hβ => ?_
    rw [Env.bindings_update Ω π.pos root' hget] at hv'
    rcases List.mem_or_eq_of_mem_set hv' with hv' | heq
    · exact hinv.upWf.2.1 c hc β hle x' v' hv' hβ
    · simp only [Prod.mk.injEq, BC.Binder.named.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      rw [hto] at hβ
      exact hinv.upWf.2.1 c hc β hle x' root₀ (List.mem_of_getElem? hget) hβ
  refine ⟨hreorg, ⟨⟨by simpa [Env.consAnonList] using hwf', ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_, ?_, hfks1,
    horc, hac', by simpa only [hcons] using hvf',
    Env.AnchorsAcyclicW.ofReal (hinv.anchorsAcyclic.real.of_subset fun q hq =>
      (hw.anchors_mem_iff hr (by simp [Value.anchorList, Value.folds]) q).mp hq),
    Env.FrozenKillSteps2W.ofReal hfks2, hup'⟩,
    Env.toBC_update_of_toBC hl hto⟩
  · -- anonymous bindings are untouched
    intro b v hv hb
    rw [hE₀]
    rcases hmem hv with hv | ⟨rfl, _⟩
    · exact hinv.core.anonDroppable hv hb
    · cases hb
  · simp only [Env.consAnonList]
    refine Env.OuterFramesFrozen.toOuterFrozen ?_
      (Env.hctx_frozen_le_of_eq (EnvWrite.hctx_eq hw hr (by simp [Value.folds])))
    exact (by simpa [Env.consAnonList] using hinv.core.outerFrozen.stored :
      Env.OuterFramesFrozen (Env.hctx Γ Ω) Ω).update hl (fun h a ha => by
        rcases Finset.mem_union.mp ha with ha | ha
        · rw [hto] at ha
          exact h (Finset.mem_union_left _ ha)
        · exact h (Finset.mem_union_right _ (hinit ha)))
  · /- `outer_anchor`: the pinned borrow replaces a mutable borrow, which adds no configuration
       (`Value.AnchStoredP_m155I.pin_m160A`) -/
    simp only [Env.consAnonList]
    refine Env.OuterAnchAtP_m160A.toStored ?_
      (Env.hctx_frozen_le_of_eq (EnvWrite.hctx_eq hw hr (by simp [Value.folds])))
    exact (by simpa [Env.consAnonList] using hinv.core.outerAnch.stored :
      Env.OuterAnchAtP_m160A (Env.hctx Γ Ω).frozen Ω).update hl (fun _ _ _ hok =>
        hok.pin_m160A hm hwr)
  · have hcc : Ω.ClosedCycles := hinv.closedCycles
    apply Env.ClosedCycles.of_roots
    intro i v hlv
    by_cases hi : i = π.pos
    · subst hi
      rw [Env.lookup_update_self hl] at hlv
      cases hlv
      exact (hcc.root hl).write_sameShape hm hwr rfl hc
    · rw [Env.lookup_update_ne (Ne.symm hi)] at hlv
      exact hcc.root hlv
  · have hbound : Ω.BorrowBound (fun a b => BorrowDep Ω a b 0) := Env.borrowBound_self Ω
    have hnew : (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c).BorrowBound
        (fun a b => BorrowDep Ω a b 0) := by
      simpa only [Value.BorrowBound] using Env.BorrowBound.read hbound hr
    have hzero : ∀ ℓ', (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c).ZeroBound
        (fun a b => BorrowDep Ω a b 0) ℓ' →
        (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c).ZeroBound
          (fun a b => BorrowDep Ω a b 0) ℓ' := by
      intro ℓ' hz
      simpa only [Value.ZeroBound, Value.zeroLoans] using hz
    intro ℓ' n hd
    exact Env.BorrowBound.acyclic_of_origin (Env.BorrowBound.write hbound hw hr hzero hnew)
      hinv.borrowDepAcyclic hd
  · have h := hhw.writePlace_selfref (w := .lit none ⟨false, .bool true⟩) hr
      (fun r hlr => by rw [hl] at hlr; cases hlr; exact hpa.cycleFreePath) hpa.bot_not_mem hw
      (by simp only [Value.hidden, List.append_nil, List.Perm.refl])
      (fun h => ⟨h, trivial⟩)
      (fun a ha => Or.inr (by simpa [Value.toBC] using ha))
    exact Env.HiddenWf.tail_consAnon h rfl
  · -- pins pending: the pinned borrow contributes no initial lifetime, the paths below it are
    -- invisible, and its ancestors keep their own initial lifetimes
    intro ρ N hx hvisρ a ha hah hnpa
    rw [hhid] at hah
    rw [hP] at hnpa
    rcases EnvWrite.keepPin_read_back hl hm hpa hw hc hx with ⟨_, rfl⟩ | hx₀ |
      ⟨e, S, y, -, hS, hy, hwy, -⟩
    · simp [Value.ownInitLfts] at ha
    · by_cases hbelow : ∃ (e : PathElem) (S : PathElems), ρ = π ++ (e :: S)
      · exfalso
        obtain ⟨e, S, rfl⟩ := hbelow
        have h := ((hrnew.visiblePath_append (e :: S)).mp hvisρ).2
        obtain ⟨c, hce, -⟩ := Value.visibleAlong_cons.mp h
        simp [Value.visibleChildAt] at hce
      · simp only [not_exists] at hbelow
        obtain ⟨hn, hN⟩ := hinv.hiddenPinnedPending ρ N hx₀ ((hvis ρ hbelow).mp hvisρ) a ha hah
          hnpa
        exact ⟨fun h => hn ((hout' ρ).mp h), hN⟩
    · have hρ := hancestor hS
      rw [Write.ownInitLfts_cons hwy] at ha
      obtain ⟨hn, ℓ₁, q₀, q, w₁, rfl⟩ :=
        hinv.hiddenPinnedPending ρ y hy ((hvis ρ hρ).mp hvisρ) a ha hah hnpa
      obtain ⟨w', rfl⟩ := Write.mutBorrow_target_inv hwy
      exact ⟨fun h => hn ((hout' ρ).mp h), ℓ₁, q₀, q, w', rfl⟩
  · -- pinned links: the new pinned borrow takes the link of the dead borrow it replaces
    unfold Env.PinnedLinks
    rw [hE]
    have fwdMl {ρ : Path} {vis : Bool} {ℓ' : LoanId} {a₀ a : Lifetime} {f : BC.Ty}
        {fs : List BC.Ty} (hx : EnvRead Ω ρ (.mutLoan vis ℓ' a₀ a f fs)) :
        EnvRead (Ω.update π.pos root') ρ (.mutLoan vis ℓ' a₀ a f fs) := by
      rcases EnvWrite.keepPin_read_fwd hl hm hpa hw hc hx with ⟨_, he⟩ | hx | ⟨e, S, y, _, _, _, _, hy⟩
      · cases he
      · exact hx
      · simp [Value.pinSpineHead] at hy
    intro π_b ℓ' a₀ β_c p₀ p t c hx
    rcases EnvWrite.keepPin_read_back hl hm hpa hw hc hx with ⟨_, he⟩ | hx | ⟨e, S, y, _, _, _, hwy, hy⟩
    · injection he with h1 h2 h3 h4 h5 h6 h7
      subst h1 h2 h3 h4 h5 h6 h7
      obtain ⟨π_l, vis, a_l₀, a_l, f, fs, hml, heq, hle⟩ := hwf.mbToMlH hr
      subst heq
      exact ⟨π_l, vis, a_l, f, fs, fwdMl hml, hle, .trans hsub hle⟩
    · obtain ⟨π_l, vis, a_l, f, fs, hml, hle, hty⟩ := hlinks π_b ℓ' a₀ β_c p₀ p t c hx
      exact ⟨π_l, vis, a_l, f, fs, fwdMl hml, hle, hty⟩
    · rw [hwy.pinSpineHead_eq (by simp)] at hy
      simp [Value.pinSpineHead] at hy
/-- **Reorg-PinDeadMutableBorrow establishes the conjunct for the new pinned borrow and keeps it
    elsewhere**, when the pinned path has no bottom (the simulation pins along `Value.PinAlong`,
    `Value.PinAlong.bot_not_mem`): `hidden_wf` makes the content's fold anchors hidden
    (`EnvRead.anchorsDead_of_hiddenWf`), and the pinned borrows inside the content are those of
    `Ω`. -/
theorem Env.PmbAnchorsHidden.pinDeadMutBorrow {Γ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (h : Env.PmbAnchorsHidden Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    (hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) Ω')
    (hbot : PathElem.bot ∉ π.projs) : Env.PmbAnchorsHidden Γ Ω' := by
  have hW : Env.hctx Γ Ω' = Env.hctx Γ Ω := hw.hctx_eq hr (by simp [Value.folds])
  have hdead : v_c.AnchorsDead (Env.hctx Γ Ω) := by
    have := EnvRead.anchorsDead_of_hiddenWf (Γ' := Env.hctx Γ Ω) hhw hr hbot
    simpa only [Value.AnchorsDead] using this
  refine h.envWrite hw hr (by rw [hW]) ?_ (fun _ => by simp only [Value.AnchorsDead]; exact id)
  intro Q ℓ' α₀' β' τ_p_0' τ_p' τ_c' u hread hα
  cases Q with
  | nil =>
      have heq := Read.det hread (Read.base rfl rfl)
      injection heq with _ _ _ _ _ _ hu
      subst hu
      exact hdead
  | cons e Q =>
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hread
      cases e with
      | deref =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          cases hr with
          | base hl hr₀ =>
              exact h ⟨π.pos, π.projs ++ .deref :: Q⟩ ℓ' α₀' β' τ_p_0' τ_p' τ_c' u
                (.base hl (hr₀.append (Read.derefMutBorrow rfl rfl hrc))) hα
      | var | loan | bot | cycle | field _ | ifThenElse => simp [Value.childAt] at hc

/-- **F‴ₕ across a rewrite of a node of a named binding keeping its children and its BC view**
    (round m203A, plan K3 of `reports/bc3-wC-m193.md`; the pin of a dead borrow): a subject of the
    target is a borrow of the source at the same position with a content of the same BC view
    (`Value.OuterBackL.ofNode`'s argument), its hiding folds kept forward
    (`Write.insideFoldedHidingIn_fwd_node`). If that source position is visible, `hidden_pinned`
    protects its initial lifetime (`Env.HiddenPinned.prot_of_visible`) and it is no subject; else
    it is a source subject. No visibility hypothesis on the rewritten node. -/
theorem Env.FksViewHidUnprot_m112D.updateNode_m203A {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {x : String} {root root' old nt : Value} {Q : PathElems}
    (h : Env.FksViewHidUnprot_m112D D Δ Γ Ω) (hpin : Ω.HiddenPinned Γ) (hhw : Env.HiddenWf Γ Ω)
    (hget : Ω.bindings[i]? = some (.named x, root))
    (hW : Write root Q nt root') (hr : Read root Q old)
    (hch : ∀ e, nt.childAt e = old.childAt e) (hbc : nt.toBC = old.toBC)
    (hnt : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hold : ∀ T n αs τs υs ηs ζ φ, old ≠ .adt T n false αs τs υs ηs ζ φ)
    (hH : ∀ a, a ∈ (Ω.update i root').hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i root').anchors ↔ p ∈ Ω.anchors) :
    Env.FksViewHidUnprot_m112D D Δ Γ (Ω.update i root') := by
  have hK : Env.hctx Γ (Ω.update i root') = Env.hctx Γ Ω := Env.hctx_congr hH hA
  have hC : Env.chain (Ω.update i root') = Env.chain Ω :=
    funext fun a => Env.chain_congr_perm hH hA a
  have hPr : Env.prot Γ (Ω.update i root') = Env.prot Γ Ω := Env.prot_congr_perm rfl hA
  have hbind := Env.bindings_update Ω i root' hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hgeti : (Ω.update i root').bindings[i]? = some (.named x, root') := by
    rw [hbind, List.getElem?_set_self hlt]
  intro π_b ℓ α₀ a τ_p_0 τ_p w' hrd hvis hne hcase
  rw [hK]
  obtain ⟨k, S⟩ := π_b
  obtain ⟨b', u', hb', hrd'⟩ := EnvRead.iff_bindings.mp hrd
  by_cases hki : k = i
  · subst hki
    have hb'' : (Ω.update k root').bindings[k]? = some (b', u') := hb'
    rw [hgeti] at hb''
    obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb'')
    have hrd'' : Read root' S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') := hrd'
    /- the source borrow at the same position, its content of the same BC view -/
    have key : ∃ w, Read root S (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧
        ∀ τ, HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w τ →
          HasType D Δ ((Env.hctx Γ Ω).killOpt (some a)) ∅ w' τ := by
      by_cases hS : ∀ T, S ≠ Q ++ T
      · obtain ⟨r, hrd0, hrel⟩ := hW.read_back_nonext hr hS hrd''
        have hrel' : Value.WrapRel nt old r _ :=
          hrel.imp id fun ⟨T, _, hw, hrT⟩ => ⟨T, hw, hrT⟩
        obtain ⟨w, rfl, hw⟩ := hrel'.mutBorrow_back hnt rfl
        refine ⟨w, hrd0, fun τ ht => ?_⟩
        unfold HasType at ht ⊢
        rw [hw.toBC_eq hbc]
        exact ht
      · push Not at hS
        obtain ⟨T, rfl⟩ := hS
        obtain ⟨m, hm, hmT⟩ := Read.split hrd''
        obtain rfl := Read.det hm hW.readback
        cases T with
        | nil =>
            cases Read.det hmT (.base rfl rfl)
            exact absurd rfl (hnt _ _ _ _ _ _)
        | cons e T =>
            obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hmT
            exact ⟨w', hr.append (Read.cons_iff.mpr ⟨c, (hch e).symm.trans hc, hcT⟩),
              fun _ ht => ht⟩
    obtain ⟨w, hrd0, htr⟩ := key
    have hr0 : EnvRead Ω ⟨k, S⟩ (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) :=
      EnvRead.iff_bindings.mpr ⟨_, root, hget, hrd0⟩
    have hfold_fwd : ∀ z, Ω.InsideFoldedHidingChain ⟨k, S⟩ z →
        (Ω.update k root').InsideFoldedHidingChain ⟨k, S⟩ z := fun z hi => by
      obtain ⟨b₀, v₀, hb₀, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
      have hb₀' : Ω.bindings[k]? = some (b₀, v₀) := hb₀
      rw [hget] at hb₀'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hb₀')
      refine Env.insideFoldedHidingChain_iff_value.mpr ⟨_, root', hgeti, ?_⟩
      rw [hC]
      exact Write.insideFoldedHidingIn_fwd_node hW hr hch hold _ hin
    rcases hcase with ⟨hh, hnp, hf⟩ | ⟨hh, hnp, hf⟩
    · rw [hPr] at hnp
      have hhl : α₀ ∈ Ω.hidden := (hH α₀).mp (List.mem_toFinset.mp hh)
      have hh₀ : α₀ ∈ Ω.hidden.toFinset := List.mem_toFinset.mpr hhl
      by_cases hv0 : Ω.VisiblePath ⟨k, S⟩
      · exact absurd (hpin.prot_of_visible hr0 hv0 hhl) hnp
      exact htr _ (h ⟨k, S⟩ ℓ α₀ a τ_p_0 τ_p w hr0 hv0 hne
        (.inl ⟨hh₀, hnp, fun hi => hf (hfold_fwd α₀ hi)⟩))
    · rw [hPr] at hnp
      have hhl : a ∈ Ω.hidden := (hH a).mp (List.mem_toFinset.mp hh)
      have hh₀ : a ∈ Ω.hidden.toFinset := List.mem_toFinset.mpr hhl
      by_cases hv0 : Ω.VisiblePath ⟨k, S⟩
      · exfalso
        obtain ⟨y, v, hv, hvv⟩ := hv0
        have hv' : Ω.bindings[k]? = some (.named y, v) := hv
        rw [hget] at hv'
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hv')
        have ha_bc : a ∈ root.toBC.lifetimes :=
          Read.toBC_lifetimes_subset hrd0 hvv (by simp [Value.toBC, BC.Ty.lifetimes])
        have hmem : a ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
          Finset.mem_inter.mpr ⟨hh₀, ha_bc⟩
        rw [hhw.2.2.1 x root (List.mem_of_getElem? hget)] at hmem
        simp at hmem
      exact htr _ (h ⟨k, S⟩ ℓ α₀ a τ_p_0 τ_p w hr0 hv0 hne
        (.inr ⟨hh₀, hnp, fun hi => hf (hfold_fwd a hi)⟩))
  · have hne' : (Ω.update i root').bindings[k]? = Ω.bindings[k]? := by
      rw [hbind, List.getElem?_set_ne (Ne.symm hki)]
    have hb'' : Ω.bindings[k]? = some (b', u') := by
      rw [← hne']
      exact hb'
    have hfold_fwd : ∀ z, Ω.InsideFoldedHidingChain ⟨k, S⟩ z →
        (Ω.update i root').InsideFoldedHidingChain ⟨k, S⟩ z := fun z hi => by
      obtain ⟨b₀, v₀, hb₀, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
      refine Env.insideFoldedHidingChain_iff_value.mpr ⟨b₀, v₀, ?_, ?_⟩
      · exact (show (Ω.update i root').bindings[(⟨k, S⟩ : Path).pos]? = _ from hne').trans hb₀
      · rw [hC]
        exact hin
    refine h ⟨k, S⟩ ℓ α₀ a τ_p_0 τ_p w' (EnvRead.iff_bindings.mpr ⟨b', u', hb'', hrd'⟩)
      (fun ⟨y, v, hv, hvv⟩ => hvis ⟨y, v, hne'.trans hv, hvv⟩) hne ?_
    rcases hcase with ⟨hh, hnp, hf⟩ | ⟨hh, hnp, hf⟩
    · rw [hPr] at hnp
      exact .inl ⟨List.mem_toFinset.mpr ((hH α₀).mp (List.mem_toFinset.mp hh)), hnp,
        fun hi => hf (hfold_fwd α₀ hi)⟩
    · rw [hPr] at hnp
      exact .inr ⟨List.mem_toFinset.mpr ((hH a).mp (List.mem_toFinset.mp hh)), hnp,
        fun hi => hf (hfold_fwd a hi)⟩

/-- **Reorg-PinDeadMutableBorrow is simulated**: at a pin path of a named binding, pinning a dead
    mutable borrow whose kill-step holds in `Γ ∪ {hidden(Ω), ∅}`, in the current frame or at an
    invisible path, is an LLBCα reorganization that keeps `sim_inv` and the BC view. -/
theorem Env.SimInvariant.pinDeadMutBorrow {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} {π : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hinv : Env.SimInvariant D Δ Γ [] Ω)
    (hget : Ω.bindings[π.pos]? = some (.named x, root))
    (hm : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hpa : root.PinAlong π.projs)
    (hsub : BC.Subtype D Δ.toBC (Env.hctx Γ Ω) ∅ v_c.toBC τ_p)
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) Ω')
    (hloc : π.pos < Ω.curFrame.bindings.length ∨ ¬ root.VisibleAlong π.projs) :
    Reorg D Δ Γ Ω Γ Ω' ∧ Env.SimInvariant D Δ Γ [] Ω' ∧ Ω'.toBC = Ω.toBC := by
  have hpin : Ω.HiddenPinned Γ := hinv.hiddenPinned
  obtain ⟨hreorg, hinv', hto⟩ := hinv.toPending.pinDeadMutBorrow hget hm hpa hsub hw hloc
    (fun _ _ _ _ _ _ hr hv ha hnp => absurd (hpin.prot_of_visible hr hv ha) hnp)
  have hl₀ : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hr₀ : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := .base hl₀ hm
  /- `pmb_anchors_hidden` is established for the new pinned borrow
     (`Env.PmbAnchorsHidden.pinDeadMutBorrow`), and `phi_fold_exists` is kept: the pinned borrow has
     the content of the dead one. `outer_prot_forms` from the source's `dead_forms_outer`
     (`Env.OuterProtForms.ofNode`). -/
  have hφ : Env.PhiFoldExists Ω := hinv.phiFoldExists
  have hφc : v_c.PhiFoldExists :=
    (hφ.envRead hr₀).read (Read.derefMutBorrow rfl rfl (.base rfl rfl))
  have hnt : (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c).PhiFoldExists := by
    intro Q T n cons hdr τs vs ηs ζ hq
    cases Q with
    | nil => cases Read.det hq (.base rfl rfl)
    | cons e Q =>
        obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hq
        cases e with
        | deref =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact hφc Q T n cons hdr τs vs ηs ζ hrc
        | var | loan | bot | cycle | field _ | ifThenElse => simp [Value.childAt] at hc
  have hk : Env.SimKitB D Δ Γ Ω' :=
    ⟨Env.PmbAnchorsHidden.pinDeadMutBorrow
        (by simpa only [Env.consAnonList_nil] using hinv.pmbAnchorsHidden)
        (by simpa only [Env.consAnonList_nil] using hinv.hiddenWf) hr₀ hw hpa.bot_not_mem,
      hφ.envWrite hw hnt⟩
  have hdo : Env.OuterProtForms D Δ Γ Ω' :=
    Env.OuterProtForms.ofNode (by simpa only [Env.consAnonList_nil] using hinv.deadFormsOuter)
      hw hr₀ (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl) (by simp [Value.toBC])
      (fun _ _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ he => by cases he)
      (by simp [Value.hidden]) (by simp [Value.anchorList, Value.folds])
  /- The kill-step fields: in the current frame the outer bindings are kept; at an invisible
     position the pinned node reads back (`Value.OuterBackL.ofNode`): the positions below it were
     already invisible. -/
  have hks : Env.SimKitKS D Δ Γ [] Ω' := by
    have hH₀ : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr₀ (by simp only [Value.hidden])
    have hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := fun a => by rw [hH₀]
    have hA := hw.anchors_iff_of_folds hr₀ (by simp [Value.folds])
    cases hw with
    | @base root₁ root' hl₁ hwv hΩ =>
        subst hΩ
        rw [hl₀] at hl₁
        cases hl₁
        rcases hloc with hcur | hvis
        · exact Env.SimKitKS.of_outerSame hinv (Env.curFrame_bindings_length_update Ω π.pos root')
            (fun j hj => by
              rw [Env.bindings_update Ω π.pos root' hget, List.getElem?_set_ne (by omega)])
            hH hA
        · refine Env.SimKitKS.update_of_backL hinv hget hH hA
            (Value.OuterBackL.ofNode hwv hm (fun e => by
                cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
              (by simp [Value.toBC]) (fun _ _ _ _ _ _ he => by cases he)
              (fun _ _ _ _ _ _ _ _ he => by cases he) fun P hv => ?_)
          by_cases hext : ∃ e S, P = π.projs ++ e :: S
          · obtain ⟨e, S, rfl⟩ := hext
            exact absurd ((Read.visibleAlong_append hm (e :: S)).mp hv).1 hvis
          · exact (Write.visibleAlong_iff hwv P fun e S he => hext ⟨e, S, he⟩).mpr hv
  /- The landing and promise kits (round m16): the pinned node leaves no folded spine, so the
     subjects below it are landed and the borrows below it unexposed
     (`Env.LoansLanded.updateCut_m16`, `Env.PromiseLandedInv.updateCut_m16`; round m98I: their
     stored-clause twins `…Outer.updateCut_m98I`). -/
  have hkits : Env.LoansLandedOuter D Γ (Env.consAnonList [] Ω') ∧
      Env.PromiseLandedOuter D Γ (Env.consAnonList [] Ω') := by
    have hH₀ : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr₀ (by simp only [Value.hidden])
    have hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden := fun a => by rw [hH₀]
    have hA := hw.anchors_iff_of_folds hr₀ (by simp [Value.folds])
    have hxS : ∀ e Y, ¬ (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c).FoldedSpineAlong
        (e :: Y) := fun e Y hs => by
      cases e <;> simp [Value.FoldedSpineAlong] at hs
    have hxl : ∀ a, ¬ (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c).LandSubjectAt [] a :=
      fun a hx => by
        rcases Value.LandSubjectAt.nil_cases hx with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
            ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
        · cases h
        · cases h
        · cases h
        · simp [Value.SoftNode] at h
    have hxH : ¬ (Value.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c).HoldsLiveRes := id
    cases hw with
    | @base root₁ root' hl₁ hwv hΩ =>
        subst hΩ
        rw [hl₀] at hl₁
        cases hl₁
        refine ⟨?_, ?_⟩
        · simpa only [Env.consAnonList_nil] using
            (show Env.LoansLandedOuter D Γ Ω by simpa only [Env.consAnonList_nil] using
              hinv.loansLandedOuter).updateCut_m98I hget hm hwv hxS hxl hxH hH hA
        · simpa only [Env.consAnonList_nil] using
            (show Env.PromiseLandedOuter D Γ Ω by simpa only [Env.consAnonList_nil] using
              hinv.promiseLandedOuter).updateCut_m98I hget hm hwv hxS hxl hxH
              (fun _ _ _ _ _ _ he => by cases he) hH hA
  /- F‴ₕ (round m203A, plan K3): the pinned node keeps the children and the BC view; a borrow
     that was visible is protected (`Env.FksViewHidUnprot_m112D.updateNode_m203A`). No row
     `Env.SimKitOpen.fksVA`. -/
  have hfvaP : Env.FksViewHidUnprot_m112D D Δ Γ (Env.consAnonList [] Ω') := by
    have hH₀ : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr₀ (by simp only [Value.hidden])
    have hA := hw.anchors_iff_of_folds hr₀ (by simp [Value.folds])
    cases hw with
    | @base root₁ root' hl₁ hwv hΩ =>
        subst hΩ
        rw [hl₀] at hl₁
        cases hl₁
        rw [Env.consAnonList_nil]
        exact (show Env.FksViewHidUnprot_m112D D Δ Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.fksViewHidUnprot).updateNode_m203A hpin
          (by simpa only [Env.consAnonList_nil] using hinv.hiddenWf) hget hwv hm
          (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
          (by simp [Value.toBC]) (fun _ _ _ _ _ _ he => by cases he)
          (fun _ _ _ _ _ _ _ _ he => by cases he) (fun a => by rw [hH₀]) hA
  /- round m248B (R2 of `reports/bc3-wI-m238.md`): `outer_unexposed` — the pinned node is on no
     folded spine (`Env.MembersUnexposed_m210C.pin_m248B`), at any frame -/
  have houP : Env.MembersUnexposed_m210C D Γ (Env.consAnonList [] Ω') := by
    have hA := hw.anchors_iff_of_folds hr₀ (by simp [Value.folds])
    cases hw with
    | @base root₁ root' hl₁ hwv hΩ =>
        subst hΩ
        rw [hl₀] at hl₁
        cases hl₁
        rw [Env.consAnonList_nil]
        exact (show Env.MembersUnexposed_m210C D Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.outerUnexposed).pin_m248B hget hm hwv hA
  /- round m354A: `outer_nf_syn` — the pinned node is a leaf no folded spine leaves and no landing
     subject (`Env.OuterNFSyn_m349I.leaf_m354A`), at any frame -/
  have hnfP : Env.OuterNFSyn_m349I Γ (Env.consAnonList [] Ω') := by
    have hH₀ : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr₀ (by simp only [Value.hidden])
    have hA := hw.anchors_iff_of_folds hr₀ (by simp [Value.folds])
    cases hw with
    | @base root₁ root' hl₁ hwv hΩ =>
        subst hΩ
        rw [hl₀] at hl₁
        cases hl₁
        rw [Env.consAnonList_nil]
        exact hinv.outerNFSyn_nil_m354A.leaf_m354A hget hm hwv
          (fun e Y hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong] at hs)
          (Value.noSubjA_of_m402A rfl)
          (Env.frz_sub_of_iff_m367B subset_rfl hA)
          (Env.chain_sub_of_iff_m354A (fun a => by rw [hH₀]) hA)
  /- round m367B: `outer_mb_syn` — the pinned node is a leaf no folded spine leaves and no mutable
     borrow (`Env.OuterMbSyn_m353I.leaf_m367B`), at any frame -/
  have hmbP : Env.OuterMbSyn_m353I Γ (Env.consAnonList [] Ω') := by
    have hH₀ : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr₀ (by simp only [Value.hidden])
    have hA := hw.anchors_iff_of_folds hr₀ (by simp [Value.folds])
    cases hw with
    | @base root₁ root' hl₁ hwv hΩ =>
        subst hΩ
        rw [hl₀] at hl₁
        cases hl₁
        rw [Env.consAnonList_nil]
        exact hinv.outerMbSyn_nil_m367B.leaf_m367B hget hm hwv
          (fun e Y hs => by
            cases e with
            | var | deref | loan | cycle | bot | field | ifThenElse =>
                simp [Value.FoldedSpineAlong] at hs)
          (fun _ _ _ _ _ _ he => by cases he)
          (Env.frz_sub_of_iff_m367B subset_rfl hA)
          (Env.chain_sub_of_iff_m354A (fun a => by rw [hH₀]) hA)
  refine ⟨hreorg, hinv'.toSimInvariantBO_m98I ?_ ?_ hk
    ⟨hk.pmbAnchorsHidden, hk.phiFoldExists, hdo⟩ hkits.1 hkits.2 (hks := hks)
    (hfva := hfvaP) (hou := houP) (hnf := hnfP) (hmb := hmbP)
    /- round m418B: `rb_hidden_eq` (the pinned node keeps the dead borrow's content) -/
    (hrb := by
      rw [Env.consAnonList_nil]
      exact hinv.rbNil_m418B.ofNodeNo hw hr₀
        (fun e => by cases e with | var | deref | loan | cycle | bot | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ _ _ _ _ he => by cases he)
        (fun a ha => by rwa [EnvWrite.hidden_eq hw hr₀ (by simp only [Value.hidden])] at ha))
    (hpin2V := by
      rw [Env.consAnonList_nil]
      have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
      have hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := .base hl hm
      have hhid : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
      exact (show Env.CurHiddenPinned2V Γ Ω by
          simpa only [Env.consAnonList_nil] using hinv.curHiddenPinned2V).writeBlocker hw
        (fun _ => by simp [Value.PinBlocks]) (by intros; simp)
        (fun a => by rw [hhid]) (hw.anchors_iff_of_folds hr (by simp [Value.folds]))), hto⟩
  rotate_left
  · have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
    have hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := .base hl hm
    have hhid : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
    exact (show Env.HiddenPinned2 Γ Ω from hinv.hiddenPinned2.real).writeBlocker hw
      (fun _ => by simp [Value.PinBlocks]) (by intros; simp)
      (fun a => by rw [hhid]) (hw.anchors_iff_of_folds hr (by simp [Value.folds]))
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := .base hl hm
  have hhid : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
  have hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors := fun p hp =>
    (hw.anchors_iff_of_folds hr (by simp [Value.folds]) p).mpr hp
  obtain ⟨hl', hwr, hΩ'⟩ := hw
  rename_i root₀ root'
  have hroot : root₀ = root := Option.some.inj (hl'.symm.trans hl)
  subst hroot hΩ'
  have hinit : root'.initLfts ⊆ root₀.initLfts := by
    intro a ha
    have h := hwr.initLfts_subset_new ha
    simpa [Value.initLfts] using h
  refine hpin.transportW (fun a => by rw [hhid]) hA (fun y v hv => ?_)
  rw [Env.bindings_update Ω π.pos root' hget] at hv
  rcases List.mem_or_eq_of_mem_set hv with hv | hv
  · exact ⟨v, hv, subset_rfl⟩
  · simp only [Prod.mk.injEq] at hv
    obtain ⟨hy, rfl⟩ := hv
    injection hy with hy
    subst hy
    exact ⟨root₀, List.mem_of_getElem? hget, hinit⟩

end BorrowCheck.LLBCA
