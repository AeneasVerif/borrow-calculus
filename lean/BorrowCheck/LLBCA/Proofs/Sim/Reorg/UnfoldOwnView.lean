module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLandingKit
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.IteShiftKit
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Invariant

/-!
# The own-view lemma at the plain unfold (round m25, w1)

`reports/bc3-inv-rvar.md` §3 (OV), `reports/bc3-w1-m24.md` §2. After Reorg-Unfold of a folded
value whose fields fit its declared field types exactly (`Value.FieldsFitExact`, the fit always
run before the unfold), a landing subject inside a field `w` that was landed by the folded value's
own typing anchor (the landing walk from the field at its declared type, which is `w.toBC`) is
landed without it (`Value.ownView_m25`): off the folded spine (a `⊥` node on the walk), by an inner
fold's anchor (the walk's `adt` step), or in activated content. The walk is read at `w.toBC` under
the conditional types of the conditional values it passes (`BC.Ty.iteWrap_m25`). One generic walk
serves the landing subjects and the mutable borrows of an exposure (`Value.ownViewExposed_m26`).
Round m27: the walk goes through shared loans, fake mutable loans and conditional values
(`Value.ChainTo_m27`, read at the chain end's view under the wrappers left behind,
`OwnWrap_m27.apply`; `Value.ownViewGenC_m27`, entry `Value.ownViewGenT_m27`). The residues are
only at a hard loan node (`Value.HardNode_m27`: a mutable, cyclic mutable, virtual, reserved or
cyclic reserved loan) at a chain end, explicit hypotheses since round m127I:
`Value.OwnViewLoanLanded_m127I` (a landing subject at or below the node; the former rows
`Env.SimKitOpen.ownViewU2` / `ownViewRRes`) and `Value.OwnViewLoanMB_m127I` (a mutable borrow
strictly below it; the former row `ownViewExposedLoan`). The rows were deleted in round m127I:
since rounds m90I / m98I no reached producer uses these lemmas (the current-frame landing clauses
are derived, the plain unfold transports only the outer clauses). A conditional is never
entered at the other side of a conditional type on the same symbol: the conditionals of a
well-formed value agree on their side (round m26, `Value.IteAgree_m26`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Conditional wrappers -/

theorem flatMap_ofOpt_m25 (αs : List (Option Lifetime)) :
    List.flatMap (fun a => [BC.LftVar.ofOpt a]) αs = αs.map BC.LftVar.ofOpt := by
  induction αs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.map_cons, ih]
    rfl

theorem BC.Ty.iteWrap_m25_eq_of_not_ite {ws : List (SymbolicId × Bool × BC.Ty)} {τ t : BC.Ty}
    (h : t = BC.Ty.iteWrap_m25 ws τ) (ht : ∀ s a b, t ≠ .ifThenElse s a b) : ws = [] ∧ t = τ := by
  cases ws with
  | nil => exact ⟨rfl, h⟩
  | cons x ws =>
      obtain ⟨s, b, o⟩ := x
      cases b with
      | false => exact absurd h (ht _ _ _)
      | true => exact absurd h (ht _ _ _)

theorem BC.Ty.iteWrap_m25_append (ws : List (SymbolicId × Bool × BC.Ty)) (s : SymbolicId)
    (b : Bool) (o τ : BC.Ty) :
    BC.Ty.iteWrap_m25 (ws ++ [(s, b, o)]) τ =
      BC.Ty.iteWrap_m25 ws (BC.Ty.iteWrap_m25 [(s, b, o)] τ) := by
  induction ws with
  | nil => rfl
  | cons x ws ih =>
      obtain ⟨s', b', o'⟩ := x
      cases b' with
      | false => simp [BC.Ty.iteWrap_m25, ih]
      | true => simp [BC.Ty.iteWrap_m25, ih]

theorem Value.toBC_ifThenElse_m25 (s : SymbolicId) (b : Bool) (v : Value) (τ_i_0 τ : BC.Ty) :
    (Value.ifThenElse s b v τ_i_0 τ).toBC = BC.Ty.iteWrap_m25 [(s, b, τ)] v.toBC := by
  cases b with
  | false => simp [Value.toBC, BC.Ty.iteWrap_m25]
  | true => simp [Value.toBC, BC.Ty.iteWrap_m25]

/-! ### Node classes -/

/-- A landing subject at a node is a loan node. -/
theorem Value.LandSubjectAt.loanNode_m25 {w : Value} {a : Lifetime} (h : w.LandSubjectAt [] a) :
    w.LoanNode_m25 := by
  rcases h with ((⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩) |
      ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, -⟩) |
      (⟨ℓ, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr⟩ | ⟨vis, ℓ, Α_c, β, τ_f, τs, v_c, hr⟩)
  · obtain rfl := Read.det hr (.base rfl rfl)
    simp [Value.LoanNode_m25]
  · obtain rfl := Read.det hr (.base rfl rfl)
    simp [Value.LoanNode_m25]
  · obtain rfl := Read.det hr (.base rfl rfl)
    simp [Value.LoanNode_m25]
  · obtain rfl := Read.det hr (.base rfl rfl)
    simp [Value.LoanNode_m25]
  · obtain rfl := Read.det hr (.base rfl rfl)
    simp [Value.LoanNode_m25]

/-- Proof-only (round m25): a node of a structural kind: no loan or conditional child, and a
    view that is no conditional, `⊥`, loan or reserved-loan type. -/
def Value.StructNode_m25 (w : Value) : Prop :=
  w.childAt .loan = none ∧ w.childAt .ifThenElse = none ∧
    (∀ s x y, w.toBC ≠ .ifThenElse s x y) ∧ (∀ A, w.toBC ≠ .bot A) ∧
    (∀ α t, w.toBC ≠ .mutLoan α t) ∧ (∀ α t, w.toBC ≠ .shrLoan α t) ∧
    (∀ α a b c d, w.toBC ≠ .resLoan α a b c d)

/-- **The node classes of the own-view walk.** -/
theorem Value.nodeClass_m25 (w : Value) :
    w.LoanNode_m25 ∨ (∃ α τp β τf c, w = .activatedResBorrow α τp β τf c) ∨
      (∃ α τp τc β τf c, w = .activatedResLoan α τp τc β τf c) ∨
      (∃ f τs t t0, w = .fnPtr f τs t t0) ∨ (∃ s b v t0 t, w = .ifThenElse s b v t0 t) ∨
      (∃ o t, w = .bot o t) ∨ w.StructNode_m25 := by
  cases w with
  | mutLoan | cyclicMutLoan | virtualMutLoan | fakeMutLoan | shrLoan | resLoan
  | cyclicResLoan => exact .inl (by simp [Value.LoanNode_m25])
  | activatedResBorrow => exact .inr (.inl ⟨_, _, _, _, _, rfl⟩)
  | activatedResLoan => exact .inr (.inr (.inl ⟨_, _, _, _, _, _, rfl⟩))
  | fnPtr => exact .inr (.inr (.inr (.inl ⟨_, _, _, _, rfl⟩)))
  | ifThenElse => exact .inr (.inr (.inr (.inr (.inl ⟨_, _, _, _, _, rfl⟩))))
  | bot => exact .inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, rfl⟩)))))
  | lit q l =>
      refine .inr (.inr (.inr (.inr (.inr (.inr ?_)))))
      rcases q with _ | ⟨s, b⟩
      · simp [Value.StructNode_m25, Value.childAt, Value.toBC]
      · cases b with
        | false => simp [Value.StructNode_m25, Value.childAt, Value.toBC]
        | true => simp [Value.StructNode_m25, Value.childAt, Value.toBC]
  | resBorrow r =>
      refine .inr (.inr (.inr (.inr (.inr (.inr ?_)))))
      cases r with
      | false => simp [Value.StructNode_m25, Value.childAt, Value.toBC]
      | true => simp [Value.StructNode_m25, Value.childAt, Value.toBC]
  | adt T n c hd =>
      refine .inr (.inr (.inr (.inr (.inr (.inr ?_)))))
      cases c with
      | true => simp [Value.StructNode_m25, Value.childAt, Value.toBC]
      | false =>
          cases hd with
          | none => simp [Value.StructNode_m25, Value.childAt, Value.toBC]
          | some h =>
              obtain ⟨αs, θ⟩ := h
              simp [Value.StructNode_m25, Value.childAt, Value.toBC]
  | var | tuple | mutBorrow | deadMutBorrow | cyclicMutBorrow | pinnedMutBorrow | shrBorrow
  | deadShrBorrow | cyclicResBorrow | box | variants =>
      exact .inr (.inr (.inr (.inr (.inr (.inr
        (by simp [Value.StructNode_m25, Value.childAt, Value.toBC]))))))

/-- Proof-only (round m25): no folded value without a header below `w` (every folded value of a
    well-formed value has one, `Value.WellFormed`'s `cons = true ↔ αs? = none`). -/
def Value.NoNoneHdr_m25 (w : Value) : Prop :=
  ∀ (R : PathElems) (T : String) (n : Nat) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool),
    ¬ Read w R (.adt T n false none τs vs ηs ζ φ)

theorem Value.NoNoneHdr_m25.child {w c : Value} {e : PathElem} (h : w.NoNoneHdr_m25)
    (hc : w.childAt e = some c) : c.NoNoneHdr_m25 :=
  fun R T n τs vs ηs ζ φ hr => h (e :: R) T n τs vs ηs ζ φ (Read.cons_iff.mpr ⟨c, hc, hr⟩)

/-- A landing subject strictly below a node is one of its child. -/
theorem Value.LandSubjectAt.child_m25 {v c : Value} {e : PathElem} {Y : PathElems}
    {a : Lifetime} (h : v.LandSubjectAt (e :: Y) a) (hc : v.childAt e = some c) :
    c.LandSubjectAt Y a := by
  obtain ⟨n, hr, hn⟩ := Value.LandSubjectAt.split_tuD h
  obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
  rw [hc] at hc'
  cases hc'
  exact Value.LandSubjectAt.of_read_tuD hr' hn

/-- A landing of a child is one of the node. -/
theorem Value.LandedAt.lift_m25 {E : Env} {v c : Value} {e : PathElem} {Y : PathElems}
    {a : Lifetime} (h : c.LandedAt D E Y a) (hc : v.childAt e = some c) :
    v.LandedAt D E (e :: Y) a := by
  simpa using h.under_m18 (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)

/-- A landing subject of a node is the node (a loan) or strictly below it. -/
theorem Value.LandSubjectAt.cases_m25 {v : Value} {P : PathElems} {a : Lifetime}
    (h : v.LandSubjectAt P a) :
    (P = [] ∧ v.LoanNode_m25) ∨ ∃ e Y c, P = e :: Y ∧ v.childAt e = some c := by
  cases P with
  | nil => exact .inl ⟨rfl, h.loanNode_m25⟩
  | cons e Y =>
      obtain ⟨n, hr, -⟩ := Value.LandSubjectAt.split_tuD h
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      exact .inr ⟨e, Y, c, rfl, hc⟩

/-! ### The generic own-view walk (round m26)

The own-view lemma is proved once for any kind of subject (round m26 `Value.OwnViewSubj_m26`,
replaced in round m27 by `Value.OwnViewSubjC_m27`, below): the landing subjects
(`Value.ownView_m25`) and the mutable borrows of an exposure (`Value.ownViewExposed_m26`).
The conditionals of a value agree on their side (`Value.IteAgree_m26`, from `Env.WellFormed`'s
`conditionalAgreement`), so a conditional is never entered at the other side of a conditional type
of the same symbol wrapped by an enclosing conditional (`Value.WsAgree_m26`). -/

/-- Proof-only (round m26): **the own-view landing**: `Value.LandedAt` without its hiding-chain
    disjunct, which the own-view walk never uses. -/
def Value.OwnLanded_m26 (D : BC.DeclCtx) (w : Value) (P : PathElems) : Prop :=
  ¬ w.FoldedSpineAlong P ∨ w.BelowBotD D P ∨ w.InArlArbContent P

theorem Value.OwnLanded_m26.landedAt {E : Env} {w : Value} {P : PathElems} {a : Lifetime}
    (h : w.OwnLanded_m26 D P) : w.LandedAt D E P a := by
  rcases h with h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

/-- An own-view landing of a child is one of the node. -/
theorem Value.OwnLanded_m26.lift {w c : Value} {e : PathElem} {Y : PathElems}
    (h : c.OwnLanded_m26 D Y) (hc : w.childAt e = some c) : w.OwnLanded_m26 D (e :: Y) := by
  have hr : Read w [e] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
  by_cases hR : w.FoldedSpineAlong [e]
  · rcases h with hns | hbb | harl
    · exact .inl fun hs => hns ((Value.FoldedSpineAlong.append_iff_tuD (B := Y) hr).mp hs).2
    · exact .inr (.inl (hbb.under_m18 hr hR))
    · exact .inr (.inr (harl.under_m18 hr))
  · exact .inl fun hs => hR (Value.FoldedSpineAlong.of_append_m18 (B := Y) hs)

/-- Proof-only (round m26): **the conditionals of `w` agree on their side, per symbol** (the
    value-level `Env.WellFormed.conditionalAgreement`). -/
def Value.IteAgree_m26 (w : Value) : Prop :=
  ∀ {P P' : PathElems} {s : SymbolicId} {b b' : Bool} {c c' : Value} {t0 t t0' t' : BC.Ty},
    Read w P (.ifThenElse s b c t0 t) → Read w P' (.ifThenElse s b' c' t0' t') → b = b'

theorem Value.IteAgree_m26.child {w c : Value} {e : PathElem} (h : w.IteAgree_m26)
    (hc : w.childAt e = some c) : c.IteAgree_m26 :=
  fun hr hr' => h (Read.cons_iff.mpr ⟨c, hc, hr⟩) (Read.cons_iff.mpr ⟨c, hc, hr'⟩)

/-- Proof-only (round m26): the conditionals of `w` agree with the sides `ws` records (the
    conditional values enclosing `w` on the own-view walk). -/
def Value.WsAgree_m26 (ws : List (SymbolicId × Bool × BC.Ty)) (w : Value) : Prop :=
  ∀ x ∈ ws, ∀ {P : PathElems} {b : Bool} {c : Value} {t0 t : BC.Ty},
    Read w P (.ifThenElse x.1 b c t0 t) → b = x.2.1

theorem Value.WsAgree_m26.nil (w : Value) : Value.WsAgree_m26 [] w :=
  fun _ hx => absurd hx List.not_mem_nil

theorem Value.WsAgree_m26.tail {x : SymbolicId × Bool × BC.Ty}
    {ws : List (SymbolicId × Bool × BC.Ty)} {w : Value} (h : Value.WsAgree_m26 (x :: ws) w) :
    Value.WsAgree_m26 ws w :=
  fun y hy => h y (List.mem_cons_of_mem _ hy)

theorem Value.WsAgree_m26.child {ws : List (SymbolicId × Bool × BC.Ty)} {w c : Value}
    {e : PathElem} (h : Value.WsAgree_m26 ws w) (hc : w.childAt e = some c) :
    Value.WsAgree_m26 ws c :=
  fun x hx _ _ _ _ _ hr => h x hx (Read.cons_iff.mpr ⟨c, hc, hr⟩)

/-- Entering a conditional records its side. -/
theorem Value.WsAgree_m26.ite {ws : List (SymbolicId × Bool × BC.Ty)} {s : SymbolicId} {b : Bool}
    {c : Value} {t0 t : BC.Ty} (h : Value.WsAgree_m26 ws (.ifThenElse s b c t0 t))
    (hag : (Value.ifThenElse s b c t0 t).IteAgree_m26) :
    Value.WsAgree_m26 (ws ++ [(s, b, t)]) c := by
  have hc : (Value.ifThenElse s b c t0 t).childAt .ifThenElse = some c := rfl
  intro x hx P b' c' t0' t' hr
  rcases List.mem_append.mp hx with hx | hx
  · exact h.child hc x hx hr
  · simp only [List.mem_singleton] at hx
    subst hx
    exact hag (Read.cons_iff.mpr ⟨c, hc, hr⟩) (.base rfl rfl)

/-! ### The own-view walk through shared and fake loans (round m27)

A shared or fake mutable loan's view is its own type-level layer over its content's view
(`Value.toBC`), and a conditional value's view its conditional type over its content's view. So the
own-view walk at such a node may stay at the node while peeling the content's view, or enter the
content at the node's view. `Value.ChainTo_m27 w n`: `n` is reached from `w` through shared loans,
fake mutable loans and conditional values; the walk at `w` is read at
`OwnWrap_m27.apply ls n.toBC`, the view of `n` under the layers `ls` it has left behind
(conditional types recording their side, shared and mutable loan layers). The only residue is a
hard loan node at the end of the chain (`Value.HardNode_m27`). -/

theorem OwnWrap_m27.apply_append (ls ls' : List OwnWrap_m27) (τ : BC.Ty) :
    OwnWrap_m27.apply (ls ++ ls') τ = OwnWrap_m27.apply ls (OwnWrap_m27.apply ls' τ) := by
  induction ls with
  | nil => rfl
  | cons x ls ih =>
      cases x with
      | ite s b o =>
          cases b with
          | false => simp [OwnWrap_m27.apply, ih]
          | true => simp [OwnWrap_m27.apply, ih]
      | shrL α => simp [OwnWrap_m27.apply, ih]
      | mutL α => simp [OwnWrap_m27.apply, ih]

/-- The conditional wrappers of round m25 are wrappers. -/
theorem OwnWrap_m27.apply_iteWrap (ws : List (SymbolicId × Bool × BC.Ty)) (τ : BC.Ty) :
    BC.Ty.iteWrap_m25 ws τ =
      OwnWrap_m27.apply (ws.map fun x => OwnWrap_m27.ite x.1 x.2.1 x.2.2) τ := by
  induction ws with
  | nil => rfl
  | cons x ws ih =>
      obtain ⟨s, b, o⟩ := x
      cases b with
      | false => simp [BC.Ty.iteWrap_m25, OwnWrap_m27.apply, ih]
      | true => simp [BC.Ty.iteWrap_m25, OwnWrap_m27.apply, ih]

/-- Wrappers produce only conditional and loan types. -/
theorem OwnWrap_m27.apply_eq_of_not_wrap {ls : List OwnWrap_m27} {τ t : BC.Ty}
    (h : OwnWrap_m27.apply ls τ = t) (hi : ∀ s x y, t ≠ .ifThenElse s x y)
    (hs : ∀ α x, t ≠ .shrLoan α x) (hm : ∀ α x, t ≠ .mutLoan α x) : ls = [] ∧ τ = t := by
  cases ls with
  | nil => exact ⟨rfl, h⟩
  | cons x ls =>
      exfalso
      cases x with
      | ite s b o =>
          cases b with
          | false => exact hi _ _ _ h.symm
          | true => exact hi _ _ _ h.symm
      | shrL α => exact hs _ _ h.symm
      | mutL α => exact hm _ _ h.symm

/-- Proof-only (round m27): the conditional wrappers of `ls` agree with the conditionals of `w`. -/
def OwnWrap_m27.Agree (ls : List OwnWrap_m27) (w : Value) : Prop :=
  ∀ s b o, OwnWrap_m27.ite s b o ∈ ls → ∀ {P : PathElems} {b' : Bool} {c : Value} {t0 t : BC.Ty},
    Read w P (.ifThenElse s b' c t0 t) → b' = b

theorem OwnWrap_m27.Agree.nil (w : Value) : OwnWrap_m27.Agree [] w :=
  fun _ _ _ hx => absurd hx List.not_mem_nil

theorem OwnWrap_m27.Agree.tail {x : OwnWrap_m27} {ls : List OwnWrap_m27} {w : Value}
    (h : OwnWrap_m27.Agree (x :: ls) w) : OwnWrap_m27.Agree ls w :=
  fun s b o hx => h s b o (List.mem_cons_of_mem _ hx)

theorem OwnWrap_m27.Agree.child {ls : List OwnWrap_m27} {w c : Value} {e : PathElem}
    (h : OwnWrap_m27.Agree ls w) (hc : w.childAt e = some c) : OwnWrap_m27.Agree ls c :=
  fun s b o hx _ _ _ _ _ hr => h s b o hx (Read.cons_iff.mpr ⟨c, hc, hr⟩)

/-- Leaving a loan layer behind records no side. -/
theorem OwnWrap_m27.Agree.snocLoan {ls : List OwnWrap_m27} {c : Value} {x : OwnWrap_m27}
    (h : OwnWrap_m27.Agree ls c) (hx : ∀ s b o, x ≠ .ite s b o) :
    OwnWrap_m27.Agree (ls ++ [x]) c := by
  intro s b o hm
  rcases List.mem_append.mp hm with hm | hm
  · exact h s b o hm
  · simp only [List.mem_singleton] at hm
    exact absurd hm.symm (hx s b o)

/-- Entering a conditional records its side. -/
theorem OwnWrap_m27.Agree.snocIte {ls : List OwnWrap_m27} {s : SymbolicId} {b : Bool}
    {c : Value} {t0 t : BC.Ty} (h : OwnWrap_m27.Agree ls (.ifThenElse s b c t0 t))
    (hag : (Value.ifThenElse s b c t0 t).IteAgree_m26) :
    OwnWrap_m27.Agree (ls ++ [.ite s b t]) c := by
  have hc : (Value.ifThenElse s b c t0 t).childAt .ifThenElse = some c := rfl
  intro s' b' o hm P b'' c' t0' t' hr
  rcases List.mem_append.mp hm with hm | hm
  · exact h.child hc s' b' o hm hr
  · simp only [List.mem_singleton, OwnWrap_m27.ite.injEq] at hm
    obtain ⟨rfl, rfl, rfl⟩ := hm
    exact hag (Read.cons_iff.mpr ⟨c, hc, hr⟩) (.base rfl rfl)

/-- Proof-only (round m27): a chain node (a shared loan, a fake mutable loan or a conditional
    value). -/
def Value.ChainNode_m27 : Value → Prop
  | .shrLoan .. => True
  | .fakeMutLoan .. => True
  | .ifThenElse .. => True
  | _ => False

namespace Value.ChainTo_m27

theorem trans {w n n' : Value} (h : w.ChainTo_m27 n) (h' : n.ChainTo_m27 n') :
    w.ChainTo_m27 n' := by
  induction h with
  | refl => exact h'
  | shr _ ih => exact .shr (ih h')
  | fake _ ih => exact .fake (ih h')
  | ite _ ih => exact .ite (ih h')

theorem read {w n : Value} (h : w.ChainTo_m27 n) : ∃ C, Read w C n := by
  induction h with
  | refl => exact ⟨[], .base rfl rfl⟩
  | shr _ ih =>
      obtain ⟨C, hC⟩ := ih
      exact ⟨.loan :: C, Read.cons_iff.mpr ⟨_, rfl, hC⟩⟩
  | fake _ ih =>
      obtain ⟨C, hC⟩ := ih
      exact ⟨.loan :: C, Read.cons_iff.mpr ⟨_, rfl, hC⟩⟩
  | ite _ ih =>
      obtain ⟨C, hC⟩ := ih
      exact ⟨.ifThenElse :: C, Read.cons_iff.mpr ⟨_, rfl, hC⟩⟩

/-- From a node that is no chain node, the chain is trivial. -/
theorem eq_of_not_node {w n : Value} (h : w.ChainTo_m27 n) (hw : ¬ w.ChainNode_m27) : n = w := by
  cases h with
  | refl => rfl
  | shr => exact absurd trivial hw
  | fake => exact absurd trivial hw
  | ite => exact absurd trivial hw

/-- Proof-only (round m27): an end of a chain the own-view walk handles itself: no hard loan, no
    function pointer, and no invisible shared loan (whose view is its content's). -/
def _root_.BorrowCheck.LLBCA.Value.GoodEnd_m27 (n : Value) : Prop :=
  ¬ n.HardNode_m27 ∧ (∀ f τs t t0, n ≠ .fnPtr f τs t t0) ∧
    ∀ ℓ α m, n ≠ .shrLoan false ℓ α m

/-- An end of a chain may be moved below invisible shared loans, keeping its view. -/
theorem normalize {w : Value} : ∀ {n : Value}, w.ChainTo_m27 n →
    ∃ n', w.ChainTo_m27 n' ∧ n'.toBC = n.toBC ∧ ∀ ℓ α m, n' ≠ .shrLoan false ℓ α m
  | n, h => by
    by_cases hn : ∃ ℓ α m, n = .shrLoan false ℓ α m
    · obtain ⟨ℓ, α, m, rfl⟩ := hn
      obtain ⟨n', h₁, h₂, h₃⟩ := normalize (h.trans (.shr (.refl m)))
      exact ⟨n', h₁, by rw [h₂]; simp [Value.toBC], h₃⟩
    · exact ⟨n, h, rfl, fun ℓ α m he => hn ⟨ℓ, α, m, he⟩⟩
termination_by n => sizeOf n

end Value.ChainTo_m27

/-! #### Views of good chain ends -/

/-- The node classes of a good chain end. -/
theorem Value.GoodEnd_m27.cases {n : Value} (hg : n.GoodEnd_m27) :
    (∃ ℓ α m, n = .shrLoan true ℓ α m) ∨ (∃ α m, n = .fakeMutLoan α m) ∨
      (∃ α τp β τf c, n = .activatedResBorrow α τp β τf c) ∨
      (∃ α τp τc β τf c, n = .activatedResLoan α τp τc β τf c) ∨
      (∃ s b c t0 t, n = .ifThenElse s b c t0 t) ∨ (∃ o t, n = .bot o t) ∨ n.StructNode_m25 := by
  obtain ⟨hh, hf, hs⟩ := hg
  rcases Value.nodeClass_m25 n with hl | hA | hA | ⟨f, τs, t, t0, rfl⟩ | hI | hB | hS
  · cases n with
    | mutLoan | cyclicMutLoan | virtualMutLoan | resLoan | cyclicResLoan =>
        exact (hh trivial).elim
    | shrLoan vis ℓ α m =>
        cases vis with
        | false => exact (hs ℓ α m rfl).elim
        | true => exact .inl ⟨ℓ, α, m, rfl⟩
    | fakeMutLoan α m => exact .inr (.inl ⟨α, m, rfl⟩)
    | _ => exact hl.elim
  · exact .inr (.inr (.inl hA))
  · exact .inr (.inr (.inr (.inl hA)))
  · exact (hf f τs t t0 rfl).elim
  · exact .inr (.inr (.inr (.inr (.inl hI))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl hB)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr hS)))))

theorem Value.GoodEnd_m27.bot {n : Value} {A : BC.Ty} (hg : n.GoodEnd_m27)
    (h : n.toBC = .bot A) : ∃ o, n = .bot o A := by
  rcases hg.cases with ⟨ℓ, α, m, rfl⟩ | ⟨α, m, rfl⟩ | ⟨α, τp, β, τf, c, rfl⟩ |
      ⟨α, τp, τc, β, τf, c, rfl⟩ | ⟨s, b, c, t0, t, rfl⟩ | ⟨o, t, rfl⟩ | hS
  · simp [Value.toBC] at h
  · simp [Value.toBC] at h
  · simp [Value.toBC] at h
  · simp [Value.toBC] at h
  · rw [Value.toBC_ifThenElse_m25] at h
    cases b with
    | false => simp [BC.Ty.iteWrap_m25] at h
    | true => simp [BC.Ty.iteWrap_m25] at h
  · simp only [Value.toBC, BC.Ty.bot.injEq] at h
    exact ⟨o, by rw [h]⟩
  · exact absurd h (hS.2.2.2.1 A)

theorem Value.GoodEnd_m27.ite {n : Value} {s : SymbolicId} {τ₀ τ₁ : BC.Ty} (hg : n.GoodEnd_m27)
    (h : n.toBC = .ifThenElse s τ₀ τ₁) :
    ∃ b c t0 t, n = .ifThenElse s b c t0 t ∧ (if b then τ₀ else τ₁) = c.toBC := by
  rcases hg.cases with ⟨ℓ, α, m, rfl⟩ | ⟨α, m, rfl⟩ | ⟨α, τp, β, τf, c, rfl⟩ |
      ⟨α, τp, τc, β, τf, c, rfl⟩ | ⟨s', b, c, t0, t, rfl⟩ | ⟨o, t, rfl⟩ | hS
  · simp [Value.toBC] at h
  · simp [Value.toBC] at h
  · simp [Value.toBC] at h
  · simp [Value.toBC] at h
  · rw [Value.toBC_ifThenElse_m25] at h
    cases b with
    | false =>
        simp only [BC.Ty.iteWrap_m25, Bool.false_eq_true, if_false, BC.Ty.ifThenElse.injEq] at h
        obtain ⟨rfl, -, h⟩ := h
        exact ⟨false, c, t0, t, rfl, by simp [h]⟩
    | true =>
        simp only [BC.Ty.iteWrap_m25, if_true, BC.Ty.ifThenElse.injEq] at h
        obtain ⟨rfl, h, -⟩ := h
        exact ⟨true, c, t0, t, rfl, by simp [h]⟩
  · simp [Value.toBC] at h
  · exact absurd h (hS.2.2.1 _ _ _)

theorem Value.GoodEnd_m27.mutLoan {n : Value} {α : Option BC.LftVar} {τ : BC.Ty}
    (hg : n.GoodEnd_m27) (h : n.toBC = .mutLoan α τ) :
    ∃ α' m, n = .fakeMutLoan α' m ∧ τ = m.toBC := by
  rcases hg.cases with ⟨ℓ, α', m, rfl⟩ | ⟨α', m, rfl⟩ | ⟨α', τp, β, τf, c, rfl⟩ |
      ⟨α', τp, τc, β, τf, c, rfl⟩ | ⟨s, b, c, t0, t, rfl⟩ | ⟨o, t, rfl⟩ | hS
  · simp [Value.toBC] at h
  · simp only [Value.toBC, BC.Ty.mutLoan.injEq] at h
    exact ⟨α', m, rfl, h.2.symm⟩
  · simp [Value.toBC] at h
  · simp [Value.toBC] at h
  · rw [Value.toBC_ifThenElse_m25] at h
    cases b with
    | false => simp [BC.Ty.iteWrap_m25] at h
    | true => simp [BC.Ty.iteWrap_m25] at h
  · simp [Value.toBC] at h
  · exact absurd h (hS.2.2.2.2.1 _ _)

theorem Value.GoodEnd_m27.shrLoan {n : Value} {α : Option BC.LftVar} {τ : BC.Ty}
    (hg : n.GoodEnd_m27) (h : n.toBC = .shrLoan α τ) :
    ∃ ℓ α' m, n = .shrLoan true ℓ α' m ∧ τ = m.toBC := by
  rcases hg.cases with ⟨ℓ, α', m, rfl⟩ | ⟨α', m, rfl⟩ | ⟨α', τp, β, τf, c, rfl⟩ |
      ⟨α', τp, τc, β, τf, c, rfl⟩ | ⟨s, b, c, t0, t, rfl⟩ | ⟨o, t, rfl⟩ | hS
  · simp only [Value.toBC, BC.Ty.shrLoan.injEq] at h
    exact ⟨ℓ, α', m, rfl, h.2.symm⟩
  · simp [Value.toBC] at h
  · simp [Value.toBC] at h
  · simp [Value.toBC] at h
  · rw [Value.toBC_ifThenElse_m25] at h
    cases b with
    | false => simp [BC.Ty.iteWrap_m25] at h
    | true => simp [BC.Ty.iteWrap_m25] at h
  · simp [Value.toBC] at h
  · exact absurd h (hS.2.2.2.2.2.1 _ _)

theorem Value.GoodEnd_m27.resLoan {n : Value} {α : Option BC.LftVar} {τ_p τ_c : BC.Ty}
    {β : Option BC.LftVar} {τ_f : BC.Ty} (hg : n.GoodEnd_m27)
    (h : n.toBC = .resLoan α τ_p τ_c β τ_f) :
    ∃ α' τp τc β' τf c, n = .activatedResLoan α' τp τc β' τf c := by
  rcases hg.cases with ⟨ℓ, α', m, rfl⟩ | ⟨α', m, rfl⟩ | ⟨α', τp, β', τf, c, rfl⟩ |
      hA | ⟨s, b, c, t0, t, rfl⟩ | ⟨o, t, rfl⟩ | hS
  · simp [Value.toBC] at h
  · simp [Value.toBC] at h
  · simp [Value.toBC] at h
  · exact hA
  · rw [Value.toBC_ifThenElse_m25] at h
    cases b with
    | false => simp [BC.Ty.iteWrap_m25] at h
    | true => simp [BC.Ty.iteWrap_m25] at h
  · simp [Value.toBC] at h
  · exact absurd h (hS.2.2.2.2.2.2 _ _ _ _ _)

/-- `apply` of a conditional wrapper is a conditional type. -/
theorem OwnWrap_m27.apply_ite_cons (s : SymbolicId) (b : Bool) (o : BC.Ty)
    (ls : List OwnWrap_m27) (τ : BC.Ty) :
    ∃ x y, OwnWrap_m27.apply (.ite s b o :: ls) τ = .ifThenElse s x y := by
  cases b with
  | false => exact ⟨_, _, rfl⟩
  | true => exact ⟨_, _, rfl⟩

/-- A conditional value's view, as a wrapper. -/
theorem OwnWrap_m27.toBC_ite (s : SymbolicId) (b : Bool) (c : Value) (t0 t : BC.Ty) :
    (Value.ifThenElse s b c t0 t).toBC = OwnWrap_m27.apply [.ite s b t] c.toBC := by
  rw [Value.toBC_ifThenElse_m25, OwnWrap_m27.apply_iteWrap]
  rfl

/-- Proof-only (round m27): **a kind of subject of the own-view walk through chains**: as the
    round-m26 `Value.OwnViewSubj_m26` (replaced by this structure), except that a subject node is a hard loan node or a mutable borrow,
    and the residue `loan` is asked only at a hard loan node `n` at the end of a chain from the
    walk's node `w` (the walk at `w` read at `n`'s view under wrappers). -/
structure Value.OwnViewSubjC_m27 (D : BC.DeclCtx) (Subj L : Value → PathElems → Prop) :
    Prop where
  child : ∀ {w : Value} {e : PathElem} {Y : PathElems}, Subj w (e :: Y) →
    ∃ c, w.childAt e = some c ∧ Subj c Y
  nil : ∀ {w : Value}, Subj w [] →
    w.HardNode_m27 ∨ ∃ ℓ α₀ α τp0 τp c, w = .mutBorrow ℓ α₀ α τp0 τp c
  inj : ∀ {w : Value} {P : PathElems}, w.OwnLanded_m26 D P → L w P
  lift : ∀ {w c : Value} {e : PathElem} {Y : PathElems}, L c Y → w.childAt e = some c →
    L w (e :: Y)
  loan : ∀ {w n : Value} {τ : BC.Ty} {S S₂ : PathElems} {A : BC.Ty} {ls : List OwnWrap_m27},
    Value.StructAtD D true w τ S (.bot A) → τ = OwnWrap_m27.apply ls n.toBC →
    w.ChainTo_m27 n → n.HardNode_m27 → Subj w (S ++ S₂) → L w (S ++ S₂)

namespace Value.OwnViewSubjC_m27

variable {Subj L : Value → PathElems → Prop}

theorem childOf (K : Value.OwnViewSubjC_m27 D Subj L) {v c : Value} {e : PathElem}
    {Y : PathElems} (h : Subj v (e :: Y)) (hc : v.childAt e = some c) : Subj c Y := by
  obtain ⟨c', hc', hY⟩ := K.child h
  rw [hc] at hc'
  cases hc'
  exact hY

/-- At a node that is neither a hard loan nor a mutable borrow, a subject lies strictly below. -/
theorem below (K : Value.OwnViewSubjC_m27 D Subj L) {v : Value} {P : PathElems}
    (hv : ¬ v.HardNode_m27) (hb : ∀ ℓ α₀ α τp0 τp c, v ≠ .mutBorrow ℓ α₀ α τp0 τp c)
    (h : Subj v P) : ∃ e Y c, P = e :: Y ∧ v.childAt e = some c ∧ Subj c Y := by
  cases P with
  | nil =>
      rcases K.nil h with hl | ⟨ℓ, α₀, α, τp0, τp, c, rfl⟩
      · exact absurd hl hv
      · exact absurd rfl (hb ℓ α₀ α τp0 τp c)
  | cons e Y =>
      obtain ⟨c, hc, hY⟩ := K.child h
      exact ⟨e, Y, c, rfl, hc, hY⟩

/-- A subject in activated content is landed. -/
theorem act (K : Value.OwnViewSubjC_m27 D Subj L) {v : Value} {P : PathElems}
    (hv : (∃ α τp β τf c, v = .activatedResBorrow α τp β τf c) ∨
      (∃ α τp τc β τf c, v = .activatedResLoan α τp τc β τf c))
    (h : Subj v P) : L v P := by
  rcases hv with ⟨α, τp, β, τf, c', rfl⟩ | ⟨α, τp, τc, β, τf, c', rfl⟩
  · obtain ⟨e, Y, c, rfl, hc, -⟩ := K.below (by simp [Value.HardNode_m27])
      (fun _ _ _ _ _ _ he => by cases he) h
    cases e with
    | loan => exact K.inj (.inr (.inr ⟨[], Y, _, rfl, .base rfl rfl, .inl ⟨_, _, _, _, _, rfl⟩⟩))
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  · obtain ⟨e, Y, c, rfl, hc, -⟩ := K.below (by simp [Value.HardNode_m27])
      (fun _ _ _ _ _ _ he => by cases he) h
    cases e with
    | loan =>
        exact K.inj (.inr (.inr ⟨[], Y, _, rfl, .base rfl rfl, .inr ⟨_, _, _, _, _, _, rfl⟩⟩))
    | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- No subject in a function pointer. -/
theorem fnPtr (K : Value.OwnViewSubjC_m27 D Subj L) {f : String} {τs : List BC.Ty}
    {t t0 : BC.Ty} {P : PathElems} (h : Subj (.fnPtr f τs t t0) P) : False := by
  obtain ⟨e, Y, c, -, hc, -⟩ := K.below (by simp [Value.HardNode_m27])
    (fun _ _ _ _ _ _ he => by cases he) h
  cases e with
  | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc

/-- A subject strictly below a `⊥` node is off the folded spine. -/
theorem bot (K : Value.OwnViewSubjC_m27 D Subj L) {o : Option Value} {t : BC.Ty}
    {P : PathElems} (h : Subj (.bot o t) P) : L (.bot o t) P := by
  obtain ⟨e, Y, c, rfl, -, -⟩ := K.below (by simp [Value.HardNode_m27])
    (fun _ _ _ _ _ _ he => by cases he) h
  exact K.inj (.inl (by simp [Value.FoldedSpineAlong]))

/-- A subject below a chain lies below its end (chain nodes are no subjects and have one
    child). -/
theorem liftChain (K : Value.OwnViewSubjC_m27 D Subj L) {w n : Value}
    (hch : w.ChainTo_m27 n) (hn : ∀ {Y : PathElems}, Subj n Y → L n Y) :
    ∀ {P : PathElems}, Subj w P → L w P := by
  induction hch with
  | refl => exact hn
  | @shr vis ℓ α m n' _ ih =>
      intro P h
      obtain ⟨e, Y, c, rfl, hc, hY⟩ := K.below (by simp [Value.HardNode_m27])
        (fun _ _ _ _ _ _ he => by cases he) h
      cases e with
      | loan =>
          have hcm : c = m := by simpa [Value.childAt] using hc.symm
          subst hcm
          exact K.lift (ih hn hY) hc
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @fake α m n' _ ih =>
      intro P h
      obtain ⟨e, Y, c, rfl, hc, hY⟩ := K.below (by simp [Value.HardNode_m27])
        (fun _ _ _ _ _ _ he => by cases he) h
      cases e with
      | loan =>
          have hcm : c = m := by simpa [Value.childAt] using hc.symm
          subst hcm
          exact K.lift (ih hn hY) hc
      | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @ite s b c' t0 t n' _ ih =>
      intro P h
      obtain ⟨e, Y, c, rfl, hc, hY⟩ := K.below (by simp [Value.HardNode_m27])
        (fun _ _ _ _ _ _ he => by cases he) h
      cases e with
      | ifThenElse =>
          have hcm : c = c' := by simpa [Value.childAt] using hc.symm
          subst hcm
          exact K.lift (ih hn hY) hc
      | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc

/-- The dispatch at a chain end: a hard loan is the residue, a function pointer holds no
    subject, and otherwise the end is moved below invisible shared loans. -/
theorem dispatch (K : Value.OwnViewSubjC_m27 D Subj L) {w n : Value} {τ : BC.Ty}
    {S S₂ : PathElems} {A : BC.Ty} {ls : List OwnWrap_m27}
    (h : Value.StructAtD D true w τ S (.bot A)) (hτ : τ = OwnWrap_m27.apply ls n.toBC)
    (hch : w.ChainTo_m27 n) (hsub : Subj w (S ++ S₂))
    (ih : ∀ n', w.ChainTo_m27 n' → n'.GoodEnd_m27 → n'.toBC = n.toBC → L w (S ++ S₂)) :
    L w (S ++ S₂) := by
  obtain ⟨n', hch', he, hs⟩ := hch.normalize
  by_cases hh : n'.HardNode_m27
  · exact K.loan h (by rw [he]; exact hτ) hch' hh hsub
  · by_cases hf : ∃ f τs t t0, n' = .fnPtr f τs t t0
    · obtain ⟨f, τs, t, t0, rfl⟩ := hf
      exact K.liftChain hch' (fun hY => (K.fnPtr hY).elim) hsub
    · exact ih n' hch' ⟨hh, fun f τs t t0 he' => hf ⟨f, τs, t, t0, he'⟩, hs⟩ he

end Value.OwnViewSubjC_m27

/-- **The own-view lemma through chains** (round m27; generalizes and replaces the round-m26
    `Value.ownViewGen_m26`): a
    landing walk of `w` to `⊥`, read at the view of a good end `n` of a chain from `w` under
    wrappers `ls` (whose conditional sides agree with `w`'s conditionals), lands every subject below
    its path. Shared loans, fake mutable loans and conditional values are walked through; the only
    residue is a hard loan node at a chain end (`K.loan`). -/
theorem Value.ownViewGenC_m27 {Subj L : Value → PathElems → Prop}
    (K : Value.OwnViewSubjC_m27 D Subj L) {w : Value} {τ u : BC.Ty} {S : PathElems}
    (h : Value.StructAtD D true w τ S u) :
    ∀ {A : BC.Ty}, u = .bot A → ∀ (ls : List OwnWrap_m27) (n : Value),
      τ = OwnWrap_m27.apply ls n.toBC → w.ChainTo_m27 n → n.GoodEnd_m27 →
      OwnWrap_m27.Agree ls w → w.IteAgree_m26 → w.NoNoneHdr_m25 →
      ∀ {S₂ : PathElems}, Subj w (S ++ S₂) → L w (S ++ S₂) := by
  induction h with
  | @nil v τ =>
      intro A hu ls n hτ hch hg hag' hag hnn S₂ hsub
      subst hu
      obtain ⟨-, he⟩ := OwnWrap_m27.apply_eq_of_not_wrap hτ.symm (fun _ _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      obtain ⟨o, rfl⟩ := hg.bot he
      exact K.liftChain hch (fun hY => K.bot hY) hsub
  | @botBelow v A' P hlt =>
      intro A hu ls n hτ hch hg hag' hag hnn S₂ hsub
      obtain ⟨-, he⟩ := OwnWrap_m27.apply_eq_of_not_wrap hτ.symm (fun _ _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      obtain ⟨o, rfl⟩ := hg.bot he
      exact K.liftChain hch (fun hY => K.bot hY) hsub
  | @tyIte v s τ₀ τ₁ A₀ A₁ P hlt h₀ h₁ ih₀ ih₁ =>
      intro A hu ls n hτ hch hg hag' hag hnn S₂ hsub
      cases ls with
      | cons x ls' =>
          cases x with
          | ite s' b o =>
              cases b with
              | true =>
                  simp only [OwnWrap_m27.apply, if_true, BC.Ty.ifThenElse.injEq] at hτ
                  exact ih₀ hu ls' n hτ.2.1 hch hg hag'.tail hag hnn hsub
              | false =>
                  simp only [OwnWrap_m27.apply, Bool.false_eq_true, if_false,
                    BC.Ty.ifThenElse.injEq] at hτ
                  exact ih₁ rfl ls' n hτ.2.2 hch hg hag'.tail hag hnn hsub
          | shrL α => simp [OwnWrap_m27.apply] at hτ
          | mutL α => simp [OwnWrap_m27.apply] at hτ
      | nil =>
          cases hu
          obtain ⟨b, c, t0, t, rfl, hb⟩ := hg.ite hτ.symm
          have hch' := hch.trans (.ite (.refl c))
          cases b with
          | true =>
              simp only [if_true] at hb
              exact K.dispatch h₀ (ls := []) hb hch' hsub fun n' hn' hg' he' =>
                ih₀ rfl [] n' (by rw [he']; exact hb) hn' hg' (.nil _) hag hnn hsub
          | false =>
              simp only [Bool.false_eq_true, if_false] at hb
              exact K.dispatch h₁ (ls := []) hb hch' hsub fun n' hn' hg' he' =>
                ih₁ rfl [] n' (by rw [he']; exact hb) hn' hg' (.nil _) hag hnn hsub
  | @tyMutLoan v α τ' u P hlt h ih =>
      intro A hu ls n hτ hch hg hag' hag hnn S₂ hsub
      subst hu
      cases ls with
      | cons x ls' =>
          cases x with
          | mutL α' =>
              simp only [OwnWrap_m27.apply, BC.Ty.mutLoan.injEq] at hτ
              exact ih rfl ls' n hτ.2 hch hg hag'.tail hag hnn hsub
          | ite s' b o =>
              obtain ⟨x, y, hxy⟩ := OwnWrap_m27.apply_ite_cons s' b o ls' n.toBC
              rw [hxy] at hτ
              cases hτ
          | shrL α' => simp [OwnWrap_m27.apply] at hτ
      | nil =>
          obtain ⟨α', m, rfl, hm⟩ := hg.mutLoan hτ.symm
          exact K.dispatch h (ls := []) hm (hch.trans (.fake (.refl m))) hsub fun n' hn' hg' he' =>
            ih rfl [] n' (by rw [he']; exact hm) hn' hg' (.nil _) hag hnn hsub
  | @tyShrLoan v α τ' u P hlt h ih =>
      intro A hu ls n hτ hch hg hag' hag hnn S₂ hsub
      subst hu
      cases ls with
      | cons x ls' =>
          cases x with
          | shrL α' =>
              simp only [OwnWrap_m27.apply, BC.Ty.shrLoan.injEq] at hτ
              exact ih rfl ls' n hτ.2 hch hg hag'.tail hag hnn hsub
          | ite s' b o =>
              obtain ⟨x, y, hxy⟩ := OwnWrap_m27.apply_ite_cons s' b o ls' n.toBC
              rw [hxy] at hτ
              cases hτ
          | mutL α' => simp [OwnWrap_m27.apply] at hτ
      | nil =>
          obtain ⟨ℓ, α', m, rfl, hm⟩ := hg.shrLoan hτ.symm
          exact K.dispatch h (ls := []) hm (hch.trans (.shr (.refl m))) hsub fun n' hn' hg' he' =>
            ih rfl [] n' (by rw [he']; exact hm) hn' hg' (.nil _) hag hnn hsub
  | @tyMutLoanE v τ' u P h ih =>
      intro A hu ls n hτ hch hg hag' hag hnn S₂ hsub
      subst hu
      cases ls with
      | cons x ls' =>
          cases x with
          | mutL α' =>
              simp only [OwnWrap_m27.apply, BC.Ty.mutLoan.injEq] at hτ
              exact ih rfl ls' n hτ.2 hch hg hag'.tail hag hnn hsub
          | ite s' b o =>
              obtain ⟨x, y, hxy⟩ := OwnWrap_m27.apply_ite_cons s' b o ls' n.toBC
              rw [hxy] at hτ
              cases hτ
          | shrL α' => simp [OwnWrap_m27.apply] at hτ
      | nil =>
          obtain ⟨α', m, rfl, hm⟩ := hg.mutLoan hτ.symm
          exact K.dispatch h (ls := []) hm (hch.trans (.fake (.refl m))) hsub fun n' hn' hg' he' =>
            ih rfl [] n' (by rw [he']; exact hm) hn' hg' (.nil _) hag hnn hsub
  | @tyShrLoanE v τ' u P h ih =>
      intro A hu ls n hτ hch hg hag' hag hnn S₂ hsub
      subst hu
      cases ls with
      | cons x ls' =>
          cases x with
          | shrL α' =>
              simp only [OwnWrap_m27.apply, BC.Ty.shrLoan.injEq] at hτ
              exact ih rfl ls' n hτ.2 hch hg hag'.tail hag hnn hsub
          | ite s' b o =>
              obtain ⟨x, y, hxy⟩ := OwnWrap_m27.apply_ite_cons s' b o ls' n.toBC
              rw [hxy] at hτ
              cases hτ
          | mutL α' => simp [OwnWrap_m27.apply] at hτ
      | nil =>
          obtain ⟨ℓ, α', m, rfl, hm⟩ := hg.shrLoan hτ.symm
          exact K.dispatch h (ls := []) hm (hch.trans (.shr (.refl m))) hsub fun n' hn' hg' he' =>
            ih rfl [] n' (by rw [he']; exact hm) hn' hg' (.nil _) hag hnn hsub
  | @tyResLoan v α τ_p τ_c β τ_f u P hlt hnh h ih =>
      intro A hu ls n hτ hch hg hag' hag hnn S₂ hsub
      obtain ⟨-, he⟩ := OwnWrap_m27.apply_eq_of_not_wrap hτ.symm (fun _ _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      obtain ⟨α', τp, τc, β', τf, c, rfl⟩ := hg.resLoan he
      exact K.liftChain hch (fun hY => K.act (.inr ⟨_, _, _, _, _, _, rfl⟩) hY) hsub
  | @resLoanCur ℓ α₀ α τp c vis β₀ β τf τs α' τ_p τ_c β' τ_f u P hlt h ih =>
      intro A hu ls n hτ hch hg hag' hag hnn S₂ hsub
      obtain rfl := hch.eq_of_not_node (by simp [Value.ChainNode_m27])
      exact (hg.1 trivial).elim
  | @ite s b c τ_i_0 τ' τ₀ τ₁ u P h ih =>
      intro A hu ls n hτ hch hg hag' hag hnn S₂ hsub
      subst hu
      have hc : (Value.ifThenElse s b c τ_i_0 τ').childAt .ifThenElse = some c := rfl
      simp only [List.cons_append] at hsub ⊢
      have hsubc := K.childOf hsub hc
      cases ls with
      | cons x ls' =>
          cases x with
          | ite s' b' o =>
              have hb' : ∀ {s'' : SymbolicId}, s'' = s' → s'' = s → b = b' := by
                intro s'' h₁ h₂
                subst h₁
                subst h₂
                exact hag' s'' b' o (by simp) (.base rfl rfl)
              have hbr : (if b then τ₀ else τ₁) = OwnWrap_m27.apply ls' n.toBC := by
                cases b' with
                | true =>
                    simp only [OwnWrap_m27.apply, if_true, BC.Ty.ifThenElse.injEq] at hτ
                    obtain ⟨hs, h0, -⟩ := hτ
                    obtain rfl := hb' hs rfl
                    simpa using h0
                | false =>
                    simp only [OwnWrap_m27.apply, Bool.false_eq_true, if_false,
                      BC.Ty.ifThenElse.injEq] at hτ
                    obtain ⟨hs, -, h1⟩ := hτ
                    obtain rfl := hb' hs rfl
                    simpa using h1
              cases hch with
              | refl =>
                  have hbr' : (if b then τ₀ else τ₁) =
                      OwnWrap_m27.apply (ls' ++ [.ite s b τ']) c.toBC := by
                    rw [hbr, OwnWrap_m27.toBC_ite, OwnWrap_m27.apply_append]
                  exact K.lift (K.dispatch h hbr' (.refl c) hsubc fun n' hn' hg' he' =>
                    ih rfl _ n' (by rw [he']; exact hbr') hn' hg'
                      (OwnWrap_m27.Agree.snocIte hag'.tail hag) (hag.child hc) (hnn.child hc)
                      hsubc) hc
              | ite hch' =>
                  exact K.lift (ih rfl ls' n hbr hch' hg (hag'.tail.child hc) (hag.child hc)
                    (hnn.child hc) hsubc) hc
          | shrL α => simp [OwnWrap_m27.apply] at hτ
          | mutL α => simp [OwnWrap_m27.apply] at hτ
      | nil =>
          simp only [OwnWrap_m27.apply] at hτ
          cases hch with
          | refl =>
              have hbr : (if b then τ₀ else τ₁) = OwnWrap_m27.apply [] c.toBC := by
                rw [Value.toBC_ifThenElse_m25] at hτ
                cases b with
                | true =>
                    simp only [BC.Ty.iteWrap_m25, if_true, BC.Ty.ifThenElse.injEq] at hτ
                    simp [OwnWrap_m27.apply, hτ.2.1]
                | false =>
                    simp only [BC.Ty.iteWrap_m25, Bool.false_eq_true, if_false,
                      BC.Ty.ifThenElse.injEq] at hτ
                    simp [OwnWrap_m27.apply, hτ.2.2]
              exact K.lift (K.dispatch h hbr (.refl c) hsubc fun n' hn' hg' he' =>
                ih rfl [] n' (by rw [he']; exact hbr) hn' hg' (.nil _) (hag.child hc)
                  (hnn.child hc) hsubc) hc
          | ite hch' =>
              obtain ⟨b₂, c₂, t0, t, rfl, hb₂⟩ := hg.ite hτ.symm
              obtain ⟨C, hC⟩ := (Value.ChainTo_m27.ite (s := s) (b := b) (t0 := τ_i_0) (t := τ')
                hch').read
              have hbb : b = b₂ := hag (.base rfl rfl) hC
              subst hbb
              have hbr : (if b then τ₀ else τ₁) = OwnWrap_m27.apply [] c₂.toBC := by
                simpa [OwnWrap_m27.apply] using hb₂
              exact K.lift (K.dispatch h hbr (hch'.trans (.ite (.refl c₂))) hsubc
                fun n' hn' hg' he' =>
                ih rfl [] n' (by rw [he']; exact hbr) hn' hg' (.nil _) (hag.child hc)
                  (hnn.child hc) hsubc) hc
  | @vIte s b c τ_i_0 τ' τ u P h ih =>
      intro A hu ls n hτ hch hg hag' hag hnn S₂ hsub
      subst hu
      have hc : (Value.ifThenElse s b c τ_i_0 τ').childAt .ifThenElse = some c := rfl
      simp only [List.cons_append] at hsub ⊢
      have hsubc := K.childOf hsub hc
      cases hch with
      | refl =>
          have hτ' : τ = OwnWrap_m27.apply (ls ++ [.ite s b τ']) c.toBC := by
            rw [hτ, OwnWrap_m27.toBC_ite, OwnWrap_m27.apply_append]
          exact K.lift (K.dispatch h hτ' (.refl c) hsubc fun n' hn' hg' he' =>
            ih rfl _ n' (by rw [he']; exact hτ') hn' hg' (OwnWrap_m27.Agree.snocIte hag' hag)
              (hag.child hc) (hnn.child hc) hsubc) hc
      | ite hch' =>
          exact K.lift (ih rfl ls n hτ hch' hg (hag'.child hc) (hag.child hc) (hnn.child hc)
            hsubc) hc
  | @vLoan v m τ u P hc hsp hnl h ih =>
      intro A hu ls n hτ hch hg hag' hag hnn S₂ hsub
      subst hu
      simp only [List.cons_append] at hsub ⊢
      have hsubm := K.childOf hsub hc
      cases v with
      | shrLoan vis ℓ α m' =>
          have hm : m' = m := by simpa [Value.childAt] using hc
          subst hm
          cases hch with
          | refl =>
              have hτ' : τ = OwnWrap_m27.apply
                  (ls ++ (if vis then [.shrL (BC.LftVar.ofOpt α)] else [])) m'.toBC := by
                rw [hτ, OwnWrap_m27.apply_append]
                cases vis with
                | true => simp [Value.toBC, OwnWrap_m27.apply]
                | false => simp [Value.toBC, OwnWrap_m27.apply]
              have hag₂ : OwnWrap_m27.Agree
                  (ls ++ (if vis then [.shrL (BC.LftVar.ofOpt α)] else [])) m' := by
                cases vis with
                | true =>
                    exact (hag'.child hc).snocLoan (fun _ _ _ he => by cases he)
                | false => simpa using hag'.child hc
              exact K.lift (K.dispatch h hτ' (.refl m') hsubm fun n' hn' hg' he' =>
                ih rfl _ n' (by rw [he']; exact hτ') hn' hg' hag₂ (hag.child hc)
                  (hnn.child hc) hsubm) hc
          | shr hch' =>
              exact K.lift (ih rfl ls n hτ hch' hg (hag'.child hc) (hag.child hc)
                (hnn.child hc) hsubm) hc
      | fakeMutLoan α m' =>
          have hm : m' = m := by simpa [Value.childAt] using hc
          subst hm
          cases hch with
          | refl =>
              have hτ' : τ = OwnWrap_m27.apply (ls ++ [.mutL (BC.LftVar.ofOpt α)]) m'.toBC := by
                rw [hτ, OwnWrap_m27.apply_append]
                simp [Value.toBC, OwnWrap_m27.apply]
              exact K.lift (K.dispatch h hτ' (.refl m') hsubm fun n' hn' hg' he' =>
                ih rfl _ n' (by rw [he']; exact hτ') hn' hg'
                  ((hag'.child hc).snocLoan (fun _ _ _ he => by cases he)) (hag.child hc)
                  (hnn.child hc) hsubm) hc
          | fake hch' =>
              exact K.lift (ih rfl ls n hτ hch' hg (hag'.child hc) (hag.child hc)
                (hnn.child hc) hsubm) hc
      | activatedResLoan =>
          exact K.act (.inr ⟨_, _, _, _, _, _, rfl⟩) hsub
      | activatedResBorrow =>
          exact K.act (.inl ⟨_, _, _, _, _, rfl⟩) hsub
      | virtualMutLoan | resLoan | cyclicResLoan =>
          obtain rfl := hch.eq_of_not_node (by simp [Value.ChainNode_m27])
          exact (hg.1 trivial).elim
      | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
      | cyclicMutBorrow | pinnedMutBorrow | shrBorrow | deadShrBorrow | resBorrow
      | cyclicResBorrow | box | adt | bot | fnPtr | ifThenElse | variants =>
          simp [Value.childAt] at hc
  | @box c τ' u P h ih =>
      intro A hu ls n hτ hch hg hag' hag hnn S₂ hsub
      subst hu
      obtain rfl := hch.eq_of_not_node (by simp [Value.ChainNode_m27])
      obtain ⟨rfl, he⟩ := OwnWrap_m27.apply_eq_of_not_wrap hτ.symm (fun _ _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      simp only [Value.toBC, BC.Ty.box.injEq] at he
      have hc : (Value.box c).childAt .deref = some c := rfl
      simp only [List.cons_append] at hsub ⊢
      have hsubc := K.childOf hsub hc
      have hτc : τ' = OwnWrap_m27.apply [] c.toBC := he.symm
      exact K.lift (K.dispatch h hτc (.refl c) hsubc fun n' hn' hg' he' =>
        ih rfl [] n' (by rw [he']; exact hτc) hn' hg' (.nil _) (hag.child hc) (hnn.child hc)
          hsubc) hc
  | @mutBorrow ℓ α₀ α τp0 τp c β τ_p τ_c u P h ih =>
      intro A hu ls n hτ hch hg hag' hag hnn S₂ hsub
      subst hu
      obtain rfl := hch.eq_of_not_node (by simp [Value.ChainNode_m27])
      obtain ⟨rfl, he⟩ := OwnWrap_m27.apply_eq_of_not_wrap hτ.symm (fun _ _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      simp only [Value.toBC, BC.Ty.mutBorrow.injEq] at he
      have hc : (Value.mutBorrow ℓ α₀ α τp0 τp c).childAt .deref = some c := rfl
      simp only [List.cons_append] at hsub ⊢
      have hsubc := K.childOf hsub hc
      have hτc : τ_c = OwnWrap_m27.apply [] c.toBC := he.2.2.symm
      exact K.lift (K.dispatch h hτc (.refl c) hsubc fun n' hn' hg' he' =>
        ih rfl [] n' (by rw [he']; exact hτc) hn' hg' (.nil _) (hag.child hc) (hnn.child hc)
          hsubc) hc
  | @resBorrow ℓ α₀ α τp0 τp c α' τ_c β τ_f u P hlt h ih =>
      intro A hu ls n hτ hch hg hag' hag hnn S₂ hsub
      obtain rfl := hch.eq_of_not_node (by simp [Value.ChainNode_m27])
      obtain ⟨rfl, he⟩ := OwnWrap_m27.apply_eq_of_not_wrap hτ.symm (fun _ _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      simp [Value.toBC] at he
  | @tuple wsv τs i c τ' u P hw hτi h ih =>
      intro A hu ls n hτ hch hg hag' hag hnn S₂ hsub
      subst hu
      obtain rfl := hch.eq_of_not_node (by simp [Value.ChainNode_m27])
      obtain ⟨rfl, he⟩ := OwnWrap_m27.apply_eq_of_not_wrap hτ.symm (fun _ _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      simp only [Value.toBC, BC.Ty.tuple.injEq] at he
      have hc : (Value.tuple wsv).childAt (.field i) = some c := hw
      have hcτ : τ' = OwnWrap_m27.apply [] c.toBC := by
        rw [← he, List.getElem?_map, hw] at hτi
        exact (Option.some.inj hτi).symm
      simp only [List.cons_append] at hsub ⊢
      have hsubc := K.childOf hsub hc
      exact K.lift (K.dispatch h hcτ (.refl c) hsubc fun n' hn' hg' he' =>
        ih rfl [] n' (by rw [he']; exact hcτ) hn' hg' (.nil _) (hag.child hc) (hnn.child hc)
          hsubc) hc
  | @cons T n' cn hd τs' vs ηs ζ φ τs υs k c υ u P hw hυ h ih =>
      intro A hu ls n hτ hch hg hag' hag hnn S₂ hsub
      subst hu
      obtain rfl := hch.eq_of_not_node (by simp [Value.ChainNode_m27])
      obtain ⟨rfl, he⟩ := OwnWrap_m27.apply_eq_of_not_wrap hτ.symm (fun _ _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      cases cn with
      | false =>
          cases hd with
          | none => simp [Value.toBC] at he
          | some hh =>
              obtain ⟨αs, θ⟩ := hh
              simp [Value.toBC] at he
      | true =>
          simp only [Value.toBC, BC.Ty.cons.injEq] at he
          have hc : (Value.adt T n' true hd τs' vs ηs ζ φ).childAt (.field k) = some c := hw
          have hcτ : υ = OwnWrap_m27.apply [] c.toBC := by
            rw [← he.2.2.2, List.getElem?_map, hw] at hυ
            exact (Option.some.inj hυ).symm
          simp only [List.cons_append] at hsub ⊢
          have hsubc := K.childOf hsub hc
          exact K.lift (K.dispatch h hcτ (.refl c) hsubc fun n'' hn' hg' he' =>
            ih rfl [] n'' (by rw [he']; exact hcτ) hn' hg' (.nil _) (hag.child hc)
              (hnn.child hc) hsubc) hc
  | @variants T n' cn hd τs' vs ηs ζ φ τs Vv υs k c υ u P hltV hnV hw hυ h ih =>
      intro A hu ls n hτ hch hg hag' hag hnn S₂ hsub
      obtain rfl := hch.eq_of_not_node (by simp [Value.ChainNode_m27])
      obtain ⟨rfl, he⟩ := OwnWrap_m27.apply_eq_of_not_wrap hτ.symm (fun _ _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      /- An ADT value's view is a constructor or an ADT type, never a set of variants. -/
      cases cn with
      | true => simp [Value.toBC] at he
      | false =>
          cases hd with
          | none => simp [Value.toBC] at he
          | some hh =>
              obtain ⟨αs, θ⟩ := hh
              simp [Value.toBC] at he
  | @vField T n' τsF vs VF τF k c υ u P hltV hw hυ h ih =>
      intro A hu ls n hτ hch hg hag' hag hnn S₂ hsub
      subst hu
      obtain rfl := hch.eq_of_not_node (by simp [Value.ChainNode_m27])
      obtain ⟨rfl, he⟩ := OwnWrap_m27.apply_eq_of_not_wrap hτ.symm
        (fun _ _ _ h => by cases h; cases hυ) (fun _ _ h => by cases h; cases hυ)
        (fun _ _ h => by cases h; cases hυ)
      /- The view of a set-of-variants value is a set of variants whose variant `n'` is the
         fields' views. -/
      have hc : (Value.variants T n' τsF vs VF).childAt (.field k) = some c := hw
      have hcτ : υ = OwnWrap_m27.apply [] c.toBC := by
        cases hυ with
        | variants hn hυk =>
            simp only [Value.toBC] at he
            injection he with _ _ hW
            subst hW
            by_cases hlt : n' < VF.length
            · rw [BC.Variants.lookup_set_self hlt] at hn
              cases hn
              rw [List.getElem?_map, hw] at hυk
              exact (Option.some.inj hυk).symm
            · rw [List.set_eq_of_length_le (by omega)] at hn
              simp [BC.Variants.lookup, List.getElem?_eq_none (show VF.length ≤ n' by omega)] at hn
        | cons => simp [Value.toBC] at he
        | adt => simp [Value.toBC] at he
      simp only [List.cons_append] at hsub ⊢
      have hsubc := K.childOf hsub hc
      exact K.lift (K.dispatch h hcτ (.refl c) hsubc fun n'' hn' hg' he' =>
        ih rfl [] n'' (by rw [he']; exact hcτ) hn' hg' (.nil _) (hag.child hc)
          (hnn.child hc) hsubc) hc
  | @adt T n' cn hd τs' vs ηs ζ φ T_d αsT τsT k c τ' u P hT hw hτk h ih =>
      intro A hu ls n hτ hch hg hag' hag hnn S₂ hsub
      subst hu
      obtain rfl := hch.eq_of_not_node (by simp [Value.ChainNode_m27])
      obtain ⟨rfl, he⟩ := OwnWrap_m27.apply_eq_of_not_wrap hτ.symm (fun _ _ _ h => by cases h)
        (fun _ _ h => by cases h) (fun _ _ h => by cases h)
      cases cn with
      | true => simp [Value.toBC] at he
      | false =>
          cases hd with
          | none => exact absurd (.base rfl rfl) (hnn [] T n' τs' vs ηs ζ φ)
          | some hh =>
              obtain ⟨αs, θ⟩ := hh
              simp only [Value.toBC, BC.Ty.adt.injEq] at he
              obtain ⟨-, hα, rfl⟩ := he
              have hα' : αsT = αs := by
                have h₁ : αsT.map BC.LftVar.ofOpt = αs.map BC.LftVar.ofOpt := by
                  rw [← hα]
                  simp
                  exact flatMap_ofOpt_m25 αs
                exact BC.LftVar.map_ofOpt_inj.mp h₁
              subst hα'
              simp only [Bool.false_eq_true, if_false] at hτk
              have hc : (Value.adt T n' false (some (αsT, θ)) τs' vs ηs ζ φ).childAt (.field k) =
                  some c := hw
              refine K.inj (.inr (.inl ⟨[.field k], c, τ', P, S₂, A, by simp,
                ⟨[], trivial, Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩,
                  .inl ⟨k, T, n', αsT, θ, τs', vs, ηs, ζ, φ, T_d, rfl, .base rfl rfl, hT, hτk⟩⟩,
                h⟩))

/-- **The own-view lemma** from a walk at the node's own view under conditional types (round
    m27): the entry of `Value.ownViewGenC_m27` at the trivial chain. -/
theorem Value.ownViewGenT_m27 {Subj L : Value → PathElems → Prop}
    (K : Value.OwnViewSubjC_m27 D Subj L) {w : Value} {τ u : BC.Ty} {S : PathElems}
    (h : Value.StructAtD D true w τ S u) {A : BC.Ty} (hu : u = .bot A)
    (ws : List (SymbolicId × Bool × BC.Ty)) (hτ : τ = BC.Ty.iteWrap_m25 ws w.toBC)
    (hws : Value.WsAgree_m26 ws w) (hag : w.IteAgree_m26) (hnn : w.NoNoneHdr_m25)
    {S₂ : PathElems} (hsub : Subj w (S ++ S₂)) : L w (S ++ S₂) := by
  subst hu
  have hτ' : τ = OwnWrap_m27.apply (ws.map fun x => OwnWrap_m27.ite x.1 x.2.1 x.2.2) w.toBC := by
    rw [hτ, OwnWrap_m27.apply_iteWrap]
  have hag' : OwnWrap_m27.Agree (ws.map fun x => OwnWrap_m27.ite x.1 x.2.1 x.2.2) w := by
    intro s b o hm P b' c t0 t hr
    obtain ⟨x, hx, hxe⟩ := List.mem_map.mp hm
    simp only [OwnWrap_m27.ite.injEq] at hxe
    obtain ⟨rfl, rfl, rfl⟩ := hxe
    exact hws x hx hr
  exact K.dispatch h hτ' (.refl w) hsub fun n hn hg he =>
    Value.ownViewGenC_m27 K h rfl _ n (by rw [he]; exact hτ') hn hg hag' hag hnn hsub

theorem Value.HardNode_m27.not_chainNode {x : Value} (h : x.HardNode_m27) :
    ¬ x.ChainNode_m27 := by
  cases x with
  | mutLoan | cyclicMutLoan | virtualMutLoan | resLoan | cyclicResLoan =>
      simp [Value.ChainNode_m27]
  | _ => exact h.elim

/-- A read below a chain passes its end, unless it stops at a chain node. -/
theorem Value.ChainTo_m27.read_split {w n x : Value} (hch : w.ChainTo_m27 n) :
    ∀ {P : PathElems}, Read w P x → ¬ x.ChainNode_m27 →
      ∃ C Y, P = C ++ Y ∧ Read w C n ∧ Read n Y x := by
  induction hch with
  | refl w => exact fun {P} hr _ => ⟨[], P, rfl, .base rfl rfl, hr⟩
  | @shr vis ℓ α m n _ ih =>
      intro P hr hx
      cases P with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          exact absurd trivial hx
      | cons e P =>
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          cases e with
          | loan =>
              have hcm : c = m := by simpa [Value.childAt] using hc.symm
              subst hcm
              obtain ⟨C, Y, rfl, hC, hY⟩ := ih hr' hx
              exact ⟨.loan :: C, Y, rfl, Read.cons_iff.mpr ⟨c, hc, hC⟩, hY⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @fake α m n _ ih =>
      intro P hr hx
      cases P with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          exact absurd trivial hx
      | cons e P =>
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          cases e with
          | loan =>
              have hcm : c = m := by simpa [Value.childAt] using hc.symm
              subst hcm
              obtain ⟨C, Y, rfl, hC, hY⟩ := ih hr' hx
              exact ⟨.loan :: C, Y, rfl, Read.cons_iff.mpr ⟨c, hc, hC⟩, hY⟩
          | var | deref | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | @ite s b c' t0 t n _ ih =>
      intro P hr hx
      cases P with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          exact absurd trivial hx
      | cons e P =>
          obtain ⟨c, hc, hr'⟩ := Read.cons_iff.mp hr
          cases e with
          | ifThenElse =>
              have hcm : c = c' := by simpa [Value.childAt] using hc.symm
              subst hcm
              obtain ⟨C, Y, rfl, hC, hY⟩ := ih hr' hx
              exact ⟨.ifThenElse :: C, Y, rfl, Read.cons_iff.mpr ⟨c, hc, hC⟩, hY⟩
          | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc

/-- A landing subject node is a hard loan node. -/
theorem Value.LandSubjectAt.hardNode_m27 {w : Value} {a : Lifetime} (h : w.LandSubjectAt [] a) :
    w.HardNode_m27 := by
  rcases h with ((⟨vis, ℓ, α, τ_f, τs, hr⟩ | ⟨α, v, τ_f, τs, hr⟩) |
      ⟨ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr, -⟩) |
      (⟨ℓ, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hr⟩ | ⟨vis, ℓ, Α_c, β, τ_f, τs, v_c, hr⟩)
  · obtain rfl := Read.det hr (.base rfl rfl)
    simp [Value.HardNode_m27]
  · obtain rfl := Read.det hr (.base rfl rfl)
    simp [Value.HardNode_m27]
  · obtain rfl := Read.det hr (.base rfl rfl)
    simp [Value.HardNode_m27]
  · obtain rfl := Read.det hr (.base rfl rfl)
    simp [Value.HardNode_m27]
  · obtain rfl := Read.det hr (.base rfl rfl)
    simp [Value.HardNode_m27]

/-- **The own-view residue at a hard loan node, landing subjects** (round m127I; the former rows
    `Env.SimKitOpen.ownViewU2` (`Y = []`: the subject is the node itself) and
    `Env.SimKitOpen.ownViewRRes` (`Y ≠ []`: strictly below it), rounds m25 / m27, deleted in round
    m127I with no reached user): the own-view landing walk of a node `w`, read at the view of a hard
    loan node `n` reached from `w` through shared loans, fake mutable loans and conditional values
    (at `C`, under the wrappers `ls`), reaches `⊥`; a landing subject of `a` lies at `Y` in `n`.
    Then it is landed in `w`. Verdict (carried over from the rows, not re-examined): UNKNOWN —
    U2: no hard loan is declared at a `⊥` content (`LandedAt` at the node's own position holds
    only vacuously); R-RES: the content of a reserved or virtual loan is walked at its future type,
    or not at all, while its own view is its current type (`reports/bc3-inv-rvar.md` §3,
    `reports/bc3-w1-m27.md` §3). A hypothesis of the own-view lemmas below, which since rounds
    m90I / m98I serve no reached producer (the current-frame landing clauses are derived). -/
def Value.OwnViewLoanLanded_m127I (D : BC.DeclCtx) (E : Env) (a : Lifetime) : Prop :=
  ∀ (w n : Value) (τ : BC.Ty) (S S₂ C Y : PathElems) (A : BC.Ty) (ls : List OwnWrap_m27),
    Value.StructAtD D true w τ S (.bot A) → τ = OwnWrap_m27.apply ls n.toBC →
    w.ChainTo_m27 n → n.HardNode_m27 → Read w C n → S ++ S₂ = C ++ Y → n.LandSubjectAt Y a →
    w.LandedAt D E (S ++ S₂) a

/-- **The own-view residue at a hard loan node, mutable borrows** (round m127I; the former row
    `Env.SimKitOpen.ownViewExposedLoan`, rounds m26 / m27, deleted in round m127I with no reached
    user): as `Value.OwnViewLoanLanded_m127I`, with a mutable borrow strictly below the hard loan
    node `n`. Then the borrow is off the folded spine, deep below `⊥`, or in activated content.
    Shared and fake loans are walked through and a mutable or cyclic mutable loan is a leaf, so
    only virtual, reserved and cyclic reserved loans are concerned. Verdict (carried over, not
    re-examined): UNKNOWN (R-RES, `reports/bc3-w1-m27.md` §3). -/
def Value.OwnViewLoanMB_m127I (D : BC.DeclCtx) : Prop :=
  ∀ (w n : Value) (τ : BC.Ty) (S S₂ C Y : PathElems) (A : BC.Ty) (ls : List OwnWrap_m27)
    (e : PathElem) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (c : Value),
    Value.StructAtD D true w τ S (.bot A) → τ = OwnWrap_m27.apply ls n.toBC →
    w.ChainTo_m27 n → n.HardNode_m27 → Read w C n → S ++ S₂ = C ++ e :: Y →
    Read n (e :: Y) (.mutBorrow ℓ α₀ α τ_p_0 τ_p c) →
    ¬ w.FoldedSpineAlong (S ++ S₂) ∨ w.BelowBotD D (S ++ S₂) ∨ w.InArlArbContent (S ++ S₂)

/-- The landing subjects of lifetime `a`, landed in `E`. Hypothesis: the residue at a hard loan
    node at a chain end (`hloan`, `Value.OwnViewLoanLanded_m127I`; before round m127I the rows
    `ownViewU2` / `ownViewRRes`). -/
theorem Value.ownViewSubjLanded_m26 (E : Env) (a : Lifetime)
    (hloan : Value.OwnViewLoanLanded_m127I D E a) :
    Value.OwnViewSubjC_m27 D (fun w P => w.LandSubjectAt P a)
      (fun w P => w.LandedAt D E P a) where
  child h := by
    obtain ⟨n, hr, -⟩ := Value.LandSubjectAt.split_tuD h
    obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
    exact ⟨c, hc, h.child_m25 hc⟩
  nil h := .inl h.hardNode_m27
  inj h := h.landedAt
  lift h hc := h.lift_m25 hc
  loan hwalk hτ hch hn hsub := by
    obtain ⟨x, hr, hx⟩ := Value.LandSubjectAt.split_tuD hsub
    obtain ⟨C, Y, hP, hC, hY⟩ := hch.read_split hr hx.hardNode_m27.not_chainNode
    exact hloan _ _ _ _ _ _ _ _ _ hwalk hτ hch hn hC hP (Value.LandSubjectAt.of_read_tuD hY hx)

/-- **The own-view lemma OV** (round m25; `reports/bc3-inv-rvar.md` §3), the landing-subject
    instance of `Value.ownViewGenT_m27`. Hypothesis: the residue at a hard loan node at a chain
    end (`hloan`; before round m127I the rows `ownViewU2`, `ownViewRRes`). -/
theorem Value.ownView_m25 {E : Env} {w : Value} {τ u : BC.Ty} {S : PathElems}
    (h : Value.StructAtD D true w τ S u) {A : BC.Ty} (hu : u = .bot A)
    (ws : List (SymbolicId × Bool × BC.Ty)) (hτ : τ = BC.Ty.iteWrap_m25 ws w.toBC)
    (hws : Value.WsAgree_m26 ws w) (hag : w.IteAgree_m26) (hnn : w.NoNoneHdr_m25)
    {S₂ : PathElems} {a : Lifetime} (hloan : Value.OwnViewLoanLanded_m127I D E a)
    (hsub : w.LandSubjectAt (S ++ S₂) a) :
    w.LandedAt D E (S ++ S₂) a :=
  Value.ownViewGenT_m27 (Value.ownViewSubjLanded_m26 E a hloan) h hu ws hτ hws hag hnn hsub

/-- Proof-only (round m26): a mutable borrow at `P`. -/
def Value.MBAt_m26 (w : Value) (P : PathElems) : Prop :=
  ∃ ℓ α₀ α τp0 τp c, Read w P (.mutBorrow ℓ α₀ α τp0 τp c)

/-- The mutable borrows, own-view landed. Hypothesis: the residue at a borrow strictly below a
    hard loan node at a chain end (`hloan`, `Value.OwnViewLoanMB_m127I`; before round m127I the
    row `ownViewExposedLoan`). -/
theorem Value.ownViewSubjMB_m26 (hloan : Value.OwnViewLoanMB_m127I D) :
    Value.OwnViewSubjC_m27 D Value.MBAt_m26 (Value.OwnLanded_m26 D) where
  child h := by
    obtain ⟨ℓ, α₀, α, τp0, τp, c, hr⟩ := h
    obtain ⟨c', hc, hr'⟩ := Read.cons_iff.mp hr
    exact ⟨c', hc, ℓ, α₀, α, τp0, τp, c, hr'⟩
  nil h := by
    obtain ⟨ℓ, α₀, α, τp0, τp, c, hr⟩ := h
    obtain rfl := Read.det hr (.base rfl rfl)
    exact .inr ⟨ℓ, α₀, α, τp0, τp, c, rfl⟩
  inj h := h
  lift h hc := h.lift hc
  loan hwalk hτ hch hn hsub := by
    obtain ⟨ℓ, α₀, α, τp0, τp, c, hr⟩ := hsub
    obtain ⟨C, Y, hP, hC, hY⟩ := hch.read_split hr (by simp [Value.ChainNode_m27])
    cases Y with
    | nil =>
        obtain rfl := Read.det hY (.base rfl rfl)
        exact hn.elim
    | cons e Y =>
        exact hloan _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hwalk hτ hch hn hC hP hY

/-- **The own-view exposure** (round m26; the former residue `ownViewExposed`): a mutable borrow
    inside a value `x` (a field of the unfolded value), exposed in `x`, is not deep below `⊥` by
    `x`'s own landing walk at its own view `x.toBC`. The mutable-borrow instance of
    `Value.ownViewGenT_m27` (`Value.ownViewSubjMB_m26`); hypothesis: the residue at a borrow
    strictly below a hard loan node at a chain end (`hloan`; before round m127I the row
    `ownViewExposedLoan`). -/
theorem Value.ownViewExposed_m26 {x : Value} {S₁ S₂ : PathElems} {A : BC.Ty} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hloan : Value.OwnViewLoanMB_m127I D)
    (hnn : x.NoNoneHdr_m25) (hag : x.IteAgree_m26)
    (hwalk : Value.StructAtD D true x x.toBC S₁ (.bot A))
    (hrd : Read x (S₁ ++ S₂) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hexp : x.ExposedMB D (S₁ ++ S₂)) : False := by
  rcases Value.ownViewGenT_m27 (Value.ownViewSubjMB_m26 hloan) hwalk rfl [] rfl (.nil _) hag hnn
      ⟨_, _, _, _, _, _, hrd⟩ with h | h | h
  · exact h hexp.1
  · exact hexp.2.1 h
  · exact hexp.2.2 h

/-- Proof-only (round m25): **the fields of a folded value fit its declared field types
    exactly**, index by index (the fit before a reveal, `Value.fitFoldedAdt`): the basis of the
    own-view lemma at the plain unfold (`reports/bc3-w1-m24.md` §2). -/
def Value.FieldsFitExact (D : BC.DeclCtx) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (τs : List BC.Ty) (γs : List Lifetime) (υs : List Value) : Prop :=
  ∀ T_d, D.HasTypeDecl T T_d → ∀ (k : Nat) (hk : k < υs.length)
    (hk' : k < (T_d.fieldTypesExists n αs τs (γs.map some)).length),
    υs[k].toBC = (T_d.fieldTypesExists n αs τs (γs.map some))[k]

/-- A value read in a well-formed environment has no folded value without a header. -/
theorem Value.noNoneHdr_of_wf_m25 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    v.NoNoneHdr_m25 := by
  intro R T n τs vs ηs ζ φ hR
  have hr' : EnvRead Ω ⟨π.pos, π.projs ++ R⟩ (.adt T n false none τs vs ηs ζ φ) := by
    cases hr with
    | base hl hrd => exact .base hl (hrd.append hR)
  obtain ⟨Α, hN⟩ := hwf.wellFormed_read_hctx hr'
  obtain ⟨T_d, -, hc, -⟩ := hN
  simp at hc

/-- The conditionals of a value read in a well-formed environment agree on their side
    (`conditionalAgreement`). -/
theorem Value.iteAgree_of_wf_m26 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) {π : Path} {v : Value} (hr : EnvRead Ω π v) :
    v.IteAgree_m26 := by
  intro P P' s b b' c c' t0 t t0' t' h₁ h₂
  cases hr with
  | base hl hrd =>
      exact hwf.conditionalAgreement (π := ⟨π.pos, π.projs ++ P⟩)
        (π' := ⟨π.pos, π.projs ++ P'⟩) (.base hl (hrd.append h₁)) (.base hl (hrd.append h₂))

/-- The fields of an ADT read in a well-formed environment have no folded value without a
    header, and their conditionals agree on their side. -/
theorem Value.fieldsNoNoneHdr_m25 {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω : Env} {allowDead : Bool}
    (hwf : Env.WellFormed D Δ Γ Ω allowDead) {π : Path} {T : String} {n : Nat} {cons : Bool}
    {hd : Option AdtHeader} {τs : List BC.Ty} {υs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (hr : EnvRead Ω π (.adt T n cons hd τs υs ηs ζ φ)) :
    ∀ (k : Nat) (c : Value), υs[k]? = some c → c.NoNoneHdr_m25 ∧ c.IteAgree_m26 :=
  fun k _ hc =>
    have hc' := (by simpa [Value.childAt] using hc :
      (Value.adt T n cons hd τs υs ηs ζ φ).childAt (.field k) = some _)
    ⟨(Value.noNoneHdr_of_wf_m25 hwf hr).child hc',
      Value.IteAgree_m26.child (Value.iteAgree_of_wf_m26 hwf hr) hc'⟩

/-! ### The folded value against its unfolded form -/

section UnfoldSwap

variable {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ₀ : BC.Ty} {τs : List BC.Ty}
  {υs : List Value} {γs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}

/-- A typing anchor of the folded value is its own (a field at its declared type) or one of the
    unfolded value. -/
theorem Value.TypeAnchor.unfoldSwap_m25 {Q' : PathElems} {x : Value} {τ : BC.Ty}
    (h : (Value.adt T n false (some (αs, θ₀)) τs υs γs ζ φ).TypeAnchor D Q' x τ) :
    (∃ k T_d, Q' = [.field k] ∧ υs[k]? = some x ∧ D.HasTypeDecl T T_d ∧
       (T_d.fieldTypesExists n αs τs (γs.map some))[k]? = some τ) ∨
    (Value.adt T n true none τs υs [] none false).TypeAnchor D Q' x τ := by
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  cases Q₀ with
  | nil =>
      rcases hcase with ⟨k, T', n', αs', θ', τs', vs', ηs', ζ', φ', T_d, rfl, hr₀, hT, hk⟩ |
          ⟨α, τ_p, β, τ_f, c, rfl, hr₀, -⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hr₀, -⟩
      · cases Read.det hr₀ (.base rfl rfl)
        obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hrQ
        cases Read.det hrc (.base rfl rfl)
        exact .inl ⟨k, T_d, rfl, by simpa [Value.childAt] using hc, hT, hk⟩
      · cases Read.det hr₀ (.base rfl rfl)
      · cases Read.det hr₀ (.base rfl rfl)
  | cons e₁ Q₀ =>
      have hsp' := (Value.foldedSpineAlong_adtSwap_m20 (cons' := true) (hd' := none)
        (τs' := τs) (ηs' := []) (ζ' := none) (φ' := false)).mp hsp
      rcases hcase with ⟨k, T', n', αs', θ', τs', vs', ηs', ζ', φ', T_d, rfl, hr₀, hT, hk⟩ |
          ⟨α, τ_p, β, τ_f, c, rfl, hr₀, hτ⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hr₀, hc, hlr, hτ⟩
      · exact .inr ⟨e₁ :: Q₀, hsp', Read.foldSwap_m20 hrQ,
          .inl ⟨k, T', n', αs', θ', τs', vs', ηs', ζ', φ', T_d, rfl, Read.foldSwap_m20 hr₀, hT,
            hk⟩⟩
      · exact .inr ⟨e₁ :: Q₀, hsp', Read.foldSwap_m20 hrQ,
          .inr (.inl ⟨α, τ_p, β, τ_f, c, rfl, Read.foldSwap_m20 hr₀, hτ⟩)⟩
      · exact .inr ⟨e₁ :: Q₀, hsp', Read.foldSwap_m20 hrQ,
          .inr (.inr ⟨α, τ_p, τ_c, β, τ_f, c, rfl, Read.foldSwap_m20 hr₀, hc, hlr, hτ⟩)⟩

/-- Deep below ⊥ in the folded value: by its own anchor, or so in the unfolded value. -/
theorem Value.BelowBotD.unfoldSwap_m25 {Y : PathElems}
    (h : (Value.adt T n false (some (αs, θ₀)) τs υs γs ζ φ).BelowBotD D Y) :
    (∃ k T_d x τ S₁ S₂ A, Y = .field k :: (S₁ ++ S₂) ∧ υs[k]? = some x ∧
       D.HasTypeDecl T T_d ∧ (T_d.fieldTypesExists n αs τs (γs.map some))[k]? = some τ ∧
       Value.StructAtD D true x τ S₁ (.bot A)) ∨
    (Value.adt T n true none τs υs [] none false).BelowBotD D Y := by
  obtain ⟨Q', x, τ, S₁, S₂, A, rfl, hanc, hst⟩ := h
  rcases hanc.unfoldSwap_m25 with ⟨k, T_d, rfl, hx, hT, hk⟩ | hanc'
  · exact .inl ⟨k, T_d, x, τ, S₁, S₂, A, by simp, hx, hT, hk, hst⟩
  · exact .inr ⟨Q', x, τ, S₁, S₂, A, rfl, hanc', hst⟩

/-- Activated content in the folded value is so in the unfolded value. -/
theorem Value.InArlArbContent.unfoldSwap_m25 {Y : PathElems}
    (h : (Value.adt T n false (some (αs, θ₀)) τs υs γs ζ φ).InArlArbContent Y) :
    (Value.adt T n true none τs υs [] none false).InArlArbContent Y := by
  obtain ⟨Q₀, R, u, rfl, hru, hu⟩ := h
  cases Q₀ with
  | nil =>
      cases Read.det hru (.base rfl rfl)
      rcases hu with ⟨_, _, _, _, _, he⟩ | ⟨_, _, _, _, _, _, he⟩
      · cases he
      · cases he
  | cons e Q₀ => exact ⟨e :: Q₀, R, u, rfl, Read.foldSwap_m20 hru, hu⟩

/-- A hiding fold in the folded value: itself (hiding the subject's lifetime or a lifetime of its
    chain), or one in the unfolded value. -/
theorem Value.InsideFoldedHidingChainAlong.unfoldSwap_m25 {E : Env} {Y : PathElems}
    {a : Lifetime}
    (h : (Value.adt T n false (some (αs, θ₀)) τs υs γs ζ φ).InsideFoldedHidingChainAlong E Y a) :
    (a ∈ γs ∨ ∃ η ∈ γs, η ∈ Env.chain E a) ∨
      (Value.adt T n true none τs υs [] none false).InsideFoldedHidingChainAlong E Y a := by
  obtain ⟨Q₀, e, S, T', n', αs', τs', υs', ηs, ζ', φ', rfl, hr, hη⟩ := h
  cases Q₀ with
  | nil =>
      cases Read.det hr (.base rfl rfl)
      exact .inl hη
  | cons e₁ Q₀ =>
      exact .inr ⟨e₁ :: Q₀, e, S, T', n', αs', τs', υs', ηs, ζ', φ', rfl,
        Read.foldSwap_m20 hr, hη⟩

/-- **A landing in the folded value is one in its unfolded form** when its fields fit their
    declared types exactly: its own typing anchor is replaced by the own-view lemma
    (`Value.ownView_m25`, with its hypothesis `hloan`); its own hiding is excluded for `a ∈ γ⃗`
    (`hγa`), and through a chain element `η ∈ γ⃗` it is off the folded spine or given by `hU3`
    (residue U3, per subject). -/
theorem Value.LandedAt.unfold_m25 {E : Env} {X : PathElems} {a : Lifetime}
    (hloan : Value.OwnViewLoanLanded_m127I D E a)
    (hfit : Value.FieldsFitExact D T n αs τs γs υs)
    (hnn : ∀ (k : Nat) (c : Value), υs[k]? = some c →
      c.NoNoneHdr_m25 ∧ c.IteAgree_m26)
    (hsub : (Value.adt T n false (some (αs, θ₀)) τs υs γs ζ φ).LandSubjectAt X a)
    (hγa : a ∉ γs)
    (hU3 : ∀ η ∈ γs, η ∈ Env.chain E a →
      (Value.adt T n false (some (αs, θ₀)) τs υs γs ζ φ).FoldedSpineAlong X →
      (Value.adt T n true none τs υs [] none false).LandedAt D E X a)
    (h : (Value.adt T n false (some (αs, θ₀)) τs υs γs ζ φ).LandedAt D E X a) :
    (Value.adt T n true none τs υs [] none false).LandedAt D E X a := by
  rcases h with hns | hbb | harl | hfc
  · exact .inl fun hs => hns ((Value.foldedSpineAlong_adtSwap_m20 (cons := true) (hd := none)
      (τs := τs) (ηs := []) (ζ := none) (φ := false)).mp hs)
  · rcases hbb.unfoldSwap_m25 with ⟨k, T_d, x, τ, S₁, S₂, A, rfl, hx, hT, hk, hst⟩ | hbb'
    · have hτ : τ = x.toBC := by
        obtain ⟨hlt, hxe⟩ := List.getElem?_eq_some_iff.mp hx
        obtain ⟨hlt', hke⟩ := List.getElem?_eq_some_iff.mp hk
        rw [← hxe, ← hke, hfit T_d hT k hlt hlt']
      have hcK : (Value.adt T n false (some (αs, θ₀)) τs υs γs ζ φ).childAt (.field k) = some x := by
        simpa [Value.childAt] using hx
      have hcK' : (Value.adt T n true none τs υs [] none false).childAt (.field k) = some x := by
        simpa [Value.childAt] using hx
      have hsubx : x.LandSubjectAt (S₁ ++ S₂) a := hsub.child_m25 hcK
      exact (Value.ownView_m25 (E := E) hst rfl [] (by simp [BC.Ty.iteWrap_m25, hτ])
        (.nil _) (hnn k x hx).2 (hnn k x hx).1 hloan hsubx).lift_m25 hcK'
    · exact .inr (.inl hbb')
  · exact .inr (.inr (.inl harl.unfoldSwap_m25))
  · rcases hfc.unfoldSwap_m25 with hK | hfc'
    · rcases hK with hK | ⟨η, hη, hch⟩
      · exact absurd hK hγa
      · by_cases hsp : (Value.adt T n false (some (αs, θ₀)) τs υs γs ζ φ).FoldedSpineAlong X
        · exact hU3 η hη hch hsp
        · exact .inl fun hs => hsp ((Value.foldedSpineAlong_adtSwap_m20 (cons := true)
            (hd := none) (τs := τs) (ηs := []) (ζ := none) (φ := false)).mp hs)
    · exact .inr (.inr (.inr hfc'))

end UnfoldSwap

/-! ### The unfolded binding -/

/-- The hiding-chain witness of a landing in the unfolded binding survives the unfold (as in
    `Env.LoansLanded.of_unfold`). -/
theorem Value.LandedAt.unfoldChain_m25 {Ω Ω' : Env} {γs : List Lifetime} {i : Nat} {r : Value}
    {P : PathElems} {α₀ : Lifetime} (hl' : Ω'.lookup i = some r) (hnd : Ω.hidden.Nodup)
    (hfU : (γs, none) ∈ Ω.folds) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ Ω'.hidden ∨ a ∈ γs)
    (h : r.LandedAt D Ω P α₀) : r.LandedAt D Ω' P α₀ := by
  rcases h with hL | hL | hL | ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη⟩
  · exact .inl hL
  · exact .inr (.inl hL)
  · exact .inr (.inr (.inl hL))
  · refine .inr (.inr (.inr ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, ?_⟩))
    rcases hη with hη | ⟨η, hm, hch⟩
    · exact .inl hη
    · refine .inr ⟨η, hm, ?_⟩
      have hηH : η ∈ Ω'.hidden :=
        EnvRead.hidden_subset (π := ⟨i, Q⟩) (.base hl' hrQ) η (by simp [Value.hidden, hm])
      exact Env.chain_of_hidden (fun p hp => (hA p).mpr hp)
        (fun y z hyz hz => ((hmemH z).mp hz).resolve_right fun hγ =>
          Env.not_anchor_target_of_fold_none hnd hfU hγ y hyz) hch hηH

/-- **`Env.UnfoldBindingLanded`** (round m25): after the plain unfold of the folded value `K`
    read at the mutable unfolded path `Q` of binding `i`, every hidden landing subject of the
    binding is landed. Off the written slot, by the source's landing (`writeH_m18`); below it, the
    source's landing taken down to `K` (`down_m18`), moved to the unfolded form
    (`Value.LandedAt.unfold_m25`, with the own-view lemma for `K`'s own anchor), and lifted back
    (`under_m18`). The hiding chain survives (`Value.LandedAt.unfoldChain_m25`). `hU3`: the chain
    of a hidden subject's lifetime meets `γ⃗` only for subjects landed otherwise (residue U3, per
    subject; the former row `Env.SimKitOpen.ownViewChain`, deleted in round m127I, had no user).
    `hloan`: the own-view residue at a hard loan node (`Value.OwnViewLoanLanded_m127I`, round
    m127I; before, the rows `ownViewU2` / `ownViewRRes`). Not used by the simulation since rounds
    m90I / m98I (the current-frame `loans_landed` is derived, not transported). -/
theorem Env.unfoldBindingLanded_m25 {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : BC.Binder}
    {root root' : Value} {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {υs : List Value} {γs : List Lifetime} {φ : Bool}
    (hll : Env.LoansLanded D Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : MutRead root Q (.adt T n false (some (αs, θ₀)) τs υs γs none φ))
    (hu : root.UnfoldedPath Q)
    (hw : Write root Q (.adt T n true none τs υs [] none false) root')
    (hfit : Value.FieldsFitExact D T n αs τs γs υs)
    (hnn : ∀ (k : Nat) (c : Value), υs[k]? = some c →
      c.NoNoneHdr_m25 ∧ c.IteAgree_m26)
    (hnd : Ω.hidden.Nodup) (hfU : (γs, none) ∈ Ω.folds)
    (hA : ∀ p, p ∈ (Ω.update i root').anchors ↔ p ∈ Ω.anchors)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ (Ω.update i root').hidden ∨ a ∈ γs)
    (hγnh : ∀ a ∈ γs, a ∉ (Ω.update i root').hidden)
    (hU3 : ∀ (X : PathElems) (a η : Lifetime),
      (Value.adt T n false (some (αs, θ₀)) τs υs γs none φ).LandSubjectAt X a →
      root.FoldedSpineAlong (Q ++ X) → a ∈ (Ω.update i root').hidden → a ∉ γs → η ∈ γs →
      η ∈ Env.chain Ω a → (Value.adt T n true none τs υs [] none false).LandedAt D Ω X a)
    (hloan : ∀ a, Value.OwnViewLoanLanded_m127I D Ω a) :
    Env.UnfoldBindingLanded D (Ω.update i root') i := by
  have hbind := Env.bindings_update Ω i root' hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hr := hm.toRead
  intro x r P α₀ hb hsub hα
  have hl' : (Ω.update i root').lookup i = some r := by simp [Env.lookup, hb]
  rw [hbind, List.getElem?_set_self hlt] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  have hαΩ : α₀ ∈ Ω.hidden := (hmemH α₀).mpr (.inl hα)
  refine Value.LandedAt.unfoldChain_m25 hl' hnd hfU hA hmemH ?_
  have hll₀ : ∀ P, root.LandSubjectAt P α₀ → root.LandedAt D Ω P α₀ := fun P h =>
    hll i x root P α₀ hget h (.inl hαΩ)
  by_cases hQP : Q <+: P
  · obtain ⟨X, rfl⟩ := hQP
    obtain ⟨y, hry, hy⟩ := Value.LandSubjectAt.split_tuD hsub
    have hrK' := Read.down_m18 hw.readback hry
    cases X with
    | nil =>
        cases Read.det hrK' (.base rfl rfl)
        exact absurd hy Value.adt_not_landSubjectAt_nil_m20
    | cons e Y =>
        have hsubK : (Value.adt T n false (some (αs, θ₀)) τs υs γs none φ).LandSubjectAt
            (e :: Y) α₀ := Value.LandSubjectAt.of_read_tuD (Read.foldSwap_m20 hrK') hy
        have hL := hll₀ _ (Value.LandSubjectAt.of_read_tuD (hr.append (Read.foldSwap_m20 hrK')) hy)
        by_cases hQs : root.FoldedSpineAlong Q
        · have hK := hL.down_m18 hm hu hQs
          have hK' := Value.LandedAt.unfold_m25 (hloan α₀) hfit hnn hsubK (fun h => hγnh α₀ h hα)
            (fun η hη hch hsp => hU3 (e :: Y) α₀ η hsubK
              ((Value.FoldedSpineAlong.append_iff_tuD hr).mpr ⟨hQs, hsp⟩) hα
              (fun h => hγnh α₀ h hα) hη hch) hK
          exact hK'.under_m18 hw.readback
        · exact .inl fun hs => hQs ((Value.FoldedSpineAlong.writeAt_iff_m18 hr hw).mp
            (Value.FoldedSpineAlong.of_append_m18 hs))
  · have hl₀ : root.LandSubjectAt P α₀ :=
      Value.LandSubjectAt.write_tuD hsub (Write.reverse_tuD hw hr) hQP
    exact (hll₀ P hl₀).writeH_m18 hw hr hQP (fun h => by simp [Value.HoldsLiveRes] at h)

end BorrowCheck.LLBCA

end
