module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.SkelInv

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Skeleton-preserving rewrites preserve the relation and storage separation -/

/-! ## One layer of the relation

`RelF M MS` has one rule per rule of `Rel`, with the same premises, except
that the recursive `Rel` premises are replaced by `M` and the
`ShrBorrowTarget` premise by `MS`. A node step must rebuild the relation from
one such layer whose recursive premises have already been transported. -/

inductive RelF (M : Nat → Path → Value → LLBC.Value → Prop)
    (MS : Nat → Path → BC.Value → LLBC.Value → Prop)
    (D : BC.DeclCtx) (H : Heap) (Ω : LLBC.Env) (σ : IdSubst) :
    Nat → Path → Value → LLBC.Value → Prop where
  | zero : ∀ {m : Nat} {π : Path} {v_l : Value} {v_r : LLBC.Value},
      m = 0 → RelF M MS D H Ω σ m π v_l v_r
  | literal : ∀ {m n : Nat} {π : Path} {w_l : Value} {w_r : LLBC.Value}
      {v_lit : BC.Literal.Val},
      m = n + 1 → w_l = .lit v_lit → w_r = .lit v_lit →
      LayoutCompat D w_l w_r → RelF M MS D H Ω σ m π w_l w_r
  | tuple : ∀ {m n : Nat} {π : Path} {w_l : Value} {w_r : LLBC.Value}
      {vs_l : List Value} {vs_r : List LLBC.Value},
      m = n + 1 → w_l = .tuple vs_l → w_r = .tuple vs_r →
      (hlen : vs_l.length = vs_r.length) →
      (∀ i (hi : i < vs_l.length), M (n + 1) (π ++ [PathElem.field i]) vs_l[i] vs_r[i]) →
      LayoutCompat D w_l w_r → RelF M MS D H Ω σ m π w_l w_r
  | adt : ∀ {m n : Nat} {π : Path} {w_l : Value} {w_r : LLBC.Value}
      {T : String} {c : Nat} {τs : List BC.Value}
      {vs_l : List Value} {vs_r : List LLBC.Value},
      m = n + 1 → w_l = .adt T c τs vs_l → w_r = .adt T c τs vs_r →
      (hlen : vs_l.length = vs_r.length) →
      (∀ i (hi : i < vs_l.length), M (n + 1) (π ++ [PathElem.field i]) vs_l[i] vs_r[i]) →
      LayoutCompat D w_l w_r → RelF M MS D H Ω σ m π w_l w_r
  | fnPtr : ∀ {m n : Nat} {π : Path} {w_l : Value} {w_r : LLBC.Value}
      {f : String} {τs : List BC.Value},
      m = n + 1 → w_l = .fnPtr f τs → w_r = .fnPtr f τs →
      LayoutCompat D w_l w_r → RelF M MS D H Ω σ m π w_l w_r
  | bottom : ∀ {m n : Nat} {π : Path} {v_l : Value} {w_r : LLBC.Value} {τ : BC.Value},
      m = n + 1 → w_r = .bot τ → v_l.Compatible D τ → LayoutCompat D v_l w_r →
      RelF M MS D H Ω σ m π v_l w_r
  | shrLoan : ∀ {m n : Nat} {π : Path} {v_l : Value} {w_r v_r : LLBC.Value}
      {ℓ : LLBC.LoanId},
      m = n + 1 → w_r = .shrLoan ℓ v_r → σ.loan ℓ = some π → M (n + 1) π v_l v_r →
      LayoutCompat D v_l w_r → RelF M MS D H Ω σ m π v_l w_r
  | mutLoan : ∀ {m n : Nat} {π : Path} {v_l : Value} {w_r v_r : LLBC.Value}
      {ℓ : LLBC.LoanId} {τ : BC.Value} {ρ_b : LLBC.Path},
      m = n + 1 → w_r = .mutLoan ℓ τ → σ.loan ℓ = some π →
      LLBC.EnvRead Ω ρ_b (.mutBorrow ℓ v_r) → M (n + 1) π v_l v_r →
      LayoutCompat D v_l w_r → RelF M MS D H Ω σ m π v_l w_r
  | mutBorrow : ∀ {m n : Nat} {π π' : Path} {w_l v_l : Value}
      {w_r v_r : LLBC.Value} {ℓ : LLBC.LoanId} {τ : BC.Value},
      m = n + 1 → w_l = .ptr π' τ → w_r = .mutBorrow ℓ v_r →
      σ.loan ℓ = some π' → HeapRead H π' v_l → M n π' v_l v_r →
      LayoutCompat D w_l w_r → RelF M MS D H Ω σ m π w_l w_r
  | shrBorrow : ∀ {m n : Nat} {π π' : Path} {w_l : Value} {w_r : LLBC.Value}
      {ℓ : LLBC.LoanId} {τ_l τ_r : BC.Value},
      m = n + 1 → w_l = .ptr π' τ_l → w_r = .shrBorrow ℓ τ_r →
      σ.loan ℓ = some π' →
      (∀ (ρ_l : LLBC.Path) (v_r : LLBC.Value), LLBC.EnvRead Ω ρ_l (.shrLoan ℓ v_r) →
        MS n π' τ_r v_r) →
      LayoutCompat D w_l w_r → RelF M MS D H Ω σ m π w_l w_r
  | resLoan : ∀ {m n : Nat} {π : Path} {v_l : Value} {w_r v_r : LLBC.Value}
      {ℓ : LLBC.LoanId} {τ : BC.Value},
      m = n + 1 → w_r = .resLoan ℓ v_r τ → σ.loan ℓ = some π → M (n + 1) π v_l v_r →
      LayoutCompat D v_l w_r → RelF M MS D H Ω σ m π v_l w_r
  | resBorrow : ∀ {m n : Nat} {π π' : Path} {w_l v_l : Value}
      {w_r v_r : LLBC.Value} {ℓ : LLBC.LoanId} {τ_l τ_r τ_f : BC.Value}
      {ρ_l : LLBC.Path},
      m = n + 1 → w_l = .ptr π' τ_l → w_r = .resBorrow ℓ τ_r →
      σ.loan ℓ = some π' → LLBC.EnvRead Ω ρ_l (.resLoan ℓ v_r τ_f) →
      HeapRead H π' v_l → v_l.Compatible D τ_r → M n π' v_l v_r →
      LayoutCompat D w_l w_r → RelF M MS D H Ω σ m π w_l w_r
  | cyclicMutLoan : ∀ {m n : Nat} {π : Path} {v_l : Value} {w_r v_r : LLBC.Value}
      {ℓ : LLBC.LoanId} {τ_l τ_b : BC.Value} {ρ_b : LLBC.Path},
      m = n + 1 → w_r = .cyclicMutLoan ℓ τ_l → σ.loan ℓ = some π →
      LLBC.EnvRead Ω ρ_b (.cyclicMutBorrow ℓ τ_b v_r) → M n π v_l v_r →
      LayoutCompat D v_l w_r → RelF M MS D H Ω σ m π v_l w_r
  | cyclicMutBorrow : ∀ {m n : Nat} {π : Path} {v_l : Value} {w_r v_r : LLBC.Value}
      {ℓ : LLBC.LoanId} {τ_r : BC.Value},
      m = n + 1 → w_r = .cyclicMutBorrow ℓ τ_r v_r → v_l.Compatible D τ_r →
      LayoutCompat D v_l w_r → RelF M MS D H Ω σ m π v_l w_r
  | cyclicResLoan : ∀ {m n : Nat} {π : Path} {v_l : Value} {w_r v_r : LLBC.Value}
      {ℓ : LLBC.LoanId} {τ : BC.Value},
      m = n + 1 → w_r = .cyclicResLoan ℓ τ v_r → σ.loan ℓ = some π →
      M (n + 1) π v_l v_r → LayoutCompat D v_l w_r → RelF M MS D H Ω σ m π v_l w_r
  | cyclicResBorrow : ∀ {m n : Nat} {π π' : Path} {w_l v_l : Value}
      {w_r v_r : LLBC.Value} {ℓ : LLBC.LoanId} {τ_l τ_r τ_f : BC.Value}
      {ρ_l : LLBC.Path},
      m = n + 1 → w_l = .ptr π' τ_l → w_r = .cyclicResBorrow ℓ τ_r →
      σ.loan ℓ = some π' → LLBC.EnvRead Ω ρ_l (.cyclicResLoan ℓ τ_f v_r) →
      HeapRead H π' v_l → v_l.Compatible D τ_r → M n π' v_l v_r →
      LayoutCompat D w_l w_r → RelF M MS D H Ω σ m π w_l w_r
  | box : ∀ {m n : Nat} {π : Path} {w_l v_l : Value} {w_r v_r : LLBC.Value}
      {b : LLBC.BoxId} {id_block : BlockId} {τ : BC.Value},
      m = n + 1 → w_l = .ptr ⟨id_block, []⟩ τ → w_r = .box b v_r →
      σ.box b = some id_block → HeapRead H ⟨id_block, []⟩ v_l →
      M n ⟨id_block, []⟩ v_l v_r → LayoutCompat D w_l w_r →
      RelF M MS D H Ω σ m π w_l w_r

variable {D : BC.DeclCtx} {H : Heap} {σ : IdSubst} {N J : LLBC.Value → LLBC.Value → Prop}
  {Side : LLBC.Value → Prop}

/-- Every value read below `v` satisfies `Side`. -/
def SideDeep (Side : LLBC.Value → Prop) (v : LLBC.Value) : Prop :=
  ∀ Q w, LLBC.Read v Q w → Side w

theorem SideDeep.read {v u : LLBC.Value} {P : LLBC.PathElems} (h : SideDeep Side v)
    (hr : LLBC.Read v P u) : SideDeep Side u :=
  fun Q w hw => h (P ++ Q) w (hr.append hw)

theorem SideDeep.self {v : LLBC.Value} (h : SideDeep Side v) : Side v :=
  h [] v (.base rfl rfl)

theorem SideDeep.ofEnv {Ω : LLBC.Env} (h : ∀ ρ v, LLBC.EnvRead Ω ρ v → Side v)
    {ρ : LLBC.Path} {v : LLBC.Value} (hr : LLBC.EnvRead Ω ρ v) : SideDeep Side v :=
  fun _ w hw => h _ w (hr.append hw)

/-- The transported relation: every rewrite of the LLBC value is related in the
    new environment. -/
def SkelM (D : BC.DeclCtx) (H : Heap) (Ω' : LLBC.Env) (σ : IdSubst)
    (N J : LLBC.Value → LLBC.Value → Prop) (Side : LLBC.Value → Prop)
    (n : Nat) (π : Path) (v_l : Value) (X : LLBC.Value) : Prop :=
  ∀ X', Skel N J X X' → SideDeep Side X' → Rel D H Ω' σ n π v_l X'

/-- `SkelM` for the shared-borrow target. -/
def SkelMS (D : BC.DeclCtx) (H : Heap) (Ω' : LLBC.Env) (σ : IdSubst)
    (N J : LLBC.Value → LLBC.Value → Prop) (Side : LLBC.Value → Prop)
    (n : Nat) (π' : Path) (τ : BC.Value) (X : LLBC.Value) : Prop :=
  ∀ X', Skel N J X X' → SideDeep Side X' → ShrBorrowTarget D H Ω' σ n π' τ X'

/-- The relation transported along a read correspondence. The environment
    hypotheses give, for every kept loan, its borrow in the new environment
    (`hMB`, `hCMB`) and, for every kept borrow, its loan (`hRL`, `hCRL`); every
    new shared loan comes from an old one (`hSL`); `hnode` rebuilds the relation
    at a node or jump step from one layer whose recursive premises are already
    transported. -/
theorem Rel.corr (hns : NodeStep D N) (hjl : ∀ {u u' : LLBC.Value}, J u u' → LayRel D u u')
    {Ω Ω' : LLBC.Env} (hside : ∀ ρ v, LLBC.EnvRead Ω' ρ v → Side v)
    (hMB : ∀ {ρ : LLBC.Path} {ℓ : LLBC.LoanId} {u : LLBC.Value} {τ : BC.Value},
      LLBC.EnvRead Ω ρ (.mutBorrow ℓ u) → Side (.mutLoan ℓ τ) →
      ∃ ρ' u', LLBC.EnvRead Ω' ρ' (.mutBorrow ℓ u') ∧ Skel N J u u')
    (hCMB : ∀ {ρ : LLBC.Path} {ℓ : LLBC.LoanId} {u : LLBC.Value} {τ_b τ : BC.Value},
      LLBC.EnvRead Ω ρ (.cyclicMutBorrow ℓ τ_b u) → Side (.cyclicMutLoan ℓ τ) →
      ∃ ρ' u', LLBC.EnvRead Ω' ρ' (.cyclicMutBorrow ℓ τ_b u') ∧ Skel N J u u')
    (hRL : ∀ {ρ : LLBC.Path} {ℓ : LLBC.LoanId} {u : LLBC.Value} {τ_f τ : BC.Value},
      LLBC.EnvRead Ω ρ (.resLoan ℓ u τ_f) → Side (.resBorrow ℓ τ) →
      ∃ ρ' u', LLBC.EnvRead Ω' ρ' (.resLoan ℓ u' τ_f) ∧ Skel N J u u')
    (hCRL : ∀ {ρ : LLBC.Path} {ℓ : LLBC.LoanId} {u : LLBC.Value} {τ_f τ : BC.Value},
      LLBC.EnvRead Ω ρ (.cyclicResLoan ℓ τ_f u) → Side (.cyclicResBorrow ℓ τ) →
      ∃ ρ' u', LLBC.EnvRead Ω' ρ' (.cyclicResLoan ℓ τ_f u') ∧ Skel N J u u')
    (hSL : ∀ {ρ' : LLBC.Path} {ℓ : LLBC.LoanId} {u' : LLBC.Value},
      LLBC.EnvRead Ω' ρ' (.shrLoan ℓ u') →
      ∃ ρ u, LLBC.EnvRead Ω ρ (.shrLoan ℓ u) ∧ Skel N J u u')
    (hnode : ∀ {n : Nat} {π : Path} {v_l : Value} {X X' : LLBC.Value},
      Step N J X X' → SideDeep Side X' →
      RelF (SkelM D H Ω' σ N J Side) (SkelMS D H Ω' σ N J Side) D H Ω σ n π v_l X →
      Rel D H Ω' σ n π v_l X')
    {n : Nat} {π : Path} {v_l : Value} {X : LLBC.Value} (h : Rel D H Ω σ n π v_l X) :
    SkelM D H Ω' σ N J Side n π v_l X := by
  have hlc : ∀ {v_l : Value} {X X' : LLBC.Value}, LayoutCompat D v_l X → Skel N J X X' →
      LayoutCompat D v_l X' := fun hc he => hc.layRel (he.layRel hns hjl)
  induction h using Rel.rec
    (motive_2 := fun n π' τ X (_ : ShrBorrowTarget D H Ω σ n π' τ X) =>
      SkelMS D H Ω' σ N J Side n π' τ X) with
  | zero hm =>
      intro X' _ _
      exact .zero hm
  | literal hm hl hr hc =>
      intro X' he hnd
      subst hr
      rcases he.lit_fwd with hX' | hnc
      · subst hX'
        exact .literal hm hl rfl hc
      · exact hnode hnc hnd (.literal hm hl rfl hc)
  | tuple hm hl hr hlen hrel hc ih =>
      intro X' he hnd
      subst hr
      rcases he.tuple_fwd with ⟨vs', hX', hlen', hall⟩ | hnc
      · subst hX'
        refine .tuple hm hl rfl (hlen.trans hlen') ?_ (hlc hc he)
        intro i hi
        have hi' : i < vs'.length := hlen' ▸ hlen ▸ hi
        exact ih i hi _ (hall i (hlen ▸ hi))
          (hnd.read (.fieldTuple rfl (List.getElem?_eq_getElem hi') rfl (.base rfl rfl)))
      · exact hnode hnc hnd (.tuple hm hl rfl hlen ih hc)
  | adt hm hl hr hlen hrel hc ih =>
      intro X' he hnd
      subst hr
      rcases he.adt_fwd with ⟨vs', hX', hlen', hall⟩ | hnc
      · subst hX'
        refine .adt hm hl rfl (hlen.trans hlen') ?_ (hlc hc he)
        intro i hi
        have hi' : i < vs'.length := hlen' ▸ hlen ▸ hi
        exact ih i hi _ (hall i (hlen ▸ hi))
          (hnd.read (.fieldAdt rfl (List.getElem?_eq_getElem hi') rfl (.base rfl rfl)))
      · exact hnode hnc hnd (.adt hm hl rfl hlen ih hc)
  | fnPtr hm hl hr hc =>
      intro X' he hnd
      subst hr
      rcases he.fnPtr_fwd with hX' | hnc
      · subst hX'
        exact .fnPtr hm hl rfl hc
      · exact hnode hnc hnd (.fnPtr hm hl rfl hc)
  | bottom hm hr hcompat hc =>
      intro X' he hnd
      subst hr
      rcases he.bot_fwd with hX' | hnc
      · subst hX'
        exact .bottom hm rfl hcompat hc
      · exact hnode hnc hnd (.bottom hm rfl hcompat hc)
  | shrLoan hm hr hσ hrel hc ih =>
      intro X' he hnd
      subst hr
      rcases he.shrLoan_fwd hns with ⟨v_r', hX', hv⟩ | hJ
      · subst hX'
        exact .shrLoan hm rfl hσ (ih _ hv (hnd.read (.shrLoan rfl rfl (.base rfl rfl))))
          (hlc hc he)
      · exact hnode (Or.inr hJ) hnd (.shrLoan hm rfl hσ ih hc)
  | mutLoan hm hr hσ hborrow hrel hc ih =>
      intro X' he hnd
      subst hr
      rcases he.mutLoan_fwd hns with hX' | hJ
      · subst hX'
        obtain ⟨ρ', u', hborrow', hu⟩ := hMB hborrow hnd.self
        exact .mutLoan hm rfl hσ hborrow'
          (ih _ hu ((SideDeep.ofEnv hside hborrow').read (.mutBorrow rfl rfl (.base rfl rfl))))
          hc
      · exact hnode (Or.inr hJ) hnd (.mutLoan hm rfl hσ hborrow ih hc)
  | mutBorrow hm hl hr hσ hheap hrel hc ih =>
      intro X' he hnd
      subst hr
      rcases he.mutBorrow_fwd hns with ⟨v_r', hX', hv⟩ | hJ
      · subst hX'
        exact .mutBorrow hm hl rfl hσ hheap
          (ih _ hv (hnd.read (.mutBorrow rfl rfl (.base rfl rfl)))) (hlc hc he)
      · exact hnode (Or.inr hJ) hnd (.mutBorrow hm hl rfl hσ hheap ih hc)
  | shrBorrow hm hl hr hσ htarget hc ih =>
      intro X' he hnd
      subst hr
      rcases he.shrBorrow_fwd with hX' | hnc
      · subst hX'
        refine .shrBorrow hm hl rfl hσ ?_ hc
        intro ρ_l v_r' hread'
        obtain ⟨ρ, v_r, hread, hev⟩ := hSL hread'
        exact ih ρ v_r hread _ hev
          ((SideDeep.ofEnv hside hread').read (.shrLoan rfl rfl (.base rfl rfl)))
      · exact hnode hnc hnd (.shrBorrow hm hl rfl hσ ih hc)
  | resLoan hm hr hσ hrel hc ih =>
      intro X' he hnd
      subst hr
      rcases he.resLoan_fwd with ⟨v_r', hX', hv⟩ | hnc
      · subst hX'
        exact .resLoan hm rfl hσ (ih _ hv (hnd.read (.resLoan rfl rfl (.base rfl rfl))))
          (hlc hc he)
      · exact hnode hnc hnd (.resLoan hm rfl hσ ih hc)
  | resBorrow hm hl hr hσ hloan hheap hcompat hrel hc ih =>
      intro X' he hnd
      subst hr
      rcases he.resBorrow_fwd with hX' | hnc
      · subst hX'
        obtain ⟨ρ', u', hloan', hu⟩ := hRL hloan hnd.self
        exact .resBorrow hm hl rfl hσ hloan' hheap hcompat
          (ih _ hu ((SideDeep.ofEnv hside hloan').read (.resLoan rfl rfl (.base rfl rfl)))) hc
      · exact hnode hnc hnd (.resBorrow hm hl rfl hσ hloan hheap hcompat ih hc)
  | cyclicMutLoan hm hr hσ hborrow hrel hc ih =>
      intro X' he hnd
      subst hr
      rcases he.cyclicMutLoan_fwd hns with hX' | hJ
      · subst hX'
        obtain ⟨ρ', u', hborrow', hu⟩ := hCMB hborrow hnd.self
        exact .cyclicMutLoan hm rfl hσ hborrow'
          (ih _ hu ((SideDeep.ofEnv hside hborrow').read
            (.cyclicMutBorrow rfl rfl (.base rfl rfl)))) hc
      · exact hnode (Or.inr hJ) hnd (.cyclicMutLoan hm rfl hσ hborrow ih hc)
  | cyclicMutBorrow hm hr hcompat hc =>
      intro X' he hnd
      subst hr
      rcases he.cyclicMutBorrow_fwd hns with ⟨v_r', hX', _⟩ | hJ
      · subst hX'
        exact .cyclicMutBorrow hm rfl hcompat (hlc hc he)
      · exact hnode (Or.inr hJ) hnd (.cyclicMutBorrow hm rfl hcompat hc)
  | cyclicResLoan hm hr hσ hrel hc ih =>
      intro X' he hnd
      subst hr
      rcases he.cyclicResLoan_fwd with ⟨v_r', hX', hv⟩ | hnc
      · subst hX'
        exact .cyclicResLoan hm rfl hσ
          (ih _ hv (hnd.read (.cyclicResLoan rfl rfl (.base rfl rfl)))) (hlc hc he)
      · exact hnode hnc hnd (.cyclicResLoan hm rfl hσ ih hc)
  | cyclicResBorrow hm hl hr hσ hloan hheap hcompat hrel hc ih =>
      intro X' he hnd
      subst hr
      rcases he.cyclicResBorrow_fwd with hX' | hnc
      · subst hX'
        obtain ⟨ρ', u', hloan', hu⟩ := hCRL hloan hnd.self
        exact .cyclicResBorrow hm hl rfl hσ hloan' hheap hcompat
          (ih _ hu ((SideDeep.ofEnv hside hloan').read
            (.cyclicResLoan rfl rfl (.base rfl rfl)))) hc
      · exact hnode hnc hnd (.cyclicResBorrow hm hl rfl hσ hloan hheap hcompat ih hc)
  | box hm hl hr hσ hheap hrel hc ih =>
      intro X' he hnd
      subst hr
      rcases he.box_fwd hns with ⟨v_r', hX', hv⟩ | hJ
      · subst hX'
        exact .box hm hl rfl hσ hheap (ih _ hv (hnd.read (.derefBox rfl rfl (.base rfl rfl))))
          (hlc hc he)
      · exact hnode (Or.inr hJ) hnd (.box hm hl rfl hσ hheap ih hc)
  | intro hheap hcompat hrel ih =>
      intro X' he hnd
      exact .intro hheap hcompat (ih _ he hnd)

/-- The relation is preserved by a skeleton-preserving rewrite, given a way to
    rebuild it at a rewritten node (`hnode`) and the consistency of reserved
    loans with their borrows (`hres`, `hcres`). -/
theorem Rel.skel (hns : NodeStep D N) {Ω Ω' : LLBC.Env} (hΩ : EnvSkel N NoJump Ω Ω')
    (hside : ∀ ρ v, LLBC.EnvRead Ω' ρ v → Side v)
    (hres : ∀ {ℓ : LLBC.LoanId} {v w' : LLBC.Value} {τ τ_r : BC.Value},
      NodeCase N NoJump (.resLoan ℓ v τ) w' → Side (.resBorrow ℓ τ_r) → False)
    (hcres : ∀ {ℓ : LLBC.LoanId} {v w' : LLBC.Value} {τ τ_r : BC.Value},
      NodeCase N NoJump (.cyclicResLoan ℓ τ v) w' → Side (.cyclicResBorrow ℓ τ_r) → False)
    (hnode : ∀ {n : Nat} {π : Path} {v_l : Value} {X X' : LLBC.Value},
      NodeCase N NoJump X X' → SideDeep Side X' →
      RelF (SkelM D H Ω' σ N NoJump Side) (SkelMS D H Ω' σ N NoJump Side) D H Ω σ n π v_l X →
      Rel D H Ω' σ n π v_l X')
    {n : Nat} {π : Path} {v_l : Value} {X : LLBC.Value} (h : Rel D H Ω σ n π v_l X) :
    SkelM D H Ω' σ N NoJump Side n π v_l X := by
  have hcp : ∀ {u u' : LLBC.Value}, N u u' → ∀ i, childPath u' i = childPath u i :=
    hns.childPath
  refine Rel.corr hns (fun h => (h : False).elim) hside ?_ ?_ ?_ ?_ ?_ ?_ h
  · intro ρ ℓ u τ hb _
    obtain ⟨w', hb', hw⟩ := hΩ.read_fwd hcp hb
    rcases hw.mutBorrow_fwd hns with ⟨u', hw', hu⟩ | hJ
    · subst hw'
      exact ⟨ρ, u', hb', hu⟩
    · exact (hJ : False).elim
  · intro ρ ℓ u τ_b τ hb _
    obtain ⟨w', hb', hw⟩ := hΩ.read_fwd hcp hb
    rcases hw.cyclicMutBorrow_fwd hns with ⟨u', hw', hu⟩ | hJ
    · subst hw'
      exact ⟨ρ, u', hb', hu⟩
    · exact (hJ : False).elim
  · intro ρ ℓ u τ_f τ hl hs
    obtain ⟨w', hl', hw⟩ := hΩ.read_fwd hcp hl
    rcases hw.resLoan_fwd with ⟨u', hw', hu⟩ | hnc | hJ
    · subst hw'
      exact ⟨ρ, u', hl', hu⟩
    · exact (hres hnc hs).elim
    · exact (hJ : False).elim
  · intro ρ ℓ u τ_f τ hl hs
    obtain ⟨w', hl', hw⟩ := hΩ.read_fwd hcp hl
    rcases hw.cyclicResLoan_fwd with ⟨u', hw', hu⟩ | hnc | hJ
    · subst hw'
      exact ⟨ρ, u', hl', hu⟩
    · exact (hcres hnc hs).elim
    · exact (hJ : False).elim
  · intro ρ' ℓ u' hl
    obtain ⟨w, hl', hw⟩ := hΩ.read_bwd hcp hl
    obtain ⟨u, hw', hu⟩ := hw.shrLoan_bwd hns
    subst hw'
    exact ⟨ρ', u, hl', hu⟩
  · intro n π v_l X X' hst hnd hf
    rcases hst with hnc | hJ
    · exact hnode hnc hnd hf
    · exact (hJ : False).elim

theorem EnvRel.skel {Ω Ω' : LLBC.Env}
    (htrans : ∀ {n π v_l X}, Rel D H Ω σ n π v_l X → SkelM D H Ω' σ N J Side n π v_l X)
    {m : Nat} {Ω_l : Env} {Ω_r : LLBC.Env} (h : EnvRel D H Ω σ m Ω_l Ω_r) :
    ∀ Ω'_r : LLBC.Env, List.Forall₂ (ElemSkel N J) Ω_r.elems Ω'_r.elems →
      (∀ i v, Ω'_r.lookup i = some v → SideDeep Side v) →
      EnvRel D H Ω' σ m Ω_l Ω'_r := by
  induction h with
  | envZero hm =>
      intro Ω'_r _ _
      exact .envZero hm
  | empty hm hl hr =>
      intro Ω'_r hF _
      subst hr
      obtain ⟨es'⟩ := Ω'_r
      cases hF
      exact .empty hm hl rfl
  | frame hm hl hr _ ih =>
      intro Ω'_r hF hnd
      subst hr
      obtain ⟨es'⟩ := Ω'_r
      cases hF with
      | cons he hF' =>
          cases he with
          | binding h1 => cases h1
          | frame _ h2 =>
              subst h2
              refine .frame hm hl rfl (ih ⟨_⟩ hF' ?_)
              intro i v hv
              exact hnd (i + 1) v (by simpa [LLBC.Env.lookup] using hv)
  | binder hm hl hr hheap hrel _ ih =>
      intro Ω'_r hF hnd
      subst hr
      obtain ⟨es'⟩ := Ω'_r
      cases hF with
      | cons he hF' =>
          cases he with
          | frame h1 => cases h1
          | binding h1 h2 hv =>
              cases h1
              subst h2
              refine .binder hm hl rfl hheap
                (htrans hrel _ hv (hnd 0 _ (by simp [LLBC.Env.lookup]))) (ih ⟨_⟩ hF' ?_)
              intro i v hv'
              exact hnd (i + 1) v (by simpa [LLBC.Env.lookup] using hv')
  | anon hm hr _ ih =>
      intro Ω'_r hF hnd
      subst hr
      obtain ⟨es'⟩ := Ω'_r
      cases hF with
      | cons he hF' =>
          cases he with
          | frame h1 => cases h1
          | binding h1 h2 =>
              cases h1
              subst h2
              refine .anon hm rfl (ih ⟨_⟩ hF' ?_)
              intro i v hv'
              exact hnd (i + 1) v (by simpa [LLBC.Env.lookup] using hv')


/-! ## Storage separation -/

theorem Skel.hasField_fwd (hns : NodeStep D N) {v v' : LLBC.Value} {i : Nat}
    (he : Skel N NoJump v v') (h : HasField v i) : HasField v' i := by
  cases he with
  | jump hJ => exact hJ.elim
  | refl hv =>
      subst hv
      exact h
  | node hN => exact absurd h (hns.hasField hN i).1
  | tuple hv hv' hlen =>
      subst hv hv'
      rcases h with ⟨vs, hv, hi⟩ | ⟨T, c, τs, vs, hv, hi⟩
      · cases hv
        exact Or.inl ⟨_, rfl, hlen ▸ hi⟩
      · cases hv
  | adt hv hv' hlen =>
      subst hv hv'
      rcases h with ⟨vs, hv, hi⟩ | ⟨T, c, τs, vs, hv, hi⟩
      · cases hv
      · cases hv
        exact Or.inr ⟨_, _, _, _, rfl, hlen ▸ hi⟩
  | mutBorrow hv | cyclicMutBorrow hv | shrLoan hv | resLoan hv | cyclicResLoan hv | box hv =>
      subst hv
      rcases h with ⟨vs, hv, _⟩ | ⟨T, c, τs, vs, hv, _⟩
      · cases hv
      · cases hv

theorem Skel.transparentLoan_fwd (hns : NodeStep D N) {v v' : LLBC.Value}
    (he : Skel N NoJump v v') (h : TransparentLoan v) : TransparentLoan v' := by
  cases he with
  | jump hJ => exact hJ.elim
  | refl hv =>
      subst hv
      exact h
  | node hN => exact (hns.transparentLoan hN).mpr h
  | shrLoan _ hv' => exact Or.inl ⟨_, _, hv'⟩
  | resLoan _ hv' => exact Or.inr (Or.inl ⟨_, _, _, hv'⟩)
  | cyclicResLoan _ hv' => exact Or.inr (Or.inr ⟨_, _, _, hv'⟩)
  | tuple hv | adt hv | mutBorrow hv | cyclicMutBorrow hv | box hv =>
      subst hv
      rcases h with ⟨_, _, h⟩ | ⟨_, _, _, h⟩ | ⟨_, _, _, h⟩
      · cases h
      · cases h
      · cases h

theorem MatchedBinder.skel_bwd {x : String} {id_block : BlockId} {Ω_l : Env}
    {es' : List LLBC.EnvElem} {i : Nat} (h : MatchedBinder x id_block Ω_l es' i) :
    ∀ {es : List LLBC.EnvElem}, List.Forall₂ (ElemSkel N J) es es' →
      MatchedBinder x id_block Ω_l es i := by
  induction h with
  | here hl hr hi =>
      intro es hF
      subst hr
      cases hF with
      | cons he _ =>
          cases he with
          | frame _ h2 => cases h2
          | binding h1 h2 =>
              cases h2
              subst h1
              exact .here hl rfl hi
  | frame hl hr _ hi ih =>
      intro es hF
      subst hr
      cases hF with
      | cons he hF' =>
          cases he with
          | frame h1 =>
              subst h1
              exact .frame hl rfl (ih hF') hi
          | binding _ h2 => cases h2
  | binder hl hr _ hi ih =>
      intro es hF
      subst hr
      cases hF with
      | cons he hF' =>
          cases he with
          | frame _ h2 => cases h2
          | binding h1 h2 =>
              cases h2
              subst h1
              exact .binder hl rfl (ih hF') hi
  | anon hr _ hi ih =>
      intro es hF
      subst hr
      cases hF with
      | cons he hF' =>
          cases he with
          | frame _ h2 => cases h2
          | binding h1 h2 =>
              cases h2
              subst h1
              exact .anon rfl (ih hF') hi

theorem Loc.skel_bwd (hns : NodeStep D N) {Ω_l : Env} {Ω Ω' : LLBC.Env}
    (hΩ : EnvSkel N NoJump Ω Ω') {ρ : LLBC.Path} {π : Path} (h : Loc Ω_l Ω' σ ρ π) :
    Loc Ω_l Ω σ ρ π := by
  have hJ : ∀ {u u' : LLBC.Value}, NoJump u u' → ¬ NoJump u u' := fun h => h.elim
  induction h with
  | binder hm hρ hπ => exact .binder (hm.skel_bwd hΩ) hρ hπ
  | loan hread hloan hσ =>
      obtain ⟨w, hread', he⟩ := hΩ.read_bwd hns.childPath hread
      exact .loan hread' ((he.agree hns hJ).loan hloan) hσ
  | mutBorrow hread hσ hρ =>
      obtain ⟨w, hread', he⟩ := hΩ.read_bwd hns.childPath hread
      obtain ⟨v, hv, _⟩ := he.mutBorrow_bwd hns
      subst hv
      exact .mutBorrow hread' hσ hρ
  | cyclicMutBorrow hread hσ hρ =>
      obtain ⟨w, hread', he⟩ := hΩ.read_bwd hns.childPath hread
      obtain ⟨v, hv, _⟩ := he.cyclicMutBorrow_bwd hns
      subst hv
      exact .cyclicMutBorrow hread' hσ hρ
  | box hread hσ hρ hπ =>
      obtain ⟨w, hread', he⟩ := hΩ.read_bwd hns.childPath hread
      obtain ⟨v, hv, _⟩ := he.box_bwd hns
      subst hv
      exact .box hread' hσ hρ hπ
  | field _ hread hf hρ hπ ih =>
      obtain ⟨w, hread', he⟩ := hΩ.read_bwd hns.childPath hread
      exact .field ih hread' ((he.agree hns hJ).hasField hf) hρ hπ
  | transparentLoan _ hread ht hρ ih =>
      obtain ⟨w, hread', he⟩ := hΩ.read_bwd hns.childPath hread
      exact .transparentLoan ih hread' ((he.agree hns hJ).transparentLoan ht) hρ

theorem InPlace.skel_fwd (hns : NodeStep D N) {Ω Ω' : LLBC.Env} (hΩ : EnvSkel N NoJump Ω Ω')
    {ρ ρ' : LLBC.Path} {Pi : PathElems} (h : InPlace Ω ρ Pi ρ') : InPlace Ω' ρ Pi ρ' := by
  induction h with
  | base hPi hρ => exact .base hPi hρ
  | field hread hf _ hPi ih =>
      obtain ⟨w', hread', he⟩ := hΩ.read_fwd hns.childPath hread
      exact .field hread' (he.hasField_fwd hns hf) ih hPi
  | transparentLoan hread ht _ ih =>
      obtain ⟨w', hread', he⟩ := hΩ.read_fwd hns.childPath hread
      exact .transparentLoan hread' (he.transparentLoan_fwd hns ht) ih
  | mutLoan hloan hborrow _ ih =>
      obtain ⟨w', hloan', he⟩ := hΩ.read_fwd hns.childPath hloan
      rcases he.mutLoan_fwd hns with hw' | hJ
      · subst hw'
        obtain ⟨u', hborrow', hu⟩ := hΩ.read_fwd hns.childPath hborrow
        rcases hu.mutBorrow_fwd hns with ⟨w₀, hw₀, _⟩ | hJ
        · subst hw₀
          exact .mutLoan hloan' hborrow' ih
        · exact hJ.elim
      · exact hJ.elim
  | cyclicMutLoan hloan hborrow _ ih =>
      obtain ⟨w', hloan', he⟩ := hΩ.read_fwd hns.childPath hloan
      rcases he.cyclicMutLoan_fwd hns with hw' | hJ
      · subst hw'
        obtain ⟨u', hborrow', hu⟩ := hΩ.read_fwd hns.childPath hborrow
        rcases hu.cyclicMutBorrow_fwd hns with ⟨w₀, hw₀, _⟩ | hJ
        · subst hw₀
          exact .cyclicMutLoan hloan' hborrow' ih
        · exact hJ.elim
      · exact hJ.elim

/-- Storage separation transported along a read correspondence: `Loc` maps
    back along `g` (`hloc`), and in-place containment maps forward from the
    images of new paths (`hinpl`). -/
theorem Separated.corr {A : LLBC.Value → LLBC.Value → Prop} (hops : AgreeOps D A) {Ω_l : Env}
    {Ω Ω' : LLBC.Env} (g : LLBC.Path → LLBC.Path) (h : Separated Ω_l Ω σ)
    (hbwd : ∀ ρ' w', LLBC.EnvRead Ω' ρ' w' → ∃ w, LLBC.EnvRead Ω (g ρ') w ∧ A w w')
    (hloc : ∀ ρ' π, Loc Ω_l Ω' σ ρ' π → Loc Ω_l Ω σ (g ρ') π)
    (hinpl : ∀ ρ₁ ρ₂ Pi w₁ w₂, LLBC.EnvRead Ω' ρ₁ w₁ → LLBC.EnvRead Ω' ρ₂ w₂ →
      InPlace Ω (g ρ₁) Pi (g ρ₂) → InPlace Ω' ρ₁ Pi ρ₂) :
    Separated Ω_l Ω' σ where
  locUnique ρ π π' hl hl' := h.locUnique (g ρ) π π' (hloc _ _ hl) (hloc _ _ hl')
  inPlace ρ ρ' π Pi v v' hl hl' hr hr' hc hc' := by
    obtain ⟨w, hw, he⟩ := hbwd _ _ hr
    obtain ⟨w', hw', he'⟩ := hbwd _ _ hr'
    exact hinpl _ _ _ _ _ hr hr' (h.inPlace _ _ π Pi w w' (hloc _ _ hl) (hloc _ _ hl') hw hw'
      (hops.concreteCell he hc) (hops.concreteCell he' hc'))
  boxFresh := h.boxFresh
  blocksDistinct := h.blocksDistinct

theorem Separated.skel (hns : NodeStep D N) {Ω_l : Env} {Ω Ω' : LLBC.Env}
    (hΩ : EnvSkel N NoJump Ω Ω') (h : Separated Ω_l Ω σ) : Separated Ω_l Ω' σ := by
  have hJ : ∀ {u u' : LLBC.Value}, NoJump u u' → ¬ NoJump u u' := fun h => h.elim
  refine Separated.corr (Agree.ops hns (fun h => (h : False).elim)) id h ?_
    (fun _ _ hl => hl.skel_bwd hns hΩ) ?_
  · intro ρ' w' hr
    obtain ⟨w, hw, he⟩ := hΩ.read_bwd hns.childPath hr
    exact ⟨w, hw, he.agree hns hJ⟩
  · intro ρ₁ ρ₂ Pi _ _ _ _ hin
    exact hin.skel_fwd hns hΩ

end BorrowCheck.PL.Sim

end
