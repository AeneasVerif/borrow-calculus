module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.VState

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # Dropping a literal pending root (`Rv-BoolNot`, `Rv-BinOp-Arith`, `Rv-BinOp-Cmp`,
`Rv-BinOp-BoolCmp`)

The operands of the scalar rvalues evaluate to literals; the literal pending
root is dropped and the virtual state returns to the actual one. -/

variable {D : BC.DeclCtx} {Ω : LLBC.Env}

theorem BorrowDep.shift {b : LLBC.Binder} {w : LLBC.Value} {ℓ ℓ' : LLBC.LoanId} {k : Nat}
    (h : BorrowDep Ω ℓ ℓ' k) : BorrowDep (Ω.cons b w) ℓ ℓ' k := by
  induction h with
  | borrow hread hcur hpath hex hk => exact .borrow hread.shift hcur hpath hex hk
  | loan hread hcur hpath hex hk => exact .loan hread.shift hcur hpath hex hk
  | trans _ _ hn ih₁ ih₂ => exact .trans ih₁ ih₂ hn

theorem lit_read {lv : BC.Literal.Val} {X : LLBC.PathElems} {x : LLBC.Value}
    (h : LLBC.Read (.lit lv) X x) : X = [] ∧ x = .lit lv := by
  cases h with
  | base hX hx => exact ⟨hX, hx⟩
  | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv
  | cyclicResLoan hv | fieldTuple hv | fieldAdt hv => cases hv

theorem EnvInv.unshiftLit {b : LLBC.Binder} {lv : BC.Literal.Val}
    (h : EnvInv D (Ω.cons b (.lit lv))) : EnvInv D Ω where
  layoutWf b' v hm := h.layoutWf b' v (by
    simp only [LLBC.Env.cons, LLBC.Env.bindings, List.filterMap_cons, List.mem_cons]
    exact .inr hm)
  loanUnique ρ ρ' v v' ℓ hr hr' hl hl' :=
    shift_inj (h.loanUnique _ _ v v' ℓ hr.shift hr'.shift hl hl')
  exclusiveUnique ρ ρ' v v' ℓ hr hr' hl hl' :=
    shift_inj (h.exclusiveUnique _ _ v v' ℓ hr.shift hr'.shift hl hl')
  exclusiveLoanLinked ρ v_l ℓ hr hl := by
    obtain ⟨ρ', v_b, hb, hlink⟩ := h.exclusiveLoanLinked _ v_l ℓ hr.shift hl
    rcases EnvRead.cons_cases hb with ⟨X, _, hX⟩ | ⟨ρ₀, _, h₀⟩
    · obtain ⟨_, rfl⟩ := lit_read hX
      obtain ⟨_, _, _, heb⟩ := hlink.ids
      cases heb
    · exact ⟨ρ₀, v_b, h₀, hlink⟩
  exclusiveLinked ρ v_b ℓ hr hl := by
    obtain ⟨ρ', v_l, hl', hlink⟩ := h.exclusiveLinked _ v_b ℓ hr.shift hl
    rcases EnvRead.cons_cases hl' with ⟨X, _, hX⟩ | ⟨ρ₀, _, h₀⟩
    · obtain ⟨_, rfl⟩ := lit_read hX
      obtain ⟨_, hel, _, _⟩ := hlink.ids
      cases hel
    · exact ⟨ρ₀, v_l, h₀, hlink⟩
  shrBorrowLoan ρ_b ρ_l ℓ τ v_l hb hl hloan :=
    h.shrBorrowLoan _ _ ℓ τ v_l hb.shift hl.shift hloan
  boxUnique ρ ρ' b' v w hr hr' := shift_inj (h.boxUnique _ _ b' v w hr.shift hr'.shift)
  acyclic ℓ k hd := h.acyclic ℓ k hd.shift

section Pop

variable {S : State} {tmp : String} {φ : BlockId} {v_l : Value} {lv : BC.Literal.Val}
  {σ : IdSubst}

theorem MatchedBinder.shiftLit {x : String} {i : BlockId} {j : Nat}
    (hm : MatchedBinder x i S.env Ω.elems j) :
    MatchedBinder x i (.binding tmp φ :: S.env) (Ω.cons (.named tmp) (.lit lv)).elems (j + 1) :=
  .binder rfl rfl hm rfl

theorem Loc.shiftLit {ρ : LLBC.Path} {q : Path} (h : Loc S.env Ω σ ρ q) :
    Loc (.binding tmp φ :: S.env) (Ω.cons (.named tmp) (.lit lv)) σ (shift ρ) q := by
  induction h with
  | binder hm hρ hπ =>
      subst hρ hπ
      exact .binder hm.shiftLit rfl rfl
  | loan hread hloan hσ => exact .loan hread.shift hloan hσ
  | mutBorrow hread hσ hρ =>
      subst hρ
      exact .mutBorrow hread.shift hσ rfl
  | cyclicMutBorrow hread hσ hρ =>
      subst hρ
      exact .cyclicMutBorrow hread.shift hσ rfl
  | box hread hσ hρ hπ =>
      subst hρ hπ
      exact .box hread.shift hσ rfl rfl
  | field _ hread hf hρ hπ ih =>
      subst hρ hπ
      exact .field ih hread.shift hf rfl rfl
  | transparentLoan _ hread ht hρ ih =>
      subst hρ
      exact .transparentLoan ih hread.shift ht rfl

theorem InPlace.unshiftLit {Pi : PathElems} {x y : LLBC.Path}
    (h : InPlace (Ω.cons (.named tmp) (.lit lv)) x Pi y) :
    ∀ {a c : LLBC.Path}, x = Sim.shift a → y = Sim.shift c → InPlace Ω a Pi c := by
  induction h with
  | base hPi hρ =>
      intro a c hx hy
      subst hρ
      rw [hx] at hy
      exact .base hPi (shift_inj hy).symm
  | field hread hf _ hPi ih =>
      intro a c hx hy
      subst hx
      exact .field hread.unshift hf (ih (shift_snoc _ _) hy) hPi
  | transparentLoan hread ht _ ih =>
      intro a c hx hy
      subst hx
      exact .transparentLoan hread.unshift ht (ih (shift_snoc _ _) hy)
  | mutLoan hl hb _ ih =>
      intro a c hx hy
      subst hx
      rcases EnvRead.cons_cases hb with ⟨X, _, hX⟩ | ⟨ρ₀, rfl, h₀⟩
      · cases (lit_read hX).2
      · exact .mutLoan hl.unshift h₀ (ih (shift_snoc _ _) hy)
  | cyclicMutLoan hl hb _ ih =>
      intro a c hx hy
      subst hx
      rcases EnvRead.cons_cases hb with ⟨X, _, hX⟩ | ⟨ρ₀, rfl, h₀⟩
      · cases (lit_read hX).2
      · exact .cyclicMutLoan hl.unshift h₀ (ih (shift_snoc _ _) hy)

theorem Reach.shiftLit {ρ : LLBC.Path} (h : Reach Ω ρ) :
    Reach (Ω.cons (.named tmp) (.lit lv)) (shift ρ) := by
  induction h with
  | root hget hρ =>
      subst hρ
      exact .root (by simpa [LLBC.Env.cons] using hget) rfl
  | child _ hread hstep he hρ ih =>
      subst hρ
      exact .child ih hread.shift hstep he rfl
  | mutLoan _ hread hb hρ ih =>
      subst hρ
      exact .mutLoan ih hread.shift hb.shift rfl
  | cyclicMutLoan _ hread hb hρ ih =>
      subst hρ
      exact .cyclicMutLoan ih hread.shift hb.shift rfl
  | shrBorrow _ hread hl hρ ih =>
      subst hρ
      exact .shrBorrow ih hread.shift hl.shift rfl
  | resBorrow _ hread hl hρ ih =>
      subst hρ
      exact .resBorrow ih hread.shift hl.shift rfl
  | cyclicResBorrow _ hread hl hρ ih =>
      subst hρ
      exact .cyclicResBorrow ih hread.shift hl.shift rfl

/-- Storage chains from a binding below the literal root stay below it. -/
theorem SStep.chain_pos {a m : LLBC.Path}
    (hc : Relation.ReflTransGen (SStep (Ω.cons (.named tmp) (.lit lv))) a m) (ha : a.pos ≠ 0) :
    m.pos ≠ 0 := by
  induction hc with
  | refl => exact ha
  | tail _ hs ih =>
      cases hs with
      | loan _ _ hb =>
          subst hb
          exact ih
      | mutLoan _ hb hm =>
          subst hm
          rcases EnvRead.cons_cases hb with ⟨X, hX, hX'⟩ | ⟨ρ₀, rfl, _⟩
          · cases (lit_read hX').2
          · exact Nat.succ_ne_zero _
      | cyclicMutLoan _ hb hm =>
          subst hm
          rcases EnvRead.cons_cases hb with ⟨X, hX, hX'⟩ | ⟨ρ₀, rfl, _⟩
          · cases (lit_read hX').2
          · exact Nat.succ_ne_zero _

theorem VInv.popLit
    (h : VInv D S tmp (S.heap.update φ (.value v_l)) [.binding tmp φ]
      (Ω.cons (.named tmp) (.lit lv))) :
    EnvInv D Ω ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω σ ∧
      ∀ n, EnvRel D S.heap Ω σ n S.env Ω := by
  obtain ⟨σ, hn⟩ := h.nInv
  have henv : EnvInv D Ω := hn.env.unshiftLit
  have hφS : φ ∉ S.heap.dom := (h.pend tmp φ (List.mem_cons_self ..)).2.1
  have hsep : Separated S.env Ω σ :=
    { locUnique := fun ρ q q' hl hl' => hn.sep.locUnique _ _ _ hl.shiftLit hl'.shiftLit
      inPlace := fun ρ ρ' q Pi v v' hl hl' hr hr' hc hc' =>
        (hn.sep.inPlace _ _ q Pi v v' hl.shiftLit hl'.shiftLit hr.shift hr'.shift hc
          hc').unshiftLit rfl rfl
      boxFresh := fun b i x hb hm => hn.sep.boxFresh b i x hb (List.mem_cons_of_mem _ hm)
      blocksDistinct := by
        have hnd := hn.sep.blocksDistinct
        change ((EnvElem.binding tmp φ :: S.env).filterMap _).Nodup at hnd
        rw [List.filterMap_cons] at hnd
        exact (List.nodup_cons.mp hnd).2 }
  have hroot : Loc (.binding tmp φ :: S.env) (Ω.cons (.named tmp) (.lit lv)) σ ⟨0, []⟩ ⟨φ, []⟩ :=
    .binder (.here rfl rfl rfl) rfl rfl
  have hreal : ∀ ρ q, Loc S.env Ω σ ρ q → q.id_block ≠ φ := by
    intro ρ q hl hq
    obtain ⟨u, hu⟩ : ∃ u, LLBC.EnvRead Ω ρ u := by
      induction hl with
      | binder hm hρ =>
          subst hρ
          obtain ⟨v, hget⟩ := hm.get
          exact ⟨v, .base (by simp [LLBC.Env.lookup, hget]) (.base rfl rfl)⟩
      | loan hread => exact ⟨_, hread⟩
      | mutBorrow hread _ hρ =>
          subst hρ
          exact ⟨_, hread.append (.mutBorrow rfl rfl (.base rfl rfl))⟩
      | cyclicMutBorrow hread _ hρ =>
          subst hρ
          exact ⟨_, hread.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))⟩
      | box hread _ hρ =>
          subst hρ
          exact ⟨_, hread.append (.derefBox rfl rfl (.base rfl rfl))⟩
      | field _ hread hf hρ =>
          subst hρ
          obtain ⟨w, hw⟩ := hf.read
          exact ⟨w, hread.append hw⟩
      | transparentLoan _ hread ht hρ =>
          subst hρ
          obtain ⟨w, hw⟩ := ht.read
          exact ⟨w, hread.append hw⟩
    have hl' : Loc (.binding tmp φ :: S.env) (Ω.cons (.named tmp) (.lit lv)) σ (shift ρ)
        ((⟨φ, []⟩ : Path) ++ q.projs) := by
      have := hl.shiftLit (tmp := tmp) (φ := φ) (lv := lv)
      obtain ⟨b, P⟩ := q
      change b = φ at hq
      subst hq
      exact this
    obtain ⟨m', hch, hm'⟩ := Separated.owned hn.env hn.sep hn.σl (root_read Ω tmp (.lit lv))
      (LLBC.Overwritable.lit (Ω := Ω) rfl) hroot _ _ _ hl' hu.shift
    obtain ⟨X, _, hX⟩ := hm'
    exact SStep.chain_pos hch (Nat.succ_ne_zero _) (by rw [hX]; rfl)
  refine ⟨henv, h.closed, σ, hsep, EnvRel.ofLocal henv ((hn.rel 1).aligned.uncons) ?_⟩
  intro ρ q hr hl
  obtain ⟨u, x, hu, hx, hok, _⟩ := Reach.localOK hn.env hn.sep hn.rel hr.shiftLit hl.shiftLit
  have hqφ := hreal ρ q hl
  have hnp : ∀ π' τ, x = .ptr π' τ → HeapRead (S.heap.update φ (.value v_l)) π' (.ptr π' τ) →
      True := fun _ _ _ _ => trivial
  have hptrR : ∀ π' τ v', x = .ptr π' τ → HeapRead (S.heap.update φ (.value v_l)) π' v' →
      HeapRead S.heap π' v' := by
    intro π' τ v' hxp hh
    have hd := h.ptr_dom (hxp ▸ hx)
    exact (HeapRead.update_ne (fun (he : π'.id_block = φ) => hφS (he ▸ hd))).mp hh
  refine ⟨u, x, hu.unshift, (HeapRead.update_ne hqφ).mp hx, ?_⟩
  clear hnp
  refine hok.transportPL (R := fun a c => a = c) (.refl rfl) (LayRel.refl u) (PLayRel.refl x)
    (fun _ _ _ _ => rfl) (fun vs _ he => ⟨vs, he, rfl⟩) (fun _ _ _ vs _ he => ⟨vs, he, rfl⟩)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ hp => hp) (fun _ _ _ _ hp _ => hp)
    (fun _ _ hb => hb)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro ℓ τ ρ_b w _ hb
    rcases EnvRead.cons_cases hb with ⟨X, _, hX⟩ | ⟨ρ₀, _, h₀⟩
    · cases (lit_read hX).2
    · exact ⟨ρ₀, w, h₀⟩
  · intro ℓ τ ρ_b τ_b w _ hb
    rcases EnvRead.cons_cases hb with ⟨X, _, hX⟩ | ⟨ρ₀, _, h₀⟩
    · cases (lit_read hX).2
    · exact ⟨ρ₀, τ_b, w, h₀⟩
  · intro ℓ τ ρ_l w τ_f _ hl'
    rcases EnvRead.cons_cases hl' with ⟨X, _, hX⟩ | ⟨ρ₀, _, h₀⟩
    · cases (lit_read hX).2
    · exact ⟨ρ₀, w, τ_f, h₀⟩
  · intro ℓ τ ρ_l τ_f w _ hl'
    rcases EnvRead.cons_cases hl' with ⟨X, _, hX⟩ | ⟨ρ₀, _, h₀⟩
    · cases (lit_read hX).2
    · exact ⟨ρ₀, τ_f, w, h₀⟩
  · intro ℓ τ ρ_l w _ hsl
    exact ⟨_, _, hsl.shift⟩
  · intro ℓ w π' τ v' _ _ hxp hh
    exact ⟨v', hptrR π' τ v' hxp hh⟩
  · intro ℓ τ_r π' τ v' ρ_l w _ _ hxp _ hh
    exact ⟨v', hptrR π' τ v' hxp hh, PLayRel.refl _⟩
  · intro ℓ τ_r π' τ v' _ _ hxp hh
    exact ⟨v', hptrR π' τ v' hxp hh, PLayRel.refl _⟩
  · intro ℓ τ_r π' τ v' _ _ hxp hh
    exact ⟨v', hptrR π' τ v' hxp hh, PLayRel.refl _⟩
  · intro b w i τ v' _ hσb _ hh
    have hi : i ≠ φ := fun he => hn.sep.boxFresh b i tmp hσb (he ▸ List.mem_cons_self ..)
    exact ⟨v', (HeapRead.update_ne hi).mp hh⟩

/-- The PL value of a literal pending root is the literal. -/
theorem VInv.rootLit
    (h : VInv D S tmp (S.heap.update φ (.value v_l)) [.binding tmp φ]
      (Ω.cons (.named tmp) (.lit lv))) : v_l = .lit lv := by
  obtain ⟨σ, hn⟩ := h.nInv
  obtain ⟨v_r, x, hr, hh, hok, _⟩ := Reach.localOK hn.env hn.sep hn.rel
    (.root (x := tmp) (v := .lit lv) (by simp [LLBC.Env.cons]) rfl)
    (.binder (.here rfl rfl rfl) rfl rfl)
  cases LLBC.EnvRead.deterministic hr (root_read Ω tmp (.lit lv))
  cases HeapRead.deterministic hh (.base rfl (Heap.lookup_update_self _ _ _) (.empty rfl rfl))
  exact hok.2

variable {f : String} {τs : List BC.Value}

theorem fnPtr_read {f : String} {τs : List BC.Value} {X : LLBC.PathElems} {x : LLBC.Value}
    (h : LLBC.Read (.fnPtr f τs) X x) : X = [] ∧ x = .fnPtr f τs := by
  cases h with
  | base hX hx => exact ⟨hX, hx⟩
  | derefBox hv | mutBorrow hv | shrLoan hv | cyclicMutBorrow hv | resLoan hv
  | cyclicResLoan hv | fieldTuple hv | fieldAdt hv => cases hv

theorem EnvInv.unshiftFnPtr {b : LLBC.Binder} {f : String} {τs : List BC.Value}
    (h : EnvInv D (Ω.cons b (.fnPtr f τs))) : EnvInv D Ω where
  layoutWf b' v hm := h.layoutWf b' v (by
    simp only [LLBC.Env.cons, LLBC.Env.bindings, List.filterMap_cons, List.mem_cons]
    exact .inr hm)
  loanUnique ρ ρ' v v' ℓ hr hr' hl hl' :=
    shift_inj (h.loanUnique _ _ v v' ℓ hr.shift hr'.shift hl hl')
  exclusiveUnique ρ ρ' v v' ℓ hr hr' hl hl' :=
    shift_inj (h.exclusiveUnique _ _ v v' ℓ hr.shift hr'.shift hl hl')
  exclusiveLoanLinked ρ v_l ℓ hr hl := by
    obtain ⟨ρ', v_b, hb, hlink⟩ := h.exclusiveLoanLinked _ v_l ℓ hr.shift hl
    rcases EnvRead.cons_cases hb with ⟨X, _, hX⟩ | ⟨ρ₀, _, h₀⟩
    · obtain ⟨_, rfl⟩ := fnPtr_read hX
      obtain ⟨_, _, _, heb⟩ := hlink.ids
      cases heb
    · exact ⟨ρ₀, v_b, h₀, hlink⟩
  exclusiveLinked ρ v_b ℓ hr hl := by
    obtain ⟨ρ', v_l, hl', hlink⟩ := h.exclusiveLinked _ v_b ℓ hr.shift hl
    rcases EnvRead.cons_cases hl' with ⟨X, _, hX⟩ | ⟨ρ₀, _, h₀⟩
    · obtain ⟨_, rfl⟩ := fnPtr_read hX
      obtain ⟨_, hel, _, _⟩ := hlink.ids
      cases hel
    · exact ⟨ρ₀, v_l, h₀, hlink⟩
  shrBorrowLoan ρ_b ρ_l ℓ τ v_l hb hl hloan :=
    h.shrBorrowLoan _ _ ℓ τ v_l hb.shift hl.shift hloan
  boxUnique ρ ρ' b' v w hr hr' := shift_inj (h.boxUnique _ _ b' v w hr.shift hr'.shift)
  acyclic ℓ k hd := h.acyclic ℓ k hd.shift

theorem MatchedBinder.shiftFnPtr {x : String} {i : BlockId} {j : Nat}
    (hm : MatchedBinder x i S.env Ω.elems j) :
    MatchedBinder x i (.binding tmp φ :: S.env) (Ω.cons (.named tmp) (.fnPtr f τs)).elems (j + 1) :=
  .binder rfl rfl hm rfl

theorem Loc.shiftFnPtr {ρ : LLBC.Path} {q : Path} (h : Loc S.env Ω σ ρ q) :
    Loc (.binding tmp φ :: S.env) (Ω.cons (.named tmp) (.fnPtr f τs)) σ (shift ρ) q := by
  induction h with
  | binder hm hρ hπ =>
      subst hρ hπ
      exact .binder hm.shiftFnPtr rfl rfl
  | loan hread hloan hσ => exact .loan hread.shift hloan hσ
  | mutBorrow hread hσ hρ =>
      subst hρ
      exact .mutBorrow hread.shift hσ rfl
  | cyclicMutBorrow hread hσ hρ =>
      subst hρ
      exact .cyclicMutBorrow hread.shift hσ rfl
  | box hread hσ hρ hπ =>
      subst hρ hπ
      exact .box hread.shift hσ rfl rfl
  | field _ hread hf hρ hπ ih =>
      subst hρ hπ
      exact .field ih hread.shift hf rfl rfl
  | transparentLoan _ hread ht hρ ih =>
      subst hρ
      exact .transparentLoan ih hread.shift ht rfl

theorem InPlace.unshiftFnPtr {Pi : PathElems} {x y : LLBC.Path}
    (h : InPlace (Ω.cons (.named tmp) (.fnPtr f τs)) x Pi y) :
    ∀ {a c : LLBC.Path}, x = Sim.shift a → y = Sim.shift c → InPlace Ω a Pi c := by
  induction h with
  | base hPi hρ =>
      intro a c hx hy
      subst hρ
      rw [hx] at hy
      exact .base hPi (shift_inj hy).symm
  | field hread hf _ hPi ih =>
      intro a c hx hy
      subst hx
      exact .field hread.unshift hf (ih (shift_snoc _ _) hy) hPi
  | transparentLoan hread ht _ ih =>
      intro a c hx hy
      subst hx
      exact .transparentLoan hread.unshift ht (ih (shift_snoc _ _) hy)
  | mutLoan hl hb _ ih =>
      intro a c hx hy
      subst hx
      rcases EnvRead.cons_cases hb with ⟨X, _, hX⟩ | ⟨ρ₀, rfl, h₀⟩
      · cases (fnPtr_read hX).2
      · exact .mutLoan hl.unshift h₀ (ih (shift_snoc _ _) hy)
  | cyclicMutLoan hl hb _ ih =>
      intro a c hx hy
      subst hx
      rcases EnvRead.cons_cases hb with ⟨X, _, hX⟩ | ⟨ρ₀, rfl, h₀⟩
      · cases (fnPtr_read hX).2
      · exact .cyclicMutLoan hl.unshift h₀ (ih (shift_snoc _ _) hy)

theorem Reach.shiftFnPtr {ρ : LLBC.Path} (h : Reach Ω ρ) :
    Reach (Ω.cons (.named tmp) (.fnPtr f τs)) (shift ρ) := by
  induction h with
  | root hget hρ =>
      subst hρ
      exact .root (by simpa [LLBC.Env.cons] using hget) rfl
  | child _ hread hstep he hρ ih =>
      subst hρ
      exact .child ih hread.shift hstep he rfl
  | mutLoan _ hread hb hρ ih =>
      subst hρ
      exact .mutLoan ih hread.shift hb.shift rfl
  | cyclicMutLoan _ hread hb hρ ih =>
      subst hρ
      exact .cyclicMutLoan ih hread.shift hb.shift rfl
  | shrBorrow _ hread hl hρ ih =>
      subst hρ
      exact .shrBorrow ih hread.shift hl.shift rfl
  | resBorrow _ hread hl hρ ih =>
      subst hρ
      exact .resBorrow ih hread.shift hl.shift rfl
  | cyclicResBorrow _ hread hl hρ ih =>
      subst hρ
      exact .cyclicResBorrow ih hread.shift hl.shift rfl

/-- Storage chains from a binding below the function-pointer root stay below it. -/
theorem SStep.chain_posFnPtr {a m : LLBC.Path}
    (hc : Relation.ReflTransGen (SStep (Ω.cons (.named tmp) (.fnPtr f τs))) a m) (ha : a.pos ≠ 0) :
    m.pos ≠ 0 := by
  induction hc with
  | refl => exact ha
  | tail _ hs ih =>
      cases hs with
      | loan _ _ hb =>
          subst hb
          exact ih
      | mutLoan _ hb hm =>
          subst hm
          rcases EnvRead.cons_cases hb with ⟨X, hX, hX'⟩ | ⟨ρ₀, rfl, _⟩
          · cases (fnPtr_read hX').2
          · exact Nat.succ_ne_zero _
      | cyclicMutLoan _ hb hm =>
          subst hm
          rcases EnvRead.cons_cases hb with ⟨X, hX, hX'⟩ | ⟨ρ₀, rfl, _⟩
          · cases (fnPtr_read hX').2
          · exact Nat.succ_ne_zero _

theorem VInv.popFnPtr
    (h : VInv D S tmp (S.heap.update φ (.value v_l)) [.binding tmp φ]
      (Ω.cons (.named tmp) (.fnPtr f τs))) :
    EnvInv D Ω ∧ S.Closed ∧ ∃ σ : IdSubst, Separated S.env Ω σ ∧
      ∀ n, EnvRel D S.heap Ω σ n S.env Ω := by
  obtain ⟨σ, hn⟩ := h.nInv
  have henv : EnvInv D Ω := hn.env.unshiftFnPtr
  have hφS : φ ∉ S.heap.dom := (h.pend tmp φ (List.mem_cons_self ..)).2.1
  have hsep : Separated S.env Ω σ :=
    { locUnique := fun ρ q q' hl hl' => hn.sep.locUnique _ _ _ hl.shiftFnPtr hl'.shiftFnPtr
      inPlace := fun ρ ρ' q Pi v v' hl hl' hr hr' hc hc' =>
        (hn.sep.inPlace _ _ q Pi v v' hl.shiftFnPtr hl'.shiftFnPtr hr.shift hr'.shift hc
          hc').unshiftFnPtr rfl rfl
      boxFresh := fun b i x hb hm => hn.sep.boxFresh b i x hb (List.mem_cons_of_mem _ hm)
      blocksDistinct := by
        have hnd := hn.sep.blocksDistinct
        change ((EnvElem.binding tmp φ :: S.env).filterMap _).Nodup at hnd
        rw [List.filterMap_cons] at hnd
        exact (List.nodup_cons.mp hnd).2 }
  have hroot : Loc (.binding tmp φ :: S.env) (Ω.cons (.named tmp) (.fnPtr f τs)) σ ⟨0, []⟩ ⟨φ, []⟩ :=
    .binder (.here rfl rfl rfl) rfl rfl
  have hreal : ∀ ρ q, Loc S.env Ω σ ρ q → q.id_block ≠ φ := by
    intro ρ q hl hq
    obtain ⟨u, hu⟩ : ∃ u, LLBC.EnvRead Ω ρ u := by
      induction hl with
      | binder hm hρ =>
          subst hρ
          obtain ⟨v, hget⟩ := hm.get
          exact ⟨v, .base (by simp [LLBC.Env.lookup, hget]) (.base rfl rfl)⟩
      | loan hread => exact ⟨_, hread⟩
      | mutBorrow hread _ hρ =>
          subst hρ
          exact ⟨_, hread.append (.mutBorrow rfl rfl (.base rfl rfl))⟩
      | cyclicMutBorrow hread _ hρ =>
          subst hρ
          exact ⟨_, hread.append (.cyclicMutBorrow rfl rfl (.base rfl rfl))⟩
      | box hread _ hρ =>
          subst hρ
          exact ⟨_, hread.append (.derefBox rfl rfl (.base rfl rfl))⟩
      | field _ hread hf hρ =>
          subst hρ
          obtain ⟨w, hw⟩ := hf.read
          exact ⟨w, hread.append hw⟩
      | transparentLoan _ hread ht hρ =>
          subst hρ
          obtain ⟨w, hw⟩ := ht.read
          exact ⟨w, hread.append hw⟩
    have hl' : Loc (.binding tmp φ :: S.env) (Ω.cons (.named tmp) (.fnPtr f τs)) σ (shift ρ)
        ((⟨φ, []⟩ : Path) ++ q.projs) := by
      have := hl.shiftFnPtr (tmp := tmp) (φ := φ) (f := f) (τs := τs)
      obtain ⟨b, P⟩ := q
      change b = φ at hq
      subst hq
      exact this
    obtain ⟨m', hch, hm'⟩ := Separated.owned hn.env hn.sep hn.σl (root_read Ω tmp (.fnPtr f τs))
      (LLBC.Overwritable.fnPtr (Ω := Ω) rfl) hroot _ _ _ hl' hu.shift
    obtain ⟨X, _, hX⟩ := hm'
    exact SStep.chain_posFnPtr hch (Nat.succ_ne_zero _) (by rw [hX]; rfl)
  refine ⟨henv, h.closed, σ, hsep, EnvRel.ofLocal henv ((hn.rel 1).aligned.uncons) ?_⟩
  intro ρ q hr hl
  obtain ⟨u, x, hu, hx, hok, _⟩ := Reach.localOK hn.env hn.sep hn.rel hr.shiftFnPtr hl.shiftFnPtr
  have hqφ := hreal ρ q hl
  have hnp : ∀ π' τ, x = .ptr π' τ → HeapRead (S.heap.update φ (.value v_l)) π' (.ptr π' τ) →
      True := fun _ _ _ _ => trivial
  have hptrR : ∀ π' τ v', x = .ptr π' τ → HeapRead (S.heap.update φ (.value v_l)) π' v' →
      HeapRead S.heap π' v' := by
    intro π' τ v' hxp hh
    have hd := h.ptr_dom (hxp ▸ hx)
    exact (HeapRead.update_ne (fun (he : π'.id_block = φ) => hφS (he ▸ hd))).mp hh
  refine ⟨u, x, hu.unshift, (HeapRead.update_ne hqφ).mp hx, ?_⟩
  clear hnp
  refine hok.transportPL (R := fun a c => a = c) (.refl rfl) (LayRel.refl u) (PLayRel.refl x)
    (fun _ _ _ _ => rfl) (fun vs _ he => ⟨vs, he, rfl⟩) (fun _ _ _ vs _ he => ⟨vs, he, rfl⟩)
    (fun _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ _ hp => hp) (fun _ _ _ _ hp _ => hp)
    (fun _ _ hb => hb)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro ℓ τ ρ_b w _ hb
    rcases EnvRead.cons_cases hb with ⟨X, _, hX⟩ | ⟨ρ₀, _, h₀⟩
    · cases (fnPtr_read hX).2
    · exact ⟨ρ₀, w, h₀⟩
  · intro ℓ τ ρ_b τ_b w _ hb
    rcases EnvRead.cons_cases hb with ⟨X, _, hX⟩ | ⟨ρ₀, _, h₀⟩
    · cases (fnPtr_read hX).2
    · exact ⟨ρ₀, τ_b, w, h₀⟩
  · intro ℓ τ ρ_l w τ_f _ hl'
    rcases EnvRead.cons_cases hl' with ⟨X, _, hX⟩ | ⟨ρ₀, _, h₀⟩
    · cases (fnPtr_read hX).2
    · exact ⟨ρ₀, w, τ_f, h₀⟩
  · intro ℓ τ ρ_l τ_f w _ hl'
    rcases EnvRead.cons_cases hl' with ⟨X, _, hX⟩ | ⟨ρ₀, _, h₀⟩
    · cases (fnPtr_read hX).2
    · exact ⟨ρ₀, τ_f, w, h₀⟩
  · intro ℓ τ ρ_l w _ hsl
    exact ⟨_, _, hsl.shift⟩
  · intro ℓ w π' τ v' _ _ hxp hh
    exact ⟨v', hptrR π' τ v' hxp hh⟩
  · intro ℓ τ_r π' τ v' ρ_l w _ _ hxp _ hh
    exact ⟨v', hptrR π' τ v' hxp hh, PLayRel.refl _⟩
  · intro ℓ τ_r π' τ v' _ _ hxp hh
    exact ⟨v', hptrR π' τ v' hxp hh, PLayRel.refl _⟩
  · intro ℓ τ_r π' τ v' _ _ hxp hh
    exact ⟨v', hptrR π' τ v' hxp hh, PLayRel.refl _⟩
  · intro b w i τ v' _ hσb _ hh
    have hi : i ≠ φ := fun he => hn.sep.boxFresh b i tmp hσb (he ▸ List.mem_cons_self ..)
    exact ⟨v', (HeapRead.update_ne hi).mp hh⟩

/-- The PL value of a literal pending root is the literal. -/
theorem VInv.rootFnPtr
    (h : VInv D S tmp (S.heap.update φ (.value v_l)) [.binding tmp φ]
      (Ω.cons (.named tmp) (.fnPtr f τs))) : v_l = .fnPtr f τs := by
  obtain ⟨σ, hn⟩ := h.nInv
  obtain ⟨v_r, x, hr, hh, hok, _⟩ := Reach.localOK hn.env hn.sep hn.rel
    (.root (x := tmp) (v := .fnPtr f τs) (by simp [LLBC.Env.cons]) rfl)
    (.binder (.here rfl rfl rfl) rfl rfl)
  cases LLBC.EnvRead.deterministic hr (root_read Ω tmp (.fnPtr f τs))
  cases HeapRead.deterministic hh (.base rfl (Heap.lookup_update_self _ _ _) (.empty rfl rfl))
  exact hok.2

end Pop

end BorrowCheck.PL.Sim

end
