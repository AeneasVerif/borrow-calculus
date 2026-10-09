module

public import BorrowCheck.PL.Proofs.Simulation.Proofs.Store
public import BorrowCheck.PL.Proofs.Simulation.Proofs.PLWrite

@[expose] public section

namespace BorrowCheck.PL.Sim

/-! # The relation after a store

The new relation of the final write of `Eval-Assign` and `Call-Body-Return` is
rebuilt from local conditions (`EnvRel.ofLocal`). Each new location is the
relocation of an old location (`WSetup.loc_bwd`); its PL value is unchanged,
except at PL locations above or at the destination, whose new value has a
compatible layout. -/

variable {D : BC.DeclCtx}

theorem PLayRel.compatible {v v' : Value} {τ : BC.Value} (h : PLayRel D v v')
    (hc : v.Compatible D τ) : v'.Compatible D τ := by
  obtain ⟨τ_v, hτ, hcomp⟩ := hc
  obtain ⟨τ', hτ', hc'⟩ := h τ_v hτ
  exact ⟨τ', hτ', .trans (.symm hc') hcomp⟩

theorem LayoutCompat.plLayRel {v_l v'_l : Value} {X : LLBC.Value}
    (h : LayoutCompat D v_l X) (he : PLayRel D v_l v'_l) : LayoutCompat D v'_l X := by
  obtain ⟨τ_l, τ_r, hl, hr, hc⟩ := h
  obtain ⟨τ', hτ', hc'⟩ := he τ_l hl
  exact ⟨τ', τ_r, hτ', hr, .trans (.symm hc') hc⟩

section Transport

variable {H : Heap} {Ω : LLBC.Env} {σ : IdSubst}

/-- Local conditions survive a root-preserving change of the LLBC value, a change
    of the PL location and value that keeps pointers and constructors, a σ that
    follows the location for its loans and fixes the pointer targets, and a heap
    change that keeps the pointer targets with compatible layouts. -/
theorem LocalOK.transportPL {H' : Heap} {Ω' : LLBC.Env} {σ' : IdSubst}
    {R : LLBC.Value → LLBC.Value → Prop} {q₀ q : Path} {x_l x'_l : Value} {u₀ u : LLBC.Value}
    (hok : LocalOK D H Ω σ q₀ x_l u₀) (hroot : SkelRoot R u₀ u) (hlay : LayRel D u₀ u)
    (hpl : PLayRel D x_l x'_l)
    (hptr : ∀ π' τ, ConcreteCell u₀ → x_l = .ptr π' τ → x'_l = x_l)
    (htup : ∀ vs, ConcreteCell u₀ → x_l = .tuple vs →
      ∃ vs', x'_l = .tuple vs' ∧ vs'.length = vs.length)
    (hadt : ∀ T c τs vs, ConcreteCell u₀ → x_l = .adt T c τs vs →
      ∃ vs', x'_l = .adt T c τs vs' ∧ vs'.length = vs.length)
    (hlit : ∀ lv, ConcreteCell u₀ → x_l = .lit lv → x'_l = x_l)
    (hfn : ∀ f τs, ConcreteCell u₀ → x_l = .fnPtr f τs → x'_l = x_l)
    (hσq : ∀ ℓ, loan u₀ = some ℓ → σ.loan ℓ = some q₀ → σ'.loan ℓ = some q)
    (hσp : ∀ ℓ π' τ, borrowOf u₀ = some ℓ → σ.loan ℓ = some π' → x_l = .ptr π' τ →
      σ'.loan ℓ = some π')
    (hσb : ∀ b i, σ.box b = some i → σ'.box b = some i)
    (hMB : ∀ ℓ τ ρ_b w, u₀ = .mutLoan ℓ τ → LLBC.EnvRead Ω ρ_b (.mutBorrow ℓ w) →
      ∃ ρ_b' w', LLBC.EnvRead Ω' ρ_b' (.mutBorrow ℓ w'))
    (hCMB : ∀ ℓ τ ρ_b τ_b w, u₀ = .cyclicMutLoan ℓ τ →
      LLBC.EnvRead Ω ρ_b (.cyclicMutBorrow ℓ τ_b w) →
      ∃ ρ_b' τ_b' w', LLBC.EnvRead Ω' ρ_b' (.cyclicMutBorrow ℓ τ_b' w'))
    (hRL : ∀ ℓ τ ρ_l w τ_f, u₀ = .resBorrow ℓ τ → LLBC.EnvRead Ω ρ_l (.resLoan ℓ w τ_f) →
      ∃ ρ_l' w' τ_f', LLBC.EnvRead Ω' ρ_l' (.resLoan ℓ w' τ_f'))
    (hCRL : ∀ ℓ τ ρ_l τ_f w, u₀ = .cyclicResBorrow ℓ τ →
      LLBC.EnvRead Ω ρ_l (.cyclicResLoan ℓ τ_f w) →
      ∃ ρ_l' τ_f' w', LLBC.EnvRead Ω' ρ_l' (.cyclicResLoan ℓ τ_f' w'))
    (hSL : ∀ ℓ τ ρ_l w, u₀ = .shrBorrow ℓ τ → LLBC.EnvRead Ω' ρ_l (.shrLoan ℓ w) →
      ∃ ρ w₀, LLBC.EnvRead Ω ρ (.shrLoan ℓ w₀))
    (hHMB : ∀ ℓ w π' τ v', u₀ = .mutBorrow ℓ w → σ.loan ℓ = some π' → x_l = .ptr π' τ →
      HeapRead H π' v' → ∃ v'', HeapRead H' π' v'')
    (hHSB : ∀ ℓ τ_r π' τ v' ρ_l w, u₀ = .shrBorrow ℓ τ_r → σ.loan ℓ = some π' →
      x_l = .ptr π' τ → LLBC.EnvRead Ω' ρ_l (.shrLoan ℓ w) → HeapRead H π' v' →
      ∃ v'', HeapRead H' π' v'' ∧ PLayRel D v' v'')
    (hHRB : ∀ ℓ τ_r π' τ v', u₀ = .resBorrow ℓ τ_r → σ.loan ℓ = some π' →
      x_l = .ptr π' τ → HeapRead H π' v' → ∃ v'', HeapRead H' π' v'' ∧ PLayRel D v' v'')
    (hHCRB : ∀ ℓ τ_r π' τ v', u₀ = .cyclicResBorrow ℓ τ_r → σ.loan ℓ = some π' →
      x_l = .ptr π' τ → HeapRead H π' v' → ∃ v'', HeapRead H' π' v'' ∧ PLayRel D v' v'')
    (hHBox : ∀ b w i τ v', u₀ = .box b w → σ.box b = some i → x_l = .ptr ⟨i, []⟩ τ →
      HeapRead H ⟨i, []⟩ v' → ∃ v'', HeapRead H' ⟨i, []⟩ v'') :
    LocalOK D H' Ω' σ' q x'_l u := by
  obtain ⟨hlc, hshape⟩ := hok
  refine ⟨(hlc.layRel hlay).plLayRel hpl, ?_⟩
  have hmb : ∀ ℓ w, u₀ = .mutBorrow ℓ w → ∀ w',
      LocalShape D H' Ω' σ' q x'_l (.mutBorrow ℓ w') := by
    intro ℓ w hu w'
    subst hu
    obtain ⟨π', τ, v', hvl, hs, hread⟩ := hshape
    have hx := hptr π' τ trivial hvl
    obtain ⟨v'', hv''⟩ := hHMB ℓ w π' τ v' rfl hs hvl hread
    exact ⟨π', τ, v'', hx.trans hvl, hσp _ _ _ rfl hs hvl, hv''⟩
  have hbox : ∀ b w, u₀ = .box b w → ∀ w',
      LocalShape D H' Ω' σ' q x'_l (.box b w') := by
    intro b w hu w'
    subst hu
    obtain ⟨i, τ, v', hvl, hs, hread⟩ := hshape
    have hx := hptr _ τ trivial hvl
    obtain ⟨v'', hv''⟩ := hHBox b w i τ v' rfl hs hvl hread
    exact ⟨i, τ, v'', hx.trans hvl, hσb _ _ hs, hv''⟩
  cases hroot with
  | refl hv =>
      subst hv
      cases u with
      | lit lv => exact (hlit lv trivial hshape).trans hshape
      | fnPtr f τs => exact (hfn f τs trivial hshape).trans hshape
      | bot τ => exact hpl.compatible hshape
      | cyclicMutBorrow ℓ τ w => exact hpl.compatible hshape
      | tuple vs =>
          obtain ⟨vs_l, hvl, hlen⟩ := hshape
          obtain ⟨vs', hx, hlen'⟩ := htup vs_l trivial hvl
          exact ⟨vs', hx, hlen'.trans hlen⟩
      | adt T c τs vs =>
          obtain ⟨vs_l, hvl, hlen⟩ := hshape
          obtain ⟨vs', hx, hlen'⟩ := hadt T c τs vs_l trivial hvl
          exact ⟨vs', hx, hlen'.trans hlen⟩
      | shrLoan ℓ w => exact hσq _ rfl hshape
      | resLoan ℓ w τ => exact hσq _ rfl hshape
      | cyclicResLoan ℓ τ w => exact hσq _ rfl hshape
      | mutLoan ℓ τ =>
          obtain ⟨hs, ρ_b, w, hb⟩ := hshape
          exact ⟨hσq _ rfl hs, hMB ℓ τ ρ_b w rfl hb⟩
      | cyclicMutLoan ℓ τ =>
          obtain ⟨hs, ρ_b, τ_b, w, hb⟩ := hshape
          exact ⟨hσq _ rfl hs, hCMB ℓ τ ρ_b τ_b w rfl hb⟩
      | mutBorrow ℓ w => exact hmb ℓ w rfl w
      | box b w => exact hbox b w rfl w
      | shrBorrow ℓ τ_r =>
          obtain ⟨π', τ, hvl, hs, htgt⟩ := hshape
          have hx := hptr π' τ trivial hvl
          refine ⟨π', τ, hx.trans hvl, hσp _ _ _ rfl hs hvl, fun ρ_l w hsl => ?_⟩
          obtain ⟨ρ, w₀, hsl₀⟩ := hSL ℓ τ_r ρ_l w rfl hsl
          obtain ⟨v', hread, hcomp⟩ := htgt ρ w₀ hsl₀
          obtain ⟨v'', hv'', hpl'⟩ := hHSB ℓ τ_r π' τ v' ρ_l w rfl hs hvl hsl hread
          exact ⟨v'', hv'', hpl'.compatible hcomp⟩
      | resBorrow ℓ τ_r =>
          obtain ⟨π', τ, v', hvl, hs, hread, hcomp, ρ_l, w, τ_f, hrl⟩ := hshape
          have hx := hptr π' τ trivial hvl
          obtain ⟨ρ_l', w', τ_f', hrl'⟩ := hRL ℓ τ_r ρ_l w τ_f rfl hrl
          obtain ⟨v'', hv'', hpl'⟩ := hHRB ℓ τ_r π' τ v' rfl hs hvl hread
          exact ⟨π', τ, v'', hx.trans hvl, hσp _ _ _ rfl hs hvl, hv'',
            hpl'.compatible hcomp, ρ_l', w', τ_f', hrl'⟩
      | cyclicResBorrow ℓ τ_r =>
          obtain ⟨π', τ, v', hvl, hs, hread, hcomp, ρ_l, τ_f, w, hrl⟩ := hshape
          have hx := hptr π' τ trivial hvl
          obtain ⟨ρ_l', τ_f', w', hrl'⟩ := hCRL ℓ τ_r ρ_l τ_f w rfl hrl
          obtain ⟨v'', hv'', hpl'⟩ := hHCRB ℓ τ_r π' τ v' rfl hs hvl hread
          exact ⟨π', τ, v'', hx.trans hvl, hσp _ _ _ rfl hs hvl, hv'',
            hpl'.compatible hcomp, ρ_l', τ_f', w', hrl'⟩
  | tuple hv hv' hlen =>
      subst hv hv'
      obtain ⟨vs_l, hvl, hlen'⟩ := hshape
      obtain ⟨vs', hx, hlen''⟩ := htup vs_l trivial hvl
      exact ⟨vs', hx, hlen''.trans (hlen'.trans hlen)⟩
  | adt hv hv' hlen =>
      subst hv hv'
      obtain ⟨vs_l, hvl, hlen'⟩ := hshape
      obtain ⟨vs', hx, hlen''⟩ := hadt _ _ _ vs_l trivial hvl
      exact ⟨vs', hx, hlen''.trans (hlen'.trans hlen)⟩
  | mutBorrow hv hv' =>
      subst hv hv'
      exact hmb _ _ rfl _
  | cyclicMutBorrow hv hv' =>
      subst hv hv'
      exact hpl.compatible hshape
  | shrLoan hv hv' =>
      subst hv hv'
      exact hσq _ rfl hshape
  | resLoan hv hv' =>
      subst hv hv'
      exact hσq _ rfl hshape
  | cyclicResLoan hv hv' =>
      subst hv hv'
      exact hσq _ rfl hshape
  | box hv hv' =>
      subst hv hv'
      exact hbox _ _ rfl _

end Transport

/-! ## PL reads below a read -/

theorem plRead_split {v x : Value} :
    ∀ {P Q : PathElems}, Read v (P ++ Q) x → ∃ y, Read v P y ∧ Read y Q x
  | [], _, h => ⟨v, .empty rfl rfl, h⟩
  | e :: P, Q, h => by
      cases h with
      | empty hP => cases hP
      | fieldTuple hv hi hP hr =>
          cases hP
          obtain ⟨y, hy, hyx⟩ := plRead_split hr
          exact ⟨y, .fieldTuple hv hi rfl hy, hyx⟩
      | fieldAdt hv hi hP hr =>
          cases hP
          obtain ⟨y, hy, hyx⟩ := plRead_split hr
          exact ⟨y, .fieldAdt hv hi rfl hy, hyx⟩

theorem HeapRead.below {H : Heap} {π : Path} {R : PathElems} {v x : Value}
    (hv : HeapRead H π v) (hx : HeapRead H (π ++ R) x) : Read v R x := by
  cases hv with
  | base hπ hl hr =>
      subst hπ
      cases hx with
      | base hπ' hl' hr' =>
          cases hπ'
          rw [hl] at hl'
          cases hl'
          obtain ⟨y, hy, hyx⟩ := plRead_split hr'
          cases Read.deterministic hr y hy
          exact hyx

/-- A write below a non-empty path keeps the constructor and the length. -/
theorem Write.shape {v w v' : Value} {R : PathElems} (h : Write D v R w v') (hR : R ≠ []) :
    (∀ vs, v = .tuple vs → ∃ vs', v' = .tuple vs' ∧ vs'.length = vs.length) ∧
    (∀ T c τs vs, v = .adt T c τs vs → ∃ vs', v' = .adt T c τs vs' ∧ vs'.length = vs.length) ∧
    (∀ π τ, v ≠ .ptr π τ) ∧ (∀ lv, v ≠ .lit lv) ∧ (∀ f τs, v ≠ .fnPtr f τs) := by
  cases h with
  | empty hP => exact absurd hP hR
  | fieldTuple hv _ _ _ hv' =>
      subst hv hv'
      refine ⟨fun vs he => ?_, fun _ _ _ _ he => (by cases he), fun _ _ he => (by cases he),
        fun _ he => (by cases he), fun _ _ he => (by cases he)⟩
      cases he
      exact ⟨_, rfl, List.length_set⟩
  | fieldAdt hv _ _ _ hv' =>
      subst hv hv'
      refine ⟨fun _ he => (by cases he), fun T c τs vs he => ?_, fun _ _ he => (by cases he),
        fun _ he => (by cases he), fun _ _ he => (by cases he)⟩
      cases he
      exact ⟨_, rfl, List.length_set⟩

/-! ## Old locations around the destination -/

section Around

variable {Ω₁ Ω₂ : LLBC.Env} {tmp : String} {ρ : LLBC.Path} {v v_dest : LLBC.Value}
  {Ω_l : Env} {σ : IdSubst} {φ : BlockId} {π : Path}

/-- Every new read maps back along `swp` with root agreement. -/
theorem WSetup.bwdRoot (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest) {ρ' : LLBC.Path} {u : LLBC.Value}
    (hr : LLBC.EnvRead (Ω₂.pushAnon v_dest) ρ' u) :
    ∃ u₀, LLBC.EnvRead (Ω₁.cons (.named tmp) v) (swp ρ ρ') u₀ ∧
      SkelRoot (WRel v_dest v) u₀ u := by
  rcases h.bw hr with ⟨X, rfl, hX⟩ | ⟨X, rfl, hX⟩ | ⟨ρ₁, rfl, hnp, u₀, hu₀, hroot⟩
  · rw [swp_zero, ← shift_append]
    exact ⟨u, (h.hd.append hX).shift, .refl rfl⟩
  · rw [swp_below]
    exact ⟨u, EnvRead.cons_zero.mpr hX, .refl rfl⟩
  · rw [swp_shift_of_not hnp]
    exact ⟨u₀, hu₀.shift, hroot⟩

/-- Reached new locations are not in the in-place region of the overwritten value. -/
theorem WSetup.notInRegR (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest) {ρ' : LLBC.Path}
    (hr : Reach (Ω₂.pushAnon v_dest) ρ') : ¬ InReg (shift ρ) (swp ρ ρ') := by
  rintro ⟨X, hX, hx⟩
  have hρ' : ρ' = ⟨0, X⟩ := by
    have := congrArg (swp ρ) hx
    rwa [swp_swp, ← shift_append, swp_below] at this
  exact h.notIn hr X hρ' hX

/-- Values in the in-place region of the overwritten value are overwritable. -/
theorem WSetup.inReg_ov (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest) {m : LLBC.Path} {x : LLBC.Value}
    (hm : InReg (shift ρ) m) (hx : LLBC.EnvRead (Ω₁.cons (.named tmp) v) m x) :
    LLBC.Overwritable (Ω₁.cons (.named tmp) v) x := by
  obtain ⟨X, hX, rfl⟩ := hm
  exact h.hov.read_ip (EnvRead.split h.hd.shift hx) hX

/-- A storage chain entering the overwritten region enters it at the destination,
    and keeps the PL location. -/
theorem chainLoc
    (hsep : Separated (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ)
    (hσl : ∀ m q X ℓ, Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ m q →
      LLBC.EnvRead (Ω₁.cons (.named tmp) v) m X → Sim.loan X = some ℓ → ∃ p, σ.loan ℓ = some p)
    {a m' : LLBC.Path} (hc : Relation.ReflTransGen (SStep (Ω₁.cons (.named tmp) v)) a m')
    (hm' : InReg (shift ρ) m') :
    ∀ q, Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ a q → ¬ InReg (shift ρ) a →
      Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ (shift ρ) q := by
  induction hc using Relation.ReflTransGen.head_induction_on with
  | refl =>
      intro q _ hna
      exact absurd hm' hna
  | @head a c hs _ ih =>
      intro q hl hna
      have hlc : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ c q := by
        cases hs with
        | loan hra ht hc' =>
            subst hc'
            exact .transparentLoan hl hra ht rfl
        | mutLoan hra hb hc' =>
            subst hc'
            obtain ⟨p, hp⟩ := hσl _ _ _ _ hl hra rfl
            cases hsep.locUnique _ _ _ (.loan hra rfl hp) hl
            exact .mutBorrow hb hp rfl
        | cyclicMutLoan hra hb hc' =>
            subst hc'
            obtain ⟨p, hp⟩ := hσl _ _ _ _ hl hra rfl
            cases hsep.locUnique _ _ _ (.loan hra rfl hp) hl
            exact .cyclicMutBorrow hb hp rfl
      by_cases hcin : InReg (shift ρ) c
      · have hce : c = shift ρ := by
          cases hs with
          | loan _ _ hc' =>
              subst hc'
              by_contra hne
              exact hna (hcin.of_snoc hne)
          | mutLoan _ _ hc' =>
              subst hc'
              exact hcin.eq_of_snoc (fun he => he)
          | cyclicMutLoan _ _ hc' =>
              subst hc'
              exact hcin.eq_of_snoc (fun he => he)
        rw [← hce]
        exact hlc
      · exact ih q hlc hcin

/-- An old location outside the overwritten region whose PL location is below the
    destination's is a non-concrete cell located exactly at the destination's. -/
theorem WSetup.locAbove (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest)
    (hsep : Separated (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ)
    (hσl : ∀ m q X ℓ, Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ m q →
      LLBC.EnvRead (Ω₁.cons (.named tmp) v) m X → Sim.loan X = some ℓ → ∃ p, σ.loan ℓ = some p)
    (hπ : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ (shift ρ) π)
    {m : LLBC.Path} {Y : PathElems} {x : LLBC.Value}
    (hl : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ m (π ++ Y))
    (hx : LLBC.EnvRead (Ω₁.cons (.named tmp) v) m x) (hna : ¬ InReg (shift ρ) m) :
    Y = [] ∧ ¬ ConcreteCell x := by
  obtain ⟨m', hch, hm'⟩ := Separated.owned h.inv hsep hσl h.hd.shift h.hov hπ m Y x hl hx
  have hloc := chainLoc hsep hσl hch hm' _ hl hna
  have hY : π ++ Y = π := hsep.locUnique _ _ _ hloc hπ
  refine ⟨?_, fun hc => ?_⟩
  · have hlen := congrArg (fun q : Path => q.projs.length) hY
    change (π.projs ++ Y).length = π.projs.length at hlen
    rw [List.length_append] at hlen
    exact List.eq_nil_of_length_eq_zero (by omega)
  · rcases Relation.ReflTransGen.cases_head hch with he | ⟨c, hs, _⟩
    · subst he
      exact hna hm'
    · cases hs with
      | loan hr ht _ =>
          cases LLBC.EnvRead.deterministic hr hx
          rcases ht with ⟨_, _, rfl⟩ | ⟨_, _, _, rfl⟩ | ⟨_, _, _, rfl⟩
          · exact hc
          · exact hc
          · exact hc
      | mutLoan hr _ _ =>
          cases LLBC.EnvRead.deterministic hr hx
          exact hc
      | cyclicMutLoan hr _ _ =>
          cases LLBC.EnvRead.deterministic hr hx
          exact hc

end Around

/-! ## The local conditions after the store -/

/-- The PL side of the store: the virtual heap is `Hr` extended by the pending
    block `φ ↦ v_l`; the destination `π` holds `x_d`, whose layout is compatible
    with that of `v_l`; no PL pointer of the virtual heap targets `φ`. -/
structure WHeap (D : BC.DeclCtx) (Hr Hr₂ : Heap) (φ : BlockId) (π : Path) (v_l x_d : Value) :
    Prop where
  fresh : φ ∉ Hr.dom
  write : HeapWrite D Hr π v_l Hr₂
  dest : HeapRead Hr π x_d
  lay : PLayRel D x_d v_l
  noPtr : ∀ q π' τ, HeapRead (Hr.update φ (.value v_l)) q (.ptr π' τ) → π'.id_block ≠ φ

theorem exclusiveLoan_not_ov {Ω₀ : LLBC.Env} {x : LLBC.Value} {ℓ : LLBC.LoanId}
    (hx : exclusiveLoan x = some ℓ) (hov : LLBC.Overwritable Ω₀ x) : False := by
  rcases hov.inv with hc | ⟨_, _, rfl, _, _⟩
  · cases x with
    | mutLoan | cyclicMutLoan | resLoan | cyclicResLoan => exact hc
    | lit | tuple | adt | bot | mutBorrow | cyclicMutBorrow | resBorrow | cyclicResBorrow
    | shrBorrow | box | shrLoan | fnPtr => cases hx
  · cases hx

section LocalW

variable {Ω₁ Ω₂ : LLBC.Env} {tmp : String} {ρ : LLBC.Path} {v v_dest : LLBC.Value}
  {Ω_l : Env} {σ : IdSubst} {φ : BlockId} {π : Path} {Hr Hr₂ : Heap} {v_l x_d : Value}

theorem prefix_path {π q : Path} (hb : q.id_block = π.id_block) (hp : π.projs <+: q.projs) :
    ∃ Y : PathElems, q = π ++ Y := by
  obtain ⟨Y, hY⟩ := hp
  refine ⟨Y, ?_⟩
  obtain ⟨b, P⟩ := q
  change b = π.id_block at hb
  change π.projs ++ Y = P at hY
  subst hb hY
  rfl

/-- The new PL value at a pointer target is layout-compatible with the old one. -/
theorem WSetup.target (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest) (hw : WHeap D Hr Hr₂ φ π v_l x_d)
    (hsep : Separated (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ)
    (hσl : ∀ m q X ℓ, Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ m q →
      LLBC.EnvRead (Ω₁.cons (.named tmp) v) m X → Sim.loan X = some ℓ → ∃ p, σ.loan ℓ = some p)
    (hπ : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ (shift ρ) π)
    {m : LLBC.Path} {x : LLBC.Value} {ℓ : LLBC.LoanId} {π' : Path} {v' : Value}
    (hm : LLBC.EnvRead (Ω₁.cons (.named tmp) v) m x) (hℓ : Sim.loan x = some ℓ)
    (hσ : σ.loan ℓ = some π') (hna : ¬ InReg (shift ρ) m) (hread : HeapRead Hr π' v') :
    ∃ v'', HeapRead Hr₂ π' v'' ∧ PLayRel D v' v'' := by
  by_cases hc : π'.id_block = π.id_block ∧ π.projs <+: π'.projs
  · obtain ⟨Y, rfl⟩ := prefix_path hc.1 hc.2
    obtain ⟨hY, _⟩ := h.locAbove hsep hσl hπ (.loan hm hℓ hσ) hm hna
    subst hY
    rw [PPath.append_nil] at hread ⊢
    cases HeapRead.deterministic hread hw.dest
    have hb := hw.write.read_below (Read.empty (v := v_l) rfl rfl)
    rw [PPath.append_nil] at hb
    exact ⟨v_l, hb, hw.lay⟩
  · obtain ⟨v'', hv'', hc'⟩ := hw.write.read_old hread hc
    rcases hc' with ⟨R, hR, _, hW⟩ | rfl
    · exact ⟨v'', hv'', hW.layRel (HeapRead.below hread (hR ▸ hw.dest)) hw.lay⟩
    · exact ⟨_, hv'', PLayRel.refl _⟩

/-- A heap read at the root of a block survives the store. -/
theorem WHeap.root (hw : WHeap D Hr Hr₂ φ π v_l x_d) {i : BlockId} {v' : Value}
    (hread : HeapRead Hr ⟨i, []⟩ v') : ∃ v'', HeapRead Hr₂ ⟨i, []⟩ v'' := by
  by_cases hc : (⟨i, []⟩ : Path).id_block = π.id_block ∧ π.projs <+: ([] : PathElems)
  · have hb := hw.write.read_below (Read.empty (v := v_l) rfl rfl)
    rw [PPath.append_nil] at hb
    have hπ : π = ⟨i, []⟩ := by
      obtain ⟨hib, hP⟩ := hc
      obtain ⟨b, P⟩ := π
      change i = b at hib
      change P <+: [] at hP
      rw [List.prefix_nil] at hP
      subst hib hP
      rfl
    subst hπ
    exact ⟨v_l, hb⟩
  · obtain ⟨v'', hv'', _⟩ := hw.write.read_old hread hc
    exact ⟨v'', hv''⟩

/-- The local conditions of the new state at every reached location. -/
theorem WSetup.localOK (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest) (hw : WHeap D Hr Hr₂ φ π v_l x_d)
    (hn : NInv D (Hr.update φ (.value v_l)) (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ)
    (hπ : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ (shift ρ) π)
    (hπφ : π.id_block ≠ φ) (ρ' : LLBC.Path) (q : Path) (hr : Reach (Ω₂.pushAnon v_dest) ρ')
    (hl : Loc Ω_l (Ω₂.pushAnon v_dest) (relσ σ φ π) ρ' q) :
    ∃ v_r x, LLBC.EnvRead (Ω₂.pushAnon v_dest) ρ' v_r ∧ HeapRead Hr₂ q x ∧
      LocalOK D Hr₂ (Ω₂.pushAnon v_dest) (relσ σ φ π) q x v_r := by
  obtain ⟨q₀, hl₀, rfl⟩ := h.loc_bwd hn.sep hπ hπφ hl
  obtain ⟨u₀, x_l, hu₀, hx, hok, _⟩ := Reach.localOK hn.env hn.sep hn.rel (h.reach_bwd hr) hl₀
  obtain ⟨u, hu⟩ := hr.read
  obtain ⟨u₀', hu₀', hroot⟩ := h.bwdRoot hu
  cases LLBC.EnvRead.deterministic hu₀' hu₀
  have hna := h.notInRegR hr
  have hlay : LayRel D u₀ u := Skel.layRel (NoNode.nodeStep D) h.hjl hroot.toSkel
  have hR : ∀ w, WRel v_dest v w w := fun _ => .refl rfl
  have hnp : ∀ π' τ, x_l = .ptr π' τ → π'.id_block ≠ φ := fun π' τ he =>
    hw.noPtr _ _ _ (he ▸ hx)
  have hreal : ∀ π' τ v', x_l = .ptr π' τ → HeapRead (Hr.update φ (.value v_l)) π' v' →
      HeapRead Hr π' v' := fun π' τ _ he hh => (HeapRead.update_ne (hnp π' τ he)).mp hh
  have key : ∀ x', PLayRel D x_l x' →
      (∀ π' τ, ConcreteCell u₀ → x_l = .ptr π' τ → x' = x_l) →
      (∀ vs, ConcreteCell u₀ → x_l = .tuple vs →
        ∃ vs', x' = .tuple vs' ∧ vs'.length = vs.length) →
      (∀ T c τs vs, ConcreteCell u₀ → x_l = .adt T c τs vs →
        ∃ vs', x' = .adt T c τs vs' ∧ vs'.length = vs.length) →
      (∀ lv, ConcreteCell u₀ → x_l = .lit lv → x' = x_l) →
      (∀ f τs, ConcreteCell u₀ → x_l = .fnPtr f τs → x' = x_l) →
      LocalOK D Hr₂ (Ω₂.pushAnon v_dest) (relσ σ φ π) (rl φ π q₀) x' u := by
    intro x' hpl hptr htup hadt hlit hfn
    refine hok.transportPL hroot hlay hpl hptr htup hadt hlit hfn
      (fun ℓ _ hp => by simp [relσ, hp])
      (fun ℓ π' τ _ hp hxp => by simp [relσ, hp, rl_of_ne (hnp π' τ hxp)])
      (fun _ _ hb => hb) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · intro ℓ τ ρ_b w _ hb
      obtain ⟨w', hw', hroot'⟩ := h.fw hb
      obtain ⟨u', hu', _⟩ := hroot'.mutBorrow_fwd hR
      subst hu'
      exact ⟨_, _, hw'⟩
    · intro ℓ τ ρ_b τ_b w _ hb
      obtain ⟨w', hw', hroot'⟩ := h.fw hb
      obtain ⟨u', hu', _⟩ := hroot'.cyclicMutBorrow_fwd hR
      subst hu'
      exact ⟨_, _, _, hw'⟩
    · intro ℓ τ ρ_l w τ_f _ hl'
      obtain ⟨w', hw', hroot'⟩ := h.fw hl'
      obtain ⟨u', hu', _⟩ := hroot'.resLoan_fwd hR
      subst hu'
      exact ⟨_, _, _, hw'⟩
    · intro ℓ τ ρ_l τ_f w _ hl'
      obtain ⟨w', hw', hroot'⟩ := h.fw hl'
      obtain ⟨u', hu', _⟩ := hroot'.cyclicResLoan_fwd hR
      subst hu'
      exact ⟨_, _, _, hw'⟩
    · intro ℓ τ ρ_l w _ hsl
      obtain ⟨w₀, hw₀, hag⟩ := h.hbwd _ _ hsl
      obtain ⟨y, hy, _⟩ := hag.shrLoan
      subst hy
      exact ⟨_, _, hw₀⟩
    · intro ℓ w π' τ v' hu' hσ hxp hh
      subst hu'
      obtain ⟨ρ_l, v_l', hl', hlink⟩ := hn.env.exclusiveLinked _ _ ℓ hu₀ rfl
      obtain ⟨ℓ₁, hel, hll, heb⟩ := hlink.ids
      cases heb
      obtain ⟨v'', hv'', _⟩ := h.target hw hn.sep hn.σl hπ hl' hll hσ
        (fun hm => exclusiveLoan_not_ov hel (h.inReg_ov hm hl')) (hreal _ _ _ hxp hh)
      exact ⟨v'', hv''⟩
    · intro ℓ τ_r π' τ v' ρ_l w hu' hσ hxp hsl hh
      subst hu'
      obtain ⟨w₀, hw₀, hag⟩ := h.hbwd _ _ hsl
      obtain ⟨y, hy, _⟩ := hag.shrLoan
      subst hy
      refine h.target hw hn.sep hn.σl hπ hw₀ rfl hσ (fun hm => ?_) (hreal _ _ _ hxp hh)
      rcases (h.inReg_ov hm hw₀).inv with hc | ⟨_, _, he, hno, _⟩
      · exact hc
      · cases he
        exact hno _ _ hu₀
    · intro ℓ τ_r π' τ v' hu' hσ hxp hh
      subst hu'
      obtain ⟨ρ_l, v_l', hl', hlink⟩ := hn.env.exclusiveLinked _ _ ℓ hu₀ rfl
      obtain ⟨ℓ₁, hel, hll, heb⟩ := hlink.ids
      cases heb
      exact h.target hw hn.sep hn.σl hπ hl' hll hσ
        (fun hm => exclusiveLoan_not_ov hel (h.inReg_ov hm hl')) (hreal _ _ _ hxp hh)
    · intro ℓ τ_r π' τ v' hu' hσ hxp hh
      subst hu'
      obtain ⟨ρ_l, v_l', hl', hlink⟩ := hn.env.exclusiveLinked _ _ ℓ hu₀ rfl
      obtain ⟨ℓ₁, hel, hll, heb⟩ := hlink.ids
      cases heb
      exact h.target hw hn.sep hn.σl hπ hl' hll hσ
        (fun hm => exclusiveLoan_not_ov hel (h.inReg_ov hm hl')) (hreal _ _ _ hxp hh)
    · intro b w i τ v' _ hσb _ hh
      have hi : i ≠ φ := fun he => hn.sep.boxFresh b i tmp hσb (he ▸ List.mem_cons_self ..)
      exact hw.root ((HeapRead.update_ne hi).mp hh)
  have hsame : (∀ π' τ, ConcreteCell u₀ → x_l = .ptr π' τ → x_l = x_l) :=
    fun _ _ _ _ => rfl
  by_cases hq : q₀.id_block = φ
  · obtain ⟨b, Y⟩ := q₀
    change b = φ at hq
    subst hq
    have hY : Read v_l Y x_l := by
      cases hx with
      | base hπ' hl' hr' =>
          cases hπ'
          rw [Heap.lookup_update_self] at hl'
          cases hl'
          exact hr'
    refine ⟨u, x_l, hu, by rw [rl_of_eq]; exact hw.write.read_below hY, ?_⟩
    exact key x_l (PLayRel.refl _) hsame (fun vs _ he => ⟨vs, he, rfl⟩)
      (fun _ _ _ vs _ he => ⟨vs, he, rfl⟩) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)
  · have hxr : HeapRead Hr q₀ x_l := (HeapRead.update_ne hq).mp hx
    by_cases hc : q₀.id_block = π.id_block ∧ π.projs <+: q₀.projs
    · obtain ⟨Y, hY⟩ := prefix_path hc.1 hc.2
      rw [hY] at hl₀
      obtain ⟨hY0, hnc⟩ := h.locAbove hn.sep hn.σl hπ hl₀ hu₀ hna
      subst hY0
      rw [PPath.append_nil] at hY
      subst hY
      cases HeapRead.deterministic hxr hw.dest
      have hb := hw.write.read_below (Read.empty (v := v_l) rfl rfl)
      rw [PPath.append_nil] at hb
      refine ⟨u, v_l, hu, by rw [rl_of_ne hq]; exact hb, ?_⟩
      exact key v_l hw.lay (fun _ _ hc' => absurd hc' hnc) (fun _ hc' => absurd hc' hnc)
        (fun _ _ _ _ hc' => absurd hc' hnc) (fun _ hc' => absurd hc' hnc)
        (fun _ _ hc' => absurd hc' hnc)
    · obtain ⟨x', hx', hc'⟩ := hw.write.read_old hxr hc
      rcases hc' with ⟨R, hR, hne, hW⟩ | rfl
      · obtain ⟨htup, hadt, hptr, hlit, hfnp⟩ := Write.shape hW hne
        refine ⟨u, x', hu, by rw [rl_of_ne hq]; exact hx', ?_⟩
        exact key x' (hW.layRel (HeapRead.below hxr (hR ▸ hw.dest)) hw.lay)
          (fun π' τ _ he => absurd he (hptr π' τ)) (fun vs _ he => htup vs he)
          (fun T c τs vs _ he => hadt T c τs vs he) (fun lv _ he => absurd he (hlit lv))
          (fun f τs _ he => absurd he (hfnp f τs))
      · refine ⟨u, x', hu, by rw [rl_of_ne hq]; exact hx', ?_⟩
        exact key x' (PLayRel.refl _) hsame (fun vs _ he => ⟨vs, he, rfl⟩)
          (fun _ _ _ vs _ he => ⟨vs, he, rfl⟩) (fun _ _ _ => rfl) (fun _ _ _ _ => rfl)

theorem Aligned.uncons {Ω_l : Env} {es : List LLBC.EnvElem} {x : String} {i : BlockId}
    {v : LLBC.Value} (h : Aligned (.binding x i :: Ω_l) (.binding (.named x) v :: es)) :
    Aligned Ω_l es := by
  cases h with
  | nil hl => cases hl
  | frame _ hl => cases hl
  | binder h' hl he =>
      cases hl
      cases he
      exact h'
  | anon _ he => cases he

/-- The relation of the new state, with σ before normalisation. -/
theorem WSetup.envRel (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest) (hw : WHeap D Hr Hr₂ φ π v_l x_d)
    (hn : NInv D (Hr.update φ (.value v_l)) (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ)
    (hπ : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ (shift ρ) π)
    (hπφ : π.id_block ≠ φ) :
    ∀ n, EnvRel D Hr₂ (Ω₂.pushAnon v_dest) (relσ σ φ π) n Ω_l (Ω₂.pushAnon v_dest) := by
  have hal : Aligned Ω_l Ω₁.elems := ((hn.rel 1).aligned).uncons
  exact EnvRel.ofLocal (h.envInv (h.acyclic hn.sep hn.σl hπ hπφ))
    (.anon (hal.ofSkel (EnvWrite.skel h.hd h.w (.jump ⟨rfl, rfl⟩) :
      EnvSkel NoNode (WJ v_dest v) Ω₁ Ω₂)) rfl)
    (fun ρ' q hr hl => h.localOK hw hn hπ hπφ ρ' q hr hl)

end LocalW

/-! ## The store step -/

theorem Read.write_exists {v x w : Value} {P : PathElems} (h : Read v P x) :
    ∃ v', Write D v P w v' := by
  induction h with
  | empty hP _ =>
      subst hP
      exact ⟨w, .empty rfl rfl⟩
  | fieldTuple hv hi hP _ ih =>
      obtain ⟨v', hv'⟩ := ih
      exact ⟨_, .fieldTuple hv hi hP hv' rfl⟩
  | fieldAdt hv hi hP _ ih =>
      obtain ⟨v', hv'⟩ := ih
      exact ⟨_, .fieldAdt hv hi hP hv' rfl⟩

theorem HeapRead.write_exists {H : Heap} {π : Path} {x w : Value} (h : HeapRead H π x) :
    ∃ H', HeapWrite D H π w H' := by
  cases h with
  | base hπ hl hr =>
      obtain ⟨v', hv'⟩ := Read.write_exists (D := D) (w := w) hr
      exact ⟨_, .base hπ hl hv' rfl⟩

/-- The root of the pending block holds `v_l`, whose layout is compatible with that
    of the pending value `v`. -/
theorem NInv.rootLay {Ω₁ : LLBC.Env} {tmp : String} {v : LLBC.Value} {Ω_l : Env}
    {σ : IdSubst} {φ : BlockId} {Hr : Heap} {v_l : Value}
    (hn : NInv D (Hr.update φ (.value v_l)) (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ) :
    LayoutCompat D v_l v := by
  obtain ⟨v_r, x, hr, hh, hok, _⟩ := Reach.localOK hn.env hn.sep hn.rel
    (.root (x := tmp) (v := v) (by simp [LLBC.Env.cons]) rfl)
    (.binder (.here rfl rfl rfl) rfl rfl)
  cases LLBC.EnvRead.deterministic hr (root_read Ω₁ tmp v)
  cases HeapRead.deterministic hh (.base rfl (Heap.lookup_update_self _ _ _) (.empty rfl rfl))
  exact hok.1

/-- `Eval-Assign`'s final write from a virtual state: the pending root `tmp ↦ φ`
    holding `v` (PL value `v_l`) is stored at the destination `ρ` (PL location
    `π`). -/
theorem sim_store {Ω₁ Ω₂ : LLBC.Env} {tmp : String} {ρ : LLBC.Path} {v v_dest : LLBC.Value}
    {Ω_l : Env} {σ : IdSubst} {φ : BlockId} {π : Path} {Hr : Heap} {v_l x_d : Value}
    (h : WSetup D Ω₁ Ω₂ tmp ρ v v_dest)
    (hn : NInv D (Hr.update φ (.value v_l)) (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ)
    (hcl : State.Closed ⟨Hr, Ω_l⟩) (hvl : v_l.ids ⊆ Hr.dom) (hφ : φ ∉ Hr.dom)
    (hπ : Loc (.binding tmp φ :: Ω_l) (Ω₁.cons (.named tmp) v) σ (shift ρ) π)
    (hxd : HeapRead Hr π x_d) (hdl : LayoutCompat D x_d v_dest) :
    ∃ Hr₂, HeapWrite D Hr π v_l Hr₂ ∧ EnvInv D (Ω₂.pushAnon v_dest) ∧
      State.Closed ⟨Hr₂, Ω_l⟩ ∧ ∃ σ' : IdSubst, Separated Ω_l (Ω₂.pushAnon v_dest) σ' ∧
        ∀ n, EnvRel D Hr₂ (Ω₂.pushAnon v_dest) σ' n Ω_l (Ω₂.pushAnon v_dest) := by
  have hπφ : π.id_block ≠ φ := fun he => hφ (he ▸ hxd.mem_dom)
  obtain ⟨Hr₂, hW⟩ := HeapRead.write_exists (D := D) (w := v_l) hxd
  have hlay : PLayRel D x_d v_l := by
    intro τ hτ
    obtain ⟨τd, τvd, hxl, hvd, c1⟩ := hdl
    obtain ⟨τv, τw, hv, hw, c2⟩ := h.hcomp
    obtain ⟨τl, τv', hl, hv', c3⟩ := hn.rootLay
    have hw' : v_dest.layout D = some τw := hw
    have hv'' : v.layout D = some τv := hv
    rw [hτ] at hxl
    cases hxl
    rw [hvd] at hw'
    cases hw'
    rw [hv''] at hv'
    cases hv'
    exact ⟨τl, hl, .trans c1 (.trans (.symm c2) (.symm c3))⟩
  have hnp : ∀ q π' τ, HeapRead (Hr.update φ (.value v_l)) q (.ptr π' τ) → π'.id_block ≠ φ := by
    intro q π' τ hq he
    by_cases hb : q.id_block = φ
    · cases hq with
      | base hq' hl hr =>
          subst hq'
          change _ = φ at hb
          subst hb
          rw [Heap.lookup_update_self] at hl
          cases hl
          have hsub := Read.ids_subset hr
          have hm : π'.id_block ∈ (Value.ptr π' τ).ids := by simp
          exact hφ (he ▸ hvl (hsub hm))
    · have hq' := (HeapRead.update_ne hb).mp hq
      have hsub := HeapRead.ids_subset hcl.2 hq'
      have hm : π'.id_block ∈ (Value.ptr π' τ).ids := by simp
      exact hφ (he ▸ hsub hm)
  have hw : WHeap D Hr Hr₂ φ π v_l x_d := ⟨hφ, hW, hxd, hlay, hnp⟩
  have henv := h.envInv (h.acyclic hn.sep hn.σl hπ hπφ)
  have hrel := h.envRel hw hn hπ hπφ
  obtain ⟨hcl', _⟩ := StateWrite.closed (S := ⟨Hr, Ω_l⟩) (S' := ⟨Hr₂, Ω_l⟩) hcl hvl ⟨hW, rfl⟩
  exact ⟨Hr₂, hW, henv, hcl', _, h.separated hn.sep hn.σl hπ hπφ henv,
    fun n => (hrel n).normσ [] rfl⟩

end BorrowCheck.PL.Sim

end
