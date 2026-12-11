module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitOSVDef
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapDR
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WrapV
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCascadeFks
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlDeadRegion
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitActNorm
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitHiddenWrap

@[expose] public section

/-!
# OSV along the End exit pass (round m146D)

`Env.OuterStructViews_m146D` (OSV, `ExitOSVDef.lean`) is asserted once, at the state the End exit
pass starts from (the row `outerStruct_m146D` (deleted in round m151D: OSV now comes from the stored conjunct `outer_anchor`)), and **proved** kept by every
step of the pass here, so that the walk reads it at each of its states (`Env.WalkViolator.osv`).

An OSV configuration of a binding is a chain of nodes along `T = Q ++ loan :: loan :: R`: visible
nodes along `Q`, the activated reserved loan at `Q`, its fake loan, structural nodes along `R`,
the mutable borrow at `T`. Every node at a strict prefix of `T` other than `Q` has a visible
child (`Value.visibleChildAt`), and so has the mutable borrow at `T`. The step classes of the pass
(m145 Checkpoint 3, last rows; checked here one by one, not only the cascade):
* **blocking writes** (`Value.osvCfg_block_m146D`): the new node at the written position, or the
  folded value above it, has no visible child and is no activated reserved loan, so no
  configuration of the target passes through it, and the configuration is read back unchanged
  in its headers (`Write.read_back_nonext`). These are: the pins (PMB), the terminal WRAP (`⊥`,
  activated or in a fold field), WRAP-V (VML), WRAP-DR (DMB / DSB), and every cascade step below
  a folded value (LOWER, NORM at depth, ActLOWER, P-DEMOTE: the write is inside the folded value);
* **the mutable-borrow view rewrite** (`Value.osvCfg_mbView_m146D`): ActNORM (also below a
  visible activated reserved loan, the only step writing on a configuration): same children,
  visible children, pin blocking and initial lifetime.
All steps keep `hidden` and `anchors`, hence `frz` and `chain`.
-/

namespace BorrowCheck.LLBCA

/-! ### Structural paths are the visible paths through `deref` / `field` edges -/

/-- A structural path is visible. -/
theorem Value.StructAlong.visibleAlong_m146D : ∀ {v : Value} {P : PathElems},
    v.StructAlong P → v.VisibleAlong P
  | _, [], _ => Value.visibleAlong_nil _
  | v, e :: P, h => by
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hs⟩ := h
              exact Value.visibleAlong_cons.mpr ⟨c, by simpa [Value.visibleChildAt] using hc,
                Value.StructAlong.visibleAlong_m146D hs⟩
          | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
      | box c =>
          cases e with
          | deref =>
              exact Value.visibleAlong_cons.mpr ⟨c, rfl, Value.StructAlong.visibleAlong_m146D h⟩
          | var | field _ | loan | cycle | bot | ifThenElse => exact (show False from h).elim
      | mutBorrow _ _ _ _ _ c =>
          cases e with
          | deref =>
              exact Value.visibleAlong_cons.mpr ⟨c, rfl, Value.StructAlong.visibleAlong_m146D h⟩
          | var | field _ | loan | cycle | bot | ifThenElse => exact (show False from h).elim
      | adt _ _ b _ _ vs _ _ _ =>
          cases b with
          | false =>
              cases e with
              | var | deref | loan | cycle | bot | field _ | ifThenElse =>
                  exact (show False from h).elim
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c, hc, hs⟩ := h
                  exact Value.visibleAlong_cons.mpr ⟨c, by simpa [Value.visibleChildAt] using hc,
                    Value.StructAlong.visibleAlong_m146D hs⟩
              | var | deref | loan | cycle | bot | ifThenElse => exact (show False from h).elim
      | _ =>
          cases e with
          | var | deref | loan | cycle | bot | field _ | ifThenElse =>
              exact (show False from h).elim

/-! ### Writes -/

/-- A write through a fake mutable loan keeps the loan and writes its content. -/
theorem Write.cons_inv_fakeMutLoan_m146D {old nv : Value} {e : PathElem} {S : PathElems}
    {γ : Option Lifetime} {c' : Value} (h : Write old (e :: S) nv (.fakeMutLoan γ c')) :
    ∃ c, old = .fakeMutLoan γ c ∧ Write c S nv c' ∧ e = .loan := by
  cases h with
  | fakeMutLoan hv hP hout hinner =>
      injection hP with he hS
      subst he hS hv
      injection hout with h1 h2
      subst h1 h2
      exact ⟨_, rfl, hinner, rfl⟩
  | _ => simp_all

/-- Reads of the target of a write of a node with the children of the overwritten one, back to
    the source: the same node, the overwritten node itself, or a node written strictly below. -/
theorem Write.read_back_sameChildren_m146D {root out old nt : Value} {W S : PathElems}
    {y' : Value} (hr : Read root W old) (hw : Write root W nt out)
    (hc : ∀ e, nt.childAt e = old.childAt e) (h : Read out S y') :
    ∃ y, Read root S y ∧ (y = y' ∨ (S = W ∧ y = old ∧ y' = nt) ∨
      ∃ e Z, W = S ++ e :: Z ∧ Write y (e :: Z) nt y') := by
  rcases hw.read_cases h with ⟨-, hs⟩ | ⟨Z, rfl, hn⟩ | ⟨Z, hZ, hZne, y, hy, hwy⟩
  · exact ⟨y', hs, .inl rfl⟩
  · cases Z with
    | nil =>
        obtain rfl := Read.det hn (.base rfl rfl)
        exact ⟨old, by simpa using hr, .inr (.inl ⟨by simp, rfl, rfl⟩)⟩
    | cons e Z =>
        obtain ⟨c, hce, hcr⟩ := Read.cons_iff.mp hn
        rw [hc e] at hce
        exact ⟨y', hr.append (Read.cons_iff.mpr ⟨c, hce, hcr⟩), .inl rfl⟩
  · cases Z with
    | nil => exact absurd rfl hZne
    | cons e Z => exact ⟨y, hy, .inr (.inr ⟨e, Z, hZ, hwy⟩)⟩

/-- Visibility back across a write of a node with the visible children of the overwritten one. -/
theorem Write.visibleAlong_back_sameVis_m146D {root out old nt : Value} {W : PathElems}
    (hr : Read root W old) (hw : Write root W nt out)
    (hvc : ∀ e, nt.visibleChildAt e = old.visibleChildAt e) {S : PathElems}
    (h : out.VisibleAlong S) : root.VisibleAlong S := by
  by_cases hS : ∃ (e : PathElem) (Z : PathElems), S = W ++ e :: Z
  · obtain ⟨e, Z, rfl⟩ := hS
    obtain ⟨hvW, hvn⟩ := (Read.visibleAlong_append hw.readback (e :: Z)).mp h
    have hvW₀ : root.VisibleAlong W := (hw.visibleAlong_iff W fun e' Z' h' => by
      have := congrArg List.length h'
      simp at this).mp hvW
    obtain ⟨d, hd, hdv⟩ := Value.visibleAlong_cons.mp hvn
    rw [hvc e] at hd
    exact (Read.visibleAlong_append hr (e :: Z)).mpr
      ⟨hvW₀, Value.visibleAlong_cons.mpr ⟨d, hd, hdv⟩⟩
  · exact (hw.visibleAlong_iff S fun e Z h' => hS ⟨e, Z, h'⟩).mp h

/-- `Write.visibleAlong_back_sameVis_m146D` for structural paths, when the rewritten node is a set
    of variants if the old one is (round m637A). -/
theorem Write.structAlong_back_sameVis_m637 {root out old nt : Value} {W : PathElems}
    (hr : Read root W old) (hw : Write root W nt out)
    (hvc : ∀ e, nt.visibleChildAt e = old.visibleChildAt e)
    (hk : ∀ e P, nt.StructAlong (e :: P) → ¬ old.IsVariantsNode) {S : PathElems}
    (h : out.StructAlong S) : root.StructAlong S := by
  refine Value.StructAlong.of_visibleAlong_m151D
    (Write.visibleAlong_back_sameVis_m146D hr hw hvc h.visibleAlong_m151D) h.edges_m151D ?_
  have hn := h.noVariantsAlong_m637
  intro Q e S' c hSQ hrc hc
  by_cases hWQ : W <+: Q
  · obtain ⟨T, rfl⟩ := hWQ
    obtain ⟨m, hm, hmT⟩ := hrc.split
    obtain rfl := Read.det hm hr
    cases T with
    | nil =>
        obtain rfl := Read.det hmT (.base rfl rfl)
        have hS : out.StructAlong (W ++ e :: S') := by subst hSQ; simpa using h
        exact hk e S' (Value.StructAlong.split_m637 hw.readback hS).2 hc
    | cons x T =>
        have hvis : nt.VisibleAlong (x :: T ++ e :: S') :=
          ((Read.visibleAlong_append hw.readback (x :: T ++ e :: S')).mp
            (by rw [← List.append_assoc, ← hSQ]; exact h.visibleAlong_m151D)).2
        obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hvis
        obtain ⟨d', hd', hrd⟩ := Read.cons_iff.mp hmT
        rw [Value.childAt_of_visibleChildAt ((hvc x).symm.trans hd)] at hd'
        cases hd'
        exact hn (W ++ x :: T) e S' c hSQ
          (hw.readback.append (Read.cons_iff.mpr ⟨d, Value.childAt_of_visibleChildAt hd, hrd⟩)) hc
  · by_cases hQW : Q <+: W
    · obtain ⟨T, rfl⟩ := hQW
      cases T with
      | nil => exact hWQ ⟨[], by simp⟩
      | cons x T =>
          obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := hw.split
          obtain rfl := Read.det hr₁ hrc
          exact hn Q e S' v₁' hSQ hw₀.readback ((hw₁.isVariantsNode_cons_m637).mpr hc)
    · exact hn Q e S' c hSQ ((hw.read_disjoint_value ⟨hWQ, hQW⟩).mpr hrc) hc

/-! ### OSV configurations of one binding -/

/-- Proof-only: **an OSV configuration of a root** (the value part of the premises of
    `Env.OuterStructViews_m146D`, for the pin predicate `H`): a visible activated reserved loan at
    `Q`, a mutable borrow of initial lifetime `α₀` at a structural path `R` of its given-back
    value, the whole path pinnable for `H`. -/
def Value.OsvCfg_m146D (H : Lifetime → Prop) (root : Value) (Q R : PathElems) (α₀ : Lifetime) :
    Prop :=
  ∃ (a : Option Lifetime) (τ_p₁ τ_c₁ : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
    (γ : Option Lifetime) (v : Value) (ℓ : LoanId) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty)
    (w : Value),
    root.VisibleAlong Q ∧ Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)) ∧
    v.StructAlong R ∧ Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
    root.PinnableAlong H (Q ++ .loan :: .loan :: R)

/-- **A configuration not passing through the written position is one of the source**, with the
    same headers (`Write.read_back_nonext`): the activated reserved loan and its fake loan keep
    their headers, the given-back value is written at most strictly below `R`'s end, which keeps
    `R` visible (`Write.visibleAlong_nonext`) and structural; pinnability by `Write.head_cons`. -/
theorem Value.osvCfg_nonext_m146D {root out old nt : Value} {W Q R : PathElems}
    {H : Lifetime → Prop} {α₀ : Lifetime} (hr : Read root W old) (hw : Write root W nt out)
    (hT : ∀ U, Q ++ .loan :: .loan :: R ≠ W ++ U) (h : Value.OsvCfg_m146D H out Q R α₀) :
    Value.OsvCfg_m146D H root Q R α₀ := by
  obtain ⟨a, τ_p₁, τ_c₁, β, τ_f, γ, v, ℓ, α, τ_p_0, τ_p, w, hvis, hrK, hR, hrM, hpin⟩ := h
  have hQ : ∀ U, Q ≠ W ++ U := fun U hU =>
    hT (U ++ .loan :: .loan :: R) (by rw [hU, List.append_assoc])
  have hQl : ∀ U, Q ++ [.loan] ≠ W ++ U := fun U hU =>
    hT (U ++ .loan :: R) (by
      have h' := congrArg (· ++ .loan :: R) hU
      simpa only [List.append_assoc, List.cons_append, List.nil_append] using h')
  have hrF : Read out (Q ++ [.loan]) (.fakeMutLoan γ v) :=
    hrK.append (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
  have hrT : Read out (Q ++ .loan :: .loan :: R) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨_, rfl, hrM⟩⟩)
  -- the activated reserved loan
  obtain ⟨rK, hrK₀, hrelK⟩ := hw.read_back_nonext hr hQ hrK
  obtain ⟨c₀, rfl⟩ : ∃ c₀, rK = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀ := by
    rcases hrelK with he | ⟨T₁, hT₁, hwT, -⟩
    · exact ⟨_, he.symm⟩
    · cases T₁ with
      | nil => exact absurd (by simpa using hT₁.symm) (hQ [])
      | cons e T₁ => exact Write.cons_inv_activatedResLoan hwT
  -- the fake loan
  obtain ⟨rF, hrF₀, hrelF⟩ := hw.read_back_nonext hr hQl hrF
  obtain ⟨v₀, rfl, hv₀⟩ : ∃ v₀, rF = .fakeMutLoan γ v₀ ∧
      (v₀ = v ∨ ∃ T₂, W = Q ++ .loan :: .loan :: T₂ ∧ Write v₀ T₂ nt v) := by
    rcases hrelF with he | ⟨T₁, hT₁, hwT, -⟩
    · exact ⟨v, he.symm, .inl rfl⟩
    · cases T₁ with
      | nil => exact absurd (by simpa using hT₁.symm) (hQl [])
      | cons e T₁ =>
          obtain ⟨c, rfl, hwc, rfl⟩ := Write.cons_inv_fakeMutLoan_m146D hwT
          exact ⟨c, rfl, .inr ⟨T₁, by simpa using hT₁, hwc⟩⟩
  have hc₀ : c₀ = .fakeMutLoan γ v₀ := by
    obtain ⟨m, hm, hmF⟩ := hrF₀.split
    obtain rfl := Read.det hm hrK₀
    obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmF
    simp only [Value.childAt, Option.some.injEq] at hc
    subst hc
    exact Read.det (.base rfl rfl) hcr
  subst hc₀
  -- the mutable borrow
  obtain ⟨rM, hrM₀, hrelM⟩ := hw.read_back_nonext hr hT hrT
  obtain ⟨w₀, rfl⟩ : ∃ w₀, rM = .mutBorrow ℓ α₀ α τ_p_0 τ_p w₀ := by
    rcases hrelM with he | ⟨T₁, hT₁, hwT, -⟩
    · exact ⟨_, he.symm⟩
    · cases T₁ with
      | nil => exact absurd (by simpa using hT₁.symm) (hT [])
      | cons e T₁ =>
          obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwT
          exact ⟨w₀, rfl⟩
  have hrM₁ : Read v₀ R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) := by
    have h₁ := hrM₀
    rw [show Q ++ .loan :: .loan :: R = (Q ++ [.loan]) ++ .loan :: R by simp] at h₁
    obtain ⟨m, hm, hmR⟩ := h₁.split
    obtain rfl := Read.det hm hrF₀
    obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hmR
    simp only [Value.childAt, Option.some.injEq] at hc
    subst hc
    exact hcr
  -- `R` structural in the source's given-back value
  have hR₀ : v₀.StructAlong R := by
    rcases hv₀ with rfl | ⟨T₂, hW, hwv⟩
    · exact hR
    · have hRn : ∀ U, R ≠ T₂ ++ U := fun U hU => hT U (by rw [hU, hW]; simp)
      exact (hwv.structAlong_iff_m637 R fun e S h => hRn _ h).mp hR
  -- pinnability
  have hpin₀ : root.PinnableAlong H (Q ++ .loan :: .loan :: R) := by
    intro P₁ e P₂ y hP hy hb
    obtain ⟨y', hy', -⟩ := Read.split (π₀ := P₁) (π₁ := e :: P₂) (hP ▸ hrT)
    rcases hw.read_cases hy' with ⟨-, hs⟩ | ⟨S, hS, -⟩ | ⟨S, -, hSne, old', hold, hwo⟩
    · rw [Read.det hy hs] at hb
      exact hpin P₁ e P₂ y' hP hy' hb
    · exact hT (S ++ e :: P₂) (by rw [hP, hS, List.append_assoc])
    · cases S with
      | nil => exact hSne rfl
      | cons e' S =>
          rw [Read.det hy hold] at hb
          exact hpin P₁ e P₂ y' hP hy' ((Write.head_cons hwo).1 H |>.mpr hb)
  exact ⟨a, τ_p₁, τ_c₁, β, τ_f, γ, v₀, ℓ, α, τ_p_0, τ_p, w₀, (hw.visibleAlong_nonext hQ).mp hvis,
    hrK₀, hR₀, hrM₁, hpin₀⟩

/-- **A blocking write keeps the configurations** (pins, WRAP, WRAP-V, WRAP-DR, the cascade's
    writes inside a folded value): when the node `b` the target reads at a prefix `Wb` of the
    written position has no visible child and is no activated reserved loan, no configuration of
    the target passes through `Wb` (the nodes of a configuration at the prefixes of `T` other than
    `Q` all have a visible child, the node at `Q` is the activated reserved loan), so none extends
    the written position (`Value.osvCfg_nonext_m146D`). -/
theorem Value.osvCfg_block_m146D {root out old nt b : Value} {W Wb V Q R : PathElems}
    {H : Lifetime → Prop} {α₀ : Lifetime} (hr : Read root W old) (hw : Write root W nt out)
    (hWb : W = Wb ++ V) (hb : Read out Wb b) (hbv : ∀ e, b.visibleChildAt e = none)
    (hbarl : ∀ a τ_p₁ τ_c₁ β τ_f c, b ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)
    (h : Value.OsvCfg_m146D H out Q R α₀) : Value.OsvCfg_m146D H root Q R α₀ := by
  refine Value.osvCfg_nonext_m146D hr hw (fun U hU => ?_) h
  obtain ⟨a, τ_p₁, τ_c₁, β, τ_f, γ, v, ℓ, α, τ_p_0, τ_p, w, hvis, hrK, hR, hrM, -⟩ := h
  have hU' : Q ++ .loan :: .loan :: R = Wb ++ (V ++ U) := by rw [hU, hWb, List.append_assoc]
  have hnv : ∀ e, ¬ ∃ c, b.visibleChildAt e = some c := fun e ⟨c, hc⟩ => by
    rw [hbv e] at hc
    cases hc
  rcases List.prefix_or_prefix_of_prefix (l₃ := Q ++ .loan :: .loan :: R)
      (List.prefix_append Q _) ⟨_, hU'.symm⟩ with ⟨Z, hZ⟩ | ⟨Z, hZ⟩
  · /- `Q` is a prefix of `Wb` -/
    subst hZ
    cases Z with
    | nil =>
        simp only [List.append_nil] at hb
        exact hbarl _ _ _ _ _ _ (Read.det hb hrK)
    | cons e Z =>
        have hZU : e :: (Z ++ (V ++ U)) = .loan :: .loan :: R := by
          have := hU'
          simp only [List.append_assoc, List.cons_append] at this
          exact (List.append_cancel_left this).symm
        obtain ⟨rfl, hZU'⟩ := List.cons.inj hZU
        obtain ⟨m, hm, hmb⟩ := hb.split
        obtain rfl := Read.det hm hrK
        obtain ⟨c, hc, hcb⟩ := Read.cons_iff.mp hmb
        simp only [Value.childAt, Option.some.injEq] at hc
        subst hc
        have hvF : (Value.fakeMutLoan γ v).VisibleAlong (.loan :: R) :=
          Value.visibleAlong_cons.mpr ⟨v, rfl, Value.StructAlong.visibleAlong_m146D hR⟩
        rw [← hZU'] at hvF
        have hvb := ((Read.visibleAlong_append hcb (V ++ U)).mp hvF).2
        cases hVU : V ++ U with
        | cons e' U' =>
            rw [hVU] at hvb
            obtain ⟨c', hc', -⟩ := Value.visibleAlong_cons.mp hvb
            exact hnv e' ⟨c', hc'⟩
        | nil =>
            rw [hVU, List.append_nil] at hZU'
            have hrF : Read (Value.fakeMutLoan γ v) (.loan :: R) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
              Read.cons_iff.mpr ⟨v, rfl, hrM⟩
            rw [← hZU'] at hrF
            obtain rfl := Read.det hcb hrF
            exact hnv .deref ⟨w, rfl⟩
  · /- `Wb` is a prefix of `Q` -/
    subst hZ
    cases Z with
    | nil =>
        simp only [List.append_nil] at hrK
        exact hbarl _ _ _ _ _ _ (Read.det hb hrK)
    | cons e Z =>
        obtain ⟨-, hvn⟩ := (Read.visibleAlong_append hb (e :: Z)).mp hvis
        obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hvn
        exact hnv e ⟨c, hc⟩

/-- **The view rewrite of a mutable borrow keeps the configurations** (ActNORM): the rewritten
    node has the children, visible children, pin blocking and initial lifetime of the old one. -/
theorem Value.osvCfg_mbView_m146D {root out : Value} {W Q R : PathElems} {H : Lifetime → Prop}
    {α₀ : Lifetime} {ℓm : LoanId} {αm₀ : Lifetime} {αm αm' : Option Lifetime}
    {τm0 τm : BC.Ty} {wm : Value}
    (hr : Read root W (.mutBorrow ℓm αm₀ αm τm0 τm wm))
    (hw : Write root W (.mutBorrow ℓm αm₀ αm' τm0 τm wm) out)
    (h : Value.OsvCfg_m146D H out Q R α₀) : Value.OsvCfg_m146D H root Q R α₀ := by
  obtain ⟨a, τ_p₁, τ_c₁, β, τ_f, γ, v, ℓ, α, τ_p_0, τ_p, w, hvis, hrK, hR, hrM, hpin⟩ := h
  have hc : ∀ e, (Value.mutBorrow ℓm αm₀ αm' τm0 τm wm).childAt e =
      (Value.mutBorrow ℓm αm₀ αm τm0 τm wm).childAt e := fun e => Value.childAt_mutBorrow_view e
  have hvc : ∀ e, (Value.mutBorrow ℓm αm₀ αm' τm0 τm wm).visibleChildAt e =
      (Value.mutBorrow ℓm αm₀ αm τm0 τm wm).visibleChildAt e := fun e => by
    cases e with
    | deref => rfl
    | var | loan | cycle | bot | field _ | ifThenElse => rfl
  have hrF : Read out (Q ++ [.loan]) (.fakeMutLoan γ v) :=
    hrK.append (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
  have hrT : Read out (Q ++ .loan :: .loan :: R) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨_, rfl, hrM⟩⟩)
  -- the activated reserved loan
  obtain ⟨rK, hrK₀, hrelK⟩ := Write.read_back_sameChildren_m146D hr hw hc hrK
  obtain ⟨c₀, rfl⟩ : ∃ c₀, rK = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀ := by
    rcases hrelK with he | ⟨-, -, he⟩ | ⟨e, Z, -, hwT⟩
    · exact ⟨_, he⟩
    · cases he
    · exact Write.cons_inv_activatedResLoan hwT
  -- the fake loan and the given-back value
  obtain ⟨rF, hrF₀, hrelF⟩ := Write.read_back_sameChildren_m146D hr hw hc hrF
  obtain ⟨v₀, rfl, hv₀⟩ : ∃ v₀, rF = .fakeMutLoan γ v₀ ∧
      (v₀ = v ∨ ∃ Z, Write v₀ Z (.mutBorrow ℓm αm₀ αm' τm0 τm wm) v ∧
        Read v₀ Z (.mutBorrow ℓm αm₀ αm τm0 τm wm)) := by
    rcases hrelF with he | ⟨-, -, he⟩ | ⟨e, Z, hWZ, hwT⟩
    · exact ⟨v, he, .inl rfl⟩
    · cases he
    · obtain ⟨c, rfl, hwc, rfl⟩ := Write.cons_inv_fakeMutLoan_m146D hwT
      refine ⟨c, rfl, .inr ⟨Z, hwc, ?_⟩⟩
      rw [hWZ] at hr
      obtain ⟨m, hm, hmZ⟩ := hr.split
      obtain rfl := Read.det hm hrF₀
      obtain ⟨c', hc', hcZ⟩ := Read.cons_iff.mp hmZ
      simp only [Value.childAt, Option.some.injEq] at hc'
      subst hc'
      exact hcZ
  have hc₀ : c₀ = .fakeMutLoan γ v₀ := by
    obtain ⟨m, hm, hmF⟩ := hrF₀.split
    obtain rfl := Read.det hm hrK₀
    obtain ⟨c, hc', hcr⟩ := Read.cons_iff.mp hmF
    simp only [Value.childAt, Option.some.injEq] at hc'
    subst hc'
    exact Read.det (.base rfl rfl) hcr
  subst hc₀
  -- the mutable borrow
  obtain ⟨rM, hrM₀, hrelM⟩ := Write.read_back_sameChildren_m146D hr hw hc hrT
  obtain ⟨α', τ_p_0', τ_p', w₀, rfl⟩ : ∃ α' τ_p_0' τ_p' w₀,
      rM = .mutBorrow ℓ α₀ α' τ_p_0' τ_p' w₀ := by
    rcases hrelM with he | ⟨-, he₁, he₂⟩ | ⟨e, Z, -, hwT⟩
    · exact ⟨_, _, _, _, he⟩
    · simp only [Value.mutBorrow.injEq] at he₂
      obtain ⟨rfl, rfl, -, -, -, -⟩ := he₂
      exact ⟨_, _, _, _, he₁⟩
    · obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwT
      exact ⟨_, _, _, w₀, rfl⟩
  have hrM₁ : Read v₀ R (.mutBorrow ℓ α₀ α' τ_p_0' τ_p' w₀) := by
    have h₁ := hrM₀
    rw [show Q ++ .loan :: .loan :: R = (Q ++ [.loan]) ++ .loan :: R by simp] at h₁
    obtain ⟨m, hm, hmR⟩ := h₁.split
    obtain rfl := Read.det hm hrF₀
    obtain ⟨c, hc', hcr⟩ := Read.cons_iff.mp hmR
    simp only [Value.childAt, Option.some.injEq] at hc'
    subst hc'
    exact hcr
  -- `R` structural in the source's given-back value
  have hR₀ : v₀.StructAlong R := by
    rcases hv₀ with rfl | ⟨Z, hwv, hrv⟩
    · exact hR
    · exact Write.structAlong_back_sameVis_m637 hrv hwv hvc (fun _ _ _ h => h) hR
  -- pinnability
  have hpin₀ : root.PinnableAlong H (Q ++ .loan :: .loan :: R) := by
    intro P₁ e P₂ y hP hy hbk
    obtain ⟨y', hy', -⟩ := Read.split (π₀ := P₁) (π₁ := e :: P₂) (hP ▸ hrT)
    obtain ⟨y₀, hy₀, hrel⟩ := Write.read_back_sameChildren_m146D hr hw hc hy'
    obtain rfl := Read.det hy hy₀
    rcases hrel with rfl | ⟨-, rfl, rfl⟩ | ⟨e', Z, -, hwo⟩
    · exact hpin P₁ e P₂ y hP hy' hbk
    · simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hbk
    · exact hpin P₁ e P₂ y' hP hy' ((Write.head_cons hwo).1 H |>.mpr hbk)
  exact ⟨a, τ_p₁, τ_c₁, β, τ_f, γ, v₀, ℓ, α', τ_p_0', τ_p', w₀,
    Write.visibleAlong_back_sameVis_m146D hr hw hvc hvis, hrK₀, hR₀, hrM₁, hpin₀⟩

/-- **Hiding a shared loan keeps the configurations** (round m356B, ActHIDE; as
    `Value.osvCfg_mbView_m146D`): the hidden loan has the children, visible children and pin
    blocking of the visible one. -/
theorem Value.osvCfg_shrHide_m356B {root out : Value} {W Q R : PathElems} {H : Lifetime → Prop}
    {α₀ : Lifetime} {ℓm : LoanId} {γm : Option Lifetime} {wm : Value}
    (hr : Read root W (.shrLoan true ℓm γm wm))
    (hw : Write root W (.shrLoan false ℓm γm wm) out)
    (h : Value.OsvCfg_m146D H out Q R α₀) : Value.OsvCfg_m146D H root Q R α₀ := by
  obtain ⟨a, τ_p₁, τ_c₁, β, τ_f, γ, v, ℓ, α, τ_p_0, τ_p, w, hvis, hrK, hR, hrM, hpin⟩ := h
  have hc : ∀ e, (Value.shrLoan false ℓm γm wm).childAt e =
      (Value.shrLoan true ℓm γm wm).childAt e := fun e => Value.childAt_shrHide_m356B e
  have hvc : ∀ e, (Value.shrLoan false ℓm γm wm).visibleChildAt e =
      (Value.shrLoan true ℓm γm wm).visibleChildAt e := fun e => by
    cases e with
    | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl
  have hrF : Read out (Q ++ [.loan]) (.fakeMutLoan γ v) :=
    hrK.append (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
  have hrT : Read out (Q ++ .loan :: .loan :: R) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨_, rfl, hrM⟩⟩)
  -- the activated reserved loan
  obtain ⟨rK, hrK₀, hrelK⟩ := Write.read_back_sameChildren_m146D hr hw hc hrK
  obtain ⟨c₀, rfl⟩ : ∃ c₀, rK = .activatedResLoan a τ_p₁ τ_c₁ β τ_f c₀ := by
    rcases hrelK with he | ⟨-, -, he⟩ | ⟨e, Z, -, hwT⟩
    · exact ⟨_, he⟩
    · cases he
    · exact Write.cons_inv_activatedResLoan hwT
  -- the fake loan and the given-back value
  obtain ⟨rF, hrF₀, hrelF⟩ := Write.read_back_sameChildren_m146D hr hw hc hrF
  obtain ⟨v₀, rfl, hv₀⟩ : ∃ v₀, rF = .fakeMutLoan γ v₀ ∧
      (v₀ = v ∨ ∃ Z, Write v₀ Z (.shrLoan false ℓm γm wm) v ∧
        Read v₀ Z (.shrLoan true ℓm γm wm)) := by
    rcases hrelF with he | ⟨-, -, he⟩ | ⟨e, Z, hWZ, hwT⟩
    · exact ⟨v, he, .inl rfl⟩
    · cases he
    · obtain ⟨c, rfl, hwc, rfl⟩ := Write.cons_inv_fakeMutLoan_m146D hwT
      refine ⟨c, rfl, .inr ⟨Z, hwc, ?_⟩⟩
      rw [hWZ] at hr
      obtain ⟨m, hm, hmZ⟩ := hr.split
      obtain rfl := Read.det hm hrF₀
      obtain ⟨c', hc', hcZ⟩ := Read.cons_iff.mp hmZ
      simp only [Value.childAt, Option.some.injEq] at hc'
      subst hc'
      exact hcZ
  have hc₀ : c₀ = .fakeMutLoan γ v₀ := by
    obtain ⟨m, hm, hmF⟩ := hrF₀.split
    obtain rfl := Read.det hm hrK₀
    obtain ⟨c, hc', hcr⟩ := Read.cons_iff.mp hmF
    simp only [Value.childAt, Option.some.injEq] at hc'
    subst hc'
    exact Read.det (.base rfl rfl) hcr
  subst hc₀
  -- the mutable borrow
  obtain ⟨rM, hrM₀, hrelM⟩ := Write.read_back_sameChildren_m146D hr hw hc hrT
  obtain ⟨α', τ_p_0', τ_p', w₀, rfl⟩ : ∃ α' τ_p_0' τ_p' w₀,
      rM = .mutBorrow ℓ α₀ α' τ_p_0' τ_p' w₀ := by
    rcases hrelM with he | ⟨-, -, he₂⟩ | ⟨e, Z, -, hwT⟩
    · exact ⟨_, _, _, _, he⟩
    · cases he₂
    · obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwT
      exact ⟨_, _, _, w₀, rfl⟩
  have hrM₁ : Read v₀ R (.mutBorrow ℓ α₀ α' τ_p_0' τ_p' w₀) := by
    have h₁ := hrM₀
    rw [show Q ++ .loan :: .loan :: R = (Q ++ [.loan]) ++ .loan :: R by simp] at h₁
    obtain ⟨m, hm, hmR⟩ := h₁.split
    obtain rfl := Read.det hm hrF₀
    obtain ⟨c, hc', hcr⟩ := Read.cons_iff.mp hmR
    simp only [Value.childAt, Option.some.injEq] at hc'
    subst hc'
    exact hcr
  -- `R` structural in the source's given-back value
  have hR₀ : v₀.StructAlong R := by
    rcases hv₀ with rfl | ⟨Z, hwv, hrv⟩
    · exact hR
    · exact Write.structAlong_back_sameVis_m637 hrv hwv hvc (fun _ _ _ h => h) hR
  -- pinnability
  have hpin₀ : root.PinnableAlong H (Q ++ .loan :: .loan :: R) := by
    intro P₁ e P₂ y hP hy hbk
    obtain ⟨y', hy', -⟩ := Read.split (π₀ := P₁) (π₁ := e :: P₂) (hP ▸ hrT)
    obtain ⟨y₀, hy₀, hrel⟩ := Write.read_back_sameChildren_m146D hr hw hc hy'
    obtain rfl := Read.det hy hy₀
    rcases hrel with rfl | ⟨-, rfl, rfl⟩ | ⟨e', Z, -, hwo⟩
    · exact hpin P₁ e P₂ y hP hy' hbk
    · simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hbk
    · exact hpin P₁ e P₂ y' hP hy' ((Write.head_cons hwo).1 H |>.mpr hbk)
  exact ⟨a, τ_p₁, τ_c₁, β, τ_f, γ, v₀, ℓ, α', τ_p_0', τ_p', w₀,
    Write.visibleAlong_back_sameVis_m146D hr hw hvc hvis, hrK₀, hR₀, hrM₁, hpin₀⟩

/-- **Re-choosing the future of an activated reserved loan keeps the configurations** (round
    m424A, SYNC-A; as `Value.osvCfg_shrHide_m356B`): the rewritten node has the children, visible
    children and pin blocking of the old one; when it is the configuration's own activated loan,
    the source holds the same loan with the old future. -/
theorem Value.osvCfg_arlFuture_m424A {root out : Value} {W Q R : PathElems} {H : Lifetime → Prop}
    {α₀ : Lifetime} {am βm : Option Lifetime} {τpm τcm τfm τfm' : BC.Ty} {cm : Value}
    (hr : Read root W (.activatedResLoan am τpm τcm βm τfm cm))
    (hw : Write root W (.activatedResLoan am τpm τcm βm τfm' cm) out)
    (h : Value.OsvCfg_m146D H out Q R α₀) : Value.OsvCfg_m146D H root Q R α₀ := by
  obtain ⟨a, τ_p₁, τ_c₁, β, τ_f, γ, v, ℓ, α, τ_p_0, τ_p, w, hvis, hrK, hR, hrM, hpin⟩ := h
  have hc : ∀ e, (Value.activatedResLoan am τpm τcm βm τfm' cm).childAt e =
      (Value.activatedResLoan am τpm τcm βm τfm cm).childAt e := fun e =>
    Value.childAt_arlFuture_m424A am τpm τcm βm τfm τfm' cm e
  have hvc : ∀ e, (Value.activatedResLoan am τpm τcm βm τfm' cm).visibleChildAt e =
      (Value.activatedResLoan am τpm τcm βm τfm cm).visibleChildAt e := fun e => by
    cases e with
    | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl
  have hrF : Read out (Q ++ [.loan]) (.fakeMutLoan γ v) :=
    hrK.append (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
  have hrT : Read out (Q ++ .loan :: .loan :: R) (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) :=
    hrK.append (Read.cons_iff.mpr ⟨_, rfl, Read.cons_iff.mpr ⟨_, rfl, hrM⟩⟩)
  -- the activated reserved loan (possibly the rewritten one, with its old future)
  obtain ⟨rK, hrK₀, hrelK⟩ := Write.read_back_sameChildren_m146D hr hw hc hrK
  obtain ⟨τ_f₀, c₀, rfl⟩ : ∃ τ_f₀ c₀, rK = .activatedResLoan a τ_p₁ τ_c₁ β τ_f₀ c₀ := by
    rcases hrelK with he | ⟨-, he₁, he₂⟩ | ⟨e, Z, -, hwT⟩
    · exact ⟨_, _, he⟩
    · simp only [Value.activatedResLoan.injEq] at he₂
      obtain ⟨rfl, rfl, rfl, rfl, -, rfl⟩ := he₂
      exact ⟨_, _, he₁⟩
    · obtain ⟨c₀, rfl⟩ := Write.cons_inv_activatedResLoan hwT
      exact ⟨_, _, rfl⟩
  -- the fake loan and the given-back value
  obtain ⟨rF, hrF₀, hrelF⟩ := Write.read_back_sameChildren_m146D hr hw hc hrF
  obtain ⟨v₀, rfl, hv₀⟩ : ∃ v₀, rF = .fakeMutLoan γ v₀ ∧
      (v₀ = v ∨ ∃ Z, Write v₀ Z (.activatedResLoan am τpm τcm βm τfm' cm) v ∧
        Read v₀ Z (.activatedResLoan am τpm τcm βm τfm cm)) := by
    rcases hrelF with he | ⟨-, -, he⟩ | ⟨e, Z, hWZ, hwT⟩
    · exact ⟨v, he, .inl rfl⟩
    · cases he
    · obtain ⟨c, rfl, hwc, rfl⟩ := Write.cons_inv_fakeMutLoan_m146D hwT
      refine ⟨c, rfl, .inr ⟨Z, hwc, ?_⟩⟩
      rw [hWZ] at hr
      obtain ⟨m, hm, hmZ⟩ := hr.split
      obtain rfl := Read.det hm hrF₀
      obtain ⟨c', hc', hcZ⟩ := Read.cons_iff.mp hmZ
      simp only [Value.childAt, Option.some.injEq] at hc'
      subst hc'
      exact hcZ
  have hc₀ : c₀ = .fakeMutLoan γ v₀ := by
    obtain ⟨m, hm, hmF⟩ := hrF₀.split
    obtain rfl := Read.det hm hrK₀
    obtain ⟨c, hc', hcr⟩ := Read.cons_iff.mp hmF
    simp only [Value.childAt, Option.some.injEq] at hc'
    subst hc'
    exact Read.det (.base rfl rfl) hcr
  subst hc₀
  -- the mutable borrow
  obtain ⟨rM, hrM₀, hrelM⟩ := Write.read_back_sameChildren_m146D hr hw hc hrT
  obtain ⟨α', τ_p_0', τ_p', w₀, rfl⟩ : ∃ α' τ_p_0' τ_p' w₀,
      rM = .mutBorrow ℓ α₀ α' τ_p_0' τ_p' w₀ := by
    rcases hrelM with he | ⟨-, -, he₂⟩ | ⟨e, Z, -, hwT⟩
    · exact ⟨_, _, _, _, he⟩
    · cases he₂
    · obtain ⟨w₀, rfl, -, -⟩ := Write.cons_inv_mutBorrow hwT
      exact ⟨_, _, _, w₀, rfl⟩
  have hrM₁ : Read v₀ R (.mutBorrow ℓ α₀ α' τ_p_0' τ_p' w₀) := by
    have h₁ := hrM₀
    rw [show Q ++ .loan :: .loan :: R = (Q ++ [.loan]) ++ .loan :: R by simp] at h₁
    obtain ⟨m, hm, hmR⟩ := h₁.split
    obtain rfl := Read.det hm hrF₀
    obtain ⟨c, hc', hcr⟩ := Read.cons_iff.mp hmR
    simp only [Value.childAt, Option.some.injEq] at hc'
    subst hc'
    exact hcr
  -- `R` structural in the source's given-back value
  have hR₀ : v₀.StructAlong R := by
    rcases hv₀ with rfl | ⟨Z, hwv, hrv⟩
    · exact hR
    · exact Write.structAlong_back_sameVis_m637 hrv hwv hvc (fun _ _ _ h => h) hR
  -- pinnability
  have hpin₀ : root.PinnableAlong H (Q ++ .loan :: .loan :: R) := by
    intro P₁ e P₂ y hP hy hbk
    obtain ⟨y', hy', -⟩ := Read.split (π₀ := P₁) (π₁ := e :: P₂) (hP ▸ hrT)
    obtain ⟨y₀, hy₀, hrel⟩ := Write.read_back_sameChildren_m146D hr hw hc hy'
    obtain rfl := Read.det hy hy₀
    rcases hrel with rfl | ⟨-, rfl, rfl⟩ | ⟨e', Z, -, hwo⟩
    · exact hpin P₁ e P₂ y hP hy' hbk
    · simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo] at hbk
    · exact hpin P₁ e P₂ y' hP hy' ((Write.head_cons hwo).1 H |>.mpr hbk)
  exact ⟨a, τ_p₁, τ_c₁, β, τ_f₀, γ, v₀, ℓ, α', τ_p_0', τ_p', w₀,
    Write.visibleAlong_back_sameVis_m146D hr hw hvc hvis, hrK₀, hR₀, hrM₁, hpin₀⟩

/-! ### Round m477A: OSV across ActNUNFOLD (`Env.ActNestedUnfoldStep_m477A`) -/

/-- A structural path crosses no loan edge. -/
theorem Value.StructAlong.loan_not_mem_m477A {v : Value} {P : PathElems} (h : v.StructAlong P) :
    PathElem.loan ∉ P := fun hm => by
  rcases Value.StructAlong.edges_m146D h _ hm with he | ⟨i, he⟩
  · cases he
  · cases he

/-- An activated node written with a new content is no fake mutable loan. -/
theorem Value.actSet_ne_fml_m477A {u c' : Value} {τ_s : BC.Ty} (hs : u.actStored = some τ_s)
    (γ : Option Lifetime) (v : Value) : u.actSet c' ≠ .fakeMutLoan γ v := by
  cases u with
  | activatedResBorrow => simp [Value.actSet]
  | activatedResLoan => simp [Value.actSet]
  | _ => simp [Value.actStored] at hs

/-- A write strictly inside a value producing a fake mutable loan wrote inside a fake mutable
    loan. -/
theorem Write.cons_fml_back_m477A {old nv : Value} {e : PathElem} {S : PathElems}
    {γ : Option Lifetime} {v : Value} (h : Write old (e :: S) nv (.fakeMutLoan γ v)) :
    ∃ v₀, old = .fakeMutLoan γ v₀ := by
  cases h with
  | fakeMutLoan hv _ hout _ =>
      subst hv
      simp only [Value.fakeMutLoan.injEq] at hout
      obtain ⟨rfl, -⟩ := hout
      exact ⟨_, rfl⟩
  | _ => simp_all

/-- An activated node written with a new content that is an activated reserved loan holding a fake
    mutable loan was one already (`u₀`'s content is written strictly below its head, or replaced by
    a node that is no fake loan). -/
theorem Value.actSet_fml_back_m477A {u₀ c₀ c₀' : Value} {τ_s : BC.Ty} {S : PathElems} {nt : Value}
    (hs : u₀.actStored = some τ_s) (hc : u₀.childAt .loan = some c₀) (hwP : Write c₀ S nt c₀')
    (hnt : ∀ γ v, nt ≠ .fakeMutLoan γ v)
    {a : Option Lifetime} {τ_p τ_c : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty}
    {γ : Option Lifetime} {v : Value}
    (he : u₀.actSet c₀' = .activatedResLoan a τ_p τ_c β τ_f (.fakeMutLoan γ v)) :
    ∃ v₀, u₀ = .activatedResLoan a τ_p τ_c β τ_f (.fakeMutLoan γ v₀) := by
  cases u₀ with
  | activatedResLoan a₀ τ_p₀ τ_c₀ β₀ τ_f₀ c₁ =>
      simp only [Value.actSet, Value.activatedResLoan.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      cases S with
      | nil =>
          cases hwP with
          | base _ ho =>
              subst ho
              exact absurd rfl (hnt γ v)
          | _ => simp_all
      | cons e₁ S₁ =>
          obtain ⟨v₀, rfl⟩ := Write.cons_fml_back_m477A hwP
          exact ⟨v₀, rfl⟩
  | activatedResBorrow => simp [Value.actSet] at he
  | _ => simp [Value.actStored] at hs

/-- **A configuration of the target after an ActNUNFOLD is one of the source** (round m477A): a
    configuration passing through the written position would have its activated reserved loan at
    the activated container `u₀` (excluded: `u₀` holds no fake mutable loan), at `u₀`'s content
    position (an activated node is no fake loan), strictly inside `u₀`'s content (not visible), or
    above `u₀` with a structural path through `u₀`'s loan edge (impossible); otherwise it is one of
    the source (`Value.osvCfg_nonext_m146D`). -/
theorem Value.osvCfg_actUnfold_m477A {root out u₀ c₀ c₀' : Value} {Q S : PathElems}
    {τ_s : BC.Ty} {T : String} {n : Nat} {hd : AdtHeader} {τs : List BC.Ty} {vs : List Value}
    {φ : Bool} {H : Lifetime → Prop} {Q' R : PathElems} {α₀ : Lifetime}
    (hrK : Read root Q u₀) (hwK : Write root Q (u₀.actSet c₀') out)
    (hs : u₀.actStored = some τ_s) (hc : u₀.childAt .loan = some c₀)
    (hrc : Read c₀ S (.adt T n false (some hd) τs vs [] none φ))
    (hwP : Write c₀ S (.adt T n true none τs vs [] none false) c₀')
    (hnf : ∀ (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (γ : Option Lifetime) (v : Value), u₀ ≠ .activatedResLoan a τ_p τ_c β τ_f (.fakeMutLoan γ v))
    (h : Value.OsvCfg_m146D H out Q' R α₀) : Value.OsvCfg_m146D H root Q' R α₀ := by
  obtain ⟨hr, hw, -, -, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
  by_cases hT : ∀ U, Q' ++ .loan :: .loan :: R ≠ (Q ++ .loan :: S) ++ U
  · exact Value.osvCfg_nonext_m146D hr hw hT h
  exfalso
  simp only [not_forall, not_not] at hT
  obtain ⟨U, hU⟩ := hT
  obtain ⟨a, τ_p₁, τ_c₁, β, τ_f, γ, v, ℓ, α, τ_p_0, τ_p, w, hvis, hrA, hR, -, -⟩ := h
  have hrU := hwK.readback
  have hvc : ∀ e, (u₀.actSet c₀').visibleChildAt e = none := fun e => by
    cases u₀ with
    | activatedResBorrow => simp [Value.actSet, Value.visibleChildAt]
    | activatedResLoan => simp [Value.actSet, Value.visibleChildAt]
    | _ => simp [Value.actStored] at hs
  have hnt : ∀ γ' v', (Value.adt T n true none τs vs [] none false) ≠ .fakeMutLoan γ' v' :=
    fun _ _ he => by cases he
  rw [List.append_assoc, List.cons_append] at hU
  rcases List.append_eq_append_iff.mp hU with ⟨a', hQa, hra⟩ | ⟨c', hQc, -⟩
  · /- `u₀` at or below the activated reserved loan -/
    subst hQa
    cases a' with
    | nil =>
        simp only [List.append_nil] at hrU
        obtain ⟨v₀, rfl⟩ := Value.actSet_fml_back_m477A hs hc hwP hnt (Read.det hrU hrA)
        exact hnf _ _ _ _ _ _ _ rfl
    | cons e₁ a₂ =>
        simp only [List.cons_append, List.cons.injEq] at hra
        obtain ⟨rfl, hra⟩ := hra
        cases a₂ with
        | nil =>
            have hrF : Read out (Q' ++ [.loan]) (.fakeMutLoan γ v) :=
              hrA.append (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
            exact Value.actSet_ne_fml_m477A hs γ v (Read.det hrU hrF)
        | cons e₂ a₃ =>
            simp only [List.cons_append, List.cons.injEq] at hra
            obtain ⟨rfl, rfl⟩ := hra
            exact Value.StructAlong.loan_not_mem_m477A hR (by simp)
  · /- the activated reserved loan strictly inside `u₀`'s content: not visible -/
    subst hQc
    cases c' with
    | nil =>
        simp only [List.append_nil] at hrA
        obtain ⟨v₀, rfl⟩ := Value.actSet_fml_back_m477A hs hc hwP hnt (Read.det hrU hrA)
        exact hnf _ _ _ _ _ _ _ rfl
    | cons e₁ c'' =>
        obtain ⟨-, hv'⟩ := (Read.visibleAlong_append hrU (e₁ :: c'')).mp hvis
        obtain ⟨d, hd, -⟩ := Value.visibleAlong_cons.mp hv'
        rw [hvc] at hd
        cases hd

/-! ### OSV across an update of one binding -/

/-- `frz` only reads the frozen lifetimes and the anchor pairs, up to membership. -/
theorem Env.frz_congr_m146D {Γ : BC.LftCtx} {Ω Ω' : Env}
    (ha : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) : Env.frz Γ Ω' = Env.frz Γ Ω :=
  Finset.Subset.antisymm (Env.reach_mono_of_anchors subset_rfl fun p h => (ha p).mp h)
    (Env.reach_mono_of_anchors subset_rfl fun p h => (ha p).mpr h)

/-- **OSV across an update of one binding** keeping the hidden lifetimes and the anchor pairs,
    when every configuration of the new root is one of the old root (`hcfg`). -/
theorem Env.OuterStructViews_m146D.update {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {bnd : BC.Binder}
    {root out : Value} (h : Env.OuterStructViews_m146D Γ Ω)
    (hget : Ω.bindings[i]? = some (bnd, root)) (hhid : (Ω.update i out).hidden = Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors)
    (hcfg : ∀ (H : Lifetime → Prop) (Q R : PathElems) (α₀ : Lifetime),
      Value.OsvCfg_m146D H out Q R α₀ → Value.OsvCfg_m146D H root Q R α₀) :
    Env.OuterStructViews_m146D Γ (Ω.update i out) := by
  intro j x root' Q R a τ_p₁ τ_c₁ β τ_f γ v ℓ α₀ α τ_p_0 τ_p w hj hget' hvis hrK hR hrM hpin hh
  rw [Env.frz_congr_m146D hanc]
  rw [hhid] at hh
  rw [Env.curFrame_bindings_length_update] at hj
  have hch : Env.chain (Ω.update i out) α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm (fun z => by rw [hhid]) hanc α₀
  obtain ⟨x', root'', hb', hal⟩ := hpin
  rw [hget'] at hb'
  simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨-, rfl⟩ := hb'
  rw [hch] at hal
  have hbind := Env.bindings_update Ω i out hget
  rw [hbind] at hget'
  by_cases hji : j = i
  · subst hji
    rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hget'
    simp only [Option.some.injEq, Prod.mk.injEq] at hget'
    obtain ⟨rfl, rfl⟩ := hget'
    obtain ⟨a', τ_p₁', τ_c₁', β', τ_f', γ', v', ℓ', α', τ_p_0', τ_p', w', hvis₀, hrK₀, hR₀, hrM₀,
      hal₀⟩ := hcfg _ Q R α₀ ⟨a, τ_p₁, τ_c₁, β, τ_f, γ, v, ℓ, α, τ_p_0, τ_p, w, hvis, hrK, hR, hrM,
        hal⟩
    exact h j x root Q R a' τ_p₁' τ_c₁' β' τ_f' γ' v' ℓ' α₀ α' τ_p_0' τ_p' w' hj hget hvis₀ hrK₀
      hR₀ hrM₀ ⟨x, root, hget, hal₀⟩ hh
  · rw [List.getElem?_set_ne (Ne.symm hji)] at hget'
    exact h j x root' Q R a τ_p₁ τ_c₁ β τ_f γ v ℓ α₀ α τ_p_0 τ_p w hj hget' hvis hrK hR hrM
      ⟨x, root', hget', hal⟩ hh

/-- (round m475B) **OSV across an update of one CURRENT-frame binding** keeping the hidden
    lifetimes and the anchor pairs (OSV reads outer-frame bindings only). -/
theorem Env.OuterStructViews_m146D.updateCur_m475B {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {bnd : BC.Binder} {root out : Value} (h : Env.OuterStructViews_m146D Γ Ω)
    (hget : Ω.bindings[i]? = some (bnd, root)) (hi : i < Ω.curFrame.bindings.length)
    (hhid : (Ω.update i out).hidden = Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.OuterStructViews_m146D Γ (Ω.update i out) := by
  intro j x root' Q R a τ_p₁ τ_c₁ β τ_f γ v ℓ α₀ α τ_p_0 τ_p w hj hget' hvis hrK hR hrM hpin hh
  rw [Env.frz_congr_m146D hanc]
  rw [hhid] at hh
  rw [Env.curFrame_bindings_length_update] at hj
  have hch : Env.chain (Ω.update i out) α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm (fun z => by rw [hhid]) hanc α₀
  obtain ⟨x', root'', hb', hal⟩ := hpin
  rw [hget'] at hb'
  simp only [Option.some.injEq, Prod.mk.injEq] at hb'
  obtain ⟨-, rfl⟩ := hb'
  rw [hch] at hal
  have hji : j ≠ i := fun he => absurd hi (Nat.not_lt.mpr (he ▸ hj))
  rw [Env.bindings_update Ω i out hget, List.getElem?_set_ne (Ne.symm hji)] at hget'
  exact h j x root' Q R a τ_p₁ τ_c₁ β τ_f γ v ℓ α₀ α τ_p_0 τ_p w hj hget' hvis hrK hR hrM
    ⟨x, root', hget', hal⟩ hh

/-- OSV across a blocking write of one binding (`Value.osvCfg_block_m146D`). -/
theorem Env.OuterStructViews_m146D.blockWrite {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {bnd : BC.Binder} {root out old nt b : Value} {W Wb V : PathElems}
    (h : Env.OuterStructViews_m146D Γ Ω) (hget : Ω.bindings[i]? = some (bnd, root))
    (hr : Read root W old) (hw : Write root W nt out) (hWb : W = Wb ++ V) (hb : Read out Wb b)
    (hbv : ∀ e, b.visibleChildAt e = none)
    (hbarl : ∀ a τ_p₁ τ_c₁ β τ_f c, b ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)
    (hhid : (Ω.update i out).hidden = Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.OuterStructViews_m146D Γ (Ω.update i out) :=
  h.update hget hhid hanc fun _ _ _ _ hc => Value.osvCfg_block_m146D hr hw hWb hb hbv hbarl hc

/-- OSV across a blocking write of the new node itself (`Wb` the written position). -/
theorem Env.OuterStructViews_m146D.leafWrite {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {bnd : BC.Binder} {root out old nt : Value} {W : PathElems}
    (h : Env.OuterStructViews_m146D Γ Ω) (hget : Ω.bindings[i]? = some (bnd, root))
    (hr : Read root W old) (hw : Write root W nt out) (hbv : ∀ e, nt.visibleChildAt e = none)
    (hbarl : ∀ a τ_p₁ τ_c₁ β τ_f c, nt ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c)
    (hhid : (Ω.update i out).hidden = Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.OuterStructViews_m146D Γ (Ω.update i out) :=
  h.blockWrite (V := []) hget hr hw (List.append_nil W).symm hw.readback hbv hbarl hhid hanc

/-- OSV across a write inside a folded value (`Wb` the folded value's position: a folded value
    has no visible child). -/
theorem Env.OuterStructViews_m146D.foldWrite {Γ : BC.LftCtx} {Ω : Env} {i : Nat}
    {bnd : BC.Binder} {root out : Value} {Q : PathElems} {T : String} {n : Nat}
    {hd hd' : Option AdtHeader} {τs τs' : List BC.Ty} {vs vs' : List Value}
    {ηs ηs' : List Lifetime} {ζ ζ' : Option Lifetime} {φ φ' : Bool}
    (h : Env.OuterStructViews_m146D Γ Ω) (hget : Ω.bindings[i]? = some (bnd, root))
    (hrK : Read root Q (.adt T n false hd τs vs ηs ζ φ))
    (hwK : Write root Q (.adt T n false hd' τs' vs' ηs' ζ' φ') out)
    (hhid : (Ω.update i out).hidden = Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.OuterStructViews_m146D Γ (Ω.update i out) :=
  h.leafWrite hget hrK hwK
    (fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
    (fun _ _ _ _ _ _ he => by cases he) hhid hanc

/-! ### The steps of the End exit pass -/

/-- **OSV across a step of the live cascade**: LOWER, NORM at depth, ActLOWER and P-DEMOTE write
    inside a folded value; ActNORM rewrites a mutable borrow's view. -/
theorem Env.ExitCascadeStep.osv_m146D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hs : Env.ExitCascadeStep D Δ Γ Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (h : Env.OuterStructViews_m146D Γ Ω) :
    Env.OuterStructViews_m146D Γ Ω' := by
  have hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  obtain ⟨i, hL | hN | hAN | hAL | hDm | hNR | hAD | hAH | hSA | hNU | hAM | hAU | hAR | hAB⟩ := hs
  rotate_right 1
  · rcases hAB with hAB | hAB
    rotate_right 1
    · /- round m552A: ActLOWER-BA (a current-frame write) -/
      obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, β, τ_p, τ_f, τ'_p, τ'_f, c₁, hget, -, -, -, -, -,
        -, -, -, -, -, hi, -, rfl⟩ := hAB.pos
      exact h.updateCur_m475B hget hi hhid hA
    /- round m512A: ActLOWER-B (a write inside a folded value) -/
    obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, β, τ_p, τ_f, τ'_p, τ'_f,
        c, f', hget, -, -, hrK, hwK, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hAB
    exact h.foldWrite hget hrK hwK hhid hA
  rotate_right 1
  · /- round m483A: ActNRAISE writes a folded value (no visible child) -/
    obtain ⟨x, root, out, Q, S, u, c, c', τ_s, T, n, αs, αs', θ, τs, τs', vs, ηs, φ, hget, -, -,
      -, -, -, -, -, hrAll, hwAll, -, -, -, rfl⟩ := hAR.pos
    exact h.leafWrite hget hrAll hwAll (fun e => by simp [Value.visibleChildAt])
      (fun _ _ _ _ _ _ he => by cases he) hhid hA
  rotate_right 2
  · obtain ⟨x, root, out, Q, u, c, τ_s, ℓ, ρ, hget, hi, -, -, -, -, -, -, -, -, -, -, -,
      rfl⟩ := hAM.pos_m475B
    exact h.updateCur_m475B hget hi hhid hA
  rotate_right 1
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, h₁, τs₁, vs₁, φ₁,
      T_d₁, f', hget, -, hrK, hwK, -, -, hrc, hwP, -, -, -, -, -, -, rfl⟩ := hNU
    exact h.foldWrite hget hrK hwK hhid hA
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, S, T, n, hd, τs, vs, φ, T_d, hget, -, hrK, hwK, hs,
      hc, -, -, hrc, hwP, -, -, -, hnf, -, -, rfl⟩ := hAU
    exact h.update hget hhid hA fun _ _ _ _ hcf =>
      Value.osvCfg_actUnfold_m477A hrK hwK hs hc hrc hwP (Value.notArlFml_of_noFml_m477A hc hnf) hcf
  rotate_right 3
  · obtain ⟨x, root, out, Q, P, u, c, c', τ_s, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs, hget, -,
      -, -, -, -, -, -, hrAll, hwAll, -, -, rfl⟩ := hAD.pos_m339A
    exact h.leafWrite hget hrAll hwAll
      (fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
      (fun _ _ _ _ _ _ he => by cases he) hhid hA
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, ℓ, γ, w, hget, -, -, -, -, -, -, -, hrAll,
      hwAll, -, rfl⟩ := hAH.pos
    exact h.update hget hhid hA fun _ _ _ _ hcf => Value.osvCfg_shrHide_m356B hrAll hwAll hcf
  · obtain ⟨x, root, out, Q, S, u, c, c', τ_s, a, τ_p, τ_c, β, τ_f, τ'_f, c₁, hget, -, -, -, -, -,
      -, -, hrAll, hwAll, -, -, -, rfl⟩ := hSA.pos
    exact h.update hget hhid hA fun _ _ _ _ hcf => Value.osvCfg_arlFuture_m424A hrAll hwAll hcf
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁,
      τs₁, vs₁, ηs₁, φ₁, T_d₁, hlen₁, f', hget, -, hrK, hwK, -, -, -, -, -, -, -, -, -, -,
      rfl⟩ := hL
    exact h.foldWrite hget hrK hwK hhid hA
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, α, τ_p_0, τ_p, w,
      f', act, hget, -, hrK, hwK, -, -, -, -, -, -, -, -, rfl⟩ := hN.toF
    exact h.foldWrite hget hrK hwK hhid hA
  · obtain ⟨x, root, out, Q, u, c, c', τ_s, P, ℓ, α₀, α, τ_p_0, τ_p, w, hget, -, hrK, hwK, hs,
      hc, -, -, hrc, hwP, -, -, -, -, rfl⟩ := hAN
    obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact h.update hget hhid hA fun _ _ _ _ hcf => Value.osvCfg_mbView_m146D hr hw hcf
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, a, τ_p, τ_c, β, τ_f, τ'_f,
      c, f', hget, -, hrK, hwK, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hAL
    exact h.foldWrite hget hrK hwK hhid hA
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, ℓ, α₀, β₀, α, β, τ_p, v_c,
      vis, τ_f, τs_f, f', hget, -, hrK, hwK, -, -, -, -, -, -, -, -, -, rfl⟩ := hDm.toF
    exact h.foldWrite hget hrK hwK hhid hA
  · obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, T₁, n₁, αs₁, αs'₁, θ₁, τs₁,
      τs'₁, vs₁, ηs₁, φ₁, f', hget, -, hrK, hwK, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hNR
    exact h.foldWrite hget hrK hwK hhid hA

/-- **OSV along the live cascade** (with the FKS-free part of `sim_inv` and the pin premises its
    steps' facts read, `Env.ExitCascadeStep.facts`). -/
theorem Env.exitCascade_osv_m146D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω₁ : Env}
    (hch : Relation.ReflTransGen (Env.ExitCascadeStep D Δ Γ) Ω Ω₁)
    (hinv : Env.SimInvariantCore D Δ Γ Ω) (hpre : Env.EndPinPremises D Δ Γ Ω)
    (h : Env.OuterStructViews_m146D Γ Ω) : Env.OuterStructViews_m146D Γ Ω₁ := by
  have key : Env.OuterStructViews_m146D Γ Ω₁ ∧ Env.SimInvariantCore D Δ Γ Ω₁ ∧
      Env.EndPinPremises D Δ Γ Ω₁ := by
    induction hch with
    | refl => exact ⟨h, hinv, hpre⟩
    | tail _ hs ih =>
        obtain ⟨hosv, hcore, hpre'⟩ := ih
        obtain ⟨-, hcore', hpre'', -, -, hhid, hanc, -⟩ := Env.ExitCascadeStep.facts hcore hpre' hs
        exact ⟨hs.osv_m146D hhid hanc hosv, hcore', hpre''⟩
  exact key.1

/-- **OSV is pin-stable** (Reorg-PinDeadMutableBorrow writes a PMB, which has no visible child). -/
theorem Env.OuterStructViews_m146D.pinStable (Γ : BC.LftCtx) :
    Env.PinStable Γ (Env.OuterStructViews_m146D Γ) := by
  intro Ω Ω' π x root ℓ α₀ τ_p_0 τ_p v_c _ hget hm _ hw h
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := .base hl hm
  have hhid : Ω'.hidden = Ω.hidden := EnvWrite.hidden_eq hw hr (by simp only [Value.hidden])
  have hAn : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors :=
    hw.anchors_iff_of_folds hr (by simp [Value.folds])
  obtain ⟨hl', hwr, hΩ⟩ := hw
  rename_i root₀ out
  obtain rfl : root₀ = root := Option.some.inj (hl'.symm.trans hl)
  subst hΩ
  exact h.leafWrite hget hm hwr
    (fun e => by
      cases e with
      | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
    (fun _ _ _ _ _ _ he => by cases he) hhid hAn

/-- **OSV across the terminal WRAP**: the wrapped node becomes a `⊥` (below an activated node), or
    the write is inside a folded value (fold-field WRAP). -/
theorem Env.ExitWrapStep.osv_m146D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.ExitWrapStep D Δ Γ Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (h : Env.OuterStructViews_m146D Γ Ω) :
    Env.OuterStructViews_m146D Γ Ω' := by
  have hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  rcases hs with hAct | hF | hC
  · obtain ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, τ_b, hget, -, hrK, hwK, hs, hc, -, -, hrc,
      hwP, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hAct
    obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact h.leafWrite hget hr hw
      (fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
      (fun _ _ _ _ _ _ he => by cases he) hhid hA
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, A, f', hget, -,
      hrK, hwK, -, -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩ := hF
    exact h.foldWrite hget hrK hwK hhid hA
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, c, τ_b, f', hget, -, -,
      hrK, hwK, -, -, -, -, -, rfl⟩ := hC
    exact h.foldWrite hget hrK hwK hhid hA

/-- **OSV across WRAP-V**: the inserted VML has no visible child. -/
theorem Env.ExitWrapVStep.osv_m146D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (hs : Env.ExitWrapVStep D Δ Γ Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (h : Env.OuterStructViews_m146D Γ Ω) :
    Env.OuterStructViews_m146D Γ Ω' := by
  have hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  rcases hs with ⟨i, x, root, out, Q, u, c, c', τ_s, P, n, ρ, τ_N, hget, -, hrK, hwK, hs, hc, -, -,
    hrc, hwP, -, -, -, -, -, -, -, -, -, -, rfl⟩ | hs
  · obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrc hwP
    exact h.leafWrite hget hr hw
      (fun e => by
        cases e with
        | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl)
      (fun _ _ _ _ _ _ he => by cases he) hhid hA
  · /- round m350B: the fold-field arm writes inside a folded value -/
    obtain ⟨i, x, root, out, Q, T, n, hd, τs, vs, ηs, ζ, φ, k, f, P, N, f', ρ, τ_N, hget, -, hrK,
      hwK, -, -, -, -, -, -, -, -, -, rfl⟩ := hs.write
    exact h.foldWrite hget hrK hwK hhid hA

/-- **OSV across WRAP-DR**: the new dead borrow (DMB / DSB) has no visible child; the field form
    writes inside a folded value. -/
theorem Env.ExitWrapDRStep.osv_m146D {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω Ω' : Env} (hs : Env.ExitWrapDRStep D Δ Γ Ω Ω') (hhid : Ω'.hidden = Ω.hidden)
    (hanc : Ω'.anchors = Ω.anchors) (h : Env.OuterStructViews_m146D Γ Ω) :
    Env.OuterStructViews_m146D Γ Ω' := by
  have hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors := fun p => by rw [hanc]
  have hdv : ∀ {d M : Value}, d.DeadWrapOf M → ∀ e, d.visibleChildAt e = none := by
    intro d M hdw e
    rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · cases e with
      | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl
    · cases e with
      | var | deref | loan | cycle | bot | field _ | ifThenElse => rfl
  have hda : ∀ {d M : Value}, d.DeadWrapOf M →
      ∀ a τ_p₁ τ_c₁ β τ_f c, d ≠ .activatedResLoan a τ_p₁ τ_c₁ β τ_f c := by
    intro d M hdw a τ_p₁ τ_c₁ β τ_f c he
    rcases hdw with ⟨_, _, _, rfl⟩ | ⟨_, _, rfl⟩
    · cases he
    · cases he
  rcases hs with ⟨i, x, root, out, Q, u, c, c', τ_s, P, M, d, hget, -, hrK, hwK, hs, hc, -, -,
      hrM, hdw, hwP, -, -, -, -, -, -, -, -, rfl⟩ |
    ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, f', M, d, hget, -, hrK, hwK, -,
      -, -, -, -, -, -, -, -, -, -, -, -, rfl⟩
  · obtain ⟨hr, hw, -⟩ := Env.ActNormStep.readWrite hrK hwK hs hc hrM hwP
    exact h.leafWrite hget hr hw (hdv hdw) (hda hdw) hhid hA
  · exact h.foldWrite hget hrK hwK hhid hA

end BorrowCheck.LLBCA

end
