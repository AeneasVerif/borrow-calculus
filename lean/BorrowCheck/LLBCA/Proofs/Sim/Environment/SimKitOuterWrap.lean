module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SimKitOuter
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitHiddenWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HiddenTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.Stage7Env

@[expose] public section

namespace BorrowCheck.LLBCA

/-! # `outer_prot_forms` across a hidden shared-loan wrap (Rv-SharedBorrow-*)

`reports/bc3-w2-r20.md`. A hidden wrap `SL(false, ℓ, α, v_a)` written over `v_a` keeps every dead
plain mutable borrow of the binding (`Write.hiddenWrap_mb_back`): the target's borrows read back,
with a content of the same BC view, and visibility and folded hiding are kept
(`Value.OuterBack.hiddenWrap`). Proof-only. -/

/-- **A hidden wrap reads back** (`Value.OuterBack`). -/
theorem Value.OuterBack.hiddenWrap {root root' v_a : Value} {Q : PathElems} {ℓ : LoanId}
    {α : Option Lifetime} (hW : Write root Q (hwrap ℓ α v_a) root') (hr : Read root Q v_a) :
    root.OuterBack root' := by
  intro P ℓ' α₀ τ_p_0 τ_p w' h
  rcases Write.hiddenWrap_mb_back ℓ α hW hr h with ⟨w, hS, hrd, hwt⟩ | ⟨T, rfl, hrd⟩
  · exact ⟨P, w, hrd, hwt, (Write.visibleAlong_nonext hW hS).mpr,
      fun ch hi => Value.InsideFoldedHidingIn.hiddenWrap_nonext ℓ α hW hr hS hi⟩
  · refine ⟨Q ++ T, w', hrd, rfl, fun hv => ?_,
      fun ch hi => Value.InsideFoldedHidingIn.hiddenWrap_ext ℓ α hW hr hi⟩
    obtain ⟨hvQ, hvT⟩ := (Read.visibleAlong_append hr T).mp hv
    refine (Read.visibleAlong_append hW.readback (.loan :: T)).mpr ⟨?_, ?_⟩
    · refine (Write.visibleAlong_iff hW Q fun e S hS => ?_).mpr hvQ
      have := congrArg List.length hS
      simp at this
    · exact (hwrap_visibleAlong ℓ α).mpr hvT

/-- **`outer_prot_forms` across a hidden wrap followed by the push of an anonymous value**
    (Rv-SharedBorrow-Borrow / -Loan): the wrapped binding reads back (`Value.OuterBack.hiddenWrap`),
    the others are unchanged, one position is pushed in the current frame. -/
theorem Env.OuterProtForms.hiddenWrapPush {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω₀ : Env} {π : Path} {root v_a out u : Value} {ℓ : LoanId} {α : Option Lifetime}
    (h : Env.OuterProtForms D Δ Γ Ω₀) (hlook : Ω₀.lookup π.pos = some root)
    (hr : Read root π.projs v_a) (hw : Write root π.projs (hwrap ℓ α v_a) out)
    (hH : ∀ a, a ∈ (Env.consAnon u (Ω₀.update π.pos out)).hidden ↔ a ∈ Ω₀.hidden)
    (hA : ∀ p, p ∈ (Env.consAnon u (Ω₀.update π.pos out)).anchors ↔ p ∈ Ω₀.anchors) :
    Env.OuterProtForms D Δ Γ (Env.consAnon u (Ω₀.update π.pos out)) := by
  obtain ⟨⟨b₀, r₀⟩, hb₀, hroot⟩ := Option.map_eq_some_iff.mp hlook
  change r₀ = root at hroot
  subst hroot
  refine h.of_back 1 (by simp [Env.curFrame_bindings_length_update]) hH hA
    fun j _ b v' hb' => ?_
  simp only [Env.bindings_consAnon, List.getElem?_cons_succ] at hb'
  rw [Env.bindings_update Ω₀ π.pos out hb₀] at hb'
  by_cases hj : j = π.pos
  · subst hj
    simp only [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hb₀).1,
      Option.some.injEq, Prod.mk.injEq] at hb'
    obtain ⟨rfl, rfl⟩ := hb'
    exact ⟨r₀, hb₀, Value.OuterBack.hiddenWrap hw hr⟩
  · rw [List.getElem?_set_ne (Ne.symm hj)] at hb'
    exact ⟨v', hb', Value.OuterBack.refl v'⟩

/-- A node rewrite keeping the children, whose old node is no fold, keeps every fold hiding a
    chain. -/
theorem Write.insideFoldedHidingIn_fwd_node {root root' old nt : Value} {Q : PathElems}
    (hW : Write root Q nt root') (hr : Read root Q old)
    (hch : ∀ e, nt.childAt e = old.childAt e)
    (hold : ∀ T n αs τs υs ηs ζ φ, old ≠ .adt T n false αs τs υs ηs ζ φ)
    {α₀ : Lifetime} {P : PathElems} :
    ∀ ch, root.InsideFoldedHidingIn α₀ ch P → root'.InsideFoldedHidingIn α₀ ch P := by
  rintro ch ⟨Q_f, e, S', T, n, αs, τs, υs, ηs, ζ, φ, rfl, hrf, hη⟩
  by_cases hQf : ∀ U, Q_f ≠ Q ++ U
  · obtain ⟨r', hr', hrel⟩ := hW.read_fwd_nonext hr hQf hrf
    rcases hrel with rfl | ⟨T', hQ, hw, -⟩
    · exact ⟨Q_f, e, S', T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr', hη⟩
    · cases T' with
      | nil => exact absurd (by simpa using hQ.symm) (hQf [])
      | cons e₀ S₀ =>
          obtain ⟨vs', rfl⟩ := Write.adt_fwd hw (by simp)
          exact ⟨Q_f, e, S', T, n, αs, τs, vs', ηs, ζ, φ, rfl, hr', hη⟩
  · push Not at hQf
    obtain ⟨U, rfl⟩ := hQf
    obtain ⟨m, hm, hmU⟩ := Read.split hrf
    obtain rfl := Read.det hm hr
    cases U with
    | nil =>
        cases Read.det hmU (.base rfl rfl)
        exact absurd rfl (hold _ _ _ _ _ _ _ _)
    | cons e₁ U =>
        obtain ⟨c, hc, hcU⟩ := Read.cons_iff.mp hmU
        refine ⟨Q ++ e₁ :: U, e, S', T, n, αs, τs, υs, ηs, ζ, φ, rfl,
          hW.readback.append (Read.cons_iff.mpr ⟨c, (hch e₁).trans hc, hcU⟩), hη⟩

/-- **A node rewrite keeping the children and the BC view reads back** (`Value.OuterBackD`): the new
    node is no dead plain mutable borrow and the old one no folded ADT value. Instance: PIN
    (`MB(ℓ, α₀, ∅, …, v_c) ↦ PMB(ℓ, α₀, ∅, …, v_c.toBC, v_c)`). -/
theorem Value.OuterBackD.ofNode {root root' old nt : Value} {Q : PathElems}
    (hW : Write root Q nt root') (hr : Read root Q old)
    (hch : ∀ e, nt.childAt e = old.childAt e) (hbc : nt.toBC = old.toBC)
    (hnt : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hold : ∀ T n αs τs υs ηs ζ φ, old ≠ .adt T n false αs τs υs ηs ζ φ) :
    root.OuterBackD root' := by
  intro P ℓ α₀ τ_p_0 τ_p w' h
  have hfwd := fun ch => Write.insideFoldedHidingIn_fwd_node (α₀ := α₀) (P := P) hW hr hch hold ch
  by_cases hS : ∀ T, P ≠ Q ++ T
  · obtain ⟨r, hrd, hrel⟩ := hW.read_back_nonext hr hS h
    have hrel' : Value.WrapRel nt old r _ :=
      hrel.imp id fun ⟨T, _, hw, hrT⟩ => ⟨T, hw, hrT⟩
    obtain ⟨w, rfl, hw⟩ := hrel'.mutBorrow_back hnt rfl
    exact ⟨P, w, hrd, hw.toBC_eq hbc, hfwd⟩
  · push Not at hS
    obtain ⟨T, rfl⟩ := hS
    obtain ⟨m, hm, hmT⟩ := Read.split h
    obtain rfl := Read.det hm hW.readback
    cases T with
    | nil =>
        cases Read.det hmT (.base rfl rfl)
        exact absurd rfl (hnt _ _ _ _ _ _)
    | cons e T =>
        obtain ⟨c, hc, hcT⟩ := Read.cons_iff.mp hmT
        exact ⟨Q ++ e :: T, w', hr.append (Read.cons_iff.mpr ⟨c, (hch e).symm.trans hc, hcT⟩),
          rfl, hfwd⟩

/-- **`outer_prot_forms` across a node rewrite keeping the children and the BC view** (PIN), from
    the source's `dead_forms_outer`. -/
theorem Env.OuterProtForms.ofNode {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    {π : Path} {old nt : Value} (h : Env.DeadFormsOuter D Δ Γ Ω) (hw : EnvWrite Ω π nt Ω')
    (hr : EnvRead Ω π old) (hch : ∀ e, nt.childAt e = old.childAt e) (hbc : nt.toBC = old.toBC)
    (hnt : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (hold : ∀ T n αs τs υs ηs ζ φ, old ≠ .adt T n false αs τs υs ηs ζ φ)
    (hhid : nt.hidden = old.hidden) (hanc : nt.anchorList = old.anchorList) :
    Env.OuterProtForms D Δ Γ Ω' := by
  have hH := hw.hidden_eq hr hhid
  have hA := hw.anchors_mem_iff hr hanc
  cases hw with
  | @base root root' hl hwv hΩ =>
      subst hΩ
      obtain ⟨⟨b₀, r₀⟩, hb₀, hroot⟩ := Option.map_eq_some_iff.mp hl
      change r₀ = root at hroot
      subst hroot
      have hro : Read r₀ π.projs old := by
        obtain ⟨b', v', hb', hrd⟩ := EnvRead.iff_bindings.mp hr
        rw [hb₀] at hb'
        cases hb'
        exact hrd
      refine Env.OuterProtForms.of_backD h 0 (by simp [Env.curFrame_bindings_length_update])
        (fun a => by rw [hH]) hA fun j _ b v' hb' => ?_
      simp only [Nat.add_zero] at hb'
      rw [Env.bindings_update _ π.pos root' hb₀] at hb'
      by_cases hj : j = π.pos
      · subst hj
        simp only [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hb₀).1,
          Option.some.injEq, Prod.mk.injEq] at hb'
        obtain ⟨rfl, rfl⟩ := hb'
        exact ⟨r₀, hb₀, Value.OuterBackD.ofNode hwv hro hch hbc hnt hold⟩
      · rw [List.getElem?_set_ne (Ne.symm hj)] at hb'
        exact ⟨v', hb', Value.OuterBackD.refl v'⟩

/-- Proof-only: every dead mutable borrow of `v'` (not visible when the binder `b` is named) has
    its give-back form in `K`, or reads back to one of `v` whose form gives it, with the visibility
    and the folds hiding a chain kept. -/
def Value.OuterBackF (D : BC.DeclCtx) (Δ : TyVarCtx) (K : BC.LftCtx) (b : BC.Binder) (v v' : Value) :
    Prop :=
  ∀ (P : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Value) (w' : Value),
    Read v' P (.mutBorrow ℓ α₀ none τ_p_0 τ_p w') → (∀ x, b = .named x → ¬ v'.VisibleAlong P) →
    HasType D Δ K ∅ w' τ_p ∨
      ∃ (P₀ : PathElems) (w : Value), Read v P₀ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧
        (∀ x, b = .named x → v.VisibleAlong P₀ → v'.VisibleAlong P) ∧
        (∀ ch, v.InsideFoldedHidingIn α₀ ch P₀ → v'.InsideFoldedHidingIn α₀ ch P) ∧
        (HasType D Δ K ∅ w τ_p → HasType D Δ K ∅ w' τ_p)

/-- **`outer_prot_forms` across a one-binding update** keeping the hidden lifetimes and the anchor
    pairs, whose new value reads back (`Value.OuterBackF`). -/
theorem Env.OuterProtForms.update_of_backFH {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {b : BC.Binder} {v v' : Value} (h : Env.OuterProtForms D Δ Γ Ω)
    (hget : Ω.bindings[i]? = some (b, v)) (hH' : (Ω.update i v').hidden = Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors)
    (hb : Value.OuterBackF D Δ (Env.hctx Γ Ω) b v v') :
    Env.OuterProtForms D Δ Γ (Ω.update i v') := by
  have hH : ∀ a, a ∈ (Ω.update i v').hidden ↔ a ∈ Ω.hidden := fun a => by rw [hH']
  have hK : Env.hctx Γ (Ω.update i v') = Env.hctx Γ Ω := Env.hctx_congr hH hA
  have hP : Env.prot Γ (Ω.update i v') = Env.prot Γ Ω := Env.prot_congr_perm rfl hA
  have hF : Env.frz Γ (Ω.update i v') = Env.frz Γ Ω := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
  have hC : Env.chain (Ω.update i v') = Env.chain Ω :=
    funext fun a => Env.chain_congr_perm hH hA a
  have hbind := Env.bindings_update Ω i v' hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i v'
  rintro ⟨k, Q⟩ ℓ α₀ τ_p_0 τ_p w' hr hfold ho hvis hh hp hnf
  have hok : Ω.OutsideCurFrame ⟨k, Q⟩ := by
    unfold Env.OutsideCurFrame at ho ⊢
    rwa [hcur] at ho
  obtain ⟨b', u', hb', hrd'⟩ := EnvRead.iff_bindings.mp hr
  rw [hK]
  rw [hP] at hp
  rw [hF] at hnf
  have hh₀ : α₀ ∈ Ω.hidden.toFinset := by rwa [hH'] at hh
  by_cases hki : k = i
  · subst hki
    rw [hbind, List.getElem?_set_self hlt] at hb'
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb')
    have hnv : ∀ x, b = .named x → ¬ v'.VisibleAlong Q := by
      rintro x rfl hv
      exact hvis ⟨x, v', by rw [hbind, List.getElem?_set_self hlt], hv⟩
    rcases hb Q ℓ α₀ τ_p_0 τ_p w' hrd' hnv with hform | ⟨P₀, w, hrd, hvb, hib, htr⟩
    · exact hform
    · refine htr (h ⟨k, P₀⟩ ℓ α₀ τ_p_0 τ_p w (EnvRead.iff_bindings.mpr ⟨b, v, hget, hrd⟩)
        (fun hi => ?_) hok (fun ⟨x, u, hu, hvu⟩ => ?_) hh₀ hp hnf)
      · obtain ⟨b₀, v₀, hb₀, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
        rw [hget] at hb₀
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₀)
        refine hfold (Env.insideFoldedHidingChain_iff_value.mpr
          ⟨b, v', by rw [hbind, List.getElem?_set_self hlt], ?_⟩)
        rw [hC]
        exact hib _ hin
      · rw [hget] at hu
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hu)
        exact hnv x rfl (hvb x rfl hvu)
  · have hne : (Ω.update i v').bindings[k]? = Ω.bindings[k]? := by
      rw [hbind, List.getElem?_set_ne (Ne.symm hki)]
    rw [hne] at hb'
    exact h ⟨k, Q⟩ ℓ α₀ τ_p_0 τ_p w' (EnvRead.iff_bindings.mpr ⟨b', u', hb', hrd'⟩)
      (fun hi => hfold (by
        obtain ⟨b₀, v₀, hb₀, hin⟩ := Env.insideFoldedHidingChain_iff_value.mp hi
        refine Env.insideFoldedHidingChain_iff_value.mpr ⟨b₀, v₀, ?_, ?_⟩
        · exact (show (Ω.update i v').bindings[(⟨k, Q⟩ : Path).pos]? = _ from hne).trans hb₀
        · rw [hC]
          exact hin))
      hok (fun ⟨x, u, hu, hvu⟩ => hvis ⟨x, u, hne.trans hu, hvu⟩) hh₀ hp hnf

/-- `Env.OuterProtForms.update_of_backFH` with the hidden lifetimes of the new value kept. -/
theorem Env.OuterProtForms.update_of_backF {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Ω : Env} {i : Nat} {b : BC.Binder} {v v' : Value} (h : Env.OuterProtForms D Δ Γ Ω)
    (hget : Ω.bindings[i]? = some (b, v)) (hhid : v'.hidden = v.hidden)
    (hA : ∀ p, p ∈ (Ω.update i v').anchors ↔ p ∈ Ω.anchors)
    (hb : Value.OuterBackF D Δ (Env.hctx Γ Ω) b v v') :
    Env.OuterProtForms D Δ Γ (Ω.update i v') :=
  h.update_of_backFH hget (Env.hidden_update_eq hget hhid) hA hb

/-- A write at a path whose old value is a leaf other than a fold keeps every fold hiding a
    chain. -/
theorem Write.insideFoldedHidingIn_fwd_leaf {v v' nt old : Value} {Pi : PathElems}
    (hw : Write v Pi nt v') (hr : Read v Pi old) (hleaf : ∀ e, old.childAt e = none)
    (hnf : ∀ T n hdr τs vs ηs ζ φ, old ≠ .adt T n false hdr τs vs ηs ζ φ)
    {α₀ : Lifetime} {ch : Finset Lifetime} {Q : PathElems}
    (h : v.InsideFoldedHidingIn α₀ ch Q) : v'.InsideFoldedHidingIn α₀ ch Q := by
  obtain ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hQ, hrf, hη⟩ := h
  have hS : ∀ U, Q_f ≠ Pi ++ U := by
    rintro U rfl
    cases U with
    | nil =>
        rw [List.append_nil] at hrf
        obtain rfl := Read.det hrf hr
        exact hnf _ _ _ _ _ _ _ _ rfl
    | cons e' U =>
        obtain ⟨m, hm, hmU⟩ := Read.split hrf
        obtain rfl := Read.det hm hr
        obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hmU
        rw [hleaf e'] at hc
        cases hc
  obtain ⟨r', hr', hcase⟩ := Write.read_fwd_nonext hw hr hS hrf
  rcases hcase with rfl | ⟨U, hPi, hwU, -⟩
  · exact ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hQ, hr', hη⟩
  · cases U with
    | nil => exact absurd (by simp [hPi]) (hS [])
    | cons e' U =>
        obtain ⟨vs', rfl⟩ := Write.adt_fwd hwU (List.cons_ne_nil e' U)
        exact ⟨Q_f, e, S, T, n, αs, τs, vs', ηs, ζ, φ, hQ, hr', hη⟩

end BorrowCheck.LLBCA

end
