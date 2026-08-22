/-
  BorrowCheck.BC.Proofs.Transitivity.Step.Adt — the ADT header.

  The hard case.  An ADT chain descends into a *header* chain per type argument
  and a *field* chain per field; this module is the header half, together with
  **block birth** — the step the whole termination measure exists to pay for.
-/
import BorrowCheck.BC.Proofs.Transitivity.Step.Forget
import BorrowCheck.BC.Proofs.Transitivity.GenNodesBase

namespace BorrowCheck.BC

/-! ## The ADT header chain

Every one of the four ADT rules carries an `adt ≤ adt` derivation — `Subtype-Adt`
*is* one, and the three unfolding rules have one as a premise — so a chain of ADT
elements yields a *header chain*, and from it one chain per type argument.  This
is `_header` in `reports/genchain_model.py`.

Shape discovery has to say more here than for boxes: an element's endpoint may be
folded or unfolded, and what the header chain needs is that consecutive elements
agree on the ADT *arguments* of the value between them.  `Value.HasAdtArgs` is
that statement, and `args_eq` is what identifies the two views of a middle
value. -/

/-- The value is an application of `T` — folded or not — with these arguments. -/
def Value.HasAdtArgs (v : Value) (T : String) (αs : List (Option Lifetime))
    (τs : List Value) : Prop :=
  v = .adt T αs τs ∨ ∃ n υs, v = .cons T n αs τs υs

/-- **A value determines its ADT arguments.**  What lets two adjacent elements'
    views of the value between them be identified. -/
theorem Value.HasAdtArgs.args_eq {v : Value} {T T' : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (h : v.HasAdtArgs T αs τs) (h' : v.HasAdtArgs T' αs' τs') :
    T = T' ∧ αs = αs' ∧ τs = τs' := by
  rcases h with h | ⟨n, υs, h⟩
  · rcases h' with h' | ⟨n', υs', h'⟩
    · rw [h] at h'
      injection h' with h₁ h₂ h₃
      exact ⟨h₁, h₂, h₃⟩
    · rw [h] at h'
      simp at h'
  · rcases h' with h' | ⟨n', υs', h'⟩
    · rw [h] at h'
      simp at h'
    · rw [h] at h'
      injection h' with h₁ _ h₃ h₄ _
      exact ⟨h₁, h₃, h₄⟩

/-- The result of ADT header discovery on a `SubtypeT` node: the declaration and
    the two argument lists, the evidence that the endpoints really are
    applications of it, and the `adt ≤ adt` derivation, bounded by `n` and `s`.

    A structure rather than a nest of `PSigma`s: the header carries nine
    components, and `w.2.2.2.2.2.2.2.1` is not maintainable. -/
structure AdtHeaderT (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (a b : Value)
    (n s : Nat) (rs : List (Root D Δ)) : Type where
  T : String
  αs : List (Option Lifetime)
  τs : List Value
  αs' : List (Option Lifetime)
  τs' : List Value
  ha : a.HasAdtArgs T αs τs
  hb : b.HasAdtArgs T αs' τs'
  hdr : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs')
  hnpromo : hdr.npromo ≤ n
  hsize : hdr.size ≤ s
  hroots : Roots.Covers rs (Root.sub hdr)

/-- The same, at a variance. -/
structure AdtHeaderV (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (a b : Value) (n s : Nat) (rs : List (Root D Δ)) : Type where
  T : String
  αs : List (Option Lifetime)
  τs : List Value
  αs' : List (Option Lifetime)
  τs' : List Value
  ha : a.HasAdtArgs T αs τs
  hb : b.HasAdtArgs T αs' τs'
  hdr : SubtypeVT D Δ Γ p (.adt T αs τs) (.adt T αs' τs')
  hnpromo : hdr.npromo ≤ n
  hsize : hdr.size ≤ s
  hroots : ∀ r ∈ Root.ofV hdr, Roots.Covers rs r

/-- Moving a derivation's endpoints along equations, keeping its measure and its
    root — `Root.sub` forgets the endpoints, so the root is literally
    unchanged. -/
def SubtypeT.castBoth {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {x x' y y' : Value} (hx : x = x') (hy : y = y') (h : SubtypeT D Δ Γ x y) :
    { h' : SubtypeT D Δ Γ x' y' //
      h'.npromo = h.npromo ∧ h'.size = h.size ∧ Root.sub h' = Root.sub h } := by
  subst hx; subst hy; exact ⟨h, rfl, rfl, rfl⟩

/-- **The `adt ≤ adt` derivation an ADT element carries.**  `Subtype-Adt` is one;
    `Subtype-Cons`, `Subtype-Cons-Adt` and `Subtype-Adt-Struct` each have one as
    their first premise.  `Subtype-Refl` answers `none`: it is dropped by
    `GenChain.dropReflCons` before any descent. -/
def SubtypeT.adtHeader? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value}
    (h : SubtypeT D Δ Γ a b) :
    Option (AdtHeaderT D Δ Γ a b h.npromo h.size [Root.sub h]) :=
  match h with
  | .adt hv hv' hlenα hα hlenτ hτ =>
      some ⟨_, _, _, _, _, Or.inl hv, Or.inl hv',
        (SubtypeT.castBoth hv hv' (.adt hv hv' hlenα hα hlenτ hτ)).1,
        Nat.le_of_eq
          (SubtypeT.castBoth hv hv' (.adt hv hv' hlenα hα hlenτ hτ)).2.1,
        Nat.le_of_eq
          (SubtypeT.castBoth hv hv' (.adt hv hv' hlenα hα hlenτ hτ)).2.2.1,
        by
          rw [(SubtypeT.castBoth hv hv'
            (SubtypeT.adt hv hv' hlenα hα hlenτ hτ)).2.2.2]
          exact Roots.Covers.refl (List.mem_singleton_self _)⟩
  | .cons hv hv' hadt hlenυ hf =>
      some ⟨_, _, _, _, _, Or.inr ⟨_, _, hv⟩, Or.inr ⟨_, _, hv'⟩, hadt,
        by simp only [SubtypeT.npromo]; omega,
        by simp only [SubtypeT.size]; omega,
        by
          refine Roots.Covers.child
            (Roots.Covers.refl (List.mem_singleton_self _)) ?_
          simp [Root.children]⟩
  | .consAdt _ hv hv' hadt hn hft hlenυ hf =>
      some ⟨_, _, _, _, _, Or.inr ⟨_, _, hv⟩, Or.inl hv', hadt,
        by simp only [SubtypeT.npromo]; omega,
        by simp only [SubtypeT.size]; omega,
        by
          refine Roots.Covers.child
            (Roots.Covers.refl (List.mem_singleton_self _)) ?_
          simp [Root.children]⟩
  | .adtStruct _ hv hv' hone hadt hft hlenυ hf =>
      some ⟨_, _, _, _, _, Or.inl hv, Or.inr ⟨_, _, hv'⟩, hadt,
        by simp only [SubtypeT.npromo]; omega,
        by simp only [SubtypeT.size]; omega,
        by
          refine Roots.Covers.child
            (Roots.Covers.refl (List.mem_singleton_self _)) ?_
          simp [Root.children]⟩
  | _ => none

/-- Moving an `adt ≤ adt` derivation along equations of its arguments, keeping
    its measure.  Needed at `invariant`, where the two directions discover the
    arguments independently and `Value.HasAdtArgs.args_eq` identifies them. -/
def SubtypeT.castAdt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T T₂ : String} {αs αs₂ βs βs₂ : List (Option Lifetime)}
    {τs τs₂ σs σs₂ : List Value}
    (hT : T = T₂) (hα : αs = αs₂) (hτ : τs = τs₂) (hβ : βs = βs₂) (hσ : σs = σs₂)
    (h : SubtypeT D Δ Γ (.adt T αs τs) (.adt T βs σs)) :
    { h' : SubtypeT D Δ Γ (.adt T₂ αs₂ τs₂) (.adt T₂ βs₂ σs₂) //
      h'.npromo = h.npromo ∧ h'.size = h.size ∧ Root.sub h' = Root.sub h } := by
  subst hT; subst hα; subst hτ; subst hβ; subst hσ
  exact ⟨h, rfl, rfl, rfl⟩

/-- **The `adt ≤ adt` derivation an ADT element carries, at a variance.**  At
    `contravariant` the two ends swap; at `invariant` the two directions discover
    the arguments independently, and `Value.HasAdtArgs.args_eq` identifies
    them. -/
def SubtypeVT.adtHeader? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (h : SubtypeVT D Δ Γ p a b) :
    Option (AdtHeaderV D Δ Γ p a b h.npromo h.size (Root.ofV h)) :=
  match p, h with
  | _, .covariant h₀ =>
      match h₀.adtHeader? with
      | none => none
      | some w =>
          some ⟨w.T, w.αs, w.τs, w.αs', w.τs', w.ha, w.hb, .covariant w.hdr,
            w.hnpromo, (by
              have := w.hsize
              simp only [SubtypeVT.size]
              omega), by
              intro r hr
              simp only [Root.ofV, List.mem_cons, List.not_mem_nil,
                or_false] at hr
              subst hr
              simpa only [Root.ofV] using w.hroots⟩
  | _, .contravariant h₀ =>
      match h₀.adtHeader? with
      | none => none
      | some w =>
          some ⟨w.T, w.αs', w.τs', w.αs, w.τs, w.hb, w.ha,
            .contravariant w.hdr, w.hnpromo, (by
              have := w.hsize
              simp only [SubtypeVT.size]
              omega), by
              intro r hr
              simp only [Root.ofV, List.mem_cons, List.not_mem_nil,
                or_false] at hr
              subst hr
              simpa only [Root.ofV] using w.hroots⟩
  | _, .invariant h₀ h₁ =>
      match h₀.adtHeader?, h₁.adtHeader? with
      | some w, some v => by
          have hb := w.hb.args_eq v.ha
          have ha := w.ha.args_eq v.hb
          have r := SubtypeT.castAdt hb.1.symm hb.2.1.symm hb.2.2.symm
            ha.2.1.symm ha.2.2.symm v.hdr
          refine some ⟨w.T, w.αs, w.τs, w.αs', w.τs', w.ha, w.hb,
            .invariant w.hdr r.1, ?_, ?_, ?_⟩
          · have h₂ := w.hnpromo
            have h₃ := v.hnpromo
            have h₄ := r.2.1
            simp only [SubtypeVT.npromo]
            omega
          · have h₂ := w.hsize
            have h₃ := v.hsize
            have h₄ := r.2.2.1
            simp only [SubtypeVT.size]
            omega
          · intro x hx
            simp only [Root.ofV, List.mem_cons, List.not_mem_nil,
              or_false] at hx
            rcases hx with hx | hx
            · subst hx
              refine w.hroots.mono ?_
              intro y hy
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              simp only [Root.ofV, List.mem_cons, List.not_mem_nil, or_false]
              exact Or.inl hy
            · subst hx
              rw [r.2.2.2]
              refine v.hroots.mono ?_
              intro y hy
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
              simp only [Root.ofV, List.mem_cons, List.not_mem_nil, or_false]
              exact Or.inr hy
      | _, _ => none

/-- **The `adt ≤ adt` derivation behind any ADT comparison, in `Prop`.**  Needed
    by `declSub` elements, whose justification lives in `Prop`: their two declared
    types may each be folded or unfolded, and what the header chain needs is the
    comparison of the arguments. -/
theorem Subtype.adtHeader_of {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {x y : Value} (h : Subtype D Δ Γ x y) {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hx : x.HasAdtArgs T αs τs) (hy : y.HasAdtArgs T αs' τs') :
    Subtype D Δ Γ (.adt T αs τs) (.adt T αs' τs') := by
  cases h with
  | refl heq =>
      subst heq
      obtain ⟨_, hα, hτ⟩ := hx.args_eq hy
      subst hα; subst hτ
      exact .refl rfl
  | adt hv hv' hlenα hα hlenτ hτ =>
      subst hv; subst hv'
      obtain ⟨hT₀, hα₀, hτ₀⟩ := Value.HasAdtArgs.args_eq (Or.inl rfl) hx
      obtain ⟨_, hα₁, hτ₁⟩ := Value.HasAdtArgs.args_eq (Or.inl rfl) hy
      subst hT₀; subst hα₀; subst hτ₀; subst hα₁; subst hτ₁
      exact .adt rfl rfl hlenα hα hlenτ hτ
  | cons hv hv' hadt hlenυ hf =>
      subst hv; subst hv'
      obtain ⟨hT₀, hα₀, hτ₀⟩ := Value.HasAdtArgs.args_eq (Or.inr ⟨_, _, rfl⟩) hx
      obtain ⟨_, hα₁, hτ₁⟩ := Value.HasAdtArgs.args_eq (Or.inr ⟨_, _, rfl⟩) hy
      subst hT₀; subst hα₀; subst hτ₀; subst hα₁; subst hτ₁
      exact hadt
  | consAdt hv hv' hadt hn hft hlenυ hf =>
      subst hv; subst hv'
      obtain ⟨hT₀, hα₀, hτ₀⟩ := Value.HasAdtArgs.args_eq (Or.inr ⟨_, _, rfl⟩) hx
      obtain ⟨_, hα₁, hτ₁⟩ := Value.HasAdtArgs.args_eq (Or.inl rfl) hy
      subst hT₀; subst hα₀; subst hτ₀; subst hα₁; subst hτ₁
      exact hadt
  | adtStruct hv hv' hone hadt hft hlenυ hf =>
      subst hv; subst hv'
      obtain ⟨hT₀, hα₀, hτ₀⟩ := Value.HasAdtArgs.args_eq (Or.inl rfl) hx
      obtain ⟨_, hα₁, hτ₁⟩ := Value.HasAdtArgs.args_eq (Or.inr ⟨_, _, rfl⟩) hy
      subst hT₀; subst hα₀; subst hτ₀; subst hα₁; subst hτ₁
      exact hadt
  | _ => simp_all [Value.HasAdtArgs]

/-- The variance-indexed companion of `Subtype.adtHeader_of`. -/
theorem SubtypeV.adtHeader_of {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {x y : Value} (h : SubtypeV D Δ Γ p x y) {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hx : x.HasAdtArgs T αs τs) (hy : y.HasAdtArgs T αs' τs') :
    SubtypeV D Δ Γ p (.adt T αs τs) (.adt T αs' τs') := by
  cases h with
  | covariant h => exact .covariant (h.adtHeader_of hx hy)
  | contravariant h => exact .contravariant (h.adtHeader_of hy hx)
  | invariant h h' =>
      exact .invariant (h.adtHeader_of hx hy) (h'.adtHeader_of hy hx)

/-! ### Reading a value's ADT arguments

The `Gen`-level header needs, from a declared type that is an application of `U`
— folded or not — the `adt` value with the same arguments, together with the
well-formedness, arity and measure facts it inherits.  Each of these is a
two-case `rcases` on `Value.HasAdtArgs`. -/

/-- The declaration and arguments of a value that is an application, folded or
    not. -/
def Value.adtArgs? : (v : Value) →
    Option ((U : String) ×' (βs : List (Option Lifetime)) ×' (σs : List Value) ×'
      PLift (v.HasAdtArgs U βs σs))
  | .adt U βs σs => some ⟨U, βs, σs, ⟨Or.inl rfl⟩⟩
  | .cons U n βs σs υs => some ⟨U, βs, σs, ⟨Or.inr ⟨n, υs, rfl⟩⟩⟩
  | _ => none

theorem WfVariance.of_hasAdtArgs {D : DeclCtx} {shared : Bool} {p : Variance}
    {T_d : TypeDecl} {v : Value} {U : String} {βs : List (Option Lifetime)}
    {σs : List Value} (h : WfVariance D shared p T_d v)
    (hv : v.HasAdtArgs U βs σs) : WfVariance D shared p T_d (.adt U βs σs) := by
  rcases hv with hv | ⟨n, υs, hv⟩
  · exact hv ▸ h
  · exact (hv ▸ h).cons_inv.1

theorem Value.WellFormed.of_hasAdtArgs {D : DeclCtx} {Δ : TyVarCtx} {v : Value}
    {U : String} {βs : List (Option Lifetime)} {σs : List Value}
    (h : v.WellFormed D Δ) (hv : v.HasAdtArgs U βs σs) :
    (Value.adt U βs σs).WellFormed D Δ := by
  rcases hv with hv | ⟨n, υs, hv⟩
  · exact hv ▸ h
  · exact (Value.WellFormed.cons_iff.mp (hv ▸ h)).1

theorem Value.ArityOk.of_hasAdtArgs {D : DeclCtx} {v : Value} {U : String}
    {βs : List (Option Lifetime)} {σs : List Value} (h : v.ArityOk D)
    (hv : v.HasAdtArgs U βs σs) : (Value.adt U βs σs).ArityOk D := by
  rcases hv with hv | ⟨n, υs, hv⟩
  · exact hv ▸ h
  · have h' := hv ▸ h
    simp only [Value.ArityOk] at h' ⊢
    exact ⟨h'.1, h'.2.1⟩

theorem Value.sizeOf_adt_le_of_hasAdtArgs {v : Value} {U : String}
    {βs : List (Option Lifetime)} {σs : List Value} (hv : v.HasAdtArgs U βs σs) :
    sizeOf (Value.adt U βs σs) ≤ sizeOf v := by
  rcases hv with hv | ⟨n, υs, hv⟩
  · subst hv; exact Nat.le_refl _
  · subst hv
    have : 0 < sizeOf υs := by
      cases υs with
      | nil => simp
      | cons _ _ => simp; omega
    simp only [Value.adt.sizeOf_spec, Value.cons.sizeOf_spec]
    omega

theorem Value.declOccW_adt_le_of_hasAdtArgs {T_d : TypeDecl} {w : Nat → Nat}
    {v : Value} {U : String} {βs : List (Option Lifetime)} {σs : List Value}
    (hv : v.HasAdtArgs U βs σs) :
    Value.declOccW T_d w (.adt U βs σs) ≤ Value.declOccW T_d w v := by
  rcases hv with hv | ⟨n, υs, hv⟩
  · subst hv; exact Nat.le_refl _
  · subst hv
    simp only [Value.declOccW]
    omega

/-- Instantiating a declaration's binders preserves being an application. -/
theorem Value.HasAdtArgs.substDecl {v : Value} {U : String}
    {βs : List (Option Lifetime)} {σs : List Value} (h : v.HasAdtArgs U βs σs)
    (T_d : TypeDecl) (αs : List (Option Lifetime)) (τs : List Value) :
    (v.substDecl T_d αs τs).HasAdtArgs U
      (βs.map (fun β => β.bind (T_d.lftArg αs)))
      (σs.map (Value.substDecl T_d αs τs)) := by
  rcases h with h | ⟨n, υs, h⟩
  · subst h; rw [Value.substDecl]; exact Or.inl rfl
  · subst h; rw [Value.substDecl]; exact Or.inr ⟨n, _, rfl⟩

/-- The `Gen`-level ADT header view.  Bounded by the element's three measure
    components. -/
structure AdtHeaderG (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (a b : Value) (n s t : Nat) (rs : List (Root D Δ)) : Type where
  T : String
  αs : List (Option Lifetime)
  τs : List Value
  αs' : List (Option Lifetime)
  τs' : List Value
  ha : a.HasAdtArgs T αs τs
  hb : b.HasAdtArgs T αs' τs'
  hdr : Gen D Δ Γ p (.adt T αs τs) (.adt T αs' τs')
  hnpromo : hdr.npromoAt ≤ n
  hdecl : hdr.declSize ≤ s
  hmass : hdr.mass ≤ t
  hroots : ∀ r ∈ hdr.roots, Roots.Covers rs r

/-- **The header an ADT chain element contributes.**  `_header` in
    `reports/genchain_model.py`: a real element hands over the `adt ≤ adt`
    derivation its rule carries, and a symbolic element becomes a symbolic
    element over the `adt` part of its declared type. -/
noncomputable def Gen.asAdtHeader? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    Option (AdtHeaderG D Δ Γ p a b g.npromoAt g.declSize g.mass g.roots) :=
  match g with
  | .base h =>
      match h.adtHeader? with
      | none => none
      | some w =>
          some ⟨w.T, w.αs, w.τs, w.αs', w.τs', w.ha, w.hb, .base w.hdr,
            w.hnpromo, Nat.le_refl _, w.hsize, w.hroots⟩
  | .subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps => by
      exact match σ.adtArgs? with
        | none => none
        | some wσ => by
            have hv' := wσ.2.2.2.down
            have r := Gen.castParts (by rw [Value.substDecl])
              (by rw [Value.substDecl])
              (Gen.subst T_d (.adt wσ.1 wσ.2.1 wσ.2.2.1) αs αs' τs τs'
                (hv.of_hasAdtArgs hv') (hwf.of_hasAdtArgs hv')
                (har.of_hasAdtArgs hv') hα hτsh hok ps)
            refine some ⟨wσ.1, wσ.2.1.map (fun β => β.bind (T_d.lftArg αs)),
              wσ.2.2.1.map (Value.substDecl T_d αs τs),
              wσ.2.1.map (fun β => β.bind (T_d.lftArg αs')),
              wσ.2.2.1.map (Value.substDecl T_d αs' τs'),
              hv'.substDecl T_d αs τs, hv'.substDecl T_d αs' τs', r.1, ?_, ?_, ?_,
              ?_⟩
            · rw [r.2.1]
              exact Nat.le_refl _
            · rw [r.2.2.1]
              exact Value.sizeOf_adt_le_of_hasAdtArgs hv'
            · rw [r.2.2.2.1]
              exact Value.declOccW_adt_le_of_hasAdtArgs hv'
            · intro x hx
              rw [r.2.2.2.2] at hx
              exact Roots.Covers.refl (by simpa only [Gen.roots] using hx)
  | .declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p hwc hwp => by
      exact match σ_c.adtArgs?, σ_p.adtArgs? with
        | some wc, some wp => by
            exact
              if hU : wc.1 = wp.1 then by
                have hc := wc.2.2.2.down
                have hp : σ_p.HasAdtArgs wc.1 wp.2.1 wp.2.2.1 := by
                  rw [hU]; exact wp.2.2.2.down
                have r := Gen.castParts (by rw [Value.substDecl])
                  (by rw [Value.substDecl])
                  (Gen.declSub T_d (.adt wc.1 wc.2.1 wc.2.2.1)
                    (.adt wc.1 wp.2.1 wp.2.2.1) Γ_d αs τs hD
                    (hsub.adtHeader_of hc hp) hok
                    (har_c.of_hasAdtArgs hc) (har_p.of_hasAdtArgs hp)
                    (hwc.of_hasAdtArgs hc) (hwp.of_hasAdtArgs hp))
                refine some ⟨wc.1, wc.2.1.map (fun β => β.bind (T_d.lftArg αs)),
                  wc.2.2.1.map (Value.substDecl T_d αs τs),
                  wp.2.1.map (fun β => β.bind (T_d.lftArg αs)),
                  wp.2.2.1.map (Value.substDecl T_d αs τs),
                  hc.substDecl T_d αs τs, hp.substDecl T_d αs τs, r.1, ?_, ?_,
                  ?_, ?_⟩
                · rw [r.2.1]
                  exact Nat.le_refl _
                · rw [r.2.2.1]
                  simp only [Gen.declSize]
                  have h₁ := Value.sizeOf_adt_le_of_hasAdtArgs hc
                  have h₂ := Value.sizeOf_adt_le_of_hasAdtArgs hp
                  omega
                · rw [r.2.2.2.1]
                  exact Nat.le_refl _
                · intro x hx
                  rw [r.2.2.2.2] at hx
                  simp only [Gen.roots, List.not_mem_nil] at hx
              else none
        | _, _ => none
  | .flip g => by
      exact match g.asAdtHeader? with
        | none => none
        | some w =>
            some ⟨w.T, w.αs', w.τs', w.αs, w.τs, w.hb, w.ha, .flip w.hdr,
              w.hnpromo, w.hdecl, w.hmass, w.hroots⟩
  | .both g g' => by
      exact match g.asAdtHeader?, g'.asAdtHeader? with
        | some w, some v => by
            have hb := w.hb.args_eq v.ha
            have ha := w.ha.args_eq v.hb
            have r := Gen.castParts
              (x' := Value.adt w.T w.αs' w.τs') (y' := Value.adt w.T w.αs w.τs)
              (by rw [hb.1, hb.2.1, hb.2.2]) (by rw [hb.1, ha.2.1, ha.2.2])
              v.hdr
            refine some ⟨w.T, w.αs, w.τs, w.αs', w.τs', w.ha, w.hb,
              .both w.hdr r.1, ?_, ?_, ?_, ?_⟩
            · have h₁ := w.hnpromo
              have h₂ := v.hnpromo
              have h₃ := r.2.1
              simp only [Gen.npromoAt]
              omega
            · have h₁ := w.hdecl
              have h₂ := v.hdecl
              have h₃ := r.2.2.1
              simp only [Gen.declSize]
              omega
            · have h₁ := w.hmass
              have h₂ := v.hmass
              have h₃ := r.2.2.2.1
              simp only [Gen.mass]
              omega
            · intro x hx
              simp only [Gen.roots, r.2.2.2.2, List.mem_append] at hx ⊢
              rcases hx with hx | hx
              · exact (w.hroots x hx).mono fun y hy => List.mem_append_left _ hy
              · exact (v.hroots x hx).mono fun y hy => List.mem_append_right _ hy
        | _, _ => none

/-- Moving a chain's endpoints along equations, keeping its three components. -/
def GenChain.castEnds {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (c : GenChain D Δ Γ p x y) :
    { c' : GenChain D Δ Γ p x' y' //
      c'.npromoAt = c.npromoAt ∧ c'.decl = c.decl ∧ c'.mass = c.mass ∧
        c'.roots = c.roots } := by
  subst hx; subst hy; exact ⟨c, rfl, rfl, rfl, rfl⟩

/-- The ADT header of a whole chain. -/
structure AdtHeaderChain (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (p : Variance) (a b : Value) (n s t : Nat) (rs : List (Root D Δ)) :
    Type where
  T : String
  αs : List (Option Lifetime)
  τs : List Value
  αs' : List (Option Lifetime)
  τs' : List Value
  ha : a.HasAdtArgs T αs τs
  hb : b.HasAdtArgs T αs' τs'
  hdr : GenChain D Δ Γ p (.adt T αs τs) (.adt T αs' τs')
  hnpromo : hdr.npromoAt ≤ n
  hdecl : hdr.decl ≤ s
  hmass : hdr.mass ≤ t
  hroots : ∀ r ∈ hdr.roots, Roots.Covers rs r

/-- **The header chain.**  Each element hands over the `adt ≤ adt` derivation its
    rule carries, and the value between two elements — which each describes
    independently — is identified by `Value.HasAdtArgs.args_eq`.

    The elements need *not* agree on being folded: one may end at a constructor
    and the next begin at the folded ADT, which is exactly what `HasAdtArgs`
    abstracts over. -/
noncomputable def GenChain.asAdtHeader? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option (AdtHeaderChain D Δ Γ p a b c.npromoAt c.decl c.mass c.roots)
  | _, _, .single g =>
      match g.asAdtHeader? with
      | none => none
      | some w =>
          some ⟨w.T, w.αs, w.τs, w.αs', w.τs', w.ha, w.hb, .single w.hdr,
            w.hnpromo, w.hdecl, w.hmass, w.hroots⟩
  | _, _, .cons g c => by
      exact match g.asAdtHeader?, GenChain.asAdtHeader? c with
        | some w, some v => by
            have hargs := w.hb.args_eq v.ha
            have r := GenChain.castEnds
              (x' := Value.adt w.T w.αs' w.τs') (y' := Value.adt w.T v.αs' v.τs')
              (by rw [hargs.1, hargs.2.1, hargs.2.2]) (by rw [hargs.1]) v.hdr
            refine some ⟨w.T, w.αs, w.τs, v.αs', v.τs', w.ha,
              (by rw [hargs.1]; exact v.hb), .cons w.hdr r.1, ?_, ?_, ?_, ?_⟩
            · have h₁ := w.hnpromo
              have h₂ := v.hnpromo
              have h₃ := r.2.1
              simp only [GenChain.npromoAt]
              omega
            · have h₁ := w.hdecl
              have h₂ := v.hdecl
              have h₃ := r.2.2.1
              simp only [GenChain.decl]
              omega
            · have h₁ := w.hmass
              have h₂ := v.hmass
              have h₃ := r.2.2.2.1
              simp only [GenChain.mass]
              omega
            · intro x hx
              simp only [GenChain.roots, r.2.2.2.2, List.mem_append] at hx ⊢
              rcases hx with hx | hx
              · exact (w.hroots x hx).mono fun y hy => List.mem_append_left _ hy
              · exact (v.hroots x hx).mono fun y hy => List.mem_append_right _ hy
        | _, _ => none

theorem SubtypeVT.npromo_reverseVariance {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Variance} {x y : Value} (h : SubtypeVT D Δ Γ v x y) :
    h.reverseVariance.npromo = h.npromo := by
  cases h with
  | covariant _ => rfl
  | contravariant _ => rfl
  | invariant _ _ => simp only [SubtypeVT.reverseVariance, SubtypeVT.npromo]; omega

theorem SubtypeVT.size_reverseVariance {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Variance} {x y : Value} (h : SubtypeVT D Δ Γ v x y) :
    h.reverseVariance.size = h.size := by
  cases h with
  | covariant _ => rfl
  | contravariant _ => rfl
  | invariant _ _ => simp only [SubtypeVT.reverseVariance, SubtypeVT.size]; omega

/-! ### The lifetime premises of an ADT comparison, at a variance

`SubtypeVT.descAdt` returned only the type-argument comparisons, dropping the
`LftComp` premises that `SubtypeT.descAdt` does return (§46.5(1) of
`reports/report-main-subtype-trans-height-bound.md`).  Rebuilding `Subtype-Adt`
after the ADT descent needs them, so they are threaded through here, at the same
composed variance the type arguments use: `Variance.compose p (lftVariance i)`.

Two small variance facts are needed and were not written. -/

theorem Variance.reverse_reverse (p : Variance) : p.reverse.reverse = p := by
  cases p
  · rfl
  · rfl
  · rfl

/-- Reversing the variance swaps the two lifetimes — the direction
    `SubtypeVT.descAdt`'s `contravariant` case needs, which is the converse of
    `LftComp.of_reverse`. -/
theorem LftComp.to_reverse {Γ : LftCtx} {p : Variance} {α β : Option Lifetime}
    (h : LftComp Γ p α β) : LftComp Γ p.reverse β α := by
  cases p
  · exact h
  · exact h
  · exact ⟨h.2, h.1⟩

/-- Both directions at any variance force invariance — the lifetime analogue of
    `SubtypeVT.bothToInvariant`, which is what `descAdt`'s `invariant` case
    needs. -/
theorem LftComp.invariant_of_both {Γ : LftCtx} {q : Variance}
    {α β : Option Lifetime} (h : LftComp Γ q α β) (h' : LftComp Γ q β α) :
    LftComp Γ .invariant α β := by
  cases q
  · exact ⟨h', h⟩
  · exact ⟨h, h'⟩
  · exact h

/-- **Descending an ADT comparison into its type arguments, at a variance.**  The
    `j`-th argument is compared at `Variance.compose p (tyVarVariance j)` — which
    is exactly the polarity `WfVariance-Adt` checks it at
    (`WfVariance.adt_inv`). -/
def SubtypeVT.descAdt {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {T : String} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (h : SubtypeVT D Δ Γ p (.adt T αs τs) (.adt T αs' τs')) :
    (_ : αs.length = αs'.length) ×'
    (_ : ∀ i (hi : i < αs.length) (hi' : i < αs'.length),
      LftComp Γ (p.compose ((D.lookup T).lftVariance i)) αs[i] αs'[i]) ×'
    (_ : τs.length = τs'.length) ×'
    { hs : ∀ j (hj : j < τs.length) (hj' : j < τs'.length),
        SubtypeVT D Δ Γ (p.compose ((D.lookup T).tyVarVariance j)) τs[j] τs'[j] //
      ∀ j (hj : j < τs.length) (hj' : j < τs'.length),
        (hs j hj hj').npromo ≤ h.npromo ∧
          (h.isReflB = false → (hs j hj hj').size < h.size) } := by
  cases h with
  | covariant h₀ =>
      have w := h₀.descAdt
      refine ⟨w.1, fun i hi hi' => w.2.2.1 i hi hi', w.2.1,
        fun j hj hj' => w.2.2.2.1 j hj hj',
        fun j hj hj' => ⟨?_, fun hnr => ?_⟩⟩
      · have := (w.2.2.2.2 j hj hj').1
        simp only [Variance.compose, SubtypeVT.npromo]
        omega
      · have := (w.2.2.2.2 j hj hj').2.2 hnr
        simp only [Variance.compose, SubtypeVT.size]
        omega
  | contravariant h₀ =>
      have w := h₀.descAdt
      refine ⟨w.1.symm,
        fun i hi hi' => LftComp.to_reverse (w.2.2.1 i hi' hi), w.2.1.symm,
        fun j hj hj' => (w.2.2.2.1 j hj' hj).reverseVariance,
        fun j hj hj' => ⟨?_, fun hnr => ?_⟩⟩
      · have := (w.2.2.2.2 j hj' hj).1
        simp only [Variance.compose, SubtypeVT.npromo_reverseVariance,
          SubtypeVT.npromo]
        omega
      · have := (w.2.2.2.2 j hj' hj).2.2 hnr
        simp only [Variance.compose, SubtypeVT.size_reverseVariance,
          SubtypeVT.size]
        omega
  | invariant h₀ h₁ =>
      have w := h₀.descAdt
      have v := h₁.descAdt
      refine ⟨w.1,
        fun i hi hi' => LftComp.invariant_of_both (w.2.2.1 i hi hi')
          (v.2.2.1 i hi' hi),
        w.2.1,
        fun j hj hj' => SubtypeVT.bothToInvariant (w.2.2.2.1 j hj hj')
          (v.2.2.2.1 j hj' hj),
        fun j hj hj' => ⟨?_, fun hnr => ?_⟩⟩
      · have h₂ := SubtypeVT.npromo_bothToInvariant
          (w.2.2.2.1 j hj hj') (v.2.2.2.1 j hj' hj)
        have h₃ := (w.2.2.2.2 j hj hj').1
        have h₄ := (v.2.2.2.2 j hj' hj).1
        simp only [Variance.compose, SubtypeVT.npromo]
        omega
      · have h₂ := SubtypeVT.size_bothToInvariant
          (w.2.2.2.1 j hj hj') (v.2.2.2.1 j hj' hj)
        have h₃ := (w.2.2.2.2 j hj hj').2.2 hnr
        have h₄ := (v.2.2.2.2 j hj' hj).2.1
        simp only [Variance.compose, SubtypeVT.size]
        omega

/-! ### The roots obligation of the ADT descent

The `Covered` clause the type-argument descent owes (§55.7 of
`reports/report-main-subtype-trans-height-bound.md`).  Two shapes occur and
nothing else: `Subtype-Adt` returns the `j`-th of its own premises, which is a
child; `Subtype-Refl` builds `SubtypeVT.refl_self`, which holds no
ADT-unfolding node.

The reflexivity branch is discharged *without* reducing `SubtypeT.descAdt` — the
`npromo ≤ h.npromo` clause it already reports, together with
`SubtypeT.npromo (.refl _) = 0`, is enough.  That avoids the
`injection`/`subst` reduction problem of §5.2 of
`reports/report-trans-proof-agent.md` in the one branch where it bites. -/

/-- Reversing a comparison's variance keeps its roots. -/
theorem SubtypeVT.ofV_reverseVariance_subset {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Variance} {x y : Value} (h : SubtypeVT D Δ Γ v x y) :
    Root.ofV h.reverseVariance ⊆ Root.ofV h := by
  cases h with
  | covariant _ => exact fun _ hs => hs
  | contravariant _ => exact fun _ hs => hs
  | invariant _ _ =>
      intro s hs
      simp only [SubtypeVT.reverseVariance, Root.ofV, List.mem_cons,
        List.not_mem_nil, or_false] at hs ⊢
      exact Or.symm hs

/-- Combining the two directions keeps the two premises' roots. -/
theorem SubtypeVT.ofV_bothToInvariant_subset {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {v : Variance} {x y : Value} (h : SubtypeVT D Δ Γ v x y)
    (h' : SubtypeVT D Δ Γ v y x) :
    Root.ofV (SubtypeVT.bothToInvariant h h') ⊆ Root.ofV h ++ Root.ofV h' := by
  cases v with
  | covariant =>
      cases h with | covariant h₀ =>
        cases h' with | covariant h₁ =>
          intro s hs
          simp only [SubtypeVT.bothToInvariant, SubtypeVT.out_cov, Root.ofV,
            List.mem_cons, List.not_mem_nil, or_false, List.cons_append,
            List.nil_append] at hs ⊢
          exact hs
  | contravariant =>
      cases h with | contravariant h₀ =>
        cases h' with | contravariant h₁ =>
          intro s hs
          simp only [SubtypeVT.bothToInvariant, SubtypeVT.out_contra, Root.ofV,
            List.mem_cons, List.not_mem_nil, or_false, List.cons_append,
            List.nil_append] at hs ⊢
          exact Or.symm hs
  | invariant =>
      cases h with | invariant h₀ h₁ =>
        intro s hs
        simp only [SubtypeVT.bothToInvariant, SubtypeVT.out_inv, Root.ofV,
          List.mem_cons, List.not_mem_nil, or_false, List.cons_append,
          List.nil_append] at hs ⊢
        rcases hs with hs | hs
        · exact Or.inl hs
        · exact Or.inr (Or.inl hs)

/-- **The roots obligation of the `SubtypeT` ADT descent.** -/
theorem SubtypeT.descAdt_covered {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (h : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (j : Nat) (hj : j < τs.length) (hj' : j < τs'.length) :
    ∀ s ∈ Root.ofV (h.descAdt.2.2.2.1 j hj hj'), Roots.Covers [Root.sub h] s := by
  have hb := h.descAdt.2.2.2.2 j hj hj'
  cases h with
  | refl heq =>
      intro s hs
      refine Roots.Covers.of_npromo_zero (Nat.le_zero.mp ?_)
      have h₁ := Roots.npromo_le_of_mem hs
      rw [Roots.npromo_ofV] at h₁
      have h₂ := hb.1
      simp only [SubtypeT.npromo] at h₂
      omega
  | adt hv hv' hlenα hα hlenτ hτ =>
      injection hv with hT₀ hα₀ hτ₀
      injection hv' with hT₁ hα₁ hτ₁
      subst hT₀; subst hα₀; subst hτ₀; subst hα₁; subst hτ₁
      cases hT₁
      intro s hs
      have hs' : s ∈ Root.ofV (hτ j hj) := hs
      refine (Roots.Covers.refl (List.mem_cons_self ..)).child ?_
      simp only [Root.children]
      exact Roots.subset_ofFamL _ (fun k hk => Root.ofV (hτ k hk)) j hj hs'
  | _ => exfalso; clear hb; simp_all

/-- The variance-indexed companion. -/
theorem SubtypeVT.descAdt_covered {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T : String} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value}
    (h : SubtypeVT D Δ Γ p (.adt T αs τs) (.adt T αs' τs'))
    (j : Nat) (hj : j < τs.length) (hj' : j < τs'.length) :
    ∀ s ∈ Root.ofV (h.descAdt.2.2.2.1 j hj hj'), Roots.Covers (Root.ofV h) s := by
  cases h with
  | covariant h₀ =>
      intro s hs
      refine (h₀.descAdt_covered j hj hj' s hs).mono ?_
      intro x hx
      simpa only [Root.ofV] using hx
  | contravariant h₀ =>
      intro s hs
      have hs' : s ∈ Root.ofV (h₀.descAdt.2.2.2.1 j hj' hj) :=
        SubtypeVT.ofV_reverseVariance_subset _ hs
      refine (h₀.descAdt_covered j hj' hj s hs').mono ?_
      intro x hx
      simpa only [Root.ofV] using hx
  | invariant h₀ h₁ =>
      intro s hs
      have hs' : s ∈ Root.ofV (h₀.descAdt.2.2.2.1 j hj hj') ++
          Root.ofV (h₁.descAdt.2.2.2.1 j hj' hj) :=
        SubtypeVT.ofV_bothToInvariant_subset _ _ hs
      simp only [List.mem_append] at hs'
      rcases hs' with hs' | hs'
      · refine (h₀.descAdt_covered j hj hj' s hs').mono ?_
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        simp only [Root.ofV, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inl hx
      · refine (h₁.descAdt_covered j hj' hj s hs').mono ?_
        intro x hx
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        simp only [Root.ofV, List.mem_cons, List.not_mem_nil, or_false]
        exact Or.inr hx

/-! ## The type-argument descent of the header chain

`Gen.asAdtHeader?` / `GenChain.asAdtHeader?` produce the `adt ≤ adt` chain an ADT
comparison carries; what follows descends *that* chain into one chain per type
argument, at `Variance.compose p (tyVarVariance j)`.

**The postcondition is not a `Descends` on `npromoAt`, and cannot be.**
`BC.Proofs.SubtypeTWitness.npromoAt_rises` is a machine-checked proof that
`npromoAt` *rises* when a substitution block is descended into an ADT argument
(§48 of `reports/report-main-subtype-trans-height-bound.md`), so §46.3's
"`comp₁ ≤`" for the header case is stale — it predates the roots encoding.  What
is reported instead is the `comp₂`/`comp₃` half of `Descends` — written with a
dummy `0` in the first slot, so that `Descends.add` and `Descends.reroot` apply
verbatim — together with a covering clause, which is exactly the pair
`RootedChain.descend` consumes.

No `isRefl?` hypothesis is needed, and that is deliberate: shape discovery goes
through `SubtypeVT.asAdt?`, which answers `none` on a `Subtype-Refl` node and
therefore *certifies* `isReflB = false` on the nodes it accepts.  That is what
makes the `flip` and `both` cases compose — a `both` element's `Gen.isRefl?`
looks only at its first half, so a `NoRefl` chain says nothing about the
second. -/

/-- **Shape discovery for a folded ADT.**  Unlike `SubtypeT.asBox?` this also
    certifies that the node is not `Subtype-Refl`, which is what the descent's
    strict `comp₃` drop needs. -/
def SubtypeT.asAdt? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {a b : Value} :
    (h : SubtypeT D Δ Γ a b) →
    Option ((T : String) ×' (αs : List (Option Lifetime)) ×' (τs : List Value) ×'
      (αs' : List (Option Lifetime)) ×' (τs' : List Value) ×'
      PLift (a = .adt T αs τs) ×' PLift (b = .adt T αs' τs') ×'
      PLift (h.isReflB = false))
  | .adt hv hv' _ _ _ _ => some ⟨_, _, _, _, _, ⟨hv⟩, ⟨hv'⟩, ⟨rfl⟩⟩
  | _ => none

/-- The same at a variance; at `contravariant` the two ends come back swapped. -/
def SubtypeVT.asAdt? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {a b : Value} : (h : SubtypeVT D Δ Γ p a b) →
    Option ((T : String) ×' (αs : List (Option Lifetime)) ×' (τs : List Value) ×'
      (αs' : List (Option Lifetime)) ×' (τs' : List Value) ×'
      PLift (a = .adt T αs τs) ×' PLift (b = .adt T αs' τs') ×'
      PLift (h.isReflB = false))
  | .covariant h₀ =>
      match h₀.asAdt? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
            w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2⟩
  | .contravariant h₀ =>
      match h₀.asAdt? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.2.2.1, w.2.2.2.2.1, w.2.1, w.2.2.1, w.2.2.2.2.2.2.1,
            w.2.2.2.2.2.1, w.2.2.2.2.2.2.2⟩
  | .invariant h₀ _ =>
      match h₀.asAdt? with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
            w.2.2.2.2.2.2.1, w.2.2.2.2.2.2.2⟩

/-- Reading a `Prop`-level comparison at the reverse variance. -/
theorem SubtypeV.reverseV {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Variance} {x y : Value} (h : SubtypeV D Δ Γ v x y) :
    SubtypeV D Δ Γ v.reverse y x := by
  cases h with
  | covariant h => exact .contravariant h
  | contravariant h => exact .covariant h
  | invariant h h' => exact .invariant h' h

/-- Both directions at any variance force invariance — the `Prop` analogue of
    `SubtypeVT.bothToInvariant`. -/
theorem SubtypeV.toInvariant {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Variance} {x y : Value} (h : SubtypeV D Δ Γ v x y)
    (h' : SubtypeV D Δ Γ v y x) : SubtypeV D Δ Γ .invariant x y := by
  cases v with
  | covariant =>
      cases h with | covariant h₀ =>
        cases h' with | covariant h₁ => exact .invariant h₀ h₁
  | contravariant =>
      cases h with | contravariant h₀ =>
        cases h' with | contravariant h₁ => exact .invariant h₁ h₀
  | invariant => cases h with | invariant h₀ h₁ => exact .invariant h₀ h₁

/-- **Inverting an ADT comparison into its type arguments, in `Prop`.**  What a
    `declSub` element needs: its justification lives in `Prop`, so the
    sub-justification of each argument has to be recovered by inversion. -/
theorem SubtypeV.adt_args_inv {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T : String} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value}
    (h : SubtypeV D Δ Γ p (.adt T αs τs) (.adt T αs' τs')) :
    ∀ j (hj : j < τs.length) (hj' : j < τs'.length),
      SubtypeV D Δ Γ (p.compose ((D.lookup T).tyVarVariance j)) τs[j] τs'[j] := by
  cases h with
  | covariant h₀ => exact fun j hj hj' => h₀.adt_inv_and.2.2.2 j hj hj'
  | contravariant h₀ =>
      exact fun j hj hj' => SubtypeV.reverseV (h₀.adt_inv_and.2.2.2 j hj' hj)
  | invariant h₀ h₁ =>
      exact fun j hj hj' => SubtypeV.toInvariant
        (h₀.adt_inv_and.2.2.2 j hj hj') (h₁.adt_inv_and.2.2.2 j hj' hj)

/-- Composing a variance with the reverse of another is the reverse of the
    composition — what `Gen.flip` needs at the argument positions. -/
theorem Variance.reverse_compose (p v : Variance) :
    (p.compose v).reverse = p.reverse.compose v := by
  cases p with
  | covariant => rfl
  | contravariant => exact Variance.reverse_reverse v
  | invariant => rfl

/-- Moving an element along an equation of variances, keeping the two components
    the descent reports and the roots.  `Gen.npromoAt` is deliberately *not*
    among them: it reads the variance. -/
def Gen.castVariance {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' : Variance}
    {a b : Value} (h : v = v') (g : Gen D Δ Γ v a b) :
    { g' : Gen D Δ Γ v' a b //
      g'.declSize = g.declSize ∧ g'.mass = g.mass ∧ g'.roots = g.roots } := by
  subst h; exact ⟨g, rfl, rfl, rfl⟩

/-- The same for the two endpoints, reporting the roots as well as the two
    components (`Gen.castParts` reports `npromoAt` instead). -/
def Gen.castRoots {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y') (g : Gen D Δ Γ p x y) :
    { g' : Gen D Δ Γ p x' y' //
      g'.declSize = g.declSize ∧ g'.mass = g.mass ∧ g'.roots = g.roots } := by
  subst hx; subst hy; exact ⟨g, rfl, rfl, rfl⟩

/-- **Two elements at a common variance make an invariant one.**  The `both`
    case of the argument descent: an invariant chain element's two halves each
    yield an argument element at `Variance.compose .covariant _`, which is the
    declaration's own variance and need not be `covariant`. -/
noncomputable def Gen.toInvariant {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Variance} {x y : Value} {s₁ t₁ s₂ t₂ : Nat}
    (g : Gen D Δ Γ v x y) (g' : Gen D Δ Γ v y x)
    (h₁ : Descends (0, g.declSize, g.mass) (0, s₁, t₁))
    (h₂ : Descends (0, g'.declSize, g'.mass) (0, s₂, t₂)) :
    { h : Gen D Δ Γ .invariant x y //
      Descends (0, h.declSize, h.mass) (0, s₁ + s₂, t₁ + t₂) ∧
        h.roots ⊆ g.roots ++ g'.roots } := by
  cases v with
  | covariant =>
      refine ⟨.both g g', ?_, ?_⟩
      · simp only [Descends, Gen.declSize, Gen.mass] at h₁ h₂ ⊢
        omega
      · simp only [Gen.roots]
        exact fun _ hz => hz
  | contravariant =>
      refine ⟨.both (.flip g') (.flip g), ?_, ?_⟩
      · simp only [Descends, Gen.declSize, Gen.mass] at h₁ h₂ ⊢
        omega
      · intro z hz
        simp only [Gen.roots, List.mem_append] at hz ⊢
        exact Or.symm hz
  | invariant =>
      refine ⟨g, ?_, ?_⟩
      · simp only [Descends] at h₁ h₂ ⊢
        omega
      · intro z hz
        simp only [List.mem_append]
        exact Or.inl hz

/-- Casting a chain element's endpoints does not touch what it holds. -/
theorem Gen.cast_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y') (g : Gen D Δ Γ p x y) :
    (Gen.cast hx hy g).1.nodes = g.nodes := by
  subst hx; subst hy; rfl

/-- The same for `Gen.castRoots`. -/
theorem Gen.castRoots_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) : (Gen.castRoots hx hy g).1.nodes = g.nodes := by
  subst hx; subst hy; rfl

/-- The `castRoots` endpoint cast, again (kept under its historical name). -/
theorem Gen.castRoots_nodes' {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (g : Gen D Δ Γ p x y) : (Gen.castRoots hx hy g).1.nodes = g.nodes := by
  subst hx; subst hy; rfl

/-- Casting an element's variance does not touch its nodes. -/
theorem Gen.castVariance_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v v' : Variance} {a b : Value} (h : v = v') (g : Gen D Δ Γ v a b) :
    (Gen.castVariance h g).1.nodes = g.nodes := by
  subst h; rfl

/-- **Merging two directions into an invariant element adds no node.**  Stated
    over `List.Subperm`, not `List.Sublist`: the contravariant clause builds
    `.both (Gen.flip g') (Gen.flip g)`, whose nodes are `g'.nodes ++ g.nodes`
    against the bound `g.nodes ++ g'.nodes` — the two blocks are **swapped**.
    `Subperm` is the strongest relation true of all three clauses, and it still
    transports `List.Nodup` downward, which `⊆` cannot. -/
theorem Gen.toInvariant_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Variance} {x y : Value} {s₁ t₁ s₂ t₂ : Nat}
    (g : Gen D Δ Γ v x y) (g' : Gen D Δ Γ v y x)
    (h₁ : Descends (0, g.declSize, g.mass) (0, s₁, t₁))
    (h₂ : Descends (0, g'.declSize, g'.mass) (0, s₂, t₂)) :
    (Gen.toInvariant g g' h₁ h₂).1.nodes.Subperm (g.nodes ++ g'.nodes) := by
  cases v with
  | covariant =>
      show (Gen.both g g').nodes.Subperm _
      simp only [Gen.nodes]
      exact (List.Sublist.refl _).subperm
  | contravariant =>
      show (Gen.both (Gen.flip g') (Gen.flip g)).nodes.Subperm _
      simp only [Gen.nodes]
      exact List.perm_append_comm.subperm
  | invariant =>
      show g.nodes.Subperm _
      exact (List.sublist_append_left _ _).subperm

/-- **The `SubtypeVT` ADT descent never raises the charge.**  (Homed here rather
    than in `GenNodes.lean` because the node-subset fact carried inside
    `AdtArgsG` needs it upstream; the `SubtypeT` companion and the `SubtypeVT`
    node equalities live in `GenNodesBase.lean`.) -/
theorem SubtypeVT.descAdt_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T : String} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value}
    (h : SubtypeVT D Δ Γ p (.adt T αs τs) (.adt T αs' τs'))
    (j : Nat) (hj : j < τs.length) (hj' : j < τs'.length) :
    (h.descAdt.2.2.2.1 j hj hj').nodes.Subperm h.nodes := by
  cases h with
  | covariant h₀ =>
      show ((h₀.descAdt).2.2.2.1 j hj hj').nodes.Subperm _
      rw [SubtypeVT.nodes_covariant]
      exact (SubtypeT.descAdt_nodes_subset h₀ j hj hj').subperm
  | contravariant h₀ =>
      show ((h₀.descAdt).2.2.2.1 j hj' hj).reverseVariance.nodes.Subperm _
      rw [SubtypeVT.nodes_contravariant]
      exact List.Subperm.trans (SubtypeVT.reverseVariance_nodes_subperm _)
        (SubtypeT.descAdt_nodes_subset h₀ j hj' hj).subperm
  | invariant h₀ h₁ =>
      show (SubtypeVT.bothToInvariant ((h₀.descAdt).2.2.2.1 j hj hj')
              ((h₁.descAdt).2.2.2.1 j hj' hj)).nodes.Subperm _
      rw [SubtypeVT.nodes_invariant]
      exact List.Subperm.trans (SubtypeVT.bothToInvariant_nodes_subperm _ _)
        (append_subperm_append (SubtypeT.descAdt_nodes_subset h₀ j hj hj').subperm
          (SubtypeT.descAdt_nodes_subset h₁ j hj' hj).subperm)

/-- **The type-argument elements an ADT header element yields.**

    Only `comp₂` and `comp₃` are bounded, and only lexicographically — see the
    section header for why `comp₁` may not appear.  The covering clause is what
    replaces it. -/
structure AdtArgsG (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (T : String) (τs τs' : List Value) (rs : List (Root D Δ))
    (ns : List DerivSkel) (s t : Nat) :
    Type where
  /-- One element per type argument, at the composed variance. -/
  args : ∀ j (hj : j < τs.length) (hj' : j < τs'.length),
    Gen D Δ Γ (p.compose ((D.lookup T).tyVarVariance j)) τs[j] τs'[j]
  /-- The `comp₂`/`comp₃` half of `Descends`, with a dummy first component. -/
  hdesc : ∀ j (hj : j < τs.length) (hj' : j < τs'.length),
    Descends (0, (args j hj hj').declSize, (args j hj hj').mass) (0, s, t)
  /-- …and what stands in for the first component. -/
  hroots : ∀ j (hj : j < τs.length) (hj' : j < τs'.length),
    ∀ r ∈ (args j hj hj').roots, Roots.Covers rs r
  /-- **The node-set analogue of `hroots`**: each argument element's ADT-unfolding
      nodes are among `ns`, which is instantiated at every use with the parent
      element's `Gen.nodes`.  This is what carries the `comp₁` (`= DerivSkel.card`)
      subset fact through `Gen.asAdtArg?` without unfolding it. -/
  hnodes : ∀ j (hj : j < τs.length) (hj' : j < τs'.length),
    (args j hj hj').nodes.Subperm ns

/-- **Descending a real element into an ADT's type arguments**, with the two
    shapes supplied as hypotheses so that they can be substituted away. -/
noncomputable def Gen.baseAdtArgs {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (h : SubtypeVT D Δ Γ p a b) (ha : a = .adt T αs τs) (hb : b = .adt T αs' τs')
    (hnr : h.isReflB = false) :
    AdtArgsG D Δ Γ p T τs τs' (Gen.base h).roots (Gen.base h).nodes
      (Gen.base h).declSize (Gen.base h).mass := by
  subst ha; subst hb
  exact
    { args := fun j hj hj' => .base (h.descAdt.2.2.2.1 j hj hj')
      hdesc := fun j hj hj' => by
        have hlt := (h.descAdt.2.2.2.2 j hj hj').2 hnr
        simp only [Descends, Gen.declSize, Gen.mass]
        omega
      hroots := fun j hj hj' => by
        simpa only [Gen.roots] using h.descAdt_covered j hj hj'
      hnodes := fun j hj hj' => by
        simp only [Gen.nodes]
        exact SubtypeVT.descAdt_nodes_subset h j hj hj' }

/-- Reading a type-argument view at the reverse variance, with the two ends
    swapped. -/
noncomputable def AdtArgsG.flip {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T : String} {τs τs' : List Value} {rs : List (Root D Δ)}
    {ns : List DerivSkel} {s t : Nat} (w : AdtArgsG D Δ Γ p T τs τs' rs ns s t) :
    AdtArgsG D Δ Γ p.reverse T τs' τs rs ns s t where
  args := fun j hj hj' =>
    (Gen.castVariance (Variance.reverse_compose _ _)
      (Gen.flip (w.args j hj' hj))).1
  hdesc := fun j hj hj' => by
    have hc := (Gen.castVariance (Variance.reverse_compose _ _)
      (Gen.flip (w.args j hj' hj))).2
    have hd := w.hdesc j hj' hj
    simp only [Descends, hc.1, hc.2.1, Gen.declSize, Gen.mass] at hd ⊢
    omega
  hroots := fun j hj hj' => by
    have hc := (Gen.castVariance (Variance.reverse_compose _ _)
      (Gen.flip (w.args j hj' hj))).2
    intro r hr
    rw [hc.2.2] at hr
    simp only [Gen.roots] at hr
    exact w.hroots j hj' hj r hr
  hnodes := fun j hj hj' => by
    show (Gen.castVariance (Variance.reverse_compose _ _)
      (Gen.flip (w.args j hj' hj))).1.nodes.Subperm _
    rw [Gen.castVariance_nodes]
    simp only [Gen.nodes]
    exact w.hnodes j hj' hj

/-- Moving a type-argument view along equations of the discovered arguments —
    what identifies the two directions' independent views of the same value. -/
def AdtArgsG.cast {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {T T₂ : String} {τs τs₂ τs' τs'₂ : List Value} {rs : List (Root D Δ)}
    {ns : List DerivSkel} {s t : Nat} (hT : T = T₂) (h₁ : τs = τs₂)
    (h₂ : τs' = τs'₂) (w : AdtArgsG D Δ Γ p T τs τs' rs ns s t) :
    AdtArgsG D Δ Γ p T₂ τs₂ τs'₂ rs ns s t := by
  subst hT; subst h₁; subst h₂; exact w

/-- Combining the two directions of an invariant element. -/
noncomputable def AdtArgsG.both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {τs τs' : List Value} {rs₁ rs₂ : List (Root D Δ)}
    {ns₁ ns₂ : List DerivSkel} {s₁ t₁ s₂ t₂ : Nat}
    (w : AdtArgsG D Δ Γ .covariant T τs τs' rs₁ ns₁ s₁ t₁)
    (v : AdtArgsG D Δ Γ .covariant T τs' τs rs₂ ns₂ s₂ t₂) :
    AdtArgsG D Δ Γ .invariant T τs τs' (rs₁ ++ rs₂) (ns₁ ++ ns₂)
      (s₁ + s₂) (t₁ + t₂) where
  args := fun j hj hj' =>
    (Gen.toInvariant (w.args j hj hj') (v.args j hj' hj)
      (w.hdesc j hj hj') (v.hdesc j hj' hj)).1
  hdesc := fun j hj hj' =>
    (Gen.toInvariant (w.args j hj hj') (v.args j hj' hj)
      (w.hdesc j hj hj') (v.hdesc j hj' hj)).2.1
  hroots := fun j hj hj' => by
    intro r hr
    have hsub := (Gen.toInvariant (w.args j hj hj') (v.args j hj' hj)
      (w.hdesc j hj hj') (v.hdesc j hj' hj)).2.2 hr
    simp only [List.mem_append] at hsub
    rcases hsub with hsub | hsub
    · exact (w.hroots j hj hj' r hsub).mono
        (fun x hx => List.mem_append_left _ hx)
    · exact (v.hroots j hj' hj r hsub).mono
        (fun x hx => List.mem_append_right _ hx)
  hnodes := fun j hj hj' => by
    show (Gen.toInvariant (w.args j hj hj') (v.args j hj' hj)
      (w.hdesc j hj hj') (v.hdesc j hj' hj)).1.nodes.Subperm _
    exact List.Subperm.trans (Gen.toInvariant_nodes_subset _ _ _ _)
      (append_subperm_append (w.hnodes j hj hj') (v.hnodes j hj' hj))

/-- **One type argument of a substitution block**, as a block over the declared
    argument.  Packaged with the three facts the view needs, so that the
    (very long) element term is elaborated once — repeating it in the field
    proofs leaves the block's variance undetermined. -/
noncomputable def Gen.substArg {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T_d : TypeDecl} {U : String} {βs : List (Option Lifetime)}
    {σs : List Value} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv : WfVariance D false p T_d (.adt U βs σs))
    (hwf : (Value.adt U βs σs).WellFormed D T_d.boundTyVarCtx)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))
    (j : Nat) (hj : j < (σs.map (Value.substDecl T_d αs τs)).length)
    (hj' : j < (σs.map (Value.substDecl T_d αs' τs')).length) :
    { g : Gen D Δ Γ (p.compose ((D.lookup U).tyVarVariance j))
        (σs.map (Value.substDecl T_d αs τs))[j]
        (σs.map (Value.substDecl T_d αs' τs'))[j] //
      g.declSize = sizeOf (σs[j]'(by simpa using hj)) ∧
        g.mass = Value.declOccW T_d
          (fun i => if hi : i < T_d.typeVars.length then (ps i hi).size else 0)
          (σs[j]'(by simpa using hj)) ∧
        g.roots = Roots.ofFamL T_d.typeVars.length
          fun i hi => Root.ofV (ps i hi) } := by
  have hj₀ : j < σs.length := by simpa using hj
  have hwfj := (Value.WellFormed.adt_iff.mp hwf).2 (σs[j]'hj₀)
    (List.getElem_mem hj₀)
  have hx : Value.substDecl T_d αs τs (σs[j]'hj₀)
      = (σs.map (Value.substDecl T_d αs τs))[j] := (List.getElem_map _).symm
  have hy : Value.substDecl T_d αs' τs' (σs[j]'hj₀)
      = (σs.map (Value.substDecl T_d αs' τs'))[j] := (List.getElem_map _).symm
  have r := Gen.castRoots hx hy
    (Gen.subst T_d (σs[j]'hj₀) αs αs' τs τs'
      ((WfVariance.adt_inv hv).2.2.2 j hj₀) hwfj (Value.WellFormed.arityOk hwfj)
      hα hτsh hok ps)
  exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2⟩

/-- **One type argument of a `declSub` element**, again a `declSub`: the
    declaration's own comparison is inverted in `Prop`, so `comp₁` stays `0` and
    the element carries no root at all. -/
noncomputable def Gen.declSubArg {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T_d : TypeDecl} {U : String}
    {βs₁ βs₂ : List (Option Lifetime)} {σs₁ σs₂ : List Value} {Γ_d : LftCtx}
    {αs : List (Option Lifetime)} {τs : List Value} (hD : D.WellFormed)
    (hsub : SubtypeV D T_d.tyVarCtx Γ_d p (.adt U βs₁ σs₁) (.adt U βs₂ σs₂))
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (hwc : (Value.adt U βs₁ σs₁).WellFormed D T_d.tyVarCtx)
    (hwp : (Value.adt U βs₂ σs₂).WellFormed D T_d.tyVarCtx)
    (j : Nat) (hj : j < (σs₁.map (Value.substDecl T_d αs τs)).length)
    (hj' : j < (σs₂.map (Value.substDecl T_d αs τs)).length) :
    { g : Gen D Δ Γ (p.compose ((D.lookup U).tyVarVariance j))
        (σs₁.map (Value.substDecl T_d αs τs))[j]
        (σs₂.map (Value.substDecl T_d αs τs))[j] //
      g.declSize = sizeOf (σs₁[j]'(by simpa using hj))
          + sizeOf (σs₂[j]'(by simpa using hj')) ∧
        g.mass = 0 ∧ g.roots = [] } := by
  have hj₁ : j < σs₁.length := by simpa using hj
  have hj₂ : j < σs₂.length := by simpa using hj'
  have hwcj := (Value.WellFormed.adt_iff.mp hwc).2 (σs₁[j]'hj₁)
    (List.getElem_mem hj₁)
  have hwpj := (Value.WellFormed.adt_iff.mp hwp).2 (σs₂[j]'hj₂)
    (List.getElem_mem hj₂)
  have hx : Value.substDecl T_d αs τs (σs₁[j]'hj₁)
      = (σs₁.map (Value.substDecl T_d αs τs))[j] := (List.getElem_map _).symm
  have hy : Value.substDecl T_d αs τs (σs₂[j]'hj₂)
      = (σs₂.map (Value.substDecl T_d αs τs))[j] := (List.getElem_map _).symm
  have r := Gen.castRoots hx hy
    (Gen.declSub T_d (σs₁[j]'hj₁) (σs₂[j]'hj₂) Γ_d αs τs hD
      (SubtypeV.adt_args_inv hsub j hj₁ hj₂) hok
      (Value.WellFormed.arityOk hwcj) (Value.WellFormed.arityOk hwpj)
      hwcj hwpj)
  exact ⟨r.1, r.2.1, r.2.2.1, r.2.2.2⟩

/-- Descending into a type argument of a substitution block keeps the premise
    family, hence the node list, exactly. -/
theorem Gen.substArg_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T_d : TypeDecl} {U : String} {βs : List (Option Lifetime)}
    {σs : List Value} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv : WfVariance D false p T_d (.adt U βs σs))
    (hwf : (Value.adt U βs σs).WellFormed D T_d.boundTyVarCtx)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))
    (j : Nat) (hj : j < (σs.map (Value.substDecl T_d αs τs)).length)
    (hj' : j < (σs.map (Value.substDecl T_d αs' τs')).length) :
    (Gen.substArg hv hwf hα hτsh hok ps j hj hj').1.nodes =
      flatMapUpTo T_d.typeVars.length fun i hi => (ps i hi).nodes := by
  simp only [Gen.substArg, Gen.castRoots_nodes, Gen.nodes]

/-- **`Gen.substArg` never raises the charge.**  The argument element's nodes are
    those of the block it came from. -/
theorem Gen.substArg_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T_d : TypeDecl} {U : String} {βs : List (Option Lifetime)}
    {σs : List Value} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv : WfVariance D false p T_d (.adt U βs σs))
    (hwf : (Value.adt U βs σs).WellFormed D T_d.boundTyVarCtx)
    (har : (Value.adt U βs σs).ArityOk D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))
    (j : Nat) (hj : j < (σs.map (Value.substDecl T_d αs τs)).length)
    (hj' : j < (σs.map (Value.substDecl T_d αs' τs')).length) :
    (Gen.substArg hv hwf hα hτsh hok ps j hj hj').1.nodes.Subperm
      (Gen.subst T_d (.adt U βs σs) αs αs' τs τs' hv hwf har hα hτsh hok
        ps).nodes := by
  rw [Gen.substArg_nodes]
  simp only [Gen.nodes]
  exact (List.Sublist.refl _).subperm

/-- A `declSub` type-argument view holds no node. -/
theorem Gen.declSubArg_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T_d : TypeDecl} {U : String}
    {βs₁ βs₂ : List (Option Lifetime)} {σs₁ σs₂ : List Value} {Γ_d : LftCtx}
    {αs : List (Option Lifetime)} {τs : List Value} (hD : D.WellFormed)
    (hsub : SubtypeV D T_d.tyVarCtx Γ_d p (.adt U βs₁ σs₁) (.adt U βs₂ σs₂))
    (hok : SubstOk D Δ T_d.tyVarCtx T_d αs τs Γ_d Γ)
    (hwc : (Value.adt U βs₁ σs₁).WellFormed D T_d.tyVarCtx)
    (hwp : (Value.adt U βs₂ σs₂).WellFormed D T_d.tyVarCtx)
    (j : Nat) (hj : j < (σs₁.map (Value.substDecl T_d αs τs)).length)
    (hj' : j < (σs₂.map (Value.substDecl T_d αs τs)).length) :
    (Gen.declSubArg hD hsub hok hwc hwp j hj hj').1.nodes = [] := by
  simp only [Gen.declSubArg, Gen.castRoots_nodes, Gen.nodes]

/-- **The type-argument elements a chain element contributes.**  `none` when the
    element is not a comparison of two folded ADTs — a case the chain-level
    descent has to recognise, not an error. -/
noncomputable def Gen.asAdtArg? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    {p : Variance} → {a b : Value} → (g : Gen D Δ Γ p a b) →
    Option ((T : String) ×' (αs : List (Option Lifetime)) ×' (τs : List Value) ×'
      (αs' : List (Option Lifetime)) ×' (τs' : List Value) ×'
      PLift (a = .adt T αs τs) ×' PLift (b = .adt T αs' τs') ×'
      AdtArgsG D Δ Γ p T τs τs' g.roots g.nodes g.declSize g.mass)
  | _, _, _, .base h =>
      match SubtypeVT.asAdt? h with
      | none => none
      | some w =>
          some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
            w.2.2.2.2.2.2.1,
            Gen.baseAdtArgs h w.2.2.2.2.2.1.down w.2.2.2.2.2.2.1.down
              w.2.2.2.2.2.2.2.down⟩
  | _, _, _, .subst T_d σ₀ αs αs' τs τs' hv hwf har hα hτsh hok ps =>
      match σ₀, hv, hwf, har with
      | .adt U βs σs, hv, hwf, har => by
          refine some ⟨U, βs.map (fun β => β.bind (T_d.lftArg αs)),
            σs.map (Value.substDecl T_d αs τs),
            βs.map (fun β => β.bind (T_d.lftArg αs')),
            σs.map (Value.substDecl T_d αs' τs'),
            ⟨by rw [Value.substDecl]⟩, ⟨by rw [Value.substDecl]⟩,
            { args := fun j hj hj' =>
                (Gen.substArg hv hwf hα hτsh hok ps j hj hj').1
              hdesc := fun j hj hj' => ?_
              hroots := fun j hj hj' => ?_
              hnodes := fun j hj hj' =>
                Gen.substArg_nodes_subset hv hwf har hα hτsh hok ps j hj hj' }⟩
          · have hc := (Gen.substArg hv hwf hα hτsh hok ps j hj hj').2
            have hsz := List.sizeOf_lt_of_mem
              (List.getElem_mem (show j < σs.length by simpa using hj))
            have hmass := Values.declOccW_getElem_le T_d
              (fun i => if hi : i < T_d.typeVars.length then (ps i hi).size else 0)
              σs j (by simpa using hj)
            simp only [Descends, hc.1, hc.2.1, Gen.declSize, Gen.mass,
              Value.declOccW, Value.adt.sizeOf_spec]
            omega
          · have hc := (Gen.substArg hv hwf hα hτsh hok ps j hj hj').2
            intro r hr
            rw [hc.2.2] at hr
            exact Roots.Covers.refl hr
      | _, _, _, _ => none
  | _, _, _, .declSub T_d σ_c σ_p Γ_d αs τs hD hsub hok har_c har_p hwc hwp =>
      match σ_c, σ_p, hsub, har_c, har_p, hwc, hwp with
      | .adt U₁ βs₁ σs₁, .adt U₂ βs₂ σs₂, hsub, har_c, har_p, hwc, hwp => by
          exact
            if hU : U₁ = U₂ then by
              subst hU
              refine some ⟨U₁, βs₁.map (fun β => β.bind (T_d.lftArg αs)),
                σs₁.map (Value.substDecl T_d αs τs),
                βs₂.map (fun β => β.bind (T_d.lftArg αs)),
                σs₂.map (Value.substDecl T_d αs τs),
                ⟨by rw [Value.substDecl]⟩, ⟨by rw [Value.substDecl]⟩,
                { args := fun j hj hj' =>
                    (Gen.declSubArg hD hsub hok hwc hwp j hj hj').1
                  hdesc := fun j hj hj' => ?_
                  hroots := fun j hj hj' => ?_
                  hnodes := fun j hj hj' => by
                    rw [Gen.declSubArg_nodes]; exact List.nil_subperm }⟩
              · have hc := (Gen.declSubArg hD hsub hok hwc hwp j hj hj').2
                have hsz₁ := List.sizeOf_lt_of_mem
                  (List.getElem_mem (show j < σs₁.length by simpa using hj))
                have hsz₂ := List.sizeOf_lt_of_mem
                  (List.getElem_mem (show j < σs₂.length by simpa using hj'))
                simp only [Descends, hc.1, hc.2.1, Gen.declSize, Gen.mass,
                  Value.adt.sizeOf_spec]
                omega
              · have hc := (Gen.declSubArg hD hsub hok hwc hwp j hj hj').2
                intro r hr
                rw [hc.2.2] at hr
                simp only [List.not_mem_nil] at hr
            else none
      | _, _, _, _, _, _, _ => none
  | _, _, _, .flip g => by
      exact match g.asAdtArg? with
        | none => none
        | some w =>
            some ⟨w.1, w.2.2.2.1, w.2.2.2.2.1, w.2.1, w.2.2.1,
              w.2.2.2.2.2.2.1, w.2.2.2.2.2.1, w.2.2.2.2.2.2.2.flip⟩
  | _, _, _, .both g g' => by
      exact match g.asAdtArg?, g'.asAdtArg? with
        | some w, some v => by
            have hmid : Value.adt w.1 w.2.2.2.1 w.2.2.2.2.1
                = Value.adt v.1 v.2.1 v.2.2.1 :=
              (w.2.2.2.2.2.2.1.down).symm.trans v.2.2.2.2.2.1.down
            have hstart : Value.adt v.1 v.2.2.2.1 v.2.2.2.2.1
                = Value.adt w.1 w.2.1 w.2.2.1 :=
              (v.2.2.2.2.2.2.1.down).symm.trans w.2.2.2.2.2.1.down
            have hT : v.1 = w.1 := by injection hstart
            have hτ₁' : w.2.2.2.2.1 = v.2.2.1 := by injection hmid
            have hτ₂ : v.2.2.2.2.1 = w.2.2.1 := by injection hstart
            exact some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1,
              w.2.2.2.2.2.1, w.2.2.2.2.2.2.1,
              AdtArgsG.both w.2.2.2.2.2.2.2
                (AdtArgsG.cast hT hτ₁'.symm hτ₂ v.2.2.2.2.2.2.2)⟩
        | _, _ => none

/-- **Descending a real element into an ADT's type arguments never raises the
    charge.** -/
theorem Gen.baseAdtArgs_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} {T : String} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value} (h : SubtypeVT D Δ Γ p a b) (ha : a = .adt T αs τs)
    (hb : b = .adt T αs' τs') (hnr : h.isReflB = false)
    (j : Nat) (hj : j < τs.length) (hj' : j < τs'.length) :
    ((Gen.baseAdtArgs h ha hb hnr).args j hj hj').nodes.Subperm
      (Gen.base h).nodes := by
  subst ha; subst hb
  show (Gen.base (h.descAdt.2.2.2.1 j hj hj')).nodes.Subperm _
  simp only [Gen.nodes]
  exact SubtypeVT.descAdt_nodes_subset h j hj hj'

/-- Reading a type-argument view at the reverse variance only swaps indices. -/
theorem AdtArgsG.flip_args_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T : String} {τs τs' : List Value} {rs : List (Root D Δ)}
    {ns : List DerivSkel} {s t : Nat} (w : AdtArgsG D Δ Γ p T τs τs' rs ns s t)
    (j : Nat) (hj : j < τs'.length) (hj' : j < τs.length) :
    ((AdtArgsG.flip w).args j hj hj').nodes = (w.args j hj' hj).nodes := by
  show (Gen.castVariance (Variance.reverse_compose _ _)
    (Gen.flip (w.args j hj' hj))).1.nodes = _
  rw [Gen.castVariance_nodes]
  simp only [Gen.nodes]

/-- Moving a type-argument view along equations of the arguments keeps its
    nodes. -/
theorem AdtArgsG.cast_args_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {T T₂ : String} {τs τs₂ τs' τs'₂ : List Value}
    {rs : List (Root D Δ)} {ns : List DerivSkel} {s t : Nat} (hT : T = T₂)
    (h₁ : τs = τs₂) (h₂ : τs' = τs'₂) (w : AdtArgsG D Δ Γ p T τs τs' rs ns s t)
    (j : Nat) (hj : j < τs₂.length) (hj' : j < τs'₂.length) :
    ((AdtArgsG.cast hT h₁ h₂ w).args j hj hj').nodes
      = (w.args j (h₁ ▸ hj) (h₂ ▸ hj')).nodes := by
  subst hT; subst h₁; subst h₂; rfl

/-- **Combining two directions of an invariant element adds no node.** -/
theorem AdtArgsG.both_args_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {τs τs' : List Value} {rs₁ rs₂ : List (Root D Δ)}
    {ns₁ ns₂ : List DerivSkel} {s₁ t₁ s₂ t₂ : Nat}
    (w : AdtArgsG D Δ Γ .covariant T τs τs' rs₁ ns₁ s₁ t₁)
    (v : AdtArgsG D Δ Γ .covariant T τs' τs rs₂ ns₂ s₂ t₂)
    (j : Nat) (hj : j < τs.length) (hj' : j < τs'.length) :
    ((AdtArgsG.both w v).args j hj hj').nodes.Subperm
      ((w.args j hj hj').nodes ++ (v.args j hj' hj).nodes) := by
  show (Gen.toInvariant (w.args j hj hj') (v.args j hj' hj)
    (w.hdesc j hj hj') (v.hdesc j hj' hj)).1.nodes.Subperm _
  exact Gen.toInvariant_nodes_subset _ _ _ _

/-- **The `comp₁` gate at the element level: `Gen.asAdtArg?` never raises the
    charge.**  A pure projection of the carried `hnodes` field — the result
    `AdtArgsG`'s node bound is, by its type, exactly `g.nodes`, so no case
    analysis on (and no unfolding of) `Gen.asAdtArg?` is needed. -/
theorem Gen.asAdtArg?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) :
    ∀ w ∈ g.asAdtArg?, ∀ j hj hj',
      (w.2.2.2.2.2.2.2.args j hj hj').nodes.Subperm g.nodes := by
  intro w _ j hj hj'
  exact w.2.2.2.2.2.2.2.hnodes j hj hj'

/-- **The lengths and lifetime premises an ADT element carries**, read off its
    denotation.  `LftComp` and the two length equalities are `Prop`s, so
    materialising the element here costs the measure nothing — which is what
    saves the type-argument view from threading the lifetime premises through
    all five constructors. -/
theorem Gen.adtLengthsLft {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (g : Gen D Δ Γ p a b) {T : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (ha : a = .adt T αs τs) (hb : b = .adt T αs' τs') :
    αs.length = αs'.length ∧ τs.length = τs'.length ∧
      ∀ i (hi : i < αs.length) (hi' : i < αs'.length),
        LftComp Γ (p.compose ((D.lookup T).lftVariance i)) αs[i] αs'[i] := by
  subst ha; subst hb
  exact ⟨g.denote.descAdt.1, g.denote.descAdt.2.2.1, g.denote.descAdt.2.1⟩

/-- The type-argument chains an ADT header chain yields, together with the
    lifetime premises `Subtype-Adt` needs to be rebuilt. -/
structure AdtArgsChain (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (p : Variance)
    (T : String) (αs αs' : List (Option Lifetime)) (τs τs' : List Value)
    (rs : List (Root D Δ)) (ns : List DerivSkel) (s t : Nat) : Type where
  /-- The lifetime lists keep their length along the chain. -/
  hlenα : αs.length = αs'.length
  /-- …and so do the type-argument lists. -/
  hlenτ : τs.length = τs'.length
  /-- The composed lifetime premises, chained by `LftComp.trans`. -/
  hα : ∀ i (hi : i < αs.length) (hi' : i < αs'.length),
    LftComp Γ (p.compose ((D.lookup T).lftVariance i)) αs[i] αs'[i]
  /-- One chain per type argument, at the composed variance. -/
  args : ∀ j (hj : j < τs.length) (hj' : j < τs'.length),
    GenChain D Δ Γ (p.compose ((D.lookup T).tyVarVariance j)) τs[j] τs'[j]
  /-- The `comp₂`/`comp₃` half of `Descends`, with a dummy first component. -/
  hdesc : ∀ j (hj : j < τs.length) (hj' : j < τs'.length),
    Descends (0, (args j hj hj').decl, (args j hj hj').mass) (0, s, t)
  /-- …and what stands in for the first component. -/
  hroots : ∀ j (hj : j < τs.length) (hj' : j < τs'.length),
    ∀ r ∈ (args j hj hj').roots, Roots.Covers rs r
  /-- **The node-set analogue of `hroots`** at the chain level: each argument
      chain's ADT-unfolding nodes are among `ns` (the parent chain's `nodes`). -/
  hnodes : ∀ j (hj : j < τs.length) (hj' : j < τs'.length),
    (args j hj hj').nodes.Subperm ns

/-- Moving a type-argument chain view along equations of its left-hand
    arguments — what identifies two adjacent elements' views of the value
    between them. -/
def AdtArgsChain.cast {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {T T₂ : String} {αs αs₂ αs' : List (Option Lifetime)}
    {τs τs₂ τs' : List Value} {rs : List (Root D Δ)} {ns : List DerivSkel}
    {s t : Nat} (hT : T = T₂) (hα : αs = αs₂) (hτ : τs = τs₂)
    (w : AdtArgsChain D Δ Γ p T αs αs' τs τs' rs ns s t) :
    AdtArgsChain D Δ Γ p T₂ αs₂ αs' τs₂ τs' rs ns s t := by
  subst hT; subst hα; subst hτ; exact w

/-- **The type-argument chains.**  One per type argument, glued exactly as the
    header chain is: the value between two elements is discovered twice, and the
    two discoveries are identified by injecting the equation they share.

    `comp₁` does not appear, and may not — see the section header. -/
noncomputable def GenChain.asAdtArg? {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} : {a b : Value} → (c : GenChain D Δ Γ p a b) →
    Option ((T : String) ×' (αs : List (Option Lifetime)) ×' (τs : List Value) ×'
      (αs' : List (Option Lifetime)) ×' (τs' : List Value) ×'
      PLift (a = .adt T αs τs) ×' PLift (b = .adt T αs' τs') ×'
      AdtArgsChain D Δ Γ p T αs αs' τs τs' c.roots c.nodes c.decl c.mass)
  | _, _, .single g => by
      exact match g.asAdtArg? with
        | none => none
        | some w =>
            some ⟨w.1, w.2.1, w.2.2.1, w.2.2.2.1, w.2.2.2.2.1, w.2.2.2.2.2.1,
              w.2.2.2.2.2.2.1,
              { hlenα := (g.adtLengthsLft w.2.2.2.2.2.1.down
                  w.2.2.2.2.2.2.1.down).1
                hlenτ := (g.adtLengthsLft w.2.2.2.2.2.1.down
                  w.2.2.2.2.2.2.1.down).2.1
                hα := (g.adtLengthsLft w.2.2.2.2.2.1.down
                  w.2.2.2.2.2.2.1.down).2.2
                args := fun j hj hj' => .single (w.2.2.2.2.2.2.2.args j hj hj')
                hdesc := fun j hj hj' => w.2.2.2.2.2.2.2.hdesc j hj hj'
                hroots := fun j hj hj' => w.2.2.2.2.2.2.2.hroots j hj hj'
                hnodes := fun j hj hj' => by
                  show (GenChain.single
                    (w.2.2.2.2.2.2.2.args j hj hj')).nodes.Subperm _
                  simp only [GenChain.nodes]
                  exact w.2.2.2.2.2.2.2.hnodes j hj hj' }⟩
  | _, _, .cons g c => by
      exact match g.asAdtArg?, GenChain.asAdtArg? c with
        | some w, some v => by
            have hmid : Value.adt w.1 w.2.2.2.1 w.2.2.2.2.1
                = Value.adt v.1 v.2.1 v.2.2.1 :=
              (w.2.2.2.2.2.2.1.down).symm.trans v.2.2.2.2.2.1.down
            have hT : w.1 = v.1 := by injection hmid
            have hαm : w.2.2.2.1 = v.2.1 := by injection hmid
            have hτm : w.2.2.2.2.1 = v.2.2.1 := by injection hmid
            have hg := g.adtLengthsLft w.2.2.2.2.2.1.down w.2.2.2.2.2.2.1.down
            have v' := AdtArgsChain.cast hT.symm hαm.symm hτm.symm
              v.2.2.2.2.2.2.2
            refine some ⟨w.1, w.2.1, w.2.2.1, v.2.2.2.1, v.2.2.2.2.1,
              w.2.2.2.2.2.1, ⟨by rw [hT]; exact v.2.2.2.2.2.2.1.down⟩,
              { hlenα := hg.1.trans v'.hlenα
                hlenτ := hg.2.1.trans v'.hlenτ
                hα := fun i hi hi' =>
                  LftComp.trans (hg.2.2 i hi (by omega))
                    (v'.hα i (by omega) hi')
                args := fun j hj hj' =>
                  .cons (w.2.2.2.2.2.2.2.args j hj (by omega))
                    (v'.args j (by omega) hj')
                hdesc := fun j hj hj' => ?_
                hroots := fun j hj hj' => ?_
                hnodes := fun j hj hj' => by
                  show (GenChain.cons (w.2.2.2.2.2.2.2.args j hj (by omega))
                    (v'.args j (by omega) hj')).nodes.Subperm _
                  simp only [GenChain.nodes]
                  exact append_subperm_append
                    (w.2.2.2.2.2.2.2.hnodes j hj
                      (show j < w.2.2.2.2.1.length by omega))
                    (v'.hnodes j (show j < w.2.2.2.2.1.length by omega) hj') }⟩
            · have h₁ := w.2.2.2.2.2.2.2.hdesc j hj
                (show j < w.2.2.2.2.1.length by omega)
              have h₂ := v'.hdesc j (show j < w.2.2.2.2.1.length by omega) hj'
              simp only [Descends, GenChain.decl, GenChain.mass] at h₁ h₂ ⊢
              omega
            · refine GenChain.covers_cons ?_ ?_
              · exact w.2.2.2.2.2.2.2.hroots j hj
                  (show j < w.2.2.2.2.1.length by omega)
              · exact v'.hroots j (show j < w.2.2.2.2.1.length by omega) hj'
        | _, _ => none

/-- **The `comp₁` gate at the chain level: `GenChain.asAdtArg?` never raises the
    charge.**  As at the element level, a pure projection of `AdtArgsChain`'s
    carried `hnodes`, whose node bound is by construction `c.nodes`. -/
theorem GenChain.asAdtArg?_nodes_subset {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {p : Variance} {a b : Value} (c : GenChain D Δ Γ p a b) :
    ∀ w ∈ c.asAdtArg?, ∀ j hj hj',
      (w.2.2.2.2.2.2.2.args j hj hj').nodes.Subperm c.nodes := by
  intro w _ j hj hj'
  exact w.2.2.2.2.2.2.2.hnodes j hj hj'

/-! ## Block birth

The step the whole measure was designed for.  A `Subtype-Adt` element of an ADT
chain contributes, to the chain for field `k`, not a sub-derivation but a
**substitution block** over the declared field type — because
`TypeDecl.fieldTypes n αs τs = (T_d.ctor n).fields.map (Value.substDecl T_d αs τs)`,
so the two field types being compared *are* one declared type at two
instantiations, which is exactly what `Gen.subst` denotes.

`comp₂` and `comp₃` both jump here — the declared type appears, and so does the
premise mass it can consume — and `comp₁` pays for it: the chain consumes the
`Subtype-Adt-Struct` or `Subtype-Cons-Adt` node that unfolded the ADT
(`npromo_adtStruct_lt`, `npromo_consAdt_lt`), while `Subtype-Adt` itself is
neutral (`npromo_adt_args`).

The block is built at **`covariant`**: `TypeDecl.WfVarianceCond` checks declared
field types at that polarity only.  A chain at another polarity gets it through
`Gen.flip` (contravariant) or `Gen.both` (invariant); see §43 of
`reports/report-main-subtype-trans-height-bound.md`. -/

/-- **Block birth, at `covariant`.**  The `k`-th field comparison an ADT header
    yields, as a substitution block over the declared field type, with the
    header's own type-argument premises. -/
noncomputable def Gen.fieldBlock {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hvar : T_d.WfVarianceCond D) (hctors : T_d.WellFormedCtors D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))
    (n k : Nat) (hn : n < T_d.constructors.length)
    (hk : k < (T_d.ctor n).fields.length) :
    { g : Gen D Δ Γ .covariant
        (((T_d.ctor n).fields[k]).substDecl T_d αs τs)
        (((T_d.ctor n).fields[k]).substDecl T_d αs' τs') //
      g.npromoAt = sumUpTo T_d.typeVars.length
        fun i hi => (ps i hi).npromoAt .covariant } := by
  have hmem := TypeDecl.ctor_mem hn
  have hwf := hctors _ hmem k hk
  exact ⟨.subst T_d ((T_d.ctor n).fields[k]) αs αs' τs τs'
    (hvar _ hmem _ (List.getElem_mem hk)) hwf (Value.WellFormed.arityOk hwf)
    hα hτsh hok ps, rfl⟩

/-- Moving a comparison's endpoints along equations, keeping its measure. -/
def SubtypeVT.castEnds {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v : Variance}
    {x x' y y' : Value} (hx : x = x') (hy : y = y') (h : SubtypeVT D Δ Γ v x y) :
    { h' : SubtypeVT D Δ Γ v x' y' //
      h'.npromo = h.npromo ∧ h'.size = h.size } := by
  subst hx; subst hy; exact ⟨h, rfl, rfl⟩

/-- `SubtypeVT.castEnds` with the two components a *block birth* needs as well:
    the node list and the root list.  Both are read off the derivation alone, so
    moving the endpoints along equations leaves them literally unchanged; the
    separate declaration exists only so that `SubtypeVT.castEnds`'s own
    projections keep their indices at the sites that already use them. -/
def SubtypeVT.castEndsFull {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {v : Variance} {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (h : SubtypeVT D Δ Γ v x y) :
    { h' : SubtypeVT D Δ Γ v x' y' //
      h'.npromo = h.npromo ∧ h'.size = h.size ∧ h'.nodes = h.nodes ∧
        Root.ofV h' = Root.ofV h } := by
  subst hx; subst hy; exact ⟨h, rfl, rfl, rfl, rfl⟩

/-- **Reading an ADT node's premises in the form a block expects.**
    `Subtype-Adt` states its type-argument premises *positionally* (`τs[j]`),
    while `Value.substDeclT` and `Gen.subst` read them *by binder name*.  Under
    distinct binder names — part of `TypeDecl.Consistent` — the two agree
    (`TypeDecl.tyArg_getElem`), and the derivations are literally the same, so
    the charge is unchanged. -/
noncomputable def TypeDecl.premiseByName {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {T_d : TypeDecl} {τs τs' : List Value}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    (hlen : T_d.typeVars.length = τs.length)
    (hlen' : T_d.typeVars.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length) (hj' : j < τs'.length),
      SubtypeVT D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (i : Nat) (hi : i < T_d.typeVars.length) :
    { h : SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))) //
      h.npromo = (hτ i (by omega) (by omega)).npromo ∧
        h.nodes = (hτ i (by omega) (by omega)).nodes ∧
        Root.ofV h = Root.ofV (hτ i (by omega) (by omega)) } := by
  have hname : T_d.tyVarName i = (T_d.typeVars[i]).name := by
    simp only [TypeDecl.tyVarName, List.getElem?_eq_getElem hi, Option.map_some,
      Option.getD_some]
  have e₀ : τs[i]'(by omega) =
      (T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)) := by
    rw [hname, TypeDecl.tyArg_getElem hnd hi,
      List.getElem?_eq_getElem (show i < τs.length by omega), Option.getD_some]
  have e₁ : τs'[i]'(by omega) =
      (T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)) := by
    rw [hname, TypeDecl.tyArg_getElem hnd hi,
      List.getElem?_eq_getElem (show i < τs'.length by omega), Option.getD_some]
  have w := SubtypeVT.castEndsFull e₀ e₁ (hτ i (by omega) (by omega))
  exact ⟨w.1, w.2.1, w.2.2.2⟩

/-- The whole family, with the charges, node lists and root lists unchanged. -/
noncomputable def TypeDecl.premisesByName {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {T_d : TypeDecl} {τs τs' : List Value}
    (hnd : (T_d.typeVars.map TyVarBinder.name).Nodup)
    (hlen : T_d.typeVars.length = τs.length)
    (hlen' : T_d.typeVars.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length) (hj' : j < τs'.length),
      SubtypeVT D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) :
    { ps : ∀ i, i < T_d.typeVars.length →
        SubtypeVT D Δ Γ (T_d.tyVarVariance i)
          ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
          ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))) //
      ∀ i (hi : i < T_d.typeVars.length),
        (ps i hi).npromo = (hτ i (by omega) (by omega)).npromo ∧
          (ps i hi).nodes = (hτ i (by omega) (by omega)).nodes ∧
          Root.ofV (ps i hi) = Root.ofV (hτ i (by omega) (by omega)) } :=
  ⟨fun i hi => (TypeDecl.premiseByName hnd hlen hlen' hτ i hi).1,
    fun i hi => (TypeDecl.premiseByName hnd hlen hlen' hτ i hi).2⟩

/-- **The newborn block costs no more than the node it came from.**  This is the
    inequality the whole measure rests on: a block hands out the covariant halves
    of the premises it carries, and those premises *are* the `Subtype-Adt` node's,
    so `comp₁` does not rise when a block is born.  What pays for the jump in
    `comp₂` and `comp₃` is the ADT-unfolding node the chain consumes elsewhere. -/
theorem Gen.fieldBlock_npromoAt_le {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {τs τs' : List Value}
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
    (sumUpTo T_d.typeVars.length fun i hi => (ps i hi).npromoAt .covariant) ≤
      sumUpTo T_d.typeVars.length fun i hi => (ps i hi).npromo :=
  sumUpTo_le fun i hi => (ps i hi).npromoAt_le .covariant

/-- **The newborn block holds exactly the premise family's roots.**  A block is a
    `Gen.subst`, and `Gen.roots` reads a `subst` off its `ps` — the family is
    handed through unchanged, which is the whole content of "a block is born
    free". -/
theorem Gen.fieldBlock_roots {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hvar : T_d.WfVarianceCond D) (hctors : T_d.WellFormedCtors D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))
    (n k : Nat) (hn : n < T_d.constructors.length)
    (hk : k < (T_d.ctor n).fields.length) :
    (Gen.fieldBlock hvar hctors hα hτsh hok ps n k hn hk).1.roots =
      Roots.ofFamL T_d.typeVars.length fun i hi => Root.ofV (ps i hi) := rfl

/-- …and exactly the premise family's ADT-unfolding nodes, for the same
    reason. -/
theorem Gen.fieldBlock_nodes {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hvar : T_d.WfVarianceCond D) (hctors : T_d.WellFormedCtors D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))
    (n k : Nat) (hn : n < T_d.constructors.length)
    (hk : k < (T_d.ctor n).fields.length) :
    (Gen.fieldBlock hvar hctors hα hτsh hok ps n k hn hk).1.nodes =
      flatMapUpTo T_d.typeVars.length fun i hi => (ps i hi).nodes := rfl

/-- Reading the `k`-th instantiated declared field type as a substitution. -/
theorem TypeDecl.fieldTypes_getElem (T_d : TypeDecl) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List Value) (k : Nat)
    (hk : k < (T_d.ctor n).fields.length) :
    (T_d.fieldTypes n αs τs)[k]'(by simpa [TypeDecl.fieldTypes] using hk) =
      ((T_d.ctor n).fields[k]).substDecl T_d αs τs := by
  simp [TypeDecl.fieldTypes]

end BorrowCheck.BC
