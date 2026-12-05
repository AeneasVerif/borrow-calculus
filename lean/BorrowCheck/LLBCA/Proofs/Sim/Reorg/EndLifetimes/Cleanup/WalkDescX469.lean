module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.EscSite438
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.ResGood504

/-!
# The refined field descent across crossed reservations (round m469B, R4d)

`reports/bc3-wB-m469.md`; plan `reports/bc3-wI-m457.md` item 1b (round R4d); predecessors
`Cleanup/WalkDesc404.lean` (`wdesc_m404B`, B-ST) and `Cleanup/EscSite438.lean` (ESC-WRAP's split).

`wdesc_m404B` carries the `StructAtD` image of the declared field type along the descent and drops
it (`Value.ResMis_m404B`) below every node holding a live reservation that the derivation crosses
by Subtype-ReservedLoan-Left or peels by Subtype-ReservedLoan-Right. The refined descent
`wdescX_m469B` keeps, at every reached node and every stop, one of three images
(`WDImgX_m469B`):

* the intact image (`WDImgI_m469B`, B-ST's) **and no live reservation strictly above**
  (`Value.ResFreeAbove_m469B`);
* an **exposed crossing** (`WDCross_m469B`): a live reservation strictly above, crossed by
  Subtype-ReservedLoan-Left with an intact image there — the data of an activation site
  (`Value.SiteActB_m469B`, `Value.SiteAct`'s body) up to type-level peels; or
* a **reserved type in the image** (`WDResTy_m469B`): at a node holding a live reservation strictly
  above, the intact image is a reserved-loan or reserved-borrow type (crossings by Refl or
  Subtype-ReservedLoan congruence, and Subtype-ReservedLoan-Right at a holder).

`WDCross_m469B.site_m469B` turns an exposed crossing into an activation site strictly above, or a
reserved type. The activation-site descent `arlDescX_m469B` (the refined descent, then the
reservation's own typing inverted with its peels recorded, `ArlLeafX_m469B`) stops with that image
(`ArlEscX_m469B`), and `ArlEscX_m469B.split_m469B` refines ESC-WRAP's case split
(`ArlEsc_m329A.split_m438B`): a stop above a crossed live reservation (m438B's (iii-H)) has no
intact image with no reservation above, so it is an activation site strictly above the site (refuted
by the site's outermost clause, the premise `hnoAct`) or a reserved type in the image; so are a
RightForget stop strictly above without an exact image (m404B's (i) above) and a reserved-loan
target at the reservation ((ii)). The residue `ArlEscRes_m469B` keeps (i) at the reservation, (iii-C)
and the reserved-type image `Value.ResTyImg_m469B`.

Round m519A (`reports/bc3-wA-m519.md`, holder above): the descent's outcome carries a path component
`WDGood_m519A` (the declared field type's reserved-loan dead clauses are inherited by the target), so
the reserved-loan stop at the end node below a holder is `ArlEscN_m504B` too (E-ROUTE), and the split's
other stops with a reserved type strictly above are `ArlAboveRes_m519A` / `ArlEscAtH_m519A`.

Proof-only; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### The refined image -/

/-- Proof-only (round m469B): **the intact image** of `t'` reached at `P` from the type `t` of `v`
    (`WDImg_m404B`'s first disjunct): at the node itself a peel of `t`; below it a peel of some
    `StructAtD` image of `t` at `P`. -/
def WDImgI_m469B (D : BC.DeclCtx) (v : Value) (t : BC.Ty) (P : PathElems) (t' : BC.Ty) : Prop :=
  (P = [] → BC.Ty.TPeel_m404B t t') ∧
    (P ≠ [] → ∃ X, Value.StructAtD D true v t P X ∧ BC.Ty.TPeel_m404B X t')

/-- Proof-only (round m469B): no live reservation `RL(true)` at a strict prefix of `P`. -/
def Value.ResFreeAbove_m469B (v : Value) (P : PathElems) : Prop :=
  ∀ (P₀ : PathElems) (e : PathElem) (P₀' : PathElems) (M : Value),
    P = P₀ ++ e :: P₀' → Read v P₀ M → ¬ M.IsLiveRes

/-- Proof-only (round m469B): a reserved-loan or reserved-borrow type. -/
def BC.Ty.IsResTy_m469B : BC.Ty → Prop
  | .resLoan .. => True
  | .resBorrow .. => True
  | _ => False

/-- Proof-only (round m469B): **a reserved type in the image at a holder strictly above `P`**: a node
    holding a live reservation at a strict prefix `P₀`, at which the intact image of `t` is a
    reserved-loan or reserved-borrow type. -/
def WDResTy_m469B (D : BC.DeclCtx) (v : Value) (t : BC.Ty) (P : PathElems) : Prop :=
  ∃ (P₀ : PathElems) (e : PathElem) (P₀' : PathElems) (M : Value) (Y : BC.Ty),
    P = P₀ ++ e :: P₀' ∧ Read v P₀ M ∧ M.HoldsLiveRes ∧ WDImgI_m469B D v t P₀ Y ∧
      BC.Ty.IsResTy_m469B Y

/-- Proof-only (round m469B): **a reserved type in the image at a node of `P`** (at a prefix,
    the end node included): the exotic residue — the declared field type carries a reserved-loan or
    reserved-borrow type at a node of the path (reachable only through a type argument of the fold
    instantiated by a reserved type; BC's `Ty.WellFormed` does not exclude it). -/
def Value.ResTyImg_m469B (D : BC.DeclCtx) (v : Value) (t : BC.Ty) (P : PathElems) : Prop :=
  ∃ (P₀ S : PathElems) (Y : BC.Ty), P = P₀ ++ S ∧ WDImgI_m469B D v t P₀ Y ∧
    BC.Ty.IsResTy_m469B Y

/-- Proof-only (round m469B): `Value.SiteAct`'s body over a BC type-variable context (an activation
    site at `Q`: the live reservation read there, its `StructAtD` image `τQ`, the guard at
    `filterLe α ΑQ` and the flipped view below `τQ`). `Value.SiteAct D Δ Γh f τ Q` unfolds to
    `Value.SiteActB_m469B D Δ.toBC Γh f τ Q`. -/
def Value.SiteActB_m469B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γh : BC.LftCtx) (f : Value)
    (τ : BC.Ty) (Q : PathElems) : Prop :=
  ∃ (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime) (τ_p : BC.Ty)
      (v_c : Value) (vis : Bool) (β₀ : Lifetime) (β : Option Lifetime) (τ_f : BC.Ty)
      (τs_l : List BC.Ty) (τQ e : BC.Ty) (ΑQ : BC.LftSet),
    Value.StructAtD D true f τ Q τQ ∧
    Read f Q (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) ∧
    BC.Subtype D Δ Γh (BC.LftSet.filterLe Γh α ΑQ) v_c.toBC e ∧
    BC.Forgettable D Δ Γh ∅ false (.mutBorrow none τ_p e) ∧
    BC.SubtypeTF D Δ Γh ΑQ (.mutLoan β (latestFuture τ_f τs_l)) τQ

/-- Proof-only (round m469B): **an exposed crossing above `P`**: a live reservation at a strict
    prefix `P₀` (the path continuing into its content), crossed by Subtype-ReservedLoan-Left at the
    index `ΑQ`, with the intact image `τQ` of `t` there (up to type-level peels): its guard
    `v_c ≤ e` at `filterLe α ΑQ`, `&∅ mut (τ_p | e)` forgettable, and the continuation
    `mut_loan β F ≤ τQ`. -/
def WDCross_m469B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value) (t : BC.Ty)
    (P : PathElems) : Prop :=
  ∃ (P₀ P₁ : PathElems) (ℓ : LoanId) (α₀ β₀ : Lifetime) (α β : Option Lifetime) (τ_p τ_f : BC.Ty)
    (v_c : Value) (vis : Bool) (τs_l : List BC.Ty) (τQ e : BC.Ty) (ΑQ : BC.LftSet),
    P = P₀ ++ .loan :: P₁ ∧ Read v P₀ (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) ∧
    WDImgI_m469B D v t P₀ τQ ∧
    BC.Subtype D Δ Γ (BC.LftSet.filterLe Γ α ΑQ) v_c.toBC e ∧
    BC.Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e) ∧
    BC.SubtypeTF D Δ Γ ΑQ (.mutLoan β (latestFuture τ_f τs_l)) τQ

/-- Proof-only (round m469B): **the refined image** of `t'` reached at `P`: intact with no live
    reservation strictly above, an exposed crossing above, or a reserved type in the image at a
    holder above. -/
def WDImgX_m469B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value) (t : BC.Ty)
    (P : PathElems) (t' : BC.Ty) : Prop :=
  (WDImgI_m469B D v t P t' ∧ v.ResFreeAbove_m469B P) ∨ WDCross_m469B D Δ Γ v t P ∨
    WDResTy_m469B D v t P

/-- Proof-only (round m519A): **the path component of the refined descent**: the reserved-loan dead
    clauses of the declared field type `t` are inherited by the descent's current target `t₁`
    (`BC.Ty.ResGood_m504B`). Every congruence / Refl / target-side peel step of the descent is a
    transparent-path step (`BC.Ty.GPath_m256A`); at a Subtype-ReservedLoan-Left crossing the guard
    `e` is res-good outright (it is forgettable inside `&∅ mut (τ_p | e)`). -/
def WDGood_m519A (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (t t₁ : BC.Ty) : Prop :=
  BC.Ty.ResGood_m504B D Δ Γ t → BC.Ty.ResGood_m504B D Δ Γ t₁

/-- Proof-only (round m469B): **the refined descent's outcome** (`WDRes_m404B` with the refined
    image `WDImgX_m469B`). Round m519A: with the path component `WDGood_m519A` of the target. -/
def WDResX_m469B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value) (P : PathElems)
    (A : BC.LftSet) (t : BC.Ty) : Prop :=
  (∃ (N : Value) (t' : BC.Ty) (A' : BC.LftSet), Read v P N ∧ BC.SubtypeTF D Δ Γ A' N.toBC t' ∧
    WDImgX_m469B D Δ Γ v t P t' ∧ WDGood_m519A D Δ Γ t t' ∧
    ∀ u v', BC.SubtypeTF D Δ Γ A' u.toBC t' → Write v P u v' → BC.SubtypeTF D Δ Γ A v'.toBC t) ∨
  (∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (N : Value) (A₁ : BC.LftSet) (t₁ : BC.Ty),
    P = P₁ ++ e :: P₂ ∧ Read v P₁ N ∧ BC.SubtypeTF D Δ Γ A₁ N.toBC t₁ ∧
    WDImgX_m469B D Δ Γ v t P₁ t₁ ∧ WDGood_m519A D Δ Γ t t₁ ∧
    (∀ u v', BC.SubtypeTF D Δ Γ A₁ u.toBC t₁ → Write v P₁ u v' →
      BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
    ArlEscRule_m329A D Δ Γ A₁ N.toBC t₁ (e :: P₂))

/-! ### The path component -/

section Good

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}

/-- The path component at the node itself. -/
theorem WDGood_m519A.refl_m519A {t : BC.Ty} : WDGood_m519A D Δ Γ t t := fun h => h

/-- The path component along a transparent path of the target. -/
theorem WDGood_m519A.step_m519A {t t' : BC.Ty} {Q : BC.PathElems}
    (hp : BC.Ty.GPath_m256A D (fun g => ¬ BC.LftDead Γ g) t Q t') : WDGood_m519A D Δ Γ t t' :=
  fun h => h.along hp

/-- The path component composes. -/
theorem WDGood_m519A.trans_m519A {t t' t'' : BC.Ty} (h₁ : WDGood_m519A D Δ Γ t t')
    (h₂ : WDGood_m519A D Δ Γ t' t'') : WDGood_m519A D Δ Γ t t'' := fun h => h₂ (h₁ h)

end Good

/-- A target-side peel is a transparent path (with the empty path) (round m504B; moved here from
    `Cleanup/ERoute504.lean` in round m519A). -/
theorem BC.Ty.TPeel_m404B.gpath_m504B {D : BC.DeclCtx} {ok : Option Lifetime → Prop} :
    ∀ {X t : BC.Ty}, BC.Ty.TPeel_m404B X t → BC.Ty.GPath_m256A D ok X [] t
  | _, _, .refl => .nil
  | _, _, .mutLoan h => .mutLoan h.gpath_m504B
  | _, _, .shrLoan h => .shrLoan h.gpath_m504B
  | _, _, .resLoan h => .resLoan h.gpath_m504B
  | _, _, .resBorrow h => .resBorrow h.gpath_m504B

/-! ### The images -/

section Img

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}

/-- The intact image at the node itself. -/
theorem WDImgI_m469B.nil_m469B {v : Value} {t : BC.Ty} : WDImgI_m469B D v t [] t :=
  ⟨fun _ => .refl, fun h => absurd rfl h⟩

/-- No reservation strictly above the node itself. -/
theorem Value.ResFreeAbove_m469B.nil_m469B {v : Value} : v.ResFreeAbove_m469B [] := by
  intro P₀ e P₀' M h
  simp at h

/-- The refined image at the node itself. -/
theorem WDImgX_m469B.nil_m469B {v : Value} {t : BC.Ty} : WDImgX_m469B D Δ Γ v t [] t :=
  .inl ⟨.nil_m469B, .nil_m469B⟩

/-- The intact image extends along a peel of its target. -/
theorem WDImgI_m469B.peel_m469B {v : Value} {t : BC.Ty} {P : PathElems} {t' t'' : BC.Ty}
    (h : WDImgI_m469B D v t P t') (hp : BC.Ty.TPeel_m404B t' t'') : WDImgI_m469B D v t P t'' := by
  refine ⟨fun hP => (h.1 hP).trans_m404B hp, fun hP => ?_⟩
  obtain ⟨X, hX, hX'⟩ := h.2 hP
  exact ⟨X, hX, hX'.trans_m404B hp⟩

/-- The refined image extends along a peel of its target. -/
theorem WDImgX_m469B.peel_m469B {v : Value} {t : BC.Ty} {P : PathElems} {t' t'' : BC.Ty}
    (h : WDImgX_m469B D Δ Γ v t P t') (hp : BC.Ty.TPeel_m404B t' t'') :
    WDImgX_m469B D Δ Γ v t P t'' := by
  rcases h with ⟨hI, hrf⟩ | hc | hr
  · exact .inl ⟨hI.peel_m469B hp, hrf⟩
  · exact .inr (.inl hc)
  · exact .inr (.inr hr)

/-- A reserved type at a holder strictly above is a reserved type at a node of the path. -/
theorem WDResTy_m469B.img_m469B {v : Value} {t : BC.Ty} {P : PathElems}
    (h : WDResTy_m469B D v t P) (S : PathElems) : Value.ResTyImg_m469B D v t (P ++ S) := by
  obtain ⟨P₀, e, P₀', M, Y, rfl, -, -, hI, hY⟩ := h
  exact ⟨P₀, e :: P₀' ++ S, Y, by simp, hI, hY⟩

/-- Proof-only (round m504B): **a reserved type in the image at a node STRICTLY above the end of `P`**
    (`Value.ResTyImg_m469B` with a non-empty rest): a holder of a live reservation above, or a stop
    strictly above whose peel chain crosses a reserved layer. -/
def Value.ResTyAbove_m504B (D : BC.DeclCtx) (v : Value) (t : BC.Ty) (P : PathElems) : Prop :=
  ∃ (P₀ S : PathElems) (Y : BC.Ty), P = P₀ ++ S ∧ S ≠ [] ∧ WDImgI_m469B D v t P₀ Y ∧
    BC.Ty.IsResTy_m469B Y

/-- A reserved type strictly above is a reserved type in the image (round m504B). -/
theorem Value.ResTyAbove_m504B.img_m504B {v : Value} {t : BC.Ty} {P : PathElems}
    (h : Value.ResTyAbove_m504B D v t P) : Value.ResTyImg_m469B D v t P := by
  obtain ⟨P₀, S, Y, hP, -, hI, hY⟩ := h
  exact ⟨P₀, S, Y, hP, hI, hY⟩

/-- The holder's reserved type is strictly above every path below it (round m504B). -/
theorem WDResTy_m469B.above_m504B {v : Value} {t : BC.Ty} {P : PathElems}
    (h : WDResTy_m469B D v t P) (S : PathElems) : Value.ResTyAbove_m504B D v t (P ++ S) := by
  obtain ⟨P₀, e, P₀', M, Y, rfl, -, -, hI, hY⟩ := h
  exact ⟨P₀, e :: P₀' ++ S, Y, by simp, by simp, hI, hY⟩

/-- **The holder itself**: below a node holding a live reservation whose type is reserved, every
    path has a reserved type in its image. -/
theorem WDResTy_m469B.here_m469B {v : Value} {t : BC.Ty} {Q : PathElems} (hQ : Q ≠ [])
    (hn : v.HoldsLiveRes) (ht : BC.Ty.IsResTy_m469B t) : WDResTy_m469B D v t Q := by
  obtain ⟨e, Q', rfl⟩ := List.exists_cons_of_ne_nil hQ
  exact ⟨[], e, Q', v, t, rfl, .base rfl rfl, hn, .nil_m469B, ht⟩

/-- **Peels against `StructAtD`**: a peel is a `StructAtD` step at the empty path at any node, or
    passes a reserved type. -/
theorem BC.Ty.TPeel_m404B.sadOrRes_m469B :
    ∀ {X Y : BC.Ty}, BC.Ty.TPeel_m404B X Y →
      (∀ N : Value, Value.StructAtD D true N X [] Y) ∨
        ∃ Z, BC.Ty.TPeel_m404B X Z ∧ BC.Ty.IsResTy_m469B Z
  | _, _, .refl => .inl fun _ => .nil
  | _, _, .mutLoan h => (BC.Ty.TPeel_m404B.sadOrRes_m469B h).imp
      (fun h' N => .tyMutLoan rfl (h' N)) fun ⟨Z, hZ, hr⟩ => ⟨Z, .mutLoan hZ, hr⟩
  | _, _, .shrLoan h => (BC.Ty.TPeel_m404B.sadOrRes_m469B h).imp
      (fun h' N => .tyShrLoan rfl (h' N)) fun ⟨Z, hZ, hr⟩ => ⟨Z, .shrLoan hZ, hr⟩
  | _, _, .resLoan _ => .inr ⟨_, .refl, trivial⟩
  | _, _, .resBorrow _ => .inr ⟨_, .refl, trivial⟩

/-- **The intact image is a `StructAtD` image**, unless it passes a reserved type. -/
theorem WDImgI_m469B.sad_m469B {v : Value} {t : BC.Ty} {P : PathElems} {Y : BC.Ty}
    (h : WDImgI_m469B D v t P Y) :
    Value.StructAtD D true v t P Y ∨ ∃ Z, WDImgI_m469B D v t P Z ∧ BC.Ty.IsResTy_m469B Z := by
  by_cases hP : P = []
  · subst hP
    rcases (h.1 rfl).sadOrRes_m469B (D := D) with h' | ⟨Z, hZ, hr⟩
    · exact .inl (h' v)
    · exact .inr ⟨Z, ⟨fun _ => hZ, fun h => absurd rfl h⟩, hr⟩
  · obtain ⟨X, hX, hp⟩ := h.2 hP
    rcases hp.sadOrRes_m469B (D := D) with h' | ⟨Z, hZ, hr⟩
    · refine .inl (hX.endExt_m404B (fun N _ => h' N) fun A hA => ?_)
      subst hA
      exact hp.of_bot_m404B
    · exact .inr ⟨Z, ⟨fun h => absurd h hP, fun _ => ⟨X, hX, hZ⟩⟩, hr⟩

/-- **An exposed crossing is an activation site strictly above, or a reserved type above** (round
    m469B): the crossing's intact image is a `StructAtD` image (then `Value.SiteActB_m469B` holds at
    the crossed reservation), or it passes a reserved type at the crossed reservation (a holder). -/
theorem WDCross_m469B.site_m469B {v : Value} {t : BC.Ty} {P : PathElems}
    (h : WDCross_m469B D Δ Γ v t P) :
    (∃ P₀ P₁, P = P₀ ++ .loan :: P₁ ∧ Value.SiteActB_m469B D Δ Γ v t P₀) ∨
      WDResTy_m469B D v t P := by
  obtain ⟨P₀, P₁, ℓ, α₀, β₀, α, β, τ_p, τ_f, v_c, vis, τs_l, τQ, e, ΑQ, rfl, hr, hI, hg, hf,
    hm⟩ := h
  rcases hI.sad_m469B with hS | ⟨Z, hZ, hres⟩
  · exact .inl ⟨P₀, P₁, rfl, ℓ, α₀, α, τ_p, v_c, vis, β₀, β, τ_f, τs_l, τQ, e, ΑQ, hS, hr, hg,
      hf, hm⟩
  · exact .inr ⟨P₀, .loan, P₁, _, Z, rfl, hr, trivial, hZ, hres⟩

/-! #### Lifting the images through the descent's moves -/

/-- An intact image through a peel at the node: below it, `StructAtD` follows the peel (`himg`) or
    the node holds a live reservation and the peeled type is reserved. -/
theorem WDImgI_m469B.peelAt_m469B {v : Value} {t t' : BC.Ty}
    (hpe : ∀ s, BC.Ty.TPeel_m404B t' s → BC.Ty.TPeel_m404B t s)
    (himg : ∀ (Q : PathElems) X, Q ≠ [] → v.LoanSpineAlong false Q →
      Value.StructAtD D true v t' Q X →
      (∃ X', Value.StructAtD D true v t Q X' ∧
        ∀ s, BC.Ty.TPeel_m404B X s → BC.Ty.TPeel_m404B X' s) ∨
      (v.HoldsLiveRes ∧ BC.Ty.IsResTy_m469B t))
    {Q : PathElems} {Y : BC.Ty} (hQ : v.LoanSpineAlong false Q) (h : WDImgI_m469B D v t' Q Y) :
    WDImgI_m469B D v t Q Y ∨ (Q ≠ [] ∧ v.HoldsLiveRes ∧ BC.Ty.IsResTy_m469B t) := by
  by_cases hQe : Q = []
  · exact .inl ⟨fun _ => hpe _ (h.1 hQe), fun h' => absurd hQe h'⟩
  · obtain ⟨X, hX, hp⟩ := h.2 hQe
    rcases himg Q X hQe hQ hX with ⟨X', hX', hp'⟩ | ⟨hn, ht⟩
    · exact .inl ⟨fun h' => absurd h' hQe, fun _ => ⟨X', hX', hp' _ hp⟩⟩
    · exact .inr ⟨hQe, hn, ht⟩

/-- **The refined image through a peel at the node.** -/
theorem WDImgX_m469B.peelAt_m469B {v : Value} {t t' : BC.Ty}
    (hpe : ∀ s, BC.Ty.TPeel_m404B t' s → BC.Ty.TPeel_m404B t s)
    (himg : ∀ (Q : PathElems) X, Q ≠ [] → v.LoanSpineAlong false Q →
      Value.StructAtD D true v t' Q X →
      (∃ X', Value.StructAtD D true v t Q X' ∧
        ∀ s, BC.Ty.TPeel_m404B X s → BC.Ty.TPeel_m404B X' s) ∨
      (v.HoldsLiveRes ∧ BC.Ty.IsResTy_m469B t))
    {Q : PathElems} {t₁ : BC.Ty} (hQ : v.LoanSpineAlong false Q)
    (h : WDImgX_m469B D Δ Γ v t' Q t₁) : WDImgX_m469B D Δ Γ v t Q t₁ := by
  rcases h with ⟨hI, hrf⟩ | ⟨P₀, P₁, ℓ, α₀, β₀, α, β, τ_p, τ_f, v_c, vis, τs_l, τQ, e, ΑQ, rfl, hr,
      hI, hg, hf, hm⟩ | ⟨P₀, e, P₀', M, Y, rfl, hr, hM, hI, hY⟩
  · rcases hI.peelAt_m469B hpe himg hQ with hI' | ⟨hQe, hn, ht⟩
    · exact .inl ⟨hI', hrf⟩
    · exact .inr (.inr (.here_m469B hQe hn ht))
  · have hP₀ : v.LoanSpineAlong false P₀ := Value.LoanSpineAlong.prefix_m322B hQ
    rcases hI.peelAt_m469B hpe himg hP₀ with hI' | ⟨-, hn, ht⟩
    · exact .inr (.inl ⟨P₀, P₁, ℓ, α₀, β₀, α, β, τ_p, τ_f, v_c, vis, τs_l, τQ, e, ΑQ, rfl, hr,
        hI', hg, hf, hm⟩)
    · exact .inr (.inr (.here_m469B (by simp) hn ht))
  · have hP₀ : v.LoanSpineAlong false P₀ := Value.LoanSpineAlong.prefix_m322B hQ
    rcases hI.peelAt_m469B hpe himg hP₀ with hI' | ⟨-, hn, ht⟩
    · exact .inr (.inr ⟨P₀, e, P₀', M, Y, rfl, hr, hM, hI', hY⟩)
    · exact .inr (.inr (.here_m469B (by simp) hn ht))

/-- An intact image through a structural step into the child. -/
theorem WDImgI_m469B.child_m469B {v c : Value} {e : PathElem} {t t' : BC.Ty}
    (hstep : ∀ (Q : PathElems) X, Value.StructAtD D true c t' Q X →
      Value.StructAtD D true v t (e :: Q) X)
    {Q : PathElems} {Y : BC.Ty} (h : WDImgI_m469B D c t' Q Y) :
    WDImgI_m469B D v t (e :: Q) Y := by
  refine ⟨fun h' => (by cases h'), fun _ => ?_⟩
  by_cases hQ : Q = []
  · subst hQ
    exact ⟨t', hstep [] t' .nil, h.1 rfl⟩
  · obtain ⟨X, hX, hp⟩ := h.2 hQ
    exact ⟨X, hstep Q X hX, hp⟩

/-- **The refined image through a structural step** into the child `c` at `e`, at a node that is no
    live reservation. -/
theorem WDImgX_m469B.childS_m469B {v c : Value} {e : PathElem} {t t' : BC.Ty}
    (hc : v.childAt e = some c) (hnl : ¬ v.IsLiveRes)
    (hstep : ∀ (Q : PathElems) X, Value.StructAtD D true c t' Q X →
      Value.StructAtD D true v t (e :: Q) X)
    {Q : PathElems} {t₁ : BC.Ty} (h : WDImgX_m469B D Δ Γ c t' Q t₁) :
    WDImgX_m469B D Δ Γ v t (e :: Q) t₁ := by
  rcases h with ⟨hI, hrf⟩ | ⟨P₀, P₁, ℓ, α₀, β₀, α, β, τ_p, τ_f, v_c, vis, τs_l, τQ, e', ΑQ, rfl, hr,
      hI, hg, hf, hm⟩ | ⟨P₀, e', P₀', M, Y, rfl, hr, hM, hI, hY⟩
  · refine .inl ⟨hI.child_m469B hstep, ?_⟩
    intro P₀ e₀ P₀' M hP hrM
    cases P₀ with
    | nil =>
        cases Read.det hrM (.base rfl rfl)
        exact hnl
    | cons e₁ P₀ =>
        simp only [List.cons_append, List.cons.injEq] at hP
        obtain ⟨rfl, rfl⟩ := hP
        obtain ⟨c₀, hc₀, hr₀⟩ := Read.cons_iff.mp hrM
        rw [hc] at hc₀
        cases hc₀
        exact hrf P₀ e₀ P₀' M rfl hr₀
  · exact .inr (.inl ⟨e :: P₀, P₁, ℓ, α₀, β₀, α, β, τ_p, τ_f, v_c, vis, τs_l, τQ, e', ΑQ, rfl,
      Read.cons_iff.mpr ⟨c, hc, hr⟩, hI.child_m469B hstep, hg, hf, hm⟩)
  · exact .inr (.inr ⟨e :: P₀, e', P₀', M, Y, rfl, Read.cons_iff.mpr ⟨c, hc, hr⟩, hM,
      hI.child_m469B hstep, hY⟩)

end Img

/-! ### The descent's moves -/

namespace WDResX_m469B

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}

/-- The descent reaches the node itself. -/
theorem reach {v : Value} {A : BC.LftSet} {t : BC.Ty} (hs : BC.SubtypeTF D Δ Γ A v.toBC t) :
    WDResX_m469B D Δ Γ v [] A t :=
  .inl ⟨v, t, A, .base rfl rfl, hs, .nil_m469B, .refl_m519A, fun u v' hu hw => by
    rw [Write.det hw (.base rfl rfl)]
    exact hu⟩

/-- The descent stops at the node itself (the path continuing below). -/
theorem here {v : Value} {e : PathElem} {P : PathElems} {A : BC.LftSet} {t : BC.Ty}
    (hs : BC.SubtypeTF D Δ Γ A v.toBC t) (hrule : ArlEscRule_m329A D Δ Γ A v.toBC t (e :: P)) :
    WDResX_m469B D Δ Γ v (e :: P) A t :=
  .inr ⟨[], e, P, v, A, t, rfl, .base rfl rfl, hs, .nil_m469B, .refl_m519A, fun u v' hu hw => by
    rw [Write.det hw (.base rfl rfl)]
    exact hu, hrule⟩

/-- **A target-side peel at the node** (the path continuing below): `StructAtD` follows the peel
    below the node (`himg`), or the node holds a live reservation and the peeled type is
    reserved. -/
theorem peel {v : Value} {e : PathElem} {P : PathElems} {A A' : BC.LftSet} {t t' : BC.Ty}
    (h : WDResX_m469B D Δ Γ v (e :: P) A' t')
    (hr : ∀ w, BC.SubtypeTF D Δ Γ A' w t' → BC.SubtypeTF D Δ Γ A w t)
    (hpe : ∀ s, BC.Ty.TPeel_m404B t' s → BC.Ty.TPeel_m404B t s)
    (hg : WDGood_m519A D Δ Γ t t')
    (hPs : v.LoanSpineAlong false (e :: P))
    (himg : ∀ (Q : PathElems) X, Q ≠ [] → v.LoanSpineAlong false Q →
      Value.StructAtD D true v t' Q X →
      (∃ X', Value.StructAtD D true v t Q X' ∧
        ∀ s, BC.Ty.TPeel_m404B X s → BC.Ty.TPeel_m404B X' s) ∨
      (v.HoldsLiveRes ∧ BC.Ty.IsResTy_m469B t)) :
    WDResX_m469B D Δ Γ v (e :: P) A t := by
  rcases h with ⟨N, t₁, A₁, hrN, hs, hi, hgd, hreb⟩ |
      ⟨P₁, e', P₂, N, A₁, t₁, hP, hrN, hs, hi, hgd, hreb, hrule⟩
  · exact .inl ⟨N, t₁, A₁, hrN, hs, hi.peelAt_m469B hpe himg hPs, hg.trans_m519A hgd,
      fun u v' hu hw => hr _ (hreb u v' hu hw)⟩
  · have hP₁s : v.LoanSpineAlong false P₁ :=
      Value.LoanSpineAlong.prefix_m322B (S := e' :: P₂) (hP ▸ hPs)
    exact .inr ⟨P₁, e', P₂, N, A₁, t₁, hP, hrN, hs, hi.peelAt_m469B hpe himg hP₁s,
      hg.trans_m519A hgd, fun u v' hu hw => hr _ (hreb u v' hu hw), hrule⟩

/-- **One step down** into the child `c` at `e`, the congruence rebuilding the node from any
    rewritten child below the child's target, the images lifted by `himg`. -/
theorem child {v c : Value} {e : PathElem} {P : PathElems} {A A' : BC.LftSet} {t t' : BC.Ty}
    (hc : v.childAt e = some c) (hg : WDGood_m519A D Δ Γ t t')
    (hcong : ∀ c', BC.SubtypeTF D Δ Γ A' c'.toBC t' →
      BC.SubtypeTF D Δ Γ A (v.setChildTuD e c').toBC t)
    (himg : ∀ (Q : PathElems) t₁, WDImgX_m469B D Δ Γ c t' Q t₁ →
      WDImgX_m469B D Δ Γ v t (e :: Q) t₁)
    (h : WDResX_m469B D Δ Γ c P A' t') :
    WDResX_m469B D Δ Γ v (e :: P) A t := by
  rcases h with ⟨N, t₁, A₁, hrN, hs, hi, hgd, hreb⟩ |
      ⟨P₁, e', P₂, N, A₁, t₁, hP, hrN, hs, hi, hgd, hreb, hrule⟩
  · refine .inl ⟨N, t₁, A₁, Read.cons_iff.mpr ⟨c, hc, hrN⟩, hs, himg _ _ hi, hg.trans_m519A hgd,
      fun u v' hu hw => ?_⟩
    obtain ⟨c₀, c', hc₀, hw', rfl⟩ := Write.cons_tuD hw
    rw [hc] at hc₀
    cases hc₀
    exact hcong c' (hreb u c' hu hw')
  · refine .inr ⟨e :: P₁, e', P₂, N, A₁, t₁, by simp [hP], Read.cons_iff.mpr ⟨c, hc, hrN⟩, hs,
      himg _ _ hi, hg.trans_m519A hgd, fun u v' hu hw => ?_, hrule⟩
    obtain ⟨c₀, c', hc₀, hw', rfl⟩ := Write.cons_tuD hw
    rw [hc] at hc₀
    cases hc₀
    exact hcong c' (hreb u c' hu hw')

/-- **A structural step** at a node that is no live reservation. -/
theorem childS {v c : Value} {e : PathElem} {P : PathElems} {A A' : BC.LftSet} {t t' : BC.Ty}
    (hc : v.childAt e = some c) (hnl : ¬ v.IsLiveRes) (hg : WDGood_m519A D Δ Γ t t')
    (hcong : ∀ c', BC.SubtypeTF D Δ Γ A' c'.toBC t' →
      BC.SubtypeTF D Δ Γ A (v.setChildTuD e c').toBC t)
    (hstep : ∀ (Q : PathElems) X, Value.StructAtD D true c t' Q X →
      Value.StructAtD D true v t (e :: Q) X)
    (h : WDResX_m469B D Δ Γ c P A' t') :
    WDResX_m469B D Δ Γ v (e :: P) A t :=
  h.child hc hg hcong fun _ _ hi => hi.childS_m469B hc hnl hstep

/-! #### The target-side rules -/

section Tgt

variable {v : Value} {e : PathElem} {P : PathElems} {A : BC.LftSet} {t : BC.Ty}

theorem mutLoanRight {a : Option Lifetime} {τ τ' : BC.Ty}
    (hPs : v.LoanSpineAlong false (e :: P))
    (ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' v.toBC t' →
      WDResX_m469B D Δ Γ v (e :: P) A' t')
    (h0 : v.toBC = τ) (h1 : t = .mutLoan a τ') (h : BC.SubtypeTF D Δ Γ A τ τ') :
    WDResX_m469B D Δ Γ v (e :: P) A t := by
  subst h0 h1
  exact (ih A τ' (ABS.sz_mutLoan _ _) h).peel (fun w hw => .mutLoanRight rfl rfl hw)
    (fun _ hp => .mutLoan hp) (.step_m519A (.mutLoan .nil)) hPs
    fun _ X _ _ hX => .inl ⟨X, .tyMutLoan rfl hX, fun _ h => h⟩

theorem shrLoanRight {a : Option Lifetime} {τ τ' : BC.Ty}
    (hPs : v.LoanSpineAlong false (e :: P))
    (ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' v.toBC t' →
      WDResX_m469B D Δ Γ v (e :: P) A' t')
    (h0 : v.toBC = τ) (h1 : t = .shrLoan a τ') (h : BC.SubtypeTF D Δ Γ (insert a A) τ τ') :
    WDResX_m469B D Δ Γ v (e :: P) A t := by
  subst h0 h1
  exact (ih _ τ' (ABS.sz_shrLoan _ _) h).peel (fun w hw => .shrLoanRight rfl rfl hw)
    (fun _ hp => .shrLoan hp) (.step_m519A (.shrLoan .nil)) hPs
    fun _ X _ _ hX => .inl ⟨X, .tyShrLoan rfl hX, fun _ h => h⟩

theorem resLoanRight {a b : Option Lifetime} {p c f : BC.Ty}
    (hPs : v.LoanSpineAlong false (e :: P))
    (ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' v.toBC t' →
      WDResX_m469B D Δ Γ v (e :: P) A' t')
    (h1 : t = .resLoan a p c b f) (hd : BC.LftDead Γ a) (hc1 : BC.Compat D p c)
    (hc2 : BC.Compat D c f) (h : BC.SubtypeTF D Δ Γ A v.toBC (.mutLoan b f))
    (hw1 : p.WellFormed D Δ) (hw2 : c.WellFormed D Δ) :
    WDResX_m469B D Δ Γ v (e :: P) A t := by
  subst h1
  have hR := ih A _ (ABS.sz_resLoan_mutLoan _ _ _ _ _) h
  have hr : ∀ w, BC.SubtypeTF D Δ Γ A w (.mutLoan b f) →
      BC.SubtypeTF D Δ Γ A w (.resLoan a p c b f) :=
    fun w hw => .resLoanRight rfl hd hc1 hc2 hw hw1 hw2
  by_cases hn : v.HoldsLiveRes
  · exact hR.peel hr (fun _ hp => .resLoan hp) (.step_m519A (.resLoan .nil)) hPs
      fun _ _ _ _ _ => .inr ⟨hn, trivial⟩
  · exact hR.peel hr (fun _ hp => .resLoan hp) (.step_m519A (.resLoan .nil)) hPs fun _ X _ hQs hX =>
      .inl (Value.StructAtD.toResLoan_m404B hQs hn hX)

theorem resBorrowRight {a b : Option Lifetime} {p f : BC.Ty}
    (hPs : v.LoanSpineAlong false (e :: P))
    (ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' v.toBC t' →
      WDResX_m469B D Δ Γ v (e :: P) A' t')
    (h1 : t = .resBorrow a p b f) (h : BC.SubtypeTF D Δ Γ A v.toBC (.mutBorrow b f p))
    (hw : f.WellFormed D Δ) :
    WDResX_m469B D Δ Γ v (e :: P) A t := by
  subst h1
  exact (ih A _ (ABS.sz_resBorrow _ _ _ _) h).peel (fun w hw' => .resBorrowRight rfl hw' hw)
    (fun _ hp => .resBorrow hp) (.step_m519A (.resBorrow .nil)) hPs
    fun _ X _ _ hX => .inl (Value.StructAtD.toResBorrow_m404B hX)

theorem rightForget {a : Option Lifetime} {τ τ' : BC.Ty}
    (hPs : v.LoanSpineAlong false (e :: P))
    (ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' v.toBC t' →
      WDResX_m469B D Δ Γ v (e :: P) A' t')
    (hs : BC.SubtypeTF D Δ Γ A v.toBC t)
    (h0 : v.toBC = τ) (h1 : t = .mutLoan a τ') (h : BC.SubtypeTF D Δ (Γ.killOpt a) A τ τ')
    (hf : BC.Forgettable D Δ Γ A true τ) :
    WDResX_m469B D Δ Γ v (e :: P) A t := by
  subst h0
  by_cases hd : BC.LftDead Γ a
  · rw [BC.LftCtx.kill_eq_of_dead hd] at h
    exact mutLoanRight hPs ih rfl h1 h
  · exact here hs (.inr (.inr (.inr (.inl ⟨a, τ', hd, h1, h, hf⟩))))

theorem bot {τ τ_b : BC.Ty} (hs : BC.SubtypeTF D Δ Γ A v.toBC t) (h0 : v.toBC = τ)
    (h1 : t = .bot τ_b) (hf : BC.Forgettable D Δ Γ A false τ) (hc : BC.Compat D τ_b τ)
    (hw : BC.Ty.WellFormed D Δ τ_b) :
    WDResX_m469B D Δ Γ v (e :: P) A t := by
  subst h0
  exact here hs (.inl ⟨τ_b, h1, hf, hc, hw⟩)

theorem mutBorrowDeadRight {a : Option Lifetime} {p c : BC.Ty}
    (hs : BC.SubtypeTF D Δ Γ A v.toBC t) (h1 : t = .mutBorrow a p c) (hd : BC.LftDead Γ a)
    (hf : BC.Forgettable D Δ Γ A false v.toBC) (hpc : BC.Compat D p c)
    (hcm : BC.Compat D v.toBC (.mutBorrow a p c)) :
    WDResX_m469B D Δ Γ v (e :: P) A t :=
  here hs (.inr (.inl ⟨a, p, c, h1, hd, hf, hpc, h1 ▸ hcm⟩))

theorem shrBorrowDeadRight {a : Option Lifetime} {τ : BC.Ty}
    (hs : BC.SubtypeTF D Δ Γ A v.toBC t) (h1 : t = .shrBorrow a τ) (hd : BC.LftDead Γ a)
    (hf : BC.Forgettable D Δ Γ A false v.toBC) (hcm : BC.Compat D v.toBC (.shrBorrow a τ)) :
    WDResX_m469B D Δ Γ v (e :: P) A t :=
  here hs (.inr (.inr (.inl ⟨a, τ, h1, hd, hf, h1 ▸ hcm⟩)))

end Tgt

/-! #### The nodes of the path -/

theorem box {w : Value} {P : PathElems}
    (ihc : ∀ A t, w.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A w.toBC t →
      WDResX_m469B D Δ Γ w P A t) (hPs : (Value.box w).LoanSpineAlong false (.deref :: P)) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.box w).toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A (Value.box w).toBC t →
      WDResX_m469B D Δ Γ (Value.box w) (.deref :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' (Value.box w).toBC t' →
          WDResX_m469B D Δ Γ (Value.box w) (.deref :: P) A' t' :=
        fun A' t' h' hs => box ihc hPs n A' t' (by omega) hwf hs
      have hs := h
      have hw : w.toBC.WellFormed D Δ :=
        BC.Ty.WellFormed.box_iff.mp (by simpa only [Value.toBC] using hwf)
      cases h with
      | refl he =>
          subst he
          exact (ihc A _ hw (.refl rfl)).childS rfl (by simp [Value.IsLiveRes]) (by simp only [Value.toBC]; exact .step_m519A (.box .nil)) (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .box rfl rfl hc') fun _ _ hX => by
              simp only [Value.toBC]
              exact .box hX
      | box h0 h1 hc =>
          simp only [Value.toBC, BC.Ty.box.injEq] at h0
          subst h0 h1
          exact (ihc A _ hw hc).childS rfl (by simp [Value.IsLiveRes]) (.step_m519A (.box .nil)) (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .box rfl rfl hc') fun _ _ hX => .box hX
      | mutLoanRight h0 h1 hm => exact WDResX_m469B.mutLoanRight hPs ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact WDResX_m469B.shrLoanRight hPs ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact WDResX_m469B.resLoanRight hPs ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact WDResX_m469B.resBorrowRight hPs ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact WDResX_m469B.rightForget hPs ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact WDResX_m469B.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm =>
          exact WDResX_m469B.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact WDResX_m469B.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

theorem mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {a : Option Lifetime} {τp0 τp : BC.Ty} {w : Value}
    {P : PathElems}
    (ihc : ∀ A t, w.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A w.toBC t →
      WDResX_m469B D Δ Γ w P A t)
    (hPs : (Value.mutBorrow ℓ α₀ a τp0 τp w).LoanSpineAlong false (.deref :: P)) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.mutBorrow ℓ α₀ a τp0 τp w).toBC.WellFormed D Δ →
      BC.SubtypeTF D Δ Γ A (Value.mutBorrow ℓ α₀ a τp0 τp w).toBC t →
      WDResX_m469B D Δ Γ (Value.mutBorrow ℓ α₀ a τp0 τp w) (.deref :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t →
          BC.SubtypeTF D Δ Γ A' (Value.mutBorrow ℓ α₀ a τp0 τp w).toBC t' →
          WDResX_m469B D Δ Γ (Value.mutBorrow ℓ α₀ a τp0 τp w) (.deref :: P) A' t' :=
        fun A' t' h' hs => mutBorrow ihc hPs n A' t' (by omega) hwf hs
      have hs := h
      obtain ⟨-, hwp, hw, -⟩ :=
        BC.Ty.WellFormed.mutBorrow_iff.mp (by simpa only [Value.toBC] using hwf)
      cases h with
      | refl he =>
          subst he
          exact (ihc _ _ hw (.refl rfl)).childS rfl (by simp [Value.IsLiveRes]) (by simp only [Value.toBC]; exact .step_m519A (.mutBorrow .nil)) (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .mutBorrow rfl rfl .refl (.refl rfl) hc' hwp) fun _ _ hX => by
              simp only [Value.toBC]
              exact .mutBorrow hX
      | mutBorrow h0 h1 hge hp hc hwf' =>
          simp only [Value.toBC, BC.Ty.mutBorrow.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl, rfl⟩ := h0
          subst h1
          exact (ihc _ _ hw hc).childS rfl (by simp [Value.IsLiveRes]) (.step_m519A (.mutBorrow .nil)) (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .mutBorrow rfl rfl hge hp hc' hwf') fun _ _ hX => .mutBorrow hX
      | mutLoanRight h0 h1 hm => exact WDResX_m469B.mutLoanRight hPs ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact WDResX_m469B.shrLoanRight hPs ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact WDResX_m469B.resLoanRight hPs ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact WDResX_m469B.resBorrowRight hPs ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact WDResX_m469B.rightForget hPs ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact WDResX_m469B.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm =>
          exact WDResX_m469B.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact WDResX_m469B.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

theorem fakeMutLoan {a : Option Lifetime} {w : Value} {P : PathElems}
    (ihc : ∀ A t, w.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A w.toBC t →
      WDResX_m469B D Δ Γ w P A t)
    (hPs : (Value.fakeMutLoan a w).LoanSpineAlong false (.loan :: P)) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.fakeMutLoan a w).toBC.WellFormed D Δ →
      BC.SubtypeTF D Δ Γ A (Value.fakeMutLoan a w).toBC t →
      WDResX_m469B D Δ Γ (Value.fakeMutLoan a w) (.loan :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t →
          BC.SubtypeTF D Δ Γ A' (Value.fakeMutLoan a w).toBC t' →
          WDResX_m469B D Δ Γ (Value.fakeMutLoan a w) (.loan :: P) A' t' :=
        fun A' t' h' hs => fakeMutLoan ihc hPs n A' t' (by omega) hwf hs
      have hs := h
      have hw : w.toBC.WellFormed D Δ :=
        (BC.Ty.WellFormed.mutLoan_iff.mp (by simpa only [Value.toBC] using hwf)).1
      cases h with
      | refl he =>
          subst he
          exact (ihc A _ hw (.refl rfl)).childS rfl (by simp [Value.IsLiveRes]) (by simp only [Value.toBC]; exact .step_m519A (.mutLoan .nil)) (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .mutLoan rfl rfl .refl hc') fun _ _ hX => by
              simp only [Value.toBC]
              exact .vLoan rfl (fun h => by cases h) (by simp [Value.IsLiveRes])
                (.tyMutLoan rfl hX)
      | mutLoan h0 h1 hle hc =>
          simp only [Value.toBC, BC.Ty.mutLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          subst h1
          exact (ihc A _ hw hc).childS rfl (by simp [Value.IsLiveRes]) (.step_m519A (.mutLoan .nil)) (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .mutLoan rfl rfl hle hc') fun _ _ hX =>
              .vLoan rfl (fun h => by cases h) (by simp [Value.IsLiveRes]) (.tyMutLoan rfl hX)
      | mutLoanDeadLeft h0 h1 hd hc =>
          simp only [Value.toBC, BC.Ty.mutLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          subst h1
          exact (ihc A _ hw hc).childS rfl (by simp [Value.IsLiveRes]) .refl_m519A (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .mutLoanDeadLeft rfl rfl hd hc') fun _ _ hX =>
              .vLoan rfl (fun h => by cases h) (by simp [Value.IsLiveRes]) hX
      | mutLoanRight h0 h1 hm => exact WDResX_m469B.mutLoanRight hPs ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact WDResX_m469B.shrLoanRight hPs ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact WDResX_m469B.resLoanRight hPs ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact WDResX_m469B.resBorrowRight hPs ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact WDResX_m469B.rightForget hPs ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact WDResX_m469B.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm =>
          exact WDResX_m469B.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact WDResX_m469B.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

theorem shrLoanVis {ℓ : LoanId} {a : Option Lifetime} {w : Value} {P : PathElems}
    (ihc : ∀ A t, w.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A w.toBC t →
      WDResX_m469B D Δ Γ w P A t)
    (hPs : (Value.shrLoan true ℓ a w).LoanSpineAlong false (.loan :: P)) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.shrLoan true ℓ a w).toBC.WellFormed D Δ →
      BC.SubtypeTF D Δ Γ A (Value.shrLoan true ℓ a w).toBC t →
      WDResX_m469B D Δ Γ (Value.shrLoan true ℓ a w) (.loan :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t →
          BC.SubtypeTF D Δ Γ A' (Value.shrLoan true ℓ a w).toBC t' →
          WDResX_m469B D Δ Γ (Value.shrLoan true ℓ a w) (.loan :: P) A' t' :=
        fun A' t' h' hs => shrLoanVis ihc hPs n A' t' (by omega) hwf hs
      have hs := h
      have hw : w.toBC.WellFormed D Δ :=
        (BC.Ty.WellFormed.shrLoan_iff.mp (by simpa only [Value.toBC] using hwf)).1
      cases h with
      | refl he =>
          subst he
          exact (ihc _ _ hw (.refl rfl)).childS rfl (by simp [Value.IsLiveRes]) (by simp only [Value.toBC]; exact .step_m519A (.shrLoan .nil)) (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .shrLoan rfl rfl .refl hc') fun _ _ hX => by
              simp only [Value.toBC]
              exact .vLoan rfl (fun h => by cases h) (by simp [Value.IsLiveRes])
                (.tyShrLoan rfl hX)
      | shrLoan h0 h1 hle hc =>
          simp only [Value.toBC, BC.Ty.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          subst h1
          exact (ihc _ _ hw hc).childS rfl (by simp [Value.IsLiveRes]) (.step_m519A (.shrLoan .nil)) (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .shrLoan rfl rfl hle hc') fun _ _ hX =>
              .vLoan rfl (fun h => by cases h) (by simp [Value.IsLiveRes]) (.tyShrLoan rfl hX)
      | shrLoanSubsumed h0 h1 hb hle hc =>
          simp only [Value.toBC, BC.Ty.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          subst h1
          exact (ihc A _ hw hc).childS rfl (by simp [Value.IsLiveRes]) .refl_m519A (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .shrLoanSubsumed rfl rfl hb hle hc') fun _ _ hX =>
              .vLoan rfl (fun h => by cases h) (by simp [Value.IsLiveRes]) hX
      | shrLoanDeadLeft h0 h1 hd hc =>
          simp only [Value.toBC, BC.Ty.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          subst h1
          exact (ihc A _ hw hc).childS rfl (by simp [Value.IsLiveRes]) .refl_m519A (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .shrLoanDeadLeft rfl rfl hd hc') fun _ _ hX =>
              .vLoan rfl (fun h => by cases h) (by simp [Value.IsLiveRes]) hX
      | mutLoanRight h0 h1 hm => exact WDResX_m469B.mutLoanRight hPs ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact WDResX_m469B.shrLoanRight hPs ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact WDResX_m469B.resLoanRight hPs ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact WDResX_m469B.resBorrowRight hPs ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact WDResX_m469B.rightForget hPs ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact WDResX_m469B.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm =>
          exact WDResX_m469B.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact WDResX_m469B.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

/-- A hidden shared loan is transparent to the view. -/
theorem shrLoanHid {ℓ : LoanId} {a : Option Lifetime} {w : Value} {P : PathElems}
    (ihc : ∀ A t, w.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A w.toBC t →
      WDResX_m469B D Δ Γ w P A t) (A : BC.LftSet) (t : BC.Ty)
    (hwf : (Value.shrLoan false ℓ a w).toBC.WellFormed D Δ)
    (h : BC.SubtypeTF D Δ Γ A (Value.shrLoan false ℓ a w).toBC t) :
    WDResX_m469B D Δ Γ (.shrLoan false ℓ a w) (.loan :: P) A t :=
  (ihc A t (by simpa only [Value.toBC] using hwf) (by simpa only [Value.toBC] using h)).childS rfl
    (by simp [Value.IsLiveRes]) .refl_m519A
    (fun _ hc' => by simpa only [Value.setChildTuD, Value.toBC] using hc')
    fun _ _ hX => .vLoan rfl (fun h => by cases h) (by simp [Value.IsLiveRes]) hX

/-- **A crossed live reservation** (round m469B): by Refl or Subtype-ReservedLoan congruence the
    image below is a reserved type at the holder (`WDResTy_m469B.here_m469B`); by
    Subtype-ReservedLoan-Left the crossing is exposed (`WDCross_m469B`, with the node's own target
    as its image), instead of `wdesc_m404B`'s lost image. -/
theorem resLoanIn (hD : D.WellFormed) {ℓ : LoanId} {a₀ b₀ : Lifetime} {a b : Option Lifetime}
    {τp τf : BC.Ty} {w : Value} {vis : Bool} {τs : List BC.Ty} {P : PathElems}
    (ihc : ∀ A t, w.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A w.toBC t →
      WDResX_m469B D Δ Γ w P A t)
    (hPs : (Value.resLoan true ℓ a₀ a τp w vis b₀ b τf τs).LoanSpineAlong false (.loan :: P)) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.resLoan true ℓ a₀ a τp w vis b₀ b τf τs).toBC.WellFormed D Δ →
      BC.SubtypeTF D Δ Γ A (Value.resLoan true ℓ a₀ a τp w vis b₀ b τf τs).toBC t →
      WDResX_m469B D Δ Γ (Value.resLoan true ℓ a₀ a τp w vis b₀ b τf τs) (.loan :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t →
          BC.SubtypeTF D Δ Γ A' (Value.resLoan true ℓ a₀ a τp w vis b₀ b τf τs).toBC t' →
          WDResX_m469B D Δ Γ (Value.resLoan true ℓ a₀ a τp w vis b₀ b τf τs) (.loan :: P) A' t' :=
        fun A' t' h' hs => resLoanIn hD ihc hPs n A' t' (by omega) hwf hs
      have hs := h
      have hhold : (Value.resLoan true ℓ a₀ a τp w vis b₀ b τf τs).HoldsLiveRes := trivial
      obtain ⟨-, -, hwp, hw, -, -, -⟩ :=
        BC.Ty.WellFormed.resLoan_iff.mp (by simpa only [Value.toBC] using hwf)
      cases h with
      | refl he =>
          subst he
          exact (ihc _ _ hw (.refl rfl)).child rfl (by simp only [Value.toBC]; exact .step_m519A (.resLoanCur .nil)) (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .resLoan rfl rfl .refl .refl (.refl rfl) hc' (.refl rfl) hwp)
            fun _ _ _ => .inr (.inr (.here_m469B (by simp) hhold (by
              simp only [Value.toBC, BC.Ty.IsResTy_m469B])))
      | resLoan h0 h1 hge hle hp hc hf hwp' =>
          simp only [Value.toBC, BC.Ty.resLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h0
          subst h1
          exact (ihc _ _ hw hc).child rfl (.step_m519A (.resLoanCur .nil)) (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .resLoan rfl rfl hge hle hp hc' hf hwp')
            fun _ _ _ => .inr (.inr (.here_m469B (by simp) hhold trivial))
      | resLoanLeft h0 hc1 hc2 hsub hce hf hm hwp' =>
          simp only [Value.toBC, BC.Ty.resLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h0
          have hwe := ((BC.Compat.wellFormedL_iff hD hce (hw.closed _)).mp hw.toL).toWF
            ((BC.Compat.closed_iff hD hce).mp (hw.closed _))
          /- round m519A: the crossing's guard is res-good outright (forgettable inside) -/
          have hwmb : (BC.Ty.mutBorrow none τp _).WellFormed D Δ :=
            BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hc1.trans hce, hwp', hwe, by simp⟩
          refine (ihc _ _ hw (hsub.toTransFree hD hw)).child rfl
            (fun _ => (BC.Forgettable.resGood_m504B hD hwmb hf).along (.mutBorrow .nil))
            (fun c' hc' => ?_)
            fun Q _ _ => .inr (.inl ⟨[], Q, ℓ, a₀, b₀, a, b, τp, τf, w, vis, τs, t, _, A, rfl,
              .base rfl rfl, .nil_m469B, hsub, hf, hm⟩)
          simp only [Value.setChildTuD, Value.toBC]
          have hce' : BC.Compat D c'.toBC _ := hc'.toSubtype.toCompat_target hD hwe
          exact .resLoanLeft rfl (hc1.trans (hce.trans hce'.symm)) ((hce'.trans hce.symm).trans hc2)
            hc'.toSubtype hce' hf hm hwp'
      | mutLoanRight h0 h1 hm => exact WDResX_m469B.mutLoanRight hPs ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact WDResX_m469B.shrLoanRight hPs ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact WDResX_m469B.resLoanRight hPs ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact WDResX_m469B.resBorrowRight hPs ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact WDResX_m469B.rightForget hPs ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact WDResX_m469B.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm =>
          exact WDResX_m469B.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact WDResX_m469B.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

/-- A tuple component. -/
theorem tuple {vs : List Value} {i : Nat} {c : Value} {P : PathElems} (hc : vs[i]? = some c)
    (ihc : ∀ A t, c.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A c.toBC t →
      WDResX_m469B D Δ Γ c P A t) (hPs : (Value.tuple vs).LoanSpineAlong false (.field i :: P)) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.tuple vs).toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A (Value.tuple vs).toBC t →
      WDResX_m469B D Δ Γ (.tuple vs) (.field i :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t →
          BC.SubtypeTF D Δ Γ A' (Value.tuple vs).toBC t' →
          WDResX_m469B D Δ Γ (.tuple vs) (.field i :: P) A' t' :=
        fun A' t' h' hs => tuple hc ihc hPs n A' t' (by omega) hwf hs
      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hc).1
      have hci : vs[i] = c := (List.getElem?_eq_some_iff.mp hc).2
      have hw : c.toBC.WellFormed D Δ :=
        (BC.Ty.WellFormed.tuple_iff.mp (by simpa only [Value.toBC] using hwf)) _
          (List.mem_map_of_mem (List.mem_of_getElem? hc))
      have hcc : (Value.tuple vs).childAt (.field i) = some c := hc
      have hs := h
      cases h with
      | refl he =>
          subst he
          refine (ihc A _ hw (.refl rfl)).childS hcc (by simp [Value.IsLiveRes])
            (by simp only [Value.toBC]; exact .step_m519A (.tuple (i := i) (by simp [hc]) .nil)) (fun c' hc' => ?_)
            fun _ _ hX => by
              simp only [Value.toBC]
              exact .tuple hc (by simp [hc]) hX
          simp only [Value.setChildTuD, Value.toBC]
          exact .tuple rfl rfl (by simp) fun j hj =>
            (listSet_m329A (τs' := vs.map Value.toBC) (fun j hj => ⟨hj, .refl rfl⟩)
              (by simpa using hi) (by simpa [hci] using hc') j hj).2
      | @tuple _ _ _ _ τs₀ τs' h0 h1 hlen hall =>
          simp only [Value.toBC, BC.Ty.tuple.injEq] at h0
          subst h0 h1
          have hi' : i < τs'.length := by simpa [← hlen] using hi
          have hsub := hall i (by simpa using hi)
          rw [List.getElem_map, hci] at hsub
          refine (ihc A _ hw hsub).childS hcc (by simp [Value.IsLiveRes])
            (.step_m519A (.tuple (List.getElem?_eq_getElem hi') .nil)) (fun c' hc' => ?_)
            fun _ _ hX => .tuple hc (List.getElem?_eq_getElem hi') hX
          simp only [Value.setChildTuD, Value.toBC]
          exact .tuple rfl rfl (by simpa using hlen) fun j hj =>
            (listSet_m329A (fun j hj => ⟨hlen ▸ hj, hall j hj⟩) hi' hc' j hj).2
      | mutLoanRight h0 h1 hm => exact WDResX_m469B.mutLoanRight hPs ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact WDResX_m469B.shrLoanRight hPs ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact WDResX_m469B.resLoanRight hPs ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact WDResX_m469B.resBorrowRight hPs ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact WDResX_m469B.rightForget hPs ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact WDResX_m469B.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm =>
          exact WDResX_m469B.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact WDResX_m469B.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

/-- A field of a constructed ADT value. -/
theorem cons {T : String} {nc : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {i : Nat} {c : Value}
    {P : PathElems} (hc : vs[i]? = some c)
    (ihc : ∀ A t, c.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A c.toBC t →
      WDResX_m469B D Δ Γ c P A t)
    (hPs : (Value.adt T nc true hdr τs vs ηs ζ φ).LoanSpineAlong false (.field i :: P)) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.adt T nc true hdr τs vs ηs ζ φ).toBC.WellFormed D Δ →
      BC.SubtypeTF D Δ Γ A (Value.adt T nc true hdr τs vs ηs ζ φ).toBC t →
      WDResX_m469B D Δ Γ (.adt T nc true hdr τs vs ηs ζ φ) (.field i :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t →
          BC.SubtypeTF D Δ Γ A' (Value.adt T nc true hdr τs vs ηs ζ φ).toBC t' →
          WDResX_m469B D Δ Γ (.adt T nc true hdr τs vs ηs ζ φ) (.field i :: P) A' t' :=
        fun A' t' h' hs => cons hc ihc hPs n A' t' (by omega) hwf hs
      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hc).1
      have hci : vs[i] = c := (List.getElem?_eq_some_iff.mp hc).2
      have hwf' := BC.Ty.WellFormed.cons_iff.mp (by simpa only [Value.toBC] using hwf)
      have hw : c.toBC.WellFormed D Δ :=
        hwf'.2.2 _ (List.mem_map_of_mem (List.mem_of_getElem? hc))
      have hcc : (Value.adt T nc true hdr τs vs ηs ζ φ).childAt (.field i) = some c := hc
      have hs := h
      cases h with
      | refl he =>
          subst he
          refine (ihc A _ hw (.refl rfl)).childS hcc (by simp [Value.IsLiveRes])
            (by simp only [Value.toBC]; exact .step_m519A (.cons (k := i) (by simp [hc]) .nil)) (fun c' hc' => ?_)
            fun _ _ hX => by
              simp only [Value.toBC]
              exact .cons hc (by simp [hc]) hX
          simp only [Value.setChildTuD, Value.toBC]
          exact .cons rfl rfl rfl (fun _ _ => BC.Compat.refl) (by simp)
            (fun j hj =>
              (listSet_m329A (τs' := vs.map Value.toBC) (fun j hj => ⟨hj, .refl rfl⟩)
                (by simpa using hi) (by simpa [hci] using hc') j hj).2)
            (fun j hj => hwf'.1 _ (List.getElem_mem hj))
      | @cons _ _ _ _ T' n' τs₀ τs' υs₀ υs' h0 h1 hlenτ hcomp hlenυ hall hwfτ =>
          simp only [Value.toBC, BC.Ty.cons.injEq] at h0
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
          subst h1
          have hi' : i < υs'.length := by simpa [← hlenυ] using hi
          have hsub := hall i (by simpa using hi)
          rw [List.getElem_map, hci] at hsub
          refine (ihc A _ hw hsub).childS hcc (by simp [Value.IsLiveRes])
            (.step_m519A (.cons (List.getElem?_eq_getElem hi') .nil)) (fun c' hc' => ?_)
            fun _ _ hX => .cons hc (List.getElem?_eq_getElem hi') hX
          simp only [Value.setChildTuD, Value.toBC]
          exact .cons rfl rfl hlenτ hcomp (by simpa using hlenυ)
            (fun j hj => (listSet_m329A (fun j hj => ⟨hlenυ ▸ hj, hall j hj⟩) hi' hc' j hj).2)
            hwfτ
      | @consAdt _ _ _ _ T' T_d n' αs' τs₀ τs' υs₀ τf hlen' h0 h1 hT hlα hlenτ hcomp hwfτ hn'
          hex hft hlenυ hall =>
          simp only [Value.toBC, BC.Ty.cons.injEq] at h0
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
          subst h1
          have hi' : i < τf.length := by simpa [← hlenυ] using hi
          have hsub := hall i (by simpa using hi)
          rw [List.getElem_map, hci] at hsub
          have hft' : (T_d.fieldTypesExists nc αs' τs' (if true = true then [] else ηs.map some))[i]?
              = some τf[i] := by
            have e := BC.TypeDecl.fieldTypesExists_replicate_none T_d nc αs' τs' 0
            simp only [List.replicate_zero] at e
            simp only [↓reduceIte, e, hft]
            exact List.getElem?_eq_getElem hi'
          refine (ihc A _ hw hsub).childS hcc (by simp [Value.IsLiveRes])
            (.step_m519A (.adt (γs := []) hT (by rw [hex]; rfl) (by simp) hft' .nil)) (fun c' hc' => ?_)
            fun _ _ hX => .adt hT hc hft' hX
          simp only [Value.setChildTuD, Value.toBC]
          exact .consAdt hlen' rfl rfl hT hlα hlenτ hcomp hwfτ hn' hex hft (by simpa using hlenυ)
            (fun j hj => (listSet_m329A (fun j hj => ⟨hlenυ ▸ hj, hall j hj⟩) hi' hc' j hj).2)
      | mutLoanRight h0 h1 hm => exact WDResX_m469B.mutLoanRight hPs ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact WDResX_m469B.shrLoanRight hPs ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact WDResX_m469B.resLoanRight hPs ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact WDResX_m469B.resBorrowRight hPs ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact WDResX_m469B.rightForget hPs ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact WDResX_m469B.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm =>
          exact WDResX_m469B.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact WDResX_m469B.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

/-- The live branch of an if-then-else value. -/
theorem ite {s : SymbolicId} {b' : Bool} {w : Value} {τi τ : BC.Ty} {P : PathElems}
    (ihc : ∀ A t, w.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A w.toBC t →
      WDResX_m469B D Δ Γ w P A t)
    (hPs : (Value.ifThenElse s b' w τi τ).LoanSpineAlong false (.ifThenElse :: P)) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.ifThenElse s b' w τi τ).toBC.WellFormed D Δ →
      BC.SubtypeTF D Δ Γ A (Value.ifThenElse s b' w τi τ).toBC t →
      WDResX_m469B D Δ Γ (.ifThenElse s b' w τi τ) (.ifThenElse :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t →
          BC.SubtypeTF D Δ Γ A' (Value.ifThenElse s b' w τi τ).toBC t' →
          WDResX_m469B D Δ Γ (.ifThenElse s b' w τi τ) (.ifThenElse :: P) A' t' :=
        fun A' t' h' hs => ite ihc hPs n A' t' (by omega) hwf hs
      have hs := h
      cases b' with
      | true =>
          have hw : w.toBC.WellFormed D Δ :=
            (BC.Ty.WellFormed.ifThenElse_iff.mp
              (by simpa only [Value.toBC, ↓reduceIte] using hwf)).2.1
          cases h with
          | refl he =>
              subst he
              refine (ihc A _ hw (.refl rfl)).childS rfl (by simp [Value.IsLiveRes]) (by simp only [Value.toBC, ↓reduceIte]; exact .step_m519A (.ite0 .nil))
                (fun c' hc' => ?_) fun _ _ hX => by
                  simp only [Value.toBC, ↓reduceIte]
                  exact .ite (by simpa using hX)
              simp only [Value.setChildTuD, Value.toBC, ↓reduceIte]
              exact .ifThenElse rfl rfl hc' (.refl rfl)
          | @ifThenElse _ _ _ _ τ₀ τ₁ τ'₀ τ'₁ s' h0 h1 h₀ h₁ =>
              simp only [Value.toBC, ↓reduceIte, BC.Ty.ifThenElse.injEq] at h0
              obtain ⟨rfl, rfl, rfl⟩ := h0
              subst h1
              refine (ihc A _ hw h₀).childS rfl (by simp [Value.IsLiveRes]) (.step_m519A (.ite0 .nil)) (fun c' hc' => ?_)
                fun _ _ hX => .ite (by simpa using hX)
              simp only [Value.setChildTuD, Value.toBC, ↓reduceIte]
              exact .ifThenElse rfl rfl hc' h₁
          | mutLoanRight h0 h1 hm => exact WDResX_m469B.mutLoanRight hPs ih h0 h1 hm
          | shrLoanRight h0 h1 hm => exact WDResX_m469B.shrLoanRight hPs ih h0 h1 hm
          | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
              exact WDResX_m469B.resLoanRight hPs ih h1 hd hc1 hc2 hm hw1 hw2
          | resBorrowRight h1 hm hw => exact WDResX_m469B.resBorrowRight hPs ih h1 hm hw
          | mutLoanRightForget h0 h1 hk hf => exact WDResX_m469B.rightForget hPs ih hs h0 h1 hk hf
          | bot h0 h1 hf hcb hwb => exact WDResX_m469B.bot hs h0 h1 hf hcb hwb
          | mutBorrowDeadRight h1 hd hf hpc hcm =>
              exact WDResX_m469B.mutBorrowDeadRight hs h1 hd hf hpc hcm
          | shrBorrowDeadRight h1 hd hf hcm =>
              exact WDResX_m469B.shrBorrowDeadRight hs h1 hd hf hcm
          | _ => simp_all [Value.toBC]
      | false =>
          have hw : w.toBC.WellFormed D Δ :=
            (BC.Ty.WellFormed.ifThenElse_iff.mp
              (by simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte] using hwf)).2.2
          cases h with
          | refl he =>
              subst he
              refine (ihc A _ hw (.refl rfl)).childS rfl (by simp [Value.IsLiveRes]) (by simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]; exact .step_m519A (.ite1 .nil))
                (fun c' hc' => ?_) fun _ _ hX => by
                  simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
                  exact .ite (by simpa using hX)
              simp only [Value.setChildTuD, Value.toBC, Bool.false_eq_true, ↓reduceIte]
              exact .ifThenElse rfl rfl (.refl rfl) hc'
          | @ifThenElse _ _ _ _ τ₀ τ₁ τ'₀ τ'₁ s' h0 h1 h₀ h₁ =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.ifThenElse.injEq] at h0
              obtain ⟨rfl, rfl, rfl⟩ := h0
              subst h1
              refine (ihc A _ hw h₁).childS rfl (by simp [Value.IsLiveRes]) (.step_m519A (.ite1 .nil)) (fun c' hc' => ?_)
                fun _ _ hX => .ite (by simpa using hX)
              simp only [Value.setChildTuD, Value.toBC, Bool.false_eq_true, ↓reduceIte]
              exact .ifThenElse rfl rfl h₀ hc'
          | mutLoanRight h0 h1 hm => exact WDResX_m469B.mutLoanRight hPs ih h0 h1 hm
          | shrLoanRight h0 h1 hm => exact WDResX_m469B.shrLoanRight hPs ih h0 h1 hm
          | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
              exact WDResX_m469B.resLoanRight hPs ih h1 hd hc1 hc2 hm hw1 hw2
          | resBorrowRight h1 hm hw => exact WDResX_m469B.resBorrowRight hPs ih h1 hm hw
          | mutLoanRightForget h0 h1 hk hf => exact WDResX_m469B.rightForget hPs ih hs h0 h1 hk hf
          | bot h0 h1 hf hcb hwb => exact WDResX_m469B.bot hs h0 h1 hf hcb hwb
          | mutBorrowDeadRight h1 hd hf hpc hcm =>
              exact WDResX_m469B.mutBorrowDeadRight hs h1 hd hf hpc hcm
          | shrBorrowDeadRight h1 hd hf hcm =>
              exact WDResX_m469B.shrBorrowDeadRight hs h1 hd hf hcm
          | _ => simp_all [Value.toBC]

end WDResX_m469B

/-! ### The refined descent -/

/-- **R4d: the refined descent** (round m469B; `wdesc_m404B` with the refined image, m457I's
    `WDescXGoal_m457I` restated): along a loan-spine path the node at the end is reached or the
    descent stops strictly above it at a forgetting rule or Subtype-MutableLoan-RightForget at a
    live lifetime; in both cases the target there has an intact image with no live reservation
    above, or an exposed Subtype-ReservedLoan-Left crossing above, or a reserved type in the image
    at a holder above. -/
theorem wdescX_m469B {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} (hD : D.WellFormed) :
    ∀ (P : PathElems) (v : Value), v.LoanSpineAlong false P →
      ∀ (A : BC.LftSet) (t : BC.Ty), v.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A v.toBC t →
        WDResX_m469B D Δ Γ v P A t
  | [], v, _, A, t, _, h => WDResX_m469B.reach h
  | e :: P, v, hP, A, t, hwf, h => by
      cases v with
      | box w =>
          cases e with
          | deref =>
              exact WDResX_m469B.box (fun A t hw hs => wdescX_m469B hD P _ hP A t hw hs) hP _ A t
                (Nat.lt_succ_self _) hwf h
          | _ => exact hP.elim
      | mutBorrow ℓ' a₀ a τp0 τp w =>
          cases e with
          | deref =>
              exact WDResX_m469B.mutBorrow (fun A t hw hs => wdescX_m469B hD P _ hP A t hw hs) hP
                _ A t (Nat.lt_succ_self _) hwf h
          | _ => exact hP.elim
      | fakeMutLoan a w =>
          cases e with
          | loan =>
              exact WDResX_m469B.fakeMutLoan (fun A t hw hs => wdescX_m469B hD P _ hP A t hw hs)
                hP _ A t (Nat.lt_succ_self _) hwf h
          | _ => exact hP.elim
      | shrLoan vis' ℓ' a w =>
          cases e with
          | loan =>
              cases vis' with
              | true =>
                  exact WDResX_m469B.shrLoanVis
                    (fun A t hw hs => wdescX_m469B hD P _ hP A t hw hs) hP _ A t
                    (Nat.lt_succ_self _) hwf h
              | false =>
                  exact WDResX_m469B.shrLoanHid
                    (fun A t hw hs => wdescX_m469B hD P _ hP A t hw hs) A t hwf h
          | _ => exact hP.elim
      | resLoan res ℓ' a₀ a τp w vis' b₀ b τf τs =>
          cases res with
          | true =>
              cases e with
              | loan =>
                  exact WDResX_m469B.resLoanIn hD
                    (fun A t hw hs => wdescX_m469B hD P _ hP A t hw hs) hP _ A t
                    (Nat.lt_succ_self _) hwf h
              | _ => exact hP.elim
          | false =>
              cases e with
              | _ => exact hP.elim
      | ifThenElse s b' w τi τ =>
          cases e with
          | ifThenElse =>
              exact WDResX_m469B.ite (fun A t hw hs => wdescX_m469B hD P _ hP A t hw hs) hP _ A t
                (Nat.lt_succ_self _) hwf h
          | _ => exact hP.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP'⟩ := id hP
              exact WDResX_m469B.tuple hw (fun A t hw' hs => wdescX_m469B hD P _ hP' A t hw' hs)
                hP _ A t (Nat.lt_succ_self _) hwf h
          | _ => exact hP.elim
      | adt T n cn hdr τs vs ηs ζ φ =>
          cases cn with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨w, hw, hP'⟩ := id hP
                  exact WDResX_m469B.cons hw
                    (fun A t hw' hs => wdescX_m469B hD P _ hP' A t hw' hs) hP _ A t
                    (Nat.lt_succ_self _) hwf h
              | _ => exact hP.elim
          | false =>
              cases e with
              | _ => exact hP.elim
      | activatedResBorrow | activatedResLoan =>
          cases e with
          | loan => exact absurd hP.1 Bool.false_ne_true
          | _ => exact hP.elim
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
      | bot | fnPtr =>
          cases e with
          | _ => exact hP.elim

/-! ### The activation-site descent with the image -/

section Arl

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}

/-- Proof-only (round m469B): **the outcome of inverting the reservation's own typing at its node**
    (`ArlDesc_m329A.leaf` with its peels recorded): the descent state at the node, or a stop at the
    node by a rule of `ArlEscRule_m329A`, its target a peel of the node's target `t`, with the
    rebuild of `t` from below it. -/
def ArlLeafX_m469B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (α β : Option Lifetime)
    (τ_p : BC.Ty) (v_c : Value) (F : BC.Ty) (N : Value) (A : BC.LftSet) (t : BC.Ty) : Prop :=
  ArlGoal_m329A D Δ Γ α β τ_p v_c F N [] A t ∨
  ∃ (A₁ : BC.LftSet) (t₁ : BC.Ty), BC.SubtypeTF D Δ Γ A₁ N.toBC t₁ ∧ BC.Ty.TPeel_m404B t t₁ ∧
    (∀ u : Value, BC.SubtypeTF D Δ Γ A₁ u.toBC t₁ → BC.SubtypeTF D Δ Γ A u.toBC t) ∧
    ArlEscRule_m329A D Δ Γ A₁ N.toBC t₁ []

namespace ArlLeafX_m469B

variable {α β : Option Lifetime} {τ_p : BC.Ty} {v_c : Value} {F : BC.Ty}

/-- A target-side peel at the node. -/
theorem peel {N : Value} {A A' : BC.LftSet} {t t' : BC.Ty}
    (h : ArlLeafX_m469B D Δ Γ α β τ_p v_c F N A' t')
    (hr : ∀ w, BC.SubtypeTF D Δ Γ A' w t' → BC.SubtypeTF D Δ Γ A w t)
    (hpe : ∀ s, BC.Ty.TPeel_m404B t' s → BC.Ty.TPeel_m404B t s) :
    ArlLeafX_m469B D Δ Γ α β τ_p v_c F N A t := by
  rcases h with ⟨Αn, e, hg, hf, hreb⟩ | ⟨A₁, t₁, hs, hp, hreb, hrule⟩
  · exact .inl ⟨Αn, e, hg, hf, fun u v' hu hw => hr _ (hreb u v' hu hw)⟩
  · exact .inr ⟨A₁, t₁, hs, hpe _ hp, fun u hu => hr _ (hreb u hu), hrule⟩

/-- A stop at the node itself. -/
theorem here {N : Value} {A : BC.LftSet} {t : BC.Ty} (hs : BC.SubtypeTF D Δ Γ A N.toBC t)
    (hrule : ArlEscRule_m329A D Δ Γ A N.toBC t []) :
    ArlLeafX_m469B D Δ Γ α β τ_p v_c F N A t :=
  .inr ⟨A, t, hs, .refl, fun _ h => h, hrule⟩

end ArlLeafX_m469B

/-- **The reservation itself, its peels recorded** (round m469B; `ArlDesc_m329A.leaf`). -/
theorem ArlLeafX_m469B.leaf {α β : Option Lifetime} {τ_p : BC.Ty} {v_c : Value} {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {τ_f : BC.Ty} {vis : Bool} {τs_l : List BC.Ty} :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      BC.SubtypeTF D Δ Γ A (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC t →
      ArlLeafX_m469B D Δ Γ α β τ_p v_c (latestFuture τ_f τs_l)
        (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) A t
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t →
          BC.SubtypeTF D Δ Γ A' (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC t' →
          ArlLeafX_m469B D Δ Γ α β τ_p v_c (latestFuture τ_f τs_l)
            (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l) A' t' :=
        fun A' t' h' hs => ArlLeafX_m469B.leaf n A' t' (by omega) hs
      have hs := h
      cases h with
      | refl he =>
          exact ArlLeafX_m469B.here hs (.inr (.inr (.inr (.inr ⟨rfl, by
            subst he
            simp only [Value.toBC]
            exact ⟨_, _, _, _, _, rfl, .inl rfl⟩⟩))))
      | resLoan h0 h1 hge hle hp hc hf hwp =>
          exact ArlLeafX_m469B.here hs (.inr (.inr (.inr (.inr ⟨rfl, _, _, _, _, _, h1,
            .inr ⟨_, _, _, _, _, _, _, _, _, _, h0, h1, hge, hle, hp, hc, hf, hwp⟩⟩))))
      | resLoanLeft h0 _ _ hsub _ hf hm _ =>
          simp only [Value.toBC, BC.Ty.resLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h0
          exact .inl ⟨A, _, hsub, hf, fun u v' hu hw => by
            rw [Write.det hw (.base rfl rfl)]
            exact hu t hm⟩
      | mutLoanRight h0 h1 hm =>
          subst h0 h1
          exact (ih A _ (ABS.sz_mutLoan _ _) hm).peel (fun w hw => .mutLoanRight rfl rfl hw)
            fun _ hp => .mutLoan hp
      | shrLoanRight h0 h1 hm =>
          subst h0 h1
          exact (ih _ _ (ABS.sz_shrLoan _ _) hm).peel (fun w hw => .shrLoanRight rfl rfl hw)
            fun _ hp => .shrLoan hp
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          subst h1
          exact (ih A _ (ABS.sz_resLoan_mutLoan _ _ _ _ _) hm).peel
            (fun w hw => .resLoanRight rfl hd hc1 hc2 hw hw1 hw2) fun _ hp => .resLoan hp
      | resBorrowRight h1 hm hw =>
          subst h1
          exact (ih A _ (ABS.sz_resBorrow _ _ _ _) hm).peel (fun w hw' => .resBorrowRight rfl hw' hw)
            fun _ hp => .resBorrow hp
      | @mutLoanRightForget _ _ _ _ a τ₀ τ' h0 h1 hk hf =>
          by_cases hd : BC.LftDead Γ a
          · rw [BC.LftCtx.kill_eq_of_dead hd] at hk
            subst h0 h1
            exact (ih A _ (ABS.sz_mutLoan _ _) hk).peel (fun w hw => .mutLoanRight rfl rfl hw)
              fun _ hp => .mutLoan hp
          · subst h0
            exact ArlLeafX_m469B.here hs (.inr (.inr (.inr (.inl ⟨a, τ', hd, h1, hk, hf⟩))))
      | bot h0 h1 hf hcb hwb =>
          subst h0
          exact ArlLeafX_m469B.here hs (.inl ⟨_, h1, hf, hcb, hwb⟩)
      | mutBorrowDeadRight h1 hd hf hpc hcm =>
          exact ArlLeafX_m469B.here hs (.inr (.inl ⟨_, _, _, h1, hd, hf, hpc, h1 ▸ hcm⟩))
      | shrBorrowDeadRight h1 hd hf hcm =>
          exact ArlLeafX_m469B.here hs (.inr (.inr (.inl ⟨_, _, h1, hd, hf, h1 ▸ hcm⟩)))
      | _ => simp_all [Value.toBC]

/-- Proof-only (round m469B): **the activation-site descent stops**, with the refined image of the
    stop's target (`ArlEsc_m329A` with `WDImgX_m469B` at the stop). -/
def ArlEscX_m469B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value) (P : PathElems)
    (A : BC.LftSet) (t : BC.Ty) : Prop :=
  ∃ (P₁ P₂ : PathElems) (N : Value) (A₁ : BC.LftSet) (t₁ : BC.Ty),
    P = P₁ ++ P₂ ∧ Read v P₁ N ∧ BC.SubtypeTF D Δ Γ A₁ N.toBC t₁ ∧
    WDImgX_m469B D Δ Γ v t P₁ t₁ ∧ WDGood_m519A D Δ Γ t t₁ ∧
    (∀ u v', BC.SubtypeTF D Δ Γ A₁ u.toBC t₁ → Write v P₁ u v' →
      BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
    ArlEscRule_m329A D Δ Γ A₁ N.toBC t₁ P₂

/-- **The activation-site descent with the image** (round m469B; `arlDesc_m329A` through the refined
    descent): the refined descent to the reservation (`wdescX_m469B`), then the reservation's own
    typing inverted at its node (`ArlLeafX_m469B.leaf`). The outcome is the descent state, or a stop
    with the refined image of its target. -/
theorem arlDescX_m469B (hD : D.WellFormed) {ℓ : LoanId} {α₀ β₀ : Lifetime} {α β : Option Lifetime}
    {τ_p τ_f : BC.Ty} {v_c : Value} {vis : Bool} {τs_l : List BC.Ty} (P : PathElems) (v : Value)
    (hP : v.LoanSpineAlong false P)
    (hrc : Read v P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l)) (A : BC.LftSet) (t : BC.Ty)
    (hwf : v.toBC.WellFormed D Δ) (hs : BC.SubtypeTF D Δ Γ A v.toBC t) :
    ArlGoal_m329A D Δ Γ α β τ_p v_c (latestFuture τ_f τs_l) v P A t ∨
      ArlEscX_m469B D Δ Γ v P A t := by
  rcases wdescX_m469B hD P v hP A t hwf hs with ⟨N, t', A', hrN, hsN, hi, hgd, hreb⟩ |
    ⟨P₁, e, P₂, N, A₁, t₁, hPe, hrN, hsN, hi, hgd, hreb, hrule⟩
  · cases Read.det hrN hrc
    rcases ArlLeafX_m469B.leaf (sizeOf t' + 1) A' t' (Nat.lt_succ_self _) hsN with
      ⟨Αn, e, hg, hf, hreb₀⟩ | ⟨A₁, t₁, hs₁, hpe, hreb₁, hrule⟩
    · refine .inl ⟨Αn, e, hg, hf, fun u v' hu hw => hreb u v' ?_ hw⟩
      exact hreb₀ u u hu (.base rfl rfl)
    · exact .inr ⟨P, [], _, A₁, t₁, by simp, hrN, hs₁, hi.peel_m469B hpe,
        hgd.trans_m519A (.step_m519A hpe.gpath_m504B),
        fun u v' hu hw => hreb u v' (hreb₁ u hu) hw, hrule⟩
  · exact .inr ⟨P₁, e :: P₂, N, A₁, t₁, hPe, hrN, hsN, hi, hgd, hreb, hrule⟩

/-! ### The residue and the refined split -/

/-- `FSpine` continues below a node read along it. -/
theorem Value.FSpine_m404B.suffix_m469B :
    ∀ (R : PathElems) {N y : Value} {S : PathElems}, N.FSpine_m404B (R ++ S) → Read N R y →
      y.FSpine_m404B S
  | [], N, y, S, h, hr => by
      cases Read.det hr (.base rfl rfl)
      exact h
  | e :: R, N, y, S, h, hr => by
      obtain ⟨c, hc, hcs⟩ := Value.FSpine_m404B.cons_child h
      obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hr
      rw [hc] at hc'
      cases hc'
      exact Value.FSpine_m404B.suffix_m469B R hcs hcr

/-- A node continuing a `FSpine` path is no live reservation. -/
theorem Value.FSpine_m404B.notLive_m469B {y : Value} {e : PathElem} {S : PathElems}
    (h : y.FSpine_m404B (e :: S)) : ¬ y.IsLiveRes := by
  cases y with
  | resLoan =>
      cases e with
      | _ => exact h.elim
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow
  | resBorrow | cyclicResBorrow | activatedResBorrow | activatedResLoan | cyclicResLoan | box | adt
  | bot | fnPtr | ifThenElse => simp [Value.IsLiveRes]

/-- A node continuing a loan spine, no live reservation, has no hard initial lifetime. -/
theorem Value.LoanSpineAlong.hardNil_m469B {v : Value} {e : PathElem} {S : PathElems}
    (h : v.LoanSpineAlong false (e :: S)) (hn : ¬ v.IsLiveRes) : v.hardInitLfts = ∅ := by
  cases v with
  | resLoan res =>
      cases res with
      | true => exact absurd trivial hn
      | false =>
          cases e with
          | _ => exact h.elim
  | mutLoan | virtualMutLoan | resBorrow | cyclicResLoan | cyclicResBorrow =>
      cases e with
      | _ => exact h.elim
  | lit | var | tuple | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | activatedResBorrow
  | activatedResLoan | box | adt | bot | fnPtr | ifThenElse => rfl

/-- **No live reservation above the stop makes the written path of a mutable borrow below it along
    a forgettability-transparent path hard-free** (round m469B): on a loan spine only a live
    reservation has a hard initial lifetime, and `FSpine` nodes are none. -/
theorem Value.hardFree_m469B {v N : Value} {P₁ R₁ : PathElems} {ℓ : LoanId} {α₀ : Lifetime}
    {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hL : v.LoanSpineAlong false (P₁ ++ R₁)) (hrN : Read v P₁ N) (hs : N.FSpine_m404B R₁)
    (hr : Read N R₁ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hrf : v.ResFreeAbove_m469B P₁) :
    v.HardFreeAlong_m404B (P₁ ++ R₁) := by
  intro P' S y hPe hry
  cases S with
  | nil =>
      simp only [List.append_nil] at hPe
      subst hPe
      cases Read.det hry (hrN.append hr)
      rfl
  | cons e S =>
      have hy : y.LoanSpineAlong false (e :: S) :=
        Value.LoanSpineAlong.suffix_m404B P' (hPe ▸ hL) hry
      refine hy.hardNil_m469B ?_
      rcases List.append_eq_append_iff.mp hPe with ⟨a', rfl, hR⟩ | ⟨c', hP₁, hS⟩
      · obtain ⟨N', hrN', hry'⟩ := Read.split hry
        cases Read.det hrN' hrN
        exact (Value.FSpine_m404B.suffix_m469B a' (hR ▸ hs) hry').notLive_m469B
      · cases c' with
        | nil =>
            simp only [List.append_nil, List.nil_append] at hP₁ hS
            subst hP₁ hS
            cases Read.det hry hrN
            exact hs.notLive_m469B
        | cons c₀ c' => exact hrf P' c₀ c' y hP₁ hry

/-- Proof-only (round m469B): **ESC-WRAP's residue (i) at the reservation**: the descent reaches the
    end node `N` and stops there at Subtype-MutableLoan-RightForget at a live lifetime (the index gap
    between the rebuild's index and the site's guard index, m438B), with an intact image and no live
    reservation above. -/
def ArlEscAt_m469B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    (P : PathElems) (A : BC.LftSet) (t : BC.Ty) : Prop :=
  ∃ (N : Value) (A₁ : BC.LftSet) (a : Option Lifetime) (τ' : BC.Ty), Read v P N ∧
    BC.SubtypeTF D Δ Γ A₁ N.toBC (.mutLoan a τ') ∧
    (∀ x v', BC.SubtypeTF D Δ Γ A₁ x.toBC (.mutLoan a τ') → Write v P x v' →
      BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
    ¬ BC.LftDead Γ a ∧ BC.SubtypeTF D Δ (Γ.killOpt a) A₁ N.toBC τ' ∧
    BC.Forgettable D Δ Γ A₁ true N.toBC ∧
    WDImgI_m469B D v t P (.mutLoan a τ') ∧ v.ResFreeAbove_m469B P

/-- Proof-only (round m469B): **ESC-WRAP's residue (iii-C)**: a forgetting stop at `N` (read at
    `P₁`), no DEAD-RIGHT-F below it in any transparent direction, whose transparent path towards the
    end of the path ends at a crossed live reservation `u` before any mutable borrow, with an intact
    image at the stop and no live reservation above it. -/
def ArlEscC_m469B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    (P : PathElems) (A : BC.LftSet) (t : BC.Ty) : Prop :=
  ∃ (P₁ R₁ R₂ : PathElems) (N u : Value) (A₁ : BC.LftSet) (t₁ : BC.Ty),
    P = P₁ ++ (R₁ ++ .loan :: R₂) ∧ Read v P₁ N ∧ BC.SubtypeTF D Δ Γ A₁ N.toBC t₁ ∧
    (∀ x v', BC.SubtypeTF D Δ Γ A₁ x.toBC t₁ → Write v P₁ x v' →
      BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
    BC.Forgettable D Δ Γ A₁ false N.toBC ∧
    (∀ N' : Value, BC.Forgettable D Δ Γ A₁ false N'.toBC →
      BC.Compat D N'.toBC N.toBC → BC.SubtypeTF D Δ Γ A₁ N'.toBC t₁) ∧
    ¬ v.ForgMB_m438B P₁ N ∧ N.FSpine_m404B R₁ ∧ Read N R₁ u ∧ u.IsLiveRes ∧
    WDImgI_m469B D v t P₁ t₁ ∧ v.ResFreeAbove_m469B P₁

/-- Proof-only (round m504B, P9′): **the reserved-loan stop at the end node** (the main class of the
    former reserved-type residue, m499I's AD-3 (a)): the descent reaches the end node `N` and `N`'s own
    typing keeps a reserved-loan target `t₁` by Subtype-Refl or the Subtype-ReservedLoan congruence
    (`ResStop_m504B`), with the rebuild of `v ≤ t` from any node below `t₁`. Round m519A: the image is
    intact with no live reservation above, OR a reserved type strictly above (a HOLDER above, m502C's
    crate KH); the path component `WDGood_m519A` of the target is recorded (E-ROUTE's dead clause is
    read off it, at either image). -/
def ArlEscN_m504B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    (P : PathElems) (A : BC.LftSet) (t : BC.Ty) : Prop :=
  ∃ (N : Value) (A₁ : BC.LftSet) (a b : Option BC.LftVar) (p c f : BC.Ty),
    Read v P N ∧ BC.SubtypeTF D Δ Γ A₁ N.toBC (.resLoan a p c b f) ∧
    (∀ u v', BC.SubtypeTF D Δ Γ A₁ u.toBC (.resLoan a p c b f) → Write v P u v' →
      BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
    ResStop_m504B D Δ Γ A₁ N.toBC (.resLoan a p c b f) ∧
    ((WDImgI_m469B D v t P (.resLoan a p c b f) ∧ v.ResFreeAbove_m469B P) ∨
      Value.ResTyAbove_m504B D v t P) ∧
    WDGood_m519A D Δ Γ t (.resLoan a p c b f)

/-- The reserved-loan stop at the end node is a reserved type in the image (round m504B). -/
theorem ArlEscN_m504B.resTyImg_m504B {v : Value} {P : PathElems} {A : BC.LftSet} {t : BC.Ty}
    (h : ArlEscN_m504B D Δ Γ v P A t) : Value.ResTyImg_m469B D v t P := by
  obtain ⟨-, -, a, b, p, c, f, -, -, -, -, ⟨hI, -⟩ | hab, -⟩ := h
  · exact ⟨P, [], _, by simp, hI, trivial⟩
  · exact hab.img_m504B

/-- Proof-only (round m519A): **the forgetting rules** of `ArlEscRule_m329A` (its first three
    disjuncts: Subtype-Bot and the two Dead-Right rules). -/
def ArlEscRuleF_m519A (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (A : BC.LftSet)
    (σ t : BC.Ty) : Prop :=
  (∃ τ_b : BC.Ty, t = .bot τ_b ∧ BC.Forgettable D Δ Γ A false σ ∧ BC.Compat D τ_b σ ∧
    BC.Ty.WellFormed D Δ τ_b) ∨
  (∃ (a : Option Lifetime) (τ_p' τ_c' : BC.Ty), t = .mutBorrow a τ_p' τ_c' ∧ BC.LftDead Γ a ∧
    BC.Forgettable D Δ Γ A false σ ∧ BC.Compat D τ_p' τ_c' ∧ BC.Compat D σ t) ∨
  (∃ (a : Option Lifetime) (τ' : BC.Ty), t = .shrBorrow a τ' ∧ BC.LftDead Γ a ∧
    BC.Forgettable D Δ Γ A false σ ∧ BC.Compat D σ t)

/-- Proof-only (round m519A): **a stop with a reserved type strictly above the end of the path**
    (replaces the bare `Value.ResTyAbove_m504B` of the residue, round m504B): the descent stops at `N`
    (read at `P₁`, rest `P₂`) with the image's reserved type strictly above the end node, and the stop is
    (F) a forgetting rule with no hard-free mutable borrow below the stop in any transparent direction
    (`¬ Value.ForgMB_m438B`) and a transparent path not reaching the end node (`¬ FSpine P₂`) — (a
    forgetting stop below a holder whose transparent path meets a mutable borrow or a live reservation
    first), or (R) Subtype-MutableLoan-RightForget at a live lifetime strictly above the end node. The
    reserved-loan stop at the end node below a holder is no longer here (E-ROUTE, `ArlEscN_m504B`), nor
    is a forgetting stop below a holder whose transparent path reaches the end node (`ArlEscSite_m438B`)
    or one with a hard-free mutable borrow below it (DEAD-RIGHT-F). -/
def ArlAboveRes_m519A (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    (P : PathElems) (A : BC.LftSet) (t : BC.Ty) : Prop :=
  ∃ (P₁ P₂ : PathElems) (N : Value) (A₁ : BC.LftSet) (t₁ : BC.Ty),
    P = P₁ ++ P₂ ∧ Read v P₁ N ∧ BC.SubtypeTF D Δ Γ A₁ N.toBC t₁ ∧
    (∀ u v', BC.SubtypeTF D Δ Γ A₁ u.toBC t₁ → Write v P₁ u v' →
      BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
    Value.ResTyAbove_m504B D v t P ∧
    ((ArlEscRuleF_m519A D Δ Γ A₁ N.toBC t₁ ∧ ¬ v.ForgMB_m438B P₁ N ∧ ¬ N.FSpine_m404B P₂) ∨
      (P₂ ≠ [] ∧ ∃ (a : Option Lifetime) (τ' : BC.Ty), ¬ BC.LftDead Γ a ∧ t₁ = .mutLoan a τ' ∧
        BC.SubtypeTF D Δ (Γ.killOpt a) A₁ N.toBC τ' ∧ BC.Forgettable D Δ Γ A₁ true N.toBC))

/-- A stop with a reserved type strictly above has the reserved type strictly above (round m519A). -/
theorem ArlAboveRes_m519A.above_m519A {v : Value} {P : PathElems} {A : BC.LftSet} {t : BC.Ty}
    (h : ArlAboveRes_m519A D Δ Γ v P A t) : Value.ResTyAbove_m504B D v t P := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hab, -⟩ := h
  exact hab

/-- Proof-only (round m519A): **AD-1 at the end node below a holder** (`ArlEscAt_m469B` with the
    image replaced by a reserved type strictly above): the descent reaches the end node `N` and stops
    there at Subtype-MutableLoan-RightForget at a live lifetime. -/
def ArlEscAtH_m519A (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    (P : PathElems) (A : BC.LftSet) (t : BC.Ty) : Prop :=
  ∃ (N : Value) (A₁ : BC.LftSet) (a : Option Lifetime) (τ' : BC.Ty), Read v P N ∧
    BC.SubtypeTF D Δ Γ A₁ N.toBC (.mutLoan a τ') ∧
    (∀ x v', BC.SubtypeTF D Δ Γ A₁ x.toBC (.mutLoan a τ') → Write v P x v' →
      BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
    ¬ BC.LftDead Γ a ∧ BC.SubtypeTF D Δ (Γ.killOpt a) A₁ N.toBC τ' ∧
    BC.Forgettable D Δ Γ A₁ true N.toBC ∧ Value.ResTyAbove_m504B D v t P

/-- Proof-only (round m469B): **the residue of ESC-WRAP after the refined descent**: (i) at the
    reservation (`ArlEscAt_m469B`), (iii-C) (`ArlEscC_m469B`), or a reserved-loan / reserved-borrow
    type in the declared field type's image at a node of the path (`Value.ResTyImg_m469B`). m438B's
    (iii-H), m404B's (i) strictly above the reservation and (ii) are no residue any more, except
    through that reserved type. Round m504B (P9′): the reserved-loan stop at the end node with an
    intact image (`ArlEscN_m504B`) is a separate disjunct (no longer folded into the reserved type);
    the reserved type of the descent's other stops is STRICTLY above the end node
    (`Value.ResTyAbove_m504B`). Round m519A (holder above): the reserved-loan stop at the end node below
    a holder is `ArlEscN_m504B` too (E-ROUTE applies); the other stops with a reserved type strictly above
    are `ArlAboveRes_m519A` (forgetting stops not giving DEAD-RIGHT-F or ARL-LIFT through the site,
    RightForget strictly above) or AD-1 at the end node below a holder (`ArlEscAtH_m519A`). -/
def ArlEscRes_m469B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    (P : PathElems) (A : BC.LftSet) (t : BC.Ty) : Prop :=
  ArlEscAt_m469B D Δ Γ v P A t ∨ ArlEscC_m469B D Δ Γ v P A t ∨ ArlAboveRes_m519A D Δ Γ v P A t ∨
    ArlEscN_m504B D Δ Γ v P A t ∨ ArlEscAtH_m519A D Δ Γ v P A t

/-- **ESC-WRAP's case split with the refined image, at a stop** (round m469B; `ArlEsc_m329A.split_m438B`
    with the image): a stop of a descent at `N` (read at `P₁`, rest `P₂`) with the refined image of
    its target is (1) a forgetting stop with a mutable borrow below it along a
    forgettability-transparent path on a hard-free written path (DEAD-RIGHT-F), (2) a forgetting stop
    whose transparent path reaches the end of the path (`ArlEscSite_m438B`), (3) when `P₂ = []`, (i)
    at the end node, (4) (iii-C), (5) a stop with a reserved type strictly above
    (`ArlAboveRes_m519A`), (6) when `P₂ = []`, the reserved-loan stop at the end node (`ArlEscN_m504B`,
    intact image or a holder above), or (7) when `P₂ = []`, AD-1 at the end node below a holder. An
    exposed crossing above the stop is an activation site strictly above the end of the path, refuted
    by `hnoAct`; a RightForget stop strictly above with an exact image is refuted by `hrfx`; with no
    live reservation above the stop, a mutable borrow reached below it is hard-free (m438B's (iii-H)
    is gone). Round m519A: below a holder (a reserved type strictly above the stop), a forgetting stop
    still gives (1) or (2) when it can (neither needs the image), and the path component `hgd` is
    carried to (6). -/
theorem ArlEscX_m469B.splitStop_m469B {v : Value} {P₁ P₂ : PathElems} {N : Value}
    {A A₁ : BC.LftSet} {t t₁ : BC.Ty}
    (hP : v.LoanSpineAlong false (P₁ ++ P₂)) (hrN : Read v P₁ N)
    (hsN : BC.SubtypeTF D Δ Γ A₁ N.toBC t₁) (hi : WDImgX_m469B D Δ Γ v t P₁ t₁)
    (hgd : WDGood_m519A D Δ Γ t t₁)
    (hreb : ∀ u v', BC.SubtypeTF D Δ Γ A₁ u.toBC t₁ → Write v P₁ u v' →
      BC.SubtypeTF D Δ Γ A v'.toBC t)
    (hrule : ArlEscRule_m329A D Δ Γ A₁ N.toBC t₁ P₂)
    (hrfx : ∀ (Q₁ Q₂ : PathElems) (N' : Value) (A' : BC.LftSet) (a : Option Lifetime)
      (τ' : BC.Ty), P₁ ++ P₂ = Q₁ ++ Q₂ → Q₂ ≠ [] → Read v Q₁ N' → ¬ BC.LftDead Γ a →
      BC.SubtypeTF D Δ (Γ.killOpt a) A' N'.toBC τ' → BC.Forgettable D Δ Γ A' true N'.toBC →
      ¬ Value.StructAtD D true v t Q₁ (.mutLoan a τ'))
    (hnoAct : ∀ (P₀ S : PathElems), P₁ ++ P₂ = P₀ ++ S → S ≠ [] →
      ¬ Value.SiteActB_m469B D Δ Γ v t P₀) :
    (∃ (P₁' P₂' R : PathElems) (N₀ : Value) (A₀ : BC.LftSet) (t₀ : BC.Ty) (ℓ : LoanId)
        (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      P₁ ++ P₂ = P₁' ++ P₂' ∧ Read v P₁' N₀ ∧
      BC.Forgettable D Δ Γ A₀ false N₀.toBC ∧
      (∀ N' : Value, BC.Forgettable D Δ Γ A₀ false N'.toBC →
        BC.Compat D N'.toBC N₀.toBC → BC.SubtypeTF D Δ Γ A₀ N'.toBC t₀) ∧
      (∀ u v', BC.SubtypeTF D Δ Γ A₀ u.toBC t₀ → Write v P₁' u v' →
        BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
      N₀.FSpine_m404B R ∧ Read N₀ R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      v.HardFreeAlong_m404B (P₁' ++ R)) ∨
    ArlEscSite_m438B D Δ Γ v (P₁ ++ P₂) A t ∨
    (P₂ = [] ∧ ArlEscAt_m469B D Δ Γ v (P₁ ++ P₂) A t) ∨
    ArlEscC_m469B D Δ Γ v (P₁ ++ P₂) A t ∨
    ArlAboveRes_m519A D Δ Γ v (P₁ ++ P₂) A t ∨
    (P₂ = [] ∧ ArlEscN_m504B D Δ Γ v (P₁ ++ P₂) A t) ∨
    (P₂ = [] ∧ ArlEscAtH_m519A D Δ Γ v (P₁ ++ P₂) A t) := by
  have hP₂ : N.LoanSpineAlong false P₂ := Value.LoanSpineAlong.suffix_m404B P₁ hP hrN
  /- the image: intact with no live reservation above, or a reserved type strictly above (an
     exposed crossing above is an activation site strictly above the end, refuted) -/
  have hi' : (WDImgI_m469B D v t P₁ t₁ ∧ v.ResFreeAbove_m469B P₁) ∨
      ∀ S, Value.ResTyAbove_m504B D v t (P₁ ++ S) := by
    rcases hi with h | hc | hr
    · exact .inl h
    · rcases hc.site_m469B with ⟨P₀, P₁', rfl, hs⟩ | hr'
      · exact absurd hs (hnoAct P₀ (.loan :: P₁' ++ P₂) (by simp) (by simp))
      · exact .inr hr'.above_m504B
    · exact .inr hr.above_m504B
  /- the rule: forgetting, RightForget at a live lifetime, or the reserved-loan target -/
  have hsplit : ArlEscRuleF_m519A D Δ Γ A₁ N.toBC t₁ ∨
      (∃ (a : Option Lifetime) (τ' : BC.Ty), ¬ BC.LftDead Γ a ∧ t₁ = .mutLoan a τ' ∧
        BC.SubtypeTF D Δ (Γ.killOpt a) A₁ N.toBC τ' ∧ BC.Forgettable D Δ Γ A₁ true N.toBC) ∨
      (P₂ = [] ∧ ∃ (a b : Option BC.LftVar) (p c f : BC.Ty), t₁ = .resLoan a p c b f ∧
        ResStop_m504B D Δ Γ A₁ N.toBC t₁) := by
    rcases hrule with h | h | h | h | h
    · exact .inl (.inl h)
    · exact .inl (.inr (.inl h))
    · exact .inl (.inr (.inr h))
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  rcases hsplit with hF | ⟨a, τ', hd, rfl, hk, hf⟩ | ⟨rfl, a, b, p, c, f, rfl, hrs⟩
  · /- a forgetting rule re-types a forgettable compatible rewrite -/
    obtain ⟨hf, hre⟩ : BC.Forgettable D Δ Γ A₁ false N.toBC ∧
        ∀ N' : Value, BC.Forgettable D Δ Γ A₁ false N'.toBC →
          BC.Compat D N'.toBC N.toBC → BC.SubtypeTF D Δ Γ A₁ N'.toBC t₁ := by
      rcases hF with ⟨τ_b, rfl, hf, hcb, hwb⟩ | ⟨a, τ_p', τ_c', rfl, hd, hf, hpc, hcm⟩ |
          ⟨a, τ', rfl, hd, hf, hcm⟩
      · exact ⟨hf, fun N' hf' hc' => .bot rfl rfl hf' (hcb.trans hc'.symm) hwb⟩
      · exact ⟨hf, fun N' hf' hc' => .mutBorrowDeadRight rfl hd hf' hpc (hc'.trans hcm)⟩
      · exact ⟨hf, fun N' hf' hc' => .shrBorrowDeadRight rfl hd hf' (hc'.trans hcm)⟩
    by_cases hg : v.ForgMB_m438B P₁ N
    · obtain ⟨R, ℓ, α₀, α, τ_p_0, τ_p, w, hs, hr, hh⟩ := hg
      exact .inl ⟨P₁, P₂, R, N, A₁, t₁, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, hrN, hf, hre, hreb, hs,
        hr, hh⟩
    by_cases hs : N.FSpine_m404B P₂
    · exact .inr (.inl ⟨P₁, P₂, N, A₁, t₁, rfl, hrN, hf, hre, hreb, hs, hg⟩)
    rcases hi' with ⟨hI, hrf⟩ | hab
    · rcases Value.LoanSpineAlong.firstMB_m404B P₂ N hP₂ with
        ⟨R₁, R₂, ℓ, α₀, α, τ_p_0, τ_p, w, rfl, hs', hr⟩ | ⟨R₁, R₂, u, rfl, hs', hr, hu⟩ | hs'
      · have hL : v.LoanSpineAlong false (P₁ ++ R₁) :=
          Value.LoanSpineAlong.prefix_m322B (S := .deref :: R₂) (by simpa using hP)
        exact absurd ⟨R₁, ℓ, α₀, α, τ_p_0, τ_p, w, hs', hr,
          Value.hardFree_m469B hL hrN hs' hr hrf⟩ hg
      · exact .inr (.inr (.inr (.inl ⟨P₁, R₁, R₂, N, u, A₁, t₁, rfl, hrN, hsN, hreb, hf, hre, hg,
          hs', hr, hu, hI, hrf⟩)))
      · exact absurd hs' hs
    · exact .inr (.inr (.inr (.inr (.inl ⟨P₁, P₂, N, A₁, t₁, rfl, hrN, hsN, hreb, hab P₂,
        .inl ⟨hF, hg, hs⟩⟩))))
  · /- Subtype-MutableLoan-RightForget at a live lifetime -/
    by_cases hP₂e : P₂ = []
    · subst hP₂e
      rcases hi' with ⟨hI, hrf⟩ | hab
      · refine .inr (.inr (.inl ⟨rfl, ?_⟩))
        rw [List.append_nil]
        exact ⟨N, A₁, a, τ', hrN, hsN, fun x v' hx hw => hreb x v' hx hw, hd, hk, hf, hI, hrf⟩
      · refine .inr (.inr (.inr (.inr (.inr (.inr ⟨rfl, ?_⟩)))))
        rw [List.append_nil]
        exact ⟨N, A₁, a, τ', hrN, hsN, fun x v' hx hw => hreb x v' hx hw, hd, hk, hf,
          by simpa using hab []⟩
    · have hR : P₂ ≠ [] ∧ ∃ (a' : Option Lifetime) (τ'' : BC.Ty), ¬ BC.LftDead Γ a' ∧
          BC.Ty.mutLoan a τ' = .mutLoan a' τ'' ∧
          BC.SubtypeTF D Δ (Γ.killOpt a') A₁ N.toBC τ'' ∧ BC.Forgettable D Δ Γ A₁ true N.toBC :=
        ⟨hP₂e, a, τ', hd, rfl, hk, hf⟩
      rcases hi' with ⟨hI, hrf⟩ | hab
      · rcases hI.sad_m469B with hS | ⟨Z, hZ, hres⟩
        · exact absurd hS (hrfx P₁ P₂ N A₁ a τ' rfl hP₂e hrN hd hk hf)
        · exact .inr (.inr (.inr (.inr (.inl ⟨P₁, P₂, N, A₁, _, rfl, hrN, hsN, hreb,
            ⟨P₁, P₂, Z, rfl, hP₂e, hZ, hres⟩, .inr hR⟩))))
      · exact .inr (.inr (.inr (.inr (.inl ⟨P₁, P₂, N, A₁, _, rfl, hrN, hsN, hreb, hab P₂,
          .inr hR⟩))))
  · /- round m504B (P9′): the reserved-loan stop at the end node, its rule recorded; round m519A:
       below a holder too, with the path component -/
    refine .inr (.inr (.inr (.inr (.inr (.inl ⟨rfl, ?_⟩)))))
    rw [List.append_nil]
    rcases hi' with ⟨hI, hrf⟩ | hab
    · exact ⟨N, A₁, a, b, p, c, f, hrN, hsN, fun u v' hu hw => hreb u v' hu hw, hrs,
        .inl ⟨hI, hrf⟩, hgd⟩
    · exact ⟨N, A₁, a, b, p, c, f, hrN, hsN, fun u v' hu hw => hreb u v' hu hw, hrs,
        .inr (by simpa using hab []), hgd⟩

/-- **ESC-WRAP's case split with the refined image** (round m469B; `ArlEsc_m329A.split_m438B` on
    `ArlEscX_m469B`, through `ArlEscX_m469B.splitStop_m469B`): DEAD-RIGHT-F, the site case
    `ArlEscSite_m438B`, or the residue `ArlEscRes_m469B`. -/
theorem ArlEscX_m469B.split_m469B {v : Value} {P : PathElems} {A : BC.LftSet} {t : BC.Ty}
    (hP : v.LoanSpineAlong false P) (h : ArlEscX_m469B D Δ Γ v P A t)
    (hrfx : ∀ (P₁ P₂ : PathElems) (N : Value) (A₁ : BC.LftSet) (a : Option Lifetime) (τ' : BC.Ty),
      P = P₁ ++ P₂ → P₂ ≠ [] → Read v P₁ N → ¬ BC.LftDead Γ a →
      BC.SubtypeTF D Δ (Γ.killOpt a) A₁ N.toBC τ' → BC.Forgettable D Δ Γ A₁ true N.toBC →
      ¬ Value.StructAtD D true v t P₁ (.mutLoan a τ'))
    (hnoAct : ∀ (P₀ S : PathElems), P = P₀ ++ S → S ≠ [] →
      ¬ Value.SiteActB_m469B D Δ Γ v t P₀) :
    (∃ (P₁ P₂ R : PathElems) (N : Value) (A₁ : BC.LftSet) (t₁ : BC.Ty) (ℓ : LoanId)
        (α₀ : Lifetime) (α : Option Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      P = P₁ ++ P₂ ∧ Read v P₁ N ∧
      BC.Forgettable D Δ Γ A₁ false N.toBC ∧
      (∀ N' : Value, BC.Forgettable D Δ Γ A₁ false N'.toBC →
        BC.Compat D N'.toBC N.toBC → BC.SubtypeTF D Δ Γ A₁ N'.toBC t₁) ∧
      (∀ u v', BC.SubtypeTF D Δ Γ A₁ u.toBC t₁ → Write v P₁ u v' →
        BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
      N.FSpine_m404B R ∧ Read N R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
      v.HardFreeAlong_m404B (P₁ ++ R)) ∨
    ArlEscSite_m438B D Δ Γ v P A t ∨
    ArlEscRes_m469B D Δ Γ v P A t := by
  obtain ⟨P₁, P₂, N, A₁, t₁, rfl, hrN, hsN, hi, hgd, hreb, hrule⟩ := h
  rcases ArlEscX_m469B.splitStop_m469B hP hrN hsN hi hgd hreb hrule hrfx hnoAct with
    hdr | hs | ⟨-, hat⟩ | hC | hRT | ⟨-, hN⟩ | ⟨-, hH⟩
  · exact .inl hdr
  · exact .inr (.inl hs)
  · exact .inr (.inr (.inl hat))
  · exact .inr (.inr (.inr (.inl hC)))
  · exact .inr (.inr (.inr (.inr (.inl hRT))))
  · exact .inr (.inr (.inr (.inr (.inr (.inl hN)))))
  · exact .inr (.inr (.inr (.inr (.inr (.inr hH)))))

end Arl

/-- Proof-only (round m501B, P-SR): **`RfSiteRes_m438B` with its first disjunct only** — a forgetting
    stop `N` at `P₁` whose transparent path `R` reaches the RightForget node `M`, no DEAD-RIGHT-F below
    it, and the stop's forgettability NOT reaching `M` inside an indirection (`¬ Value.ForgIn_m438B`).
    (`RfSiteRes_m438B`'s second disjunct, no live mutable-loan image at the site, is the
    reserved-type residue `Value.ResTyImg_m469B` by `Value.noSiteMutRes_m499I`.) -/
def RfSiteResF_m501B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    (P : PathElems) (A : BC.LftSet) (t : BC.Ty) (M : Value) : Prop :=
  ∃ (P₁ R : PathElems) (N : Value) (A₁ : BC.LftSet) (t₁ : BC.Ty),
    P = P₁ ++ R ∧ Read v P₁ N ∧ BC.Forgettable D Δ Γ A₁ false N.toBC ∧
    (∀ N' : Value, BC.Forgettable D Δ Γ A₁ false N'.toBC →
      BC.Compat D N'.toBC N.toBC → BC.SubtypeTF D Δ Γ A₁ N'.toBC t₁) ∧
    (∀ u v', BC.SubtypeTF D Δ Γ A₁ u.toBC t₁ → Write v P₁ u v' →
      BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
    N.FSpine_m404B R ∧ ¬ v.ForgMB_m438B P₁ N ∧ ¬ Value.ForgIn_m438B D Δ Γ N R M A₁

/-- Proof-only (round m519A, IMG-CHAIN; `reports/bc3-wA-m519.md`): **RF-c(i) narrowed**
    (`RfSiteResF_m501B` with a reason): the transparent path `R` from the forgetting stop to the
    RightForget node `M` crosses a step that is not a value-level loan (a tuple component, a constructed
    field, a conditional), or is empty (the stop is `M` itself), or the declared field type's image at
    the site is a reserved type. Along a non-empty path of value-level loans with no reserved image the
    stop is itself a realizable RightForget site strictly above `M` (`Cleanup/RfImg519.lean`), refuted
    by the site's outermost clause. -/
def RfSiteResL_m519A (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    (P : PathElems) (A : BC.LftSet) (t : BC.Ty) (M : Value) : Prop :=
  ∃ (P₁ R : PathElems) (N : Value) (A₁ : BC.LftSet) (t₁ : BC.Ty),
    P = P₁ ++ R ∧ Read v P₁ N ∧ BC.Forgettable D Δ Γ A₁ false N.toBC ∧
    (∀ N' : Value, BC.Forgettable D Δ Γ A₁ false N'.toBC →
      BC.Compat D N'.toBC N.toBC → BC.SubtypeTF D Δ Γ A₁ N'.toBC t₁) ∧
    (∀ u v', BC.SubtypeTF D Δ Γ A₁ u.toBC t₁ → Write v P₁ u v' →
      BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
    N.FSpine_m404B R ∧ ¬ v.ForgMB_m438B P₁ N ∧ ¬ Value.ForgIn_m438B D Δ Γ N R M A₁ ∧
    ((¬ ∀ e ∈ R, e = .loan) ∨ R = [] ∨ Value.ResTyImg_m469B D v t P)

end BorrowCheck.LLBCA
