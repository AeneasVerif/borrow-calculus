module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.KitE2Call

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # The kit along a relocation of its subjects (R27.30 §4)

`reports/bc3-hcs-design-v17.md` R27.30 §4. After `dead_forms` became derived (R27.30 §1), the kit
`Env.SimKitH` owes only the stored conjuncts `Env.SimKitB` and `dead_forms_outer`. A step whose every
dead plain subject outside the current frame is a subject of the source, with the same chain
exemption and frame class, keeping the hidden lifetimes and anchor pairs, keeps it
(`Env.DeadFormsOuter.of_perm_w2`, `E2OuterPerm.lean`):
* `Env.SimKitH.of_relocate`: the kit transport;
* `Env.e2Corr_stack_w2`: the correspondence of a stack collapse (Op-Tuple, Op-Cons: the top held
  values become the children of one held value), `Env.SimKitH.stack_w2`;
* `Env.E2Corr_w2` (the correspondence as a relation, `Env.E2Corr_w2.trans`) and
  `Env.e2Corr_wrapHead_w2` (wrapping the held head into a node that is no plain mutable borrow:
  Rv-MutableBorrow, composed with the move `Env.e2Corr_envWriteHead_cE2`). -/

/-- **`Env.SimKitH.of_relocate`**: the kit of `Ω'_(H')` from `dead_forms_outer` of `Ω_H` (derived,
    `Env.SimInvariant.deadFormsOuter`), the stored conjuncts `hkB` of the target, the hidden lifetimes and anchor pairs kept (up to permutation), and a
    correspondence `hcorr` of the subjects of `dead_forms_outer` and `pinned_dead_forms`. -/
theorem Env.SimKitH.of_relocate {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held held' : List Value} {Ω Ω' : Env}
    (hdo : Env.DeadFormsOuter D Δ Γ (Env.consAnonList held Ω))
    (hkB : Env.SimKitB D Δ Γ (Env.consAnonList held' Ω'))
    (hH : ∀ a, a ∈ (Env.consAnonList held' Ω').hidden ↔ a ∈ (Env.consAnonList held Ω).hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList held' Ω').anchors ↔ p ∈ (Env.consAnonList held Ω).anchors)
    (hcorr : ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      EnvRead (Env.consAnonList held' Ω') π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      ¬ (Env.consAnonList held' Ω').InsideFoldedHidingChain π' α₀ →
      ((Env.consAnonList held' Ω').OutsideCurFrame π' ∨
        (Env.consAnonList held' Ω').EntersPinnedContent π') →
      ∃ π, EnvRead (Env.consAnonList held Ω) π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧
        ¬ (Env.consAnonList held Ω).InsideFoldedHidingChain π α₀ ∧
        ((Env.consAnonList held' Ω').OutsideCurFrame π' →
          (Env.consAnonList held Ω).OutsideCurFrame π) ∧
        ((Env.consAnonList held' Ω').EntersPinnedContent π' →
          (Env.consAnonList held Ω).EntersPinnedContent π))
    (hU : Ω'.upConstraints = Ω.upConstraints := by rfl) :
    Env.SimKitH D Δ Γ held' Ω' :=
  ⟨hkB.pmbAnchorsHidden, hkB.phiFoldExists,
    .of_deadFormsOuter (Env.DeadFormsOuter.of_perm_w2 hdo hH hA hcorr
      (by simpa only [Env.upConstraints_consAnonList] using hU))⟩

/-- **The subjects of a stack collapse** (Op-Tuple, Op-Cons): `Env.consAnon w X`, whose node `w`
    is no mutable borrow and whose children are visible and among `vals`, has the subjects of
    `Env.consAnonList vals.reverse X`: below `w` those of the corresponding stack value, the others
    at the same binding, shifted by `vals.length - 1`. -/
theorem Env.e2Corr_stack_w2 {X : Env} {vals : List Value} {w : Value}
    (hw : ∀ e c, w.childAt e = some c → c ∈ vals ∧ w.VisibleAlong [e])
    (hwMB : ∀ ℓ α₀ α τ_p_0 τ_p u, w ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p u)
    (hch : ∀ α₀, Env.chain (Env.consAnon w X) α₀ = Env.chain (Env.consAnonList vals.reverse X) α₀) :
    ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (u : Value),
      EnvRead (Env.consAnon w X) π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p u) →
      ¬ (Env.consAnon w X).InsideFoldedHidingChain π' α₀ →
      ((Env.consAnon w X).OutsideCurFrame π' ∨ (Env.consAnon w X).EntersPinnedContent π') →
      ∃ π, EnvRead (Env.consAnonList vals.reverse X) π (.mutBorrow ℓ α₀ none τ_p_0 τ_p u) ∧
        ¬ (Env.consAnonList vals.reverse X).InsideFoldedHidingChain π α₀ ∧
        ((Env.consAnon w X).OutsideCurFrame π' →
          (Env.consAnonList vals.reverse X).OutsideCurFrame π) ∧
        ((Env.consAnon w X).EntersPinnedContent π' →
          (Env.consAnonList vals.reverse X).EntersPinnedContent π) := by
  rintro ⟨k, Q⟩ ℓ α₀ τ_p_0 τ_p u hr hex -
  obtain ⟨b₁, v₁, hb₁, hrd⟩ := EnvRead.iff_bindings.mp hr
  simp only at hb₁ hrd
  have hcurT : (Env.consAnon w X).curFrame.bindings.length = X.curFrame.bindings.length + 1 := by
    simp
  have hcurS := Env.consAnonList_curFrame_length vals.reverse X
  cases k with
  | zero =>
      rw [Env.bindings_consAnon, List.getElem?_cons_zero] at hb₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
      cases Q with
      | nil => exact absurd (Read.det hrd (.base rfl rfl)).symm (hwMB ℓ α₀ none τ_p_0 τ_p u)
      | cons e S =>
          obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hrd
          obtain ⟨hmem, hvis⟩ := hw e c hc
          obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp (List.mem_reverse.mpr hmem)
          have hjlt : j < vals.reverse.length := (List.getElem?_eq_some_iff.mp hj).1
          have hbS : (Env.consAnonList vals.reverse X).bindings[j]? = some (.anon, c) := by
            rw [Env.bindings_consAnonList, List.getElem?_append_left (by simpa using hjlt),
              List.getElem?_map, hj]
            rfl
          obtain ⟨hc₁, hc₂, hc₃⟩ := Env.corr_cE2 (Ω := Env.consAnonList vals.reverse X)
            (Ω' := Env.consAnon w X) (π := ⟨j, S⟩) (π' := ⟨0, e :: S⟩) (b' := .anon) (A := []) (A' := [e])
            (S := S) hbS (by simp) rfl rfl (.base rfl rfl)
            (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩) (Value.visibleAlong_nil _) hvis hch
          refine ⟨⟨j, S⟩, (hc₁ _).mp hr, fun h => hex ((hc₂ α₀).mpr h), fun ho => ?_, hc₃.mp⟩
          unfold Env.OutsideCurFrame at ho
          simp only at ho
          omega
  | succ j =>
      have hb : (Env.consAnonList vals.reverse X).bindings[j + vals.length]? = some (b₁, v₁) := by
        rw [Env.bindings_consAnonList, List.getElem?_append_right (by simp)]
        simpa using hb₁
      obtain ⟨hc₁, hc₂, hc₃⟩ := Env.corr_same_cE2 (π := ⟨j + vals.length, Q⟩) (π' := ⟨j + 1, Q⟩)
        hb hb₁ rfl hch
      refine ⟨⟨j + vals.length, Q⟩, (hc₁ _).mp hr, fun h => hex ((hc₂ α₀).mpr h), fun ho => ?_,
        hc₃.mp⟩
      unfold Env.OutsideCurFrame at ho ⊢
      simp only [List.length_reverse] at hcurS ho ⊢
      omega

/-- **The kit across a stack collapse** (Op-Tuple, Op-Cons): the top held values `vals` (the source's
    held list `held₀` being `vals.reverse ++ held`, `hsrc`) become the children of the held value
    `w`, keeping the hidden lifetimes and the anchor pairs. -/
theorem Env.SimKitH.stack_w2 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {held₀ held vals : List Value} {cur : Env} {w : Value}
    (hdo : Env.DeadFormsOuter D Δ Γ (Env.consAnonList held₀ cur))
    (hsrc : Env.consAnonList held₀ cur = Env.consAnonList vals.reverse (Env.consAnonList held cur))
    (hkB : Env.SimKitB D Δ Γ (Env.consAnonList (w :: held) cur))
    (hw : ∀ e c, w.childAt e = some c → c ∈ vals ∧ w.VisibleAlong [e])
    (hwMB : ∀ ℓ α₀ α τ_p_0 τ_p u, w ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p u)
    (hH : ∀ a, a ∈ (Env.consAnonList (w :: held) cur).hidden ↔ a ∈ (Env.consAnonList held₀ cur).hidden)
    (hA : ∀ p, p ∈ (Env.consAnonList (w :: held) cur).anchors ↔
      p ∈ (Env.consAnonList held₀ cur).anchors) :
    Env.SimKitH D Δ Γ (w :: held) cur := by
  refine Env.SimKitH.of_relocate hdo hkB hH hA ?_
  rw [hsrc] at hH hA ⊢
  exact Env.e2Corr_stack_w2 hw hwMB (Env.chain_congr_perm hH hA)

/-- The correspondence of the subjects of `dead_forms_outer` and `pinned_dead_forms` from a target
    `E'` to a source `E` (the premise `hcorr` of `Env.SimKitH.of_relocate`). -/
def Env.E2Corr_w2 (E' E : Env) : Prop :=
  ∀ (π' : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
    EnvRead E' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) → ¬ E'.InsideFoldedHidingChain π' α₀ →
    (E'.OutsideCurFrame π' ∨ E'.EntersPinnedContent π') →
    ∃ π, EnvRead E π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧ ¬ E.InsideFoldedHidingChain π α₀ ∧
      (E'.OutsideCurFrame π' → E.OutsideCurFrame π) ∧
      (E'.EntersPinnedContent π' → E.EntersPinnedContent π)

/-- Correspondences compose. -/
theorem Env.E2Corr_w2.trans {E' E₁ E : Env} (h₂ : Env.E2Corr_w2 E' E₁) (h₁ : Env.E2Corr_w2 E₁ E) :
    Env.E2Corr_w2 E' E := by
  intro π' ℓ α₀ τ_p_0 τ_p w hr hex hc
  obtain ⟨π₁, hr₁, hex₁, ho₁, he₁⟩ := h₂ π' ℓ α₀ τ_p_0 τ_p w hr hex hc
  obtain ⟨π, hr₀, hex₀, ho₀, he₀⟩ := h₁ π₁ ℓ α₀ τ_p_0 τ_p w hr₁ hex₁ (hc.imp ho₁ he₁)
  exact ⟨π, hr₀, hex₀, fun h => ho₀ (ho₁ h), fun h => he₀ (he₁ h)⟩

/-- **Wrapping the held head** `v ↦ u` (`u`'s only child is `v`, visible), `u` being no *plain*
    mutable borrow (a mutable borrow with a view lifetime, as created by Rv-MutableBorrow, is no
    subject): the subjects of `Env.consAnon u X` are those of `Env.consAnon v X`
    (`Env.e2Corr_wrapHead_cE2` with the weaker node condition). -/
theorem Env.e2Corr_wrapHead_w2 {X : Env} {u v : Value} {e₀ : PathElem}
    (hwr : Value.WrapOf u v e₀) (huMB : ∀ ℓ α₀ τ_p_0 τ_p w, u ≠ .mutBorrow ℓ α₀ none τ_p_0 τ_p w)
    (hch : ∀ α₀, Env.chain (Env.consAnon u X) α₀ = Env.chain (Env.consAnon v X) α₀) :
    Env.E2Corr_w2 (Env.consAnon u X) (Env.consAnon v X) := by
  rintro ⟨k, Q⟩ ℓ α₀ τ_p_0 τ_p w hr hex -
  have hout : ∀ j R, (Env.consAnon u X).OutsideCurFrame ⟨j, R⟩ →
      (Env.consAnon v X).OutsideCurFrame ⟨j, R⟩ := fun j R h => by
    unfold Env.OutsideCurFrame at h ⊢
    simpa [Env.consAnon] using h
  obtain ⟨b₁, v₁, hb₁, hrd⟩ := EnvRead.iff_bindings.mp hr
  simp only at hb₁ hrd
  cases k with
  | zero =>
      rw [Env.bindings_consAnon, List.getElem?_cons_zero] at hb₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
      rcases hwr.read_cases hrd with ⟨-, he⟩ | ⟨S, rfl, -⟩
      · exact absurd he.symm (huMB ℓ α₀ τ_p_0 τ_p w)
      · obtain ⟨hc₁, hc₂, hc₃⟩ := Env.corr_cE2 (Ω := Env.consAnon v X) (Ω' := Env.consAnon u X)
          (π := ⟨0, S⟩) (π' := ⟨0, e₀ :: S⟩) (b := .anon) (b' := .anon) (A := []) (A' := [e₀])
          (S := S) (by simp) (by simp) rfl rfl (.base rfl rfl) hwr.read_child
          (Value.visibleAlong_nil _) hwr.visible hch
        exact ⟨⟨0, S⟩, (hc₁ _).mp hr, fun h => hex ((hc₂ α₀).mpr h), hout 0 S, hc₃.mp⟩
  | succ j =>
      have hb : (Env.consAnon v X).bindings[j + 1]? = some (b₁, v₁) := by simpa using hb₁
      obtain ⟨hc₁, hc₂, hc₃⟩ := Env.corr_same_cE2 (π := ⟨j + 1, Q⟩) (π' := ⟨j + 1, Q⟩) hb hb₁ rfl
        hch
      exact ⟨⟨j + 1, Q⟩, (hc₁ _).mp hr, fun h => hex ((hc₂ α₀).mpr h), hout (j + 1) Q, hc₃.mp⟩

/-- **The subjects of a wrap in place, with a leaf pushed** (Rv-ReservedBorrow,
    Rv-SharedBorrow-*): the value `v` at a visible path `P` of a current-frame binding `i` of `Ω` is
    wrapped in place by `nt` (`nt`'s only child is `v`, along `e₀`; `nt` is no plain mutable borrow),
    and a value `h'` holding no plain mutable borrow is pushed. Every target subject is a subject of
    `Ω`: below the wrapper at `P ++ e₀ :: S`, the one at `P ++ S`; elsewhere the same. -/
theorem Env.e2Corr_wrapPlaceHead_w2 {Ω : Env} {i : Nat} {b : Binder}
    {root root' nt v h' : Value} {P : PathElems} {e₀ : PathElem}
    (hi : Ω.bindings[i]? = some (b, root)) (hicur : i < Ω.curFrame.bindings.length)
    (hw : Write root P nt root') (hv : root.VisibleAlong P) (hrv : Read root P v)
    (hwr : Value.WrapOf nt v e₀)
    (hntMB : ∀ ℓ α₀ τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ none τ_p_0 τ_p w)
    (hleaf : ∀ S ℓ α₀ τ_p_0 τ_p w, ¬ Read h' S (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hch : ∀ α₀, Env.chain (Env.consAnon h' (Ω.update i root')) α₀ = Env.chain Ω α₀) :
    Env.E2Corr_w2 (Env.consAnon h' (Ω.update i root')) Ω := by
  set E' := Env.consAnon h' (Ω.update i root') with hE'
  have hcur' : E'.curFrame.bindings.length = Ω.curFrame.bindings.length + 1 := by
    rw [hE', Env.curFrame_consAnon]
    simp only [Env.consAnon, Env.bindings_cons_binding, List.length_cons]
    rw [Env.curFrame_bindings_length_update]
  have fin : ∀ (π' π : Path) (ℓ : LoanId) (α₀ : Lifetime) (τ_p_0 τ_p : BC.Ty) (w : Value),
      ((∀ x, EnvRead E' π' x ↔ EnvRead Ω π x) ∧
        (∀ α₀, E'.InsideFoldedHidingChain π' α₀ ↔ Ω.InsideFoldedHidingChain π α₀) ∧
        (E'.EntersPinnedContent π' ↔ Ω.EntersPinnedContent π)) →
      (E'.OutsideCurFrame π' → Ω.OutsideCurFrame π) →
      EnvRead E' π' (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) → ¬ E'.InsideFoldedHidingChain π' α₀ →
      ∃ π, EnvRead Ω π (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) ∧ ¬ Ω.InsideFoldedHidingChain π α₀ ∧
        (E'.OutsideCurFrame π' → Ω.OutsideCurFrame π) ∧
        (E'.EntersPinnedContent π' → Ω.EntersPinnedContent π) :=
    fun π' π ℓ α₀ τ_p_0 τ_p w hc ho hr hex =>
      ⟨π, (hc.1 _).mp hr, fun h => hex ((hc.2.1 α₀).mpr h), ho, hc.2.2.mp⟩
  intro π' ℓ α₀ τ_p_0 τ_p w hr hex hcond
  obtain ⟨k, Q⟩ := π'
  obtain ⟨b₁, v₁, hb₁, hrd⟩ := EnvRead.iff_bindings.mp hr
  simp only at hb₁ hrd
  cases k with
  | zero =>
      rw [hE', Env.bindings_consAnon, List.getElem?_cons_zero] at hb₁
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
      exact absurd hrd (hleaf Q ℓ α₀ τ_p_0 τ_p w)
  | succ j =>
      rw [hE', Env.consAnon_update_getElem?_cE2 hi] at hb₁
      by_cases hj : j = i
      · subst hj
        rw [if_pos rfl] at hb₁
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
        have hnout : ¬ E'.OutsideCurFrame ⟨j + 1, Q⟩ := by
          unfold Env.OutsideCurFrame
          rw [hcur']
          simp only
          omega
        have hbE' : E'.bindings[j + 1]? = some (b, root') := by
          rw [hE', Env.consAnon_update_getElem?_cE2 hi, if_pos rfl]
        rcases Write.corr_cE2 hw hv hrd with ⟨-, hrd₀, hifh, hent⟩ | ⟨S, rfl, hn, hv', hrP⟩ |
            ⟨S, -, -, hnent⟩
        · refine ⟨⟨j, Q⟩, EnvRead.iff_bindings.mpr ⟨b, root, hi, hrd₀⟩, fun h => hex ?_,
            fun h => absurd h hnout, fun h => ?_⟩
          · rw [Env.insideFoldedHidingChain_iff_value] at h ⊢
            obtain ⟨b₂, v₂, hb₂, hin⟩ := h
            simp only at hb₂
            rw [hi] at hb₂
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₂)
            exact ⟨b, root', hbE', by rw [hch α₀]; exact (hifh α₀ _).mpr hin⟩
          · rw [Env.entersPinnedContent_iff_cE2] at h ⊢
            obtain ⟨b₂, v₂, hb₂, hin⟩ := h
            simp only at hb₂
            rw [hbE'] at hb₂
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₂)
            exact ⟨b, root, hi, hent.mp hin⟩
        · rcases hwr.read_cases hn with ⟨-, he⟩ | ⟨S', rfl, hS'⟩
          · exact absurd he.symm (hntMB ℓ α₀ τ_p_0 τ_p w)
          · have hrP' : Read root' (P ++ [e₀]) v := hrP.append hwr.read_child
            have hvP' : root'.VisibleAlong (P ++ [e₀]) := hv'.append hrP hwr.visible
            exact fin _ ⟨j, P ++ S'⟩ ℓ α₀ τ_p_0 τ_p w
              (Env.corr_cE2 (A := P) (A' := P ++ [e₀]) (S := S') hi hbE' rfl
                (by simp) hrv hrP' hv hvP' hch)
              (fun h => absurd h hnout) hr hex
        · exfalso
          rcases hcond with h | h
          · exact hnout h
          · rw [Env.entersPinnedContent_iff_cE2] at h
            obtain ⟨b₂, v₂, hb₂, hin⟩ := h
            simp only at hb₂
            rw [hbE'] at hb₂
            obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₂)
            exact hnent hin
      · rw [if_neg hj] at hb₁
        have hbE' : E'.bindings[j + 1]? = some (b₁, v₁) := by
          rw [hE', Env.consAnon_update_getElem?_cE2 hi, if_neg hj]
          exact hb₁
        exact fin _ ⟨j, Q⟩ ℓ α₀ τ_p_0 τ_p w (Env.corr_same_cE2 hb₁ hbE' rfl hch)
          (fun h => by
            unfold Env.OutsideCurFrame at h ⊢
            rw [hcur'] at h
            simp only at h ⊢
            omega) hr hex

/-- `Env.e2Corr_wrapPlaceHead_w2` for an environment write at a visible path of the current
    frame. -/
theorem Env.e2Corr_envWrapPlaceHead_w2 {Ω Ω₁ : Env} {π : Path} {nt v h' : Value} {e₀ : PathElem}
    (hw : EnvWrite Ω π nt Ω₁) (hvis : Ω.VisiblePath π) (hrv : EnvRead Ω π v)
    (hicur : π.pos < Ω.curFrame.bindings.length) (hwr : Value.WrapOf nt v e₀)
    (hntMB : ∀ ℓ α₀ τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ none τ_p_0 τ_p w)
    (hleaf : ∀ S ℓ α₀ τ_p_0 τ_p w, ¬ Read h' S (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hch : ∀ α₀, Env.chain (Env.consAnon h' Ω₁) α₀ = Env.chain Ω α₀) :
    Env.E2Corr_w2 (Env.consAnon h' Ω₁) Ω := by
  obtain ⟨x, root, hb, hv⟩ := hvis
  have hl : Ω.lookup π.pos = some root := by simp [Env.lookup, hb]
  have hrv' : Read root π.projs v := by
    cases hrv with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  cases hw with
  | @base root₀ root' hlook hwrite hΩ =>
      subst hΩ
      have hroot : root₀ = root := Option.some.inj (hlook.symm.trans hl)
      subst hroot
      exact Env.e2Corr_wrapPlaceHead_w2 hb hicur hwrite hv hrv' hwr hntMB hleaf hch

/-- **The subjects of a write of a value holding no plain mutable borrow** at a visible path `P` of
    a current-frame binding `i` (a leaf retag, NamespaceFreshSymbolic): every target subject is a
    subject of `Ω` at the same position. -/
theorem Env.e2Corr_writeLeaf_w2 {Ω : Env} {i : Nat} {b : Binder} {root root' nt : Value}
    {P : PathElems}
    (hi : Ω.bindings[i]? = some (b, root)) (hicur : i < Ω.curFrame.bindings.length)
    (hw : Write root P nt root') (hv : root.VisibleAlong P)
    (hleaf : ∀ S ℓ α₀ τ_p_0 τ_p w, ¬ Read nt S (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hch : ∀ α₀, Env.chain (Ω.update i root') α₀ = Env.chain Ω α₀) :
    Env.E2Corr_w2 (Ω.update i root') Ω := by
  have hcur' : (Ω.update i root').curFrame.bindings.length = Ω.curFrame.bindings.length :=
    Env.curFrame_bindings_length_update Ω i root'
  intro π' ℓ α₀ τ_p_0 τ_p w hr hex hcond
  obtain ⟨k, Q⟩ := π'
  obtain ⟨b₁, v₁, hb₁, hrd⟩ := EnvRead.iff_bindings.mp hr
  simp only at hb₁ hrd
  have hbs : ∀ j, (Ω.update i root').bindings[j]? =
      if j = i then some (b, root') else Ω.bindings[j]? := fun j => by
    rw [Env.bindings_update Ω i root' hi, List.getElem?_set]
    by_cases hj : j = i
    · subst hj
      simp [(List.getElem?_eq_some_iff.mp hi).1]
    · simp [Ne.symm hj, hj]
  rw [hbs] at hb₁
  by_cases hj : k = i
  · subst hj
    rw [if_pos rfl] at hb₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
    have hnout : ¬ (Ω.update k root').OutsideCurFrame ⟨k, Q⟩ := by
      unfold Env.OutsideCurFrame
      rw [hcur']
      simp only
      omega
    have hbE' : (Ω.update k root').bindings[k]? = some (b, root') := by rw [hbs, if_pos rfl]
    rcases Write.corr_cE2 hw hv hrd with ⟨-, hrd₀, hifh, hent⟩ | ⟨S, rfl, hn, -, -⟩ |
        ⟨S, -, -, hnent⟩
    · refine ⟨⟨k, Q⟩, EnvRead.iff_bindings.mpr ⟨b, root, hi, hrd₀⟩, fun h => hex ?_,
        fun h => absurd h hnout, fun h => ?_⟩
      · rw [Env.insideFoldedHidingChain_iff_value] at h ⊢
        obtain ⟨b₂, v₂, hb₂, hin⟩ := h
        simp only at hb₂
        rw [hi] at hb₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₂)
        exact ⟨b, root', hbE', by rw [hch α₀]; exact (hifh α₀ _).mpr hin⟩
      · rw [Env.entersPinnedContent_iff_cE2] at h ⊢
        obtain ⟨b₂, v₂, hb₂, hin⟩ := h
        simp only at hb₂
        rw [hbE'] at hb₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₂)
        exact ⟨b, root, hi, hent.mp hin⟩
    · exact absurd hn (hleaf S ℓ α₀ τ_p_0 τ_p w)
    · exfalso
      rcases hcond with h | h
      · exact hnout h
      · rw [Env.entersPinnedContent_iff_cE2] at h
        obtain ⟨b₂, v₂, hb₂, hin⟩ := h
        simp only at hb₂
        rw [hbE'] at hb₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₂)
        exact hnent hin
  · rw [if_neg hj] at hb₁
    have hbE' : (Ω.update i root').bindings[k]? = some (b₁, v₁) := by rw [hbs, if_neg hj]; exact hb₁
    obtain ⟨hc₁, hc₂, hc₃⟩ := Env.corr_same_cE2 (π := ⟨k, Q⟩) (π' := ⟨k, Q⟩) hb₁ hbE' rfl hch
    refine ⟨⟨k, Q⟩, (hc₁ _).mp hr, fun h => hex ((hc₂ α₀).mpr h), fun h => ?_, hc₃.mp⟩
    unfold Env.OutsideCurFrame at h ⊢
    rw [hcur'] at h
    exact h

/-- **The subjects of a wrap in place without push** (NamespaceConditionalConstruction: the value
    `v` at a visible path `P` of a current-frame binding `i` is wrapped by `nt`, `Value.WrapOf nt v e₀`,
    `nt` no plain mutable borrow): every target subject is a subject of `Ω`. -/
theorem Env.e2Corr_wrapPlace_w2 {Ω : Env} {i : Nat} {b : Binder} {root root' nt v : Value}
    {P : PathElems} {e₀ : PathElem}
    (hi : Ω.bindings[i]? = some (b, root)) (hicur : i < Ω.curFrame.bindings.length)
    (hw : Write root P nt root') (hv : root.VisibleAlong P) (hrv : Read root P v)
    (hwr : Value.WrapOf nt v e₀)
    (hntMB : ∀ ℓ α₀ τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ none τ_p_0 τ_p w)
    (hch : ∀ α₀, Env.chain (Ω.update i root') α₀ = Env.chain Ω α₀) :
    Env.E2Corr_w2 (Ω.update i root') Ω := by
  have hcur' : (Ω.update i root').curFrame.bindings.length = Ω.curFrame.bindings.length :=
    Env.curFrame_bindings_length_update Ω i root'
  intro π' ℓ α₀ τ_p_0 τ_p w hr hex hcond
  obtain ⟨k, Q⟩ := π'
  obtain ⟨b₁, v₁, hb₁, hrd⟩ := EnvRead.iff_bindings.mp hr
  simp only at hb₁ hrd
  have hbs : ∀ j, (Ω.update i root').bindings[j]? =
      if j = i then some (b, root') else Ω.bindings[j]? := fun j => by
    rw [Env.bindings_update Ω i root' hi, List.getElem?_set]
    by_cases hj : j = i
    · subst hj
      simp [(List.getElem?_eq_some_iff.mp hi).1]
    · simp [Ne.symm hj, hj]
  rw [hbs] at hb₁
  by_cases hj : k = i
  · subst hj
    rw [if_pos rfl] at hb₁
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₁)
    have hnout : ¬ (Ω.update k root').OutsideCurFrame ⟨k, Q⟩ := by
      unfold Env.OutsideCurFrame
      rw [hcur']
      simp only
      omega
    have hbE' : (Ω.update k root').bindings[k]? = some (b, root') := by rw [hbs, if_pos rfl]
    rcases Write.corr_cE2 hw hv hrd with ⟨-, hrd₀, hifh, hent⟩ | ⟨S, rfl, hn, hv', hrP⟩ |
        ⟨S, -, -, hnent⟩
    · refine ⟨⟨k, Q⟩, EnvRead.iff_bindings.mpr ⟨b, root, hi, hrd₀⟩, fun h => hex ?_,
        fun h => absurd h hnout, fun h => ?_⟩
      · rw [Env.insideFoldedHidingChain_iff_value] at h ⊢
        obtain ⟨b₂, v₂, hb₂, hin⟩ := h
        simp only at hb₂
        rw [hi] at hb₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₂)
        exact ⟨b, root', hbE', by rw [hch α₀]; exact (hifh α₀ _).mpr hin⟩
      · rw [Env.entersPinnedContent_iff_cE2] at h ⊢
        obtain ⟨b₂, v₂, hb₂, hin⟩ := h
        simp only at hb₂
        rw [hbE'] at hb₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₂)
        exact ⟨b, root, hi, hent.mp hin⟩
    · rcases hwr.read_cases hn with ⟨-, he⟩ | ⟨S', rfl, -⟩
      · exact absurd he.symm (hntMB ℓ α₀ τ_p_0 τ_p w)
      · have hrP' : Read root' (P ++ [e₀]) v := hrP.append hwr.read_child
        have hvP' : root'.VisibleAlong (P ++ [e₀]) := hv'.append hrP hwr.visible
        obtain ⟨hc₁, hc₂, hc₃⟩ := Env.corr_cE2 (π := ⟨k, P ++ S'⟩) (π' := ⟨k, P ++ e₀ :: S'⟩)
          (A := P) (A' := P ++ [e₀]) (S := S') hi hbE' rfl (by simp) hrv hrP' hv hvP' hch
        exact ⟨⟨k, P ++ S'⟩, (hc₁ _).mp hr, fun h => hex ((hc₂ α₀).mpr h),
          fun h => absurd h hnout, hc₃.mp⟩
    · exfalso
      rcases hcond with h | h
      · exact hnout h
      · rw [Env.entersPinnedContent_iff_cE2] at h
        obtain ⟨b₂, v₂, hb₂, hin⟩ := h
        simp only at hb₂
        rw [hbE'] at hb₂
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb₂)
        exact hnent hin
  · rw [if_neg hj] at hb₁
    have hbE' : (Ω.update i root').bindings[k]? = some (b₁, v₁) := by rw [hbs, if_neg hj]; exact hb₁
    obtain ⟨hc₁, hc₂, hc₃⟩ := Env.corr_same_cE2 (π := ⟨k, Q⟩) (π' := ⟨k, Q⟩) hb₁ hbE' rfl hch
    refine ⟨⟨k, Q⟩, (hc₁ _).mp hr, fun h => hex ((hc₂ α₀).mpr h), fun h => ?_, hc₃.mp⟩
    unfold Env.OutsideCurFrame at h ⊢
    rw [hcur'] at h
    exact h

/-- **A write strictly below a node keeps the node's kind** (Rv-SharedBorrow-Borrow and -Loan, toward
    the hidden-wrap correspondence): if `old` is rewritten into `r` at a non-empty path, `r` is a
    pinned or cyclic mutable borrow iff `old` is, and `old` is a folded ADT value iff `r` is, with
    the same hidden lifetimes `ηs`. -/
theorem Write.nodeKind_w2 {old new r : Value} {S : PathElems} (h : Write old S new r)
    (hS : S ≠ []) :
    (r.PinnedOrCyclicNode ↔ old.PinnedOrCyclicNode) ∧
    (∀ T n hdr τs υs ηs ζ φ, old = .adt T n false hdr τs υs ηs ζ φ →
      ∃ υs', r = .adt T n false hdr τs υs' ηs ζ φ) := by
  cases h with
  | base hp _ => exact absurd hp hS
  | var hv _ hout _ => subst hv hout; simp [Value.PinnedOrCyclicNode]
  | derefBox hv _ hout _ => subst hv hout; simp [Value.PinnedOrCyclicNode]
  | derefMutBorrow hv _ hout _ => subst hv hout; simp [Value.PinnedOrCyclicNode]
  | cyclicMutBorrow hv _ hout _ =>
      subst hv hout
      exact ⟨⟨fun _ => .inr ⟨_, _, _, _, _, _, _, _, rfl⟩, fun _ => .inr ⟨_, _, _, _, _, _, _, _, rfl⟩⟩,
        by simp⟩
  | pinnedMutBorrow hv _ hout _ =>
      subst hv hout
      exact ⟨⟨fun _ => .inl ⟨_, _, _, _, _, _, _, rfl⟩, fun _ => .inl ⟨_, _, _, _, _, _, _, rfl⟩⟩,
        by simp⟩
  | virtualMutLoan hv _ hout _ => subst hv hout; simp [Value.PinnedOrCyclicNode]
  | fakeMutLoan hv _ hout _ => subst hv hout; simp [Value.PinnedOrCyclicNode]
  | bot hv _ hout _ | deadMutBorrow hv _ hout _ | deadShrBorrow hv _ hout _ =>
      subst hv hout; simp [Value.PinnedOrCyclicNode]
  | shrLoan hv _ hout _ => subst hv hout; simp [Value.PinnedOrCyclicNode]
  | activatedResBorrow hv _ hout _ => subst hv hout; simp [Value.PinnedOrCyclicNode]
  | resLoan hv _ hout _ => subst hv hout; simp [Value.PinnedOrCyclicNode]
  | activatedResLoan hv _ hout _ => subst hv hout; simp [Value.PinnedOrCyclicNode]
  | cyclicResLoan hv _ hout _ => subst hv hout; simp [Value.PinnedOrCyclicNode]
  | fieldTuple hv _ _ hout _ => subst hv hout; simp [Value.PinnedOrCyclicNode]
  | fieldVariants hv _ _ hout _ => subst hv hout; simp [Value.PinnedOrCyclicNode]
  | fieldAdt hv _ _ hout _ =>
      subst hv hout
      refine ⟨by simp [Value.PinnedOrCyclicNode], ?_⟩
      intro T n hdr τs υs ηs ζ φ he
      simp only [Value.adt.injEq] at he
      obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := he
      exact ⟨_, rfl⟩
  | ifThenElse hv _ hout _ => subst hv hout; simp [Value.PinnedOrCyclicNode]

/-- **`dead_forms_outer` across a step keeping the outer frames' bindings** (the retargetings of the
    current frame: Reorg-Subtype, the view refinements): positions outside the current frame read the
    same bindings, the hidden lifetimes, anchor pairs, hidden extension and current frame length are
    kept, so every subject is the source's with the same form or frozen escape. -/
theorem Env.DeadFormsOuter.of_outerBindings_w2 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (hd : Env.DeadFormsOuter D Δ Γ Ω)
    (hcur : Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length)
    (hout : ∀ j, Ω.curFrame.bindings.length ≤ j → Ω'.bindings[j]? = Ω.bindings[j]?)
    (hH : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hK : Env.hctx Γ Ω' = Env.hctx Γ Ω) : Env.DeadFormsOuter D Δ Γ Ω' := by
  intro π_b ℓ α₀ τ_p_0 τ_p w hr hfold ho
  have ho₀ : Ω.OutsideCurFrame π_b := by
    unfold Env.OutsideCurFrame at ho ⊢
    rwa [← hcur]
  have hb := hout π_b.pos ho₀
  have hread : ∀ {ρ : Path} {x : Value}, ρ.pos = π_b.pos → (EnvRead Ω' ρ x ↔ EnvRead Ω ρ x) :=
    fun hρ => by rw [EnvRead.iff_bindings, EnvRead.iff_bindings, hρ, hb]
  have hfold₀ : ¬ Ω.InsideFoldedHidingChain π_b α₀ := by
    rintro ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, hrQ, hm⟩
    exact hfold ⟨π_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hpos, hprojs, (hread hpos).mpr hrQ,
      by rwa [Env.chain_congr_perm hH hA α₀]⟩
  have hF : Env.frz Γ Ω' = Env.frz Γ Ω := by
    unfold Env.frz
    exact Finset.Subset.antisymm
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mp hp)
      (Env.reach_mono_of_anchors subset_rfl fun p hp => (hA p).mpr hp)
  rw [hK, hF]
  exact hd π_b ℓ α₀ τ_p_0 τ_p w ((hread rfl).mp hr) hfold₀ ho₀

end BorrowCheck.LLBCA

end
