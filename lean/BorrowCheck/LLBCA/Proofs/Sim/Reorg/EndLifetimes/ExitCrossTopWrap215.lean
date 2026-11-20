module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitCascadeFks
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitCascade
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitWrap
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitKitPin
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlDeadRegion
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WalkMeasure
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveArlCases
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlLoanPath
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.WrapV
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitWrapDR
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveArlAdt
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveCand

/-!
# The End exit's WRAP at the topmost crossing below a `⊥` (round m215B, open item #14)

Helpers of `Env.exitLiveWalk_arlNonStruct_crossWrapRes` (`ExitLive.lean`, the former open item #14):
a violator `M` at the structural path `R` of the given-back value `v` of a visible activated
reserved loan, `τ_f`'s node at the image `P₁` of a prefix of `R` a `⊥ A`, the re-check of `v`
against `τ_f` a congruence, and a mutable borrow of `toBC v` crossed strictly between `P₁` and
`M`. Then the **topmost** such borrow `Y` (no mutable borrow strictly between `P₁` and `Y`) can be
wrapped as `⊥(some Y) (toBC Y)`: the re-check is rebuilt exactly as for the congruence WRAP of
`M` (crate VE), with `Y` in place of `M`.

* `Value.eq_mutBorrow_of_structAlong_wv`, `Env.arl_topmostCross`: moved here unchanged (same
  names) from `ExitLive.lean`, so that the residue's proof, which sits before their former
  position, can read them.
* `BC.SubtypeTF.botAt_replaceBot_m215B`: the BC re-check after the wrap, and the forgettability
  of the wrapped borrow (the core of `Env.exitLiveWalk_arlNonStruct_crossWrap`'s first case,
  generalized from `M` to any mutable borrow below the `⊥` with no crossing in between).
* Round m217B (the ADT slice, formerly `Env.exitLiveWalk_crossWrapAdtRes_TODO`):
  `BC.SubtypeTF.DeadRightAlong.wrapFirst_m217B`, `BC.SubtypeTF.fieldWrap_m217B`,
  `BC.SubtypeTF.adtWrap_m217B` (the BC re-check after wrapping a borrow inside a constructor's
  field, at the actual variant) and `Env.arl_crossAt_m217B` (the wrapped node at the value level).

Proof-only; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A node a structural path leaves by a `deref` with a mutable-borrow BC view is a mutable borrow. -/
theorem Value.eq_mutBorrow_of_structAlong_wv {m : Value} {e : PathElem} {S : PathElems}
    (hs : m.StructAlong (e :: S)) {b : Option BC.LftVar} {p c : BC.Ty}
    (ht : m.toBC = .mutBorrow b p c) :
    ∃ ℓ β₀ β σ0 σ u, m = .mutBorrow ℓ β₀ β σ0 σ u := by
  unfold Value.StructAlong at hs
  split at hs
  next => simp_all
  next => simp [Value.toBC] at ht
  next => simp [Value.toBC] at ht
  next => exact ⟨_, _, _, _, _, _, rfl⟩
  next => simp [Value.toBC] at ht
  next => exact hs.elim

/-- **The topmost mutable borrow crossed below a prefix `P₁` of a structural path** (round m20):
    given one, the one with the shortest BC path below `P₁`, as a value-level mutable borrow at a
    strict prefix `R_E` of `R`, with no mutable-borrow type of `toBC v` strictly between `P₁` and
    it. -/
theorem Env.arl_topmostCross {v : Value} {R : PathElems} (hR : v.StructAlong R) {m₀ : Value}
    (hrM : Read v R m₀) {P₁ P₂ : BC.PathElems} (hP : PathElems.toBCS R = P₁ ++ P₂)
    (hb : ∃ (Q₁ Q₂ : BC.PathElems) (b : Option BC.LftVar) (p c : BC.Ty),
      P₂ = Q₁ ++ .deref :: Q₂ ∧ BC.Ty.StructAt v.toBC (P₁ ++ Q₁) (.mutBorrow b p c)) :
    ∃ (R_E S_E : PathElems) (Q₁ : BC.PathElems) (ℓE : LoanId) (β₀E : Lifetime)
      (βE : Option Lifetime) (σ0E σE : BC.Ty) (uE : Value),
      R = R_E ++ S_E ∧ Read v R_E (.mutBorrow ℓE β₀E βE σ0E σE uE) ∧
      PathElems.toBCS R_E = P₁ ++ Q₁ ∧
      ∀ Q₁' Q₂' (b : Option BC.LftVar) p c, Q₁ = Q₁' ++ .deref :: Q₂' →
        BC.Ty.StructAt v.toBC (P₁ ++ Q₁') (.mutBorrow b p c) → False := by
  classical
  have hex : ∃ n, ∃ (Q₁ Q₂ : BC.PathElems) (b : Option BC.LftVar) (p c : BC.Ty),
      P₂ = Q₁ ++ .deref :: Q₂ ∧ BC.Ty.StructAt v.toBC (P₁ ++ Q₁) (.mutBorrow b p c) ∧
      Q₁.length = n := by
    obtain ⟨Q₁, Q₂, b, p, c, h₁, h₂⟩ := hb
    exact ⟨_, Q₁, Q₂, b, p, c, h₁, h₂, rfl⟩
  obtain ⟨Q₁, Q₂, b, p, c, hP₂, hst, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ Q₁' Q₂' (b : Option BC.LftVar) p c, Q₁ = Q₁' ++ .deref :: Q₂' →
      BC.Ty.StructAt v.toBC (P₁ ++ Q₁') (.mutBorrow b p c) → False := by
    intro Q₁' Q₂' b' p' c' hQ hst'
    refine Nat.find_min hex (m := Q₁'.length) ?_
      ⟨Q₁', Q₂' ++ .deref :: Q₂, b', p', c', by rw [hP₂, hQ]; simp, hst', rfl⟩
    rw [← hlen, hQ, List.length_append, List.length_cons]
    omega
  have hPR : PathElems.toBCS R = (P₁ ++ Q₁) ++ .deref :: Q₂ := by
    rw [hP, hP₂, List.append_assoc]
  obtain ⟨R_E, R₂, hRE, hRE₁, hR₂⟩ := PathElems.toBCS_eq_append_arlLoan hPR
  subst hRE
  obtain ⟨mE, hmE, -⟩ := hrM.split
  obtain ⟨hR_E, hR₂s⟩ := Value.StructAlong.split_fw hR hmE
  have hst' := Read.structAt_toBC hmE hR_E
  rw [hRE₁] at hst'
  have hte := hst'.det hst
  obtain ⟨e₁, R₂', rfl⟩ : ∃ e₁ R₂', R₂ = e₁ :: R₂' := by
    cases R₂ with
    | nil => simp [PathElems.toBCS] at hR₂
    | cons e₁ R₂' => exact ⟨e₁, R₂', rfl⟩
  obtain ⟨ℓE, β₀E, βE, σ0E, σE, uE, rfl⟩ := Value.eq_mutBorrow_of_structAlong_wv hR₂s hte
  exact ⟨R_E, _, Q₁, ℓE, β₀E, βE, σ0E, σE, uE, rfl, hmE, hRE₁, hmin⟩

/-- **The re-check after wrapping the topmost mutable borrow below a `⊥`** (round m215B; BC, any
    context and index): `σ ≤ τ` (trans-free), `τ` has a `⊥ A` at the structural path `P₁`, and
    the mutable borrow `m` sits at `P₁ ++ Q₁` in `σ` with no mutable borrow of `σ` crossed
    strictly between `P₁` and `m` (`hnm`), and no mutable borrow crossed above `P₁` related to `τ`
    only by Subtype-MutableBorrow-Dead-Right (`hndr`). Replacing `m` by `⊥ m` keeps the subtyping
    (the congruences above `P₁` by `BC.SubtypeTF.structPath_inv`, Subtype-Bot at `P₁` with the
    node's forgettability kept by `BC.Forgettable.replaceAt_bot_pre`), and `m` is forgettable
    (descending from the node at `P₁`). -/
theorem BC.SubtypeTF.botAt_replaceBot_m215B {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    (hD : D.WellFormed) {Γ : BC.LftCtx} {Α : BC.LftSet} {σ τ σ' : BC.Ty}
    {P₁ Q₁ : BC.PathElems} {A : BC.Ty} {b : Option BC.LftVar} {p c : BC.Ty}
    (hwfσ : σ.WellFormed D Δ)
    (hσm : BC.Ty.StructAt σ (P₁ ++ Q₁) (.mutBorrow b p c))
    (hrep : BC.Ty.ReplaceAt σ (P₁ ++ Q₁) (.mutBorrow b p c) (.bot (.mutBorrow b p c)) σ')
    (hnm : ∀ Q₁' Q₂' (b' : Option BC.LftVar) p' c', Q₁ = Q₁' ++ .deref :: Q₂' →
      BC.Ty.StructAt σ (P₁ ++ Q₁') (.mutBorrow b' p' c') → False)
    (hτ : BC.Ty.StructAt τ P₁ (.bot A))
    (h : BC.SubtypeTF D Δ Γ Α σ τ) (hndr : ¬ BC.SubtypeTF.DeadRightAlong D Δ Γ Α σ τ P₁) :
    BC.SubtypeTF D Δ Γ Α σ' τ ∧ ∃ Α' ins, BC.Forgettable D Δ Γ Α' ins (.mutBorrow b p c) := by
  obtain ⟨N, hσN, hNM⟩ := BC.Ty.StructAt.split_arlShapes hσm
  obtain ⟨N₀, N', hrep₁, hrep₂⟩ := BC.Ty.ReplaceAt.split_arlShapes hrep
  cases hσN.det (BC.Ty.ReplaceAt.structAt_arlShapes hrep₁)
  rcases BC.SubtypeTF.structPath_inv hσN hwfσ h with ⟨τu, hstu, hsubu, hrepc⟩ |
      ⟨Q₁', e, Q₂', τ₂, hQ, hst₂, hn₂⟩ | hdr
  rotate_left
  · rw [hQ] at hτ
    exact absurd (hτ.prefix_structHead hst₂) hn₂
  · exact (hndr hdr).elim
  cases hstu.det hτ
  have hNsh : N.StructHead := hNM.structHead (by simp [BC.Ty.StructHead])
  obtain ⟨hfN, hcN, hwA⟩ := BC.SubtypeTF.bot_inv_structHead_fw hsubu hNsh
  have hwfN := hσN.wellFormed hwfσ
  have hfN' := BC.Forgettable.replaceAt_bot_pre hD (.reflOld rfl) hrep₂ hwfN
    (BC.Ty.botPromisesAlong_noMut_arlShapes hNM fun Q₁' Q₂' b' p' c' hP₂ hs =>
      hnm Q₁' Q₂' b' p' c' hP₂ (BC.Ty.StructAt.append_arlShapes hσN hs)) hfN
  have hcNN' : BC.Compat D N N' := hrep₂.compat hwfN (.symm (.bot rfl (.reflOld rfl)))
  refine ⟨hrepc N' _ hrep₁ (.bot rfl rfl hfN' (.trans hcN hcNN') hwA), ?_⟩
  exact BC.Forgettable.descend hD hNM.forgetAt hwfN hfN

/-- **The first Dead-Right crossing can be wrapped** (round m217B; BC, any context and index): if
    some mutable borrow of `σ` crossed by the structural path `Q` is related to `τ` only by
    Subtype-MutableBorrow-Dead-Right (`BC.SubtypeTF.DeadRightAlong`), then the first such crossing
    `X = &α mut (τ_p | τ_c)` (at `Q₁`) can be replaced by `⊥ X`: the congruences above it are kept
    (`BC.SubtypeTF.structPath_inv`), `⊥ X ≤ &β mut (τ'_p | τ'_c)` is Subtype-MutableBorrow-Dead-Right
    again (`β` dead; `⊥ X` forgettable by Forgettable-Bot, compatible through `X`), and `X` is
    forgettable (the premise of the Dead-Right step at `X`, `BC.SubtypeTF.DeadRightAlongF.node`). -/
theorem BC.SubtypeTF.DeadRightAlong.wrapFirst_m217B {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    {Γ : BC.LftCtx} {Α : BC.LftSet} {σ τ : BC.Ty} (hwf : σ.WellFormed D Δ)
    (hwfτ : τ.WellFormed D Δ) (h : BC.SubtypeTF D Δ Γ Α σ τ) :
    ∀ {Q : BC.PathElems}, BC.SubtypeTF.DeadRightAlong D Δ Γ Α σ τ Q →
      ∃ (Q₁ Q₂ : BC.PathElems) (α : Option Lifetime) (τ_p τ_c : BC.Ty),
        Q = Q₁ ++ .deref :: Q₂ ∧ BC.Ty.StructAt σ Q₁ (.mutBorrow α τ_p τ_c) ∧
        (∀ σ', BC.Ty.ReplaceAt σ Q₁ (.mutBorrow α τ_p τ_c) (.bot (.mutBorrow α τ_p τ_c)) σ' →
          BC.SubtypeTF D Δ Γ Α σ' τ) ∧
        ∃ Α' ins, BC.Forgettable D Δ Γ Α' ins (.mutBorrow α τ_p τ_c) := by
  intro Q hdr
  induction hn : Q.length using Nat.strong_induction_on generalizing Q with
  | _ n ih =>
      obtain ⟨Q₁, Q₂, α, β, τ_p, τ_c, τ'_p, τ'_c, rfl, hσ₁, hτ₁, hodr⟩ := hdr
      rcases BC.SubtypeTF.structPath_inv hσ₁ hwf h with
        ⟨τu, hst, hsub, hrc⟩ | ⟨Q₁', e, Q₂', τ₁, hQ, hst, hnh⟩ | hdr'
      · cases hst.det hτ₁
        obtain ⟨hf, hc⟩ := BC.SubtypeTF.DeadRightAlongF.node (hσ₁.wellFormed hwf) hsub hodr
        have hcp : BC.Compat D τ'_p τ'_c :=
          (BC.Ty.WellFormed.mutBorrow_iff.mp (hτ₁.wellFormed hwfτ)).1
        exact ⟨Q₁, Q₂, α, τ_p, τ_c, rfl, hσ₁, fun σ' hrep => hrc _ σ' hrep
          (.mutBorrowDeadRight rfl hodr.1 (.bot rfl) hcp (.bot rfl hc)), _, false, hf⟩
      · subst hQ
        exact absurd (hτ₁.prefix_structHead hst) hnh
      · have hlt : Q₁.length < n := by
          subst hn
          simp
        obtain ⟨R₁, R₂, α', p, c, hQ, hσR, hrcR, hfR⟩ := ih _ hlt hdr' rfl
        exact ⟨R₁, R₂ ++ .deref :: Q₂, α', p, c, by simp [hQ], hσR, hrcR, hfR⟩

/-- **The WRAP inside a field type with a `⊥`** (round m217B; BC, any context and index): `υ ≤ F`,
    `F` has a `⊥ A` at `P₃`, and `υ` reads a mutable borrow `M` at `P₃ ++ P₄`. Some mutable borrow
    `Z` of `υ` at a prefix `Q_Z` of `M`'s path (`M` itself, or one strictly above it) can be
    replaced by `⊥ Z` keeping `υ' ≤ F`, with `Z` forgettable: the first crossing related only by
    Dead-Right above `P₃` (`BC.SubtypeTF.DeadRightAlong.wrapFirst_m217B`), otherwise the topmost
    mutable borrow at or below `P₃` (`BC.SubtypeTF.botAt_replaceBot_m215B`). -/
theorem BC.SubtypeTF.fieldWrap_m217B {D : BC.DeclCtx} {Δ : BC.TyVarCtx} (hD : D.WellFormed)
    {Γ : BC.LftCtx} {Α : BC.LftSet} {υ F : BC.Ty}
    (hwfυ : υ.WellFormed D Δ) (hwfF : F.WellFormed D Δ) (h : BC.SubtypeTF D Δ Γ Α υ F)
    {P₃ P₄ : BC.PathElems} {A : BC.Ty} (hF : BC.Ty.StructAt F P₃ (.bot A))
    {bM : Option BC.LftVar} {pM cM : BC.Ty}
    (hM : BC.Ty.StructAt υ (P₃ ++ P₄) (.mutBorrow bM pM cM)) :
    ∃ (Q_Z : BC.PathElems) (b : Option BC.LftVar) (p c : BC.Ty),
      (Q_Z = P₃ ++ P₄ ∨ ∃ S', P₃ ++ P₄ = Q_Z ++ .deref :: S') ∧
      BC.Ty.StructAt υ Q_Z (.mutBorrow b p c) ∧
      ∀ υ', BC.Ty.ReplaceAt υ Q_Z (.mutBorrow b p c) (.bot (.mutBorrow b p c)) υ' →
        BC.SubtypeTF D Δ Γ Α υ' F ∧ ∃ Α' ins, BC.Forgettable D Δ Γ Α' ins (.mutBorrow b p c) := by
  classical
  by_cases hdr : BC.SubtypeTF.DeadRightAlong D Δ Γ Α υ F P₃
  · obtain ⟨Q₁, Q₂, α, τ_p, τ_c, hQ, hσ₁, hrc, hf⟩ :=
      BC.SubtypeTF.DeadRightAlong.wrapFirst_m217B hwfυ hwfF h hdr
    exact ⟨Q₁, _, τ_p, τ_c, .inr ⟨Q₂ ++ P₄, by simp [hQ]⟩, hσ₁, fun υ' hrep => ⟨hrc υ' hrep, hf⟩⟩
  have hex : ∃ n, ∃ (Q' rest : BC.PathElems) (b : Option BC.LftVar) (p c : BC.Ty),
      P₄ = Q' ++ rest ∧ BC.Ty.StructAt υ (P₃ ++ Q') (.mutBorrow b p c) ∧ Q'.length = n :=
    ⟨_, P₄, [], bM, pM, cM, by simp, hM, rfl⟩
  obtain ⟨Q', rest, b, p, c, hP₄, hst, hlen⟩ := Nat.find_spec hex
  have hnm : ∀ Q₁' Q₂' (b' : Option BC.LftVar) p' c', Q' = Q₁' ++ .deref :: Q₂' →
      BC.Ty.StructAt υ (P₃ ++ Q₁') (.mutBorrow b' p' c') → False := by
    intro Q₁' Q₂' b' p' c' hQ hst'
    refine Nat.find_min hex (m := Q₁'.length) ?_
      ⟨Q₁', (.deref :: Q₂') ++ rest, b', p', c', by rw [hP₄, hQ]; simp, hst', rfl⟩
    rw [← hlen, hQ, List.length_append, List.length_cons]
    omega
  refine ⟨P₃ ++ Q', b, p, c, ?_, hst, fun υ' hrep =>
    BC.SubtypeTF.botAt_replaceBot_m215B hD hwfυ hst hrep hnm hF h hdr⟩
  cases rest with
  | nil => exact .inl (by simp [hP₄])
  | cons e S' =>
      refine .inr ⟨S', ?_⟩
      rw [hP₄] at hM ⊢
      rw [← List.append_assoc] at hM
      obtain ⟨N, hN, hNM⟩ := BC.Ty.StructAt.split_arlShapes hM
      cases hN.det hst
      cases hNM
      simp

/-- **The WRAP inside a constructor's field recorded as an ADT type** (round m217B; BC, any context
    and index; the generalization of `BC.SubtypeTF.adtField_replaceBot_arlShapes` to crossings
    inside the field): `σ ≤ τ` (trans-free), `τ` records `adt T' αs τs'` at the structural path
    `P₁` where `σ` holds a constructor (Subtype-Cons-Adt), `σ` reads a mutable borrow at the path
    `P₂` of the constructor's field `k`, and every instantiated field type `k` has a `⊥` at a
    prefix of `P₂` (`hF`). Then some mutable borrow `Z` at a prefix `Q_Z` of `P₂` (the end of
    `P₂`, or strictly above it) can be wrapped: `σ[P₁.k.Q_Z := ⊥ Z] ≤ τ`, `Z` forgettable. The
    actual variant is read off the constructor (`BC.SubtypeTF.consAdt_inv_arlShapes`), and inside
    the field `BC.SubtypeTF.fieldWrap_m217B` chooses `Z`. -/
theorem BC.SubtypeTF.adtWrap_m217B {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    (hD : D.WellFormed) {Γ : BC.LftCtx} {Α : BC.LftSet} {σ τ : BC.Ty}
    {P₁ P₂ : BC.PathElems} {k : Nat} {bM : Option BC.LftVar} {pM cM : BC.Ty}
    {T' : String} {αs : List (Option BC.LftVar)} {τs' : List BC.Ty}
    (hwfσ : σ.WellFormed D Δ) (hwfτ : τ.WellFormed D Δ)
    (hσM : BC.Ty.StructAt σ (P₁ ++ .field k :: P₂) (.mutBorrow bM pM cM))
    (hτ : BC.Ty.StructAt τ P₁ (.adt T' αs τs'))
    (hF : ∀ (T_d : BC.TypeDecl) (αs' : List (Option Lifetime)) (n : Nat) (F : BC.Ty),
      D.HasTypeDecl T' T_d → αs = αs'.map BC.LftVar.ofOpt →
      (T_d.fieldTypes n αs' τs')[k]? = some F →
      ∃ P₃ P₄ A, P₂ = P₃ ++ P₄ ∧ BC.Ty.StructAt F P₃ (.bot A))
    (h : BC.SubtypeTF D Δ Γ Α σ τ) (hndr : ¬ BC.SubtypeTF.DeadRightAlong D Δ Γ Α σ τ P₁) :
    ∃ (Q_Z : BC.PathElems) (b : Option BC.LftVar) (p c : BC.Ty),
      (Q_Z = P₂ ∨ ∃ S', P₂ = Q_Z ++ .deref :: S') ∧
      BC.Ty.StructAt σ (P₁ ++ .field k :: Q_Z) (.mutBorrow b p c) ∧
      ∀ σ', BC.Ty.ReplaceAt σ (P₁ ++ .field k :: Q_Z) (.mutBorrow b p c)
          (.bot (.mutBorrow b p c)) σ' →
        BC.SubtypeTF D Δ Γ Α σ' τ ∧ ∃ Α' ins, BC.Forgettable D Δ Γ Α' ins (.mutBorrow b p c) := by
  obtain ⟨N, hσN, hNm⟩ := BC.Ty.StructAt.split_arlShapes hσM
  rcases BC.SubtypeTF.structPath_inv hσN hwfσ h with ⟨τu, hstu, hsubu, hrepc⟩ |
      ⟨Q₁, e, Q₂, τ₁, hQ, hst₁, hn⟩ | hdr
  rotate_left
  · rw [hQ] at hτ
    exact absurd (hτ.prefix_structHead hst₁) hn
  · exact (hndr hdr).elim
  cases hstu.det hτ
  have hwfN : N.WellFormed D Δ := hσN.wellFormed hwfσ
  have hwfadt : (BC.Ty.adt T' αs τs').WellFormed D Δ := hτ.wellFormed hwfτ
  cases hNm with
  | tuple hget hυm => exact (BC.SubtypeTF.tuple_adt_arlShapes hsubu).elim
  | @cons T n τs υs _ υ _ _ hget hυm =>
      obtain ⟨τf, ⟨T_d, αs', hd, rfl, hf⟩, hlen, hfields, hrebuild⟩ :=
        BC.SubtypeTF.consAdt_inv_arlShapes hsubu
      have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
      have hkf : k < τf.length := hlen ▸ hk
      have hFk : τf[k]? = some τf[k] := List.getElem?_eq_getElem hkf
      have hυF := hfields k υ _ hget hFk
      obtain ⟨P₃, P₄, A, hP₂, hFA⟩ := hF T_d αs' n _ hd rfl (by rw [hf]; exact hFk)
      have hwfF : τf[k].WellFormed D Δ := by
        subst hf
        exact BC.TypeDecl.fieldTypes_wellFormed hD hd hwfadt k hkf
      obtain ⟨-, -, hwfυs⟩ := BC.Ty.WellFormed.cons_iff.mp hwfN
      have hwfυ : υ.WellFormed D Δ := hwfυs υ (List.mem_of_getElem? hget)
      rw [hP₂] at hυm
      obtain ⟨Q_Z, b, p, c, hQZ, hυZ, hwrap⟩ :=
        BC.SubtypeTF.fieldWrap_m217B hD hwfυ hwfF hυF hFA hυm
      refine ⟨Q_Z, b, p, c, by rw [hP₂]; exact hQZ,
        BC.Ty.StructAt.append_arlShapes hσN (.cons hget hυZ), fun σ' hrep => ?_⟩
      obtain ⟨N₀, N', hrep₁, hrepN⟩ := BC.Ty.ReplaceAt.split_arlShapes hrep
      obtain rfl := (BC.Ty.ReplaceAt.structAt_arlShapes hrep₁).det hσN
      cases hrepN with
      | @cons _ _ _ _ _ υ₀ υ' _ _ _ hget' hrepυ =>
          rw [hget] at hget'
          cases hget'
          obtain ⟨hnewυ, hfg⟩ := hwrap υ' hrepυ
          have hN' := hrebuild (υs.set k υ') (by simp) (fun j υj Fj hj hFj => by
            by_cases hjk : j = k
            · subst hjk
              rw [List.getElem?_set_self hk] at hj
              cases hj
              rw [hFk] at hFj
              cases hFj
              exact hnewυ
            · rw [List.getElem?_set_ne (Ne.symm hjk)] at hj
              exact hfields j υj Fj hj hFj)
          exact ⟨hrepc _ _ hrep₁ hN', hfg⟩

/-- **A mutable borrow crossed by a structural path, at the value level** (round m217B): a
    mutable-borrow node of `toBC v` at a BC prefix `P` of `M`'s image path, strictly above `M`
    (a `deref` follows), is a value-level mutable borrow at a strict prefix `R_E` of `R` (the tail
    of `Env.arl_topmostCross`, for any such node). -/
theorem Env.arl_crossAt_m217B {v : Value} {R : PathElems} (hR : v.StructAlong R) {m₀ : Value}
    (hrM : Read v R m₀) {P Q₂ : BC.PathElems} (hPR : PathElems.toBCS R = P ++ .deref :: Q₂)
    {b : Option BC.LftVar} {p c : BC.Ty} (hst : BC.Ty.StructAt v.toBC P (.mutBorrow b p c)) :
    ∃ (R_E S_E : PathElems) (ℓE : LoanId) (β₀E : Lifetime) (βE : Option Lifetime)
      (σ0E σE : BC.Ty) (uE : Value),
      R = R_E ++ S_E ∧ S_E ≠ [] ∧ Read v R_E (.mutBorrow ℓE β₀E βE σ0E σE uE) ∧
        PathElems.toBCS R_E = P := by
  obtain ⟨R_E, R₂, hRE, hRE₁, hR₂⟩ := PathElems.toBCS_eq_append_arlLoan hPR
  subst hRE
  obtain ⟨mE, hmE, -⟩ := hrM.split
  obtain ⟨hR_E, hR₂s⟩ := Value.StructAlong.split_fw hR hmE
  have hst' := Read.structAt_toBC hmE hR_E
  rw [hRE₁] at hst'
  have hte := hst'.det hst
  obtain ⟨e₁, R₂', rfl⟩ : ∃ e₁ R₂', R₂ = e₁ :: R₂' := by
    cases R₂ with
    | nil => simp [PathElems.toBCS] at hR₂
    | cons e₁ R₂' => exact ⟨e₁, R₂', rfl⟩
  obtain ⟨ℓE, β₀E, βE, σ0E, σE, uE, rfl⟩ := Value.eq_mutBorrow_of_structAlong_wv hR₂s hte
  exact ⟨R_E, _, ℓE, β₀E, βE, σ0E, σE, uE, rfl, by simp, hmE, hRE₁⟩

/-- **The re-check of a node below a `⊥` after wrapping a mutable borrow inside it** (BC, any
    context and index): `N ≤ ⊥ A`, the mutable borrow `m` at the structural path `Q₁` of `N` with
    no mutable borrow crossed strictly above it in `N`. Then `N[Q₁ := ⊥ m] ≤ ⊥ A` and `m` is
    forgettable (round m233A: ported from m230I's kernel-checked
    `Tests/M230IBotNodeScratch.lean`). With the rebuild of a descent outcome (`hrb` of `Env.RnfBotCross_m52A`,
    `BC.SubtypeTF.ArlPreTop`) this is (R) for the wrap of `m`. -/
theorem BC.SubtypeTF.botNode_replaceBot_m230I {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    (hD : D.WellFormed) {Γ : BC.LftCtx} {Α : BC.LftSet} {N N' A : BC.Ty} {Q₁ : BC.PathElems}
    {b : Option BC.LftVar} {p c : BC.Ty} (hwfN : N.WellFormed D Δ)
    (hNM : BC.Ty.StructAt N Q₁ (.mutBorrow b p c))
    (hrep : BC.Ty.ReplaceAt N Q₁ (.mutBorrow b p c) (.bot (.mutBorrow b p c)) N')
    (hnm : ∀ Q₁' Q₂' (b' : Option BC.LftVar) p' c', Q₁ = Q₁' ++ .deref :: Q₂' →
      BC.Ty.StructAt N Q₁' (.mutBorrow b' p' c') → False)
    (h : BC.SubtypeTF D Δ Γ Α N (.bot A)) :
    BC.SubtypeTF D Δ Γ Α N' (.bot A) ∧ ∃ Α' ins, BC.Forgettable D Δ Γ Α' ins (.mutBorrow b p c) := by
  have hNsh : N.StructHead := hNM.structHead (by simp [BC.Ty.StructHead])
  obtain ⟨hfN, hcN, hwA⟩ := BC.SubtypeTF.bot_inv_structHead_fw h hNsh
  have hfN' := BC.Forgettable.replaceAt_bot_pre hD (.reflOld rfl) hrep hwfN
    (BC.Ty.botPromisesAlong_noMut_arlShapes hNM fun Q₁' Q₂' b' p' c' hP₂ hs =>
      hnm Q₁' Q₂' b' p' c' hP₂ hs) hfN
  have hcNN' : BC.Compat D N N' := hrep.compat hwfN (.symm (.bot rfl (.reflOld rfl)))
  exact ⟨.bot rfl rfl hfN' (.trans hcN hcNN') hwA, BC.Forgettable.descend hD hNM.forgetAt hwfN hfN⟩

end BorrowCheck.LLBCA

end
