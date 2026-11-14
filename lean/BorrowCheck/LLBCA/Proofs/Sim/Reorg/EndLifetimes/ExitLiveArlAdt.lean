module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ExitLiveArlShapes

/-!
# The ADT image of the exit walk below a visible activated reserved loan (`reports/bc3-w3-r3.md`)

Shape (d) of `Env.exitLiveWalk_arlNonStruct` (`ExitLive.lean`): the given-back value holds an
unfolded constructor where `u`'s future type records the ADT type (Subtype-Cons-Adt), and `M`'s
image lies in an instantiated field type. Mechanized here: one constructor layer, with a `⊥` of
the field type at a prefix of `M`'s path in the field (the terminal WRAP of `M`).

Proof-only. No rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **Inverting Subtype-Cons-Adt** (trans-free): a constructor value below an ADT type has its
    fields below the instantiated field types `τf` (determined by the declaration and the
    target's arguments), and any fields below them rebuild the subtyping. -/
theorem BC.SubtypeTF.consAdt_inv_arlShapes {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {T T' : String} {n : Nat} {τs υs τs' : List BC.Ty}
    {αs : List (Option BC.LftVar)}
    (h : BC.SubtypeTF D Δ Γ Α (.cons T n τs υs) (.adt T' αs τs')) :
    ∃ τf : List BC.Ty,
      (∃ (T_d : BC.TypeDecl) (αs' : List (Option Lifetime)), D.HasTypeDecl T' T_d ∧
        αs = αs'.map BC.LftVar.ofOpt ∧ T_d.fieldTypes n αs' τs' = τf) ∧
      υs.length = τf.length ∧
      (∀ (k : Nat) (υ F : BC.Ty), υs[k]? = some υ → τf[k]? = some F → BC.SubtypeTF D Δ Γ Α υ F) ∧
      ∀ υs' : List BC.Ty, υs'.length = υs.length →
        (∀ (k : Nat) (υ F : BC.Ty), υs'[k]? = some υ → τf[k]? = some F → BC.SubtypeTF D Δ Γ Α υ F) →
        BC.SubtypeTF D Δ Γ Α (.cons T n τs υs') (.adt T' αs τs') := by
  generalize hs : BC.Ty.cons T n τs υs = s at h
  generalize ht : BC.Ty.adt T' αs τs' = t at h
  cases h with
  | refl he =>
      subst he hs
      cases ht
  | consAdt hlτ h0 h1 hd hl hlenτ hc hw hn hex hf hlenυ hall =>
      subst h0 h1
      simp only [BC.Ty.cons.injEq] at hs
      simp only [BC.Ty.adt.injEq] at ht
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hs
      obtain ⟨rfl, rfl, rfl⟩ := ht
      refine ⟨_, ⟨_, _, hd, rfl, hf⟩, hlenυ, fun k υ F hυ hF => ?_, fun υs' hl' hall' => ?_⟩
      · obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hυ
        obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hF
        exact hall k hk
      · exact .consAdt hlτ rfl rfl hd hl hlenτ hc hw hn hex hf (by omega) fun k hk =>
          hall' k _ _ (List.getElem?_eq_getElem hk) (List.getElem?_eq_getElem (by omega))
  | _ => simp_all

/-- A tuple value is never below an ADT type (trans-free). -/
theorem BC.SubtypeTF.tuple_adt_arlShapes {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {τs τs' : List BC.Ty} {T' : String} {αs : List (Option BC.LftVar)}
    (h : BC.SubtypeTF D Δ Γ Α (.tuple τs) (.adt T' αs τs')) : False := by
  generalize hs : BC.Ty.tuple τs = s at h
  generalize ht : BC.Ty.adt T' αs τs' = t at h
  cases h with
  | refl he =>
      subst he hs
      cases ht
  | _ => simp_all

/-- Structural reads compose. -/
theorem BC.Ty.StructAt.append_arlShapes {N u : BC.Ty} {P₂ : BC.PathElems} :
    ∀ {σ : BC.Ty} {P₁ : BC.PathElems}, BC.Ty.StructAt σ P₁ N →
      BC.Ty.StructAt N P₂ u → BC.Ty.StructAt σ (P₁ ++ P₂) u := by
  intro σ P₁ h₁ h₂
  induction h₁ with
  | nil => exact h₂
  | box _ ih => exact .box (ih h₂)
  | tuple hget _ ih => exact .tuple hget (ih h₂)
  | cons hget _ ih => exact .cons hget (ih h₂)
  | mutBorrow _ ih => exact .mutBorrow (ih h₂)

/-- A structural replacement along `P₁ ++ P₂` replaces, at `P₁`, the node there by its own
    replacement along `P₂`. -/
theorem BC.Ty.ReplaceAt.split_arlShapes {u w : BC.Ty} {P₂ : BC.PathElems} :
    ∀ {P₁ : BC.PathElems} {σ σ' : BC.Ty}, BC.Ty.ReplaceAt σ (P₁ ++ P₂) u w σ' →
      ∃ N N', BC.Ty.ReplaceAt σ P₁ N N' σ' ∧ BC.Ty.ReplaceAt N P₂ u w N' := by
  intro P₁
  induction P₁ with
  | nil => exact fun h => ⟨_, _, .nil, h⟩
  | cons e P₁ ih =>
      intro σ σ' h
      cases h with
      | box h =>
          obtain ⟨N, N', h₁, h₂⟩ := ih h
          exact ⟨N, N', .box h₁, h₂⟩
      | tuple hget h =>
          obtain ⟨N, N', h₁, h₂⟩ := ih h
          exact ⟨N, N', .tuple hget h₁, h₂⟩
      | cons hget h =>
          obtain ⟨N, N', h₁, h₂⟩ := ih h
          exact ⟨N, N', .cons hget h₁, h₂⟩
      | mutBorrow h =>
          obtain ⟨N, N', h₁, h₂⟩ := ih h
          exact ⟨N, N', .mutBorrow h₁, h₂⟩

/-- A structural replacement reads its replaced node structurally. -/
theorem BC.Ty.ReplaceAt.structAt_arlShapes {σ σ' u w : BC.Ty} {P : BC.PathElems}
    (h : BC.Ty.ReplaceAt σ P u w σ') : BC.Ty.StructAt σ P u := by
  induction h with
  | nil => exact .nil
  | box _ ih => exact .box ih
  | tuple hget _ ih => exact .tuple hget ih
  | cons hget _ ih => exact .cons hget ih
  | mutBorrow _ ih => exact .mutBorrow ih

/-- **Residue (merge with `main`, TODO(merge-v?))**: `BC.SubtypeTF.adtField_replaceBot_arlShapes`
    when a mutable borrow crossed by the path `P₁` above the constructor is related to `τ` only by
    Subtype-MutableBorrow-Dead-Right (`BC.SubtypeTF.DeadRightAlong`). Owed: the Dead-Right step
    survives the replacement below it (forgettability of the replaced source borrow, cf.
    `BC.SubtypeTF.replaceBot_pre'_deadRight`), and `m` is forgettable (descending the forgettable
    source borrow). Verdict: UNKNOWN. -/
theorem BC.SubtypeTF.adtField_replaceBot_deadRight_residue {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    (hD : D.WellFormed) {Γ : BC.LftCtx} {Α : BC.LftSet} {σ τ σ' : BC.Ty}
    {P₁ P₂ : BC.PathElems} {k : Nat} {β : Option Lifetime} {p c : BC.Ty}
    {T' : String} {αs : List (Option BC.LftVar)} {τs' : List BC.Ty}
    (hwfσ : σ.WellFormed D Δ) (hwfτ : τ.WellFormed D Δ)
    (hσm : BC.Ty.StructAt σ (P₁ ++ .field k :: P₂) (.mutBorrow β p c))
    (hrep : BC.Ty.ReplaceAt σ (P₁ ++ .field k :: P₂) (.mutBorrow β p c)
      (.bot (.mutBorrow β p c)) σ')
    (hnm : ∀ Q₁ Q₂ (β' : Option BC.LftVar) p' c', P₂ = Q₁ ++ .deref :: Q₂ →
      BC.Ty.StructAt σ (P₁ ++ .field k :: Q₁) (.mutBorrow β' p' c') → False)
    (hτ : BC.Ty.StructAt τ P₁ (.adt T' αs τs'))
    (hF : ∀ (T_d : BC.TypeDecl) (αs' : List (Option Lifetime)) (n : Nat) (F : BC.Ty),
      D.HasTypeDecl T' T_d → αs = αs'.map BC.LftVar.ofOpt →
      (T_d.fieldTypes n αs' τs')[k]? = some F →
      ∃ P₃ P₄ A, P₂ = P₃ ++ P₄ ∧ BC.Ty.StructAt F P₃ (.bot A))
    (h : BC.SubtypeTF D Δ Γ Α σ τ) (hdr : BC.SubtypeTF.DeadRightAlong D Δ Γ Α σ τ P₁) :
    BC.SubtypeTF D Δ Γ Α σ' τ ∧
      ∃ Α' ins, BC.Forgettable D Δ Γ Α' ins (.mutBorrow β p c) := by
  sorry

/-- **The re-check after wrapping a mutable borrow below a constructor recorded as an ADT type**
    (BC, any context and index): `σ ≤ τ` (trans-free), `τ` records an ADT type `adt T' αs τs'` at
    the structural path `P₁` where `σ` holds a constructor (Subtype-Cons-Adt), and the mutable
    borrow `m` sits at the path `P₂` of the constructor's field `k`, whose instantiated field type
    has a `⊥` at a prefix of `P₂` (`hF`). Replacing `m` by `⊥ m` keeps the subtyping
    (`BC.SubtypeTF.replaceBot_pre` in the field, Subtype-Cons-Adt rebuilt, the congruences above
    by `BC.SubtypeTF.structPath_inv`, through any crossed borrow above the constructor: `hnm` only
    excludes crossings inside the field), and `m` is forgettable (Subtype-Bot at the field's
    `⊥`). -/
theorem BC.SubtypeTF.adtField_replaceBot_arlShapes {D : BC.DeclCtx} {Δ : BC.TyVarCtx}
    (hD : D.WellFormed) {Γ : BC.LftCtx} {Α : BC.LftSet} {σ τ σ' : BC.Ty}
    {P₁ P₂ : BC.PathElems} {k : Nat} {β : Option Lifetime} {p c : BC.Ty}
    {T' : String} {αs : List (Option BC.LftVar)} {τs' : List BC.Ty}
    (hwfσ : σ.WellFormed D Δ) (hwfτ : τ.WellFormed D Δ)
    (hσm : BC.Ty.StructAt σ (P₁ ++ .field k :: P₂) (.mutBorrow β p c))
    (hrep : BC.Ty.ReplaceAt σ (P₁ ++ .field k :: P₂) (.mutBorrow β p c)
      (.bot (.mutBorrow β p c)) σ')
    (hnm : ∀ Q₁ Q₂ (β' : Option BC.LftVar) p' c', P₂ = Q₁ ++ .deref :: Q₂ →
      BC.Ty.StructAt σ (P₁ ++ .field k :: Q₁) (.mutBorrow β' p' c') → False)
    (hτ : BC.Ty.StructAt τ P₁ (.adt T' αs τs'))
    (hF : ∀ (T_d : BC.TypeDecl) (αs' : List (Option Lifetime)) (n : Nat) (F : BC.Ty),
      D.HasTypeDecl T' T_d → αs = αs'.map BC.LftVar.ofOpt →
      (T_d.fieldTypes n αs' τs')[k]? = some F →
      ∃ P₃ P₄ A, P₂ = P₃ ++ P₄ ∧ BC.Ty.StructAt F P₃ (.bot A))
    (h : BC.SubtypeTF D Δ Γ Α σ τ) :
    BC.SubtypeTF D Δ Γ Α σ' τ ∧
      ∃ Α' ins, BC.Forgettable D Δ Γ Α' ins (.mutBorrow β p c) := by
  obtain ⟨N, hσN, hNm⟩ := BC.Ty.StructAt.split_arlShapes hσm
  obtain ⟨N₀, N', hrep₁, hrepN⟩ := BC.Ty.ReplaceAt.split_arlShapes hrep
  rcases BC.SubtypeTF.structPath_inv hσN hwfσ h with ⟨τu, hstu, hsubu, hrepc⟩ |
      ⟨Q₁, e, Q₂, τ₁, hQ, hst₁, hn⟩ | hdr
  rotate_left
  · rw [hQ] at hτ
    exact absurd (hτ.prefix_structHead hst₁) hn
  · exact BC.SubtypeTF.adtField_replaceBot_deadRight_residue hD hwfσ hwfτ hσm hrep hnm hτ hF h hdr
  cases hstu.det hτ
  have hwfN : N.WellFormed D Δ := hσN.wellFormed hwfσ
  have hwfadt : (BC.Ty.adt T' αs τs').WellFormed D Δ := hτ.wellFormed hwfτ
  cases hNm with
  | tuple hget hυm => exact (BC.SubtypeTF.tuple_adt_arlShapes hsubu).elim
  | @cons T n τs υs _ υ _ _ hget hυm =>
      obtain rfl := (BC.Ty.ReplaceAt.structAt_arlShapes hrep₁).det hσN
      cases hrepN with
      | @cons _ _ _ _ _ υ₀ υ' _ _ _ hget' hrepυ =>
          rw [hget] at hget'
          cases hget'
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
          have hnmυ : ∀ Q₁ Q₂ (β' : Option BC.LftVar) p' c', P₂ = Q₁ ++ .deref :: Q₂ →
              BC.Ty.StructAt υ Q₁ (.mutBorrow β' p' c') → False := by
            intro Q₁ Q₂ β' p' c' hQ hs
            exact hnm Q₁ Q₂ β' p' c' hQ
              (BC.Ty.StructAt.append_arlShapes hσN (.cons hget hs))
          have hbp := BC.Ty.botPromisesAlong_noMut_arlShapes (D := D)
            (τ_b := .mutBorrow β p c) hυm hnmυ
          rw [hP₂] at hυm
          obtain ⟨X, hυX, hXm⟩ := BC.Ty.StructAt.split_arlShapes hυm
          rw [← hP₂] at hυm
          obtain ⟨Α', hb⟩ := BC.SubtypeTF.at_bot_wf hυX hwfυ hυF hFA
          have hpre : τf[k].BotPrefix D P₂ (.mutBorrow β p c) := by
            refine ⟨P₃, P₄, A, hP₂, hFA, fun h4 => ?_⟩
            subst h4
            cases hXm
            exact .symm (.bot rfl (.symm (BC.SubtypeTF.bot_inv_mutBorrow hb).2.1))
          have hnewυ := BC.SubtypeTF.replaceBot_pre hD (.reflOld rfl) hrepυ hwfυ hbp hυF hwfF hpre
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
          refine ⟨hrepc _ _ hrep₁ hN', ?_⟩
          obtain ⟨u, Α'', hXu, hum, hfu⟩ := BC.SubtypeTF.forgettable_at_bot_deep hXm.forgetAt
            ⟨_, _, _, rfl⟩ hb
          have hwfu : u.WellFormed D Δ := hXu.wellFormed (hυX.wellFormed hwfυ)
          exact BC.Forgettable.descend hD hum hwfu hfu

/-- A node with a non-empty structural path below it has a structural head. -/
theorem BC.Ty.StructAt.structHead_cons_arlShapes {τ u : BC.Ty} {e : BC.PathElem}
    {P : BC.PathElems} (h : BC.Ty.StructAt τ (e :: P) u) : τ.StructHead := by
  cases h with
  | box _ => trivial
  | tuple _ _ => trivial
  | cons _ _ => trivial
  | mutBorrow _ => trivial

/-- **The terminal WRAP of `M` in the ARL situation with an ADT image** (shape (d), one
    constructor layer): `τ_f` records an ADT type at the strict structural prefix `P₁ ≠ []` of
    `M`'s image path where the given-back value holds a constructor (Subtype-Cons-Adt), `M` sits at
    the path `P₂` of its field `k`, and the instantiated field type has a `⊥` at a prefix of `P₂`
    (`hF`); `R` crosses no mutable borrow; any `β`. `M` is wrapped as `⊥(some M) (toBC M)`; the new
    re-check is `BC.SubtypeTF.adtField_replaceBot_arlShapes` in the outcome's context, and the
    RightForget forgettability premise is `BC.Forgettable.replaceAt_bot_pre`. -/
theorem Env.ExitWrapStep.of_arlBotAdt_arlShapes {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω) (hhw : Env.HiddenWf Γ Ω)
    {i : Nat} {x : String} {root : Value} {Q : PathElems} {a : Option Lifetime}
    {τ_p₁ τ_c₁ : BC.Ty} {β : Option Lifetime} {τ_f : BC.Ty} {γ : Option Lifetime}
    {v : Value} {R : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value} {P₁ P₂ : BC.PathElems} {k : Nat}
    {T' : String} {αs : List (Option BC.LftVar)} {τs' : List BC.Ty}
    (hget : Ω.bindings[i]? = some (.named x, root)) (hQ : root.FoldedSpineAlong Q)
    (hrK : Read root Q (.activatedResLoan a τ_p₁ τ_c₁ β τ_f (.fakeMutLoan γ v)))
    (hR : v.StructAlong R) (hrM : Read v R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hP : PathElems.toBCS R = P₁ ++ .field k :: P₂) (hP₁ : P₁ ≠ [])
    (hτ₁ : BC.Ty.StructAt τ_f P₁ (.adt T' αs τs'))
    (hF : ∀ (T_d : BC.TypeDecl) (αs' : List (Option Lifetime)) (n : Nat) (F : BC.Ty),
      D.HasTypeDecl T' T_d → αs = αs'.map BC.LftVar.ofOpt →
      (T_d.fieldTypes n αs' τs')[k]? = some F →
      ∃ P₃ P₄ A, P₂ = P₃ ++ P₄ ∧ BC.Ty.StructAt F P₃ (.bot A))
    (hnm : ∀ Q₁ Q₂ (β' : Option BC.LftVar) p' c', PathElems.toBCS R = Q₁ ++ .deref :: Q₂ →
      BC.Ty.StructAt v.toBC Q₁ (.mutBorrow β' p' c') → False)
    (hnc : ∀ R₁ S, R = R₁ ++ S → S ≠ [] →
      ∀ ℓ' β₀ β' σ_0 σ u, ¬ Read v R₁ (.mutBorrow ℓ' β₀ β' σ_0 σ u)) :
    ∃ out, Write root (Q ++ .loan :: .loan :: R)
        (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC)
        out ∧
      Env.ExitWrapStep D Δ Γ Ω (Ω.update i out) ∧
      HasType D Δ ((Env.hctx Γ Ω).killOpt α) ∅ w τ_p ∧ BC.LftLe (Env.hctx Γ Ω) α (some α₀) := by
  have hD : D.WellFormed := hwf.declsWf
  obtain ⟨v', hwv⟩ := read_write_exists hrM
    (.bot (some (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p w).toBC)
  obtain ⟨htf, hwfσc, hwfv, hτfwf, hσR, hrep, hwM⟩ :=
    Env.arlWrapM_recheckInputs hwf hget hQ hrK hR hrM hwv
  simp only [Value.toBC] at hrep
  have hσ : v.toBC.StructHead := hσR.structHead trivial
  have hτ : (∃ A', τ_f = .bot A') ∨ τ_f.StructHead := by
    obtain ⟨e, P₁', rfl⟩ := List.exists_cons_of_ne_nil hP₁
    exact .inr (BC.Ty.StructAt.structHead_cons_arlShapes hτ₁)
  have hc : BC.Compat D (BC.Ty.mutBorrow α τ_p w.toBC) (BC.Ty.mutBorrow α τ_p w.toBC) :=
    .reflOld rfl
  have hbp : BC.Ty.BotPromisesAlong D (BC.Ty.mutBorrow α τ_p w.toBC) v.toBC
      (PathElems.toBCS R) := BC.Ty.botPromisesAlong_noMut_arlShapes hσR hnm
  have hσR' := hσR
  have hrep' := hrep
  rw [hP] at hσR' hrep'
  have hnm' : ∀ Q₁ Q₂ (β' : Option BC.LftVar) p' c', P₂ = Q₁ ++ .deref :: Q₂ →
      BC.Ty.StructAt v.toBC (P₁ ++ .field k :: Q₁) (.mutBorrow β' p' c') → False :=
    fun Q₁ Q₂ β' p' c' hQ hs => hnm (P₁ ++ .field k :: Q₁) Q₂ β' p' c' (by rw [hP, hQ]; simp) hs
  /- `M`'s BC forgettability (some index) and the new re-check, per outcome -/
  obtain ⟨Α₁, ins₁, hfM, hre⟩ : ∃ Α₁ ins₁, BC.Forgettable D Δ.toBC (Env.hctx Γ Ω) Α₁ ins₁
        (.mutBorrow α τ_p w.toBC) ∧
      BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
        (Value.fakeMutLoan γ v').toBC (.mutLoan β τ_f) := by
    rcases BC.SubtypeTF.mutLoan_botAt_inv_live hD htf hwfσc hσ hτ with
      ⟨hle, hsub⟩ | ⟨hd, hsub, hfσ⟩
    · obtain ⟨hnew, Α₁, ins₁, hf₁⟩ := BC.SubtypeTF.adtField_replaceBot_arlShapes hD hwfv hτfwf
        hσR' hrep' hnm' hτ₁ hF hsub
      refine ⟨Α₁, ins₁, hf₁, ?_⟩
      simp only [Value.toBC]
      exact (BC.SubtypeTF.mutLoan rfl rfl hle hnew).toSubtype
    · obtain ⟨Α₁, ins₁, hf₁⟩ := BC.Forgettable.descend hD hσR.forgetAt hwfv hfσ
      obtain ⟨hnew, -⟩ := BC.SubtypeTF.adtField_replaceBot_arlShapes hD hwfv hτfwf
        hσR' hrep' hnm' hτ₁ hF hsub
      have hfv' := BC.Forgettable.replaceAt_bot_pre hD hc hrep hwfv hbp hfσ
      refine ⟨Α₁, ins₁, hf₁, ?_⟩
      simp only [Value.toBC]
      exact (BC.SubtypeTF.mutLoanRightForget rfl rfl (.mutLoanDeadLeft rfl rfl hd hnew)
        (.mutLoan rfl hfv' (.inl rfl))).toSubtype
  exact Env.ExitWrapStep.of_arlWrapM_arlShapes hwf hhw hget hQ hrK hR hrM hwv hfM
    (by simp only [Value.toBC]; exact .reflOld rfl) (by simpa only [Value.toBC] using hwM) hre
    fun _ => Env.WrapCrossHAtIn.fml_of_noCross hnc

end BorrowCheck.LLBCA

end
