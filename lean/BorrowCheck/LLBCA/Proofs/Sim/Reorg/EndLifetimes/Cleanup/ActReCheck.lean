module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldResFlip
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.LandingSiteAbs

/-!
# The field re-check of an activation site's realization (round m14, w3)

The shared step `hre` of the realizations of an activation site in a field of a fold anchor
(`Env.ProgressOpen.realizeActDeresFold`, `Env.ProgressOpen.realizeActArlFold`): the rewritten
field is re-checked against its declared type. The re-check is recomputed from the field's
current typing, not from the site's (whose index is existential):

- along a structural path of the field, `BC.SubtypeTF.structPath_inv` inverts the field's
  typing to the node's, at the BC index, with the congruence that rebuilds the field
  (`Env.foldField_recheck_m14w3`, the shape of `Env.foldField_rebuild_struct` at the anchor's
  context `kill ζ`);
- at the node, a live reservation's typing is a chain of right rules over
  Subtype-ReservedLoan-Left, whose only premise on the rest of the derivation is the flipped view
  `mut_loan β τ_f` below the target (`resLoan_rightChain_m14w3`), so any node whose view is below
  every target of `mut_loan β τ_f` re-checks (the de-reservation's view, the ARL's view); or the
  chain ends at a reserved-loan type of the target (Subtype-Refl or Subtype-ReservedLoan: the
  reservation kept by the type) or at a forgettability rule (RightForget, Bot, Dead-Right), the
  escapes `ResLoanNodeEsc_m14w3`.

Round m163B: `structPathR_inv_m163B` also passes the type-level right layers of the target
(`RightLayerStep_m163B`: Subtype-MutableLoan/SharedLoan/ReservedLoan/ReservedBorrow-Right, congruences
on the target with the source unchanged); its escapes are `StructPathEscR_m163B`, read by
`Value.WellFormed.resRecheckR_m163B`.

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m14, w3): the escapes of `resLoan_rightChain_m14w3`: the chain of right rules
    over the reserved-loan view `σ` ends at a reserved-loan type (Subtype-Refl or
    Subtype-ReservedLoan: the target keeps the reservation), or at a rule whose premise is the
    forgettability of `σ` (Subtype-MutableLoan-RightForget, Subtype-Bot, the Dead-Right rules). -/
def ResLoanNodeEsc_m14w3 (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (σ : BC.Ty) :
    Prop :=
  (∃ (Α : BC.LftSet) (a b : Option BC.LftVar) (p c f : BC.Ty),
    BC.SubtypeTF D Δ Γ Α σ (.resLoan a p c b f)) ∨
  ∃ (Α : BC.LftSet) (ins : Bool), BC.Forgettable D Δ Γ Α ins σ

/-- **The typing of a reserved-loan view is a chain of right rules over
    Subtype-ReservedLoan-Left** (round m14, w3), or escapes (`ResLoanNodeEsc_m14w3`): so a `w`
    below every target of the flipped view `mut_loan β τ_f` (`H`) is below the target. -/
theorem resLoan_rightChain_m14w3 {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α β : Option Lifetime} {τ_p τ_c τ_f w : BC.Ty}
    (H : ∀ Α Y, BC.SubtypeTF D Δ Γ Α (.mutLoan β τ_f) Y → BC.SubtypeTF D Δ Γ Α w Y) :
    ∀ (n : Nat) {Α : BC.LftSet} {X : BC.Ty}, sizeOf X < n →
      BC.SubtypeTF D Δ Γ Α (.resLoan α τ_p τ_c β τ_f) X →
      BC.SubtypeTF D Δ Γ Α w X ∨
        ResLoanNodeEsc_m14w3 D Δ Γ (.resLoan α τ_p τ_c β τ_f)
  | 0, _, _, hn, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, Α, X, hn, h => by
      cases h with
      | refl he =>
          subst he
          exact .inr (.inl ⟨Α, _, _, _, _, _, .refl rfl⟩)
      | resLoan h0 h1 hge hle hp hc hf hwp =>
          subst h1
          exact .inr (.inl ⟨Α, _, _, _, _, _, .resLoan h0 rfl hge hle hp hc hf hwp⟩)
      | resLoanLeft h0 _ _ _ _ _ hm _ =>
          simp only [BC.Ty.resLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨-, -, -, rfl, rfl⟩ := h0
          exact .inl (H Α X hm)
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          subst h1
          rcases resLoan_rightChain_m14w3 H n
              (lt_of_lt_of_le (ABS.sz_resLoan_mutLoan _ _ _ _ _) (Nat.le_of_lt_succ hn)) hm with
              h' | h'
          · exact .inl (.resLoanRight rfl hd hc1 hc2 h' hw1 hw2)
          · exact .inr h'
      | resBorrowRight h1 hm hw =>
          subst h1
          rcases resLoan_rightChain_m14w3 H n
              (lt_of_lt_of_le (ABS.sz_resBorrow _ _ _ _) (Nat.le_of_lt_succ hn)) hm with
              h' | h'
          · exact .inl (.resBorrowRight rfl h' hw)
          · exact .inr h'
      | mutLoanRight h0 h1 hm =>
          subst h0 h1
          rcases resLoan_rightChain_m14w3 H n
              (lt_of_lt_of_le (ABS.sz_mutLoan _ _) (Nat.le_of_lt_succ hn)) hm with
              h' | h'
          · exact .inl (.mutLoanRight rfl rfl h')
          · exact .inr h'
      | shrLoanRight h0 h1 hm =>
          subst h0 h1
          rcases resLoan_rightChain_m14w3 H n
              (lt_of_lt_of_le (ABS.sz_shrLoan _ _) (Nat.le_of_lt_succ hn)) hm with
              h' | h'
          · exact .inl (.shrLoanRight rfl rfl h')
          · exact .inr h'
      | mutLoanRightForget h0 _ _ hf =>
          subst h0
          exact .inr (.inr ⟨Α, true, hf⟩)
      | bot h0 _ hf _ _ =>
          subst h0
          exact .inr (.inr ⟨Α, false, hf⟩)
      | mutBorrowDeadRight _ _ hf _ _ => exact .inr (.inr ⟨Α, false, hf⟩)
      | shrBorrowDeadRight _ _ hf _ => exact .inr (.inr ⟨Α, false, hf⟩)
      | _ => simp_all

/-- Structural paths compose (round m15, w3). -/
theorem Ty.StructAt.append_m15w3 {u v m : BC.Ty} {Q R : BC.PathElems} (h₁ : BC.Ty.StructAt u Q v)
    (h₂ : BC.Ty.StructAt v R m) : BC.Ty.StructAt u (Q ++ R) m := by
  induction h₁ with
  | nil => exact h₂
  | box _ ih => exact .box (ih h₂)
  | tuple hget _ ih => exact .tuple hget (ih h₂)
  | cons hget _ ih => exact .cons hget (ih h₂)
  | mutBorrow _ ih => exact .mutBorrow (ih h₂)

/-- Proof-only (round m15, w3): the escapes of `structPathC_inv_m15w3` other than a Dead-Right
    crossing of the outer level: at a level reached through Subtype-Cons-Adt (the source node at
    `P₁`, typed `σ₁ ≤ τ₁` there), the target leaves the structural heads at a node that is no ADT
    type, or (`P₁ ≠ []`) a crossed mutable borrow is related only by Dead-Right. -/
def StructPathEscC_m15w3 (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (σ : BC.Ty)
    (P : BC.PathElems) : Prop :=
  ∃ (P₁ P₂ : BC.PathElems) (σ₁ τ₁ : BC.Ty) (Α₁ : BC.LftSet), P = P₁ ++ P₂ ∧
    BC.Ty.StructAt σ P₁ σ₁ ∧ BC.SubtypeTF D Δ Γ Α₁ σ₁ τ₁ ∧
    ((∃ Q₁ e Q₂ τ₂, P₂ = Q₁ ++ e :: Q₂ ∧ BC.Ty.StructAt τ₁ Q₁ τ₂ ∧ ¬ τ₂.StructHead ∧
        ¬ ∃ T αs τs, τ₂ = .adt T αs τs) ∨
      (P₁ ≠ [] ∧ BC.SubtypeTF.DeadRightAlong D Δ Γ Α₁ σ₁ τ₁ P₂))

/-- **Inversion along a structural path through Subtype-Cons-Adt** (round m15, w3; extends
    `BC.SubtypeTF.structPath_inv`): where the target is an ADT type over a constructor value of
    the source, the derivation is Subtype-Cons-Adt, a congruence on the fields: the inversion
    continues in the field at its declared type. Outcomes: the node's typing with the rebuild;
    a Dead-Right crossing at the outer level (`DeadRightAlong`); or a nested or non-ADT escape. -/
theorem structPathC_inv_m15w3 {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (n : Nat) {σ : BC.Ty} {P : BC.PathElems} {u : BC.Ty} {Α : BC.LftSet} {τ : BC.Ty},
      P.length < n → BC.Ty.StructAt σ P u → σ.WellFormed D Δ → BC.SubtypeTF D Δ Γ Α σ τ →
      (∃ Α' τu, BC.SubtypeTF D Δ Γ Α' u τu ∧ ∀ w σ', BC.Ty.ReplaceAt σ P u w σ' →
          BC.SubtypeTF D Δ Γ Α' w τu → BC.SubtypeTF D Δ Γ Α σ' τ) ∨
        BC.SubtypeTF.DeadRightAlong D Δ Γ Α σ τ P ∨ StructPathEscC_m15w3 D Δ Γ σ P
  | 0, _, _, _, _, _, hn, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, σ, P, u, Α, τ, hn, hst, hwf, h => by
      rcases BC.SubtypeTF.structPath_inv hst hwf h with
        ⟨τu, -, hsub, hrep⟩ | ⟨Q₁, e, Q₂, τ₂, hQ, hstτ, hnh⟩ | hdr
      · exact .inl ⟨_, τu, hsub, hrep⟩
      · by_cases hadt : ∃ T αs τs, τ₂ = .adt T αs τs
        swap
        · exact .inr (.inr ⟨[], P, σ, τ, Α, rfl, .nil, h,
            .inl ⟨Q₁, e, Q₂, τ₂, hQ, hstτ, hnh, hadt⟩⟩)
        obtain ⟨T, αv, τsT, rfl⟩ := hadt
        subst hQ
        obtain ⟨σ₁, hσ₁, hrest⟩ := BC.Ty.StructAt.split_drr hst
        rcases BC.SubtypeTF.structPath_inv hσ₁ hwf h with
          ⟨τu₁, hst₁, hsub₁, hrep₁⟩ | ⟨Q₁', e', Q₂', τ₃, hQ', hstτ', hnh'⟩ | hdr₁
        · cases hst₁.det hstτ
          have hwf₁ := hσ₁.wellFormed hwf
          cases hrest with
          | @cons T' n' τs' υs k υ _ P' hget hrest' =>
              cases hsub₁ with
              | consAdt hlv h0 h1 hT hlα hlenτ hcomp hwfτ hn' hex hft hlenυ hall =>
                  simp only [BC.Ty.cons.injEq] at h0
                  obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
                  simp only [BC.Ty.adt.injEq] at h1
                  obtain ⟨rfl, rfl, rfl⟩ := h1
                  have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
                  have hυ : υs[k] = υ := (List.getElem?_eq_some_iff.mp hget).2
                  have hwfυ : υ.WellFormed D Δ :=
                    (BC.Ty.WellFormed.cons_iff.mp hwf₁).2.2 υ (List.mem_of_getElem? hget)
                  have hsubk := hall k hk
                  rw [hυ] at hsubk
                  have hn₂ : Q₂.length < n := by
                    simp only [List.length_append, List.length_cons] at hn
                    omega
                  have hσk : BC.Ty.StructAt σ (Q₁ ++ [.field k]) υ :=
                    Ty.StructAt.append_m15w3 hσ₁ (.cons hget .nil)
                  have hPe : Q₁ ++ BC.PathElem.field k :: Q₂ = (Q₁ ++ [.field k]) ++ Q₂ := by simp
                  rcases structPathC_inv_m15w3 n hn₂ hrest' hwfυ hsubk with
                    ⟨Α', τu', hsub', hrep'⟩ | hdr' | ⟨P₁', P₂', σ₂, τ₂', Α₂, hP, hs2, ht2, hesc⟩
                  · refine .inl ⟨Α', τu', hsub', fun w σ' hr hw => ?_⟩
                    obtain ⟨m', hr1, hr2⟩ := BC.Ty.ReplaceAt.split_drr hσ₁ hr
                    cases hr1 with
                    | @cons _ _ _ _ _ υ₀ υ' _ _ _ hg hr1' =>
                        rw [hget] at hg
                        cases hg
                        have hυ' := hrep' w υ' hr1' hw
                        refine hrep₁ _ σ' hr2 (.consAdt hlv rfl rfl hT hlα hlenτ hcomp hwfτ hn'
                          hex hft (by simpa using hlenυ) fun j hj => ?_)
                        have hj' : j < υs.length := by simpa using hj
                        by_cases hjk : j = k
                        · subst hjk
                          simpa using hυ'
                        · simp only [List.getElem_set_ne (Ne.symm hjk)]
                          exact hall j hj'
                  · exact .inr (.inr ⟨Q₁ ++ [.field k], Q₂, υ, _, _, hPe, hσk, hsubk,
                      .inr ⟨by simp, hdr'⟩⟩)
                  · refine .inr (.inr ⟨Q₁ ++ .field k :: P₁', P₂', σ₂, τ₂', Α₂, by simp [hP],
                      Ty.StructAt.append_m15w3 hσ₁ (.cons hget hs2), ht2, ?_⟩)
                    rcases hesc with hesc | ⟨-, hdr'⟩
                    · exact .inl hesc
                    · exact .inr ⟨by simp, hdr'⟩
              | _ => simp_all
          | box _ => cases hsub₁ with | _ => simp_all
          | tuple _ _ => cases hsub₁ with | _ => simp_all
          | mutBorrow _ => cases hsub₁ with | _ => simp_all
        · rw [hQ'] at hstτ
          exact absurd (hstτ.prefix_structHead hstτ') hnh'
        · obtain ⟨R₁, R₂, a, b, p, c, p', c', hR, h₁, h₂, h₃⟩ := hdr₁
          exact .inr (.inl ⟨R₁, R₂ ++ e :: Q₂, a, b, p, c, p', c', by simp [hR], h₁, h₂, h₃⟩)
      · exact .inr (.inl hdr)

/-- **The field re-check of a rewritten live reservation** (round m14, w3; the shape of
    `Env.foldField_rebuild_struct` at the anchor's context `kill ζ`, for a reservation's
    realization): in the field `k` of a well-formed folded value, a live reservation `N` at a
    structural path `P` is replaced by a node `u` whose view is below every target of `N`'s
    flipped view `mut_loan β τ_f` (`H`). The rewritten field re-checks against its declared type,
    unless the field's type leaves the structural heads above the end of `P` at a non-ADT node or
    below an ADT type (round m15: Subtype-Cons-Adt is inverted, `structPathC_inv_m15w3`), a
    mutable borrow crossed by `P` is related only by Subtype-MutableBorrow-Dead-Right, or the
    node's typing escapes the chain over Subtype-ReservedLoan-Left (`ResLoanNodeEsc_m14w3`). -/
theorem Value.WellFormed.resRecheck_m14w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hD : D.WellFormed)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ Γ Α ad)
    (hk : k < vs.length) {P : PathElems} (hS : vs[k].StructAlong P) {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value} {vis : Bool}
    {τs_l : List BC.Ty} (hrN : Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    {u : Value}
    (H : ∀ Α' Y, BC.SubtypeTF D Δ.toBC (Γ.killOpt ζ) Α' (.mutLoan β (latestFuture τ_f τs_l)) Y →
      BC.SubtypeTF D Δ.toBC (Γ.killOpt ζ) Α' u.toBC Y)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) :
    (∀ f', Write vs[k] P u f' → BC.Subtype D Δ.toBC (Γ.killOpt ζ) Α f'.toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∨
    StructPathEscC_m15w3 D Δ.toBC (Γ.killOpt ζ) vs[k].toBC (PathElems.toBCS P) ∨
    BC.SubtypeTF.DeadRightAlong D Δ.toBC (Γ.killOpt ζ) Α vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P) ∨
    ResLoanNodeEsc_m14w3 D Δ.toBC (Γ.killOpt ζ)
      (.resLoan α τ_p v_c.toBC β (latestFuture τ_f τs_l)) := by
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  have hty : BC.Subtype D Δ.toBC (Γ.killOpt ζ) Α vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := (hfield T_d hT hk').2
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
  have hst := Read.structAt_toBC hrN hS
  rcases structPathC_inv_m15w3 _ (Nat.lt_succ_self _) hst hfwf (hty.toTransFree hD hfwf) with
    ⟨Αu, τu, hsub, hrepc⟩ | hdr | hesc
  · have hN : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC =
        .resLoan α τ_p v_c.toBC β (latestFuture τ_f τs_l) := by simp [Value.toBC]
    rw [hN] at hsub
    rcases resLoan_rightChain_m14w3 H _ (Nat.lt_succ_self _) hsub with hu | he
    · exact .inl fun f' hwP =>
        (hrepc _ _ (Write.toBC_replaceAt_struct P hS hrN hwP) hu).toSubtype
    · exact .inr (.inr (.inr he))
  · exact .inr (.inr (.inl hdr))
  · exact .inr (.inl hesc)

/-- **The de-reservation's view is below every target of the flipped view** (round m14, w3):
    `toBC RL(false, …) = mut_loan β τ_f` for a visible reservation, `τ_f` (Subtype-MutableLoan-Right
    below `mut_loan β τ_f`) for an invisible one. -/
theorem deres_recheckH_m14w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} (hD : D.WellFormed)
    {ℓ : LoanId} {α₀ β₀ : Lifetime} {β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value}
    {vis : Bool} {τs_l : List BC.Ty}
    (hwL : (latestFuture τ_f τs_l).WellFormed D Δ.toBC) :
    ∀ Α Y, BC.SubtypeTF D Δ.toBC Γ Α (.mutLoan β (latestFuture τ_f τs_l)) Y →
      BC.SubtypeTF D Δ.toBC Γ Α
        (Value.resLoan false ℓ α₀ none τ_p v_c vis β₀ β τ_f τs_l).toBC Y := by
  intro Α Y h
  cases vis with
  | true => simpa [Value.toBC] using h
  | false =>
      have h₁ : BC.SubtypeTF D Δ.toBC Γ Α (latestFuture τ_f τs_l)
          (.mutLoan β (latestFuture τ_f τs_l)) := .mutLoanRight rfl rfl (.refl rfl)
      simpa [Value.toBC] using (h₁.toSubtype.trans h.toSubtype).toTransFree hD hwL

/-- **The view of the ARL wrapping a reservation with its guard is below every target of the
    flipped view** (round m14, w3): `toBC ARL(∅, τ_p, e, β, τ_f, RL) = res_loan(∅, τ_p, e, β, τ_f)`
    is below `mut_loan β τ_f`'s targets by Subtype-ReservedLoan-Left at the empty reservation, its
    guard `&∅ mut(τ_p | e)` forgettable. -/
theorem arl_recheckH_m14w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {β : Option Lifetime}
    {τ_p e L : BC.Ty} {v : Value} (hpe : BC.Compat D τ_p e) (heL : BC.Compat D e L)
    (hfv : BC.Forgettable D Δ.toBC Γ ∅ false (.mutBorrow none τ_p e))
    (hwp : τ_p.WellFormed D Δ.toBC) :
    ∀ Α Y, BC.SubtypeTF D Δ.toBC Γ Α (.mutLoan β L) Y →
      BC.SubtypeTF D Δ.toBC Γ Α (Value.activatedResLoan none τ_p e β L v).toBC Y :=
  fun _ _ h => .resLoanLeft (α := none) (by simp [Value.toBC]) hpe heL .refl BC.Compat.refl hfv h
    hwp

/-- **The activation guard's facts** (round m14, w3): a well-formed closed guard
    `&∅ mut(τ_p | e)`, forgettable, has a well-formed `e` compatible with `τ_p` (its forgettability
    inverted: `e ≤ τ_p`). -/
theorem guard_facts_m14w3 {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} (hD : D.WellFormed)
    {τ_p e : BC.Ty} (hwm : BC.Ty.WellFormedL D Δ.toBC (.mutBorrow none τ_p e))
    (hcl : (BC.Ty.mutBorrow none τ_p e).Closed)
    (hfv : BC.Forgettable D Δ.toBC Γ ∅ false (.mutBorrow none τ_p e)) :
    e.WellFormed D Δ.toBC ∧ BC.Compat D τ_p e := by
  obtain ⟨-, -, hwe, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp (hwm.toWF hcl)
  obtain ⟨hep, -⟩ := BC.Forgettable.mutBorrow_inv' hD hwm hcl hfv
  exact ⟨hwe, (hep.toCompat hD hwe).symm⟩

/-- Proof-only (round m14, w3): the premises of Subtype-ReservedLoan-Left at a reservation
    `res_loan(α, τ_p, τ_c, β, τ_f)` at the index `Α`, with the guard type `e`: the content below
    `e` at `filterLe(α, Α)`, the compatibilities, and `&∅ mut(τ_p | e)` forgettable. -/
def ResLeftData_m14w3 (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (α : Option Lifetime) (τ_p τ_c τ_f e : BC.Ty) : Prop :=
  BC.Subtype D Δ Γ (BC.LftSet.filterLe Γ α Α) τ_c e ∧ BC.Compat D τ_p τ_c ∧
    BC.Compat D τ_c τ_f ∧ BC.Compat D τ_c e ∧
    BC.Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e)

/-- Proof-only (round m14, w3): **the derivation route of an ARL realization** in a field `f` of
    a fold anchor (index `Α`, fold anchor `ζ`): no fold anchor, the site path `Q₁` structural, and
    the field's typing provides Subtype-ReservedLoan-Left's premises at the BC index along `Q₁`
    (the guard `e` of the field's own derivation). -/
def Value.ArlRoute_m14w3 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (f : Value) (ζ : Option Lifetime) (Q₁ : PathElems) (α : Option Lifetime) (τ_p : BC.Ty)
    (v_c : Value) (L : BC.Ty) : Prop :=
  ζ = none ∧ f.StructAlong Q₁ ∧
    ∃ e, ResLeftData_m14w3 D Δ.toBC Γ (BC.Ty.alphaS Γ Α f.toBC (PathElems.toBCS Q₁)) α τ_p
      v_c.toBC L e

/-- Proof-only (round m16, w3): **the derivation route of a VML realization** in the field `f`
    of a fold anchor (index `Α`, fold anchor `ζ`, header `T n αs τs ηs`): no fold anchor, the site
    path `Q₁` structural, the field type reading `mut_loan ρ τ_N` along it for every declaration,
    and `N`'s killed typing `toBC N ≤ τ_N` in `kill ρ` at the BC index along `Q₁`. -/
def Value.RfRoute_m16w3 (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (f : Value) (ζ : Option Lifetime) (Q₁ : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (τs : List BC.Ty) (ηs : List Lifetime) (k : Nat)
    (ρ : Lifetime) (N : Value) : Prop :=
  ζ = none ∧ f.StructAlong Q₁ ∧ ∃ τ_N,
    (∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        BC.Ty.StructAt (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS Q₁)
          (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ_N)) ∧
    BC.Subtype D Δ.toBC (Γ.killOpt (some ρ)) (BC.Ty.alphaS Γ Α f.toBC (PathElems.toBCS Q₁))
      N.toBC τ_N

/-- **The landing walk follows a structural reading of the field type** (round m17, w3): along a
    structural path `P` of `v`, if `v`'s typing (trans-free, at `Α`) reads `u` in the target
    along `P` and no crossed mutable borrow is related only by Dead-Right, the value-guided walk
    `Value.StructAtD` reaches `u` along `P`: at each node the heads agree (compatibility keeps
    shapes) and the derivation is the congruence (or Refl), whose premise relates the children. -/
theorem Value.structAtD_of_tf_m17w3 {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    (hD : D.WellFormed) {lt : Bool} :
    ∀ (P : PathElems) {v : Value} {Α : BC.LftSet} {τ u : BC.Ty}, v.StructAlong P →
      v.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ Α v.toBC τ →
      BC.Ty.StructAt τ (PathElems.toBCS P) u →
      ¬ BC.SubtypeTF.DeadRightAlong D Δ Γ Α v.toBC τ (PathElems.toBCS P) →
      Value.StructAtD D lt v τ P u
  | [], _, _, _, _, _, _, _, hst, _ => by
      cases hst
      exact .nil
  | e :: P, v, Α, τ, u, hs, hwf, h, hst, hnd => by
      have hsh := (h.toSubtype.toCompat hD hwf).toShape
      cases v with
      | box w =>
          cases e with
          | deref =>
              simp only [PathElems.toBCS] at hst hnd
              simp only [Value.toBC] at hwf h hsh hnd
              cases hst with
              | @box τ₀ _ _ hst' =>
                  have hwf' := BC.Ty.WellFormed.box_iff.mp hwf
                  have hc : BC.SubtypeTF D Δ Γ Α w.toBC τ₀ := by
                    cases h with
                    | refl he =>
                        cases he
                        exact .refl rfl
                    | box h0 h1 hc =>
                        cases h0
                        cases h1
                        exact hc
                    | _ => simp_all
                  refine .box (Value.structAtD_of_tf_m17w3 hD P hs hwf' hc hst' fun hdr => hnd ?_)
                  obtain ⟨Q₁, Q₂, a, b, p, c, p', c', hQ, h1, h2, h3⟩ := hdr
                  exact ⟨.deref :: Q₁, Q₂, a, b, p, c, p', c', by simp [hQ], .box h1, .box h2,
                    by simpa only [BC.Ty.alphaS] using h3⟩
              | mutBorrow _ => simp [BC.Ty.shape] at hsh
          | _ => exact hs.elim
      | mutBorrow ℓ α₀ α τp0 τp w =>
          cases e with
          | deref =>
              simp only [PathElems.toBCS] at hst hnd
              simp only [Value.toBC] at hwf h hsh hnd
              cases hst with
              | box _ => simp [BC.Ty.shape] at hsh
              | @mutBorrow β τ'_p τ'_c _ _ hst' =>
                  obtain ⟨-, -, hwf', -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwf
                  have hc : BC.SubtypeTF D Δ Γ (BC.LftSet.filterLe Γ α Α) w.toBC τ'_c := by
                    cases h with
                    | refl he =>
                        cases he
                        exact .refl rfl
                    | mutBorrow h0 h1 hge hp hc hwfp =>
                        simp only [BC.Ty.mutBorrow.injEq, BC.LftVar.monadLift_eq_ofOpt,
                          BC.LftVar.ofOpt_inj] at h0 h1
                        obtain ⟨rfl, rfl, rfl⟩ := h0
                        obtain ⟨-, rfl, rfl⟩ := h1
                        exact hc
                    | @mutBorrowDeadRight _ _ _ _ b q c h1 hd _ _ _ =>
                        simp only [BC.Ty.mutBorrow.injEq] at h1
                        obtain ⟨rfl, rfl, rfl⟩ := h1
                        by_cases hcg : BC.LftGe Γ α b ∧ BC.SubtypeTF D Δ Γ ∅ τ'_p τp ∧
                            BC.SubtypeTF D Δ Γ (BC.LftSet.filterLe Γ α Α) w.toBC τ'_c ∧
                            τ'_p.WellFormed D Δ
                        · exact hcg.2.2.1
                        · exact absurd ⟨[], PathElems.toBCS P, α, b, τp, w.toBC, τ'_p, τ'_c, rfl,
                            .nil, .nil, by simpa only [BC.Ty.alphaS] using ⟨hd, hcg⟩⟩ hnd
                    | _ => simp_all
                  refine .mutBorrow (Value.structAtD_of_tf_m17w3 hD P hs hwf' hc hst'
                    fun hdr => hnd ?_)
                  obtain ⟨Q₁, Q₂, a, b, p, c, p', c', hQ, h1, h2, h3⟩ := hdr
                  exact ⟨.deref :: Q₁, Q₂, a, b, p, c, p', c', by simp [hQ], .mutBorrow h1,
                    .mutBorrow h2, by simpa only [BC.Ty.alphaS, BC.LftVar.monadLift_eq_ofOpt,
                      BC.LftVar.toFree?_ofOpt] using h3⟩
          | _ => exact hs.elim
      | tuple ws =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hs'⟩ := hs
              obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hw
              simp only [PathElems.toBCS] at hst hnd
              simp only [Value.toBC] at hwf h hsh hnd
              have hgetm : (ws.map Value.toBC)[i]? = some ws[i].toBC := by simp [hi]
              cases hst with
              | @tuple τs' _ τ₀ _ _ hget' hst' =>
                  have hwf' : ws[i].toBC.WellFormed D Δ :=
                    BC.Ty.WellFormed.tuple_iff.mp hwf _ (List.mem_of_getElem? hgetm)
                  have hc : BC.SubtypeTF D Δ Γ Α ws[i].toBC τ₀ := by
                    cases h with
                    | refl he =>
                        cases he
                        rw [hgetm] at hget'
                        cases hget'
                        exact .refl rfl
                    | tuple h0 h1 hlen hall =>
                        cases h0
                        cases h1
                        have hi' : i < (ws.map Value.toBC).length := by simpa using hi
                        have h' := hall i hi'
                        obtain ⟨_, e₁⟩ := List.getElem?_eq_some_iff.mp hget'
                        simp only [List.getElem_map, e₁] at h'
                        exact h'
                    | _ => simp_all
                  refine .tuple hw hget' (Value.structAtD_of_tf_m17w3 hD P hs' hwf' hc hst'
                    fun hdr => hnd ?_)
                  obtain ⟨Q₁, Q₂, a, b, p, c, p', c', hQ, h1, h2, h3⟩ := hdr
                  exact ⟨.field i :: Q₁, Q₂, a, b, p, c, p', c', by simp [hQ], .tuple hgetm h1,
                    .tuple hget' h2, by simpa only [BC.Ty.alphaS, hgetm] using h3⟩
              | cons _ _ => simp [BC.Ty.shape] at hsh
          | _ => exact hs.elim
      | adt T n c hd τs vs ηs ζ φ =>
          cases c with
          | false => cases e with | _ => exact hs.elim
          | true =>
              cases e with
              | field k =>
                  obtain ⟨w, hw, hs'⟩ := hs
                  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hw
                  simp only [PathElems.toBCS] at hst hnd
                  simp only [Value.toBC] at hwf h hsh hnd
                  have hgetm : (vs.map Value.toBC)[k]? = some vs[k].toBC := by simp [hk]
                  cases hst with
                  | tuple _ _ => simp [BC.Ty.shape] at hsh
                  | @cons T' n' τs' υs _ υ _ _ hget' hst' =>
                      have hwf' : vs[k].toBC.WellFormed D Δ :=
                        (BC.Ty.WellFormed.cons_iff.mp hwf).2.2 _ (List.mem_of_getElem? hgetm)
                      obtain ⟨rfl, rfl, hc⟩ : T' = T ∧ n' = n ∧
                          BC.SubtypeTF D Δ Γ Α vs[k].toBC υ := by
                        cases h with
                        | refl he =>
                            simp only [BC.Ty.cons.injEq] at he
                            obtain ⟨rfl, rfl, -, rfl⟩ := he
                            rw [hgetm] at hget'
                            cases hget'
                            exact ⟨rfl, rfl, .refl rfl⟩
                        | cons h0 h1 _ _ hlen hall _ =>
                            simp only [BC.Ty.cons.injEq] at h0 h1
                            obtain ⟨rfl, rfl, -, rfl⟩ := h0
                            obtain ⟨rfl, rfl, -, rfl⟩ := h1
                            refine ⟨rfl, rfl, ?_⟩
                            have hk' : k < (vs.map Value.toBC).length := by simpa using hk
                            have h' := hall k hk'
                            obtain ⟨_, e₁⟩ := List.getElem?_eq_some_iff.mp hget'
                            simp only [List.getElem_map, e₁] at h'
                            exact h'
                        | _ => simp_all
                      refine .cons hw hget' (Value.structAtD_of_tf_m17w3 hD P hs' hwf' hc hst'
                        fun hdr => hnd ?_)
                      obtain ⟨Q₁, Q₂, a, b, p, c, p', c', hQ, h1, h2, h3⟩ := hdr
                      exact ⟨.field k :: Q₁, Q₂, a, b, p, c, p', c', by simp [hQ], .cons hgetm h1,
                        .cons hget' h2, by simpa only [BC.Ty.alphaS, hgetm] using h3⟩
              | _ => exact hs.elim
      | _ => cases e with | _ => exact hs.elim

/-- A node at a structural path is no larger than the root. -/
theorem Ty.StructAt.sizeOf_le_m163B {τ u : BC.Ty} {Q : BC.PathElems}
    (h : BC.Ty.StructAt τ Q u) : sizeOf u ≤ sizeOf τ := by
  induction h with
  | nil => exact Nat.le_refl _
  | box _ ih =>
      simp only [BC.Ty.box.sizeOf_spec]
      omega
  | @tuple τs i τ₀ u P hget _ ih =>
      have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hget)
      simp only [BC.Ty.tuple.sizeOf_spec]
      omega
  | @cons T n τs υs k υ u P hget _ ih =>
      have := List.sizeOf_lt_of_mem (List.mem_of_getElem? hget)
      simp only [BC.Ty.cons.sizeOf_spec]
      omega
  | mutBorrow _ ih =>
      simp only [BC.Ty.mutBorrow.sizeOf_spec]
      omega

/-- Proof-only (round m163B): **a type-level right layer over the target** — the target `τ` is a
    mutable loan, a shared loan, a reserved loan or a reserved borrow, and `σ` is below it by the
    matching right rule (Subtype-MutableLoan-Right, -SharedLoan-Right, -ReservedLoan-Right,
    -ReservedBorrow-Right) from `σ` below the layer's inner type: a congruence on the target with
    the source unchanged. -/
def RightLayerStep_m163B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (Α : BC.LftSet)
    (σ τ : BC.Ty) : Prop :=
  (∃ (β : Option Lifetime) (τ' : BC.Ty), τ = .mutLoan β τ' ∧ BC.SubtypeTF D Δ Γ Α σ τ') ∨
  (∃ (β : Option Lifetime) (τ' : BC.Ty), τ = .shrLoan β τ' ∧
    BC.SubtypeTF D Δ Γ (insert β Α) σ τ') ∨
  (∃ (α β : Option Lifetime) (τ_p τ_c τ_f : BC.Ty), τ = .resLoan α τ_p τ_c β τ_f ∧
    BC.LftDead Γ α ∧ BC.Compat D τ_p τ_c ∧ BC.Compat D τ_c τ_f ∧ τ_p.WellFormed D Δ ∧
    τ_c.WellFormed D Δ ∧ BC.SubtypeTF D Δ Γ Α σ (.mutLoan β τ_f)) ∨
  (∃ (α β : Option Lifetime) (τ_p τ_f : BC.Ty), τ = .resBorrow α τ_p β τ_f ∧
    τ_f.WellFormed D Δ ∧ BC.SubtypeTF D Δ Γ Α σ (.mutBorrow β τ_f τ_p))

/-- Proof-only (round m163B): **the escapes of `structPathR_inv_m163B`**, the escapes of
    `StructPathEscC_m15w3` that remain once the type-level right layers of the target are peeled:
    at a level (the source node `σ₁` at `P₁`, typed `σ₁ ≤ τ₁` there, `τ₁` the declared field type
    of an enclosing Subtype-Cons-Adt or the inner type of a peeled right layer), the target leaves
    the structural heads at a node `τ₂` that is no ADT type and is not related to the source node
    `σ₂` by a right layer (`RightLayerStep_m163B`: a forgettability rule — RightForget, Bot —, a
    conditional, …); or, at a nested level, a crossed mutable borrow is related only by
    Dead-Right. -/
def StructPathEscR_m163B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (σ τ : BC.Ty)
    (P : BC.PathElems) : Prop :=
  ∃ (P₁ P₂ : BC.PathElems) (σ₁ τ₁ : BC.Ty) (Α₁ : BC.LftSet), P = P₁ ++ P₂ ∧
    BC.Ty.StructAt σ P₁ σ₁ ∧ BC.SubtypeTF D Δ Γ Α₁ σ₁ τ₁ ∧
    ((∃ (Q₁ : BC.PathElems) (e : BC.PathElem) (Q₂ : BC.PathElems) (σ₂ τ₂ : BC.Ty),
        P₂ = Q₁ ++ e :: Q₂ ∧ BC.Ty.StructAt σ₁ Q₁ σ₂ ∧ BC.Ty.StructAt τ₁ Q₁ τ₂ ∧
        ¬ τ₂.StructHead ∧ (¬ ∃ T αs τs, τ₂ = .adt T αs τs) ∧
        ¬ RightLayerStep_m163B D Δ Γ (BC.Ty.alphaS Γ Α₁ σ₁ Q₁) σ₂ τ₂) ∨
      ((P₁ ≠ [] ∨ sizeOf τ₁ < sizeOf τ) ∧ BC.SubtypeTF.DeadRightAlong D Δ Γ Α₁ σ₁ τ₁ P₂))

/-- An escape below a structural prefix of the source is one of the source. -/
theorem StructPathEscR_m163B.lift {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {σ σ₁ τ τ' : BC.Ty} {Q₁ R : BC.PathElems} (hσ₁ : BC.Ty.StructAt σ Q₁ σ₁)
    (hsz : sizeOf τ' < sizeOf τ) (h : StructPathEscR_m163B D Δ Γ σ₁ τ' R) :
    StructPathEscR_m163B D Δ Γ σ τ (Q₁ ++ R) := by
  obtain ⟨P₁, P₂, σ₃, τ₃, Α₃, hP, hs3, ht3, hcase⟩ := h
  refine ⟨Q₁ ++ P₁, P₂, σ₃, τ₃, Α₃, by simp [hP], Ty.StructAt.append_m15w3 hσ₁ hs3, ht3, ?_⟩
  rcases hcase with ha | ⟨hne, hdr⟩
  · exact .inl ha
  · refine .inr ⟨?_, hdr⟩
    rcases hne with hne | hlt
    · exact .inl fun h0 => hne (List.append_eq_nil_iff.mp h0).2
    · exact .inr (lt_trans hlt hsz)

/-- An escape below a nonempty structural prefix of the source is one of the source. -/
theorem StructPathEscR_m163B.lift_ne {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {σ σ₁ τ τ' : BC.Ty} {Q₁ R : BC.PathElems} (hσ₁ : BC.Ty.StructAt σ Q₁ σ₁) (hQ : Q₁ ≠ [])
    (h : StructPathEscR_m163B D Δ Γ σ₁ τ' R) :
    StructPathEscR_m163B D Δ Γ σ τ (Q₁ ++ R) := by
  obtain ⟨P₁, P₂, σ₃, τ₃, Α₃, hP, hs3, ht3, hcase⟩ := h
  refine ⟨Q₁ ++ P₁, P₂, σ₃, τ₃, Α₃, by simp [hP], Ty.StructAt.append_m15w3 hσ₁ hs3, ht3, ?_⟩
  rcases hcase with ha | ⟨-, hdr⟩
  · exact .inl ha
  · exact .inr ⟨.inl fun h0 => hQ (List.append_eq_nil_iff.mp h0).1, hdr⟩

/-- **Inversion along a structural path through Subtype-Cons-Adt and the type-level right layers
    of the target** (round m163B; extends `structPathC_inv_m15w3`): where the target leaves the
    structural heads at a mutable loan, a shared loan, a reserved loan or a reserved borrow related
    to the source node by the matching right rule (`RightLayerStep_m163B`), the rule is a
    congruence on the target with the source unchanged, and the inversion continues below the
    layer. Outcomes: the node's typing with the rebuild; a Dead-Right crossing at the outer level;
    or an escape of `StructPathEscR_m163B`. -/
theorem structPathR_inv_m163B {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} :
    ∀ (n m : Nat) {σ : BC.Ty} {P : BC.PathElems} {u : BC.Ty} {Α : BC.LftSet} {τ : BC.Ty},
      P.length < n → sizeOf τ < m → BC.Ty.StructAt σ P u → σ.WellFormed D Δ →
      BC.SubtypeTF D Δ Γ Α σ τ →
      (∃ Α' τu, BC.SubtypeTF D Δ Γ Α' u τu ∧ ∀ w σ', BC.Ty.ReplaceAt σ P u w σ' →
          BC.SubtypeTF D Δ Γ Α' w τu → BC.SubtypeTF D Δ Γ Α σ' τ) ∨
        BC.SubtypeTF.DeadRightAlong D Δ Γ Α σ τ P ∨ StructPathEscR_m163B D Δ Γ σ τ P
  | 0, _, _, _, _, _, _, hn, _, _, _, _ => absurd hn (Nat.not_lt_zero _)
  | _ + 1, 0, _, _, _, _, _, _, hm, _, _, _ => absurd hm (Nat.not_lt_zero _)
  | n + 1, m + 1, σ, P, u, Α, τ, hn, hm, hst, hwf, h => by
      rcases BC.SubtypeTF.structPath_inv hst hwf h with
        ⟨τu, -, hsub, hrep⟩ | ⟨Q₁, e, Q₂, τ₂, hQ, hstτ, hnh⟩ | hdr
      · exact .inl ⟨_, τu, hsub, hrep⟩
      · subst hQ
        obtain ⟨σ₁, hσ₁, hrest⟩ := BC.Ty.StructAt.split_drr hst
        rcases BC.SubtypeTF.structPath_inv hσ₁ hwf h with
          ⟨τu₁, hst₁, hsub₁, hrep₁⟩ | ⟨Q₁', e', Q₂', τ₃, hQ', hstτ', hnh'⟩ | hdr₁
        · cases hst₁.det hstτ
          have hwf₁ := hσ₁.wellFormed hwf
          have hsz : sizeOf τ₂ ≤ sizeOf τ := Ty.StructAt.sizeOf_le_m163B hstτ
          by_cases hadt : ∃ T αs τs, τ₂ = .adt T αs τs
          · obtain ⟨T, αv, τsT, rfl⟩ := hadt
            cases hrest with
            | @cons T' n' τs' υs k υ _ P' hget hrest' =>
                cases hsub₁ with
                | consAdt hlv h0 h1 hT hlα hlenτ hcomp hwfτ hn' hex hft hlenυ hall =>
                    simp only [BC.Ty.cons.injEq] at h0
                    obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
                    simp only [BC.Ty.adt.injEq] at h1
                    obtain ⟨rfl, rfl, rfl⟩ := h1
                    have hk : k < υs.length := (List.getElem?_eq_some_iff.mp hget).1
                    have hυ : υs[k] = υ := (List.getElem?_eq_some_iff.mp hget).2
                    have hwfυ : υ.WellFormed D Δ :=
                      (BC.Ty.WellFormed.cons_iff.mp hwf₁).2.2 υ (List.mem_of_getElem? hget)
                    have hsubk := hall k hk
                    rw [hυ] at hsubk
                    have hn₂ : Q₂.length < n := by
                      simp only [List.length_append, List.length_cons] at hn
                      omega
                    have hσk : BC.Ty.StructAt σ (Q₁ ++ [.field k]) υ :=
                      Ty.StructAt.append_m15w3 hσ₁ (.cons hget .nil)
                    have hPe : Q₁ ++ BC.PathElem.field k :: Q₂ = (Q₁ ++ [.field k]) ++ Q₂ := by
                      simp
                    rcases structPathR_inv_m163B n _ hn₂ (Nat.lt_succ_self _) hrest' hwfυ hsubk with
                      ⟨Α', τu', hsub', hrep'⟩ | hdr' | hesc
                    · refine .inl ⟨Α', τu', hsub', fun w σ' hr hw => ?_⟩
                      obtain ⟨m', hr1, hr2⟩ := BC.Ty.ReplaceAt.split_drr hσ₁ hr
                      cases hr1 with
                      | @cons _ _ _ _ _ υ₀ υ' _ _ _ hg hr1' =>
                          rw [hget] at hg
                          cases hg
                          have hυ' := hrep' w υ' hr1' hw
                          refine hrep₁ _ σ' hr2 (.consAdt hlv rfl rfl hT hlα hlenτ hcomp hwfτ hn'
                            hex hft (by simpa using hlenυ) fun j hj => ?_)
                          have hj' : j < υs.length := by simpa using hj
                          by_cases hjk : j = k
                          · subst hjk
                            simpa using hυ'
                          · simp only [List.getElem_set_ne (Ne.symm hjk)]
                            exact hall j hj'
                    · exact .inr (.inr ⟨Q₁ ++ [.field k], Q₂, υ, _, _, hPe, hσk, hsubk,
                        .inr ⟨.inl (by simp), hdr'⟩⟩)
                    · rw [hPe]
                      exact .inr (.inr (StructPathEscR_m163B.lift_ne hσk (by simp) hesc))
                | _ => simp_all
            | box _ => cases hsub₁ with | _ => simp_all
            | tuple _ _ => cases hsub₁ with | _ => simp_all
            | mutBorrow _ => cases hsub₁ with | _ => simp_all
          · by_cases hR : RightLayerStep_m163B D Δ Γ (BC.Ty.alphaS Γ Α σ Q₁) σ₁ τ₂
            · have hlen : (e :: Q₂).length < n + 1 := by
                simp only [List.length_append, List.length_cons] at hn ⊢
                omega
              rcases hR with ⟨β, τ', rfl, hm'⟩ | ⟨β, τ', rfl, hm'⟩ |
                  ⟨α, β, τ_p, τ_c, τ_f, rfl, hd, hc1, hc2, hw1, hw2, hm'⟩ |
                  ⟨α, β, τ_p, τ_f, rfl, hw, hm'⟩
              · have hlt : sizeOf τ' < sizeOf τ := lt_of_lt_of_le (ABS.sz_mutLoan _ _) hsz
                rcases structPathR_inv_m163B (n + 1) m hlen (by omega) hrest hwf₁ hm' with
                  ⟨Α', τu, hsub', hrep'⟩ | hdr' | hesc
                · refine .inl ⟨Α', τu, hsub', fun w σ' hr hw => ?_⟩
                  obtain ⟨m', hr1, hr2⟩ := BC.Ty.ReplaceAt.split_drr hσ₁ hr
                  exact hrep₁ _ σ' hr2 (.mutLoanRight rfl rfl (hrep' w m' hr1 hw))
                · exact .inr (.inr ⟨Q₁, e :: Q₂, σ₁, τ', _, rfl, hσ₁, hm', .inr ⟨.inr hlt, hdr'⟩⟩)
                · exact .inr (.inr (hesc.lift hσ₁ hlt))
              · have hlt : sizeOf τ' < sizeOf τ := lt_of_lt_of_le (ABS.sz_shrLoan _ _) hsz
                rcases structPathR_inv_m163B (n + 1) m hlen (by omega) hrest hwf₁ hm' with
                  ⟨Α', τu, hsub', hrep'⟩ | hdr' | hesc
                · refine .inl ⟨Α', τu, hsub', fun w σ' hr hw => ?_⟩
                  obtain ⟨m', hr1, hr2⟩ := BC.Ty.ReplaceAt.split_drr hσ₁ hr
                  exact hrep₁ _ σ' hr2 (.shrLoanRight rfl rfl (hrep' w m' hr1 hw))
                · exact .inr (.inr ⟨Q₁, e :: Q₂, σ₁, τ', _, rfl, hσ₁, hm', .inr ⟨.inr hlt, hdr'⟩⟩)
                · exact .inr (.inr (hesc.lift hσ₁ hlt))
              · have hlt : sizeOf (BC.Ty.mutLoan β τ_f) < sizeOf τ :=
                  lt_of_lt_of_le (ABS.sz_resLoan_mutLoan _ _ _ _ _) hsz
                rcases structPathR_inv_m163B (n + 1) m hlen (by omega) hrest hwf₁ hm' with
                  ⟨Α', τu, hsub', hrep'⟩ | hdr' | hesc
                · refine .inl ⟨Α', τu, hsub', fun w σ' hr hw => ?_⟩
                  obtain ⟨m', hr1, hr2⟩ := BC.Ty.ReplaceAt.split_drr hσ₁ hr
                  exact hrep₁ _ σ' hr2 (.resLoanRight rfl hd hc1 hc2 (hrep' w m' hr1 hw) hw1 hw2)
                · exact .inr (.inr ⟨Q₁, e :: Q₂, σ₁, _, _, rfl, hσ₁, hm', .inr ⟨.inr hlt, hdr'⟩⟩)
                · exact .inr (.inr (hesc.lift hσ₁ hlt))
              · have hlt : sizeOf (BC.Ty.mutBorrow β τ_f τ_p) < sizeOf τ :=
                  lt_of_lt_of_le (ABS.sz_resBorrow _ _ _ _) hsz
                rcases structPathR_inv_m163B (n + 1) m hlen (by omega) hrest hwf₁ hm' with
                  ⟨Α', τu, hsub', hrep'⟩ | hdr' | hesc
                · refine .inl ⟨Α', τu, hsub', fun w σ' hr hw' => ?_⟩
                  obtain ⟨m', hr1, hr2⟩ := BC.Ty.ReplaceAt.split_drr hσ₁ hr
                  exact hrep₁ _ σ' hr2 (.resBorrowRight rfl (hrep' w m' hr1 hw') hw)
                · exact .inr (.inr ⟨Q₁, e :: Q₂, σ₁, _, _, rfl, hσ₁, hm', .inr ⟨.inr hlt, hdr'⟩⟩)
                · exact .inr (.inr (hesc.lift hσ₁ hlt))
            · exact .inr (.inr ⟨[], Q₁ ++ e :: Q₂, σ, τ, Α, rfl, .nil, h,
                .inl ⟨Q₁, e, Q₂, σ₁, τ₂, rfl, hσ₁, hstτ, hnh, hadt, hR⟩⟩)
        · rw [hQ'] at hstτ
          exact absurd (hstτ.prefix_structHead hstτ') hnh'
        · obtain ⟨R₁, R₂, a, b, p, c, p', c', hR, h₁, h₂, h₃⟩ := hdr₁
          exact .inr (.inl ⟨R₁, R₂ ++ e :: Q₂, a, b, p, c, p', c', by simp [hR], h₁, h₂, h₃⟩)
      · exact .inr (.inl hdr)

/-- **The field re-check of a rewritten live reservation, through the right layers** (round
    m163B; `Value.WellFormed.resRecheck_m14w3` with `structPathR_inv_m163B` in place of
    `structPathC_inv_m15w3`): the type-level right layers of the field type above the node
    (Subtype-MutableLoan/SharedLoan/ReservedLoan/ReservedBorrow-Right) are congruences on the
    target and no longer escape; the escapes left are `StructPathEscR_m163B`'s. -/
theorem Value.WellFormed.resRecheckR_m163B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {ad : Bool} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} {k : Nat} (hD : D.WellFormed)
    (hwfK : (Value.adt T n false (some (αs, θ₀)) τs vs ηs ζ φ).WellFormed D Δ Γ Α ad)
    (hk : k < vs.length) {P : PathElems} (hS : vs[k].StructAlong P) {ℓ : LoanId}
    {α₀ β₀ : Lifetime} {α β : Option Lifetime} {τ_p τ_f : BC.Ty} {v_c : Value} {vis : Bool}
    {τs_l : List BC.Ty} (hrN : Read vs[k] P (.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l))
    {u : Value}
    (H : ∀ Α' Y, BC.SubtypeTF D Δ.toBC (Γ.killOpt ζ) Α' (.mutLoan β (latestFuture τ_f τs_l)) Y →
      BC.SubtypeTF D Δ.toBC (Γ.killOpt ζ) Α' u.toBC Y)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length) :
    (∀ f', Write vs[k] P u f' → BC.Subtype D Δ.toBC (Γ.killOpt ζ) Α f'.toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∨
    StructPathEscR_m163B D Δ.toBC (Γ.killOpt ζ) vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P) ∨
    BC.SubtypeTF.DeadRightAlong D Δ.toBC (Γ.killOpt ζ) Α vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] (PathElems.toBCS P) ∨
    ResLoanNodeEsc_m14w3 D Δ.toBC (Γ.killOpt ζ)
      (.resLoan α τ_p v_c.toBC β (latestFuture τ_f τs_l)) := by
  obtain ⟨hwff, hfield⟩ := hwfK.foldedField hk
  have hty : BC.Subtype D Δ.toBC (Γ.killOpt ζ) Α vs[k].toBC
      (T_d.fieldTypesExists n αs τs (ηs.map some))[k] := (hfield T_d hT hk').2
  have hfwf : vs[k].toBC.WellFormed D Δ.toBC := (hwff.weak hD).toBCWF
  have hst := Read.structAt_toBC hrN hS
  rcases structPathR_inv_m163B _ _ (Nat.lt_succ_self _) (Nat.lt_succ_self _) hst hfwf
      (hty.toTransFree hD hfwf) with
    ⟨Αu, τu, hsub, hrepc⟩ | hdr | hesc
  · have hN : (Value.resLoan true ℓ α₀ α τ_p v_c vis β₀ β τ_f τs_l).toBC =
        .resLoan α τ_p v_c.toBC β (latestFuture τ_f τs_l) := by simp [Value.toBC]
    rw [hN] at hsub
    rcases resLoan_rightChain_m14w3 H _ (Nat.lt_succ_self _) hsub with hu | he
    · exact .inl fun f' hwP =>
        (hrepc _ _ (Write.toBC_replaceAt_struct P hS hrN hwP) hu).toSubtype
    · exact .inr (.inr (.inr he))
  · exact .inr (.inr (.inl hdr))
  · exact .inr (.inl hesc)

end BorrowCheck.LLBCA

end
