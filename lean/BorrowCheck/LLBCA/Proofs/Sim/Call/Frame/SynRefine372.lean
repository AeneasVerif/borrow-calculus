module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.SynKit372
public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Refinement
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.OuterFormsTouch

@[expose] public section

/-! # The per-depth syntactic clauses across a checked refinement (round m372B)

Proof-only (`reports/bc3-wB-m372.md`, goal 3). Each checked refinement step rewrites one binding
keeping the hidden lifetimes (`CheckBinding.hidden_eq`) and the anchor pairs
(`DirectRefine.anchors_iff`): a subtyping of a current-frame binding (below every offset from depth
`1` on), a shared-borrow retyping at a leaf (no folded spine, mutable borrow or subject; rounds
m354A / m367B's `leaf`), or a spine-fixed cyclic rewrite (`Env.OuterMbSyn_m353I.spineFixed_m367B`,
here from an offset on and at any gate). So a checked refinement, hence a match preparation, carries
the per-depth clauses (`Refine.synStep_m372B`).
-/

namespace BorrowCheck.LLBCA

/-- **`outer_mb_syn` from an offset on along a spine-fixed rewrite of one binding.** -/
theorem Env.MbSynN_m372B.spineFixed_m372B {n : Nat} {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : Binder} {v v' : Value} (h : Env.MbSynN_m372B n g E Ω)
    (hget : Ω.bindings[i]? = some (b, v)) (hsf : Value.SpineFixed v v') :
    Env.MbSynN_m372B n g E (Ω.update i v') := by
  have hbind := Env.bindings_update Ω i v' hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro j x r P ℓ α₀ α τ_p_0 τ_p w hle hb hr hg
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    by_cases hs : v'.FoldedSpineAlong P
    · obtain ⟨-, hback, -⟩ := hsf.path_m21 hs
      obtain ⟨y, hry, hyy⟩ := hback _ hr
      obtain ⟨w₀, rfl⟩ := hyy.mb_back_m367B rfl
      rcases h j x v P ℓ α₀ α τ_p_0 τ_p w₀ hle hget hry hg with hns | harl | hfc
      · exact absurd (hsf.path_m21 hs).1 hns
      · exact .inr (.inl (harl.spineFixed_m21 hsf hs))
      · exact .inr (.inr (hfc.spineFixed_m21 hsf hs))
    · exact .inl hs
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x r P ℓ α₀ α τ_p_0 τ_p w hle hb hr hg

/-- **`outer_nf_syn` from an offset on along a spine-fixed rewrite of one binding.** -/
theorem Env.NfSynN_m372B.spineFixed_m372B {n : Nat} {g : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : Binder} {v v' : Value} (h : Env.NfSynN_m372B n g E Ω)
    (hget : Ω.bindings[i]? = some (b, v)) (hsf : Value.SpineFixed v v') :
    Env.NfSynN_m372B n g E (Ω.update i v') := by
  have hbind := Env.bindings_update Ω i v' hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro j x r P a hle hb hlP hg
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    by_cases hs : v'.FoldedSpineAlong P
    · obtain ⟨y', hry', hy'⟩ := Value.LandSubjectAt.split_tuD hlP
      obtain ⟨-, hback, -⟩ := hsf.path_m21 hs
      obtain ⟨y, hry, hyy⟩ := hback y' hry'
      have hl₀ := Value.LandSubjectAt.of_read_tuD hry (hyy.subject_back_m21 hy')
      rcases h j x v P a hle hget hl₀ hg with hns | harl | hfc
      · exact absurd (hsf.path_m21 hs).1 hns
      · exact .inr (.inl (harl.spineFixed_m21 hsf hs))
      · exact .inr (.inr (hfc.spineFixed_m21 hsf hs))
    · exact .inl hs
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x r P a hle hb hlP hg

/-- **The per-depth step across a rewrite of one binding** carrying both clauses from every offset
    at or above the current frame's length on, keeping the hidden lifetimes and anchor pairs. -/
theorem Env.SynStep_m372B.of_update_m372B {Ω : Env} {i : Nat} {v' : Value}
    (hMb : ∀ n g E, Ω.curFrame.bindings.length ≤ n → Env.MbSynN_m372B n g E Ω →
      Env.MbSynN_m372B n g E (Ω.update i v'))
    (hNf : ∀ n g E, Ω.curFrame.bindings.length ≤ n → Env.NfSynN_m372B n g E Ω →
      Env.NfSynN_m372B n g E (Ω.update i v'))
    (hH : ∀ x ∈ Ω.hidden, x ∈ (Ω.update i v').hidden)
    (hA : ∀ p ∈ Ω.anchors, p ∈ (Ω.update i v').anchors) :
    Env.SynStep_m372B Ω (Ω.update i v') :=
  ⟨fun _ k hK => Env.MbSynK_m372B.of_N_m372B
      (hMb _ _ _ (Env.curLen_le_outOffset_m372B k Ω) hK)
      (Env.outOffset_update_m372B _ Ω i v') hH hA,
    fun _ k hK => Env.NfSynK_m372B.of_N_m372B
      (hNf _ _ _ (Env.curLen_le_outOffset_m372B k Ω) hK)
      (Env.outOffset_update_m372B _ Ω i v') hH hA⟩

/-- **The per-depth step across a checked refinement step.** -/
theorem DirectRefine.synStep_m372B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : DirectRefine D Δ Γ Ω Ω') (hD : D.WellFormed) : Env.SynStep_m372B Ω Ω' := by
  have hAi := h.anchors_iff hD
  have hA : ∀ p ∈ Ω.anchors, p ∈ Ω'.anchors := fun p hp => (hAi p).mpr hp
  have hxS : ∀ (ℓ : LoanId) (α₀ : Lifetime) (τ₀ : BC.Ty) (α : Option Lifetime) (τ : BC.Ty) e Y,
      ¬ (Value.shrBorrow ℓ α₀ τ₀ α τ).FoldedSpineAlong (e :: Y) := fun _ _ _ _ _ e Y hY => by
    cases e with
    | var | deref | loan | cycle | bot | field | ifThenElse =>
        simp [Value.FoldedSpineAlong] at hY
  have hxL : ∀ (ℓ : LoanId) (α₀ : Lifetime) (τ₀ : BC.Ty) (α : Option Lifetime) (τ : BC.Ty) a,
      ¬ (Value.shrBorrow ℓ α₀ τ₀ α τ).LandSubjectAt [] a := fun _ _ _ _ _ =>
    Value.not_landSubjectAt_nil_m354A (fun _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ he => by cases he) (fun _ _ _ _ _ _ _ _ _ _ _ he => by cases he)
      (fun _ _ _ _ _ _ _ _ he => by cases he)
  cases h with
  | physical hlook _ _ _ hcheck hw hcur _ =>
      rw [hw.root_eq hlook] at hA ⊢
      have hhid := CheckBinding.hidden_eq hcheck hlook
      exact Env.SynStep_m372B.of_update_m372B
        (fun _ _ _ hn hM => hM.update_lt_m372B' (Nat.lt_of_lt_of_le hcur hn))
        (fun _ _ _ hn hN => hN.update_lt_m372B' (Nat.lt_of_lt_of_le hcur hn))
        (fun x hx => by rw [hhid]; exact hx) hA
  | initial hlook hread _ _ hwrite hcheck hw =>
      rw [hw.root_eq hlook] at hA ⊢
      have hhid := CheckBinding.hidden_eq hcheck hlook
      obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hlook
      simp only at hr₀
      subst hr₀
      exact Env.SynStep_m372B.of_update_m372B
        (fun _ _ _ _ hM => hM.leaf_m372B hget hread hwrite (hxS _ _ _ _ _)
          (fun _ _ _ _ _ _ he => by cases he))
        (fun _ _ _ _ hN => hN.leaf_m372B hget hread hwrite (hxS _ _ _ _ _) (hxL _ _ _ _ _))
        (fun x hx => by rw [hhid]; exact hx) hA
  | current hlook hspine _ _ _ hwrite hcheck hw =>
      rw [hw.root_eq hlook] at hA ⊢
      have hhid := CheckBinding.hidden_eq hcheck hlook
      obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hlook
      simp only at hr₀
      subst hr₀
      exact Env.SynStep_m372B.of_update_m372B
        (fun _ _ _ _ hM => hM.leaf_m372B hget hspine.read_target hwrite (hxS _ _ _ _ _)
          (fun _ _ _ _ _ _ he => by cases he))
        (fun _ _ _ _ hN => hN.leaf_m372B hget hspine.read_target hwrite (hxS _ _ _ _ _)
          (hxL _ _ _ _ _))
        (fun x hx => by rw [hhid]; exact hx) hA
  | cyclic hlook _ hcheck _ _ _ hw hsf =>
      rw [hw.root_eq hlook] at hA ⊢
      have hhid := CheckBinding.hidden_eq hcheck hlook
      obtain ⟨⟨b, r₀⟩, hget, hr₀⟩ := Option.map_eq_some_iff.mp hlook
      simp only at hr₀
      subst hr₀
      exact Env.SynStep_m372B.of_update_m372B
        (fun _ _ _ _ hM => hM.spineFixed_m372B hget hsf)
        (fun _ _ _ _ hN => hN.spineFixed_m372B hget hsf)
        (fun x hx => by rw [hhid]; exact hx) hA

/-- **The per-depth step across a checked refinement.** -/
theorem Refine.synStep_m372B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}
    (h : Refine D Δ Γ Ω Ω') (hD : D.WellFormed) : Env.SynStep_m372B Ω Ω' := by
  induction h with
  | refl he =>
      subst he
      exact Env.SynStep_m372B.refl _
  | step hd _ ih => exact (hd.synStep_m372B hD).trans ih

end BorrowCheck.LLBCA

end
