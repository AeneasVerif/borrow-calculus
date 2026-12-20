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
  intro j x r P ℓ α₀ α τ_p_0 τ_p w hle hb hr
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    by_cases hs : v'.FoldedSpineAlong P
    · obtain ⟨-, hback, -⟩ := hsf.path_m21 hs
      obtain ⟨y, hry, hyy⟩ := hback _ hr
      obtain ⟨w₀, rfl⟩ := hyy.mb_back_m367B rfl
      have h' := h j x v P ℓ α₀ α τ_p_0 τ_p w₀ hle hget hry
      refine ⟨fun hg => ?_, fun a ha hg => ?_⟩
      · rcases h'.1 hg with hns | hfc
        · exact absurd (hsf.path_m21 hs).1 hns
        · exact .inr (hfc.spineFixed_m21 hsf hs)
      · rcases h'.2 a ha hg with hns | hfc
        · exact absurd (hsf.path_m21 hs).1 hns
        · exact .inr (hfc.spineFixed_m21 hsf hs)
    · exact ⟨fun _ => .inl hs, fun _ _ _ => .inl hs⟩
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x r P ℓ α₀ α τ_p_0 τ_p w hle hb hr

/-- **`outer_nf_syn` from an offset on along a spine-fixed rewrite of one binding.** -/
theorem Env.NfSynN_m372B.spineFixed_m372B {n : Nat} {gL gR : Lifetime → Prop} {E Ω : Env} {i : Nat}
    {b : Binder} {v v' : Value} (h : Env.NfSynN_m372B n gL gR E Ω)
    (hget : Ω.bindings[i]? = some (b, v)) (hsf : Value.SpineFixed v v') :
    Env.NfSynN_m372B n gL gR E (Ω.update i v') := by
  have hbind := Env.bindings_update Ω i v' hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  intro j x r P a hle hb hsP
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    by_cases hs : v'.FoldedSpineAlong P
    · obtain ⟨-, hback, -⟩ := hsf.path_m21 hs
      have hs₀ : (v.LandSubjectAt P a ∧ gL a) ∨ (v.RbNeAt_m402A P a ∧ gR a) := by
        rcases hsP with ⟨hl, hg⟩ | ⟨hrb, hg⟩
        · obtain ⟨y', hry', hy'⟩ := Value.LandSubjectAt.split_tuD hl
          obtain ⟨y, hry, hyy⟩ := hback y' hry'
          exact .inl ⟨Value.LandSubjectAt.of_read_tuD hry (hyy.subject_back_m21 hy'), hg⟩
        · obtain ⟨y', hry', hy'⟩ := hrb.split
          obtain ⟨y, hry, hyy⟩ := hback y' hry'
          obtain ⟨res, ℓ, α, τ_p, τs, β₀, β, τ_f_0, τ_f, rfl, hne⟩ := hy'.nil_cases
          cases hyy with
          | inert _ _ _ _ hrbb =>
              have hh := (hrbb a).mpr ⟨rfl, hne⟩
              cases y with
              | resBorrow res' ℓ' a' α' τ_p' τs' β₀' β' τ_f_0' τ_f' =>
                  obtain ⟨rfl, hne'⟩ := hh
                  exact .inr ⟨⟨res', ℓ', α', τ_p', τs', β₀', β', τ_f_0', τ_f', hry, hne'⟩, hg⟩
              | _ => exact hh.elim
      rcases h j x v P a hle hget hs₀ with hns | hfc
      · exact absurd (hsf.path_m21 hs).1 hns
      · exact .inr (hfc.spineFixed_m21 hsf hs)
    · exact .inl hs
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact h j x r P a hle hb hsP

/-- **The per-depth step across a rewrite of one binding** carrying both clauses from every offset
    at or above the current frame's length on, keeping the hidden lifetimes and anchor pairs. -/
theorem Env.SynStep_m372B.of_update_m372B {Ω : Env} {i : Nat} {v' : Value}
    (hMb : ∀ n g E, Ω.curFrame.bindings.length ≤ n → Env.MbSynN_m372B n g E Ω →
      Env.MbSynN_m372B n g E (Ω.update i v'))
    (hNf : ∀ n gL gR E, Ω.curFrame.bindings.length ≤ n → Env.NfSynN_m372B n gL gR E Ω →
      Env.NfSynN_m372B n gL gR E (Ω.update i v'))
    (hH : ∀ x ∈ Ω.hidden, x ∈ (Ω.update i v').hidden)
    (hA : ∀ p ∈ Ω.anchors, p ∈ (Ω.update i v').anchors) :
    Env.SynStep_m372B Ω (Ω.update i v') :=
  ⟨fun _ k hK => Env.MbSynK_m372B.of_N_m372B
      (hMb _ _ _ (Env.curLen_le_outOffset_m372B k Ω) hK)
      (Env.outOffset_update_m372B _ Ω i v') hH hA,
    fun _ k hK => Env.NfSynK_m372B.of_N_m372B
      (hNf _ _ _ _ (Env.curLen_le_outOffset_m372B k Ω) hK)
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
      ¬ (Value.shrBorrow ℓ α₀ τ₀ α τ).SubjA_m402A [] a := fun _ _ _ _ _ =>
    Value.noSubjA_of_m402A rfl
  cases h with
  | physical hlook _ _ _ hcheck hw hcur _ =>
      rw [hw.root_eq hlook] at hA ⊢
      have hhid := CheckBinding.hidden_eq hcheck hlook
      exact Env.SynStep_m372B.of_update_m372B
        (fun _ _ _ hn hM => hM.update_lt_m372B' (Nat.lt_of_lt_of_le hcur hn))
        (fun _ _ _ _ hn hN => hN.update_lt_m372B' (Nat.lt_of_lt_of_le hcur hn))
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
        (fun _ _ _ _ _ hN => hN.leaf_m372B hget hread hwrite (hxS _ _ _ _ _) (hxL _ _ _ _ _))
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
        (fun _ _ _ _ _ hN => hN.leaf_m372B hget hspine.read_target hwrite (hxS _ _ _ _ _)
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
        (fun _ _ _ _ _ hN => hN.spineFixed_m372B hget hsf)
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
