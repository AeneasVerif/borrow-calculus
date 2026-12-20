module

public import BorrowCheck.BC.Proofs.ConservativeExt
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.UpWf

/-!
# Isolation and hidden-shortcut closure of upward hidden constraints (`Env.UpIsolated`)

Proof-only (`doc/Proofs/llbca.typ`, § Simulation of BC).

* `Env.UpHidShortcut Γ Ω`: if a hidden lifetime `β` reaches the source of an upward hidden
  constraint `c ∈ Ω.upConstraints` along anchors of `Ω`, then `β` itself has a direct upward
  constraint `⟨β, α⟩ ∈ Ω.upConstraints` with `Γ ⊢ α ≤ c.longer`. This discharges `Env.UpWf.unfold`'s
  `hreach_γ` obligation in 3 lines without requiring upward constraints to avoid revealed chains.
* `Env.UpIsolated Γ_bc Γ_l Ω`: every upward hidden constraint `c ∈ Ω.upConstraints` targets a live
  lifetime of `Γ_l` that cannot reach any live lifetime of `Γ_bc` in `Γ_l`, and `Ω` satisfies
  `Env.UpHidShortcut Γ_l Ω`.
-/

@[expose] public section

open scoped Classical

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx LftLe LftDead LftLive)

/-! ### Definitions -/

/-- Hidden-anchor shortcut closure of `Ω.upConstraints` in `Γ`: whenever a hidden lifetime `β`
    reaches `c.shorter` along anchors of `Ω`, `β` itself has an upward constraint `⟨β, α⟩` in
    `Ω.upConstraints` with `Γ ⊢ α ≤ c.longer`. -/
def Env.UpHidShortcut (Γ : LftCtx) (Ω : Env) : Prop :=
  ∀ β ∈ Ω.hidden, ∀ c ∈ Ω.upConstraints, c.shorter ∈ Env.reach Ω {β} →
    ∃ α : Lifetime, ⟨β, α⟩ ∈ Ω.upConstraints ∧ LftLe Γ (some α) (some c.longer)

/-- Upward-target isolation + hidden-shortcut closure linking `(Γ_bc, Γ_l, Ω)`. -/
structure Env.UpIsolated (Γ_bc Γ_l : LftCtx) (Ω : Env) : Prop where
  target_live : ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ_l.live
  target_isolated : ∀ c ∈ Ω.upConstraints, ∀ y ∈ Γ_bc.live,
    ¬ LftLe Γ_l (some c.longer) (some y)
  hid_shortcut : Env.UpHidShortcut Γ_l Ω

/-! ### Private `LftLe` helpers -/

private theorem lftLe_first_nontrivial {Γ : LftCtx} {a b : Option Lifetime} (h : LftLe Γ a b) :
    ∀ x y, a = some x → b = some y → x ∈ Γ.live → x ≠ y →
    ∃ δ, (⟨x, δ⟩ : BC.LftConstraint) ∈ Γ.constraints ∧ δ ≠ x ∧ LftLe Γ (some δ) (some y) := by
  induction h with
  | refl heq =>
      intro x y hx hy _ hne
      rw [hx, hy] at heq
      cases heq
      exact absurd rfl hne
  | @assum u v hm =>
      intro x y hx hy _ hne
      cases hx
      cases hy
      exact ⟨v, hm, Ne.symm hne, .reflOld rfl⟩
  | trans h₁ h₂ ih₁ ih₂ =>
      intro x y hx hy hxl hne
      obtain ⟨m, hm, _⟩ := h₁.live_right x hx hxl
      by_cases hxm : x = m
      · subst hxm
        exact ih₂ x y hm hy hxl hne
      · obtain ⟨δ, hδ, hδne, hδm⟩ := ih₁ x m hx hm hxl hxm
        exact ⟨δ, hδ, hδne, .trans hδm (hm ▸ hy ▸ h₂)⟩
  | deadLe hd =>
      intro x _ hx _ hxl _
      subst hx
      exact absurd hxl (LftDead.not_live hd)

private theorem lftLe_addLive_inv {Γ : LftCtx} {α : Lifetime} (hα : α ∉ Γ.live)
    {a b : Option Lifetime} (h : LftLe (Γ.addLive α) a b) :
    ∀ x, a = some x → x ∈ (Γ.addLive α).live →
      (x = α ∧ b = some α) ∨ (x ∈ Γ.live ∧ LftLe Γ a b) := by
  induction h with
  | refl he =>
      intro x hx hl
      rcases Finset.mem_insert.mp hl with rfl | hl
      · exact .inl ⟨rfl, he ▸ hx⟩
      · exact .inr ⟨hl, .reflOld he⟩
  | assum hc =>
      intro x hx _
      cases hx
      exact .inr ⟨(Γ.liveValid _ hc).1, .assum hc⟩
  | trans h₁ _ ih₁ ih₂ =>
      intro x hx hl
      rcases ih₁ x hx hl with ⟨rfl, hm⟩ | ⟨hxΓ, h₁Γ⟩
      · rcases ih₂ x hm (Finset.mem_insert_self x Γ.live) with ⟨-, hb⟩ | ⟨hxΓ', -⟩
        · exact .inl ⟨rfl, hb⟩
        · exact absurd hxΓ' hα
      · obtain ⟨y, hy, hyl⟩ := h₁Γ.live_right x hx hxΓ
        rcases ih₂ y hy (Finset.mem_insert_of_mem hyl) with ⟨rfl, -⟩ | ⟨-, h₂Γ⟩
        · exact absurd hyl hα
        · exact .inr ⟨hxΓ, .trans h₁Γ h₂Γ⟩
  | deadLe hd =>
      intro x hx hl
      subst hx
      exact absurd hl (LftDead.not_live hd)

private theorem lftLe_addLive_of_live {Γ : LftCtx} {α : Lifetime} {a b : Option Lifetime}
    (h : LftLe Γ a b) : ∀ x, a = some x → x ∈ Γ.live → LftLe (Γ.addLive α) a b := by
  induction h with
  | refl he => exact fun _ _ _ => .reflOld he
  | assum hc => exact fun _ _ _ => .assum hc
  | trans h₁ _ ih₁ ih₂ =>
      intro x hx hl
      obtain ⟨y, hy, hyl⟩ := h₁.live_right x hx hl
      exact .trans (ih₁ x hx hl) (ih₂ y hy hyl)
  | deadLe hd =>
      intro x hx hl
      subst hx
      exact absurd hl (LftDead.not_live hd)

private theorem lftLe_substLifetimes_inj_inv {Γ : LftCtx} {σ : Lifetime → Lifetime}
    (hinj : Function.Injective σ) {a b : Option Lifetime}
    (h : LftLe (Γ.substLifetimes σ) a b) :
    ∀ x y, a = some (σ x) → b = some (σ y) → LftLe Γ (some x) (some y) := by
  induction h with
  | refl he =>
      intro x y hx hy
      rw [hx, hy] at he
      exact .reflOld (congrArg some (hinj (Option.some.inj he)))
  | assum hc =>
      intro x y hx hy
      obtain ⟨c, hc, hce⟩ := Finset.mem_image.mp hc
      rcases c with ⟨c₁, c₂⟩
      simp only [BC.LftConstraint.substLifetimes, BC.LftConstraint.mk.injEq] at hce
      have h1 : c₁ = x := hinj (hce.1.trans (Option.some.inj hx))
      have h2 : c₂ = y := hinj (hce.2.trans (Option.some.inj hy))
      subst h1 h2
      exact .assum hc
  | trans h₁ _ ih₁ ih₂ =>
      intro x y hx hy
      by_cases hxl : x ∈ Γ.live
      · have hx' : σ x ∈ (Γ.substLifetimes σ).live := Finset.mem_image_of_mem σ hxl
        obtain ⟨z', hz', hz'l⟩ := h₁.live_right (σ x) hx hx'
        obtain ⟨z, _, rfl⟩ := Finset.mem_image.mp hz'l
        exact .trans (ih₁ x z hx hz') (ih₂ z y hz' hy)
      · exact .deadLe (.dead rfl hxl)
  | deadLe hd =>
      intro x _ hx _
      subst hx
      exact .deadLe (.dead rfl fun hl => LftDead.not_live hd (Finset.mem_image_of_mem σ hl))

private theorem lftLe_substLifetimes_map {Γ : LftCtx} {σ : Lifetime → Lifetime}
    {a b : Option Lifetime} (h : LftLe Γ a b) :
    ∀ x y, a = some x → b = some y → x ∈ Γ.live →
    LftLe (Γ.substLifetimes σ) (some (σ x)) (some (σ y)) := by
  induction h with
  | refl he =>
      intro x y hx hy _
      rw [hx, hy] at he
      cases he
      exact .reflOld rfl
  | assum hc =>
      intro x y hx hy _
      cases hx
      cases hy
      exact .assum (Finset.mem_image_of_mem _ hc)
  | trans h₁ _ ih₁ ih₂ =>
      intro x y hx hy hxl
      obtain ⟨z, hz, hzl⟩ := h₁.live_right x hx hxl
      exact .trans (ih₁ x z hx hz hxl) (ih₂ z y hz hy hzl)
  | deadLe hd =>
      intro x _ hx _ hxl
      subst hx
      exact absurd hxl (LftDead.not_live hd)

private theorem lftLe_collapse_inv {Γ : LftCtx} {α β : Lifetime} {σ : Lifetime → Lifetime}
    (hmap : σ α = β) (hfix : ∀ x ≠ α, σ x = x) (heq : BC.LftEq Γ (some α) (some β))
    {a b : Option Lifetime} (h : LftLe (Γ.substLifetimes σ) a b) :
    ∀ x y, a = some x → b = some y → x ∈ (Γ.substLifetimes σ).live →
      LftLe Γ (some x) (some y) := by
  have hσ_eq : ∀ z : Lifetime, BC.LftEq Γ (some (σ z)) (some z) := fun z => by
    by_cases hz : z = α
    · subst hz; rw [hmap]; exact ⟨heq.2, heq.1⟩
    · rw [hfix z hz]; exact ⟨.refl, .refl⟩
  induction h with
  | refl he =>
      intro x y hx hy _
      rw [hx, hy] at he
      exact .reflOld he
  | assum hc =>
      intro x y hx hy _
      obtain ⟨c, hc₁, hce⟩ := Finset.mem_image.mp hc
      rcases c with ⟨c₁, c₂⟩
      simp only [BC.LftConstraint.substLifetimes, BC.LftConstraint.mk.injEq] at hce
      have hx' : x = σ c₁ := (Option.some.inj hx).symm.trans hce.1.symm
      have hy' : y = σ c₂ := (Option.some.inj hy).symm.trans hce.2.symm
      rw [hx', hy']
      exact .trans (hσ_eq c₁).1 (.trans (.assum hc₁) (hσ_eq c₂).2)
  | trans h₁ _ ih₁ ih₂ =>
      intro x y hx hy hxl
      obtain ⟨z, hz, hzl⟩ := h₁.live_right x hx hxl
      exact .trans (ih₁ x z hx hz hxl) (ih₂ z y hz hy hzl)
  | deadLe hd =>
      intro x _ hx _ hxl
      subst hx
      exact absurd hxl (LftDead.not_live hd)

private theorem popFrame_values_eq (Ω : Env) :
    Ω.popFrame.bindings.map Prod.snd = Ω.bindings.map Prod.snd := by
  cases Ω with
  | mk es U =>
      induction es with
      | nil => rfl
      | cons e es ih =>
          cases e with
          | frame => rfl
          | binding b v =>
              change v :: (Env.mk es U).popFrame.bindings.map Prod.snd =
                v :: (Env.mk es U).bindings.map Prod.snd
              exact congrArg (List.cons v) ih

private theorem values_folds_eq_of_get {vs vs' : List Value} (hlen : vs.length = vs'.length)
    (h : ∀ k (hk : k < vs.length) (hk' : k < vs'.length), vs'[k].folds = vs[k].folds) :
    Values.folds vs' = Values.folds vs := by
  induction vs generalizing vs' with
  | nil =>
      cases vs' with
      | nil => rfl
      | cons => simp at hlen
  | cons v vs ih =>
      cases vs' with
      | nil => simp at hlen
      | cons v' vs' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have h0 := h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          simp only [List.getElem_cons_zero] at h0
          simp only [Values.folds, h0]
          exact congrArg (List.append _)
            (ih hlen (fun k hk hk' => h (k + 1) (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hk')))

private theorem value_expand_folds_eq {s : SymbolicId} {b : Bool} {v v' : Value}
    (h : Value.Expand s b v v') : v'.folds = v.folds := by
  induction h with
  | lit hv hv' => subst hv hv'; rfl
  | var hv hv' _ ih => subst hv hv'; exact ih
  | tuple hv hv' hlen _ ih =>
      subst hv hv'
      simp only [Value.folds]
      exact values_folds_eq_of_get hlen (fun k hk _ => ih k hk)
  | mutLoan hv hv' => subst hv hv'; rfl
  | mutBorrow hv hv' _ _ _ ih => subst hv hv'; exact ih
  | deadMutBorrowNone hv hv' => subst hv hv'; rfl
  | deadMutBorrowSome hv hv' _ _ _ _ _ ih => subst hv hv'; exact ih
  | cyclicMutLoan hv hv' => subst hv hv'; rfl
  | cyclicMutBorrow hv hv' _ _ _ _ _ ih => subst hv hv'; exact ih
  | pinnedMutBorrow hv hv' _ _ _ _ ih => subst hv hv'; exact ih
  | virtualMutLoan hv hv' _ _ _ ih => subst hv hv'; exact ih
  | fakeMutLoan hv hv' _ ih => subst hv hv'; exact ih
  | shrLoan hv hv' _ ih => subst hv hv'; exact ih
  | shrBorrow hv hv' => subst hv hv'; rfl
  | deadShrBorrowNone hv hv' => subst hv hv'; rfl
  | deadShrBorrowSome hv hv' _ _ _ ih => subst hv hv'; exact ih
  | resBorrow hv hv' => subst hv hv'; rfl
  | activatedResBorrow hv hv' _ _ _ ih => subst hv hv'; exact ih
  | cyclicResBorrow hv hv' => subst hv hv'; rfl
  | resLoan hv hv' _ _ _ _ ih => subst hv hv'; exact ih
  | activatedResLoan hv hv' _ _ _ _ ih => subst hv hv'; exact ih
  | cyclicResLoan hv hv' _ _ _ ih => subst hv hv'; exact ih
  | box hv hv' _ ih => subst hv hv'; exact ih
  | adtCons hv hv' hlen _ ih =>
      subst hv hv'
      simp only [Value.folds]
      rw [values_folds_eq_of_get hlen (fun k hk _ => ih k hk)]
  | adt hv hv' _ _ hlen _ ih =>
      subst hv hv'
      simp only [Value.folds]
      rw [values_folds_eq_of_get hlen (fun k hk _ => ih k hk)]
  | variants hv hv' hlen _ _ _ _ _ ih =>
      subst hv hv'
      simp only [Value.folds]
      rw [values_folds_eq_of_get hlen (fun k hk _ => ih k hk)]
  | botNone hv hv' => subst hv hv'; rfl
  | botSome hv hv' _ ih => subst hv hv'; exact ih
  | fnPtr hv hv' => subst hv hv'; rfl
  | ifThenElseSame hv _ ih => subst hv; exact ih
  | ifThenElseOther hv _ hv' _ _ _ ih => subst hv hv'; exact ih

private theorem env_expand_folds_eq {s : SymbolicId} {b : Bool} {Ω Ω' : Env}
    (h : Env.Expand s b Ω Ω') : Ω'.folds = Ω.folds := by
  obtain ⟨hrel, -⟩ := h
  cases Ω with
  | mk es U =>
    cases Ω' with
    | mk es' U' =>
      change List.Forall₂ _ es es' at hrel
      induction hrel with
      | nil => rfl
      | cons hhead _ ih =>
          rcases hhead with ⟨rfl, rfl⟩ | ⟨binder, v, v', rfl, rfl, hexp⟩
          · exact ih
          · change v'.folds ++ (Env.mk _ U').folds = v.folds ++ (Env.mk _ U).folds
            rw [value_expand_folds_eq hexp, ih]

private theorem values_hidden_eq_of_get {vs vs' : List Value} (hlen : vs.length = vs'.length)
    (h : ∀ k (hk : k < vs.length) (hk' : k < vs'.length), vs'[k].hidden = vs[k].hidden) :
    Values.hidden vs' = Values.hidden vs := by
  induction vs generalizing vs' with
  | nil =>
      cases vs' with
      | nil => rfl
      | cons => simp at hlen
  | cons v vs ih =>
      cases vs' with
      | nil => simp at hlen
      | cons v' vs' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have h0 := h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          simp only [List.getElem_cons_zero] at h0
          simp only [Values.hidden, h0]
          exact congrArg (List.append _)
            (ih hlen (fun k hk hk' => h (k + 1) (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hk')))

private theorem values_anchorList_eq_of_get {vs vs' : List Value} (hlen : vs.length = vs'.length)
    (h : ∀ k (hk : k < vs.length) (hk' : k < vs'.length),
      vs'[k].folds.flatMap foldAnchors = vs[k].folds.flatMap foldAnchors) :
    (Values.folds vs').flatMap foldAnchors = (Values.folds vs).flatMap foldAnchors := by
  induction vs generalizing vs' with
  | nil =>
      cases vs' with
      | nil => rfl
      | cons => simp at hlen
  | cons v vs ih =>
      cases vs' with
      | nil => simp at hlen
      | cons v' vs' =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          have h0 := h 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _)
          simp only [List.getElem_cons_zero] at h0
          simp only [Values.folds, List.flatMap_append, h0]
          exact congrArg (List.append _)
            (ih hlen (fun k hk hk' => h (k + 1) (Nat.succ_lt_succ hk) (Nat.succ_lt_succ hk')))

private theorem subtype_hidden_anchors_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : BC.LftSet} {Λ : Finset LoanId} {v v' : Value} (hs : Subtype D Δ Γ Α Λ v v') :
    v'.hidden = v.hidden ∧ v'.folds.flatMap foldAnchors = v.folds.flatMap foldAnchors := by
  apply Subtype.rec (t := hs)
    (motive := fun _ _ v v' _ =>
      v'.hidden = v.hidden ∧ v'.folds.flatMap foldAnchors = v.folds.flatMap foldAnchors)
  case refl => intros; subst_vars; exact ⟨rfl, rfl⟩
  case transRule =>
    intro _ _ _ _ _ _ _ ih₀ ih₁
    exact ⟨ih₁.1.trans ih₀.1, ih₁.2.trans ih₀.2⟩
  case virtualMutLoanDeadLeft =>
    intro _ _ v v' v_inner _ _ τ_f τ_s vl hv _ hlen h0 hlast _ _ ih
    subst hv
    have hall : ∀ i (hi : i < vl.length),
        vl[i].hidden = v_inner.hidden ∧
        vl[i].folds.flatMap foldAnchors = v_inner.folds.flatMap foldAnchors := by
      intro i hi
      induction i with
      | zero => exact h0 ▸ ⟨rfl, rfl⟩
      | succ i ihi =>
          have h1 := ih i (by simp at hlen ⊢; omega)
          have h2 := ihi (by omega)
          exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩
    have hfin := hall (τ_f :: τ_s).length (by omega)
    rw [hlast] at hfin
    exact hfin
  case tuple =>
    intro _ _ v v' vs vs' hv hv' hlen _ ih
    subst hv hv'
    exact ⟨values_hidden_eq_of_get hlen fun k hk _ => (ih k hk).1,
      values_anchorList_eq_of_get hlen fun k hk _ => (ih k hk).2⟩
  case adt =>
    intro _ _ v v' _ _ _ cns' _ _ _ _ vs vs' ηs ζ ζ' _ _ hv hv' _ _ _ _ _ hη _ hζ _ hlen _ _ ih
    subst hv hv'
    refine ⟨?_, ?_⟩
    · simp only [Value.hidden]
      rw [values_hidden_eq_of_get hlen fun k hk _ => (ih k hk).1]
    · simp only [Value.folds, List.flatMap_cons]
      rw [values_anchorList_eq_of_get hlen fun k hk _ => (ih k hk).2]
      congr 1
      subst hζ
      by_cases hc : cns' = true
      · rcases ηs with _ | ⟨η, ηs⟩
        · rw [if_pos hc]
          cases ζ with
          | none => rfl
          | some _ => rfl
        · have h := (hη (List.cons_ne_nil η ηs)).2
          rw [hc] at h
          exact absurd h (by decide)
      · simp [hc]
  case variants =>
    intro _ _ _ _ _ _ _ _ _ vs vs' _ _ _ hv hv' _ _ _ _ _ _ _ _ _ _ _ _ _ hlen _ ih
    subst hv hv'
    exact ⟨values_hidden_eq_of_get hlen fun k hk _ => (ih k hk).1,
      values_anchorList_eq_of_get hlen fun k hk _ => (ih k hk).2⟩
  case consVariants =>
    intro _ _ _ _ _ _ _ _ vs vs' _ hv hv' _ _ _ _ hlen _ ih
    subst hv hv'
    exact ⟨by
        simp only [Value.hidden, List.nil_append]
        exact values_hidden_eq_of_get hlen fun k hk _ => (ih k hk).1,
      by
        simp only [Value.folds, List.flatMap_cons, foldAnchors]
        exact values_anchorList_eq_of_get hlen fun k hk _ => (ih k hk).2⟩
  case variantsCons =>
    intro _ _ _ _ _ _ _ _ vs vs' _ hv hv' _ _ _ hlen _ ih
    subst hv hv'
    exact ⟨by
        simp only [Value.hidden, List.nil_append]
        exact values_hidden_eq_of_get hlen fun k hk _ => (ih k hk).1,
      by
        simp only [Value.folds, List.flatMap_cons, foldAnchors]
        exact values_anchorList_eq_of_get hlen fun k hk _ => (ih k hk).2⟩
  case variantsAdt =>
    intro _ _ _ _ _ _ _ _ _ _ _ vs vs' _ hv hv' _ _ hlen _ _ _ _ _ _ _ ih
    subst hv hv'
    exact ⟨by
        simp only [Value.hidden, List.nil_append]
        exact values_hidden_eq_of_get hlen fun k hk _ => (ih k hk).1,
      by
        simp only [Value.folds, List.flatMap_cons, foldAnchors]
        exact values_anchorList_eq_of_get hlen fun k hk _ => (ih k hk).2⟩
  case deadMutBorrow | deadShrBorrow =>
    intros
    subst_vars
    cases ‹Option Value› with
    | none => exact ⟨rfl, rfl⟩
    | some _ => exact ⟨rfl, rfl⟩
  case literalValue | mutBorrow | cyclicMutBorrow | pinnedMutBorrow | shrBorrow
      | mutLoan | cyclicMutLoan | virtualMutLoan | fakeMutLoan
      | fakeMutLoanDeadLeft | shrLoan | resBorrow | cyclicResBorrow | activatedResBorrow
      | activatedResBorrowLeft | activatedResBorrowRight | resLoan | cyclicResLoan
      | activatedResLoan | activatedResLoanLeft | activatedResLoanRight | box | fnPtr | bot
      | botBotEmpty | botBotValue | shrLoanDeadLeft | virtualMutLoanRight | fakeMutLoanRight
      | shrLoanRight | symbolicElim | symbolicSubtype | ifThenElse | deadMutBorrowValue
      | deadShrBorrowValue | mutBorrowDeadRight | shrBorrowDeadRight =>
    intros
    subst_vars
    simp_all only [Value.hidden, Value.folds, List.flatMap_nil, and_self]

private theorem envSubtype_hidden_anchors_eq {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Ω Ω' : Env} (h : EnvSubtype D Δ Γ Ω Ω') :
    Ω'.hidden = Ω.hidden ∧ Ω'.anchors = Ω.anchors := by
  have aux : ∀ (Γ₀ : LftCtx) (Λ : Finset LoanId) (el el' : List EnvElem)
      (U U' : Finset BC.LftConstraint),
      EnvSubtypeAux D Δ Γ₀ Λ el el' →
      (Env.mk el' U').hidden = (Env.mk el U).hidden ∧
      (Env.mk el' U').anchors = (Env.mk el U).anchors := by
    intro Γ₀ Λ el el' U U'
    induction el generalizing Λ el' with
    | nil =>
        cases el' with
        | nil => intro _; exact ⟨rfl, rfl⟩
        | cons _ _ => intro h'; exact h'.elim
    | cons e el ih =>
        cases e with
        | frame =>
            cases el' with
            | nil => intro h'; exact h'.elim
            | cons e' el' =>
                cases e' with
                | binding _ _ => intro h'; exact h'.elim
                | frame =>
                    intro h'
                    have htail := ih Λ el' h'
                    exact ⟨by simpa [Env.hidden, Env.bindings] using htail.1,
                      by simpa [Env.anchors, Env.folds, Env.bindings] using htail.2⟩
        | binding b v =>
            cases el' with
            | nil => intro h'; exact h'.elim
            | cons e' el' =>
                cases e' with
                | frame => intro h'; exact h'.elim
                | binding b' v' =>
                    rintro ⟨-, hs, ht⟩
                    have htail := ih _ el' ht
                    have hv := subtype_hidden_anchors_eq hs
                    refine ⟨?_, ?_⟩
                    · change v'.hidden ++ (Env.mk el' U').hidden = v.hidden ++ (Env.mk el U).hidden
                      rw [hv.1, htail.1]
                    · simp only [Env.anchors, Env.folds, Env.bindings_cons_binding,
                        List.flatMap_cons, List.flatMap_append] at htail ⊢
                      rw [hv.2, htail.2]
  exact aux (Env.hctx Γ Ω) Ω.loanSet Ω.elems Ω'.elems Ω.upConstraints Ω'.upConstraints h.1

/-! ### `Env.UpHidShortcut` helpers -/

theorem Env.UpHidShortcut.of_empty {Γ : LftCtx} {Ω : Env} (h : Ω.upConstraints = ∅) :
    Env.UpHidShortcut Γ Ω := by
  intro _ _ c hc _
  rw [h] at hc
  exact absurd hc (Finset.notMem_empty c)

theorem Env.UpHidShortcut.of_live_constraints_eq {Γ₁ Γ₂ : LftCtx} {Ω : Env}
    (hl : Γ₁.live = Γ₂.live) (hc : Γ₁.constraints = Γ₂.constraints)
    (h : Env.UpHidShortcut Γ₁ Ω) : Env.UpHidShortcut Γ₂ Ω := by
  intro β hβ c hcu hr
  obtain ⟨α, hα, hle⟩ := h β hβ c hcu hr
  exact ⟨α, hα, BC.LftLe.of_live_constraints_eq hl hc hle⟩

/-- Discharge `Env.UpWf.unfold`'s `hreach_γ` premise in 3 lines from `Env.UpHidShortcut`. -/
theorem Env.UpHidShortcut.hreach_γ {Γ : LftCtx} {Ω_ρ Ω_w : Env} {γs : List Lifetime}
    (hsh : Env.UpHidShortcut Γ Ω_ρ) (hup : Env.UpWf Γ Ω_ρ)
    (hγ_hid : ∀ γ ∈ γs, γ ∈ Ω_ρ.hidden) (ha_sub : ∀ p ∈ Ω_w.anchors, p ∈ Ω_ρ.anchors) :
    ∀ γ ∈ γs, ∀ c ∈ Ω_ρ.upConstraints \
      (Ω_ρ.upConstraints.filter fun c => c.shorter ∈ γs.toFinset),
      c.shorter ∈ Ω_w.reach {γ} →
      LftLe (extendUp Γ γs (Ω_ρ.upConstraints.filter fun c => c.shorter ∈ γs.toFinset))
        (some γ) (some c.longer) := by
  let U := Ω_ρ.upConstraints.filter fun c => c.shorter ∈ γs.toFinset
  have hU : ∀ c ∈ U, c.shorter ∈ γs.toFinset ∧ c.longer ∈ Γ.live := fun c hc => by
    obtain ⟨hcρ, hcs⟩ := Finset.mem_filter.mp hc
    exact ⟨hcs, (hup.1 c hcρ).2⟩
  have hsubC : Γ.constraints ⊆ (extendUp Γ γs U).constraints :=
    fun d hd => (mem_extendUp_constraints hU).mpr (.inl hd)
  intro γ hγ c hc hr
  have hrρ : c.shorter ∈ Ω_ρ.reach {γ} :=
    Env.reach_mono_of_anchors (Finset.Subset.refl _) ha_sub hr
  obtain ⟨α, hγα, hle⟩ := hsh γ (hγ_hid γ hγ) c (Finset.mem_sdiff.mp hc).1 hrρ
  have hγαU : (⟨γ, α⟩ : BC.LftConstraint) ∈ U :=
    Finset.mem_filter.mpr ⟨hγα, List.mem_toFinset.mpr hγ⟩
  exact .trans (.assum ((mem_extendUp_constraints hU).mpr (.inr hγαU)))
    (BC.LftLe.of_constraints_live hsubC hle α rfl (hup.1 ⟨γ, α⟩ hγα).2)

/-! ### `Env.UpIsolated`: basic constructors and congruences -/

namespace Env.UpIsolated

theorem of_empty {Γ_bc Γ_l : LftCtx} {Ω : Env} (h : Ω.upConstraints = ∅) :
    Env.UpIsolated Γ_bc Γ_l Ω where
  target_live := fun c hc => by rw [h] at hc; exact absurd hc (Finset.notMem_empty c)
  target_isolated := fun c hc => by rw [h] at hc; exact absurd hc (Finset.notMem_empty c)
  hid_shortcut := Env.UpHidShortcut.of_empty h

theorem of_live_constraints_eq {Γ_bc₁ Γ_bc₂ Γ_l₁ Γ_l₂ : LftCtx} {Ω : Env}
    (hbc : Γ_bc₁.live = Γ_bc₂.live)
    (hl : Γ_l₁.live = Γ_l₂.live) (hc : Γ_l₁.constraints = Γ_l₂.constraints)
    (h : Env.UpIsolated Γ_bc₁ Γ_l₁ Ω) : Env.UpIsolated Γ_bc₂ Γ_l₂ Ω where
  target_live := fun c hcu => hl ▸ h.target_live c hcu
  target_isolated := fun c hcu y hy hle =>
    h.target_isolated c hcu y (hbc ▸ hy) (BC.LftLe.of_live_constraints_eq hl.symm hc.symm hle)
  hid_shortcut := h.hid_shortcut.of_live_constraints_eq hl hc

theorem of_anchors_hidden {Γ_bc Γ_l : LftCtx} {Ω Ω' : Env}
    (h : Env.UpIsolated Γ_bc Γ_l Ω)
    (hup : Ω'.upConstraints = Ω.upConstraints)
    (hhid : ∀ β ∈ Ω'.hidden, β ∈ Ω.hidden)
    (hanc : ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) :
    Env.UpIsolated Γ_bc Γ_l Ω' where
  target_live := fun c hc => h.target_live c (hup ▸ hc)
  target_isolated := fun c hc => h.target_isolated c (hup ▸ hc)
  hid_shortcut := fun β hβ c hc hr => by
    rw [hup] at hc ⊢
    exact h.hid_shortcut β (hhid β hβ) c hc
      (Env.reach_mono_of_anchors (Finset.Subset.refl _) hanc hr)

/-! ### Context operations -/

theorem equiv {Γ_bc Γ'_bc Γ_l Γ'_l : LftCtx} {Ω : Env}
    (h : Env.UpIsolated Γ_bc Γ_l Ω)
    (hbc_ge : Γ'_bc.Le Γ_bc)
    (hl_le : Γ_l.Le Γ'_l) (hl_ge : Γ'_l.Le Γ_l) :
    Env.UpIsolated Γ'_bc Γ'_l Ω where
  target_live := fun c hc => hl_le.1 _ (h.target_live c hc)
  target_isolated := fun c hc y hy hle =>
    h.target_isolated c hc y (hbc_ge.1 y hy) (hl_ge.2.2 c.longer y hle)
  hid_shortcut := fun β hβ c hc hr => by
    obtain ⟨α, hα, hle⟩ := h.hid_shortcut β hβ c hc hr
    exact ⟨α, hα, hl_le.2.2 α c.longer hle⟩

theorem remove {Γ_bc Γ_l : LftCtx} {Ω : Env} (h : Env.UpIsolated Γ_bc Γ_l Ω) (α : Lifetime) :
    Env.UpIsolated (Γ_bc.remove α) Γ_l Ω where
  target_live := h.target_live
  target_isolated := fun c hc y hy =>
    h.target_isolated c hc y (BC.LftCtx.mem_remove_live.mp hy).2
  hid_shortcut := h.hid_shortcut

theorem kill {Γ_bc Γ_l : LftCtx} {Ω : Env} (h : Env.UpIsolated Γ_bc Γ_l Ω)
    (Α : Finset Lifetime) :
    Env.UpIsolated (Γ_bc.kill Α) (Γ_l.kill (Α.filter (· ∈ Γ_bc.live))) Ω where
  target_live := fun c hc =>
    (BC.LftCtx.ConservativeExt.kill_isolated (h.target_live c hc) (h.target_isolated c hc)).1
  target_isolated := fun c hc =>
    (BC.LftCtx.ConservativeExt.kill_isolated (h.target_live c hc) (h.target_isolated c hc)).2
  hid_shortcut := fun β hβ c hc hr => by
    obtain ⟨α, hα, hle⟩ := h.hid_shortcut β hβ c hc hr
    exact ⟨α, hα, hle.killSet_mono _⟩

theorem addLive {Γ_bc Γ_l : LftCtx} {Ω : Env} (h : Env.UpIsolated Γ_bc Γ_l Ω)
    {α : Lifetime} (hα : α ∉ Γ_l.live) :
    Env.UpIsolated (Γ_bc.addLive α) (Γ_l.addLive α) Ω where
  target_live := fun c hc => Finset.mem_insert_of_mem (h.target_live c hc)
  target_isolated := fun c hc y hy hle => by
    have hcl : c.longer ∈ Γ_l.live := h.target_live c hc
    rcases lftLe_addLive_inv hα hle c.longer rfl (Finset.mem_insert_of_mem hcl) with
      ⟨rfl, -⟩ | ⟨-, hle_l⟩
    · exact hα hcl
    · have hyl : y ∈ Γ_l.live := hle_l.live hcl
      rcases Finset.mem_insert.mp hy with rfl | hybc
      · exact hα hyl
      · exact h.target_isolated c hc y hybc hle_l
  hid_shortcut := fun β hβ c hc hr => by
    obtain ⟨a, ha, hle⟩ := h.hid_shortcut β hβ c hc hr
    exact ⟨a, ha, lftLe_addLive_of_live hle a rfl (h.target_live ⟨β, a⟩ ha)⟩

theorem freshBelow {Γ_bc Γ_l : LftCtx} {Ω : Env} (h : Env.UpIsolated Γ_bc Γ_l Ω)
    {γ : Lifetime} (hγ : γ ∉ Γ_l.live) :
    Env.UpIsolated (Γ_bc.freshBelow γ) (Γ_l.freshBelow γ) Ω where
  target_live := fun c hc => Finset.mem_insert_of_mem (h.target_live c hc)
  target_isolated := fun c hc y hy hle => by
    obtain ⟨hle_l, hylive⟩ :=
      BC.LftCtx.ConservativeExt.lftLe_freshBelow_inv hγ hle c.longer rfl (h.target_live c hc)
    rcases Finset.mem_insert.mp hy with rfl | hybc
    · exact hγ (hylive y rfl)
    · exact h.target_isolated c hc y hybc hle_l
  hid_shortcut := fun β hβ c hc hr => by
    obtain ⟨a, ha, hle⟩ := h.hid_shortcut β hβ c hc hr
    exact ⟨a, ha, BC.LftCtx.ConservativeExt.lftLe_freshBelow_of_live hle a rfl
      (h.target_live ⟨β, a⟩ ha)⟩

theorem addConstraint {Γ_bc Γ_l : LftCtx} {Ω : Env}
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (h : Env.UpIsolated Γ_bc Γ_l Ω)
    {u v : Lifetime} (hu : u ∈ Γ_bc.live) (hv : v ∈ Γ_bc.live) :
    Env.UpIsolated (Γ_bc.addConstraint ⟨u, v⟩ hu hv)
      (Γ_l.addConstraint ⟨u, v⟩ (hcons.live_sub hu) (hcons.live_sub hv)) Ω where
  target_live := h.target_live
  target_isolated := fun c hc y hy hle => by
    rcases BC.LftLe.addConstraint_cases hle c.longer rfl (h.target_live c hc) with
      hle_l | ⟨hcu, -⟩
    · exact h.target_isolated c hc y hy hle_l
    · exact h.target_isolated c hc u hu hcu
  hid_shortcut := fun β hβ c hc hr => by
    obtain ⟨a, ha, hle⟩ := h.hid_shortcut β hβ c hc hr
    exact ⟨a, ha, BC.LftLe.of_constraints_live (Finset.subset_insert _ _) hle a rfl
      (h.target_live ⟨β, a⟩ ha)⟩

theorem collapseLifetimes {Γ_bc Γ_l : LftCtx} {Ω : Env}
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (h : Env.UpIsolated Γ_bc Γ_l Ω)
    {α β : Lifetime} {σ : Lifetime → Lifetime}
    (hα : α ∈ Γ_bc.live) (hβ : β ∈ Γ_bc.live)
    (heq : BC.LftEq Γ_bc (some α) (some β))
    (hmap : σ α = β) (hfix : ∀ x ≠ α, σ x = x)
    (hαH : α ∉ Ω.hidden) (hβH : β ∉ Ω.hidden) :
    Env.UpIsolated (Γ_bc.substLifetimes σ) (Γ_l.substLifetimes σ) (Ω.substLifetimes σ) := by
  have heq_l : BC.LftEq Γ_l (some α) (some β) :=
    ⟨hcons.lftLe_of_live hα heq.1, hcons.lftLe_of_live hβ heq.2⟩
  obtain ⟨hhid, hanc⟩ := Env.hidden_anchors_substLifetimes σ Ω
  have hfixH : ∀ x ∈ Ω.hidden, σ x = x := fun x hx => hfix x fun h' => hαH (h' ▸ hx)
  have hpreH : ∀ x, σ x ∈ Ω.hidden → x ∈ Ω.hidden := by
    intro x hx
    by_cases h' : x = α
    · subst h'; exact absurd (hmap ▸ hx) hβH
    · rwa [hfix x h'] at hx
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image_of_mem σ (h.target_live c₀ hc₀)
  · intro c hc y' hy' hle
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    have hcl_ne : c₀.longer ≠ α := fun he => h.target_isolated c₀ hc₀ α hα (he ▸ .refl)
    have hσc : σ c₀.longer = c₀.longer := hfix c₀.longer hcl_ne
    have hcl' : σ c₀.longer ∈ (Γ_l.substLifetimes σ).live :=
      Finset.mem_image_of_mem σ (h.target_live c₀ hc₀)
    have hle_l : LftLe Γ_l (some (σ c₀.longer)) (some (σ y)) :=
      lftLe_collapse_inv hmap hfix heq_l hle (σ c₀.longer) (σ y) rfl rfl hcl'
    rw [hσc] at hle_l
    have hσy_bc : σ y ∈ Γ_bc.live := by
      by_cases hyα : y = α
      · subst hyα; rw [hmap]; exact hβ
      · rw [hfix y hyα]; exact hy
    exact h.target_isolated c₀ hc₀ (σ y) hσy_bc hle_l
  · intro γ' hγ' c' hc' hr'
    rw [hhid] at hγ'
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hγ'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    have hγeq : σ γ = γ := hfixH γ hγ
    have hcsh_eq : σ c.shorter = c.shorter := by
      have hsh_h : c.shorter ∈ Ω.hidden := by
        have h1 := List.mem_toFinset.mp (Env.reach_subset_hidden _ _ hr')
        rw [hhid] at h1
        obtain ⟨u, hu, he⟩ := List.mem_map.mp h1
        change σ u = σ c.shorter at he
        have hu' : σ c.shorter = u := he.symm.trans (hfixH u hu)
        exact hpreH c.shorter (hu'.symm ▸ hu)
      exact hfixH c.shorter hsh_h
    change σ c.shorter ∈ (Ω.substLifetimes σ).reach {σ γ} at hr'
    rw [hcsh_eq, Env.mem_reach, Env.Reaches.map_fixHidden hfixH hpreH hanc] at hr'
    obtain ⟨ζ, hζ, htrans⟩ := hr'
    have hζeq : ζ = γ := by
      have h1 : σ ζ = σ γ := Finset.mem_singleton.mp hζ
      rw [hγeq] at h1
      have hζh : ζ ∈ Ω.hidden := hpreH ζ (h1.symm ▸ hγ)
      exact (hfixH ζ hζh).symm.trans h1
    subst hζeq
    obtain ⟨a, ha, hle⟩ := h.hid_shortcut ζ hγ c hc
      (Env.mem_reach.mpr ⟨ζ, Finset.mem_singleton_self ζ, htrans⟩)
    refine ⟨σ a, ?_, ?_⟩
    · exact Finset.mem_image.mpr ⟨⟨ζ, a⟩, ha, rfl⟩
    · exact lftLe_substLifetimes_map hle a c.longer rfl rfl (h.target_live ⟨ζ, a⟩ ha)

theorem collapse_elim_left {Γ_bc Γ_l : LftCtx} {Ω : Env}
    (h : Env.UpIsolated Γ_bc Γ_l Ω)
    {e g : Lifetime} {σ : Lifetime → Lifetime}
    (hg : g ∈ Γ_bc.live)
    (heq : BC.LftEq Γ_l (some e) (some g))
    (hmap : σ e = g) (hfix : ∀ x ≠ e, σ x = x)
    (heH : e ∉ Ω.hidden) (hgH : g ∉ Ω.hidden) :
    Env.UpIsolated Γ_bc (Γ_l.substLifetimes σ) (Ω.substLifetimes σ) := by
  obtain ⟨hhid, hanc⟩ := Env.hidden_anchors_substLifetimes σ Ω
  have hfixH : ∀ x ∈ Ω.hidden, σ x = x := fun x hx => hfix x fun h' => heH (h' ▸ hx)
  have hpreH : ∀ x, σ x ∈ Ω.hidden → x ∈ Ω.hidden := by
    intro x hx
    by_cases h' : x = e
    · subst h'; exact absurd (hmap ▸ hx) hgH
    · rwa [hfix x h'] at hx
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image_of_mem σ (h.target_live c₀ hc₀)
  · intro c hc y hy hle
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    have hcl_ne : c₀.longer ≠ e := fun h' => h.target_isolated c₀ hc₀ g hg (h' ▸ heq.1)
    have hσc : σ c₀.longer = c₀.longer := hfix c₀.longer hcl_ne
    have hcl' : σ c₀.longer ∈ (Γ_l.substLifetimes σ).live :=
      Finset.mem_image_of_mem σ (h.target_live c₀ hc₀)
    have hle_l : LftLe Γ_l (some (σ c₀.longer)) (some y) :=
      lftLe_collapse_inv hmap hfix heq hle (σ c₀.longer) y rfl rfl hcl'
    rw [hσc] at hle_l
    exact h.target_isolated c₀ hc₀ y hy hle_l
  · intro γ' hγ' c' hc' hr'
    rw [hhid] at hγ'
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hγ'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    have hγeq : σ γ = γ := hfixH γ hγ
    have hcsh_eq : σ c.shorter = c.shorter := by
      have h1 := List.mem_toFinset.mp (Env.reach_subset_hidden _ _ hr')
      rw [hhid] at h1
      obtain ⟨u, hu, he⟩ := List.mem_map.mp h1
      change σ u = σ c.shorter at he
      have hu' : σ c.shorter = u := he.symm.trans (hfixH u hu)
      exact hfixH c.shorter (hpreH c.shorter (hu'.symm ▸ hu))
    change σ c.shorter ∈ (Ω.substLifetimes σ).reach {σ γ} at hr'
    rw [hcsh_eq, Env.mem_reach, Env.Reaches.map_fixHidden hfixH hpreH hanc] at hr'
    obtain ⟨ζ, hζ, htrans⟩ := hr'
    have hζeq : ζ = γ := by
      have h1 : σ ζ = σ γ := Finset.mem_singleton.mp hζ
      rw [hγeq] at h1
      exact (hfixH ζ (hpreH ζ (h1.symm ▸ hγ))).symm.trans h1
    subst hζeq
    obtain ⟨a, ha, hle⟩ := h.hid_shortcut ζ hγ c hc
      (Env.mem_reach.mpr ⟨ζ, Finset.mem_singleton_self ζ, htrans⟩)
    exact ⟨σ a, Finset.mem_image.mpr ⟨⟨ζ, a⟩, ha, rfl⟩,
      lftLe_substLifetimes_map hle a c.longer rfl rfl (h.target_live ⟨ζ, a⟩ ha)⟩

theorem substLifetimes_inj {Γ_bc Γ_l : LftCtx} {Ω : Env}
    (h : Env.UpIsolated Γ_bc Γ_l Ω)
    {σ : Lifetime → Lifetime} (hinj : Function.Injective σ) :
    Env.UpIsolated (Γ_bc.substLifetimes σ) (Γ_l.substLifetimes σ) (Ω.substLifetimes σ) := by
  obtain ⟨hhid, hanc⟩ := Env.hidden_anchors_substLifetimes σ Ω
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    exact Finset.mem_image_of_mem σ (h.target_live c₀ hc₀)
  · intro c hc y' hy' hle
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hy'
    exact h.target_isolated c₀ hc₀ y hy
      (lftLe_substLifetimes_inj_inv hinj hle c₀.longer y rfl rfl)
  · intro γ' hγ' c' hc' hr'
    rw [hhid] at hγ'
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hγ'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    have hreq := Env.reach_map_injective hinj hhid hanc {γ}
    rw [Finset.image_singleton] at hreq
    change σ c.shorter ∈ (Ω.substLifetimes σ).reach {σ γ} at hr'
    rw [hreq] at hr'
    obtain ⟨η, hη, hηeq⟩ := Finset.mem_image.mp hr'
    obtain rfl := hinj hηeq
    obtain ⟨a, ha, hle⟩ := h.hid_shortcut γ hγ c hc hη
    exact ⟨σ a, Finset.mem_image.mpr ⟨⟨γ, a⟩, ha, rfl⟩,
      lftLe_substLifetimes_map hle a c.longer rfl rfl (h.target_live ⟨γ, a⟩ ha)⟩

theorem rename {Γ_bc Γ_l : LftCtx} {Ω : Env}
    (h : Env.UpIsolated Γ_bc Γ_l Ω)
    {ρ : Lifetime → Lifetime} (hinj : Function.Injective ρ)
    (hΓ : ∀ α ∈ Γ_l.lifetimes, ρ α = α) :
    Env.UpIsolated Γ_bc Γ_l (Ω.rename ρ) := by
  obtain ⟨hhid, hanc⟩ := Env.hidden_anchors_rename ρ Ω
  have hΓ_live : ∀ α ∈ Γ_l.live, ρ α = α := fun α hα => hΓ α (Finset.mem_union_left _ hα)
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    change ρ c₀.longer ∈ Γ_l.live
    rw [hΓ_live c₀.longer (h.target_live c₀ hc₀)]
    exact h.target_live c₀ hc₀
  · intro c hc y hy hle
    obtain ⟨c₀, hc₀, rfl⟩ := Finset.mem_image.mp hc
    change LftLe Γ_l (some (ρ c₀.longer)) (some y) at hle
    rw [hΓ_live c₀.longer (h.target_live c₀ hc₀)] at hle
    exact h.target_isolated c₀ hc₀ y hy hle
  · intro γ' hγ' c' hc' hr'
    rw [hhid] at hγ'
    obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hγ'
    obtain ⟨c, hc, rfl⟩ := Finset.mem_image.mp hc'
    have hreq := Env.reach_map_injective hinj hhid hanc {γ}
    rw [Finset.image_singleton] at hreq
    change ρ c.shorter ∈ (Ω.rename ρ).reach {ρ γ} at hr'
    rw [hreq] at hr'
    obtain ⟨η, hη, hηeq⟩ := Finset.mem_image.mp hr'
    obtain rfl := hinj hηeq
    obtain ⟨a, ha, hle⟩ := h.hid_shortcut γ hγ c hc hη
    refine ⟨ρ a, Finset.mem_image.mpr ⟨⟨γ, a⟩, ha, rfl⟩, ?_⟩
    change LftLe Γ_l (some (ρ a)) (some (ρ c.longer))
    rw [hΓ_live a (h.target_live ⟨γ, a⟩ ha), hΓ_live c.longer (h.target_live c hc)]
    exact hle

theorem preFold_kill {Γ_bc Γ_l : LftCtx} {Ω : Env}
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (h : Env.UpIsolated Γ_bc Γ_l Ω)
    {H : Finset Lifetime}
    (hH_live : H ⊆ Γ_bc.live) (hH_frz : H ∩ Γ_bc.frozen = ∅)
    (hH_unconstr : ∀ c ∈ Γ_bc.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H)
    (hno_eq : ∀ e ∈ Γ_l.live \ Γ_bc.live, ∀ g ∈ H,
      LftLe Γ_l (some e) (some g) → ¬ LftLe Γ_l (some g) (some e)) :
    let P := (Γ_l.live \ Γ_bc.live).filter (fun e => ∃ g ∈ H, LftLe Γ_l (some e) (some g))
    Env.UpIsolated Γ_bc (Γ_l.kill P) Ω := by
  intro P
  have hiso := (hcons.preFold_kill hH_live hH_frz hH_unconstr hno_eq).2.2.2.2
  refine ⟨fun c hc => (hiso c.longer (h.target_live c hc) (h.target_isolated c hc)).1,
    fun c hc => (hiso c.longer (h.target_live c hc) (h.target_isolated c hc)).2,
    fun β hβ c hc hr => ?_⟩
  obtain ⟨α, hα, hle⟩ := h.hid_shortcut β hβ c hc hr
  exact ⟨α, hα, hle.killSet_mono P⟩

theorem extendConstraints_isolated {Γ_bc Γ_l : LftCtx} {Ω : Env}
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (h : Env.UpIsolated Γ_bc Γ_l Ω)
    {C : Finset BC.LftConstraint}
    (hC_live : ∀ c ∈ C, c.shorter ∈ Γ_l.live ∧ c.longer ∈ Γ_l.live)
    (hC_iso : ∀ c ∈ C, ∀ y ∈ Γ_bc.live, ¬ LftLe Γ_l (some c.longer) (some y)) :
    Env.UpIsolated Γ_bc (Γ_l.extendConstraints C) Ω := by
  have hext := hcons.extendConstraints_isolated hC_live hC_iso
  have hsubC : Γ_l.constraints ⊆ (Γ_l.extendConstraints C).constraints :=
    fun d hd => (BC.LftCtx.mem_extendConstraints hC_live).mpr (.inl hd)
  refine ⟨fun c hc => hext.1.symm ▸ h.target_live c hc,
    fun c hc => hext.2.2.2 c.longer (h.target_live c hc) (h.target_isolated c hc),
    fun β hβ c hc hr => ?_⟩
  obtain ⟨α, hα, hle⟩ := h.hid_shortcut β hβ c hc hr
  exact ⟨α, hα, BC.LftLe.of_constraints_live hsubC hle α rfl (h.target_live ⟨β, α⟩ hα)⟩

theorem freeze {Γ_bc Γ_l : LftCtx} {Ω : Env} (h : Env.UpIsolated Γ_bc Γ_l Ω) :
    Env.UpIsolated Γ_bc.freeze Γ_l.freeze Ω :=
  of_live_constraints_eq (Γ_bc₁ := Γ_bc) (Γ_bc₂ := Γ_bc.freeze)
    (Γ_l₁ := Γ_l) (Γ_l₂ := Γ_l.freeze) rfl rfl rfl h

theorem of_freeze {Γ_bc Γ_l : LftCtx} {Ω : Env} (h : Env.UpIsolated Γ_bc.freeze Γ_l.freeze Ω) :
    Env.UpIsolated Γ_bc Γ_l Ω :=
  of_live_constraints_eq (Γ_bc₁ := Γ_bc.freeze) (Γ_bc₂ := Γ_bc)
    (Γ_l₁ := Γ_l.freeze) (Γ_l₂ := Γ_l) rfl rfl rfl h

theorem unfreezeTo {Γ_bc Γ_l : LftCtx} {Ω : Env} (F_bc F_l : Finset Lifetime)
    (h : Env.UpIsolated Γ_bc Γ_l Ω) :
    Env.UpIsolated (Γ_bc.unfreezeTo F_bc) (Γ_l.unfreezeTo F_l) Ω :=
  of_live_constraints_eq (Γ_bc₁ := Γ_bc) (Γ_bc₂ := Γ_bc.unfreezeTo F_bc)
    (Γ_l₁ := Γ_l) (Γ_l₂ := Γ_l.unfreezeTo F_l) rfl rfl rfl h

theorem unfreezeTo_return {Γ_bc Γ_l Γ_bc_end Γ_l' : LftCtx} {Ω' : Env}
    (hbc_le : Γ_bc_end.Le Γ_bc.freeze)
    (h : Env.UpIsolated Γ_bc_end Γ_l' Ω') :
    Env.UpIsolated Γ_bc (Γ_l'.unfreezeTo Γ_l.frozen) Ω' :=
  of_live_constraints_eq (Γ_bc₁ := Γ_bc_end) (Γ_bc₂ := Γ_bc)
    (Γ_l₁ := Γ_l') (Γ_l₂ := Γ_l'.unfreezeTo Γ_l.frozen)
    (BC.LftCtx.ConservativeExt.le_live_eq (Γ' := Γ_bc.freeze) hbc_le) rfl rfl h

theorem loop_widen {Γ_bc Γ_l Γ_bc_f : LftCtx} {Ω : Env}
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (h : Env.UpIsolated Γ_bc Γ_l Ω)
    (hLe : Γ_bc.Le Γ_bc_f) :
    let hlive : Γ_bc_f.live ⊆ Γ_l.live := (BC.LftCtx.ConservativeExt.le_live_eq hLe) ▸ hcons.live_sub
    Env.UpIsolated Γ_bc_f (Γ_l.loopWiden Γ_bc_f hlive) Ω := by
  intro hlive
  have hwid := hcons.loop_widen hLe
  refine ⟨fun c hc => h.target_live c hc,
    fun c hc => hwid.2.2 c.longer (h.target_live c hc) (h.target_isolated c hc),
    fun β hβ c hc hr => ?_⟩
  obtain ⟨α, hα, hle⟩ := h.hid_shortcut β hβ c hc hr
  exact ⟨α, hα, hwid.1.2.2 α c.longer hle⟩

/-! ### `Reorg-Fold`, `Reorg-Forget-MutableBorrow`, and `Reorg-Unfold` -/

theorem fold {Γ_bc Γ_l : LftCtx} {Ω Ω_w : Env} {γs : List Lifetime}
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (h : Env.UpIsolated Γ_bc Γ_l Ω)
    (hupWf : Env.UpWf Γ_l Ω)
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ_l.live)
    (hγ_live : γs.toFinset ⊆ Γ_bc.live)
    (hγ_noIn : ∀ c ∈ Γ_l.constraints, c.shorter ≠ c.longer → c.longer ∉ γs.toFinset)
    (hU_iso : ∀ c ∈ Γ_l.constraints, c.shorter ∈ γs.toFinset → c.longer ≠ c.shorter →
      ∀ y ∈ Γ_bc.live, ¬ LftLe Γ_l (some c.longer) (some y))
    (hh_mem : ∀ x, x ∈ Ω_w.hidden ↔ x ∈ Ω.hidden ∨ x ∈ γs)
    (ha_sub : ∀ p ∈ Ω_w.anchors, p ∈ Ω.anchors) :
    let U := Γ_l.constraints.filter (fun c => c.shorter ∈ γs.toFinset ∧ c.longer ≠ c.shorter)
    Env.UpIsolated (Γ_bc.kill γs.toFinset) (Γ_l.kill γs.toFinset) (Ω_w.withUp (Ω.upConstraints ∪ U)) := by
  intro U
  have hkill_live : ∀ x, x ∈ (Γ_l.kill γs.toFinset).live ↔ x ∈ Γ_l.live ∧ x ∉ γs.toFinset :=
    fun _ => BC.LftCtx.mem_kill_live_of_no_incoming hγ_noIn
  have htarget_live : ∀ c ∈ Ω.upConstraints ∪ U, c.longer ∈ (Γ_l.kill γs.toFinset).live := by
    intro c hc
    rcases Finset.mem_union.mp hc with hΩ | hU
    · exact (hkill_live _).mpr ⟨h.target_live c hΩ,
        fun hγ => h.target_isolated c hΩ c.longer (hγ_live hγ) .refl⟩
    · obtain ⟨hcm, _, hne⟩ := Finset.mem_filter.mp hU
      exact (hkill_live _).mpr ⟨(Γ_l.liveValid c hcm).2, hγ_noIn c hcm (Ne.symm hne)⟩
  refine ⟨htarget_live, ?_, ?_⟩
  · intro c hc y hy hle
    have hle_l : LftLe Γ_l (some c.longer) (some y) :=
      LftLe.killSet_live_inv hle (htarget_live c hc)
    have hybc : y ∈ Γ_bc.live := (Finset.mem_filter.mp hy).1
    rcases Finset.mem_union.mp hc with hΩ | hU
    · exact h.target_isolated c hΩ y hybc hle_l
    · obtain ⟨hcm, hcs, hne⟩ := Finset.mem_filter.mp hU
      exact hU_iso c hcm hcs hne y hybc hle_l
  · intro β hβ c hc hr
    have hrΩ : c.shorter ∈ Ω.reach {β} :=
      Env.reach_mono_of_anchors (Finset.Subset.refl _) ha_sub hr
    have hcsh_hid : c.shorter ∈ Ω.hidden := List.mem_toFinset.mp (Env.reach_subset_hidden Ω {β} hrΩ)
    have hc_old : c ∈ Ω.upConstraints := by
      rcases Finset.mem_union.mp hc with hΩ | hU
      · exact hΩ
      · obtain ⟨_, hcs, _⟩ := Finset.mem_filter.mp hU
        exact absurd (hcons.live_sub (hγ_live hcs)) (hX c.shorter hcsh_hid)
    rcases (hh_mem β).mp hβ with hβ_old | hβγ
    · obtain ⟨α, hα, hle⟩ := h.hid_shortcut β hβ_old c hc_old hrΩ
      exact ⟨α, Finset.mem_union_left _ hα, hle.killSet_mono γs.toFinset⟩
    · have hβ_live : β ∈ Γ_l.live := hcons.live_sub (hγ_live (List.mem_toFinset.mpr hβγ))
      have hle_β : LftLe Γ_l (some β) (some c.longer) := hupWf.2.2 β hβ_live c hc_old hrΩ
      have hne_β : β ≠ c.longer := fun he =>
        h.target_isolated c hc_old β (hγ_live (List.mem_toFinset.mpr hβγ)) (he ▸ .refl)
      obtain ⟨α, hβα, hαne, hαc⟩ := lftLe_first_nontrivial hle_β β c.longer rfl rfl hβ_live hne_β
      have hβαU : (⟨β, α⟩ : BC.LftConstraint) ∈ U :=
        Finset.mem_filter.mpr ⟨hβα, List.mem_toFinset.mpr hβγ, hαne⟩
      exact ⟨α, Finset.mem_union_right _ hβαU, hαc.killSet_mono γs.toFinset⟩

theorem forgetMutBorrow {Γ_bc Γ_l : LftCtx} {Ω Ω_w : Env} {β_a : Lifetime} {H : Finset Lifetime}
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (h : Env.UpIsolated Γ_bc Γ_l Ω)
    (hupWf : Env.UpWf Γ_l Ω)
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ_l.live)
    (hH_live : H ⊆ Γ_bc.live)
    (hH_frz : H ∩ Γ_bc.frozen = ∅)
    (hH_unconstr : ∀ c ∈ Γ_bc.constraints, c.shorter ≠ c.longer → c.shorter ∉ H ∧ c.longer ∉ H)
    (hβ_live : β_a ∈ Γ_l.live) (hβH : β_a ∉ H)
    (hH_noIn : ∀ c ∈ Γ_l.constraints, c.shorter ≠ c.longer → c.longer ∉ H)
    (hU_iso : ∀ c ∈ Γ_l.constraints, c.shorter ∈ H → c.longer ≠ c.shorter →
      ∀ y ∈ Γ_bc.live, ¬ LftLe Γ_l (some c.longer) (some y))
    (hh_mem : ∀ x, x ∈ Ω_w.hidden ↔ x ∈ Ω.hidden ∨ x ∈ H)
    (ha_new : ∀ p ∈ Ω_w.anchors, p ∈ Ω.anchors ∨ (p.1 = β_a ∧ p.2 ∈ H)) :
    let U := Γ_l.constraints.filter (fun c => c.shorter ∈ H ∧ c.longer ≠ c.shorter)
    let C := U.image (fun c => (⟨β_a, c.longer⟩ : BC.LftConstraint))
    Env.UpIsolated (Γ_bc.kill H) ((Γ_l.kill H).extendConstraints C)
      (Ω_w.withUp (Ω.upConstraints ∪ U)) := by
  intro U C
  have hkill_live : ∀ x, x ∈ (Γ_l.kill H).live ↔ x ∈ Γ_l.live ∧ x ∉ H :=
    fun _ => BC.LftCtx.mem_kill_live_of_no_incoming hH_noIn
  have hno_H : BC.NoOutliveFrozen Γ_bc H := by
    intro α hα
    refine Finset.mem_filter.mpr ⟨Γ_bc.frozenLive hα, ?_⟩
    rintro ⟨γ, hγH, hle⟩
    have key : ∀ {a b}, LftLe Γ_bc a b → ∀ g ∈ H, b = some g → a = some g ∨ LftDead Γ_bc a := by
      intro a b hle'
      induction hle' with
      | refl he => intro g _ hb; exact .inl (he.trans hb)
      | @assum a₁ b₁ hc =>
          intro g hg hb
          cases hb
          by_cases hne : a₁ = b₁
          · exact .inl (congrArg some hne)
          · exact absurd hg (hH_unconstr ⟨a₁, b₁⟩ hc hne).2
      | trans h₁ _ ih₁ ih₂ =>
          intro g hg hb
          rcases ih₂ g hg hb with hm | hd
          · exact ih₁ g hg hm
          · exact .inr (hd.leDead h₁)
      | deadLe hd => intro _ _ _; exact .inr hd
    rcases key hle γ hγH rfl with he | hd
    · cases he
      exact Finset.notMem_empty α (hH_frz ▸ Finset.mem_inter.mpr ⟨hγH, hα⟩)
    · exact absurd (Γ_bc.frozenLive hα) (LftDead.not_live hd)
  have hH_filt : H.filter (· ∈ Γ_bc.live) = H := Finset.filter_true_of_mem fun x hx => hH_live hx
  have hcons_kill : BC.LftCtx.ConservativeExt (Γ_bc.kill H) (Γ_l.kill H) := by
    have hk := hcons.kill hno_H
    rwa [hH_filt] at hk
  have htarget_live_kill : ∀ c ∈ Ω.upConstraints ∪ U, c.longer ∈ (Γ_l.kill H).live := by
    intro c hc
    rcases Finset.mem_union.mp hc with hΩ | hU
    · exact (hkill_live _).mpr ⟨h.target_live c hΩ,
        fun hγ => h.target_isolated c hΩ c.longer (hH_live hγ) .refl⟩
    · obtain ⟨hcm, _, hne⟩ := Finset.mem_filter.mp hU
      exact (hkill_live _).mpr ⟨(Γ_l.liveValid c hcm).2, hH_noIn c hcm (Ne.symm hne)⟩
  have htarget_iso_kill : ∀ c ∈ Ω.upConstraints ∪ U, ∀ y ∈ (Γ_bc.kill H).live,
      ¬ LftLe (Γ_l.kill H) (some c.longer) (some y) := by
    intro c hc y hy hle
    have hle_l := LftLe.killSet_live_inv hle (htarget_live_kill c hc)
    have hybc : y ∈ Γ_bc.live := (Finset.mem_filter.mp hy).1
    rcases Finset.mem_union.mp hc with hΩ | hU
    · exact h.target_isolated c hΩ y hybc hle_l
    · obtain ⟨hcm, hcs, hne⟩ := Finset.mem_filter.mp hU
      exact hU_iso c hcm hcs hne y hybc hle_l
  have hClive : ∀ c ∈ C, c.shorter ∈ (Γ_l.kill H).live ∧ c.longer ∈ (Γ_l.kill H).live := by
    intro c hc
    obtain ⟨d, hdU, rfl⟩ := Finset.mem_image.mp hc
    exact ⟨(hkill_live _).mpr ⟨hβ_live, hβH⟩, htarget_live_kill d (Finset.mem_union_right _ hdU)⟩
  have hCiso : ∀ c ∈ C, ∀ y ∈ (Γ_bc.kill H).live,
      ¬ LftLe (Γ_l.kill H) (some c.longer) (some y) := by
    intro c hc y hy
    obtain ⟨d, hdU, rfl⟩ := Finset.mem_image.mp hc
    exact htarget_iso_kill d (Finset.mem_union_right _ hdU) y hy
  have hstep1 : Env.UpIsolated (Γ_bc.kill H) (Γ_l.kill H) (Ω_w.withUp (Ω.upConstraints ∪ U)) := by
    refine ⟨htarget_live_kill, htarget_iso_kill, fun γ hγ c hc hr => ?_⟩
    have hβ_not_w : β_a ∉ Ω_w.hidden := fun hβw => by
      rcases (hh_mem β_a).mp hβw with hβΩ | hβH'
      · exact hX β_a hβΩ hβ_live
      · exact hβH hβH'
    obtain ⟨γ', hγ', htrans⟩ := Env.mem_reach.mp hr
    rw [Finset.mem_singleton.mp hγ'] at htrans
    have htrans_Ω : ∀ {a b}, Relation.TransGen (Env.AnchorStep Ω_w) a b → a ≠ β_a →
        Relation.TransGen (Env.AnchorStep Ω) a b := by
      intro a b ht
      induction ht with
      | @single b' hs =>
          intro ha
          rcases ha_new _ hs.1 with hΩ | ⟨haβ, -⟩
          · exact .single (Env.anchorStep_iff.mpr hΩ)
          · exact absurd haβ ha
      | @tail m b' hab hs ih =>
          intro ha
          have hm_hid : m ∈ Ω_w.hidden := by
            cases hab with
            | single h1 => exact h1.2
            | tail _ h1 => exact h1.2
          have hm_ne : m ≠ β_a := fun he => hβ_not_w (he ▸ hm_hid)
          rcases ha_new _ hs.1 with hΩ | ⟨hmβ, -⟩
          · exact .tail (ih ha) (Env.anchorStep_iff.mpr hΩ)
          · exact absurd hmβ hm_ne
    have hγ_ne : γ ≠ β_a := fun he => hβ_not_w (he ▸ hγ)
    have hrΩ : c.shorter ∈ Ω.reach {γ} :=
      Env.mem_reach.mpr ⟨γ, Finset.mem_singleton_self γ, htrans_Ω htrans hγ_ne⟩
    have hcsh_hid : c.shorter ∈ Ω.hidden := List.mem_toFinset.mp (Env.reach_subset_hidden Ω {γ} hrΩ)
    have hc_old : c ∈ Ω.upConstraints := by
      rcases Finset.mem_union.mp hc with hΩ | hU
      · exact hΩ
      · obtain ⟨_, hcs, _⟩ := Finset.mem_filter.mp hU
        exact absurd (hcons.live_sub (hH_live hcs)) (hX c.shorter hcsh_hid)
    rcases (hh_mem γ).mp hγ with hγ_old | hγH
    · obtain ⟨α, hα, hle⟩ := h.hid_shortcut γ hγ_old c hc_old hrΩ
      exact ⟨α, Finset.mem_union_left _ hα, hle.killSet_mono H⟩
    · have hγ_live : γ ∈ Γ_l.live := hcons.live_sub (hH_live hγH)
      have hle_γ : LftLe Γ_l (some γ) (some c.longer) := hupWf.2.2 γ hγ_live c hc_old hrΩ
      have hne_γ : γ ≠ c.longer := fun he =>
        h.target_isolated c hc_old γ (hH_live hγH) (he ▸ .refl)
      obtain ⟨α, hγα, hαne, hαc⟩ := lftLe_first_nontrivial hle_γ γ c.longer rfl rfl hγ_live hne_γ
      have hγαU : (⟨γ, α⟩ : BC.LftConstraint) ∈ U := Finset.mem_filter.mpr ⟨hγα, hγH, hαne⟩
      exact ⟨α, Finset.mem_union_right _ hγαU, hαc.killSet_mono H⟩
  exact hstep1.extendConstraints_isolated hcons_kill hClive hCiso

theorem unfold {Γ_bc Γ_l : LftCtx} {Ω_ρ Ω_w : Env} {γs : List Lifetime}
    (hcons : BC.LftCtx.ConservativeExt Γ_bc Γ_l)
    (h : Env.UpIsolated Γ_bc Γ_l Ω_ρ)
    (hfresh : ∀ γ ∈ γs, γ ∉ Γ_l.live)
    (hh_sub : ∀ x ∈ Ω_w.hidden, x ∈ Ω_ρ.hidden)
    (hγ_nh : ∀ γ ∈ γs, γ ∉ Ω_w.hidden)
    (ha_sub : ∀ p ∈ Ω_w.anchors, p ∈ Ω_ρ.anchors) :
    let U := Ω_ρ.upConstraints.filter (fun c => c.shorter ∈ γs.toFinset)
    Env.UpIsolated (Γ_bc.extend γs []) (extendUp Γ_l γs U)
      (Ω_w.withUp (Ω_ρ.upConstraints \ U)) := by
  intro U
  have hU_sh : ∀ c ∈ U, c.shorter ∈ γs := fun c hc =>
    List.mem_toFinset.mp (Finset.mem_filter.mp hc).2
  have hU_lg : ∀ c ∈ U, c.longer ∈ Γ_l.live ∧ ∀ y ∈ Γ_bc.live, ¬ LftLe Γ_l (some c.longer) (some y) :=
    fun c hc => ⟨h.target_live c (Finset.mem_filter.mp hc).1,
      h.target_isolated c (Finset.mem_filter.mp hc).1⟩
  have hext := hcons.extend_up hfresh hU_sh hU_lg
  have hU_live : ∀ c ∈ U, c.shorter ∈ γs.toFinset ∧ c.longer ∈ Γ_l.live :=
    fun c hc => ⟨(Finset.mem_filter.mp hc).2, (hU_lg c hc).1⟩
  have hsubC : Γ_l.constraints ⊆ (extendUp Γ_l γs U).constraints :=
    fun d hd => (mem_extendUp_constraints hU_live).mpr (.inl hd)
  refine ⟨?_, ?_, ?_⟩
  · intro c hc
    have hcρ : c ∈ Ω_ρ.upConstraints := (Finset.mem_sdiff.mp hc).1
    change c.longer ∈ (extendUp Γ_l γs U).live
    rw [extendUp_live hU_live]
    exact Finset.mem_union_left _ (h.target_live c hcρ)
  · intro c hc y hy
    have hcρ : c ∈ Ω_ρ.upConstraints := (Finset.mem_sdiff.mp hc).1
    exact hext.2.2.2 c.longer (h.target_live c hcρ) (h.target_isolated c hcρ) y hy
  · intro β hβ c hc hr
    have hcρ : c ∈ Ω_ρ.upConstraints := (Finset.mem_sdiff.mp hc).1
    have hrρ : c.shorter ∈ Ω_ρ.reach {β} :=
      Env.reach_mono_of_anchors (Finset.Subset.refl _) ha_sub hr
    obtain ⟨α, hβα, hle⟩ := h.hid_shortcut β (hh_sub β hβ) c hcρ hrρ
    refine ⟨α, Finset.mem_sdiff.mpr ⟨hβα, fun hU' => ?_⟩,
      BC.LftLe.of_constraints_live hsubC hle α rfl (h.target_live ⟨β, α⟩ hβα)⟩
    exact hγ_nh β (List.mem_toFinset.mp (Finset.mem_filter.mp hU').2) hβ

/-! ### Structural environment operations -/

theorem envWrite {Γ_bc Γ_l : LftCtx} {Ω Ω' : Env} {π : Path} {new : Value}
    (h : Env.UpIsolated Γ_bc Γ_l Ω)
    (hw : EnvWrite Ω π new Ω')
    (hh : ∀ x ∈ Ω'.hidden, x ∈ Ω.hidden)
    (ha : ∀ p ∈ Ω'.anchors, p ∈ Ω.anchors) :
    Env.UpIsolated Γ_bc Γ_l Ω' := by
  cases hw with
  | base _ _ hΩ' =>
      subst hΩ'
      exact h.of_anchors_hidden (Env.upConstraints_update ..) hh ha

theorem envSubtype {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ_bc Γ_l : LftCtx} {Ω Ω' : Env}
    (h : Env.UpIsolated Γ_bc Γ_l Ω)
    (hsub : EnvSubtype D Δ Γ_l Ω Ω') :
    Env.UpIsolated Γ_bc Γ_l Ω' := by
  obtain ⟨hh, ha⟩ := envSubtype_hidden_anchors_eq hsub
  exact h.of_anchors_hidden hsub.2 (fun _ hx => hh ▸ hx) (fun _ hp => ha ▸ hp)

theorem expand {Γ_bc Γ_l : LftCtx} {Ω Ω' : Env} {s : SymbolicId} {b : Bool}
    (h : Env.UpIsolated Γ_bc Γ_l Ω) (hexp : Env.Expand s b Ω Ω') :
    Env.UpIsolated Γ_bc Γ_l Ω' := by
  have hfolds := env_expand_folds_eq hexp
  have hh : Ω'.hidden = Ω.hidden := by rw [Env.hidden_eq_folds, Env.hidden_eq_folds, hfolds]
  have ha : Ω'.anchors = Ω.anchors := by simp only [Env.anchors, hfolds]
  exact h.of_anchors_hidden hexp.2 (fun _ hx => hh ▸ hx) (fun _ hp => ha ▸ hp)

theorem expandFn {Γ_bc Γ_l : LftCtx} {Ω : Env} {s : SymbolicId} {b : Bool}
    (h : Env.UpIsolated Γ_bc Γ_l Ω)
    (hfolds : (Ω.expandFn s b).folds = Ω.folds) :
    Env.UpIsolated Γ_bc Γ_l (Ω.expandFn s b) := by
  have hh : (Ω.expandFn s b).hidden = Ω.hidden := by
    rw [Env.hidden_eq_folds, Env.hidden_eq_folds, hfolds]
  have ha : (Ω.expandFn s b).anchors = Ω.anchors := by simp only [Env.anchors, hfolds]
  exact h.of_anchors_hidden rfl (fun _ hx => hh ▸ hx) (fun _ hp => ha ▸ hp)

theorem consAnon_of_hidden_nil {Γ_bc Γ_l : LftCtx} {Ω : Env} {v : Value}
    (h : Env.UpIsolated Γ_bc Γ_l Ω) (hv : v.hidden = []) :
    Env.UpIsolated Γ_bc Γ_l (Env.consAnon v Ω) := by
  have hh : (Env.consAnon v Ω).hidden = Ω.hidden := by
    simp [Env.hidden, Env.bindings_consAnon, hv]
  have ha : ∀ p ∈ (Env.consAnon v Ω).anchors, p ∈ Ω.anchors := by
    intro p hp
    simp only [Env.anchors, Env.folds, Env.bindings_consAnon, List.flatMap_cons,
      List.flatMap_append, List.mem_append] at hp
    rcases hp with hpv | hpΩ
    · obtain ⟨f, hf, hpf⟩ := List.mem_flatMap.mp hpv
      have hη : p.2 ∈ v.hidden := by
        rw [Value.hidden_eq_folds]
        exact List.mem_flatMap.mpr ⟨f, hf, (mem_foldAnchors.mp hpf).2⟩
      rw [hv] at hη
      cases hη
    · exact hpΩ
  exact h.of_anchors_hidden rfl (fun _ hx => hh ▸ hx) ha

theorem consAnon_disjoint {Γ_bc Γ_l : LftCtx} {Ω : Env} {v : Value}
    (h : Env.UpIsolated Γ_bc Γ_l Ω) (hup : Env.UpWf Γ_l Ω)
    (hdisj : ∀ x ∈ v.hidden, x ∉ Ω.hidden)
    (hnoStart : ∀ p ∈ Ω.anchors, p.1 ∉ v.hidden) :
    Env.UpIsolated Γ_bc Γ_l (Env.consAnon v Ω) := by
  refine ⟨h.target_live, h.target_isolated, fun β hβ c hc hr => ?_⟩
  have hvhid : ∀ a b, (a, b) ∈ v.folds.flatMap foldAnchors → b ∈ v.hidden := by
    intro a b hab
    obtain ⟨f, hf, hpf⟩ := List.mem_flatMap.mp hab
    rw [Value.hidden_eq_folds]
    exact List.mem_flatMap.mpr ⟨f, hf, (mem_foldAnchors.mp hpf).2⟩
  have hcsh : c.shorter ∈ Ω.hidden := List.mem_toFinset.mp (hup.1 c hc).1
  obtain ⟨β', hβ', ht⟩ := Env.mem_reach.mp hr
  rw [Finset.mem_singleton.mp hβ'] at ht
  have hstep : ∀ {a b}, Relation.TransGen (Env.AnchorStep (Env.consAnon v Ω)) a b →
      b ∈ Ω.hidden → a ∉ v.hidden ∧ Relation.TransGen (Env.AnchorStep Ω) a b := by
    intro a b htr
    induction htr with
    | @single b' hs =>
        intro hb
        have ha := hs.1
        simp only [Env.anchors, Env.folds, Env.bindings_consAnon, List.flatMap_cons,
          List.flatMap_append, List.mem_append] at ha
        rcases ha with hv | hΩ
        · exact absurd hb (hdisj _ (hvhid _ _ hv))
        · exact ⟨hnoStart _ hΩ, .single ⟨hΩ, hb⟩⟩
    | @tail m b' hab hs ih =>
        intro hb
        have ha := hs.1
        simp only [Env.anchors, Env.folds, Env.bindings_consAnon, List.flatMap_cons,
          List.flatMap_append, List.mem_append] at ha
        rcases ha with hv | hΩ
        · exact absurd hb (hdisj _ (hvhid _ _ hv))
        · have hm_not_v : m ∉ v.hidden := hnoStart _ hΩ
          have hmh : m ∈ (Env.consAnon v Ω).hidden := by
            cases hab with
            | single h1 => exact h1.2
            | tail _ h1 => exact h1.2
          simp only [Env.hidden, Env.bindings_consAnon, List.flatMap_cons, List.mem_append] at hmh
          obtain ⟨ha_nv, htr'⟩ := ih (hmh.resolve_left hm_not_v)
          exact ⟨ha_nv, .tail htr' ⟨hΩ, hb⟩⟩
  obtain ⟨hβ_nv, htΩ⟩ := hstep ht hcsh
  simp only [Env.hidden, Env.bindings_consAnon, List.flatMap_cons, List.mem_append] at hβ
  exact h.hid_shortcut β (hβ.resolve_left hβ_nv) c hc
    (Env.mem_reach.mpr ⟨β, Finset.mem_singleton_self β, htΩ⟩)

theorem pushAnon_of_hidden_nil {Γ_bc Γ_l : LftCtx} {Ω : Env} {v : Value}
    (h : Env.UpIsolated Γ_bc Γ_l Ω) (hv : v.hidden = []) :
    Env.UpIsolated Γ_bc Γ_l (Ω.pushAnon v) :=
  h.consAnon_of_hidden_nil hv

theorem pushAnon_disjoint {Γ_bc Γ_l : LftCtx} {Ω : Env} {v : Value}
    (h : Env.UpIsolated Γ_bc Γ_l Ω) (hup : Env.UpWf Γ_l Ω)
    (hdisj : ∀ x ∈ v.hidden, x ∉ Ω.hidden)
    (hnoStart : ∀ p ∈ Ω.anchors, p.1 ∉ v.hidden) :
    Env.UpIsolated Γ_bc Γ_l (Ω.pushAnon v) :=
  h.consAnon_disjoint hup hdisj hnoStart

theorem popAnon {Γ_bc Γ_l : LftCtx} {Ω : Env} {v : Value}
    (h : Env.UpIsolated Γ_bc Γ_l (Env.consAnon v Ω)) :
    Env.UpIsolated Γ_bc Γ_l Ω :=
  h.of_anchors_hidden rfl
    (fun _ hx => by
      simp only [Env.hidden, Env.bindings_consAnon, List.flatMap_cons, List.mem_append]
      exact .inr hx)
    (fun _ hp => by
      simp only [Env.anchors, Env.folds, Env.bindings_consAnon, List.flatMap_cons,
        List.flatMap_append, List.mem_append]
      exact .inr hp)

theorem pushFrame {Γ_bc Γ_l : LftCtx} {Ω : Env} (h : Env.UpIsolated Γ_bc Γ_l Ω) :
    Env.UpIsolated Γ_bc Γ_l Ω.pushFrame :=
  h.of_anchors_hidden rfl (fun _ hx => hx) (fun _ hp => hp)

theorem popFrame {Γ_bc Γ_l : LftCtx} {Ω : Env} (h : Env.UpIsolated Γ_bc Γ_l Ω) :
    Env.UpIsolated Γ_bc Γ_l Ω.popFrame := by
  have hval := popFrame_values_eq Ω
  have hhid : Ω.popFrame.hidden = Ω.hidden := by
    have hf : ∀ E : Env, E.hidden = (E.bindings.map Prod.snd).flatMap Value.hidden := fun E => by
      simp only [Env.hidden, List.flatMap_map]
    rw [hf, hf, hval]
  have hanc : Ω.popFrame.anchors = Ω.anchors := by
    have hf : ∀ E : Env, E.anchors = ((E.bindings.map Prod.snd).flatMap Value.folds).flatMap
        foldAnchors := fun E => by
      simp only [Env.anchors, Env.folds, List.flatMap_map]
    rw [hf, hf, hval]
  exact h.of_anchors_hidden rfl (fun _ hx => hhid ▸ hx) (fun _ hp => hanc ▸ hp)

theorem pushCallFrame {Γ_bc Γ_l : LftCtx} {Ω_c Ω : Env}
    (h : Env.UpIsolated Γ_bc Γ_l Ω)
    (hUc : Ω_c.upConstraints = ∅)
    (hup : Env.UpWf Γ_l Ω)
    (hdisj : ∀ x ∈ Ω_c.hidden, x ∉ Ω.hidden)
    (hnoStart : ∀ p ∈ Ω.anchors, p.1 ∉ Ω_c.hidden) :
    Env.UpIsolated Γ_bc Γ_l (Ω_c.pushCallFrame Ω) := by
  have hup_eq : (Ω_c.pushCallFrame Ω).upConstraints = Ω.upConstraints := by
    simp [Env.pushCallFrame, hUc]
  have hbinds : (Ω_c.pushCallFrame Ω).bindings = Ω_c.bindings ++ Ω.bindings := by
    simp [Env.pushCallFrame, Env.bindings]
  refine ⟨fun c hc => h.target_live c (hup_eq ▸ hc),
    fun c hc => h.target_isolated c (hup_eq ▸ hc),
    fun β hβ c hc hr => ?_⟩
  rw [hup_eq] at hc ⊢
  have hcsh : c.shorter ∈ Ω.hidden := List.mem_toFinset.mp (hup.1 c hc).1
  obtain ⟨β', hβ', ht⟩ := Env.mem_reach.mp hr
  rw [Finset.mem_singleton.mp hβ'] at ht
  have hstep : ∀ {a b}, Relation.TransGen (Env.AnchorStep (Ω_c.pushCallFrame Ω)) a b →
      b ∈ Ω.hidden → a ∉ Ω_c.hidden ∧ Relation.TransGen (Env.AnchorStep Ω) a b := by
    intro a b htr
    induction htr with
    | @single b' hs =>
        intro hb
        have ha := hs.1
        simp only [Env.anchors, Env.folds, hbinds, List.flatMap_append, List.mem_append] at ha
        rcases ha with hc' | hΩ
        · exact absurd hb (hdisj _ (Env.mem_hidden_of_mem_anchors hc'))
        · exact ⟨hnoStart _ hΩ, .single ⟨hΩ, hb⟩⟩
    | @tail m b' hab hs ih =>
        intro hb
        have ha := hs.1
        simp only [Env.anchors, Env.folds, hbinds, List.flatMap_append, List.mem_append] at ha
        rcases ha with hc' | hΩ
        · exact absurd hb (hdisj _ (Env.mem_hidden_of_mem_anchors hc'))
        · have hm_not_c : m ∉ Ω_c.hidden := hnoStart _ hΩ
          have hmh : m ∈ (Ω_c.pushCallFrame Ω).hidden := by
            cases hab with
            | single h1 => exact h1.2
            | tail _ h1 => exact h1.2
          simp only [Env.hidden, hbinds, List.flatMap_append, List.mem_append] at hmh
          obtain ⟨ha_nc, htr'⟩ := ih (hmh.resolve_left hm_not_c)
          exact ⟨ha_nc, .tail htr' ⟨hΩ, hb⟩⟩
  obtain ⟨hβ_nc, htΩ⟩ := hstep ht hcsh
  simp only [Env.hidden, hbinds, List.flatMap_append, List.mem_append] at hβ
  exact h.hid_shortcut β (hβ.resolve_left hβ_nc) c hc
    (Env.mem_reach.mpr ⟨β, Finset.mem_singleton_self β, htΩ⟩)

/-! ### Helper discharge lemmas -/

/-- Discharge `hup_live`: every upward target is live in `Γ_l`. -/
theorem hup_live {Γ_bc Γ_l : LftCtx} {Ω : Env} (h : Env.UpIsolated Γ_bc Γ_l Ω) :
    ∀ c ∈ Ω.upConstraints, c.longer ∈ Γ_l.live :=
  h.target_live

/-- Discharge `hup_r'`: no lifetime above an upward target occurs in a `Γ_bc`-valid BC env. -/
theorem hup_r' {Γ_bc Γ_l : LftCtx} {Ω : Env} (h : Env.UpIsolated Γ_bc Γ_l Ω)
    {Ω_bc : BC.Env} (hvalid : BC.Env.ValidLifetimes Γ_bc Ω_bc) :
    ∀ c ∈ Ω.upConstraints, ∀ β, LftLe Γ_l (some c.longer) (some β) →
      ∀ x τ, (x, τ) ∈ Ω_bc.bindings → β ∉ τ.lifetimes := by
  intro c hc β hle x τ hm hβ
  have hβ_live : β ∈ Γ_bc.live := BC.Ty.allValidLifetimes_iff_lifetimes.mp (hvalid x τ hm) β hβ
  exact h.target_isolated c hc β hβ_live hle

/-- Discharge `hupγ`: no upward target belongs to a subset `H ⊆ Γ_bc.live`. -/
theorem hupγ {Γ_bc Γ_l : LftCtx} {Ω : Env} (h : Env.UpIsolated Γ_bc Γ_l Ω)
    {H : Finset Lifetime} (hH : H ⊆ Γ_bc.live) :
    ∀ c ∈ Ω.upConstraints, c.longer ∉ H :=
  fun c hc hm => h.target_isolated c hc c.longer (hH hm) .refl

/-- Discharge `hup_add` (left disjunct of `Env.UpWf.addConstraint`) for `u ∈ Γ_bc.live`. -/
theorem hup_add {Γ_bc Γ_l : LftCtx} {Ω : Env} (h : Env.UpIsolated Γ_bc Γ_l Ω)
    {u : Lifetime} (hu : u ∈ Γ_bc.live) :
    ∀ c ∈ Ω.upConstraints, ¬ LftLe Γ_l (some c.longer) (some u) :=
  fun c hc => h.target_isolated c hc u hu

/-- Discharge `Env.UpWf.unfold`'s `hreach_γ` premise from `Env.UpIsolated`. -/
theorem hreach_γ {Γ_bc Γ_l : LftCtx} {Ω_ρ Ω_w : Env} {γs : List Lifetime}
    (h : Env.UpIsolated Γ_bc Γ_l Ω_ρ) (hup : Env.UpWf Γ_l Ω_ρ)
    (hγ_hid : ∀ γ ∈ γs, γ ∈ Ω_ρ.hidden) (ha_sub : ∀ p ∈ Ω_w.anchors, p ∈ Ω_ρ.anchors) :
    ∀ γ ∈ γs, ∀ c ∈ Ω_ρ.upConstraints \
      (Ω_ρ.upConstraints.filter fun c => c.shorter ∈ γs.toFinset),
      c.shorter ∈ Ω_w.reach {γ} →
      LftLe (extendUp Γ_l γs (Ω_ρ.upConstraints.filter fun c => c.shorter ∈ γs.toFinset))
        (some γ) (some c.longer) :=
  h.hid_shortcut.hreach_γ hup hγ_hid ha_sub

/-- Discharge `unfold_plain_sim_fit`'s `hup_υ` premise when every visible field lifetime lies in
    `Γ_bc.live ∪ Ω.hidden` (with `Ω.hidden` disjoint from `Γ_l.live`). -/
theorem hup_υ {Γ_bc Γ_l : LftCtx} {Ω : Env} (h : Env.UpIsolated Γ_bc Γ_l Ω)
    (hX : ∀ a ∈ Ω.hidden, a ∉ Γ_l.live)
    {υs : List Value}
    (hυ_valid : ∀ υ ∈ υs, ∀ a ∈ υ.toBC.lifetimes, a ∈ Γ_bc.live ∨ a ∈ Ω.hidden) :
    ∀ c ∈ Ω.upConstraints, ∀ β, LftLe Γ_l (some c.longer) (some β) →
      ∀ υ ∈ υs, β ∉ υ.toBC.lifetimes := by
  intro c hc β hle υ hυ hβ
  have hβ_l : β ∈ Γ_l.live := hle.live (h.target_live c hc)
  rcases hυ_valid υ hυ β hβ with hβ_bc | hβ_hid
  · exact h.target_isolated c hc β hβ_bc hle
  · exact hX β hβ_hid hβ_l

end Env.UpIsolated

end BorrowCheck.LLBCA

end
