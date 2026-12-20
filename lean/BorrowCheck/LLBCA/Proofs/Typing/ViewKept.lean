module

public import BorrowCheck.LLBCA.Proofs.Typing.MbOrigin
public import BorrowCheck.BC.Proofs.EndableSubst

@[expose] public section

/-!
# View-creation tracking across value subtyping transport

Tracks that every mutable borrow with live view `some a` in the target of `transportSubtypeBackward`
is either kept from the source (with preserved hiding ancestors, forgettable blockers, and
unreserved reserved loans), lies inside a forgettable blocker or unreserved reserved loan, or lies
on an open path whose enclosing BC views all contain `a` (`Value.InOpenBC`).
-/

namespace BorrowCheck.LLBCA

open MbOrigin InvisibleBorrowsAt

/-- A strict prefix of `P` reads, in `v`, an unreserved reserved loan (`res = false`). -/
def Value.ResFalseAlong (v : Value) (P : PathElems) : Prop :=
  ∃ Q e R u r, P = Q ++ e :: R ∧ Read v Q u ∧ u.resLoanFlag = some (r, false)

theorem Value.resFalseAlong_cons {v c : Value} {e : PathElem} {P : PathElems}
    (hc : v.childAt e = some c) :
    v.ResFalseAlong (e :: P) ↔ (∃ r, v.resLoanFlag = some (r, false)) ∨ c.ResFalseAlong P := by
  constructor
  · rintro ⟨Q, e', R, u, r, hP, hu, hf⟩
    cases Q with
    | nil =>
        cases Read.det hu (.base rfl rfl)
        exact .inl ⟨r, hf⟩
    | cons q Q =>
        simp only [List.cons_append, List.cons.injEq] at hP
        obtain ⟨rfl, rfl⟩ := hP
        obtain ⟨d, hd, hdu⟩ := Read.cons_iff.mp hu
        rw [hc] at hd
        cases hd
        exact .inr ⟨Q, e', R, u, r, rfl, hdu, hf⟩
  · rintro (⟨r, hf⟩ | ⟨Q, e', R, u, r, rfl, hu, hf⟩)
    · exact ⟨[], e, P, v, r, rfl, .base rfl rfl, hf⟩
    · exact ⟨e :: Q, e', R, u, r, rfl, Read.cons_iff.mpr ⟨c, hc, hu⟩, hf⟩

/-- `v.InOpenBC a P`: `P` descends through transparent visible nodes, activated reserved nodes, or
    folded ADTs without existentials/anchors (`ηs = []`, `ζ = none`), with `a ∈ u.toBC.lifetimes`
    at every non-visible node `u` along `P`. -/
def Value.InOpenBC (a : Lifetime) : Value → PathElems → Prop
  | _, [] => True
  | .tuple vs, .field k :: P =>
      match vs[k]? with
      | some c => c.InOpenBC a P
      | none => False
  | .mutBorrow _ _ _ _ _ c, .deref :: P => c.InOpenBC a P
  | .fakeMutLoan _ c, .loan :: P => c.InOpenBC a P
  | .shrLoan _ _ _ c, .loan :: P => c.InOpenBC a P
  | .resLoan true _ _ _ _ c _ _ _ _ _, .loan :: P => c.InOpenBC a P
  | .box c, .deref :: P => c.InOpenBC a P
  | .adt _ _ true _ _ vs _ _ _, .field k :: P =>
      match vs[k]? with
      | some c => c.InOpenBC a P
      | none => False
  | .variants _ n _ vs V, .field k :: P =>
      if n < V.length then
        match vs[k]? with
        | some c => c.InOpenBC a P
        | none => False
      else False
  | .ifThenElse _ _ c _ _, .ifThenElse :: P => c.InOpenBC a P
  | v@(.activatedResLoan _ _ _ _ _ c), .loan :: P => a ∈ v.toBC.lifetimes ∧ c.InOpenBC a P
  | v@(.activatedResBorrow _ _ _ _ c), .loan :: P => a ∈ v.toBC.lifetimes ∧ c.InOpenBC a P
  | v@(.adt _ _ false _ _ vs [] none _), .field k :: P =>
      a ∈ v.toBC.lifetimes ∧
      match vs[k]? with
      | some c => c.InOpenBC a P
      | none => False
  | _, _ => False

private theorem mem_foldl_union_opt_lifetimes {V : List (Option (List BC.Ty))}
    {υs : List BC.Ty} (hV : some υs ∈ V) {τ : BC.Ty} (hτ : τ ∈ υs) {a : Lifetime}
    (ha : a ∈ τ.lifetimes) :
    ∀ acc : Finset Lifetime,
      a ∈ V.foldl (fun acc υs? => acc ∪ match _ : υs? with
        | none => ∅
        | some l => l.foldl (fun acc' u => acc' ∪ u.lifetimes) ∅) acc := by
  induction V with
  | nil => simp at hV
  | cons o os ih =>
      intro acc
      simp only [List.foldl_cons]
      rcases List.mem_cons.mp hV with rfl | hV
      · have hsub : ∀ (l : List (Option (List BC.Ty))) (s : Finset Lifetime),
            a ∈ s →
            a ∈ l.foldl (fun acc υs? => acc ∪ match _ : υs? with
              | none => ∅
              | some u => u.foldl (fun acc' t => acc' ∪ t.lifetimes) ∅) s := by
          intro l
          induction l with
          | nil => intro s hs; exact hs
          | cons x xs ihx =>
              intro s hs
              exact ihx _ (Finset.mem_union_left _ hs)
        exact hsub os _ (Finset.mem_union_right _
          (mem_foldl_union_lifetimes.mpr (.inr ⟨τ, hτ, ha⟩)))
      · exact ih hV _

/-- A mutable borrow with view `some a` reached along `v.InOpenBC a P` puts `a` into
    `v.toBC.lifetimes`. -/
theorem Value.InOpenBC.mem_toBC : ∀ {P : PathElems} {v : Value} {ℓ : LoanId} {α₀ a : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value},
    Read v P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) →
    v.InOpenBC a P → a ∈ v.toBC.lifetimes
  | [], v, ℓ, α₀, a, τ_p_0, τ_p, w, hr, _ => by
      cases Read.det hr (.base rfl rfl)
      simp [Value.toBC, BC.Ty.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
  | e :: P, v, ℓ, α₀, a, τ_p_0, τ_p, w, hr, ho => by
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      cases v with
      | tuple vs =>
          cases e with
          | field k =>
              simp only [Value.childAt] at hc
              simp only [Value.InOpenBC, hc] at ho
              have ha := Value.InOpenBC.mem_toBC hcr ho
              simp only [Value.toBC, BC.Ty.lifetimes]
              exact mem_foldl_union_lifetimes.mpr
                (.inr ⟨c.toBC, List.mem_map_of_mem (List.mem_of_getElem? hc), ha⟩)
          | _ => simp [Value.InOpenBC] at ho
      | mutBorrow _ _ α _ τ_p' c₀ =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              have ha := Value.InOpenBC.mem_toBC hcr ho
              simp only [Value.toBC, BC.Ty.lifetimes]
              exact Finset.mem_union_right _ ha
          | _ => simp [Value.InOpenBC] at ho
      | fakeMutLoan _ c₀ =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              have ha := Value.InOpenBC.mem_toBC hcr ho
              simp only [Value.toBC, BC.Ty.lifetimes]
              exact Finset.mem_union_right _ ha
          | _ => simp [Value.InOpenBC] at ho
      | shrLoan vis _ _ c₀ =>
          cases e with
          | loan =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              have ha := Value.InOpenBC.mem_toBC hcr ho
              cases vis with
              | false => simpa only [Value.toBC] using ha
              | true =>
                  simp only [Value.toBC, BC.Ty.lifetimes]
                  exact Finset.mem_union_right _ ha
          | _ => simp [Value.InOpenBC] at ho
      | resLoan res _ _ _ _ c₀ vis _ _ _ _ =>
          cases res with
          | false => simp [Value.InOpenBC] at ho
          | true =>
              cases e with
              | loan =>
                  simp only [Value.childAt, Option.some.injEq] at hc
                  subst hc
                  have ha := Value.InOpenBC.mem_toBC hcr ho
                  simp only [Value.toBC, BC.Ty.lifetimes]
                  exact Finset.mem_union_left _ (Finset.mem_union_left _
                    (Finset.mem_union_right _ ha))
              | _ => simp [Value.InOpenBC] at ho
      | box c₀ =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simpa only [Value.toBC, BC.Ty.lifetimes] using Value.InOpenBC.mem_toBC hcr ho
          | _ => simp [Value.InOpenBC] at ho
      | adt T n cons hdr τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field k =>
                  simp only [Value.childAt] at hc
                  simp only [Value.InOpenBC, hc] at ho
                  have ha := Value.InOpenBC.mem_toBC hcr ho
                  simp only [Value.toBC, BC.Ty.lifetimes]
                  exact mem_foldl_union_lifetimes.mpr
                    (.inr ⟨c.toBC, List.mem_map_of_mem (List.mem_of_getElem? hc), ha⟩)
              | _ => simp [Value.InOpenBC] at ho
          | false =>
              cases ηs with
              | cons => simp [Value.InOpenBC] at ho
              | nil =>
                  cases ζ with
                  | some => simp [Value.InOpenBC] at ho
                  | none =>
                      cases e with
                      | field k => exact ho.1
                      | _ => simp [Value.InOpenBC] at ho
      | variants T n τs vs V =>
          cases e with
          | field k =>
              simp only [Value.childAt] at hc
              simp only [Value.InOpenBC] at ho
              split at ho
              next hlt =>
                  rw [hc] at ho
                  have ha := Value.InOpenBC.mem_toBC hcr ho
                  simp only [Value.toBC, BC.Ty.lifetimes]
                  refine mem_foldl_union_opt_lifetimes ?_
                    (List.mem_map_of_mem (List.mem_of_getElem? hc)) ha _
                  have hlen : n < (V.set n (some (vs.map Value.toBC))).length := by
                    rw [List.length_set]; exact hlt
                  have hget : (V.set n (some (vs.map Value.toBC)))[n]'hlen =
                      some (vs.map Value.toBC) := List.getElem_set_self hlen
                  have hmem : (V.set n (some (vs.map Value.toBC)))[n]'hlen ∈
                      V.set n (some (vs.map Value.toBC)) := List.getElem_mem hlen
                  rwa [hget] at hmem
              next => exact ho.elim
          | _ => simp [Value.InOpenBC] at ho
      | ifThenElse s b c₀ τ_i τ =>
          cases e with
          | ifThenElse =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              have ha := Value.InOpenBC.mem_toBC hcr ho
              cases b with
              | true =>
                  simp only [Value.toBC, ↓reduceIte, BC.Ty.lifetimes]
                  exact Finset.mem_union_left _ ha
              | false =>
                  simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.lifetimes]
                  exact Finset.mem_union_right _ ha
          | _ => simp [Value.InOpenBC] at ho
      | activatedResLoan _ _ _ _ _ _ =>
          cases e with
          | loan => exact ho.1
          | _ => simp [Value.InOpenBC] at ho
      | activatedResBorrow _ _ _ _ _ =>
          cases e with
          | loan => exact ho.1
          | _ => simp [Value.InOpenBC] at ho
      | lit | var | mutLoan | deadMutBorrow | virtualMutLoan | cyclicMutLoan
      | cyclicMutBorrow | pinnedMutBorrow | shrBorrow | deadShrBorrow | resBorrow
      | cyclicResBorrow | cyclicResLoan | bot | fnPtr =>
          simp [Value.InOpenBC] at ho

/-- Every mutable borrow of `v'` with live view `some a` (assuming `v.VmlLive Γ`) is either kept
    from `v` (preserving hiding ancestors, forgettable blockers, unreserved reserved loans, and
    `InOpenBC` up to blockers/BC), inside a forgettable blocker, inside an unreserved reserved loan,
    or on an `InOpenBC` path. -/
def Value.ViewKept (Γ : BC.LftCtx) (v v' : Value) : Prop :=
  v.VmlLive Γ →
    ∀ (P' : PathElems) (ℓ : LoanId) (α₀ a : Lifetime) (τ_p_0 τ_p : BC.Ty) (w' : Value),
      Read v' P' (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w') →
      (∃ P w, Read v P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ w.toBC = w'.toBC ∧
        (∀ b, v.InsideFoldedHidingAlong P b → v'.InsideFoldedHidingAlong P' b) ∧
        (v.ForgetBlockedAlong P → v'.ForgetBlockedAlong P') ∧
        (v.ResFalseAlong P → v'.ResFalseAlong P') ∧
        (v.InOpenBC a P → v'.ForgetBlockedAlong P' ∨ v'.ResFalseAlong P' ∨ v'.InOpenBC a P')) ∨
      v'.ForgetBlockedAlong P' ∨
      v'.ResFalseAlong P' ∨
      v'.InOpenBC a P'

theorem Value.ViewKept.refl (Γ : BC.LftCtx) (v : Value) : v.ViewKept Γ v :=
  fun _ P' _ _ _ _ _ w' hr =>
    .inl ⟨P', w', hr, rfl, fun _ h => h, id, id, fun h => .inr (.inr h)⟩

theorem Value.ViewKept.trans {Γ : BC.LftCtx} {v₀ v₁ v₂ : Value}
    (hv₁ : v₀.VmlLive Γ → v₁.VmlLive Γ)
    (h₁ : v₀.ViewKept Γ v₁) (h₂ : v₁.ViewKept Γ v₂) :
    v₀.ViewKept Γ v₂ := by
  intro hvl P₂ ℓ α₀ a τ_p_0 τ_p w₂ hr₂
  rcases h₂ (hv₁ hvl) P₂ ℓ α₀ a τ_p_0 τ_p w₂ hr₂ with
    ⟨P₁, w₁, hr₁, hw₂, hH₂, hF₂, hR₂, hO₂⟩ | hF | hR | hO
  · rcases h₁ hvl P₁ ℓ α₀ a τ_p_0 τ_p w₁ hr₁ with
      ⟨P₀, w₀, hr₀, hw₁, hH₁, hF₁, hR₁, hO₁⟩ | hF₁ | hR₁ | hO₁
    · refine .inl ⟨P₀, w₀, hr₀, hw₁.trans hw₂, fun b hb => hH₂ b (hH₁ b hb),
        fun h => hF₂ (hF₁ h), fun h => hR₂ (hR₁ h), fun h => ?_⟩
      rcases hO₁ h with h' | h' | h'
      · exact .inl (hF₂ h')
      · exact .inr (.inl (hR₂ h'))
      · exact hO₂ h'
    · exact .inr (.inl (hF₂ hF₁))
    · exact .inr (.inr (.inl (hR₂ hR₁)))
    · rcases hO₂ hO₁ with h' | h' | h'
      · exact .inr (.inl h')
      · exact .inr (.inr (.inl h'))
      · exact .inr (.inr (.inr h'))
  · exact .inr (.inl hF)
  · exact .inr (.inr (.inl hR))
  · exact .inr (.inr (.inr hO))

theorem Value.ViewKept.of_vmlDead {Γ : BC.LftCtx} {α₀ α : Lifetime} {inner : Value}
    {τ_f : BC.Ty} {τs : List BC.Ty} {v' : Value} (hd : BC.LftDead Γ (some α)) :
    (Value.virtualMutLoan α₀ α inner τ_f τs).ViewKept Γ v' :=
  fun hvl => absurd (hvl [] α₀ α inner τ_f τs (.base rfl rfl)) hd.not_live

theorem Value.ViewKept.of_leaf {Γ : BC.LftCtx} {v v' : Value}
    (hroot : ∀ ℓ α₀ a τ_p_0 τ_p w', v' ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w')
    (hch : ∀ e, v'.childAt e = none) : v.ViewKept Γ v' := by
  intro _ P' ℓ α₀ a τ_p_0 τ_p w' hr
  cases P' with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hroot ℓ α₀ a τ_p_0 τ_p w')
  | cons e R =>
      obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hr
      rw [hch e] at hc
      cases hc

theorem Value.ViewKept.of_wrap_leaf {Γ : BC.LftCtx} {v v' c' : Value} {E' : PathElem}
    (hroot : ∀ ℓ α₀ a τ_p_0 τ_p w', v' ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w')
    (hch' : ∀ e d, v'.childAt e = some d → e = E' ∧ d = c')
    (hroot_c : ∀ ℓ α₀ a τ_p_0 τ_p w', c' ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w')
    (hch_c : ∀ e, c'.childAt e = none) : v.ViewKept Γ v' := by
  intro _ P' ℓ α₀ a τ_p_0 τ_p w' hr
  cases P' with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hroot ℓ α₀ a τ_p_0 τ_p w')
  | cons e R =>
      obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, rfl⟩ := hch' e d hd
      cases R with
      | nil => exact absurd (Read.det hr' (.base rfl rfl)).symm (hroot_c ℓ α₀ a τ_p_0 τ_p w')
      | cons e' R' =>
          obtain ⟨d', hd', -⟩ := Read.cons_iff.mp hr'
          rw [hch_c e'] at hd'
          cases hd'

theorem Value.ViewKept.of_blocked {Γ : BC.LftCtx} {v v' : Value}
    (hroot : ∀ ℓ α₀ a τ_p_0 τ_p w', v' ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w')
    (hb : v'.IsForgetBlocker) : v.ViewKept Γ v' := by
  intro _ P' ℓ α₀ a τ_p_0 τ_p w' hr
  cases P' with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hroot ℓ α₀ a τ_p_0 τ_p w')
  | cons e R => exact .inr (.inl ⟨[], e, R, v', rfl, .base rfl rfl, hb⟩)

theorem Value.ViewKept.of_resFalse {Γ : BC.LftCtx} {v v' : Value} {r : LoanId}
    (hroot : ∀ ℓ α₀ a τ_p_0 τ_p w', v' ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w')
    (hf : v'.resLoanFlag = some (r, false)) : v.ViewKept Γ v' := by
  intro _ P' ℓ α₀ a τ_p_0 τ_p w' hr
  cases P' with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hroot ℓ α₀ a τ_p_0 τ_p w')
  | cons e R => exact .inr (.inr (.inl ⟨[], e, R, v', r, rfl, .base rfl rfl, hf⟩))

theorem Value.ViewKept.of_same_closed {Γ : BC.LftCtx} {v v' : Value}
    (hroot : ∀ ℓ α₀ a τ_p_0 τ_p w', v' ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w')
    (hch : ∀ e, v.childAt e = v'.childAt e)
    (hhid : ∀ b, FoldedHiding v b → FoldedHiding v' b)
    (hfb : v.IsForgetBlocker → v'.IsForgetBlocker)
    (hrf : (∃ r, v.resLoanFlag = some (r, false)) → ∃ r, v'.resLoanFlag = some (r, false))
    (hno : ∀ a e P, ¬ v.InOpenBC a (e :: P)) : v.ViewKept Γ v' := by
  intro _ P' ℓ α₀ a τ_p_0 τ_p w' hr
  cases P' with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hroot ℓ α₀ a τ_p_0 τ_p w')
  | cons e R =>
      obtain ⟨c, hc', hr'⟩ := Read.cons_iff.mp hr
      have hc : v.childAt e = some c := (hch e).trans hc'
      refine .inl ⟨e :: R, w', Read.cons_iff.mpr ⟨c, hc, hr'⟩, rfl, fun b hb => ?_,
        fun h => ?_, fun h => ?_, fun h => absurd h (hno a e R)⟩
      · rcases (hiding_cons hc).mp hb with hb | hb
        · exact (hiding_cons hc').mpr (.inl (hhid b hb))
        · exact (hiding_cons hc').mpr (.inr hb)
      · rcases (fb_cons hc).mp h with h | h
        · exact (fb_cons hc').mpr (.inl (hfb h))
        · exact (fb_cons hc').mpr (.inr h)
      · rcases (Value.resFalseAlong_cons hc).mp h with h | h
        · exact (Value.resFalseAlong_cons hc').mpr (.inl (hrf h))
        · exact (Value.resFalseAlong_cons hc').mpr (.inr h)

/-- Lifting `ViewKept` through matching child edges. -/
theorem Value.ViewKept.lift_edge {Γ : BC.LftCtx} {v v' c c' : Value} {E E' : PathElem}
    (hc : v.childAt E = some c) (hc' : v'.childAt E' = some c')
    (hhid : ∀ b, FoldedHiding v b → FoldedHiding v' b)
    (hfb : v.IsForgetBlocker → v'.IsForgetBlocker)
    (hrf : (∃ r, v.resLoanFlag = some (r, false)) → ∃ r, v'.resLoanFlag = some (r, false))
    (hopen_in : ∀ a P, v.InOpenBC a (E :: P) → c.InOpenBC a P)
    (hopen_out : ∀ a P', a ∈ c'.toBC.lifetimes → c'.InOpenBC a P' → v'.InOpenBC a (E' :: P'))
    (hvl : v.VmlLive Γ) (hsub : c.ViewKept Γ c')
    {R : PathElems} {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w' : Value} (hr' : Read c' R (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w')) :
    (∃ P w, Read v P (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) ∧ w.toBC = w'.toBC ∧
      (∀ b, v.InsideFoldedHidingAlong P b → v'.InsideFoldedHidingAlong (E' :: R) b) ∧
      (v.ForgetBlockedAlong P → v'.ForgetBlockedAlong (E' :: R)) ∧
      (v.ResFalseAlong P → v'.ResFalseAlong (E' :: R)) ∧
      (v.InOpenBC a P → v'.ForgetBlockedAlong (E' :: R) ∨ v'.ResFalseAlong (E' :: R) ∨
        v'.InOpenBC a (E' :: R))) ∨
    v'.ForgetBlockedAlong (E' :: R) ∨
    v'.ResFalseAlong (E' :: R) ∨
    v'.InOpenBC a (E' :: R) := by
  rcases hsub (fun P α₀ α inner τ_f τs hr =>
      hvl (E :: P) α₀ α inner τ_f τs (Read.cons_iff.mpr ⟨c, hc, hr⟩)) R ℓ α₀ a τ_p_0 τ_p w' hr' with
    ⟨P, w, hrP, hwP, hH, hF, hR, hO⟩ | hF | hR | hO
  · refine .inl ⟨E :: P, w, Read.cons_iff.mpr ⟨c, hc, hrP⟩, hwP, fun b hb => ?_,
      fun h => ?_, fun h => ?_, fun h => ?_⟩
    · rcases (hiding_cons hc).mp hb with hb | hb
      · exact (hiding_cons hc').mpr (.inl (hhid b hb))
      · exact (hiding_cons hc').mpr (.inr (hH b hb))
    · rcases (fb_cons hc).mp h with h | h
      · exact (fb_cons hc').mpr (.inl (hfb h))
      · exact (fb_cons hc').mpr (.inr (hF h))
    · rcases (Value.resFalseAlong_cons hc).mp h with h | h
      · exact (Value.resFalseAlong_cons hc').mpr (.inl (hrf h))
      · exact (Value.resFalseAlong_cons hc').mpr (.inr (hR h))
    · rcases hO (hopen_in a P h) with h' | h' | h'
      · exact .inl ((fb_cons hc').mpr (.inr h'))
      · exact .inr (.inl ((Value.resFalseAlong_cons hc').mpr (.inr h')))
      · exact .inr (.inr (hopen_out a R (Value.InOpenBC.mem_toBC hr' h') h'))
  · exact .inr (.inl ((fb_cons hc').mpr (.inr hF)))
  · exact .inr (.inr (.inl ((Value.resFalseAlong_cons hc').mpr (.inr hR))))
  · exact .inr (.inr (.inr (hopen_out a R (Value.InOpenBC.mem_toBC hr' hO) hO)))

/-- Lifting `ViewKept` through a target-only wrapper at edge `E'`. -/
theorem Value.ViewKept.of_wrap {Γ : BC.LftCtx} {v v' c' : Value} {E' : PathElem}
    (hroot : ∀ ℓ α₀ a τ_p_0 τ_p w', v' ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w')
    (hch' : ∀ e d, v'.childAt e = some d → e = E' ∧ d = c')
    (hc' : v'.childAt E' = some c')
    (hopen_out : ∀ a P', a ∈ c'.toBC.lifetimes → c'.InOpenBC a P' → v'.InOpenBC a (E' :: P'))
    (hsub : v.ViewKept Γ c') : v.ViewKept Γ v' := by
  intro hvl P' ℓ α₀ a τ_p_0 τ_p w' hr
  cases P' with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hroot ℓ α₀ a τ_p_0 τ_p w')
  | cons e R =>
      obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, rfl⟩ := hch' e d hd
      rcases hsub hvl R ℓ α₀ a τ_p_0 τ_p w' hr' with
        ⟨P, w, hrP, hwP, hH, hF, hR, hO⟩ | hF | hR | hO
      · refine .inl ⟨P, w, hrP, hwP, fun b hb => (hiding_cons hc').mpr (.inr (hH b hb)),
          fun h => (fb_cons hc').mpr (.inr (hF h)),
          fun h => (Value.resFalseAlong_cons hc').mpr (.inr (hR h)), fun h => ?_⟩
        rcases hO h with h' | h' | h'
        · exact .inl ((fb_cons hc').mpr (.inr h'))
        · exact .inr (.inl ((Value.resFalseAlong_cons hc').mpr (.inr h')))
        · exact .inr (.inr (hopen_out a R (Value.InOpenBC.mem_toBC hr' h') h'))
      · exact .inr (.inl ((fb_cons hc').mpr (.inr hF)))
      · exact .inr (.inr (.inl ((Value.resFalseAlong_cons hc').mpr (.inr hR))))
      · exact .inr (.inr (.inr (hopen_out a R (Value.InOpenBC.mem_toBC hr' hO) hO)))

/-- Lifting `ViewKept` through a source-only unwrap at edge `E`. -/
theorem Value.ViewKept.of_unwrap {Γ : BC.LftCtx} {v c v' : Value} {E : PathElem}
    (hc : v.childAt E = some c)
    (hnf : NotFolded v) (hfb : ¬ v.IsForgetBlocker)
    (hrf : ∀ r, v.resLoanFlag ≠ some (r, false))
    (hopen_in : ∀ a P, v.InOpenBC a (E :: P) → c.InOpenBC a P)
    (hsub : c.ViewKept Γ v') : v.ViewKept Γ v' := by
  intro hvl P' ℓ α₀ a τ_p_0 τ_p w' hr
  rcases hsub (fun P α₀ α inner τ_f τs hr =>
      hvl (E :: P) α₀ α inner τ_f τs (Read.cons_iff.mpr ⟨c, hc, hr⟩)) P' ℓ α₀ a τ_p_0 τ_p w' hr with
    ⟨P, w, hrP, hwP, hH, hF, hR, hO⟩ | hF | hR | hO
  · refine .inl ⟨E :: P, w, Read.cons_iff.mpr ⟨c, hc, hrP⟩, hwP, fun b hb => ?_,
      fun h => ?_, fun h => ?_, fun h => hO (hopen_in a P h)⟩
    · rcases (hiding_cons hc).mp hb with hb | hb
      · exact absurd hb (not_foldedHiding hnf)
      · exact hH b hb
    · rcases (fb_cons hc).mp h with h | h
      · exact absurd h hfb
      · exact hF h
    · rcases (Value.resFalseAlong_cons hc).mp h with ⟨r, hr'⟩ | h
      · exact absurd hr' (hrf r)
      · exact hR h
  · exact .inr (.inl hF)
  · exact .inr (.inr (.inl hR))
  · exact .inr (.inr (.inr hO))

/-- Lifting `ViewKept` through a single-child transparent congruence (possibly a `mutBorrow` at the
    root, where `P' = []` lands directly in `InOpenBC`). -/
theorem Value.ViewKept.of_sole {Γ : BC.LftCtx} {v v' c c' : Value} {E : PathElem}
    (hc : v.childAt E = some c) (hc' : v'.childAt E = some c')
    (hch' : ∀ e d, v'.childAt e = some d → e = E ∧ d = c')
    (hhid : ∀ b, FoldedHiding v b → FoldedHiding v' b)
    (hfb : v.IsForgetBlocker → v'.IsForgetBlocker)
    (hrf : (∃ r, v.resLoanFlag = some (r, false)) → ∃ r, v'.resLoanFlag = some (r, false))
    (hopen_in : ∀ a P, v.InOpenBC a (E :: P) → c.InOpenBC a P)
    (hopen_out : ∀ a P', a ∈ c'.toBC.lifetimes → c'.InOpenBC a P' → v'.InOpenBC a (E :: P'))
    (hsub : c.ViewKept Γ c') : v.ViewKept Γ v' := by
  intro hvl P' ℓ α₀ a τ_p_0 τ_p w' hr
  cases P' with
  | nil => exact .inr (.inr (.inr trivial))
  | cons e R =>
      obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, rfl⟩ := hch' e d hd
      exact Value.ViewKept.lift_edge hc hc' hhid hfb hrf hopen_in hopen_out hvl hsub hr'

/-- Lifting `ViewKept` through a field-indexed congruence (`tuple`, `adt`, `variants`). -/
theorem Value.ViewKept.of_fields {Γ : BC.LftCtx} {v v' : Value} {vs vs' : List Value}
    (hroot : ∀ ℓ α₀ a τ_p_0 τ_p w', v' ≠ .mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w')
    (hc : ∀ k, v.childAt (.field k) = vs[k]?) (hc' : ∀ k, v'.childAt (.field k) = vs'[k]?)
    (hother : ∀ e, (∀ k, e ≠ .field k) → v'.childAt e = none)
    (hlen : vs.length = vs'.length)
    (hhid : ∀ b, FoldedHiding v b → FoldedHiding v' b)
    (hfb : v.IsForgetBlocker → v'.IsForgetBlocker)
    (hrf : (∃ r, v.resLoanFlag = some (r, false)) → ∃ r, v'.resLoanFlag = some (r, false))
    (hopen_in : ∀ a k (hk : k < vs.length) P, v.InOpenBC a (.field k :: P) → vs[k].InOpenBC a P)
    (hopen_out : ∀ a k (hk' : k < vs'.length) P',
      a ∈ vs'[k].toBC.lifetimes → vs'[k].InOpenBC a P' → v'.InOpenBC a (.field k :: P'))
    (hsub : ∀ k (hk : k < vs.length) (hk' : k < vs'.length), vs[k].ViewKept Γ vs'[k]) :
    v.ViewKept Γ v' := by
  intro hvl P' ℓ α₀ a τ_p_0 τ_p w' hr
  cases P' with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hroot ℓ α₀ a τ_p_0 τ_p w')
  | cons e R =>
      obtain ⟨d, hd, hr'⟩ := Read.cons_iff.mp hr
      by_cases he : ∃ k, e = .field k
      · obtain ⟨k, rfl⟩ := he
        rw [hc' k] at hd
        obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hd
        have hk : k < vs.length := hlen ▸ hk'
        exact Value.ViewKept.lift_edge (by rw [hc k, List.getElem?_eq_getElem hk])
          (by rw [hc' k, List.getElem?_eq_getElem hk']) hhid hfb hrf
          (fun a P h => hopen_in a k hk P h)
          (fun a P' ha h => hopen_out a k hk' P' ha h)
          hvl (hsub k hk hk') hr'
      · rw [hother e (fun k h => he ⟨k, h⟩)] at hd
        cases hd

/-- Pointwise `ViewKept` on binding lists. -/
def BindingsViewKept (Γ : BC.LftCtx) (bs bs' : List (Binder × Value)) : Prop :=
  List.Forall₂ (fun p p' => p.2.ViewKept Γ p'.2) bs bs'

theorem BindingsViewKept.refl (Γ : BC.LftCtx) (bs : List (Binder × Value)) :
    BindingsViewKept Γ bs bs :=
  List.forall₂_iff_get.mpr ⟨rfl, fun _ _ _ => Value.ViewKept.refl Γ _⟩

theorem BindingsViewKept.get {Γ : BC.LftCtx} {bs bs' : List (Binder × Value)}
    (h : BindingsViewKept Γ bs bs') {i : Nat} {b b' : Binder} {v v' : Value}
    (hs : bs[i]? = some (b, v)) (ht : bs'[i]? = some (b', v')) : v.ViewKept Γ v' := by
  obtain ⟨hlen, hpt⟩ := List.forall₂_iff_get.mp h
  obtain ⟨hi, hget⟩ := List.getElem?_eq_some_iff.mp hs
  obtain ⟨hi', hget'⟩ := List.getElem?_eq_some_iff.mp ht
  have hv := hpt i hi hi'
  simp only [List.get_eq_getElem, hget, hget'] at hv
  exact hv

/-! ### Specialized combinators for `transportSubtypeBackward` -/

theorem BC.TypeDecl.fieldTypes_lifetimes_sub_adt {T : String} {T_d : BC.TypeDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Ty} {τ : BC.Ty}
    (hτ : τ ∈ T_d.fieldTypes n αs τs) :
    τ.lifetimes ⊆ (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes := by
  set S := (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes
  let Γ₀ : BC.LftCtx :=
    { live := S, frozen := ∅, constraints := ∅,
      frozenLive := fun _ h => absurd h (Finset.notMem_empty _),
      liveValid := fun _ h => absurd h (Finset.notMem_empty _) }
  have hαs : ∀ α ∈ αs, BC.LftValid Γ₀ α := by
    intro α hα
    cases α with
    | none => simp [BC.LftValid]
    | some a =>
        refine BC.LftValid_some.mpr ?_
        show a ∈ S
        simp only [S, BC.Ty.lifetimes]
        refine Finset.mem_union_left _ (List.mem_toFinset.mpr (List.mem_flatMap.mpr ?_))
        exact ⟨BC.LftVar.ofOpt (some a), List.mem_map_of_mem hα,
          by simp [BC.LftVar.toFree?, BC.LftVar.ofOpt]⟩
  have hτs : BC.Tys.ValidLifetimes Γ₀ τs := fun u hu =>
    BC.Ty.allValidLifetimes_iff_lifetimes.mpr fun a ha => by
      simp only [Γ₀, S, BC.Ty.lifetimes]
      exact Finset.mem_union_right _ (mem_foldl_union_lifetimes.mpr (.inr ⟨u, hu, ha⟩))
  have hv := BC.TypeDecl.fieldTypes_allLive hαs hτs n hτ
  exact fun a ha => BC.Ty.allValidLifetimes_iff_lifetimes.mp hv a ha

theorem Value.ViewKept.of_box {Γ : BC.LftCtx} {c c' : Value} (h : c.ViewKept Γ c') :
    (Value.box c).ViewKept Γ (.box c') :=
  Value.ViewKept.of_sole (E := .deref) rfl rfl
    (fun e d hd => by cases e with | deref => exact ⟨rfl, Option.some.inj hd.symm⟩ | _ => simp [Value.childAt] at hd)
    (fun _ hf => absurd hf (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
    id (fun ⟨_, hr⟩ => by simp [Value.resLoanFlag] at hr) (fun _ _ ho => ho) (fun _ _ _ ho => ho) h

theorem Value.ViewKept.of_mutBorrow {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {α α' : Option Lifetime} {τ_p_0 τ_p τ_p' : BC.Ty} {c c' : Value} (h : c.ViewKept Γ c') :
    (Value.mutBorrow ℓ α₀ α τ_p_0 τ_p c).ViewKept Γ (.mutBorrow ℓ α₀ α' τ_p_0 τ_p' c') :=
  Value.ViewKept.of_sole (E := .deref) rfl rfl
    (fun e d hd => by cases e with | deref => exact ⟨rfl, Option.some.inj hd.symm⟩ | _ => simp [Value.childAt] at hd)
    (fun _ hf => absurd hf (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
    id (fun ⟨_, hr⟩ => by simp [Value.resLoanFlag] at hr) (fun _ _ ho => ho) (fun _ _ _ ho => ho) h

theorem Value.ViewKept.of_fakeMutLoan {Γ : BC.LftCtx} {α α' : Option Lifetime} {c c' : Value}
    (h : c.ViewKept Γ c') :
    (Value.fakeMutLoan α c).ViewKept Γ (.fakeMutLoan α' c') :=
  Value.ViewKept.of_sole (E := .loan) rfl rfl
    (fun e d hd => by cases e with | loan => exact ⟨rfl, Option.some.inj hd.symm⟩ | _ => simp [Value.childAt] at hd)
    (fun _ hf => absurd hf (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
    id (fun ⟨_, hr⟩ => by simp [Value.resLoanFlag] at hr) (fun _ _ ho => ho) (fun _ _ _ ho => ho) h

theorem Value.ViewKept.of_shrLoan {Γ : BC.LftCtx} {vis vis' : Bool} {ℓ ℓ' : LoanId}
    {α α' : Option Lifetime} {c c' : Value} (h : c.ViewKept Γ c') :
    (Value.shrLoan vis ℓ α c).ViewKept Γ (.shrLoan vis' ℓ' α' c') :=
  Value.ViewKept.of_sole (E := .loan) rfl rfl
    (fun e d hd => by cases e with | loan => exact ⟨rfl, Option.some.inj hd.symm⟩ | _ => simp [Value.childAt] at hd)
    (fun _ hf => absurd hf (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
    id (fun ⟨_, hr⟩ => by simp [Value.resLoanFlag] at hr) (fun _ _ ho => ho) (fun _ _ _ ho => ho) h

theorem Value.ViewKept.of_resLoanTrue {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ β₀ : Lifetime}
    {α α' β β' : Option Lifetime} {p p' f₀ : BC.Ty} {vis vis' : Bool} {ts ts' : List BC.Ty}
    {c c' : Value} (h : c.ViewKept Γ c') :
    (Value.resLoan true ℓ α₀ α p c vis β₀ β f₀ ts).ViewKept Γ
      (.resLoan true ℓ α₀ α' p' c' vis' β₀ β' f₀ ts') :=
  Value.ViewKept.of_sole (E := .loan) rfl rfl
    (fun e d hd => by cases e with | loan => exact ⟨rfl, Option.some.inj hd.symm⟩ | _ => simp [Value.childAt] at hd)
    (fun _ hf => absurd hf (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
    id (fun ⟨_, hr⟩ => by simp [Value.resLoanFlag] at hr) (fun _ _ ho => ho) (fun _ _ _ ho => ho) h

theorem Value.ViewKept.of_ifThenElse {Γ : BC.LftCtx} {s : SymbolicId} {b : Bool} {τ₀ τ τ' : BC.Ty}
    {c c' : Value} (h : c.ViewKept Γ c') :
    (Value.ifThenElse s b c τ₀ τ).ViewKept Γ (.ifThenElse s b c' τ₀ τ') :=
  Value.ViewKept.of_sole (E := .ifThenElse) rfl rfl
    (fun e d hd => by cases e with | ifThenElse => exact ⟨rfl, Option.some.inj hd.symm⟩ | _ => simp [Value.childAt] at hd)
    (fun _ hf => absurd hf (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
    id (fun ⟨_, hr⟩ => by simp [Value.resLoanFlag] at hr) (fun _ _ ho => ho) (fun _ _ _ ho => ho) h

theorem Value.ViewKept.of_wrapShrLoan {Γ : BC.LftCtx} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {v c' : Value} (h : v.ViewKept Γ c') :
    v.ViewKept Γ (.shrLoan vis ℓ α c') :=
  Value.ViewKept.of_wrap (E' := .loan) (fun _ _ _ _ _ _ he => by cases he)
    (fun e d hd => by cases e with | loan => exact ⟨rfl, Option.some.inj hd.symm⟩ | _ => simp [Value.childAt] at hd)
    rfl (fun _ _ _ ho => ho) h

theorem Value.ViewKept.of_wrapFakeMutLoan {Γ : BC.LftCtx} {α : Option Lifetime}
    {v c' : Value} (h : v.ViewKept Γ c') : v.ViewKept Γ (.fakeMutLoan α c') :=
  Value.ViewKept.of_wrap (E' := .loan) (fun _ _ _ _ _ _ he => by cases he)
    (fun e d hd => by cases e with | loan => exact ⟨rfl, Option.some.inj hd.symm⟩ | _ => simp [Value.childAt] at hd)
    rfl (fun _ _ _ ho => ho) h

theorem Value.ViewKept.of_wrapIfThenElse {Γ : BC.LftCtx} {s : SymbolicId} {b : Bool} {τ₀ τ : BC.Ty}
    {v c' : Value} (h : v.ViewKept Γ c') : v.ViewKept Γ (.ifThenElse s b c' τ₀ τ) :=
  Value.ViewKept.of_wrap (E' := .ifThenElse) (fun _ _ _ _ _ _ he => by cases he)
    (fun e d hd => by cases e with | ifThenElse => exact ⟨rfl, Option.some.inj hd.symm⟩ | _ => simp [Value.childAt] at hd)
    rfl (fun _ _ _ ho => ho) h

theorem Value.ViewKept.of_wrapArl {Γ : BC.LftCtx} {α β : Option Lifetime} {p c f : BC.Ty}
    {v c' : Value} (hto : c'.toBC = .mutLoan (BC.LftVar.ofOpt β) f) (h : v.ViewKept Γ c') :
    v.ViewKept Γ (.activatedResLoan α p c β f c') :=
  Value.ViewKept.of_wrap (E' := .loan) (fun _ _ _ _ _ _ he => by cases he)
    (fun e d hd => by cases e with | loan => exact ⟨rfl, Option.some.inj hd.symm⟩ | _ => simp [Value.childAt] at hd)
    rfl (fun a _ ha ho => by
      refine ⟨?_, ho⟩
      rw [hto] at ha
      simp only [Value.toBC, BC.Ty.lifetimes, BC.LftVar.monadLift_eq_ofOpt] at ha ⊢
      rcases Finset.mem_union.mp ha with hβ | hf
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hβ)
      · exact Finset.mem_union_right _ hf) h

theorem Value.ViewKept.of_wrapArb {Γ : BC.LftCtx} {α β : Option Lifetime} {p f : BC.Ty}
    {v c' : Value} (hto : c'.toBC = .mutBorrow (BC.LftVar.ofOpt β) f p) (h : v.ViewKept Γ c') :
    v.ViewKept Γ (.activatedResBorrow α p β f c') :=
  Value.ViewKept.of_wrap (E' := .loan) (fun _ _ _ _ _ _ he => by cases he)
    (fun e d hd => by cases e with | loan => exact ⟨rfl, Option.some.inj hd.symm⟩ | _ => simp [Value.childAt] at hd)
    rfl (fun a _ ha ho => by
      refine ⟨?_, ho⟩
      rw [hto] at ha
      simp only [Value.toBC, BC.Ty.lifetimes, BC.LftVar.monadLift_eq_ofOpt] at ha ⊢
      rcases Finset.mem_union.mp ha with hβ | hp
      · rcases Finset.mem_union.mp hβ with hβ | hf
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hβ)
        · exact Finset.mem_union_right _ hf
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hp))) h

theorem Value.ViewKept.of_arl {Γ : BC.LftCtx} {a α' b β' : Option Lifetime} {p p' c c' f f' : BC.Ty}
    {inner inner' : Value} (hto : inner'.toBC = .mutLoan (BC.LftVar.ofOpt β') f')
    (h : inner.ViewKept Γ inner') :
    (Value.activatedResLoan a p c b f inner).ViewKept Γ (.activatedResLoan α' p' c' β' f' inner') :=
  Value.ViewKept.of_sole (E := .loan) rfl rfl
    (fun e d hd => by cases e with | loan => exact ⟨rfl, Option.some.inj hd.symm⟩ | _ => simp [Value.childAt] at hd)
    (fun _ hf => absurd hf (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
    id (fun ⟨_, hr⟩ => by simp [Value.resLoanFlag] at hr)
    (fun _ _ ho => ho.2)
    (fun x _ hx ho => by
      refine ⟨?_, ho⟩
      rw [hto] at hx
      simp only [Value.toBC, BC.Ty.lifetimes, BC.LftVar.monadLift_eq_ofOpt] at hx ⊢
      rcases Finset.mem_union.mp hx with hβ | hf
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ hβ)
      · exact Finset.mem_union_right _ hf) h

theorem Value.ViewKept.of_arb {Γ : BC.LftCtx} {a α' b β' : Option Lifetime} {p p' f f' : BC.Ty}
    {inner inner' : Value} (hto : inner'.toBC = .mutBorrow (BC.LftVar.ofOpt β') f' p')
    (h : inner.ViewKept Γ inner') :
    (Value.activatedResBorrow a p b f inner).ViewKept Γ (.activatedResBorrow α' p' β' f' inner') :=
  Value.ViewKept.of_sole (E := .loan) rfl rfl
    (fun e d hd => by cases e with | loan => exact ⟨rfl, Option.some.inj hd.symm⟩ | _ => simp [Value.childAt] at hd)
    (fun _ hf => absurd hf (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
    id (fun ⟨_, hr⟩ => by simp [Value.resLoanFlag] at hr)
    (fun _ _ ho => ho.2)
    (fun x _ hx ho => by
      refine ⟨?_, ho⟩
      rw [hto] at hx
      simp only [Value.toBC, BC.Ty.lifetimes, BC.LftVar.monadLift_eq_ofOpt] at hx ⊢
      rcases Finset.mem_union.mp hx with hβ | hp
      · rcases Finset.mem_union.mp hβ with hβ | hf
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ hβ)
        · exact Finset.mem_union_right _ hf
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _ hp))) h

theorem Value.ViewKept.of_unwrapShrLoan {Γ : BC.LftCtx} {vis : Bool} {ℓ : LoanId}
    {α : Option Lifetime} {c v' : Value} (h : c.ViewKept Γ v') :
    (Value.shrLoan vis ℓ α c).ViewKept Γ v' :=
  Value.ViewKept.of_unwrap (E := .loan) rfl (fun _ _ _ _ _ _ _ _ he => by cases he)
    (fun hf => hf) (fun _ hr => by simp [Value.resLoanFlag] at hr) (fun _ _ ho => ho) h

theorem Value.ViewKept.of_unwrapFakeMutLoan {Γ : BC.LftCtx} {α : Option Lifetime}
    {c v' : Value} (h : c.ViewKept Γ v') : (Value.fakeMutLoan α c).ViewKept Γ v' :=
  Value.ViewKept.of_unwrap (E := .loan) rfl (fun _ _ _ _ _ _ _ _ he => by cases he)
    (fun hf => hf) (fun _ hr => by simp [Value.resLoanFlag] at hr) (fun _ _ ho => ho) h

theorem Value.ViewKept.of_unwrapIfThenElse {Γ : BC.LftCtx} {s : SymbolicId} {b : Bool}
    {τ₀ τ : BC.Ty} {c v' : Value} (h : c.ViewKept Γ v') :
    (Value.ifThenElse s b c τ₀ τ).ViewKept Γ v' :=
  Value.ViewKept.of_unwrap (E := .ifThenElse) rfl (fun _ _ _ _ _ _ _ _ he => by cases he)
    (fun hf => hf) (fun _ hr => by simp [Value.resLoanFlag] at hr) (fun _ _ ho => ho) h

theorem Value.ViewKept.of_unwrapArl {Γ : BC.LftCtx} {a b : Option Lifetime} {p c f : BC.Ty}
    {inner v' : Value} (h : inner.ViewKept Γ v') :
    (Value.activatedResLoan a p c b f inner).ViewKept Γ v' :=
  Value.ViewKept.of_unwrap (E := .loan) rfl (fun _ _ _ _ _ _ _ _ he => by cases he)
    (fun hf => hf) (fun _ hr => by simp [Value.resLoanFlag] at hr) (fun _ _ ho => ho.2) h

theorem Value.ViewKept.of_unwrapArb {Γ : BC.LftCtx} {a b : Option Lifetime} {p f : BC.Ty}
    {inner v' : Value} (h : inner.ViewKept Γ v') :
    (Value.activatedResBorrow a p b f inner).ViewKept Γ v' :=
  Value.ViewKept.of_unwrap (E := .loan) rfl (fun _ _ _ _ _ _ _ _ he => by cases he)
    (fun hf => hf) (fun _ hr => by simp [Value.resLoanFlag] at hr) (fun _ _ ho => ho.2) h

theorem Value.ViewKept.of_tuple {Γ : BC.LftCtx} {vs outs : List Value} (hlen : vs.length = outs.length)
    (h : ∀ k (hk : k < vs.length) (hk' : k < outs.length), vs[k].ViewKept Γ outs[k]) :
    (Value.tuple vs).ViewKept Γ (.tuple outs) :=
  Value.ViewKept.of_fields (fun _ _ _ _ _ _ he => by cases he)
    (fun _ => rfl) (fun _ => rfl) (fun e he => by cases e with | field k => exact absurd rfl (he k) | _ => rfl)
    hlen (fun _ hf => absurd hf (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
    id (fun ⟨_, hr⟩ => by simp [Value.resLoanFlag] at hr)
    (fun _ k hk _ ho => by simp only [Value.InOpenBC, List.getElem?_eq_getElem hk] at ho; exact ho)
    (fun _ k hk' _ _ ho => by simp only [Value.InOpenBC, List.getElem?_eq_getElem hk']; exact ho) h

theorem Value.ViewKept.of_adtTrue {Γ : BC.LftCtx} {T : String} {n : Nat} {τs τs' : List BC.Ty}
    {vs outs : List Value} {φ φ' : Bool} (hlen : vs.length = outs.length)
    (h : ∀ k (hk : k < vs.length) (hk' : k < outs.length), vs[k].ViewKept Γ outs[k]) :
    (Value.adt T n true none τs vs [] none φ).ViewKept Γ (.adt T n true none τs' outs [] none φ') :=
  Value.ViewKept.of_fields (fun _ _ _ _ _ _ he => by cases he)
    (fun _ => rfl) (fun _ => rfl) (fun e he => by cases e with | field k => exact absurd rfl (he k) | _ => rfl)
    hlen (fun _ hf => absurd hf (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
    id (fun ⟨_, hr⟩ => by simp [Value.resLoanFlag] at hr)
    (fun _ k hk _ ho => by simp only [Value.InOpenBC, List.getElem?_eq_getElem hk] at ho; exact ho)
    (fun _ k hk' _ _ ho => by simp only [Value.InOpenBC, List.getElem?_eq_getElem hk']; exact ho) h

theorem Value.ViewKept.of_variants {Γ : BC.LftCtx} {T : String} {n : Nat} {τs τs' : List BC.Ty}
    {vs outs : List Value} {V V' : List (Option (List BC.Ty))}
    (hn : n < V'.length) (hlen : vs.length = outs.length)
    (h : ∀ k (hk : k < vs.length) (hk' : k < outs.length), vs[k].ViewKept Γ outs[k]) :
    (Value.variants T n τs vs V).ViewKept Γ (.variants T n τs' outs V') :=
  Value.ViewKept.of_fields (fun _ _ _ _ _ _ he => by cases he)
    (fun _ => rfl) (fun _ => rfl) (fun e he => by cases e with | field k => exact absurd rfl (he k) | _ => rfl)
    hlen (fun _ hf => absurd hf (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
    id (fun ⟨_, hr⟩ => by simp [Value.resLoanFlag] at hr)
    (fun _ k hk _ ho => by
      simp only [Value.InOpenBC] at ho
      split at ho
      · simp only [List.getElem?_eq_getElem hk] at ho; exact ho
      · exact ho.elim)
    (fun _ k hk' _ _ ho => by simp only [Value.InOpenBC, hn, ↓reduceIte, List.getElem?_eq_getElem hk']; exact ho) h

theorem Value.ViewKept.of_adtTrue_to_variants {Γ : BC.LftCtx} {T : String} {n : Nat}
    {τs τs' : List BC.Ty} {vs outs : List Value} {V' : List (Option (List BC.Ty))} {φ : Bool}
    (hn : n < V'.length) (hlen : vs.length = outs.length)
    (h : ∀ k (hk : k < vs.length) (hk' : k < outs.length), vs[k].ViewKept Γ outs[k]) :
    (Value.adt T n true none τs vs [] none φ).ViewKept Γ (.variants T n τs' outs V') :=
  Value.ViewKept.of_fields (fun _ _ _ _ _ _ he => by cases he)
    (fun _ => rfl) (fun _ => rfl) (fun e he => by cases e with | field k => exact absurd rfl (he k) | _ => rfl)
    hlen (fun _ hf => absurd hf (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
    id (fun ⟨_, hr⟩ => by simp [Value.resLoanFlag] at hr)
    (fun _ k hk _ ho => by simp only [Value.InOpenBC, List.getElem?_eq_getElem hk] at ho; exact ho)
    (fun _ k hk' _ _ ho => by simp only [Value.InOpenBC, hn, ↓reduceIte, List.getElem?_eq_getElem hk']; exact ho) h

theorem Value.ViewKept.of_variants_to_adtTrue {Γ : BC.LftCtx} {T : String} {n : Nat}
    {τs τs' : List BC.Ty} {vs outs : List Value} {V : List (Option (List BC.Ty))} {φ' : Bool}
    (hlen : vs.length = outs.length)
    (h : ∀ k (hk : k < vs.length) (hk' : k < outs.length), vs[k].ViewKept Γ outs[k]) :
    (Value.variants T n τs vs V).ViewKept Γ (.adt T n true none τs' outs [] none φ') :=
  Value.ViewKept.of_fields (fun _ _ _ _ _ _ he => by cases he)
    (fun _ => rfl) (fun _ => rfl) (fun e he => by cases e with | field k => exact absurd rfl (he k) | _ => rfl)
    hlen (fun _ hf => absurd hf (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
    id (fun ⟨_, hr⟩ => by simp [Value.resLoanFlag] at hr)
    (fun _ k hk _ ho => by
      simp only [Value.InOpenBC] at ho
      split at ho
      · simp only [List.getElem?_eq_getElem hk] at ho; exact ho
      · exact ho.elim)
    (fun _ k hk' _ _ ho => by simp only [Value.InOpenBC, List.getElem?_eq_getElem hk']; exact ho) h

theorem Value.ViewKept.of_to_adtFalse_empty {Γ : BC.LftCtx} {v : Value} {vs outs : List Value}
    {T : String} {n : Nat} {αs' : List (Option Lifetime)} {θ₀ : BC.Ty} {τs' : List BC.Ty} {φ' : Bool}
    (hc : ∀ k, v.childAt (.field k) = vs[k]?)
    (hnh : ∀ b, ¬ FoldedHiding v b)
    (hnfb : ¬ v.IsForgetBlocker)
    (hnrf : ∀ r, v.resLoanFlag ≠ some (r, false))
    (hopen_in : ∀ a k (hk : k < vs.length) P, v.InOpenBC a (.field k :: P) → vs[k].InOpenBC a P)
    (hlen : vs.length = outs.length)
    (hsub : ∀ k (hk : k < vs.length) (hk' : k < outs.length), vs[k].ViewKept Γ outs[k])
    (hbc : ∀ k (hk' : k < outs.length),
      outs[k].toBC.lifetimes ⊆ (Value.adt T n false (some (αs', θ₀)) τs' outs [] none φ').toBC.lifetimes) :
    v.ViewKept Γ (.adt T n false (some (αs', θ₀)) τs' outs [] none φ') :=
  Value.ViewKept.of_fields (fun _ _ _ _ _ _ he => by cases he)
    hc (fun _ => rfl) (fun e he => by cases e with | field k => exact absurd rfl (he k) | _ => rfl)
    hlen (fun b hf => absurd hf (hnh b)) (fun hf => absurd hf hnfb)
    (fun ⟨r, hr⟩ => absurd hr (hnrf r)) hopen_in
    (fun a k hk' P' ha ho => by
      simp only [Value.InOpenBC, List.getElem?_eq_getElem hk']
      exact ⟨hbc k hk' ha, ho⟩) hsub

theorem Value.ViewKept.of_adtFalse_closed {Γ : BC.LftCtx} {T : String} {n : Nat}
    {αs αs' : Option AdtHeader} {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool} (hclosed : ¬ (ηs = [] ∧ ζ = none)) :
    (Value.adt T n false αs τs vs ηs ζ φ).ViewKept Γ (.adt T n false αs' τs' vs ηs ζ φ) :=
  Value.ViewKept.of_same_closed (fun _ _ _ _ _ _ he => by cases he)
    (fun e => by cases e with | field k => rfl | _ => rfl)
    (fun _ hf => by
      obtain ⟨_, _, _, _, _, _, _, _, he, hm⟩ := hf
      cases he
      exact ⟨_, _, _, _, _, _, _, _, rfl, hm⟩) id id
    (fun a e P ho => by
      cases ηs with
      | cons => simp [Value.InOpenBC] at ho
      | nil =>
          cases ζ with
          | some => simp [Value.InOpenBC] at ho
          | none => exact hclosed ⟨rfl, rfl⟩)

theorem Value.ViewKept.of_adtFalse_to_adtTrue {Γ : BC.LftCtx} {T : String} {n : Nat}
    {αs : Option AdtHeader} {τs τs' : List BC.Ty} {vs outs : List Value} {ζ : Option Lifetime}
    {φ φ' : Bool} (hlen : vs.length = outs.length)
    (h : ∀ k (hk : k < vs.length) (hk' : k < outs.length), vs[k].ViewKept Γ outs[k]) :
    (Value.adt T n false αs τs vs [] ζ φ).ViewKept Γ (.adt T n true none τs' outs [] none φ') :=
  Value.ViewKept.of_fields (fun _ _ _ _ _ _ he => by cases he)
    (fun _ => rfl) (fun _ => rfl) (fun e he => by cases e with | field k => exact absurd rfl (he k) | _ => rfl)
    hlen (fun _ hf => by simp [FoldedHiding] at hf)
    id (fun ⟨_, hr⟩ => by simp [Value.resLoanFlag] at hr)
    (fun _ k hk _ ho => by
      cases ζ with
      | none => simp only [Value.InOpenBC, List.getElem?_eq_getElem hk] at ho; exact ho.2
      | some _ => simp [Value.InOpenBC] at ho)
    (fun _ k hk' _ _ ho => by simp only [Value.InOpenBC, List.getElem?_eq_getElem hk']; exact ho) h

theorem Value.ViewKept.of_adtFalse_to_variants {Γ : BC.LftCtx} {T : String} {n : Nat}
    {αs : Option AdtHeader} {τs τs' : List BC.Ty} {vs outs : List Value} {ζ : Option Lifetime}
    {V' : List (Option (List BC.Ty))} {φ : Bool}
    (hn : n < V'.length) (hlen : vs.length = outs.length)
    (h : ∀ k (hk : k < vs.length) (hk' : k < outs.length), vs[k].ViewKept Γ outs[k]) :
    (Value.adt T n false αs τs vs [] ζ φ).ViewKept Γ (.variants T n τs' outs V') :=
  Value.ViewKept.of_fields (fun _ _ _ _ _ _ he => by cases he)
    (fun _ => rfl) (fun _ => rfl) (fun e he => by cases e with | field k => exact absurd rfl (he k) | _ => rfl)
    hlen (fun _ hf => by simp [FoldedHiding] at hf)
    id (fun ⟨_, hr⟩ => by simp [Value.resLoanFlag] at hr)
    (fun _ k hk _ ho => by
      cases ζ with
      | none => simp only [Value.InOpenBC, List.getElem?_eq_getElem hk] at ho; exact ho.2
      | some _ => simp [Value.InOpenBC] at ho)
    (fun _ k hk' _ _ ho => by simp only [Value.InOpenBC, hn, ↓reduceIte, List.getElem?_eq_getElem hk']; exact ho) h

theorem Value.ViewKept.of_pinnedMutBorrow {Γ : BC.LftCtx} {ℓ : LoanId} {α₀ : Lifetime}
    {β β' : Option Lifetime} {p₀ p p' c c' : BC.Ty} {v : Value} :
    (Value.pinnedMutBorrow ℓ α₀ β p₀ p c v).ViewKept Γ (.pinnedMutBorrow ℓ α₀ β' p₀ p' c' v) :=
  Value.ViewKept.of_same_closed (fun _ _ _ _ _ _ he => by cases he)
    (fun e => by cases e with | _ => rfl)
    (fun _ hf => absurd hf (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
    id id (fun _ _ _ ho => by simp [Value.InOpenBC] at ho)

theorem Value.ViewKept.of_cyclicMutBorrow {Γ : BC.LftCtx} {ℓ : LoanId} {Α_c : BC.LftSet}
    {β β' : Option Lifetime} {p₀ p p' c₀ c c' : BC.Ty} {v : Value} :
    (Value.cyclicMutBorrow ℓ Α_c β p₀ p c₀ c v).ViewKept Γ
      (.cyclicMutBorrow ℓ Α_c β' p₀ p' c₀ c' v) :=
  Value.ViewKept.of_same_closed (fun _ _ _ _ _ _ he => by cases he)
    (fun e => by cases e with | _ => rfl)
    (fun _ hf => absurd hf (not_foldedHiding fun _ _ _ _ _ _ _ _ h => by cases h))
    id id (fun _ _ _ ho => by simp [Value.InOpenBC] at ho)

theorem Value.ViewKept.of_var {Γ : BC.LftCtx} {name : String} {v : Value} :
    (Value.var name v).ViewKept Γ (.var name v) :=
  Value.ViewKept.refl Γ _

end BorrowCheck.LLBCA

end
