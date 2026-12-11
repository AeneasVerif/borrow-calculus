module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.CoverCarryM11
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Core.FksLower

/-!
# E3's per-step cover carry: the in-place steps (round m12)

Covers in structural form (`Env.SubjectCoveredBM12`: the cover node shows the subject through
`Value.BcSeeAt`) imply E3's covers (`Env.SubjectCoveredBM12.toCovered`) and are carried by every
in-place write (`Env.SubjectCoveredBM12.write_lower_m12`): a write of a node of the same shape
(`Value.SameShape`), lowering its BC view and keeping its showing steps (`hsee`). Above the
cover's node the node is unchanged; at or below it the node is rewritten, its view lowered
(`Write.subtype_back_le`) so still forgettable (Forgettable-Subtype), and it still shows the
subject (`Value.BcSeeAt.write_m12`). Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- A write at the empty path writes the new value. -/
theorem Write.nil_out_m12 {v n out : Value} (h : Write v [] n out) : out = n := by
  cases h with
  | base _ hout => exact hout
  | _ => simp_all

/-- **Showing steps survive a write keeping the written node's showing steps** (m12): if the
    written node shows along every path what the old node showed (`hsee`), the written value
    shows along any path what the old value showed. -/
theorem Value.BcSeeAt.write_m12 {old new : Value}
    (hsee : ∀ P m, Value.BcSeeAt old P m → ∃ m', Value.BcSeeAt new P m') :
    ∀ {c : Value} {P : PathElems} {m : Value}, Value.BcSeeAt c P m →
      ∀ {R : PathElems} {c' : Value}, Write c R new c' → Read c R old →
        ∃ m', Value.BcSeeAt c' P m' := by
  have hnil : ∀ {c : Value} {P : PathElems} {m c' : Value}, Value.BcSeeAt c P m →
      Write c [] new c' → Read c [] old → ∃ m', Value.BcSeeAt c' P m' := by
    intro c P m c' h hw hr
    cases Write.nil_out_m12 hw
    cases Read.det hr (.base rfl rfl)
    exact hsee _ _ h
  intro c P m h
  induction h with
  | nil => intro R c' _ _; exact ⟨c', .nil⟩
  | @tuple vs i ch m P hget hs ih =>
      intro R c' hw hr
      cases R with
      | nil => exact hnil (.tuple hget hs) hw hr
      | cons e R' =>
          obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
          cases hw with
          | @fieldTuple _ _ _ v_j v_j' vs₀ j _ Pi hv hget' hp hout hw' =>
              cases hv
              obtain ⟨rfl, rfl⟩ := List.cons.inj hp
              subst hout
              by_cases hji : j = i
              · subst hji
                rw [hget] at hget'
                cases hget'
                obtain rfl : d = ch := by simp_all [Value.childAt]
                obtain ⟨m', hm'⟩ := ih hw' hrd
                exact ⟨m', .tuple (by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]) hm'⟩
              · exact ⟨m, .tuple (by rw [List.getElem?_set_ne hji]; exact hget) hs⟩
          | _ => simp_all
  | box hs ih =>
      intro R c' hw hr
      cases R with
      | nil => exact hnil (.box hs) hw hr
      | cons e R' =>
          obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
          cases hw with
          | derefBox hv hp hout hw' =>
              cases hv
              obtain ⟨rfl, rfl⟩ := List.cons.inj hp
              subst hout
              simp only [Value.childAt, Option.some.injEq] at hd
              subst hd
              obtain ⟨m', hm'⟩ := ih hw' hrd
              exact ⟨m', .box hm'⟩
          | _ => simp_all
  | mutBorrow hs ih =>
      intro R c' hw hr
      cases R with
      | nil => exact hnil (.mutBorrow hs) hw hr
      | cons e R' =>
          obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
          cases hw with
          | derefMutBorrow hv hp hout hw' =>
              cases hv
              obtain ⟨rfl, rfl⟩ := List.cons.inj hp
              subst hout
              simp only [Value.childAt, Option.some.injEq] at hd
              subst hd
              obtain ⟨m', hm'⟩ := ih hw' hrd
              exact ⟨m', .mutBorrow hm'⟩
          | _ => simp_all
  | @cons T n hdr τs vs ηs ζ φ i ch m P hget hs ih =>
      intro R c' hw hr
      cases R with
      | nil => exact hnil (.cons hget hs) hw hr
      | cons e R' =>
          obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
          cases hw with
          | @fieldAdt _ _ _ υ_f υ' T₀ n₀ cons₀ αs₀ τs₀ υs₀ ηs₀ ζ₀ φ₀ f _ Pi hv hget' hp hout hw' =>
              cases hv
              obtain ⟨rfl, rfl⟩ := List.cons.inj hp
              subst hout
              by_cases hfi : f = i
              · subst hfi
                rw [hget] at hget'
                cases hget'
                obtain rfl : d = ch := by simp_all [Value.childAt]
                obtain ⟨m', hm'⟩ := ih hw' hrd
                exact ⟨m', .cons (by rw [List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1]) hm'⟩
              · exact ⟨m, .cons (by rw [List.getElem?_set_ne hfi]; exact hget) hs⟩
          | _ => simp_all
  | fakeMutLoan hs ih =>
      intro R c' hw hr
      cases R with
      | nil => exact hnil (.fakeMutLoan hs) hw hr
      | cons e R' =>
          obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
          cases hw with
          | fakeMutLoan hv hp hout hw' =>
              cases hv
              obtain ⟨rfl, rfl⟩ := List.cons.inj hp
              subst hout
              simp only [Value.childAt, Option.some.injEq] at hd
              subst hd
              obtain ⟨m', hm'⟩ := ih hw' hrd
              exact ⟨m', .fakeMutLoan hm'⟩
          | _ => simp_all
  | shrLoan hs ih =>
      intro R c' hw hr
      cases R with
      | nil => exact hnil (.shrLoan hs) hw hr
      | cons e R' =>
          obtain ⟨d, hd, hrd⟩ := Read.cons_iff.mp hr
          cases hw with
          | shrLoan hv hp hout hw' =>
              cases hv
              obtain ⟨rfl, rfl⟩ := List.cons.inj hp
              subst hout
              simp only [Value.childAt, Option.some.injEq] at hd
              subst hd
              obtain ⟨m', hm'⟩ := ih hw' hrd
              exact ⟨m', .shrLoan hm'⟩
          | _ => simp_all

/-- Proof-only (m12): **the subject at `π` in `u` is covered in `Θ`, structurally**: as
    `Env.SubjectCovered`, with the cover node showing the subject through `Value.BcSeeAt`. -/
def Env.SubjectCoveredBM12 (D : BC.DeclCtx) (Δ : TyVarCtx) (Θ : BC.LftCtx) (u : Env) (π : Path) :
    Prop :=
  ∃ (P₁ P₂ : PathElems) (c : Value) (Α : BC.LftSet) (inside : Bool) (m : Value),
    π.projs = P₁ ++ P₂ ∧ EnvRead u ⟨π.pos, P₁⟩ c ∧
    BC.Forgettable D Δ.toBC Θ Α inside c.toBC ∧ c.toBC.WellFormed D Δ.toBC ∧
    Value.BcSeeAt c P₂ m

/-- A structural cover is a cover (`Value.BcSeeAt.forgetAt`). -/
theorem Env.SubjectCoveredBM12.toCovered {D : BC.DeclCtx} {Δ : TyVarCtx} {Θ : BC.LftCtx}
    {u : Env} {π : Path} (h : Env.SubjectCoveredBM12 D Δ Θ u π) : Env.SubjectCovered D Δ Θ u π := by
  obtain ⟨P₁, P₂, c, Α, inside, m, hπ, hrc, hf, hwf, hsee⟩ := h
  refine ⟨P₁, P₂, c, Α, inside, hπ, hrc, hf, hwf, fun m' hm' => ?_⟩
  cases Read.det hm' hsee.read
  exact hsee.forgetAt

/-- **In-place writes carry structural covers** (m12): a write at `p` of a node of the same shape
    (`Value.SameShape`), whose BC view is below the old one at every index (`hsub`, in the cover
    context `Θ`) and which keeps the old node's showing steps (`hsee`), keeps every structural
    cover, given the BC well-formedness of the target's nodes (`hwft`). -/
theorem Env.SubjectCoveredBM12.write_lower_m12 {D : BC.DeclCtx} {Δ : TyVarCtx} {Θ : BC.LftCtx}
    {s t : Env} {π p : Path} {old new : Value} (h : Env.SubjectCoveredBM12 D Δ Θ s π)
    (hr : EnvRead s p old) (hw : EnvWrite s p new t) (hsh : old.SameShape new)
    (hsub : ∀ Α, BC.Subtype D Δ.toBC Θ Α new.toBC old.toBC) (hvw : Env.VariantsWf D Δ s)
    (hsee : ∀ P m, Value.BcSeeAt old P m → ∃ m', Value.BcSeeAt new P m')
    (hwft : ∀ (q : Path) (c' : Value), EnvRead t q c' → c'.toBC.WellFormed D Δ.toBC) :
    Env.SubjectCoveredBM12 D Δ Θ t π := by
  obtain ⟨P₁, P₂, c, Α, inside, m, hπ, hrc, hf, hwf, hsc⟩ := h
  obtain ⟨pp, Pp⟩ := p
  by_cases hd : Path.Disjoint ⟨pp, Pp⟩ ⟨π.pos, P₁⟩
  · exact ⟨P₁, P₂, c, Α, inside, m, hπ, (EnvWrite.read_disjoint hw hd).mpr hrc, hf, hwf, hsc⟩
  · have hd' : Path.IsPrefix ⟨pp, Pp⟩ ⟨π.pos, P₁⟩ ∨ Path.IsPrefix ⟨π.pos, P₁⟩ ⟨pp, Pp⟩ := by
      by_cases h1 : Path.IsPrefix ⟨pp, Pp⟩ ⟨π.pos, P₁⟩
      · exact .inl h1
      · exact .inr (Classical.byContradiction fun h2 => hd ⟨h1, h2⟩)
    rcases hd' with ⟨hpos, R, hR⟩ | ⟨hpos, R, hR⟩
    · -- the write is at or above the cover's node
      simp only at hpos hR
      subst hpos
      rcases R with _ | ⟨e, S⟩
      · -- at the node
        simp only [List.append_nil] at hR
        subst hR
        cases EnvRead.det hr hrc
        have hrt : EnvRead t ⟨π.pos, Pp⟩ new := by
          have h' := (EnvWrite.read_append (π' := []) (r := new) hw).mpr (.base rfl rfl)
          simpa using h'
        obtain ⟨m', hm'⟩ := hsee _ _ hsc
        have hlt := hsub Α
        exact ⟨Pp, P₂, new, Α, inside, m', hπ, hrt, .subtype hlt hf, hwft _ _ hrt, hm'⟩
      · -- strictly above: the node is read through the same children
        subst hR
        obtain ⟨y, hy, hyc⟩ := EnvRead.split hrc
        cases EnvRead.det hy hr
        have hyc' : Read new (e :: S) c := (hsh.read).mpr hyc
        have hrt : EnvRead t ⟨π.pos, Pp ++ e :: S⟩ c := (EnvWrite.read_append hw).mpr hyc'
        exact ⟨Pp ++ e :: S, P₂, c, Α, inside, m, hπ, hrt, hf, hwf, hsc⟩
    · -- the write is strictly below or at the node
      simp only at hpos hR
      subst hpos
      subst hR
      obtain ⟨v₁, v₁', hr₁, hw₁, hw₀⟩ := EnvWrite.split hw
      cases EnvRead.det hr₁ hrc
      obtain ⟨y, hy, hyo⟩ := EnvRead.split hr
      cases EnvRead.det hy hrc
      have hrt : EnvRead t ⟨π.pos, P₁⟩ v₁' := by
        have h' := (EnvWrite.read_append (π' := []) (r := v₁') hw₀).mpr (.base rfl rfl)
        simpa using h'
      obtain ⟨m', hm'⟩ := Value.BcSeeAt.write_m12 hsee hsc hw₁ hyo
      have hlt := Write.subtype_back_le (D := D) (Γ := Θ) hw₁ hyo hsub (hvw _ _ hrc) Α
      exact ⟨P₁, P₂, v₁', Α, inside, m', hπ, hrt, .subtype hlt hf, hwft _ _ hrt, hm'⟩

end BorrowCheck.LLBCA

end
