module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldLoanSpineCore250

@[expose] public section

/-! # Activated content along the fold-field WRAP-V arm (round m372B)

Proof-only (`reports/bc3-wB-m372.md`, goal 2: the current-frame restriction of WRAP-V's
fold-field arm). An `SLPathFP` path crosses no activated reserved node, so a path entering a
folded value at a field and continuing along an `SLPathFP` path of the field is in activated
content only when the fold itself is (`Value.inArl_field_m372B`); activated content is closed
under extension (`Value.InArlArbContent.append_m372B`).
-/

namespace BorrowCheck.LLBCA

/-- Activated content is closed under extending the path. -/
theorem Value.InArlArbContent.append_m372B {root : Value} {Q : PathElems}
    (h : root.InArlArbContent Q) (S : PathElems) : root.InArlArbContent (Q ++ S) := by
  obtain ⟨Q₀, R, u, rfl, hr, hu⟩ := h
  exact ⟨Q₀, R ++ S, u, by simp, hr, hu⟩

/-- Peeling one path element at a node that is no activated reserved node. -/
theorem Value.InArlArbContent.cons_m372B {v c : Value} {e : PathElem} {P : PathElems}
    (hc : v.childAt e = some c)
    (hb : ∀ (α : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (c' : Value),
      v ≠ .activatedResBorrow α τ_p β τ_f c')
    (hl : ∀ (α : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty)
      (c' : Value), v ≠ .activatedResLoan α τ_p τ_c β τ_f c')
    (h : v.InArlArbContent (e :: P)) : c.InArlArbContent P := by
  obtain ⟨Q₀, R, u, hP, hr, hu⟩ := h
  cases Q₀ with
  | nil =>
      obtain rfl := Read.det hr (.base rfl rfl)
      exfalso
      rcases hu with ⟨α, τ_p, β, τ_f, c', hu⟩ | ⟨α, τ_p, τ_c, β, τ_f, c', hu⟩
      · exact hb α τ_p β τ_f c' hu
      · exact hl α τ_p τ_c β τ_f c' hu
  | cons e' Q₀ =>
      simp only [List.cons_append, List.cons.injEq] at hP
      obtain ⟨rfl, rfl⟩ := hP
      obtain ⟨c', hc', hr'⟩ := Read.cons_iff.mp hr
      rw [hc] at hc'
      cases hc'
      exact ⟨Q₀, R, u, rfl, hr', hu⟩

/-- **An `SLPathFP` path is in no activated content** (it crosses structural heads, constructed
    ADT fields, fake mutable loans, shared loans and live if-then-else branches only). -/
theorem Value.SLPathFP.not_inArl_m372B {c : Value} {P : PathElems} {P' : BC.PathElems}
    (h : c.SLPathFP P P') : ¬ c.InArlArbContent P := by
  induction h with
  | nil =>
      rintro ⟨Q₀, R, u, hP, -, -⟩
      simp at hP
  | box _ ih =>
      exact fun h => ih (h.cons_m372B rfl (fun _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ _ h => by cases h))
  | mutBorrow _ ih =>
      exact fun h => ih (h.cons_m372B rfl (fun _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ _ h => by cases h))
  | tuple hv _ ih =>
      exact fun h => ih (h.cons_m372B (by simpa [Value.childAt] using hv)
        (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h))
  | adt hv _ ih =>
      exact fun h => ih (h.cons_m372B (by simpa [Value.childAt] using hv)
        (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h))
  | variants _ hv _ ih =>
      exact fun h => ih (h.cons_m372B (by simpa [Value.childAt] using hv)
        (fun _ _ _ _ _ h => by cases h) (fun _ _ _ _ _ _ h => by cases h))
  | fakeMutLoan _ ih =>
      exact fun h => ih (h.cons_m372B rfl (fun _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ _ h => by cases h))
  | shrLoanVis _ ih =>
      exact fun h => ih (h.cons_m372B rfl (fun _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ _ h => by cases h))
  | shrLoanHid _ ih =>
      exact fun h => ih (h.cons_m372B rfl (fun _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ _ h => by cases h))
  | iteT _ ih =>
      exact fun h => ih (h.cons_m372B rfl (fun _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ _ h => by cases h))
  | iteF _ ih =>
      exact fun h => ih (h.cons_m372B rfl (fun _ _ _ _ _ h => by cases h)
        (fun _ _ _ _ _ _ h => by cases h))

/-- **Activated content through a folded value's field**: a path entering the folded value read at
    `Q` at its field `k` and continuing in the field outside activated content is in activated
    content only when `Q` already is. -/
theorem Value.inArl_field_m372B {root c : Value} {Q P' : PathElems} {k : Nat} {T : String}
    {n : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime}
    {ζ : Option Lifetime} {φ : Bool}
    (hrK : Read root Q (.adt T n false hdr τs vs ηs ζ φ)) (hk : vs[k]? = some c)
    (hnc : ¬ c.InArlArbContent P') (h : root.InArlArbContent (Q ++ .field k :: P')) :
    root.InArlArbContent Q := by
  obtain ⟨Q₀, R, u, hP, hr, hu⟩ := h
  rcases List.append_eq_append_iff.mp hP with ⟨a', rfl, ha⟩ | ⟨c', rfl, hc⟩
  · cases a' with
    | nil => simp at ha
    | cons e a'' =>
        simp only [List.cons_append, List.cons.injEq] at ha
        obtain ⟨rfl, rfl⟩ := ha
        exfalso
        obtain ⟨m, hm, hmr⟩ := Read.split hr
        cases Read.det hm hrK
        obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hmr
        simp only [Value.childAt, hk, Option.some.injEq] at hc'
        subst hc'
        exact hnc ⟨a'', R, u, rfl, hcr, hu⟩
  · cases c' with
    | nil => simp at hc
    | cons e c'' =>
        simp only [List.cons_append, List.cons.injEq] at hc
        obtain ⟨rfl, rfl⟩ := hc
        exact ⟨Q₀, c'', u, rfl, hr, hu⟩

end BorrowCheck.LLBCA

end
