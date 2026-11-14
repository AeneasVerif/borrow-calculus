module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.PinnedTransport
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Est.SubtypeDescent
public import BorrowCheck.LLBCA.Proofs.PinsPendingHctx
public import BorrowCheck.LLBCA.Proofs.Anchors
public import BorrowCheck.BC.Proofs.SubstDeclSyntax

/-!
# Stage 8: NCD-pos (design v16 §6.5, P35a), the static fragment

NCD-pos (a) says that a loan whose loan lifetime `λ` is hidden, lying outside every fold hiding
`λ`, is at a ⊥-covered position. Its proof step (2), "up the bound chain", is static: a BC-visible
type of a named binding mentions no hidden lifetime (`Env.HiddenWf`, conjunct 3). At a position
visible in a named binding the bound chain is the binding's own BC view, which has no `⊥` above
the position. So no such loan is there (`Env.ncdPos_visible`).

The other cases (container contents, fold fields) and NCD-pos (b)/(c) and NCD′ are trajectory
statements; see `bc3-migrate-P3.md`, Round 28. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- **NCD-pos (a), visible positions.** A visible mutable loan at a path visible in a named binding
    has a non-hidden loan lifetime. -/
theorem Env.ncdPos_visible {Γ : BC.LftCtx} {Ω : Env} (hhw : Env.HiddenWf Γ Ω) {x : String}
    {root : Value} (hmem : (BC.Binder.named x, root) ∈ Ω.bindings) {P : PathElems}
    (hvis : root.VisibleAlong P) {ℓ : LoanId} {α₀ lam : Lifetime} {τ_f : BC.Value}
    {τs : List BC.Value} (hr : Read root P (.mutLoan true ℓ α₀ lam τ_f τs)) : lam ∉ Ω.hidden := by
  intro hl0
  have hsub := Read.toBC_lifetimes_subset hr hvis
  have hl : lam ∈ (Value.mutLoan true ℓ α₀ lam τ_f τs).toBC.lifetimes := by
    simp [Value.toBC, BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
  have hm : lam ∈ Ω.hidden.toFinset ∩ root.toBC.lifetimes :=
    Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hl0, hsub hl⟩
  rw [hhw.2.2.1 x root hmem] at hm
  exact Finset.notMem_empty _ hm

private theorem foldl_lifetimes_mono {l : List BC.Value} {acc : Finset Lifetime} :
    acc ⊆ l.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
  induction l generalizing acc with
  | nil => exact Finset.Subset.refl _
  | cons x l ih => exact Finset.subset_union_left.trans ih

private theorem foldl_lifetimes_mem {l : List BC.Value} {x : BC.Value} (hx : x ∈ l)
    (acc : Finset Lifetime) : x.lifetimes ⊆ l.foldl (fun acc τ => acc ∪ τ.lifetimes) acc := by
  induction l generalizing acc with
  | nil => cases hx
  | cons y l ih =>
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Finset.subset_union_right.trans foldl_lifetimes_mono
      · exact ih hx _

/-- **The declared field types of a nominal ADT instance mention only its arguments**
    (instantiation introduces no new lifetime, `Value.mem_substDecl_lifetimes`). -/
theorem BC.TypeDecl.fieldTypes_lifetimes_subset {T : String} {T_d : BC.TypeDecl} {n k : Nat}
    {αs : List (Option Lifetime)} {τs : List BC.Value} {f : BC.Value}
    (hf : (T_d.fieldTypes n αs τs [])[k]? = some f) :
    f.lifetimes ⊆ (BC.Value.adt T (αs.map BC.LftVar.ofOpt) τs).lifetimes := by
  intro a ha
  obtain ⟨g, -, rfl⟩ := List.mem_map.mp (List.mem_of_getElem? hf)
  simp only [BC.Value.lifetimes, Finset.mem_union, List.mem_toFinset, List.mem_flatMap]
  rcases BC.Value.mem_substDecl_lifetimes g ha with h | ⟨v, hv, hav⟩
  · left
    obtain ⟨o, ho, he⟩ := List.mem_map.mp h
    obtain rfl : o = some a := by
      cases o with
      | none => simp [BC.LftVar.ofOpt] at he
      | some x => simp [BC.LftVar.ofOpt] at he; rw [he]
    rw [List.append_nil] at ho
    obtain ⟨i, hi, hget⟩ := List.mem_iff_getElem.mp ho
    simp only [List.getElem_mapIdx] at hget
    have hαi : αs[i]? = some (some a) := by
      cases h' : αs[i]? with
      | none => rw [h'] at hget; simp at hget
      | some x => rw [h'] at hget; simp at hget; rw [hget]
    refine ⟨BC.LftVar.ofOpt (some a), List.mem_map_of_mem (List.mem_of_getElem? hαi), ?_⟩
    simp [BC.LftVar.ofOpt, BC.LftVar.toFree?]
  · right
    exact foldl_lifetimes_mem hv _ hav

/-- **A component of a bound has no other lifetimes** (NCD-pos (a), step (2)). -/
theorem BC.Value.BoundStep.lifetimes_subset {D : BC.DeclCtx}
    {σ' σ : BC.Value} (h : BC.Value.BoundStep D σ' σ) : σ'.lifetimes ⊆ σ.lifetimes := by
  cases h with
  | vis hv =>
      cases hv with
      | tuple hi =>
          simp only [BC.Value.lifetimes]
          exact foldl_lifetimes_mem (List.mem_of_getElem? hi) _
      | cons hk =>
          simp only [BC.Value.lifetimes]
          exact foldl_lifetimes_mem (List.mem_of_getElem? hk) _
      | box | mutBorrowCur | mutLoan | shrLoan | resLoanCur | ite0 | ite1 =>
          intro x hx; simp only [BC.Value.lifetimes, Finset.mem_union] at hx ⊢; tauto
  | adtField _ hf => exact BC.TypeDecl.fieldTypes_lifetimes_subset hf
  | resLoanFut | resLoanML | resBorrowMB =>
      intro x hx; simp only [BC.Value.lifetimes, Finset.mem_union] at hx ⊢; tauto

/-- **NCD-pos (a), container case** (design v16 §6.5, P35a, proof step (2)): a visible mutable
    loan with a hidden loan lifetime, at a visible path of a content `c` typed in `Γ^Ω` against a
    hidden-free stored type `σ`, lies below a cover on that path (the forgettability of a node's
    BC view, from a BC `⊥` or a RightForget wrapper of its bound, or a reserved-loan activation
    guard), the loan itself included. -/
theorem Env.ncdPos_content {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {Ω : Env}
    (hX : ∀ x ∈ Ω.hidden, x ∉ Γ.live)
    {c : Value} {σ : BC.Value} {Α : BC.LftSet}
    (hs : BC.SubtypeTF D Δ (Env.hctx Γ Ω) Α c.toBC σ) (hσ : ∀ z ∈ σ.lifetimes, z ∉ Ω.hidden)
    {R : PathElems} {ℓ : LoanId} {α₀ lam : Lifetime} {τ_f : BC.Value} {τs : List BC.Value}
    (hr : Read c R (.mutLoan true ℓ α₀ lam τ_f τs)) (hvis : c.VisibleAlong R)
    (hlam : lam ∈ Ω.hidden) :
    ∃ R₁ y, Read c R₁ y ∧ Value.DescendCover D Δ (Env.hctx Γ Ω) y := by
  rcases SubtypeTF.descendRead hs hr hvis with ⟨Α', σ', hs', hb⟩ | hcov
  · have hlive : ¬ BC.LftDead (Env.hctx Γ Ω) (some lam) := Env.hctx_not_dead_of_hidden hlam
    have hs'' : BC.SubtypeTF D Δ (Env.hctx Γ Ω) Α'
        (.mutLoan ((some lam).bind fun x => pure (BC.LftVar.free x))
          (latestFuture τ_f τs)) σ' := by
      simp only [Value.toBC] at hs'
      exact hs'
    rcases BC.SubtypeTF.mutLoan_bound σ' hs'' hlive with ⟨Α'', i, hf⟩ | ⟨β, τ', hb', hle⟩
    · exact ⟨R, _, hr, .inl ⟨Α'', i, by simp only [Value.toBC]; exact hf⟩⟩
    · exfalso
      obtain ⟨z, rfl, hz⟩ := Env.hctx_lftLe_hidden hX hle lam rfl hlam
      have hsub : ∀ {a b : BC.Value}, Relation.ReflTransGen (BC.Value.BoundStep D) a b →
          a.lifetimes ⊆ b.lifetimes := by
        intro a b h
        induction h with
        | refl => exact Finset.Subset.refl _
        | tail _ hst ih => exact ih.trans (BC.Value.BoundStep.lifetimes_subset hst)
      have hzl : z ∈ (BC.Value.mutLoan ((some z).bind fun x => pure (BC.LftVar.free x))
          τ').lifetimes := by
        simp [BC.Value.lifetimes, BC.LftVar.freeLifetimes, BC.LftVar.toFree?]
      exact hσ z (hsub hb (hsub hb' hzl)) hz
  · exact hcov

end BorrowCheck.LLBCA

end
