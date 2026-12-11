module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.RenameInv
public import BorrowCheck.LLBCA.Proofs.Sim.Call.Framing.Reorganization.RenamingFrame
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SameShapeWrite
import all BorrowCheck.LLBCA.Proofs.Sim.Reorg.Substitution

/-!
# Caller frames and `var` payloads across a reveal

The facts a function body needs about a reveal (Eval-Match-Adt in a callee): the
normalization of `reveal_normalize` (Reorg-SubstLifetimes along a permutation fixing the
lifetimes of the context) and the plain unfold keep the caller frames and the frozenness of the
`var` payloads.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- `BCValueAllFrozenDeep` along a permutation of the lifetimes mapping the frozen lifetimes of
    `Γ` to frozen lifetimes of `Γ'`. -/
theorem BCValueAllFrozenDeep.substLifetimes_perm_to (ρ : Equiv.Perm Lifetime)
    {Γ Γ' : BC.LftCtx} (hρ : ∀ a ∈ Γ.frozen, ρ a ∈ Γ'.frozen) {τ : BC.Ty}
    (h : BCValueAllFrozenDeep Γ τ) : BCValueAllFrozenDeep Γ' (τ.substLifetimes ρ) :=
  BCValueAllFrozenDeep.mono (fun a ha => by
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
      exact hρ b hb)
    (BCValueAllFrozenDeep.substLifetimes_perm ρ τ h)

theorem BC.LftFrozenOpt.map_perm (ρ : Equiv.Perm Lifetime) {Γ Γ' : BC.LftCtx}
    (hρ : ∀ a ∈ Γ.frozen, ρ a ∈ Γ'.frozen) {α : Option Lifetime}
    (h : BC.LftFrozenOpt Γ α) : BC.LftFrozenOpt Γ' (α.map ρ) := by
  cases α with
  | none => exact h.elim
  | some a => exact hρ a h

mutual
/-- `Value.Frozen` along a permutation of the lifetimes mapping the frozen lifetimes of `Γ` to
    frozen lifetimes of `Γ'`. -/
theorem Value.Frozen.substLifetimes_perm (ρ : Equiv.Perm Lifetime) {Γ Γ' : BC.LftCtx}
    (hρ : ∀ a ∈ Γ.frozen, ρ a ∈ Γ'.frozen) :
    ∀ (v : Value), v.Frozen Γ → (v.substLifetimes ρ).Frozen Γ'
  | .lit _ _, _ => by simp only [Value.substLifetimes, Value.Frozen]
  | .var _ v, h => by
      simp only [Value.substLifetimes, Value.Frozen] at h ⊢
      exact Value.Frozen.substLifetimes_perm ρ hρ v h
  | .tuple vs, h => by
      simp only [Value.substLifetimes, Value.Frozen] at h ⊢
      exact Values.Frozen.substLifetimes_perm ρ hρ vs h
  | .mutLoan _ _ _ _ _ τs, h => by
      simp only [Value.substLifetimes, Value.Frozen, List.forall_mem_map] at h ⊢
      exact ⟨hρ _ h.1, hρ _ h.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.1,
        fun τ hτ => BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ (h.2.2.2 τ hτ)⟩
  | .mutBorrow _ _ _ _ _ v, h => by
      simp only [Value.substLifetimes, Value.Frozen] at h ⊢
      exact ⟨hρ _ h.1, BC.LftFrozenOpt.map_perm ρ hρ h.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2.1,
        Value.Frozen.substLifetimes_perm ρ hρ v h.2.2.2.2⟩
  | .deadMutBorrow _ _ _ _ _ none, h => by
      simp only [Value.substLifetimes, Value.Frozen] at h ⊢
      exact ⟨BC.LftFrozenOpt.map_perm ρ hρ h.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2.2⟩
  | .deadMutBorrow _ _ _ _ _ (some v), h => by
      simp only [Value.substLifetimes, Value.Frozen] at h ⊢
      exact ⟨BC.LftFrozenOpt.map_perm ρ hρ h.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2.2.1,
        Value.Frozen.substLifetimes_perm ρ hρ v h.2.2.2.2.2⟩
  | .cyclicMutLoan _ _ _ _ _ _, h => by
      simp only [Value.Frozen] at h
  | .cyclicMutBorrow _ _ _ _ _ _ _ v, h => by
      simp only [Value.substLifetimes, Value.Frozen] at h ⊢
      exact ⟨BC.LftFrozenOpt.map_perm ρ hρ h.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2.2.1,
        Value.Frozen.substLifetimes_perm ρ hρ v h.2.2.2.2.2⟩
  | .pinnedMutBorrow _ _ _ _ _ _ v, h => by
      simp only [Value.substLifetimes, Value.Frozen] at h ⊢
      exact h.1.elim
  | .virtualMutLoan _ _ v _ τs, h => by
      simp only [Value.substLifetimes, Value.Frozen, List.forall_mem_map] at h ⊢
      exact ⟨hρ _ h.1, hρ _ h.2.1, Value.Frozen.substLifetimes_perm ρ hρ v h.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2.1,
        fun τ hτ => BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ (h.2.2.2.2 τ hτ)⟩
  | .fakeMutLoan _ v, h => by
      simp only [Value.substLifetimes, Value.Frozen] at h ⊢
      exact ⟨BC.LftFrozenOpt.map_perm ρ hρ h.1, Value.Frozen.substLifetimes_perm ρ hρ v h.2⟩
  | .shrLoan _ _ _ v, h => by
      simp only [Value.substLifetimes, Value.Frozen] at h ⊢
      exact ⟨h.1.imp id (BC.LftFrozenOpt.map_perm ρ hρ),
        Value.Frozen.substLifetimes_perm ρ hρ v h.2⟩
  | .shrBorrow _ _ _ _ _, h => by
      simp only [Value.substLifetimes, Value.Frozen] at h ⊢
      exact ⟨hρ _ h.1, BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.1,
        BC.LftFrozenOpt.map_perm ρ hρ h.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2⟩
  | .deadShrBorrow _ _ _ none, h => by
      simp only [Value.substLifetimes, Value.Frozen] at h ⊢
      exact ⟨BC.LftFrozenOpt.map_perm ρ hρ h.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2⟩
  | .deadShrBorrow _ _ _ (some v), h => by
      simp only [Value.substLifetimes, Value.Frozen] at h ⊢
      exact ⟨BC.LftFrozenOpt.map_perm ρ hρ h.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.1,
        Value.Frozen.substLifetimes_perm ρ hρ v h.2.2.2⟩
  | .resBorrow _ _ _ _ _ τs _ _ _ _, h => by
      simp only [Value.substLifetimes, Value.Frozen, List.forall_mem_map] at h ⊢
      exact ⟨hρ _ h.1, hρ _ h.2.1, hρ _ h.2.2.1, BC.LftFrozenOpt.map_perm ρ hρ h.2.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2.2.2.2.1,
        fun τ hτ => BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ (h.2.2.2.2.2.2.2 τ hτ)⟩
  | .activatedResBorrow _ _ _ _ v, h => by
      simp only [Value.substLifetimes, Value.Frozen] at h ⊢
      exact ⟨BC.LftFrozenOpt.map_perm ρ hρ h.1, BC.LftFrozenOpt.map_perm ρ hρ h.2.1,
        Value.Frozen.substLifetimes_perm ρ hρ v h.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2.2⟩
  | .cyclicResBorrow _ _ _ _ _ _ _ τs, h => by
      simp only [Value.substLifetimes, Value.Frozen, List.forall_mem_map] at h ⊢
      exact ⟨hρ _ h.1, BC.LftFrozenOpt.map_perm ρ hρ h.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2.2.1,
        fun τ hτ => BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ (h.2.2.2.2.2 τ hτ)⟩
  | .resLoan _ _ _ _ _ v _ _ _ _ τs, h => by
      simp only [Value.substLifetimes, Value.Frozen, List.forall_mem_map] at h ⊢
      exact ⟨hρ _ h.1, BC.LftFrozenOpt.map_perm ρ hρ h.2.1, hρ _ h.2.2.1,
        BC.LftFrozenOpt.map_perm ρ hρ h.2.2.2.1,
        Value.Frozen.substLifetimes_perm ρ hρ v h.2.2.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2.2.2.2.1,
        fun τ hτ => BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ (h.2.2.2.2.2.2.2 τ hτ)⟩
  | .activatedResLoan _ _ _ _ _ v, h => by
      simp only [Value.substLifetimes, Value.Frozen] at h ⊢
      exact ⟨BC.LftFrozenOpt.map_perm ρ hρ h.1, BC.LftFrozenOpt.map_perm ρ hρ h.2.1,
        Value.Frozen.substLifetimes_perm ρ hρ v h.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2.2.2⟩
  | .cyclicResLoan _ _ _ _ _ _ τs v, h => by
      simp only [Value.substLifetimes, Value.Frozen, List.forall_mem_map] at h ⊢
      exact ⟨hρ _ h.1, hρ _ h.2.1, Value.Frozen.substLifetimes_perm ρ hρ v h.2.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2.2.1,
        fun τ hτ => BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ (h.2.2.2.2 τ hτ)⟩
  | .box v, h => by
      simp only [Value.substLifetimes, Value.Frozen] at h ⊢
      exact Value.Frozen.substLifetimes_perm ρ hρ v h
  | .adt _ _ cons αs? τs vs _ _ _, h => by
      simp only [Value.substLifetimes, Value.Frozen] at h ⊢
      refine ⟨Values.Frozen.substLifetimes_perm ρ hρ vs h.1, fun hc => ?_⟩
      obtain ⟨αs, θ₀, rfl, hα, hτ, hθ⟩ := h.2 hc
      refine ⟨αs.map (fun α => α.map ρ), θ₀.substLifetimes ρ, rfl, ?_, ?_,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ hθ⟩
      · intro α hα'
        obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hα'
        exact BC.LftFrozenOpt.map_perm ρ hρ (hα a ha)
      · intro τ hτ'
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hτ'
        exact BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ (hτ t ht)
  | .variants T n τs vs V, h => by
      have he : Value.substLifetimes ρ (.variants T n τs vs V) =
          .variants T n (τs.map (BC.Ty.substLifetimes ρ)) (vs.map (Value.substLifetimes ρ))
            (V.map (Option.map (List.map (BC.Ty.substLifetimes ρ)))) := by
        simp only [Value.substLifetimes, Value.variants.injEq, true_and]
        congr 1
        funext υs?
        cases υs? with
        | none => rfl
        | some => rfl
      rw [he]
      simp only [Value.Frozen] at h ⊢
      refine ⟨Values.Frozen.substLifetimes_perm ρ hρ vs h.1, ?_⟩
      have h₂ := BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2
      rwa [BC.Ty.substLifetimes_variants] at h₂
  | .bot none _, _ => by simp only [Value.substLifetimes, Value.Frozen]
  | .bot (some v) _, h => by
      simp only [Value.substLifetimes, Value.Frozen] at h ⊢
      exact Value.Frozen.substLifetimes_perm ρ hρ v h
  | .fnPtr _ τs _ _, h => by
      simp only [Value.substLifetimes, Value.Frozen, List.forall_mem_map] at h ⊢
      exact ⟨fun τ hτ => BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ (h.1 τ hτ),
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2⟩
  | .ifThenElse _ _ v _ _, h => by
      simp only [Value.substLifetimes, Value.Frozen] at h ⊢
      exact ⟨Value.Frozen.substLifetimes_perm ρ hρ v h.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.1,
        BCValueAllFrozenDeep.substLifetimes_perm_to ρ hρ h.2.2⟩

theorem Values.Frozen.substLifetimes_perm (ρ : Equiv.Perm Lifetime) {Γ Γ' : BC.LftCtx}
    (hρ : ∀ a ∈ Γ.frozen, ρ a ∈ Γ'.frozen) :
    ∀ (vs : List Value), Values.Frozen Γ vs →
      Values.Frozen Γ' (vs.map (Value.substLifetimes ρ))
  | [], _ => by simp only [List.map_nil, Values.Frozen]
  | v :: vs, h => by
      simp only [List.map_cons, Values.Frozen] at h ⊢
      exact ⟨Value.Frozen.substLifetimes_perm ρ hρ v h.1,
        Values.Frozen.substLifetimes_perm ρ hρ vs h.2⟩
end

/-- The frozenness of the `var` payloads survives a renaming along a permutation that fixes the
    frozen lifetimes of `Γ₀`. -/
theorem Env.varsFrozen_substLifetimes_perm (ρ : Equiv.Perm Lifetime) {Γ₀ : BC.LftCtx}
    (hρ : ∀ a ∈ Γ₀.frozen, ρ a = a) {Ω : Env}
    (hv : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∀ b ∈ (Ω.substLifetimes ρ).bindings, ∀ {P name w},
      Read b.2 P (.var name w) → w.Frozen Γ₀ := by
  intro b hb P name w hr
  rw [Call.rename_bindings] at hb
  obtain ⟨⟨x, v⟩, hmem, rfl⟩ := List.mem_map.mp hb
  obtain ⟨w₀, hr₀, hw₀⟩ := Read.substLifetimes_inv ρ P hr
  cases w₀ with
  | var name₀ u =>
      simp only [Value.substLifetimes, Value.var.injEq] at hw₀
      obtain ⟨rfl, rfl⟩ := hw₀
      exact Value.Frozen.substLifetimes_perm ρ (fun a ha => by rw [hρ a ha]; exact ha) u
        (hv _ hmem hr₀)
  | deadMutBorrow _ _ _ _ _ o =>
      cases o with
      | none => simp [] at hw₀
      | some u => simp [] at hw₀
  | deadShrBorrow _ _ _ o =>
      cases o with
      | none => simp [] at hw₀
      | some u => simp [] at hw₀
  | lit | tuple | mutLoan | mutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow
  | resBorrow | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan
  | cyclicResLoan | box | adt | fnPtr | ifThenElse | variants =>
      simp [Value.substLifetimes] at hw₀
  | bot o τ =>
      cases o with
      | none => simp [Value.substLifetimes] at hw₀
      | some u => simp [Value.substLifetimes] at hw₀

/-- Unfolding a folded value in place (its fields kept) keeps the frozenness of the `var`
    payloads: the payloads of the unfolded value are those of the folded one. -/
theorem Env.varsFrozen_unfoldWrite {Γ₀ : BC.LftCtx} {Ω Ω' : Env} {π : Path}
    {T : String} {n : Nat} {αs : Option AdtHeader} {τs τs' : List BC.Ty}
    {υs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hr : EnvRead Ω π (.adt T n false αs τs υs ηs ζ φ))
    (hw : EnvWrite Ω π (.adt T n true none τs' υs [] none false) Ω')
    (hn : PathElem.var ∉ π.projs)
    (hv : ∀ b ∈ Ω.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀) :
    ∀ b ∈ Ω'.bindings, ∀ {P name w}, Read b.2 P (.var name w) → w.Frozen Γ₀ := by
  have henv : ∀ {ρ name payload}, EnvRead Ω ρ (.var name payload) → payload.Frozen Γ₀ := by
    intro ρ name payload h
    cases h with
    | base hl hrd =>
        obtain ⟨b, hb, hb₂⟩ := Option.map_eq_some_iff.mp hl
        exact hv b (List.mem_of_getElem? hb) (hb₂ ▸ hrd)
  have hnew : ∀ payload ∈ Call.varPayloads (.adt T n true none τs' υs [] none false),
      payload.Frozen Γ₀ := by
    intro payload hp
    obtain ⟨name, Q, hq⟩ := Call.mem_payloads_read _ hp
    cases Q with
    | nil => cases Read.eq_of_nil hq
    | cons e Q =>
        obtain ⟨c, hc, hcq⟩ := Read.cons_iff.mp hq
        have hc' : (Value.adt T n false αs τs υs ηs ζ φ).childAt e = some c := by
          cases e with
          | field f => simpa only [Value.childAt] using hc
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
        exact henv (hr.append (Read.cons_iff.mpr ⟨c, hc', hcq⟩))
  intro b hb P name w hrd
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
  exact hw.var_payload_property henv hn hnew (EnvRead.base (π := ⟨i, P⟩)
    (by simp only [Env.lookup, List.getElem?_eq_getElem hi, Option.map_some]) hrd)

end BorrowCheck.LLBCA

end
