module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalk
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGE123Def
public import BorrowCheck.BC.Proofs.SnapErase

@[expose] public section

/-! # VGE: the value-level guided erasure (round m123D)

Proof-only (`reports/bc3-wD-m123.md`, design `reports/bc3-wC-m117.md` §5 (b), §6). A value-level
counterpart of `BC.SnapErasure`: a value is rewritten by

* **hides** — a visible shared loan whose lifetime is subsumed (live) at the index becomes hidden
  (Subtype-SharedLoan with `vis' = false`);
* **stored-type extensions** — the stored future sequence of a loan / the promise sequence of a
  reserved borrow is extended by one erased view (Subtype-MutableLoan, -ReservedBorrow, …), and the
  stored single views of dead / pinned / cyclic / activated borrows and loans and of the inactive
  branch of a conditional are moved to an erased view (their own rules);
* **in-place unfolds** — a folded ADT with no hidden lifetime becomes a constructor value with the
  same fields (Subtype-Adt with `cons = false`, `cons' = true`);

closed under the congruences of the loan spine. Every constructor is ONE LLBCα rule instance (its
side premises are carried by the constructor), so `Value.VGE_m123D.subtype` is immediate.

The relation is indexed by the LLBCα index (the index of well-formedness and of the LLBCα rules:
`filterLe (some α₀)` below a live mutable borrow and a reserved loan's content, `filterLe (some β₀)`
for a reserved borrow's promise, `insert δ` below a visible shared loan). BC's erasure flows at the
CURRENT lifetimes (`filterLe α`, `filterLe β`), which are below the initial ones, so an erasure
guiding a VGE always sits at an index contained in VGE's.

What VGE never does (and what makes the counts and the rider work): it creates or removes no
borrow, loan, bottom or variable node; it never changes a borrow's header (loan id, lifetimes,
promise); it never re-reserves a loan; it never releases the content of a virtual mutable loan.
-/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

theorem Values.hidden_mem_m123D {η : Lifetime} :
    ∀ {vs : List Value} {i : Nat} (hi : i < vs.length), η ∈ vs[i].hidden → η ∈ Values.hidden vs
  | _ :: _, 0, _, h => by simp only [Values.hidden, List.mem_append]; exact .inl h
  | _ :: vs, i + 1, hi, h => by
      simp only [Values.hidden, List.mem_append]
      exact .inr (Values.hidden_mem_m123D (vs := vs) (by simp at hi; omega) h)

theorem latestFuture_append_m123D : ∀ (τ₀ τ' : BC.Ty) (τs : List BC.Ty),
    latestFuture τ₀ (τs ++ [τ']) = τ'
  | _, _, [] => rfl
  | _, τ', τ :: τs => by
      simp only [List.cons_append, latestFuture]
      exact latestFuture_append_m123D τ τ' τs

theorem StoredErase_m123D.prefix_m123D {Γ : BC.LftCtx} {τ₀ : BC.Ty} {τs τs' : List BC.Ty}
    (h : StoredErase_m123D D Γ τ₀ τs τs') : List.IsPrefix τs τs' := by
  rcases h with rfl | ⟨τ', X, rfl, -⟩
  · exact List.prefix_refl _
  · exact List.prefix_append _ _

namespace Value.VGE_m123D

variable {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-- **Every VGE is an LLBCα subtyping at its index, for every loan set** (round m123D). -/
theorem subtype {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v') :
    ∀ Λ : Finset LoanId, Subtype D Δ Γ A Λ v v' := by
  induction h with
  | refl => exact fun _ => .refl rfl
  | hide hs _ ih =>
      obtain ⟨γ, hγ, hle, -⟩ := hs
      exact fun Λ => .shrLoan rfl rfl .refl (fun _ => .inr ⟨γ, hγ, hle⟩) (ih _)
  | shrLoan hvis _ ih => exact fun Λ => .shrLoan rfl rfl .refl hvis (ih _)
  | box _ ih => exact fun Λ => .box rfl rfl (ih Λ)
  | fakeMutLoan _ ih => exact fun Λ => .fakeMutLoan rfl rfl .refl (ih Λ)
  | tuple hlen _ ih => exact fun Λ => .tuple rfl rfl hlen (fun i hi => ih i hi _)
  | mutBorrow _ ih => exact fun Λ => .mutBorrow rfl rfl .refl .refl (ih _)
  | mutLoan hse hseq hvis =>
      exact fun Λ => .mutLoan rfl rfl .refl hse.prefix_m123D hseq hvis
  | cyclicMutLoan hse hseq hvis =>
      exact fun Λ => .cyclicMutLoan rfl rfl .refl hse.prefix_m123D hseq hvis
  | virtualMutLoan hse hseq hty hfg =>
      exact fun Λ => .virtualMutLoan rfl rfl .refl hse.prefix_m123D (.refl rfl) hseq hty hfg
  | deadMutBorrow _ hc => exact fun Λ => .deadMutBorrow rfl rfl .refl .refl hc
  | cyclicMutBorrow _ hc => exact fun Λ => .cyclicMutBorrow rfl rfl .refl .refl hc
  | pinnedMutBorrow _ hc => exact fun Λ => .pinnedMutBorrow rfl rfl .refl .refl hc
  | resBorrow hse hseq hres =>
      exact fun Λ => .resBorrow rfl rfl .refl .refl hse.prefix_m123D hseq .refl hres
  | cyclicResBorrow hse hseq =>
      exact fun Λ => .cyclicResBorrow rfl rfl .refl hse.prefix_m123D .refl hseq
  | activatedResBorrow _ hrb hb => exact fun Λ => .activatedResBorrow rfl rfl hrb (.refl rfl) hb
  | resLoan _ hse hseq hd hfg hg hvis ih =>
      exact fun Λ => .resLoan rfl rfl .refl .refl .refl (ih _) hse.prefix_m123D hseq hd hfg hg hvis
  | cyclicResLoan hse hseq hvis =>
      exact fun Λ => .cyclicResLoan rfl rfl .refl hse.prefix_m123D hseq hvis
  | activatedResLoan _ _ hrl hd hl => exact fun Λ => .activatedResLoan rfl rfl hrl hd (.refl rfl) hl
  | ifThenElse _ _ hτ ih => exact fun Λ => .ifThenElse rfl rfl (ih Λ) hτ
  | cons hlen _ ih =>
      exact fun Λ => .adt rfl rfl (by simp) (by simp) rfl (fun _ _ => BC.Compat.reflOld rfl)
        (fun _ _ _ _ h => by cases h) (fun h => absurd rfl h) (by simp) (by simp)
        (fun h => absurd rfl h) hlen (fun k hk => ih k hk _) (fun h => by cases h)
  | unfold hlen hT _ _ ih =>
      exact fun Λ => .adt rfl rfl (by simp) (by simp) rfl (fun _ _ => BC.Compat.reflOld rfl)
        (fun _ _ _ _ _ h => by cases h) (fun h => absurd rfl h) (by simp) (by simp)
        (fun _ => hT) hlen (fun k hk => ih k hk _) (fun h => by cases h)
  | variants hlen _ hE hpt hside ih =>
      obtain ⟨X, hE⟩ := hE
      obtain ⟨V₂, hV₂, hVV, hnone, hlens, -⟩ := BC.SnapErasure.inv_variants hE
      obtain ⟨-, -, rfl⟩ := BC.Ty.variants.inj hV₂
      obtain ⟨hn, T_d, hd, hτ, hVl⟩ := hside
      exact fun Λ => .variants rfl rfl hd rfl hτ (fun _ _ => BC.Compat.reflOld rfl) hVV
        (hVV.symm.trans hVl) ((hnone _).mp hn) (fun m hm h => hm ((hnone m).mpr h))
        (fun m μs μs' h => hlens m μs μs' h.1 h.2) (fun m μs μs' h => hpt m μs μs' h.1 h.2) rfl
        (fun m μs' h => absurd ((hnone m).mp h.1) (by rw [h.2]; exact Option.some_ne_none _))
        (fun m μs' h => absurd ((hnone m).mp h.1) (by rw [h.2]; exact Option.some_ne_none _))
        hlen (fun k hk => ih k hk _)

end Value.VGE_m123D

/-! ## Counts, unreserved loans, anchors -/

/-- A list functional built by a binary operation from its head. -/
theorem Values.fold_eq_m123D {β : Type} (F : List Value → β) (f : Value → β) (op : β → β → β)
    (hcons : ∀ v vs, F (v :: vs) = op (f v) (F vs)) :
    ∀ (vs vs' : List Value), vs.length = vs'.length →
      (∀ i (hi : i < vs.length) (hi' : i < vs'.length), f vs'[i] = f vs[i]) → F vs' = F vs
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | v :: vs, v' :: vs', hlen, hp => by
      have h0 := hp 0 (by simp) (by simp)
      simp only [List.getElem_cons_zero] at h0
      rw [hcons, hcons, h0]
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [Values.fold_eq_m123D F f op hcons vs vs' hlen fun i hi hi' =>
        hp (i + 1) (by simp; omega) (by simp; omega)]

/-- A sum over a list is lowered by a pointwise lowering. -/
theorem Values.sum_le_m123D (F : List Value → Nat) (f : Value → Nat)
    (hcons : ∀ v vs, F (v :: vs) = f v + F vs) :
    ∀ (vs vs' : List Value), vs.length = vs'.length →
      (∀ i (hi : i < vs.length) (hi' : i < vs'.length), f vs'[i] ≤ f vs[i]) → F vs' ≤ F vs
  | [], [], _, _ => le_refl _
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | v :: vs, v' :: vs', hlen, hp => by
      rw [hcons, hcons]
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      have h0 := hp 0 (by simp) (by simp)
      have h1 := Values.sum_le_m123D F f hcons vs vs' hlen fun i hi hi' =>
        hp (i + 1) (by simp; omega) (by simp; omega)
      simp only [List.getElem_cons_zero] at h0
      omega

/-- A conjunction over a list is transported by a pointwise implication. -/
theorem Values.all_imp_m123D (P : List Value → Prop) (p q : Value → Prop) (Q : List Value → Prop)
    (hP : ∀ v vs, P (v :: vs) ↔ p v ∧ P vs) (hQ : ∀ v vs, Q (v :: vs) ↔ q v ∧ Q vs)
    (hnil : Q []) :
    ∀ (vs vs' : List Value), vs.length = vs'.length →
      (∀ i (hi : i < vs.length) (hi' : i < vs'.length), p vs[i] → q vs'[i]) → P vs → Q vs'
  | [], [], _, _, _ => hnil
  | [], _ :: _, h, _, _ => by simp at h
  | _ :: _, [], h, _, _ => by simp at h
  | v :: vs, v' :: vs', hlen, hp, h => by
      rw [hP] at h
      rw [hQ]
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      exact ⟨hp 0 (by simp) (by simp) h.1, Values.all_imp_m123D P p q Q hP hQ hnil vs vs' hlen
        (fun i hi hi' => hp (i + 1) (by simp; omega) (by simp; omega)) h.2⟩

namespace Value.VGE_m123D

variable {Δ : TyVarCtx} {Γ : BC.LftCtx}

/-- **The unreserved loans are those of the source** (round m123D): VGE never changes a
    reservation flag. -/
theorem resFalseLoans_eq {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v') :
    v'.resFalseLoans = v.resFalseLoans := by
  induction h with
  | refl => rfl
  | hide _ _ ih | shrLoan _ _ ih | box _ ih | fakeMutLoan _ ih | mutBorrow _ ih
  | ifThenElse _ _ _ ih =>
      simp only [Value.resFalseLoans, ih]
  | resLoan _ _ _ _ _ _ _ ih => simp only [Value.resFalseLoans, ih]
  | tuple hlen _ ih | cons hlen _ ih | unfold hlen _ _ _ ih | variants hlen _ _ _ _ ih =>
      simp only [Value.resFalseLoans]
      exact Values.fold_eq_m123D Values.resFalseLoans Value.resFalseLoans (· ++ ·)
        (fun _ _ => by simp [Values.resFalseLoans]) _ _ hlen fun i hi _ => ih i hi
  | @deadMutBorrow A α τ_p_0 τ_p τ_c_0 τ_c τ_c' v? _ _ =>
      cases v? with
      | none => simp [Value.resFalseLoans]
      | some w => simp [Value.resFalseLoans]
  | mutLoan | cyclicMutLoan | virtualMutLoan | cyclicMutBorrow | pinnedMutBorrow | resBorrow
  | cyclicResBorrow | activatedResBorrow | cyclicResLoan | activatedResLoan =>
      simp [Value.resFalseLoans]

theorem resKept {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v') :
    v.ResKept v' := fun r hr => by rw [h.resFalseLoans_eq]; exact hr

/-- **The fold anchors** (round m123D): dead and contained anchors are kept (an unfold drops the
    node's anchor, which only helps). -/
theorem anchors {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v') :
    ∀ Γa : BC.LftCtx, (v.AnchorsDead Γa → v'.AnchorsDead Γa) ∧
      (v.AnchorsContained Γa → v'.AnchorsContained Γa) := by
  induction h with
  | refl => exact fun _ => ⟨id, id⟩
  | hide _ _ ih | shrLoan _ _ ih | box _ ih | fakeMutLoan _ ih | ifThenElse _ _ _ ih =>
      intro Γa
      simp only [Value.AnchorsDead, Value.AnchorsContained]
      exact ih Γa
  | mutBorrow _ ih | resLoan _ _ _ _ _ _ _ ih =>
      intro Γa
      simp only [Value.AnchorsDead, Value.AnchorsContained]
      exact ⟨(ih Γa).1, fun hc => ⟨(ih _).1 hc.1, (ih Γa).2 hc.2⟩⟩
  | tuple hlen _ ih | variants hlen _ _ _ _ ih =>
      intro Γa
      simp only [Value.AnchorsDead, Value.AnchorsContained]
      exact ⟨Values.all_imp_m123D _ _ _ _ (fun _ _ => by simp [Values.AnchorsDead])
          (fun _ _ => by simp [Values.AnchorsDead]) trivial _ _ hlen
          (fun i hi _ => (ih i hi Γa).1),
        Values.all_imp_m123D _ _ _ _ (fun _ _ => by simp [Values.AnchorsContained])
          (fun _ _ => by simp [Values.AnchorsContained]) trivial _ _ hlen
          (fun i hi _ => (ih i hi Γa).2)⟩
  | cons hlen _ ih | unfold hlen _ _ _ ih =>
      intro Γa
      simp only [Value.AnchorsDead, Value.AnchorsContained]
      exact ⟨fun hd => ⟨.emptyDead rfl, Values.all_imp_m123D _ _ _ _
          (fun _ _ => by simp [Values.AnchorsDead]) (fun _ _ => by simp [Values.AnchorsDead])
          trivial _ _ hlen (fun i hi _ => (ih i hi Γa).1) hd.2⟩,
        Values.all_imp_m123D _ _ _ _ (fun _ _ => by simp [Values.AnchorsContained])
          (fun _ _ => by simp [Values.AnchorsContained]) trivial _ _ hlen
          (fun i hi _ => (ih i hi Γa).2)⟩
  | @deadMutBorrow A α τ_p_0 τ_p τ_c_0 τ_c τ_c' v? _ _ =>
      intro Γa
      cases v? with
      | none => exact ⟨fun _ => by simp [Value.AnchorsDead], fun _ => by simp [Value.AnchorsContained]⟩
      | some w =>
          simp only [Value.AnchorsDead, Value.AnchorsContained]
          exact ⟨id, id⟩
  | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow =>
      exact fun _ => ⟨fun _ => by simp [Value.AnchorsDead], fun _ => by simp [Value.AnchorsContained]⟩
  | virtualMutLoan | cyclicMutBorrow | pinnedMutBorrow | activatedResBorrow | cyclicResLoan
  | activatedResLoan =>
      intro Γa
      simp only [Value.AnchorsDead, Value.AnchorsContained]
      exact ⟨id, id⟩


/-- **VGE keeps R10.3** (round m490B, the VGE-FFAR lemma of `reports/bc3-wI-m488.md` cp. 2): VGE
    never creates nor re-heads a fold — a folded node of the source is kept (`refl`) or unfolded in
    place into a constructor value (`unfold`, no header) — and it keeps every field of a constructed
    node, so every folded node of the target is one of the source with the same fields. In any
    context. -/
theorem ffar_m490B {A : BC.LftSet} {v v' : Value} (h : Value.VGE_m123D D Δ Γ A v v')
    {Γ' : BC.LftCtx} (hv : v.FFAR D Δ Γ') : v'.FFAR D Δ Γ' := by
  induction h with
  | refl => exact hv
  | hide _ _ ih | shrLoan _ _ ih | box _ ih | fakeMutLoan _ ih | mutBorrow _ ih
  | ifThenElse _ _ _ ih =>
      simp only [Value.FFAR] at hv ⊢
      exact ih hv
  | resLoan _ _ _ _ _ _ _ ih =>
      simp only [Value.FFAR] at hv ⊢
      exact ih hv
  | tuple hlen _ ih | variants hlen _ _ _ _ ih =>
      simp only [Value.FFAR] at hv ⊢
      exact Values.FFAR.of_get fun k hk => ih k (by omega) (hv.get k (by omega))
  | cons hlen _ ih =>
      unfold Value.FFAR at hv ⊢
      exact ⟨(fun _ _ _ hc => nomatch hc),
        Values.FFAR.of_get fun k hk => ih k (by omega) (hv.2.get k (by omega))⟩
  | unfold hlen _ _ _ ih =>
      unfold Value.FFAR at hv ⊢
      exact ⟨(fun _ _ _ hc => nomatch hc),
        Values.FFAR.of_get fun k hk => ih k (by omega) (hv.2.get k (by omega))⟩
  | @deadMutBorrow A α τ_p_0 τ_p τ_c_0 τ_c τ_c' v? _ _ =>
      cases v? with
      | none => simp [Value.FFAR]
      | some w =>
          simp only [Value.FFAR] at hv ⊢
          exact hv
  | mutLoan | cyclicMutLoan | resBorrow | cyclicResBorrow => simp [Value.FFAR]
  | virtualMutLoan | cyclicMutBorrow | pinnedMutBorrow | activatedResBorrow | cyclicResLoan
  | activatedResLoan =>
      simp only [Value.FFAR] at hv ⊢
      exact hv

end Value.VGE_m123D

end BorrowCheck.LLBCA

end
