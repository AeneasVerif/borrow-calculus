module

public import BorrowCheck.LLBCA.Proofs.Sim.Refinement.Cyclic.Snapshot.CyclicSnapshot
public import BorrowCheck.LLBCA.Proofs.Typing.TransportForgettableBackward
public import BorrowCheck.LLBCA.Proofs.Typing.ForgettableToBC

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # Forgettability along a cyclic representation

`CyclicRepr.forgettable_transport` carries LLBCα forgettability from a value to a cyclic
representation of it, in any weakening `Γe` of the representation context that keeps its
frozen and live lifetimes (the field context of a folded value is one). It goes through
`transportForgettableBackwardFolds`; the `Value.FoldsOk` of the target comes from the source's
own forgettability (`CyclicRepr.foldsOk_of_forgettable`): a folded target keeps the source's
hidden lifetimes and anchor (or is a constructor application, with the empty anchor), and its
fields represent the source's fields, which are forgettable in the field context. Every
statement is body-independent. -/

/-- The field context `Γ ∪ {η⃗, ζ ≤ η⃗}` of a folded value keeps the frozen lifetimes. -/
theorem BC.LftCtx.extend_anchor_frozen (Γ : LftCtx) (ηs : List Lifetime) (ζ : Option Lifetime) :
    (Γ.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
      (⟨some ζ, some η⟩ : BC.LftOptConstraint))).frozen = Γ.frozen := by
  rw [BC.LftCtx.extend_eq_extendPre_of_longer (BC.anchorConstraints_longer ζ ηs)]
  rfl

private theorem CyclicRepr.foldsSub {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γv : LftCtx}
    (hD : D.WellFormed) {v w c c' : Value} {P : PathElems} {Αv Αw : BC.LftSet}
    (hr : Read v P c) (hr' : Read w P c') (hb : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Αv true) (hw : w.WellFormed D Δ Γ Αw true)
    (hwv : w.AllValidLifetimes Γv) (hHL : w.HiddenLive Γ) :
    CyclicRepr.OrdinaryBases D Δ Γ c c' ∧ c.WellFormed D Δ Γ (Value.alphaAt Γ Αv v P) true ∧
      c'.WellFormed D Δ Γ (Value.alphaAt Γ Αw w P) true ∧ c'.AllValidLifetimes Γv ∧
      c'.HiddenLive Γ :=
  ⟨hb.subread hr hr', hv.read_at hr, hw.read_at hr', hwv.read hr',
    fun η hη => hHL η (hr'.hidden_subset η hη)⟩

/-- Forgettability of a cyclic representation from the source's, given the target's
    `Value.FoldsOk`. The source's BC image is forgettable, and the target's is below it. -/
theorem CyclicRepr.forgettable_of_foldsOk {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γv Γe : LftCtx}
    {Αv Αw Αe : BC.LftSet} {inside : Bool} {v w : Value} (hD : D.WellFormed)
    (h : CyclicRepr D Δ Γ v w) (hb : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Αv true) (hw : w.WellFormed D Δ Γ Αw true)
    (hwv : w.AllValidLifetimes Γv) (hHL : w.HiddenLive Γ) (hle : BC.Ctx.Le Γ Γe)
    (hfr : Γ.frozen ⊆ Γe.frozen) (hlive : ∀ x ∈ Γ.live, x ∈ Γe.live)
    (hcov : ∀ β ∈ Αw, inside = true ∨ BC.LftDead Γe β ∨ ∃ γ ∈ Αe, BC.LftLe Γe β γ)
    (hf : Forgettable D Δ Γe Αe inside v) (hfo : w.FoldsOk D Δ Γe Αe inside) :
    Forgettable D Δ Γe Αe inside w := by
  have hHLe : w.HiddenLive Γe := fun η hη => hlive η (hHL η hη)
  have hwE : w.WellFormed D Δ Γe Αw true :=
    hw.mono hD hle hfr (fun h => nomatch h) (fun η _ hl => hlive η hl)
  have hbc : BC.Forgettable D Δ.toBC Γe Αe inside w.toBC :=
    BC.Forgettable.of_subtypeRecCS ((h.toBC_subtype hb (hv.weak hD)).mono hle) (hf.toBC hv)
  cases inside with
  | true =>
      exact (transportForgettableBackwardFolds (Α := Αw) hD hwE hwv rfl
        hbc.change_alpha_inside hHLe hfo.change_alpha_inside).change_alpha_inside
  | false =>
      have hwE' : w.WellFormed D Δ Γe Αe true :=
        hwE.change_alpha_of_hidden (fun β hβ => (hcov β hβ).resolve_left (by simp))
          (fun η hη _ hn => absurd (hHLe η hη) hn)
      exact transportForgettableBackwardFolds hD hwE' hwv rfl hbc hHLe hfo

/-- A cyclic representation of a forgettable value meets `Value.FoldsOk` at the same context,
    index and position. The target's well-formedness index `Αw` is covered by the
    forgettability index `Αe` outside mutable borrows: the two differ only below a shared loan
    the representation hides, whose lifetime the source's forgettability covers. -/
theorem CyclicRepr.foldsOk_of_forgettable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γv : LftCtx}
    (hD : D.WellFormed) {Γe : LftCtx} {Αe : BC.LftSet} {inside : Bool} {v : Value}
    (hf : Forgettable D Δ Γe Αe inside v) :
    ∀ {w : Value} {Αv Αw : BC.LftSet}, CyclicRepr D Δ Γ v w →
      CyclicRepr.OrdinaryBases D Δ Γ v w → v.WellFormed D Δ Γ Αv true →
      w.WellFormed D Δ Γ Αw true → w.AllValidLifetimes Γv → w.HiddenLive Γ →
      BC.Ctx.Le Γ Γe → Γ.frozen ⊆ Γe.frozen → (∀ x ∈ Γ.live, x ∈ Γe.live) →
      (∀ β ∈ Αw, inside = true ∨ BC.LftDead Γe β ∨ ∃ γ ∈ Αe, BC.LftLe Γe β γ) →
      w.FoldsOk D Δ Γe Αe inside := by
  induction hf with
  | var hv _ | lit hv | deadMutBorrow hv _ | mutLoan hv _ | cyclicMutLoan hv _
  | cyclicMutBorrow hv _ _ | pinnedMutBorrow hv _ _ | shrBorrow hv | deadShrBorrow hv
  | resBorrow hv _ | cyclicResBorrow hv _ | cyclicResLoan hv _ | bot hv | fnPtr hv =>
      intro w _ _ h _ _ _ _ _ _ _ _ _
      subst hv
      cases w <;> first | exact True.intro | simp [CyclicRepr] at h
  | virtualMutLoan hv _ _ ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive hcov
      subst hv
      cases w with
      | virtualMutLoan =>
          obtain ⟨rfl, rfl, rfl, -, hc⟩ := h
          obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
            (Read.virtualMutLoan rfl rfl (.base rfl rfl))
            (Read.virtualMutLoan rfl rfl (.base rfl rfl)) hb hv' hw hwv hHL
          simp only [Value.alphaAt] at hv'' hw'
          have := ih hc hb' hv'' hw' hwv' hHL' hle hfr hlive hcov
          exact this
      | _ => simp [CyclicRepr] at h
  | fakeMutLoan hv _ _ ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive hcov
      subst hv
      cases w with
      | fakeMutLoan =>
          obtain ⟨rfl, hc⟩ := h
          obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
            (Read.fakeMutLoan rfl rfl (.base rfl rfl))
            (Read.fakeMutLoan rfl rfl (.base rfl rfl)) hb hv' hw hwv hHL
          simp only [Value.alphaAt] at hv'' hw'
          have := ih hc hb' hv'' hw' hwv' hHL' hle hfr hlive hcov
          exact this
      | _ => simp [CyclicRepr] at h
  | @shrLoan Γe Αe inside _ _ vis _ β hv hallow _ ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive hcov
      subst hv
      cases w with
      | shrLoan vis' ℓ' β' c' =>
          obtain ⟨hvis, hℓ, hβ, hc⟩ := h
          subst ℓ' β'
          obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
            (Read.shrLoan rfl rfl (.base rfl rfl))
            (Read.shrLoan rfl rfl (.base rfl rfl)) hb hv' hw hwv hHL
          simp only [Value.alphaAt] at hv'' hw'
          have hHLe := fun η hη => hlive η (hHL' η hη)
          rcases hvis with rfl | rfl
          · have := ih hc hb' hv'' hw' hwv' hHL' hle hfr hlive (BC.LftSet.cover_ite_insert hcov)
            exact this
          · have hcov' : ∀ b ∈ Αw, inside = true ∨ BC.LftDead Γe b ∨
                ∃ γ ∈ (if vis = true then insert β Αe else Αe), BC.LftLe Γe b γ := by
              intro b hb
              rcases hcov b hb with h | h | ⟨γ, hγ, hl⟩
              · exact Or.inl h
              · exact Or.inr (Or.inl h)
              · refine Or.inr (Or.inr ⟨γ, ?_, hl⟩)
                split
                · exact Finset.mem_insert_of_mem hγ
                · exact hγ
            have hfo := ih hc hb' hv'' (by simpa using hw') hwv' hHL' hle hfr hlive hcov'
            show Value.FoldsOk D Δ Γe (if false = true then insert β Αe else Αe) inside _
            rw [if_neg (by simp)]
            refine hfo.change_alpha (fun b hb => ?_) hHLe
            by_cases hvt : vis = true
            · rw [if_pos hvt] at hb
              rcases Finset.mem_insert.mp hb with rfl | hb
              · exact hallow hvt
              · exact Or.inr (Or.inr ⟨b, hb, BC.LftLe.reflOld rfl⟩)
            · rw [if_neg hvt] at hb
              exact Or.inr (Or.inr ⟨b, hb, BC.LftLe.reflOld rfl⟩)
      | _ => simp [CyclicRepr] at h
  | activatedResBorrow hv _ _ ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive hcov
      subst hv
      cases w with
      | activatedResBorrow =>
          obtain ⟨heq, -, hc⟩ := h
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl, rfl⟩ := heq
          obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
            (Read.activatedResBorrow rfl rfl (.base rfl rfl))
            (Read.activatedResBorrow rfl rfl (.base rfl rfl)) hb hv' hw hwv hHL
          simp only [Value.alphaAt] at hv'' hw'
          have := ih hc hb' hv'' hw' hwv' hHL' hle hfr hlive hcov
          exact this
      | _ => simp [CyclicRepr] at h
  | resLoan hv _ _ _ ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive hcov
      subst hv
      cases w with
      | resLoan =>
          obtain ⟨heq, -, hc⟩ := h
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
          obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
            (Read.resLoan rfl rfl (.base rfl rfl))
            (Read.resLoan rfl rfl (.base rfl rfl)) hb hv' hw hwv hHL
          have := ih hc hb' hv'' hw' hwv' hHL' hle hfr hlive (fun _ _ => Or.inl rfl)
          exact fun _ => this
      | _ => simp [CyclicRepr] at h
  | activatedResLoan hv _ _ ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive hcov
      subst hv
      cases w with
      | activatedResLoan =>
          obtain ⟨heq, -, hc⟩ := h
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl, rfl, rfl⟩ := heq
          obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
            (Read.activatedResLoan rfl rfl (.base rfl rfl))
            (Read.activatedResLoan rfl rfl (.base rfl rfl)) hb hv' hw hwv hHL
          simp only [Value.alphaAt] at hv'' hw'
          have := ih hc hb' hv'' hw' hwv' hHL' hle hfr hlive hcov
          exact this
      | _ => simp [CyclicRepr] at h
  | box hv _ ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive hcov
      subst hv
      cases w with
      | box =>
          obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
            (Read.derefBox rfl rfl (.base rfl rfl))
            (Read.derefBox rfl rfl (.base rfl rfl)) hb hv' hw hwv hHL
          have := ih h hb' hv'' hw' hwv' hHL' hle hfr hlive (fun _ _ => Or.inl rfl)
          exact this
      | _ => simp [CyclicRepr] at h
  | mutBorrow hv _ _ ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive hcov
      subst hv
      cases w with
      | mutBorrow =>
          obtain ⟨rfl, rfl, rfl, rfl, rfl, hc⟩ := h
          obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
            (Read.derefMutBorrow rfl rfl (.base rfl rfl))
            (Read.derefMutBorrow rfl rfl (.base rfl rfl)) hb hv' hw hwv hHL
          have := ih hc hb' hv'' hw' hwv' hHL' hle hfr hlive (fun _ _ => Or.inl rfl)
          exact this
      | _ => simp [CyclicRepr] at h
  | ifThenElse hv _ _ ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive hcov
      subst hv
      cases w with
      | ifThenElse =>
          obtain ⟨rfl, rfl, rfl, -, hc⟩ := h
          obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
            (Read.ifThenElse rfl rfl (.base rfl rfl))
            (Read.ifThenElse rfl rfl (.base rfl rfl)) hb hv' hw hwv hHL
          simp only [Value.alphaAt] at hv'' hw'
          have := ih hc hb' hv'' hw' hwv' hHL' hle hfr hlive hcov
          exact this
      | _ => simp [CyclicRepr] at h
  | @tuple Γe Αe inside _ vs hv _ ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive hcov
      subst hv
      cases w with
      | tuple ws =>
          have h' : CyclicReprList D Δ Γ vs ws := h
          have hlen := h'.forall₂.length_eq
          show Values.FoldsOk D Δ Γe Αe inside ws
          refine Values.FoldsOk.of_get fun k hk => ?_
          have hk' : k < vs.length := hlen ▸ hk
          have hc : CyclicRepr D Δ Γ vs[k] ws[k] := by
            have := h'.getElem? k
            rw [List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hk] at this
            cases this
            assumption
          obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
            (Read.fieldTuple rfl (List.getElem?_eq_getElem hk') rfl (.base rfl rfl))
            (Read.fieldTuple rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))
            hb hv' hw hwv hHL
          simp only [Value.alphaAt, List.getElem?_eq_getElem hk',
            List.getElem?_eq_getElem hk] at hv'' hw'
          have := ih k hk' hc hb' hv'' hw' hwv' hHL' hle hfr hlive hcov
          exact this
      | _ => simp [CyclicRepr] at h
  | @adt Γe Αe inside _ _ _ _ _ _ _ vs ηs ζ _ _ hv _ _ _ _ _ _ hΓh hfields ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive hcov
      subst hv hΓh
      cases w with
      | adt T' n' cons' αs' τs' ws ηs' ζ' φ' =>
          obtain ⟨hT, hn, hτ, -, h', hη, hζ⟩ := h
          subst T' n' τs' ηs'
          have hlen := h'.forall₂.length_eq
          have hηl : ∀ η ∈ ηs, η ∈ Γe.live := fun η hη => hlive η (hHL η (List.mem_append_left _ hη))
          -- the field context of the target: the source's, or the empty-anchor one
          have hctx : (ζ'.toList.flatMap fun ζ => ηs.map fun η =>
                (⟨some ζ, some η⟩ : BC.LftOptConstraint)) =
              (ζ.toList.flatMap fun ζ => ηs.map fun η =>
                (⟨some ζ, some η⟩ : BC.LftOptConstraint)) ∧
              (BC.LftDead Γe ζ' ∨ cons' = false) := by
            cases cons' with
            | false => obtain ⟨rfl, -⟩ := hζ rfl; exact ⟨rfl, Or.inr rfl⟩
            | true =>
                obtain ⟨T_d, -, -, -, -, -, hcons, -⟩ := hw
                obtain ⟨rfl, rfl, -⟩ := hcons rfl
                refine ⟨?_, Or.inl (.emptyDead rfl)⟩
                cases ζ <;> rfl
          have hfield : ∀ k (hk : k < ws.length),
              ws[k].FoldsOk D Δ (Γe.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
                (⟨some ζ, some η⟩ : BC.LftOptConstraint))) Αe inside ∧
              Forgettable D Δ (Γe.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
                (⟨some ζ, some η⟩ : BC.LftOptConstraint))) Αe inside ws[k] := by
            intro k hk
            have hk' : k < vs.length := hlen ▸ hk
            have hc : CyclicRepr D Δ Γ vs[k] ws[k] := by
              have := h'.getElem? k
              rw [List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hk] at this
              cases this
              assumption
            obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
              (Read.fieldAdt rfl (List.getElem?_eq_getElem hk') rfl (.base rfl rfl))
              (Read.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))
              hb hv' hw hwv hHL
            simp only [Value.alphaAt, List.getElem?_eq_getElem hk',
              List.getElem?_eq_getElem hk] at hv'' hw'
            have hle' := BC.Ctx.Le.extend_anchor_of_live hle (ζ := ζ) hηl
            have hfr' : Γ.frozen ⊆ (Γe.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
                (⟨some ζ, some η⟩ : BC.LftOptConstraint))).frozen := by
              rw [BC.LftCtx.extend_anchor_frozen]
              exact hfr
            have hlive' := fun x hx => BC.LftCtx.live_extend_anchor (ηs := ηs) (ζ := ζ) (hlive x hx)
            have hcov' := BC.LftSet.allowed_extend_anchor (ηs := ηs) (ζ := ζ) hcov
              (fun η hη _ hn => absurd (hηl η hη) hn)
            have hfo := ih k hk' hc hb' hv'' hw' hwv' hHL' hle' hfr' hlive' hcov'
            exact ⟨hfo, CyclicRepr.forgettable_of_foldsOk hD hc hb' hv'' hw' hwv' hHL' hle'
              hfr' hlive' hcov' (hfields k hk') hfo⟩
          show (BC.LftDead Γe ζ' ∨ _) ∧ _
          rw [hctx.1]
          refine ⟨?_, Values.FoldsOk.of_get fun k hk => (hfield k hk).1⟩
          rcases hctx.2 with hd | rfl
          · exact Or.inl hd
          · exact Or.inr fun k hk => (hfield k hk).2
      | _ => simp [CyclicRepr] at h

/-- LLBCα forgettability carries over to a cyclic representation, in any weakening of the
    representation context that keeps its frozen and live lifetimes. -/
theorem CyclicRepr.forgettable_transport {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γv Γe : LftCtx}
    {Αv Αw Αe : BC.LftSet} {inside : Bool} {v w : Value} (hD : D.WellFormed)
    (h : CyclicRepr D Δ Γ v w) (hb : CyclicRepr.OrdinaryBases D Δ Γ v w)
    (hv : v.WellFormed D Δ Γ Αv true) (hw : w.WellFormed D Δ Γ Αw true)
    (hwv : w.AllValidLifetimes Γv) (hHL : w.HiddenLive Γ) (hle : BC.Ctx.Le Γ Γe)
    (hfr : Γ.frozen ⊆ Γe.frozen) (hlive : ∀ x ∈ Γ.live, x ∈ Γe.live)
    (hcov : ∀ β ∈ Αw, inside = true ∨ BC.LftDead Γe β ∨ ∃ γ ∈ Αe, BC.LftLe Γe β γ)
    (hf : Forgettable D Δ Γe Αe inside v) :
    Forgettable D Δ Γe Αe inside w :=
  CyclicRepr.forgettable_of_foldsOk hD h hb hv hw hwv hHL hle hfr hlive hcov hf
    (CyclicRepr.foldsOk_of_forgettable hD hf h hb hv hw hwv hHL hle hfr hlive hcov)

end BorrowCheck.LLBCA

end
