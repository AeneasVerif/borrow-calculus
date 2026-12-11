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
frozen and live lifetimes (the field context of a folded value is one). It is a structural
induction on the source's forgettability, with no round trip through BC forgettability: a
folded target keeps the source's hidden lifetimes, anchor and fold flags (or is a constructor
application, with the empty anchor), and its fields represent the source's fields. Every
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

/-- LLBCα forgettability carries over to a cyclic representation, by induction on the source's
    forgettability. The representation keeps every annotation that a rule's premise reads,
    except the future views and promises it lowers (`ViewExt`, `CyclicRepr.OrdinaryBases`,
    shared lowering, snapshot erasure): there the BC premise of the target is below the
    source's (Forgettable-Subtype in BC). It keeps the fold flags, so the BC premise of
    Forgettable-Adt is the source's, or vacuous at an exposed constructor application. -/
private theorem CyclicRepr.forgettable_transportAux {D : BC.DeclCtx} {Δ : TyVarCtx}
    {Γ Γv : LftCtx} (hD : D.WellFormed) {Γe : LftCtx} {Αe : BC.LftSet} {inside : Bool}
    {v : Value} (hf : Forgettable D Δ Γe Αe inside v) :
    ∀ {w : Value} {Αv Αw : BC.LftSet}, CyclicRepr D Δ Γ v w →
      CyclicRepr.OrdinaryBases D Δ Γ v w → v.WellFormed D Δ Γ Αv true →
      w.WellFormed D Δ Γ Αw true → w.AllValidLifetimes Γv → w.HiddenLive Γ →
      BC.Ctx.Le Γ Γe → Γ.frozen ⊆ Γe.frozen → (∀ x ∈ Γ.live, x ∈ Γe.live) →
      (∀ β ∈ Αw, inside = true ∨ BC.LftDead Γe β ∨ ∃ γ ∈ Αe, BC.LftLe Γe β γ) →
      Forgettable D Δ Γe Αe inside w := by
  induction hf with
  | var hv hT =>
      intro w _ _ h _ _ _ _ _ _ _ _ _
      subst hv
      cases w with
      | var =>
          obtain ⟨rfl, -⟩ := h
          exact .var rfl hT
      | _ => simp [CyclicRepr] at h
  | lit hv =>
      intro w _ _ h _ _ _ _ _ _ _ _ _
      subst hv
      cases w with
      | lit => exact .lit rfl
      | _ => simp [CyclicRepr] at h
  | deadMutBorrow hv hs =>
      intro w _ _ h _ _ _ _ _ _ _ _ _
      subst hv
      cases w with
      | deadMutBorrow =>
          obtain ⟨rfl, rfl, rfl, rfl, rfl, -⟩ := h
          exact .deadMutBorrow rfl hs
      | _ => simp [CyclicRepr] at h
  | mutLoan hv hbc =>
      intro w _ _ h _ _ _ _ _ hle _ _ _
      subst hv
      cases w with
      | mutLoan =>
          obtain ⟨rfl, rfl, rfl, rfl, rfl, -, -, hx⟩ := h
          exact .mutLoan rfl (BC.Forgettable.of_subtypeRecCS
            (BC.Subtype.mono hle (.mutLoan (α := some _) (β := some _) rfl rfl (.reflOld rfl)
              hx.of_empty_alpha)) hbc)
      | _ => simp [CyclicRepr] at h
  | cyclicMutLoan hv hbc =>
      intro w _ _ h hb _ _ _ _ hle _ _ _
      subst hv
      cases w with
      | cyclicMutLoan =>
          obtain ⟨rfl, rfl, rfl, rfl, -, -⟩ := h
          exact .cyclicMutLoan rfl (BC.Forgettable.of_subtypeRecCS
            (BC.Subtype.mono hle (.mutLoan rfl rfl (.reflOld rfl) hb.root_cml.of_empty_alpha)) hbc)
      | _ => simp [CyclicRepr] at h
  | cyclicMutBorrow hv hs _ ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive _
      subst hv
      cases w with
      | cyclicMutBorrow =>
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, hc⟩ := h
          obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
            (Read.cyclicMutBorrow rfl rfl (.base rfl rfl))
            (Read.cyclicMutBorrow rfl rfl (.base rfl rfl)) hb hv' hw hwv hHL
          exact .cyclicMutBorrow rfl hs
            (ih hc hb' hv'' hw' hwv' hHL' hle hfr hlive (fun _ _ => Or.inl rfl))
      | _ => simp [CyclicRepr] at h
  | pinnedMutBorrow hv hs _ ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive _
      subst hv
      cases w with
      | pinnedMutBorrow =>
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, hc⟩ := h
          obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
            (Read.pinnedMutBorrow rfl rfl (.base rfl rfl))
            (Read.pinnedMutBorrow rfl rfl (.base rfl rfl)) hb hv' hw hwv hHL
          exact .pinnedMutBorrow rfl hs
            (ih hc hb' hv'' hw' hwv' hHL' hle hfr hlive (fun _ _ => Or.inl rfl))
      | _ => simp [CyclicRepr] at h
  | virtualMutLoan hv hbc _ ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive hcov
      subst hv
      cases w with
      | virtualMutLoan =>
          obtain ⟨rfl, rfl, rfl, ⟨xs, -, hx⟩, hc⟩ := h
          obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
            (Read.virtualMutLoan rfl rfl (.base rfl rfl))
            (Read.virtualMutLoan rfl rfl (.base rfl rfl)) hb hv' hw hwv hHL
          simp only [Value.alphaAt] at hv'' hw'
          exact .virtualMutLoan rfl (BC.Forgettable.of_subtypeRecCS
              (BC.Subtype.mono hle (.mutLoan (α := some _) (β := some _) rfl rfl (.reflOld rfl)
              hx.of_empty_alpha)) hbc)
            (ih hc hb' hv'' hw' hwv' hHL' hle hfr hlive hcov)
      | _ => simp [CyclicRepr] at h
  | fakeMutLoan hv hside _ ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive hcov
      subst hv
      cases w with
      | fakeMutLoan =>
          obtain ⟨rfl, hc⟩ := h
          obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
            (Read.fakeMutLoan rfl rfl (.base rfl rfl))
            (Read.fakeMutLoan rfl rfl (.base rfl rfl)) hb hv' hw hwv hHL
          simp only [Value.alphaAt] at hv'' hw'
          exact .fakeMutLoan rfl hside (ih hc hb' hv'' hw' hwv' hHL' hle hfr hlive hcov)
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
          · exact .shrLoan rfl hallow
              (ih hc hb' hv'' hw' hwv' hHL' hle hfr hlive (BC.LftSet.cover_ite_insert hcov))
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
            have hfc := ih hc hb' hv'' (by simpa using hw') hwv' hHL' hle hfr hlive hcov'
            refine .shrLoan rfl (fun h => nomatch h) ?_
            rw [if_neg (by simp)]
            refine hfc.change_alpha (fun b hb => ?_) hHLe
            by_cases hvt : vis = true
            · rw [if_pos hvt] at hb
              rcases Finset.mem_insert.mp hb with rfl | hb
              · exact hallow hvt
              · exact Or.inr (Or.inr ⟨b, hb, BC.LftLe.reflOld rfl⟩)
            · rw [if_neg hvt] at hb
              exact Or.inr (Or.inr ⟨b, hb, BC.LftLe.reflOld rfl⟩)
      | _ => simp [CyclicRepr] at h
  | shrBorrow hv =>
      intro w _ _ h _ _ _ _ _ _ _ _ _
      subst hv
      cases w with
      | shrBorrow => exact .shrBorrow rfl
      | _ => simp [CyclicRepr] at h
  | deadShrBorrow hv =>
      intro w _ _ h _ _ _ _ _ _ _ _ _
      subst hv
      cases w with
      | deadShrBorrow => exact .deadShrBorrow rfl
      | _ => simp [CyclicRepr] at h
  | resBorrow hv hbc =>
      intro w _ _ h hb _ _ _ _ hle _ _ _
      subst hv
      cases w with
      | resBorrow =>
          obtain ⟨heq, -⟩ := h
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
          exact .resBorrow rfl (BC.Forgettable.of_subtypeRecCS (BC.Subtype.mono hle
            (.mutBorrow rfl rfl (.reflOld rfl) (.reflOld rfl) hb.root_rb.of_empty_alpha)) hbc)
      | _ => simp [CyclicRepr] at h
  | activatedResBorrow hv hbc _ ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive hcov
      subst hv
      cases w with
      | activatedResBorrow =>
          obtain ⟨heq, hp, hc⟩ := h
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl, rfl⟩ := heq
          obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
            (Read.activatedResBorrow rfl rfl (.base rfl rfl))
            (Read.activatedResBorrow rfl rfl (.base rfl rfl)) hb hv' hw hwv hHL
          simp only [Value.alphaAt] at hv'' hw'
          exact .activatedResBorrow rfl (BC.Forgettable.of_subtypeRecCS (BC.Subtype.mono hle
              (.resBorrow rfl rfl (.reflOld rfl) (.reflOld rfl) hp.of_empty_alpha (.reflOld rfl))) hbc)
            (ih hc hb' hv'' hw' hwv' hHL' hle hfr hlive hcov)
      | _ => simp [CyclicRepr] at h
  | cyclicResBorrow hv hbc =>
      intro w _ _ h hb _ _ _ _ hle _ _ _
      subst hv
      cases w with
      | cyclicResBorrow =>
          obtain ⟨heq, -, -⟩ := h
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
          exact .cyclicResBorrow rfl (BC.Forgettable.of_subtypeRecCS (BC.Subtype.mono hle
            (.mutBorrow rfl rfl (.reflOld rfl) (.reflOld rfl) hb.root_crb.of_empty_alpha)) hbc)
      | _ => simp [CyclicRepr] at h
  | resLoan hv hs _ hbc ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive _
      subst hv
      cases w with
      | resLoan =>
          obtain ⟨heq, ⟨xs, -, hx⟩, hc⟩ := h
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
          obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
            (Read.resLoan rfl rfl (.base rfl rfl))
            (Read.resLoan rfl rfl (.base rfl rfl)) hb hv' hw hwv hHL
          have hcs := hc.toBC_subtype_empty hb' (hv''.weak hD)
          exact .resLoan rfl
            (BC.Subtype.trans (BC.Subtype.mono (BC.Ctx.Le.kill_self _ _)
              (BC.Subtype.mono hle hcs)) hs)
            (ih hc hb' hv'' hw' hwv' hHL' hle hfr hlive (fun _ _ => Or.inl rfl))
            (BC.Forgettable.of_subtypeRecCS (BC.Subtype.mono hle
              (.mutLoan rfl rfl (.reflOld rfl) hx.of_empty_alpha)) hbc)
      | _ => simp [CyclicRepr] at h
  | activatedResLoan hv hs _ ih =>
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
          exact .activatedResLoan rfl hs (ih hc hb' hv'' hw' hwv' hHL' hle hfr hlive hcov)
      | _ => simp [CyclicRepr] at h
  | cyclicResLoan hv hbc =>
      intro w _ _ h _ _ _ _ _ hle _ _ _
      subst hv
      cases w with
      | cyclicResLoan =>
          obtain ⟨heq, ⟨xs, -, hx⟩, -⟩ := h
          simp only [Prod.mk.injEq] at heq
          obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := heq
          exact .cyclicResLoan rfl (BC.Forgettable.of_subtypeRecCS (BC.Subtype.mono hle
            (.mutLoan (α := some _) (β := some _) rfl rfl (.reflOld rfl)
              hx.of_empty_alpha)) hbc)
      | _ => simp [CyclicRepr] at h
  | box hv _ ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive _
      subst hv
      cases w with
      | box =>
          obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
            (Read.derefBox rfl rfl (.base rfl rfl))
            (Read.derefBox rfl rfl (.base rfl rfl)) hb hv' hw hwv hHL
          exact .box rfl (ih h hb' hv'' hw' hwv' hHL' hle hfr hlive (fun _ _ => Or.inl rfl))
      | _ => simp [CyclicRepr] at h
  | bot hv =>
      intro w _ _ h _ _ _ _ _ _ _ _ _
      subst hv
      cases w with
      | bot => exact .bot rfl
      | _ => simp [CyclicRepr] at h
  | fnPtr hv =>
      intro w _ _ h _ _ _ _ _ _ _ _ _
      subst hv
      cases w with
      | fnPtr => exact .fnPtr rfl
      | _ => simp [CyclicRepr] at h
  | @tuple Γe Αe inside _ vs hv _ ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive hcov
      subst hv
      cases w with
      | tuple ws =>
          have h' : CyclicReprList D Δ Γ vs ws := h
          have hlen := h'.forall₂.length_eq
          refine .tuple rfl fun k hk => ?_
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
          exact ih k hk' hc hb' hv'' hw' hwv' hHL' hle hfr hlive hcov
      | _ => simp [CyclicRepr] at h
  | mutBorrow hv hs _ ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive _
      subst hv
      cases w with
      | mutBorrow =>
          obtain ⟨rfl, rfl, rfl, rfl, rfl, hc⟩ := h
          obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
            (Read.derefMutBorrow rfl rfl (.base rfl rfl))
            (Read.derefMutBorrow rfl rfl (.base rfl rfl)) hb hv' hw hwv hHL
          have hcs := hc.toBC_subtype_empty hb' (hv''.weak hD)
          exact .mutBorrow rfl
            (BC.Subtype.trans (BC.Subtype.mono (BC.Ctx.Le.kill_self _ _)
              (BC.Subtype.mono hle hcs)) hs)
            (ih hc hb' hv'' hw' hwv' hHL' hle hfr hlive (fun _ _ => Or.inl rfl))
      | _ => simp [CyclicRepr] at h
  | @adt Γe Αe inside _ T _ _ _ _ _ vs ηs ζ _ _ hv hT _ hlenτ hn hlenvs hbc hΓh _ ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive hcov
      subst hv hΓh
      cases w with
      | adt T' n' cons' αs' τs' ws ηs' ζ' φ' =>
          obtain ⟨hT', hn', hτ, hflag, h', hη, hζ⟩ := h
          subst T' n' τs' ηs'
          have hlen := h'.forall₂.length_eq
          have hηl : ∀ η ∈ ηs, η ∈ Γe.live := fun η hη =>
            hlive η (hHL η (List.mem_append_left _ hη))
          have hcons' : cons' = true ↔ αs' = none := by
            obtain ⟨T_d, -, hshape, -⟩ := hw
            exact hshape
          -- the field context of the target: the source's, or the empty-anchor one
          have hctx : (ζ'.toList.flatMap fun ζ => ηs.map fun η =>
                (⟨some ζ, some η⟩ : BC.LftOptConstraint)) =
              (ζ.toList.flatMap fun ζ => ηs.map fun η =>
                (⟨some ζ, some η⟩ : BC.LftOptConstraint)) := by
            cases cons' with
            | false => obtain ⟨rfl, -⟩ := hζ rfl; rfl
            | true =>
                obtain ⟨T_d, -, -, -, -, -, hcons, -⟩ := hw
                obtain ⟨rfl, rfl, -⟩ := hcons rfl
                cases ζ <;> rfl
          refine .adt rfl hT hcons' hlenτ hn (hlen ▸ hlenvs) ?_ rfl fun k hk => ?_
          · rintro ⟨rfl, rfl⟩
            rcases hflag with ⟨rfl, rfl⟩ | ⟨-, h, -⟩
            · exact hbc ⟨rfl, (hζ rfl).2.symm⟩
            · cases h
          · rw [hctx]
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
            have hlive' := fun x hx =>
              BC.LftCtx.live_extend_anchor (ηs := ηs) (ζ := ζ) (hlive x hx)
            have hcov' := BC.LftSet.allowed_extend_anchor (ηs := ηs) (ζ := ζ) hcov
              (fun η hη _ hn => absurd (hηl η hη) hn)
            exact ih k hk' hc hb' hv'' hw' hwv' hHL' hle' hfr' hlive' hcov'
      | _ => simp [CyclicRepr] at h
  | @variants Γe Αe inside _ T n τs vs V hv _ hbc ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive hcov
      subst hv
      have hvar := hv'
      obtain ⟨hnone, ⟨T_d, hd, hn, hVwf, hf⟩, -⟩ := hvar
      cases w with
      | variants T' n' τs' ws V' =>
          obtain ⟨rfl, rfl, rfl, ⟨F, hF⟩, h'⟩ := h
          have hlen := h'.forall₂.length_eq
          refine .variants rfl (fun k hk => ?_)
            (.subtype (hF.le hD (hVwf.variants_phantom hnone) Γe Αe) hbc)
          have hk' : k < vs.length := hlen ▸ hk
          have hc : CyclicRepr D Δ Γ vs[k] ws[k] := by
            have := h'.getElem? k
            rw [List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hk] at this
            cases this
            assumption
          obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
            (Read.fieldVariants rfl (List.getElem?_eq_getElem hk') rfl (.base rfl rfl))
            (Read.fieldVariants rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))
            hb hv' hw hwv hHL
          simp only [Value.alphaAt, List.getElem?_eq_getElem hk',
            List.getElem?_eq_getElem hk] at hv'' hw'
          exact ih k hk' hc hb' hv'' hw' hwv' hHL' hle hfr hlive hcov
      | adt T' n' cons' αs' τs' ws ηs' ζ' φ' =>
          obtain ⟨rfl, rfl, rfl, rfl, rfl, h', rfl, rfl, rfl⟩ := h
          have hlen := h'.forall₂.length_eq
          obtain ⟨-, ⟨T_d', hd', hτlen, -, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hVwf.toL
          obtain rfl := hd.unique hd'
          obtain ⟨hlenf, -⟩ := hf _ rfl
          refine .adt rfl hd ⟨fun _ => rfl, fun _ => rfl⟩ hτlen hn
            (hlen.symm.trans (hlenf.trans (BC.TypeDecl.length_fieldTypes _ _ _ _)))
            (fun h => by cases h.1)
            (BC.LftCtx.extend_nil_of_live (X := []) (fun _ hx => nomatch hx)).symm fun k hk => ?_
          have hk' : k < vs.length := hlen ▸ hk
          have hc : CyclicRepr D Δ Γ vs[k] ws[k] := by
            have := h'.getElem? k
            rw [List.getElem?_eq_getElem hk', List.getElem?_eq_getElem hk] at this
            cases this
            assumption
          obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
            (Read.fieldVariants rfl (List.getElem?_eq_getElem hk') rfl (.base rfl rfl))
            (Read.fieldAdt rfl (List.getElem?_eq_getElem hk) rfl (.base rfl rfl))
            hb hv' hw hwv hHL
          simp only [Value.alphaAt, List.getElem?_eq_getElem hk',
            List.getElem?_eq_getElem hk] at hv'' hw'
          exact ih k hk' hc hb' hv'' hw' hwv' hHL' hle hfr hlive hcov
      | _ => simp [CyclicRepr] at h
  | ifThenElse hv _ hbc ih =>
      intro w Αv Αw h hb hv' hw hwv hHL hle hfr hlive hcov
      subst hv
      cases w with
      | ifThenElse =>
          obtain ⟨rfl, rfl, rfl, ⟨F, hF⟩, hc⟩ := h
          obtain ⟨hb', hv'', hw', hwv', hHL'⟩ := CyclicRepr.foldsSub hD
            (Read.ifThenElse rfl rfl (.base rfl rfl))
            (Read.ifThenElse rfl rfl (.base rfl rfl)) hb hv' hw hwv hHL
          simp only [Value.alphaAt] at hv'' hw'
          exact .ifThenElse rfl (ih hc hb' hv'' hw' hwv' hHL' hle hfr hlive hcov)
            (BC.Forgettable.of_subtypeRecCS
              (BC.Subtype.mono hle (hF.le hD (hv'.weak hD).2.1 Γ _)) hbc)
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
  CyclicRepr.forgettable_transportAux hD hf h hb hv hw hwv hHL hle hfr hlive hcov

end BorrowCheck.LLBCA

end
