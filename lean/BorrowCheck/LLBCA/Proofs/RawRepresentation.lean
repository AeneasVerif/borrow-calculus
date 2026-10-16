module

public import BorrowCheck.LLBCA.CyclicRefinement
public import BorrowCheck.LLBCA.Proofs.WeakWellFormed
public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.LLBCA

theorem EqModCompList.forall₂ {D : BC.DeclCtx} {vs ws : List Value}
    (h : EqModCompList D vs ws) : List.Forall₂ (EqModComp D) vs ws := by
  cases h with
  | nil hv hw => subst vs; subst ws; exact .nil
  | cons hv h hd hw => subst vs; subst ws; exact .cons h hd.forall₂
termination_by vs.length

theorem EqModCompOpt.optionRel {D : BC.DeclCtx} {v w : Option Value}
    (h : EqModCompOpt D v w) : Option.Rel (EqModComp D) v w := by
  cases h with
  | none hv hw => subst v; subst w; exact .none
  | some hv h hw => subst v; subst w; exact .some h

private theorem repr_loan_compat {D : BC.DeclCtx} {α β : Option Lifetime}
    {τ τ' : BC.Value} (h : BC.Compat D τ τ') :
    BC.Compat D (.mutLoan α τ) (.mutLoan β τ') :=
  (BC.Compat.mutLoan rfl h).trans (BC.Compat.mutLoan rfl (.refl rfl)).symm

private theorem repr_shrLoan_compat {D : BC.DeclCtx} {α β : Option Lifetime}
    {τ τ' : BC.Value} (h : BC.Compat D τ τ') :
    BC.Compat D (.shrLoan α τ) (.shrLoan β τ') :=
  (BC.Compat.shrLoan rfl h).trans (BC.Compat.shrLoan rfl (.refl rfl)).symm

private theorem repr_bot_compat {D : BC.DeclCtx} {τ τ' : BC.Value}
    (h : BC.Compat D τ τ') : BC.Compat D (.bot τ) (.bot τ') :=
  (BC.Compat.bot rfl h).trans (BC.Compat.bot rfl (.refl rfl)).symm

private theorem compat_wf {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {τ τ' : BC.Value}
    (hD : D.WellFormed) (hc : BC.Compat D τ τ')
    (hw : τ.WellFormedL D Δ) : τ'.WellFormedL D Δ :=
  (hc.wellFormedL_iff hD).mp hw

private theorem repr_futures {D : BC.DeclCtx} {Δ : TyVarCtx}
    {τ τ' : BC.Value} {ts ts' : List BC.Value} (hD : D.WellFormed)
    (hc : BC.Compat D τ τ') (ht : ∀ t ∈ ts', BC.Compat D τ' t)
    (hw : τ.WellFormedL D Δ.toBC ∧
      ∀ t ∈ ts, t.WellFormedL D Δ.toBC ∧ BC.Compat D τ t) :
    (τ'.WellFormedL D Δ.toBC ∧
      ∀ t ∈ ts', t.WellFormedL D Δ.toBC ∧ BC.Compat D τ' t) ∧
      BC.Compat D (latestFuture τ ts) (latestFuture τ' ts') := by
  have hw' := compat_wf hD hc hw.1
  have hts : ∀ t ∈ ts', t.WellFormedL D Δ.toBC ∧ BC.Compat D τ' t := by
    intro t hm
    exact ⟨compat_wf hD (ht t hm) hw', ht t hm⟩
  exact ⟨⟨hw', hts⟩, (weak_latestFuture hw.1 hw.2).2.symm.trans
    (hc.trans (weak_latestFuture hw' hts).2)⟩

private theorem repr_adt_fold {D : BC.DeclCtx} {Δ : TyVarCtx}
    {T : String} {Td : BC.TypeDecl} {n : Nat} {cons : Bool}
    {αs? : Option (List (Option Lifetime))}
    {ts : List BC.Value} {vs : List Value}
    (hd : D.HasTypeDecl T Td)
    (hw : (Value.adt T n cons αs? ts vs).WeakWellFormed D Δ) :
    BC.Compat D (Value.adt T n cons αs? ts vs).toBC
      (.adt T (αs?.getD (List.replicate Td.lifetimes.length none)) ts) := by
  obtain ⟨⟨Td', hd', hshape, hα, ht, hn, hf⟩, hvs, hargs⟩ := hw
  obtain rfl := hd.unique hd'
  cases cons with
  | false =>
      cases αs? with
      | none => simp at hshape
      | some αs =>
          simp only [Value.toBC, Option.getD_some]
          exact .refl rfl
  | true =>
      have hnone := hshape.mp rfl
      subst αs?
      simp only [Option.getD_none] at hf ⊢
      obtain ⟨hlen, hf⟩ := hf _ rfl
      simp only [Value.toBC]
      refine .consAdt (αs' := List.replicate Td.lifetimes.length none) rfl
        (by rw [coeLft_eq_map]) hd (by simp) rfl (fun _ _ => .refl rfl) hn rfl ?_ ?_
      · simpa only [List.length_map] using hlen
      · intro i hi
        simp only [List.length_map] at hi
        simpa only [List.getElem_map, CompatType] using hf i hi (by omega)

private theorem repr_literal_compat {D : BC.DeclCtx} {lit : BC.Literal.Val}
    {transparent transparent' : Bool} :
    BC.Compat D (.lit (Literal.toBC ⟨transparent, lit⟩))
      (.lit (Literal.toBC ⟨transparent', lit⟩)) := by
  cases transparent with
  | false =>
      cases transparent' with
      | false => exact .refl rfl
      | true => exact (BC.Compat.literalValue rfl rfl).symm
  | true =>
      cases transparent' with
      | false => exact .literalValue rfl rfl
      | true => exact .refl rfl

mutual

theorem EqModComp.weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {v w : Value} (h : EqModComp D v w) (hD : D.WellFormed)
    (hw : v.WeakWellFormed D Δ) :
    w.WeakWellFormed D Δ ∧ BC.Compat D v.toBC w.toBC := by
  /- False as stated under the current invariant (RULE-CHANGE REQUEST R-B2,
     reports/par-B-journal.md): `EqModComp` relates annotations only up to `Compat`, which
     ignores lifetimes, while the weak invariant now asks the stored views of `w` to be
     closed. The pre-redesign proof restores under R-B2. -/
  sorry

theorem EqModCompList.weak_compat {D : BC.DeclCtx} {Δ : TyVarCtx}
    {vs ws : List Value} (h : EqModCompList D vs ws) (hD : D.WellFormed)
    (hw : Values.WeakWellFormed D Δ vs) :
    Values.WeakWellFormed D Δ ws ∧
      List.Forall₂ (BC.Compat D) (vs.map Value.toBC) (ws.map Value.toBC) := by
  cases h with
  | nil hv hw' => subst vs; subst ws; exact ⟨trivial, .nil⟩
  | cons hv h hd hw' =>
      subst vs; subst ws
      obtain ⟨hnew, hc⟩ := h.weak_compat hD hw.1
      obtain ⟨hnews, hcs⟩ := hd.weak_compat hD hw.2
      exact ⟨⟨hnew, hnews⟩, .cons hc hcs⟩
termination_by sizeOf vs

end

end BorrowCheck.LLBCA

end
