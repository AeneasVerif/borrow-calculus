/-
  BorrowCheck.BC.Proofs.StrongEnd.Transport — transporting subtyping,
  shared subtyping and forgettability along lifetime ending, and the
  comparison of regular with strong lifetime ending.

  **These theorems exist solely to support strong ending.** That is what
  licenses them to assume `Value.WellFormed`: since `End-Bottom` may replace a
  bottom's annotation by any compatible type, relating two endings of the same
  ADT needs the declaration to exist. Do not use `BC.Value.WellFormed` outside
  this development.
-/
module

public import Mathlib.Data.Finset.Image
public import BorrowCheck.BC.Proofs.StrongEnd.SubstDecl
public import BorrowCheck.BC.Proofs.CompatClosed
public import BorrowCheck.BC.Proofs.SubtypeToShared
public import BorrowCheck.BC.Proofs.Symbols
public import BorrowCheck.BC.Proofs.HR.DeclExtend
public import BorrowCheck.BC.Proofs.HR.Open
public import BorrowCheck.BC.Proofs.HR.Closing
public import BorrowCheck.BC.Proofs.LifetimeMaps
public import BorrowCheck.BC.Proofs.LftMapTransport
public import BorrowCheck.Tactics.LCv
public import BorrowCheck.Tactics.SubstFree
public import BorrowCheck.BC.Proofs.EndRename
public import BorrowCheck.BC.Proofs.EndReopen
public import BorrowCheck.BC.Proofs.WFReopen
public import BorrowCheck.BC.Proofs.StrongEnd.EndLayout
public import BorrowCheck.BC.Proofs.Basic
public import BorrowCheck.BC.StrongReorganization

@[expose] public section

namespace BorrowCheck.BC

private theorem Value.EndLifetimes.symbolic_inv {D : DeclCtx} {Ξ : LftCtx}
    {s : SymbolId} {l : Literal.Ty} {out : Value}
    (h : (Value.symbolic s l).EndLifetimes D Ξ out) : out = .symbolic s l := by
  cases h with
  | symbolic he ho => cases he; exact ho
  | lit he | var he | tuple he | box he | bot he | adt he | cons he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he | ifThenElse he | fnPtr he => cases he

private theorem Value.EndLifetimes.ifThenElse_inv {D : DeclCtx} {Ξ : LftCtx}
    {s : SymbolId} {τ₀ τ₁ out : Value}
    (h : (Value.ifThenElse s τ₀ τ₁).EndLifetimes D Ξ out) :
    ∃ τ'₀ τ'₁, out = .ifThenElse s τ'₀ τ'₁ ∧
      τ₀.EndLifetimes D Ξ τ'₀ ∧ τ₁.EndLifetimes D Ξ τ'₁ := by
  cases h with
  | ifThenElse he ho h₀ h₁ => cases he; exact ⟨_, _, ho, h₀, h₁⟩
  | lit he | var he | tuple he | box he | bot he | adt he | cons he
  | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
  | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
  | resLoan he | resBorrow he | symbolic he | fnPtr he => cases he

attribute [local simp] LftLiveNonempty.not_dead

private theorem Value.EndLifetimes.resLoan_inv {D : DeclCtx} {Ξ : LftCtx}
    {α β : Option Lifetime} {τ_p τ_c τ_f out : Value}
    (h : (Value.resLoan α τ_p τ_c β τ_f).EndLifetimes D Ξ out) :
    ∃ p c f, out = .resLoan (LftCtx.endLft Ξ α) p c (LftCtx.endLft Ξ β) f ∧
      τ_p.EndLifetimes D Ξ p ∧ τ_c.EndLifetimes D Ξ c ∧ τ_f.EndLifetimes D Ξ f := by
  cases h with
  | resLoan hs ho hα hβ hp hc hf =>
      injection hs
      subst_free
      exact ⟨_, _, _, rfl, hp, hc, hf⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.resBorrow_inv {D : DeclCtx} {Ξ : LftCtx}
    {α β : Option Lifetime} {τ_p τ_f out : Value}
    (h : (Value.resBorrow α τ_p β τ_f).EndLifetimes D Ξ out) :
    ∃ p f, out = .resBorrow (LftCtx.endLft Ξ α) p (LftCtx.endLft Ξ β) f ∧
      τ_p.EndLifetimes D Ξ p ∧ τ_f.EndLifetimes D Ξ f := by
  cases h with
  | resBorrow hs ho hα hβ hp hf =>
      injection hs
      subst_free
      exact ⟨_, _, rfl, hp, hf⟩
  | _ => simp only [reduceCtorEq] at *

private theorem Value.EndLifetimes.mutBorrow_normalize {D : DeclCtx} {Ξ : LftCtx}
    {α : Option Lifetime} {p p' c c' : Value}
    (hp : p.EndLifetimes D Ξ p') (hc : c.EndLifetimes D Ξ c') :
    (Value.mutBorrow α p c).EndLifetimes D Ξ (.mutBorrow (LftCtx.endLft Ξ α) p' c') := by
  by_cases hd : LftDead Ξ α
  · exact .mutBorrowDead rfl (by simp [LftCtx.endLft, hd]) hd hp hc
  · exact .mutBorrowLive rfl (by simp [LftCtx.endLft, hd]) (LftLiveNonempty.of_not_dead hd) hp hc

private theorem Value.EndLifetimes.mutLoan_normalize {D : DeclCtx} {Ξ : LftCtx}
    {α : Option Lifetime} {τ τ' : Value} (h : τ.EndLifetimes D Ξ τ') :
    (Value.mutLoan α τ).EndLifetimes D Ξ (.mutLoan (LftCtx.endLft Ξ α) τ') := by
  by_cases hd : LftDead Ξ α
  · exact .mutLoanDead rfl (by simp [LftCtx.endLft, hd]) hd h
  · exact .mutLoanLive rfl (by simp [LftCtx.endLft, hd]) (LftLiveNonempty.of_not_dead hd) h

private theorem Value.EndLifetimes.compat (hD : D.WellFormed) {Δ : TyVarCtx}
    {Ξ : LftCtx} {τ τ₀ τ₁ : Value} (hw : τ.WellFormedL D Δ)
    (h₀ : τ.EndLifetimes D Ξ τ₀)
    (h₁ : τ.EndLifetimes D Ξ τ₁) (hc : τ.Closed := by lcv_close) :
    Compat D τ₀ τ₁ :=
  Compat.trans ((h₀.wellFormedL_compat hD (Δ := Δ)).2 hw).symm
    ((h₁.wellFormedL_compat hD (Δ := Δ)).2 hw)

theorem Compat.endLifetimesRec (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Compat D τ₀ τ₁) (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D Γ τ'₀)
    (h₁ : τ₁.EndLifetimes D Γ τ'₁) (hc : τ₀.Closed := by lcv_close) :
    Compat D τ'₀ τ'₁ :=
  Compat.trans ((h₀.wellFormedL_compat hD (Δ := Δ)).2 hw).symm
    (h.trans ((h₁.wellFormedL_compat hD (Δ := Δ)).2
      ((Compat.wellFormedL_iff hD h).mp hw)))

/-- **Two endings of the same type are layout equivalent.** Ending is
    deterministic except for `End-Bottom`, which may replace a bottom's
    annotation by any compatible type. Induction on the number of nodes (the
    opened children of a function pointer are not subterms). -/
private theorem Value.EndLifetimes.layoutEquivalentAux {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} (N : Nat) :
    ∀ {Ξ : LftCtx} {τ τ₀ : Value}, τ.EndLifetimes D Ξ τ₀ → τ.nodes ≤ N →
      τ.WellFormedL D Δ → τ.ClosedIn [] → ∀ {τ₁ : Value}, τ.EndLifetimes D Ξ τ₁ →
      Value.LayoutEquivalent D τ₀ τ₁ := by
  induction N with
  | zero =>
      intro Ξ τ τ₀ _ hn
      cases τ with
      | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resLoan
      | box | adt | cons | bot | fnPtr | symbolic | ifThenElse =>
          simp only [Value.nodes] at hn
          omega
  | succ N IH =>
    intro Ξ τ τ₀ h₀
    induction h₀ with
    | symbolic he₀ he₁ =>
        subst_vars
        intro hn hw hl τ₁ h₁
        rw [h₁.symbolic_inv]
        exact .refl rfl
    | ifThenElse he₀ he₁ h₀ h₁ ih₀ ih₁ =>
        subst_vars
        intro hn hw hl out hend
        obtain ⟨τ'₀, τ'₁, ho, he₀, he₁⟩ := hend.ifThenElse_inv
        subst ho
        have hr := Value.WellFormedL.ifThenElse_iff.mp hw
        exact .ifThenElse rfl rfl
          (ih₀ (by simp only [Value.nodes] at hn; omega) hr.2.1 (by lcv_close) he₀)
          (ih₁ (by simp only [Value.nodes] at hn; omega) hr.2.2 (by lcv_close) he₁)
    | resLoan he₀ he₁ hα hβ hp hc hf ihp ihc ihf =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨p₁, c₁, f₁, ho, hp₁, hc₁, hf₁⟩ := h₁.resLoan_inv
        subst ho
        have hr := Value.WellFormedL.resLoan_iff.mp hw
        exact .resLoan rfl rfl
          (ihp (by simp only [Value.nodes] at hn; omega) hr.2.2.1 (by lcv_close) hp₁)
          (ihc (by simp only [Value.nodes] at hn; omega) hr.2.2.2.1 (by lcv_close) hc₁)
          (ihf (by simp only [Value.nodes] at hn; omega) hr.2.2.2.2 (by lcv_close) hf₁)
    | resBorrow he₀ he₁ hα hβ hp hf ihp ihf =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨p₁, f₁, ho, hp₁, hf₁⟩ := h₁.resBorrow_inv
        subst ho
        have hr := Value.WellFormedL.resBorrow_iff.mp hw
        exact .resBorrow rfl rfl
          (ihp (by simp only [Value.nodes] at hn; omega) hr.2.1 (by lcv_close) hp₁)
          (ihf (by simp only [Value.nodes] at hn; omega) hr.2.2 (by lcv_close) hf₁)
    | lit he₀ he₁ =>
        subst_vars
        intro hn hw hl τ₁ h₁
        cases h₁ with
        | lit hs ho =>
            injection hs with hs
            subst_vars
            exact .refl rfl
        | _ => simp only [reduceCtorEq] at *
    | var he₀ he₁ =>
        subst_vars
        intro hn hw hl τ₁ h₁
        cases h₁ with
        | var hs ho =>
            injection hs with hs
            subst_vars
            exact .refl rfl
        | _ => simp only [reduceCtorEq] at *
    | bot he₀ he₁ hc =>
        subst_vars
        intro hn hw hl τ₁ h₁
        cases h₁ with
        | bot hs ho hc' =>
            injection hs with hs
            subst_vars
            exact .bot rfl rfl (hc.symm.trans hc')
        | _ => simp only [reduceCtorEq] at *
    | box he₀ he₁ _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        cases h₁ with
        | box hs ho hi =>
            injection hs with hs
            subst_vars
            exact .box rfl rfl (ih (by simp only [Value.nodes] at hn; omega)
              (Value.WellFormedL.box_iff.mp hw) (by lcv_close) hi)
        | _ => simp only [reduceCtorEq] at *
    | mutBorrowDead he₀ he₁ hm hep _ ihp ihc =>
        subst_vars
        intro hn hw hl τ₁ h₁
        have hwb := Value.WellFormedL.mutBorrow_iff.mp hw
        obtain ⟨p₁, c₁, ho, hp₁, hc₁⟩ := Value.EndLifetimes.mutBorrow_inv h₁
        subst ho
        simp only [LftCtx.endLft, if_pos hm]
        exact .mutBorrow rfl rfl
          (ihp (by simp only [Value.nodes] at hn; omega) hwb.2.1 (by lcv_close) hp₁)
          (ihc (by simp only [Value.nodes] at hn; omega) hwb.2.2 (by lcv_close) hc₁)
    | mutBorrowLive he₀ he₁ hm hep _ ihp ihc =>
        subst_vars
        intro hn hw hl τ₁ h₁
        have hwb := Value.WellFormedL.mutBorrow_iff.mp hw
        obtain ⟨p₁, c₁, ho, hp₁, hc₁⟩ := Value.EndLifetimes.mutBorrow_inv h₁
        subst ho
        simp only [LftCtx.endLft, if_neg hm.not_dead]
        exact .mutBorrow rfl rfl
          (ihp (by simp only [Value.nodes] at hn; omega) hwb.2.1 (by lcv_close) hp₁)
          (ihc (by simp only [Value.nodes] at hn; omega) hwb.2.2 (by lcv_close) hc₁)
    | shrBorrowDead he₀ he₁ hm _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.shrBorrow_inv h₁
        subst ho
        simp only [LftCtx.endLft, if_pos hm]
        exact .shrBorrow rfl rfl (ih (by simp only [Value.nodes] at hn; omega)
          (Value.WellFormedL.shrBorrow_iff.mp hw) (by lcv_close) hb)
    | shrBorrowLive he₀ he₁ hm _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.shrBorrow_inv h₁
        subst ho
        simp only [LftCtx.endLft, if_neg hm.not_dead]
        exact .shrBorrow rfl rfl (ih (by simp only [Value.nodes] at hn; omega)
          (Value.WellFormedL.shrBorrow_iff.mp hw) (by lcv_close) hb)
    | mutLoanDead he₀ he₁ hm _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.mutLoan_inv h₁
        subst ho
        simp only [LftCtx.endLft, if_pos hm]
        exact .mutLoan rfl rfl (ih (by simp only [Value.nodes] at hn; omega)
          (Value.WellFormedL.mutLoan_iff.mp hw) (by lcv_close) hb)
    | mutLoanLive he₀ he₁ hm _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.mutLoan_inv h₁
        subst ho
        simp only [LftCtx.endLft, if_neg hm.not_dead]
        exact .mutLoan rfl rfl (ih (by simp only [Value.nodes] at hn; omega)
          (Value.WellFormedL.mutLoan_iff.mp hw) (by lcv_close) hb)
    | shrLoanDead he₀ he₁ hm _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.shrLoan_inv h₁
        subst ho
        simp only [LftCtx.endLft, if_pos hm]
        exact .shrLoan rfl rfl (ih (by simp only [Value.nodes] at hn; omega)
          (Value.WellFormedL.shrLoan_iff.mp hw) (by lcv_close) hb)
    | shrLoanLive he₀ he₁ hm _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨b, ho, hb⟩ := Value.EndLifetimes.shrLoan_inv h₁
        subst ho
        simp only [LftCtx.endLft, if_neg hm.not_dead]
        exact .shrLoan rfl rfl (ih (by simp only [Value.nodes] at hn; omega)
          (Value.WellFormedL.shrLoan_iff.mp hw) (by lcv_close) hb)
    | tuple he₀ he₁ hlen _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        cases h₁ with
        | tuple hs ho hlen₁ hends₁ =>
            injection hs with hs
            subst_vars
            exact .tuple rfl rfl (by omega) (fun i hi' =>
              have hi : i < _ := by omega
              ih i hi (by have := Values.nodes_getElem_le _ i hi; simp only [Value.nodes] at hn; omega)
                (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem hi)) (by lcv_close)
                (hends₁ i hi))
        | _ => simp only [reduceCtorEq] at *
    | adt he₀ he₁ hlenα hαs hlen _ ih =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨τe, ho, hlen₁, hends₁⟩ := Value.EndLifetimes.adt_inv h₁
        subst ho
        rw [← endLftArgs_of_pointwise hlenα hαs]
        obtain ⟨⟨T_d, hd, _, _⟩, hargs⟩ := Value.WellFormedL.adt_iff.mp hw
        exact .adt rfl rfl hd (by omega) (fun j hj' =>
          have hj : j < _ := by omega
          ih j hj (by have := Values.nodes_getElem_le _ j hj; simp only [Value.nodes] at hn; omega)
            (hargs _ (List.getElem_mem hj)) (by lcv_close) (hends₁ j hj))
    | cons he₀ he₁ hlenτ hcompat hlenυ _ ihυ =>
        subst_vars
        intro hn hw hl τ₁ h₁
        obtain ⟨τe₁, υe₁, ho, hlenτ₁, hlenυ₁, hendsτ₁, hendsυ₁⟩ :=
          Value.EndLifetimes.cons_inv h₁
        subst ho
        have hwc := Value.WellFormedL.cons_iff.mp hw
        exact .cons rfl rfl (by omega)
          (fun j hj => (hcompat j (by omega)).symm.trans (hendsτ₁ j (by omega)))
          (by omega) (fun k hk' =>
            have hk : k < _ := by omega
            ihυ k hk (by have := Values.nodes_getElem_le _ k hk; simp only [Value.nodes] at hn; omega)
              (hwc.2.2 _ (List.getElem_mem hk)) (by lcv_close) (hendsυ₁ k hk))
    | @fnPtr Ξ' Γ'' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs₀ he₀ he₁ hfr₀ hΓ'' hlen hlen' hends
        hτs' hend hτ'₀ hC hC' _ _ =>
        intro hn hw hl τ₁ h₁
        have h₀ : τ.EndLifetimes D Ξ' τ' :=
          .fnPtr he₀ he₁ hfr₀ hΓ'' hlen hlen' hends hτs' hend hτ'₀ hC hC'
        subst he₀
        have hwf : (Value.fnPtr n C τs τ₀).WellFormedLayout D Δ :=
          Value.WellFormedLayout.iff_closed_L.mpr ⟨hl, hw⟩
        simp only [Value.nodes] at hn
        obtain ⟨βs, hfr⟩ := Fresh.exists (Ξ'.lifetimes ∪
          (Value.fnPtr n C τs τ₀).lifetimes ∪ τ'.fullLifetimes ∪ τ₁.fullLifetimes) n
        obtain ⟨es, e₀, hlenE, hendsE, hendE₀, -, hτ'eq⟩ := h₀.fnPtr_at hD hw hl (βs := βs)
          (hfr.mono (Finset.union_subset (Finset.union_subset (fun x hx => by simp [hx])
            (fun x hx => by simp [hx])) (fun x hx => by simp [hx])))
        obtain ⟨ss, s₀, hlenS, hendsS, hendS₀, -, hτ₁eq⟩ := h₁.fnPtr_at hD hw hl (βs := βs)
          (hfr.mono (Finset.union_subset (Finset.union_subset (fun x hx => by simp [hx])
            (fun x hx => by simp [hx])) (fun x hx => by simp [hx])))
        obtain ⟨-, hwS, hwS₀⟩ := hwf.fnPtr_at hD hfr.1
        have hnodes : ∀ c : Value, (c.openBody (βs.map some)).nodes = c.nodes := fun c => by
          simp only [Value.openBody, Value.nodes_openLft]
        have key : ∀ k (hk : k < τs.length),
            Value.LayoutEquivalent D (es[k]'(hlenE ▸ hk)) (ss[k]'(hlenS ▸ hk)) :=
          fun k hk => IH (hendsE k hk)
            (by rw [hnodes]; have := Values.nodes_getElem_le τs k hk; omega)
            (hwS _ (List.getElem_mem hk)).toL (hwS _ (List.getElem_mem hk)).closed (hendsS k hk)
        have key₀ := IH hendE₀ (by rw [hnodes]; omega) hwS₀.toL hwS₀.closed hendS₀
        have hce : ∀ k (hk : k < τs.length), (es[k]'(hlenE ▸ hk)).Closed := fun k hk =>
          (hendsE k hk).closed hD (hwS _ (List.getElem_mem hk)).closed
        have hcs : ∀ k (hk : k < τs.length), (ss[k]'(hlenS ▸ hk)).Closed := fun k hk =>
          (hendsS k hk).closed hD (hwS _ (List.getElem_mem hk)).closed
        have hce₀ : e₀.Closed := hendE₀.closed hD hwS₀.closed
        have hcs₀ : s₀.Closed := hendS₀.closed hD hwS₀.closed
        have hlE : τs.length = es.length := hlenE
        have hlS : τs.length = ss.length := hlenS
        subst hτ'eq hτ₁eq
        -- the pointers are closed at `β⃗`, which therefore occurs nowhere in them
        have hfr' : ∀ a ∈ βs, a ∉ (Value.fnPtr n (LftOptConstraint.closeBody βs
              (endConstraints (Ξ'.addLives βs) (LftVarConstraint.openFree (βs.map some) C)))
            (es.map (Value.closeBody βs)) (e₀.closeBody βs)).fullLifetimes ∪
            (Value.fnPtr n (LftOptConstraint.closeBody βs
              (endConstraints (Ξ'.addLives βs) (LftVarConstraint.openFree (βs.map some) C)))
            (ss.map (Value.closeBody βs)) (s₀.closeBody βs)).fullLifetimes := fun a ha h => by
          rcases Finset.mem_union.mp h with h | h
          · exact Value.not_mem_fullLifetimes_fnPtr_closeBody ha n _ _ _ h
          · exact Value.not_mem_fullLifetimes_fnPtr_closeBody ha n _ _ _ h
        refine Value.LayoutEquivalent.fnPtr_fresh (by simp; omega) βs hfr.1 hfr.2.1 hfr'
          (fun k hk => ?_) ?_
        · have hk' : k < τs.length := by simp only [List.length_map] at hk; omega
          simp only [List.getElem_map]
          rw [Value.openBody_closeBody βs (hce k hk'), Value.openBody_closeBody βs (hcs k hk')]
          exact key k hk'
        · rw [Value.openBody_closeBody βs hce₀, Value.openBody_closeBody βs hcs₀]
          exact key₀

/-- Ending lifetimes preserves well-formedness, closedness included. -/
theorem Value.EndLifetimes.wf_fwd {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : τ.EndLifetimes D Γ τ') (hD : D.WellFormed) (hw : τ.WellFormed D Δ) :
    τ'.WellFormed D Δ :=
  Value.WellFormed.iff_closed_L.mpr
    ⟨h.closed hD hw.closed, (h.wellFormedL_compat hD).1.mp hw.toL⟩

/-- `AnnOk` for the endings of the arguments of a declared type (endings keep
    well-formedness). -/
theorem AnnOk.of_ends {D : DeclCtx} (hD : D.WellFormed) {T_d : TypeDecl}
    {Δ : TyVarCtx} {Γ : LftCtx} {τs τs' : List Value}
    (hlenT : T_d.typeVars.length = τs.length) (hlen : τs.length = τs'.length)
    (hwf : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ)
    (hends : ∀ j (hj : j < τs.length), Value.EndLifetimes D Γ τs[j] (τs'[j]'(by omega))) :
    AnnOk D T_d T_d.tyVarCtx Δ τs' :=
  AnnOk.of_positional (hlenT.trans hlen)
    (fun v hv => by
      obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
      exact (hends j (by omega)).wf_fwd hD (hwf j (by omega)))
/-- **Two endings of the same type are related, in both directions, by
    subtyping and by shared subtyping.** `End-Bottom` may replace a bottom's annotation by
    any compatible type, so two endings of the same type need not be syntactically equal,
    but they are layout equivalent (`Value.EndLifetimes.layoutEquivalentAux`); the type is
    closed outside its layout annotations. -/
theorem Value.EndLifetimes.relatedRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Ξ : LftCtx} {τ τ₀ : Value}
    (h₀ : τ.EndLifetimes D Ξ τ₀) :
    τ.WellFormedL D Δ → τ.ClosedIn [] →
      ∀ {τ₁ : Value}, τ.EndLifetimes D Ξ τ₁ →
      Subtype D Δ Γ ∅ τ₀ τ₁ ∧ Subtype D Δ Γ ∅ τ₁ τ₀ ∧
      SharedSubtype D Δ Γ τ₀ τ₁ ∧ SharedSubtype D Δ Γ τ₁ τ₀ := by
  intro hw hl τ₁ h₁
  have hle := Value.EndLifetimes.layoutEquivalentAux hD (Δ := Δ) τ.nodes h₀ (Nat.le_refl _)
    hw hl h₁
  have hw₀ := (h₀.wellFormedL_compat hD).1.mp hw
  have hw₁ := (h₁.wellFormedL_compat hD).1.mp hw
  have hl₀ := h₀.closed hD hl
  have hl₁ := h₁.closed hD hl
  obtain ⟨s₀, s₁⟩ := hle.subtypeRecCS hD .regular Δ Γ ∅ hl₀ hl₁ hw₀ hw₁
  obtain ⟨t₀, t₁⟩ := hle.subtypeRecCS hD .shared Δ Γ ∅ hl₀ hl₁ hw₀ hw₁
  exact ⟨s₀, s₁, t₀, t₁⟩


/-- Every value has *some* ending: `Value.EndLifetimes` is total. This is what
    lets `Subtype-Forgettable` pick an ending for the intermediate type it
    quantifies over. -/
private theorem Values.exists_endLifetimes {D : DeclCtx} (Ξ : LftCtx) :
    ∀ (τs : List Value), (∀ τ ∈ τs, ∃ τ', Value.EndLifetimes D Ξ τ τ') →
      ∃ τs' : List Value, ∃ _hlen : τs.length = τs'.length,
        ∀ i (hi : i < τs.length), Value.EndLifetimes D Ξ τs[i] τs'[i] := by
  intro τs
  induction τs with
  | nil => intro _; exact ⟨[], rfl, fun i hi => absurd hi (by simp)⟩
  | cons τ τs ihTail =>
      intro hs
      obtain ⟨τ', hτ⟩ := hs τ (by simp)
      obtain ⟨τs', hlen, hends⟩ := ihTail (fun w hw => hs w (by simp [hw]))
      refine ⟨τ' :: τs', by simp [hlen], ?_⟩
      intro i hi
      cases i with
      | zero => exact hτ
      | succ i =>
          simpa only [List.getElem_cons_succ] using hends i (by simpa using hi)

private theorem Value.exists_endLifetimesAux {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (Ξ : LftCtx) :
    ∀ τ : Value, τ.LCv [] → τ.WellFormed D Δ → ∃ τ', Value.EndLifetimes D Ξ τ τ' := by
  intro τ
  revert Ξ
  induction τ using Value.induct_open with
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro Ξ hl hw
      simp only [Value.LCv] at hl
      have hw' := Value.WellFormed.resLoan_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.2.2.2.1
      obtain ⟨p, hp⟩ := ihp Ξ hl.2.1 hw'.2.2.1
      obtain ⟨c, hc⟩ := ihc Ξ hl.2.2.1 hw'.2.2.2.1
      obtain ⟨f, hf⟩ := ihf Ξ hl.2.2.2.2 hw'.2.2.2.2.1
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      exact ⟨.resLoan (LftCtx.endLft Ξ a) p c (LftCtx.endLft Ξ b) f,
        .resLoan rfl rfl rfl rfl hp hc hf⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro Ξ hl hw
      simp only [Value.LCv] at hl
      have hw' := Value.WellFormed.resBorrow_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨b, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.2.2.1
      obtain ⟨p, hp⟩ := ihp Ξ hl.2.1 hw'.2.1
      obtain ⟨f, hf⟩ := ihf Ξ hl.2.2.2 hw'.2.2.1
      rw [← LftVar.monadLift_eq_ofOpt, ← LftVar.monadLift_eq_ofOpt]
      exact ⟨.resBorrow (LftCtx.endLft Ξ a) p (LftCtx.endLft Ξ b) f,
        .resBorrow rfl rfl rfl rfl hp hf⟩
  | lit l => intro Ξ _ _; exact ⟨.lit l, .lit rfl rfl⟩
  | symbolic s l => intro Ξ _ _; exact ⟨.symbolic s l, .symbolic rfl rfl⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro Ξ hl hw
      simp only [Value.LCv] at hl
      have hw' := Value.WellFormed.ifThenElse_iff.mp hw
      obtain ⟨τ'₀, h₀⟩ := ih₀ Ξ hl.1 hw'.2.1
      obtain ⟨τ'₁, h₁⟩ := ih₁ Ξ hl.2 hw'.2.2
      exact ⟨.ifThenElse s τ'₀ τ'₁, .ifThenElse rfl rfl h₀ h₁⟩
  | var name => intro Ξ _ _; exact ⟨.var name, .var rfl rfl⟩
  | tuple τs ihs =>
      intro Ξ hl hw
      simp only [Value.LCv, Values.LCv_iff] at hl
      have hw' := Value.WellFormed.tuple_iff.mp hw
      obtain ⟨τs', hlen, hends⟩ :=
        Values.exists_endLifetimes Ξ τs (fun τ hτ => ihs τ hτ Ξ (hl τ hτ) (hw' τ hτ))
      exact ⟨.tuple τs', .tuple rfl rfl hlen hends⟩
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro Ξ hl hw
      simp only [Value.LCv] at hl
      have hw' := Value.WellFormed.mutBorrow_iff.mp hw
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨p', hp⟩ := ihp Ξ hl.2.1 hw'.2.1
      obtain ⟨c', hc⟩ := ihc Ξ hl.2.2 hw'.2.2.1
      rw [← LftVar.monadLift_eq_ofOpt]
      by_cases hm : LftDead Ξ a
      · exact ⟨.mutBorrow none p' c', .mutBorrowDead rfl rfl hm hp hc⟩
      · exact ⟨.mutBorrow a p' c', .mutBorrowLive rfl rfl (LftLiveNonempty.of_not_dead hm) hp hc⟩
  | shrBorrow α τ₀ ih =>
      intro Ξ hl hw
      simp only [Value.LCv] at hl
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨τ', h⟩ := ih Ξ hl.2 (Value.WellFormed.shrBorrow_iff.mp hw).1
      rw [← LftVar.monadLift_eq_ofOpt]
      by_cases hm : LftDead Ξ a
      · exact ⟨.shrBorrow none τ', .shrBorrowDead rfl rfl hm h⟩
      · exact ⟨.shrBorrow a τ', .shrBorrowLive rfl rfl (LftLiveNonempty.of_not_dead hm) h⟩
  | mutLoan α τ₀ ih =>
      intro Ξ hl hw
      simp only [Value.LCv] at hl
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨τ', h⟩ := ih Ξ hl.2 (Value.WellFormed.mutLoan_iff.mp hw).1
      rw [← LftVar.monadLift_eq_ofOpt]
      by_cases hm : LftDead Ξ a
      · exact ⟨.mutLoan none τ', .mutLoanDead rfl rfl hm h⟩
      · exact ⟨.mutLoan a τ', .mutLoanLive rfl rfl (LftLiveNonempty.of_not_dead hm) h⟩
  | shrLoan α τ₀ ih =>
      intro Ξ hl hw
      simp only [Value.LCv] at hl
      obtain ⟨a, rfl⟩ := LftVar.closed_iff_exists_ofOpt.mp hl.1
      obtain ⟨τ', h⟩ := ih Ξ hl.2 (Value.WellFormed.shrLoan_iff.mp hw).1
      rw [← LftVar.monadLift_eq_ofOpt]
      by_cases hm : LftDead Ξ a
      · exact ⟨.shrLoan none τ', .shrLoanDead rfl rfl hm h⟩
      · exact ⟨.shrLoan a τ', .shrLoanLive rfl rfl (LftLiveNonempty.of_not_dead hm) h⟩
  | box τ₀ ih =>
      intro Ξ hl hw
      simp only [Value.LCv] at hl
      obtain ⟨τ', h⟩ := ih Ξ hl (Value.WellFormed.box_iff.mp hw)
      exact ⟨.box τ', .box rfl rfl h⟩
  | adt T αs τs ihs =>
      intro Ξ hl hw
      simp only [Value.LCv, Values.LCv_iff] at hl
      have hw' := (Value.WellFormed.adt_iff.mp hw).2.1
      rw [← LftVar.map_ofOpt_toFree?_of_closed hl.1]
      obtain ⟨τs', hlen, hends⟩ :=
        Values.exists_endLifetimes Ξ τs (fun τ hτ => ihs τ hτ Ξ (hl.2 τ hτ) (hw' τ hτ))
      exact ⟨.adt T (((αs.map LftVar.toFree?).map (LftCtx.endLft Ξ)).map LftVar.ofOpt) τs',
        .adt rfl rfl (by simp) (fun i hi => by simp) hlen hends⟩
  | cons T n τs υs ihτ ihυ =>
      intro Ξ hl hw
      simp only [Value.LCv, Values.LCv_iff] at hl
      have hw' := Value.WellFormed.cons_iff.mp hw
      obtain ⟨υs', hlenυ, hendsυ⟩ :=
        Values.exists_endLifetimes Ξ υs (fun υ hυ => ihυ υ hυ Ξ (hl υ hυ) (hw'.2.2 υ hυ))
      exact ⟨.cons T n τs υs',
        .cons rfl rfl rfl (fun _ _ => .refl rfl) hlenυ hendsυ⟩
  | bot τ₀ _ =>
      intro Ξ _ hw
      exact ⟨.bot τ₀, .bot rfl rfl (.refl rfl)⟩
  | fnPtr n C τs τ₀ _ _ hopen =>
      intro Ξ hl hw
      simp only [Value.LCv, Values.LCv_iff] at hl
      obtain ⟨βs, hfr⟩ := Fresh.exists (Ξ.lifetimes ∪ (Value.fnPtr n C τs τ₀).lifetimes) n
      have hβ : (βs.map some).length = n := by simp [hfr.1]
      have hwo := Value.WellFormed.fnPtr_at hD hw hfr.1
      obtain ⟨hopens, hopen₀⟩ := hopen 0 (βs.map some)
      obtain ⟨τs'', hlen, hends⟩ := Values.exists_endLifetimes (D := D) (Ξ.addLives βs)
        (τs.map (·.openBody (βs.map some))) (fun τ hτ => by
          obtain ⟨τ', hτ', rfl⟩ := List.mem_map.mp hτ
          exact hopens τ' hτ' _ (Value.LCv_openBody hβ (hl.2.1 τ' hτ')) (hwo.2.1 τ' hτ'))
      obtain ⟨τ''₀, hend₀⟩ := hopen₀ (Ξ.addLives βs) (Value.LCv_openBody hβ hl.2.2) hwo.2.2
      simp only [List.length_map] at hlen
      exact ⟨_, .fnPtr rfl rfl hfr rfl hlen (τs' := τs''.map (Value.closeBody βs)) (by simp [hlen])
        (fun k hk => by
          have := hends k (by simpa using hk)
          rwa [List.getElem_map] at this)
        (fun k hk => by simp only [List.getElem_map]) hend₀ rfl
        (LftVarConstraint.closed_openBody_of_closedIn hfr.1 hl.1) rfl⟩

/-- Every well-formed value has *some* ending: End-Cons and End-Bottom ask their
    annotations to be well formed. -/
theorem Value.exists_endLifetimes {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (Ξ : LftCtx) (τ : Value) (hw : τ.WellFormed D Δ) : ∃ τ', Value.EndLifetimes D Ξ τ τ' :=
  Value.exists_endLifetimesAux hD Ξ τ (Value.ClosedIn.toLCv hw.closed) hw

/-! ### Closedness of endings

Compatible and shared-subtyping-related types are closed together
(`Compat.closed_iff`, `SharedSubtype.closed_iff`, in `BC/Proofs/CompatClosed.lean`). -/

/-! ### Endings of sanitized values -/


/-- Ending contexts are invariant under renaming along a permutation. -/
private theorem EndCtx.substLifetimes (ρ : Equiv.Perm Lifetime) {Γ Γ' Ξ : LftCtx}
    (h : EndCtx Γ Γ' Ξ) :
    EndCtx (Γ.substLifetimes ρ) (Γ'.substLifetimes ρ) (Ξ.substLifetimes ρ) := by
  refine ⟨fun {a b} hle => ?_, fun {a} hd => ?_⟩
  · have hle' : LftLe Γ (a.map ρ.symm) (b.map ρ.symm) := by
      simpa using LftLe.substLifetimes ρ.symm hle
    have := LftLe.substLifetimes ρ (h.lftLe hle')
    rw [← LftCtx.endLft_substLifetimes, ← LftCtx.endLft_substLifetimes] at this
    simpa [Option.map_map] using this
  · have hd' : LftDead Γ (a.map ρ.symm) := by
      simpa using LftDead.substLifetimes ρ.symm hd
    have := LftDead.substLifetimes ρ (h.lftDead hd')
    rw [← LftCtx.endLft_substLifetimes] at this
    simpa [Option.map_map] using this

/-- Opening a binder with lifetimes fresh for the ending context: the ending of the
    opened context relates the opened source context to the opened target context
    under the ended constraints. -/
private theorem EndCtx.extend {Γ Γt Ξ : LftCtx} (h : EndCtx Γ Γt Ξ) {ηs : List Lifetime}
    (hηΞ : ∀ η ∈ ηs, η ∉ Ξ.live) (hηΓ : ∀ η ∈ ηs, η ∉ Γ.live) (C : List LftOptConstraint) :
    EndCtx (Γ.extend ηs C) (Γt.extend ηs (endConstraints (Ξ.addLives ηs) C))
      (Ξ.addLives ηs) := by
  have himg : ∀ (a : Option Lifetime), ∀ η ∈ ηs, Ξ.endLft a ≠ some η := by
    intro a η hη heq
    rcases a with _ | x
    · simp [LftCtx.endLft, LftDead.empty] at heq
    · by_cases hd : LftDead Ξ (some x)
      · simp [LftCtx.endLft, hd] at heq
      · simp only [LftCtx.endLft, if_neg hd, Option.some.injEq] at heq
        subst heq
        exact hηΞ x hη (by simpa [LftLive] using hd)
  have hagree : ∀ (a : Option Lifetime), (∀ η ∈ ηs, a ≠ some η) →
      (Ξ.addLives ηs).endLft a = Ξ.endLft a := by
    intro a ha
    rcases a with _ | x
    · simp [LftCtx.endLft, LftDead.empty]
    · have hx : x ∉ ηs := fun hx => ha x hx rfl
      have hiff : LftDead (Ξ.addLives ηs) (some x) ↔ LftDead Ξ (some x) := by
        simp only [LftDead.some_iff, LftLive, LftCtx.addLives, LftCtx.extend_nil_live]
        tauto
      simp only [LftCtx.endLft, hiff]
  have hfree : ∀ x, (Ξ.addLives ηs).endLft (some x) = none ∨
      ∃ y, (Ξ.addLives ηs).endLft (some x) = some y := by
    intro x
    rcases (Ξ.addLives ηs).endLft (some x) with _ | y
    · exact Or.inl rfl
    · exact Or.inr ⟨y, rfl⟩
  have hm := LftCtx.extend_map (Γ_d := Γ) (Γ := Γt) (βs := ηs) (C := C)
    ((Ξ.addLives ηs).endLft) Ξ.endLft h.lftLe h.lftDead himg hagree hfree hηΓ
  exact ⟨hm.1, hm.2⟩

/-! ### Transporting subtyping along lifetime ending

The theorems in this section exist solely to support the strong-ending
development below (`Value.endLifetimes_strongEnd` and
`Env.regularEndingBelowStrongEnding`); they have no other consumers.

`End-Bottom` may replace a bottom's annotation by any compatible type, so two
endings of the same type need not be equal and these transport theorems can no
longer rely on determinism. They need the source to be well formed: the
`Compat` premises of the borrow rules are only derivable for a constructor
application whose fields match its declaration. **Do not use
`BC.Value.WellFormed` outside the strong-ending development.**

    Proven together with `Subtype.endTransport`, as `SharedSubtype` and `Subtype`
    are defined in the same mutual block. -/
/-- The instantiated field types of a well-formed, locally closed ADT are
    locally closed. -/
private theorem fieldTypes_LC_of {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {T : String} {T_d : TypeDecl} {n : Nat} {αs : List (Option Lifetime)}
    {τs τf : List Value} (hd : D.HasTypeDecl T T_d)
    (hl : (Value.adt T (αs.map LftVar.ofOpt) τs).ClosedIn [])
    (hw : (Value.adt T (αs.map LftVar.ofOpt) τs).WellFormedL D Δ)
    (hf : T_d.fieldTypes n αs τs = τf) :
    ∀ k (hk : k < τf.length), τf[k].ClosedIn [] := by
  subst hf
  intro k hk
  exact (TypeDecl.fieldTypes_wellFormedLayout hD hd (hw.toLayout hl) k hk).closed

set_option hygiene false in
/-- The well-formedness of the target-side component of a premise, read from
    the well-formedness `hwT` of the target. -/
local macro "wfr_close" : tactic => `(tactic| first
  | assumption
  | (simp only [Value.WellFormedL.tuple_iff, Value.WellFormedL.mutBorrow_iff,
      Value.WellFormedL.shrBorrow_iff, Value.WellFormedL.mutLoan_iff,
      Value.WellFormedL.shrLoan_iff, Value.WellFormedL.box_iff,
      Value.WellFormedL.resLoan_iff, Value.WellFormedL.resBorrow_iff,
      Value.WellFormedL.bot_iff, Value.WellFormedL.fnPtr_iff,
      Value.WellFormedL.ifThenElse_iff] at hwT ⊢
     first | assumption | simp_all))

/-- `Value.EndLifetimes.relatedRec`, in every mode and at every `Α`. -/
private theorem Value.EndLifetimes.relatedRecM {D : DeclCtx} (hD : D.WellFormed)
    (m : SubtypeMode) {Δ : TyVarCtx} {Γ : LftCtx} {Α : LftSet}
    {Ξ : LftCtx} {τ τ₀ : Value}
    (h₀ : τ.EndLifetimes D Ξ τ₀) :
    τ.WellFormedL D Δ → τ.ClosedIn [] →
      ∀ {τ₁ : Value}, τ.EndLifetimes D Ξ τ₁ →
      SubtypeM D Δ Γ Α m τ₀ τ₁ ∧ SubtypeM D Δ Γ Α m τ₁ τ₀ := by
  intro hw hl τ₁ h₁
  have hle := Value.EndLifetimes.layoutEquivalentAux hD (Δ := Δ) τ.nodes h₀ (Nat.le_refl _)
    hw hl h₁
  exact hle.subtypeRecCS hD m Δ Γ Α (h₀.closed hD hl) (h₁.closed hD hl)
    ((h₀.wellFormedL_compat hD).1.mp hw) ((h₁.wellFormedL_compat hD).1.mp hw)

/-- `Subtype.fnPtr_endTransport`, in every mode. -/
private theorem SubtypeM.fnPtr_endTransportM {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' Ξ : LftCtx} {Α : LftSet} {m : SubtypeMode} {n n' : Nat}
    {C C' : List LftVarConstraint} {τs τs' : List Value} {τ₀ τ'₀ σ₀ σ₁ : Value}
    (hsrc : ∀ Α₀ : LftSet, SubtypeM D Δ Γ Α₀ m (.fnPtr n C τs τ₀) (.fnPtr n' C' τs' τ'₀))
    (hctx : EndCtx Γ Γ' Ξ)
    (hw₀ : (Value.fnPtr n C τs τ₀).WellFormedL D Δ) (hl₀ : (Value.fnPtr n C τs τ₀).ClosedIn [])
    (hw₁ : (Value.fnPtr n' C' τs' τ'₀).WellFormedL D Δ)
    (hl₁ : (Value.fnPtr n' C' τs' τ'₀).ClosedIn [])
    (h₀ : (Value.fnPtr n C τs τ₀).EndLifetimes D Ξ σ₀)
    (h₁ : (Value.fnPtr n' C' τs' τ'₀).EndLifetimes D Ξ σ₁) :
    SubtypeM D Δ Γ' (Α.image Ξ.endLft) m σ₀ σ₁ := by
  obtain ⟨ρ, hρ, hcof⟩ := EndCollapse.exists Γ' Ξ
  have hfix : (Α.image Ξ.endLft).image (Option.map ρ) = Α.image Ξ.endLft := by
    rw [Finset.image_image]
    exact Finset.image_congr (fun a _ => hρ.map_endLft a)
  have hXY := (hsrc (Α.image Ξ.endLft)).collapse (LftMorph.ofEndCollapse hctx hρ hcof)
  rw [hfix] at hXY
  exact .transRule (hρ.subtype_fnPtr hD hw₀ hl₀ h₀ _ m).1
    (.transRule hXY (hρ.subtype_fnPtr hD hw₁ hl₁ h₁ _ m).2)

/-- Eliminating an induction hypothesis of a split recursor at a mode index that is not a
    constructor (`adt_mode(T_d, j, m)`), into a statement indexed by the mode. -/
private theorem SubtypeMode.casesOn_elimEnd {Q : SubtypeMode → Prop} {M : SubtypeMode}
    {x : Q M} {pr : Q .regular → Prop} {ps : Q .shared → Prop} {pf : Q .fnptr → Prop}
    {R : SubtypeMode → Prop}
    (h : SubtypeMode.casesOn (motive := fun a => Q a → Prop) M pr ps pf x)
    (hr : ∀ x, pr x → R .regular) (hs : ∀ x, ps x → R .shared)
    (hf : ∀ x, pf x → R .fnptr) : R M := by
  cases M with
  | regular => exact hr x h
  | shared => exact hs x h
  | fnptr => exact hf x h

/-- **Transport along lifetime ending, between sanitized endpoints.** The
    induction runs on derivations between well-formed, locally closed values
    (`subtypeBlock_closedRec`): the closedness of the compared values is what
    relates two endings of the same value (`Value.EndLifetimes.relatedRec`).
    `Subtype-Trans` picks an ending of the intermediate value
    (`Value.exists_endLifetimes`), which is closed. -/
private theorem subtypeBlock_endTransportSanitized {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v w : Value}, SharedSubtype D Δ Γ v w →
      v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
      ∀ {Ξ Γ' : LftCtx} {τ'₀ τ'₁ : Value}, EndCtx Γ Γ' Ξ →
        (v.sanitize []).EndLifetimes D Ξ τ'₀ → (w.sanitize []).EndLifetimes D Ξ τ'₁ →
        SharedSubtype D Δ Γ' τ'₀ τ'₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v w : Value}, Subtype D Δ Γ Α v w →
      v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
      ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        (v.sanitize []).EndLifetimes D Ξ σ₀ → (w.sanitize []).EndLifetimes D Ξ σ₁ →
        Subtype D Δ Γ' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v w : Value}, SubtypeM D Δ Γ Α .fnptr v w →
      v.WellFormedL D Δ → w.WellFormedL D Δ → v.Closed → w.Closed →
      ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        (v.sanitize []).EndLifetimes D Ξ σ₀ → (w.sanitize []).EndLifetimes D Ξ σ₁ →
        SubtypeM D Δ Γ' (Α.image (LftCtx.endLft Ξ)) .fnptr σ₀ σ₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value},
      Forgettable D Δ Γ Α inside v → v.WellFormedL D Δ → v.Closed →
      ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        (v.sanitize []).EndLifetimes D Ξ σ₀ → σ₀ = σ₁ →
        Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ))
          inside σ₁) := by
  refine subtypeBlock_closedRecD (Δ := Δ) hD
      (fun Γ τ₀ τ₁ => ∀ {Ξ Γ' : LftCtx} {τ'₀ τ'₁ : Value}, EndCtx Γ Γ' Ξ →
        τ₀.EndLifetimes D Ξ τ'₀ → τ₁.EndLifetimes D Ξ τ'₁ →
        SharedSubtype D Δ Γ' τ'₀ τ'₁)
      (fun Γ p τ τ' =>
        ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        τ.EndLifetimes D Ξ σ₀ → τ'.EndLifetimes D Ξ σ₁ →
        SharedSubtypeV D Δ Γ' p σ₀ σ₁)
      (fun Γ Α τ₀ τ₁ => ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        τ₀.EndLifetimes D Ξ σ₀ → τ₁.EndLifetimes D Ξ σ₁ →
        Subtype D Δ Γ' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁)
      (fun Γ p τ τ' =>
        ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        τ.EndLifetimes D Ξ σ₀ → τ'.EndLifetimes D Ξ σ₁ →
        SubtypeV D Δ Γ' p σ₀ σ₁)
      (fun Γ Α τ₀ τ₁ => ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        τ₀.EndLifetimes D Ξ σ₀ → τ₁.EndLifetimes D Ξ σ₁ →
        SubtypeM D Δ Γ' (Α.image (LftCtx.endLft Ξ)) .fnptr σ₀ σ₁)
      (fun Γ p τ τ' =>
        ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        τ.EndLifetimes D Ξ σ₀ → τ'.EndLifetimes D Ξ σ₁ →
        SubtypeMV D Δ Γ' .fnptr p σ₀ σ₁)
      (fun Γ Α inside τ => ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        τ.EndLifetimes D Ξ σ₀ → σ₀ = σ₁ →
        Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ)) inside σ₁)
      (fun hwu hwv _ hcu hcv _ d h₀ h₁ Ξ _ _ _ hctx e₀ e₂ => by
        have hwm := d.wf_fwd hD (hwu.toWF hcu)
        obtain ⟨m, hm⟩ := Value.exists_endLifetimes hD Ξ _ hwm
        exact .transRule (h₀ hctx e₀ hm) (h₁ hctx hm e₂))
      (fun hwu hwv _ hcu hcv _ d h₀ h₁ Ξ _ _ _ hctx e₀ e₂ => by
        have hwm := d.wf_fwd hD (hwu.toWF hcu)
        obtain ⟨m, hm⟩ := Value.exists_endLifetimes hD Ξ _ hwm
        exact .transRule (h₀ hctx e₀ hm) (h₁ hctx hm e₂))
      (fun hwu hwv _ hcu hcv _ d h₀ h₁ Ξ _ _ _ hctx e₀ e₂ => by
        have hwm := d.wf_fwd hD (hwu.toWF hcu)
        obtain ⟨m, hm⟩ := Value.exists_endLifetimes hD Ξ _ hwm
        exact .transRule (h₀ hctx e₀ hm) (h₁ hctx hm e₂))
      ?sRefl ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan ?sResBorrow
      ?sResBorrowActivate ?sResBorrowRight ?sResLoanDeadRight ?sBox ?sTuple ?sMutLoanDeadLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr ?sSymbolicElim
      ?sSymbolicSubtype ?sIfThenElse ?sSharedShrLoanLeft ?sSharedBot ?sSharedMutBorrowDeadRight ?sSharedShrBorrowDeadRight ?sSharedMutLoanRight
      ?sSharedResLoan ?sSharedResLoanActivate ?sCovariant ?sContravariant ?sInvariant ?refl
      ?literalValue ?mutBorrow ?shrBorrow ?mutLoan ?shrLoan ?resBorrow ?resBorrowActivate
      ?resBorrowRight ?resLoan ?resLoanActivate ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple
      ?bot ?mutLoanDeadLeft ?shrLoanDeadLeft ?mutLoanRightForget ?mutLoanRight ?shrLoanRight ?mutBorrowDeadRight ?shrBorrowDeadRight ?adt
      ?cons ?consAdt ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant
      ?fnRefl ?fnLiteralValue ?fnMutBorrow ?fnShrBorrow ?fnMutLoan ?fnShrLoan ?fnResBorrow
      ?fnResBorrowRight ?fnResLoan ?fnBox ?fnTuple ?fnBot ?fnMutLoanRight ?fnShrLoanRight ?fnAdt
      ?fnCons ?fnConsAdt ?fnAdtStruct ?fnFnPtr ?fnIfThenElse ?fnCovariant ?fnContravariant
      ?fnInvariant
      ?fSubtype ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow ?fMutLoan
      ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr ?fSymbolic
      ?fIfThenElse
  case sLiteralValue =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      have ho₀ := h₀.lit_inv
      have ho₁ := h₁.lit_inv
      rw [ho₀, ho₁]
      exact .literalValue rfl rfl
  case sSymbolicElim =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      rw [h₀.symbolic_inv, h₁.lit_inv]
      exact .symbolicElim rfl rfl (by decide)
  case sSymbolicSubtype =>
      intros; intros; rename_i he₀ he₁ hs ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      rw [h₀.symbolic_inv, h₁.symbolic_inv]
      exact .symbolicSubtype rfl rfl (by decide)
        (ih (by simp) (by simp) (by simp [Value.ClosedIn]) (by simp [Value.ClosedIn]) hctx (.lit rfl
            rfl)
          (.lit rfl rfl))
  case sIfThenElse =>
      intros; intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨a₀, a₁, ho₀, ha₀, ha₁⟩ := h₀.ifThenElse_inv
      obtain ⟨b₀, b₁, ho₁, hb₀, hb₁⟩ := h₁.ifThenElse_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha₀
          hb₀)
        (ih₁ hr.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha₁ hb₁)
  case sSharedResLoan =>
      intros; intros; rename_i he₀ he₁ hα hβ hpc hc hf ihc ihf hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀
          h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      exact .sharedResLoan rfl rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (hpc.endLifetimesRec hD hr.2.2.1 hep₀ hep₁)
        (ihc hr.2.2.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hec₀
            hec₁).of_empty_alpha
        (ihf hr.2.2.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx hef₀ hef₁)
  case sResBorrow =>
      intros; intros; rename_i he₀ he₁ hα hβ hp hf ihp ihf hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      exact .resBorrow rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (ihp hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hep₀
            hep₁).of_empty_alpha
        (ihf ((hf.wellFormedL_iff hD).mpr hr.2.2) (by wfr_close) (by lcv_close) (by lcv_close) hctx
            hef₁ hef₀)
  case sSharedResLoanActivate =>
      intros; intros; rename_i he₀ he₁ hd hpc hcf hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bf, ho₁, hef₁⟩ := h₁.mutLoan_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      exact .transRule (.sharedResLoanActivate rfl rfl rfl (hctx.lftDead hd)
        (hpc.endLifetimesRec hD hr.2.2.1 hep₀ hec₀)
        (hcf.endLifetimesRec hD hr.2.2.2.1 hec₀ hef₀))
        (.mutLoan rfl rfl (.refl rfl) (hef₀.relatedRec hD hr.2.2.2.2 (by lcv_close) hef₁).2.2.1)
  case sResBorrowActivate =>
      intros; intros; rename_i he₀ he₁ hd hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
      obtain ⟨bf, bp, ho₁, hef₁, hep₁⟩ := h₁.mutBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      exact .transRule (.resBorrowActivate rfl rfl (by decide) (hctx.lftDead hd))
        (.mutBorrow rfl rfl (.refl rfl)
          (hef₀.relatedRec hD hr.2.2 (by lcv_close) hef₁).2.2.2
          (hep₀.relatedRec hD hr.2.1 (by lcv_close) hep₁).2.2.1.of_empty_alpha)
  case sResLoanDeadRight =>
      intros; intros; rename_i he₀ he₁ hd hpc hcf hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ho₀, hef₀⟩ := h₀.mutLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hwf := Value.WellFormedL.mutLoan_iff.mp hw
      have hwc := (Compat.wellFormedL_iff hD hcf).mpr hwf
      have hwp := (Compat.wellFormedL_iff hD hpc).mpr hwc
      exact .transRule
        (.mutLoan rfl rfl (.refl rfl) (hef₀.relatedRec hD hwf (by lcv_close) hef₁).2.2.1)
        (.resLoanDeadRight rfl rfl (by decide) (hctx.lftDead hd)
          (hpc.endLifetimesRec hD hwp hep₁ hec₁) (hcf.endLifetimesRec hD hwc hec₁ hef₁))
  case sResBorrowRight =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ap, ho₀, hef₀, hep₀⟩ := h₀.mutBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.mutBorrow_iff.mp hw
      exact .transRule
        (.mutBorrow rfl rfl (.refl rfl)
          (hef₀.relatedRec hD hr.2.1 (by lcv_close) hef₁).2.2.2
          (hep₀.relatedRec hD hr.2.2 (by lcv_close) hep₁).2.2.1.of_empty_alpha)
        (.resBorrowRight rfl rfl)
  case sRefl =>
      intros; intros; rename_i heq hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst heq
      -- `End-Bottom` is non-deterministic, so the two endings need not be
      -- equal; they are however related by shared subtyping
      exact (h₀.relatedRec hD hw (by lcv_close) h₁).2.2.1
  case sMutBorrow =>
      intros; intros; rename_i he₀ he₁ hle hp hinner ihp ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₀) h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      have hwb := Value.WellFormedL.mutBorrow_iff.mp hw
      exact .mutBorrow rfl rfl (hctx.lftLe hle)
        (ihp ((hp.wellFormedL_iff hD).mpr hwb.2.1) (by wfr_close) (by lcv_close) (by lcv_close) hctx
            hb_p ha_p)
        (ih hwb.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha_c
            hb_c).of_empty_alpha
  case sShrBorrow =>
      intros; intros; rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .shrBorrow rfl rfl (hctx.lftLe hle)
        (ih (Value.WellFormedL.shrBorrow_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close)
            hctx ha hb)
  case sMutLoan =>
      intros; intros; rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle)
        (ih (Value.WellFormedL.mutLoan_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx
            ha hb)
  case sShrLoan =>
      intros; intros; rename_i he₀ he₁ _ hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₀]
      rw [hout₁]
      exact SubtypeM.shrLoan_shared (ih (Value.WellFormedL.shrLoan_iff.mp hw) (by wfr_close)
        (by lcv_close) (by lcv_close) hctx ha hb)
  case sBox =>
      intros; intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      cases h₀ with
      | box hsource hout₀ ha =>
        injection hsource
        subst_vars
        cases h₁ with
        | box hsource hout₁ hb =>
          injection hsource
          subst_vars
          exact .box rfl rfl (ih (Value.WellFormedL.box_iff.mp hw) (by wfr_close) (by lcv_close)
            (by lcv_close) hctx ha hb)
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  case sTuple =>
      intros; intros; rename_i τs τs' he₀ he₁ hlen hsubs ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      cases h₀ with
      | tuple hsource hout₀ hlenA ha =>
        injection hsource
        subst_vars
        cases h₁ with
        | tuple hsource hout₁ hlenB hb =>
          injection hsource
          subst_vars
          exact .tuple rfl rfl
            (hlenA.symm.trans (hlen.trans hlenB))
            (fun i hi =>
              ih i (by grind) (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem (by grind)))
                (by wfr_close) (by lcv_close) (by lcv_close) hctx
                (ha i (by grind))
                (hb i (by grind)))
        | _ => simp only [reduceCtorEq] at *
      | _ => simp only [reduceCtorEq] at *
  case sSharedBot =>
      intros; intros; rename_i he₀ he₁ hc hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      cases h₁ with
      | bot hsource hout hcb =>
        injection hsource with hsource
        subst hsource
        subst hout
        exact .sharedBot rfl rfl rfl
          (Compat.trans ((h₀.wellFormedL_compat hD (Δ := Δ)).2 hw).symm
            (hc.trans hcb))
      | _ => simp only [reduceCtorEq] at *
  case sSharedMutBorrowDeadRight =>
      intros; intros; rename_i he₀ he₁ hdead hc hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .sharedMutBorrowDeadRight rfl rfl rfl (hctx.lftDead hdead)
        (hc.endLifetimesRec hD hw h₀ (hout₁ ▸ h₁))
  case sSharedShrBorrowDeadRight =>
      intros; intros; rename_i he₀ he₁ hdead hc hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .sharedShrBorrowDeadRight rfl rfl rfl (hctx.lftDead hdead)
        (hc.endLifetimesRec hD hw h₀ (hout₁ ▸ h₁))
  case sMutLoanDeadLeft =>
      intros; intros; rename_i he₀ he₁ hdead hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      exact .mutLoanDeadLeft rfl rfl (by decide)
        (hctx.lftDead hdead) (ih (Value.WellFormedL.mutLoan_iff.mp hw) (by wfr_close)
          (by lcv_close) (by lcv_close) hctx ha h₁)
  case sSharedShrLoanLeft =>
      intros; intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₀) h₀
      rw [hout₀]
      apply SubtypeM.sharedShrLoanLeft rfl
      · rfl
      · rfl
      · exact ih (Value.WellFormedL.shrLoan_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close)
          hctx ha h₁
  case sSharedMutLoanRight =>
      intros; intros; rename_i v₀ v₁ α τ τ' he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      apply SubtypeM.sharedMutLoanRight rfl
      · rfl
      · rfl
      · by_cases hm : LftDead Ξ α
        · have hkill := hctx.kill α
          simp [LftCtx.endLft, hm] at hkill
          simpa [LftCtx.endLft, hm] using ih hw (by wfr_close) (by lcv_close) (by lcv_close) hkill
              h₀ hb
        · have hkill := hctx.kill α
          simp [LftCtx.endLft, hm] at hkill
          simpa [LftCtx.endLft, hm] using ih hw (by wfr_close) (by lcv_close) (by lcv_close) hkill
              h₀ hb
  case sMutLoanRight =>
      intros; intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .mutLoanRight rfl rfl
        (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ hb)
  case sShrLoanRight =>
      intros; intros; rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv (out := τ'₁) h₁
      rw [hout₁]
      exact .shrLoanRight rfl rfl (ih hw (by wfr_close) (by lcv_close) (by lcv_close)
          hctx h₀ hb).of_empty_alpha
  case sAdt =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hlfts hlenτ hargs ih hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₀) h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      refine .adt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (fun i hi => ?_) (by omega) (fun j hj => ?_)
      · have hlft := hlfts i (by simpa [endLftArgs] using hi)
        simpa only [endLftArgs_eq_map, List.getElem_map] using
          hctx.lftComp hlft
      · have hwj := (Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (n := j) (by omega))
        have hwj' := (Value.WellFormedL.adt_iff.mp hwT).2 _
          (List.getElem_mem (n := j) (by omega))
        exact SubtypeMode.casesOn_elimEnd (R := fun a => SubtypeMV D Δ Γ' a _ _ _)
          (Q := fun a => SubtypeMV D Δ _ a _ _ _) (ih j (by omega))
          (fun _ h => h hwj hwj' (by lcv_close) (by lcv_close) hctx
            (hend₀ j (by omega)) (hend₁ j (by omega)))
          (fun _ h => h hwj hwj' (by lcv_close) (by lcv_close) hctx
            (hend₀ j (by omega)) (hend₁ j (by omega)))
          (fun _ h => h hwj hwj' (by lcv_close) (by lcv_close) hctx
            (hend₀ j (by omega)) (hend₁ j (by omega)))
  case sCons =>
      intros; intros; rename_i he₀ he₁ hlenτ hcompat hlenυ hfields ihυ hw hwT hlS hlT Ξ Γ' τ'₀ τ'₁
        hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₀) h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormedL.cons_iff.mp hw
      refine .cons rfl rfl (by omega) ?_ (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((Value.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx
          (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  case sConsAdt =>
      intros; intros; rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hf hlenυ hfields ihυ hw hwT hlS
        hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      -- The declared field types are instantiated at the *current* arguments,
      -- and `TypeDecl.fieldTypes_endLifetimes` says instantiation commutes
      -- with ending. No bottom-freedom condition is needed: `End-Bottom` may
      -- replace a bottom annotation by any compatible type, and
      -- instantiation preserves the layout.
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₀) h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormedL.cons_iff.mp hw
      have hwa := Value.WellFormedL.adt_iff.mp
        ((SubtypeM.consAdt rfl rfl hd hlenα hlenτ hcompat hn hf hlenυ
          hfields).wellFormedL_iff hD |>.mp hw)
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen₁, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₁ j (by omega)).wellFormedL_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₁) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₁ j (by simpa using hj)).shape).symm),
          (by
            have hc := hlT
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlT
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact Value.EndLifetimes.closed hD (hend₁ j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf (AnnOk.of_ends hD hlena hlen₁
            (fun j hj => (hwa.2 _ (List.getElem_mem hj)).toWF (by lcv_close)) hend₁) hlen₁
          hend₁ hf
      refine .consAdt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (by omega) ?_ hn rfl (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans
            (((hend₁ j (by omega)).wellFormedL_compat hD).2
              (hwa.2 _ (List.getElem_mem (by omega)))))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((hf ▸ TypeDecl.fieldTypes_wellFormedL hD hd hwT) k (by omega))
          (by lcv_close) (fieldTypes_LC_of hD hd hlT hwT hf k (by omega)) hctx
          (hendυ₀ k (by omega)) (hendf k (by omega))
  case sAdtStruct =>
      intros; intros; rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hf hlenυ hfields ihυ hw hwT hlS
        hlT Ξ Γ' τ'₀ τ'₁ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv (out := τ'₀) h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv (out := τ'₁) h₁
      subst hout₀
      subst hout₁
      have hwa := Value.WellFormedL.adt_iff.mp hw
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hτfwf := hf ▸ TypeDecl.fieldTypes_wellFormedL hD hd hw
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen₀, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₀ j (by omega)).wellFormedL_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₀) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₀ j (by simpa using hj)).shape).symm),
          (by
            have hc := hlS
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlS
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact Value.EndLifetimes.closed hD (hend₀ j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf (AnnOk.of_ends hD hlena hlen₀
            (fun j hj => (hwa.2 _ (List.getElem_mem hj)).toWF (by lcv_close)) hend₀) hlen₀
          hend₀ hf
      refine .adtStruct rfl rfl hd (by simpa [endLftArgs] using hlenα)
        hone (by omega) ?_ rfl (by omega) (fun k hk => ?_)
      · intro j hj
        exact (((hend₀ j (by omega)).wellFormedL_compat hD).2
          (hwa.2 _ (List.getElem_mem (by omega)))).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hτfwf k (by omega))
          ((Value.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (fieldTypes_LC_of hD hd hlS hw hf k (by omega)) (by lcv_close) hctx
          (hendf k (by omega)) (hendυ₁ k (by omega))
  case sCovariant =>
      intros; intros; rename_i _ ih hwv hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx' hs₀ hs₁
      exact .covariant (ih hwv (by wfr_close) (by lcv_close) (by lcv_close) hctx' hs₀ hs₁)
  case sContravariant =>
      intros; intros; rename_i hs ih hwv hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx' hs₀ hs₁
      exact .contravariant (ih ((hs.wellFormedL_iff hD).mpr hwv) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx' hs₁ hs₀)
  case sInvariant =>
      intros; intros; rename_i hs _ ih ih' hwv hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx' hs₀ hs₁
      exact .invariant (ih hwv (by wfr_close) (by lcv_close) (by lcv_close) hctx' hs₀ hs₁)
        (ih' ((hs.wellFormedL_iff hD).mp hwv) (by wfr_close) (by lcv_close) (by lcv_close) hctx' hs₁
            hs₀)
  case sFnPtr =>
    intros; intros
    rename_i hγ hΓ' hr₀ hr₁ hlen hfr hC' hΓ'' hδ hΓ₃ hιlen hιlive hC hsat hargs hret _ _
      hw₀ hw₁ hl₀ hl₁ Ξ Γ' σ₀ σ₁
      hctx h₀ h₁
    have hsrc := SubtypeM.fnPtr (Α := ∅) (m := .shared) hγ hΓ' hr₀ hr₁ hlen hfr hC' hΓ'' hδ
      hΓ₃ hιlen hιlive hC hsat hargs hret
    obtain ⟨C₀, τs₀, τ₀, rfl, -⟩ := Value.mapOptLifetimes_eq_fnPtr hr₀
    obtain ⟨C₁, τs₁, τ₁, rfl, -⟩ := Value.mapOptLifetimes_eq_fnPtr hr₁
    exact SharedSubtype.fnPtr_endTransport hD hsrc hctx hw₀ hl₀ hw₁ hl₁ h₀ h₁
  case literalValue =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      rw [h₀.lit_inv, h₁.lit_inv]
      exact .literalValue rfl rfl
  case symbolicElim =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      rw [h₀.symbolic_inv, h₁.lit_inv]
      exact .symbolicElim rfl rfl (by decide)
  case symbolicSubtype =>
      intros; intros; rename_i he₀ he₁ hs ih hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      rw [h₀.symbolic_inv, h₁.symbolic_inv]
      exact .symbolicSubtype rfl rfl (by decide)
        (ih (by simp) (by simp) (by simp [Value.ClosedIn]) (by simp [Value.ClosedIn]) hctx (.lit rfl
            rfl)
          (.lit rfl rfl))
  case ifThenElse =>
      intros; intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨a₀, a₁, ho₀, ha₀, ha₁⟩ := h₀.ifThenElse_inv
      obtain ⟨b₀, b₁, ho₁, hb₀, hb₁⟩ := h₁.ifThenElse_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha₀
          hb₀)
        (ih₁ hr.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha₁ hb₁)
  case fSymbolic =>
      intros; intros; rename_i he hw hlS Ξ Γ' σ₀ σ₁ hctx hend heq
      subst he; subst heq
      rw [hend.symbolic_inv]
      exact .symbolic rfl
  case fIfThenElse =>
      intros; intros; rename_i he hs₀ hs₁ ih₀ ih₁ hw hlS Ξ Γ' σ₀ σ₁ hctx hend heq
      subst he; subst heq
      obtain ⟨a₀, a₁, ho, ha₀, ha₁⟩ := hend.ifThenElse_inv
      rw [ho]
      have hr := Value.WellFormedL.ifThenElse_iff.mp hw
      exact .ifThenElse rfl (ih₀ hr.2.1 (by lcv_close) hctx ha₀ rfl) (ih₁ hr.2.2 (by lcv_close) hctx
          ha₁ rfl)
  case resLoan =>
      intros; intros; rename_i he₀ he₁ hα hβ hp hc hf ihp ihc ihf hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      have hsp := ihp ((hp.wellFormedL_iff hD).mpr hr.2.2.1) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx hep₁ hep₀
      have hsc := ihc hr.2.2.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hec₀ hec₁
      rw [Finset.image_empty] at hsp
      exact .resLoan rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ) hsp
        (hsc.change_alpha hctx.filterLe)
        (ihf hr.2.2.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx hef₀ hef₁)
  case resBorrow =>
      intros; intros; rename_i he₀ he₁ hα hβ hp hf ihp ihf hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      have hsp := ihp hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hep₀ hep₁
      have hsf := ihf ((hf.wellFormedL_iff hD).mpr hr.2.2) (by wfr_close) (by lcv_close) (by
          lcv_close) hctx hef₁ hef₀
      rw [Finset.image_empty] at hsf
      exact .resBorrow rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (hsp.change_alpha hctx.filterLe) hsf
  case resLoanActivate =>
      intros; intros; rename_i he₀ he₁ hd hcf hguard ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bf, ho₁, hef₁⟩ := h₁.mutLoan_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      have hfg := ih (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩) (by
          lcv_close) hctx
        (Value.EndLifetimes.mutBorrow_normalize hep₀ hec₀) rfl
      rw [Finset.image_empty] at hfg
      exact .transRule (.resLoanActivate rfl rfl (by decide) (hctx.lftDead hd)
        (hcf.endLifetimesRec hD hr.2.2.2.1 hec₀ hef₀) hfg)
        (.mutLoan rfl rfl (.refl rfl) (hef₀.relatedRec hD hr.2.2.2.2 (by lcv_close)
            hef₁).1.of_empty_alpha)
  case resBorrowActivate =>
      intros; intros; rename_i he₀ he₁ hd hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
      obtain ⟨bf, bp, ho₁, hef₁, hep₁⟩ := h₁.mutBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      exact .transRule (.resBorrowActivate rfl rfl (by decide) (hctx.lftDead hd))
        (.mutBorrow rfl rfl (.refl rfl)
          (hef₀.relatedRec hD hr.2.2 (by lcv_close) hef₁).2.1
          (hep₀.relatedRec hD hr.2.1 (by lcv_close) hep₁).1.of_empty_alpha)
  case resLoanDeadRight =>
      intros; intros; rename_i he₀ he₁ hd hpc hcf hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ho₀, hef₀⟩ := h₀.mutLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hwf := Value.WellFormedL.mutLoan_iff.mp hw
      have hwc := (Compat.wellFormedL_iff hD hcf).mpr hwf
      have hwp := (Compat.wellFormedL_iff hD hpc).mpr hwc
      exact .transRule
        (.mutLoan rfl rfl (.refl rfl) (hef₀.relatedRec hD hwf (by lcv_close) hef₁).1.of_empty_alpha)
        (.resLoanDeadRight rfl rfl (by decide) (hctx.lftDead hd)
          (hpc.endLifetimesRec hD hwp hep₁ hec₁) (hcf.endLifetimesRec hD hwc hec₁ hef₁))
  case resBorrowRight =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ap, ho₀, hef₀, hep₀⟩ := h₀.mutBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.mutBorrow_iff.mp hw
      exact .transRule
        (.mutBorrow rfl rfl (.refl rfl)
          (hef₀.relatedRec hD hr.2.1 (by lcv_close) hef₁).2.1
          (hep₀.relatedRec hD hr.2.2 (by lcv_close) hep₁).1.of_empty_alpha)
        (.resBorrowRight rfl rfl)
  case fResLoan =>
      intros; intros; rename_i hv _ _ ihc ihf hw hlS Ξ _ _ _ hctx hend heq
      subst heq; subst hv
      obtain ⟨p, c, f, ho, hp, hc, hf⟩ := hend.resLoan_inv
      rw [ho]
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      exact .resLoan rfl
        (ihc (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1, hr.2.2.1, hr.2.2.2.1⟩) (by lcv_close) hctx
          (Value.EndLifetimes.mutBorrow_normalize hp hc) rfl)
        (ihf (Value.WellFormedL.mutLoan_iff.mpr hr.2.2.2.2) (by lcv_close) hctx
          (Value.EndLifetimes.mutLoan_normalize hf) rfl)
  case fResBorrow =>
      intros; intros; rename_i hv _ ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq; subst hv
      obtain ⟨p, f, ho, hp, hf⟩ := hend.resBorrow_inv
      rw [ho]
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      exact .resBorrow rfl
        (ih (Value.WellFormedL.mutBorrow_iff.mpr ⟨hr.1.symm, hr.2.2, hr.2.1⟩) (by lcv_close) hctx
          (Value.EndLifetimes.mutBorrow_normalize hf hp) rfl)
  case refl =>
      intros; intros
      rename_i he₀ hw hwT hlS hlT Ξ _ _ _ _ h₀ h₁
      subst he₀
      -- `End-Bottom` is non-deterministic, so the two endings need not be
      -- equal; they are however related by subtyping
      exact (h₀.relatedRec hD hw (by lcv_close) h₁).1.of_empty_alpha
  case mutBorrow =>
      intros; intros
      rename_i he₀ he₁ hle hp hc ihp ihc hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv h₁
      rw [hout₀, hout₁]
      have hw' := ((SubtypeM.mutBorrow (D := D) (Δ := Δ)
        rfl rfl hle hp hc).wellFormedL_iff hD).mp hw
      have hsp : _ := ihp (Value.WellFormedL.mutBorrow_iff.mp hw').2.1 (by wfr_close)
        (by lcv_close) (by lcv_close) hctx hb_p ha_p
      have hsc : _ := ihc (Value.WellFormedL.mutBorrow_iff.mp hw).2.2 (by wfr_close)
        (by lcv_close) (by lcv_close) hctx ha_c hb_c
      rw [Finset.image_empty] at hsp
      exact .mutBorrow rfl rfl (hctx.lftLe hle) hsp
        (hsc.change_alpha hctx.filterLe)
  case shrBorrow =>
      intros; intros
      rename_i he₀ he₁ hle _ ihs hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrBorrow_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv h₁
      rw [hout₀, hout₁]
      exact .shrBorrow rfl rfl (hctx.lftLe hle)
        (ihs (Value.WellFormedL.shrBorrow_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close)
            hctx ha hb)
  case mutLoan =>
      intros; intros
      rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₀, hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle) (ih (Value.WellFormedL.mutLoan_iff.mp hw)
        (by wfr_close) (by lcv_close) (by lcv_close) hctx ha hb)
  case shrLoan =>
      intros; intros
      rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv h₁
      rw [hout₀, hout₁]
      have hin : _ := ih (Value.WellFormedL.shrLoan_iff.mp hw) (by wfr_close) (by lcv_close) (by
          lcv_close) hctx ha hb
      rw [Finset.image_insert] at hin
      exact .shrLoan rfl rfl (hctx.lftLe hle) hin
  case shrLoanSubsumed =>
      /- The enclosing target-side shared loan is still recorded in the index
         after ending, so the source's shared loan is still subsumed. -/
      intros; intros
      rename_i he₀ he₁ hmem hle hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      rw [hout₀]
      exact .shrLoanSubsumed rfl rfl (by decide) (Finset.mem_image_of_mem _ hmem)
        (hctx.lftLe hle) (ih (Value.WellFormedL.shrLoan_iff.mp hw) (by wfr_close) (by lcv_close)
          (by lcv_close) hctx ha h₁)
  case box =>
      intros; intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.box_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.box_inv h₁
      rw [hout₀, hout₁]
      exact .box rfl rfl (ih (Value.WellFormedL.box_iff.mp hw) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx ha hb)
  case tuple =>
      intros; intros
      rename_i he₀ he₁ hlen hsubs ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, hlenA, ha⟩ :=
        Value.EndLifetimes.tuple_inv h₀
      obtain ⟨b, hout₁, hlenB, hb⟩ :=
        Value.EndLifetimes.tuple_inv h₁
      subst hout₀
      subst hout₁
      exact .tuple rfl rfl (by omega)
        (fun i hi => ih i (by omega) (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem (by omega)))
          (by wfr_close) (by lcv_close) (by lcv_close) hctx
          (ha i (by omega)) (hb i (by omega)))
  case bot =>
      intros; intros
      rename_i he₀ he₁ hforget hc ihforget hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hcb⟩ :=
        Value.EndLifetimes.bot_inv h₁
      subst hout₁
      exact .bot rfl rfl (ihforget hw (by lcv_close) hctx h₀ rfl)
        (Compat.trans hcb.symm
          (Compat.trans hc ((h₀.wellFormedL_compat hD (Δ := Δ)).2 hw))) nofun
  case mutBorrowDeadRight =>
      intros; intros
      rename_i he₀ he₁ hdead hforget hpc hc ihforget hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv h₁
      rw [hout₁]
      exact .mutBorrowDeadRight rfl rfl (by decide)
        (hctx.lftDead hdead)
        (ihforget hw (by lcv_close) hctx h₀ rfl)
        (hpc.endLifetimesRec hD (Value.WellFormedL.mutBorrow_iff.mp hwT).2.1 hb_p hb_c)
        (hc.endLifetimesRec hD hw h₀ (hout₁ ▸ h₁))
  case shrBorrowDeadRight =>
      intros; intros
      rename_i he₀ he₁ hdead hforget hc ihforget hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv h₁
      rw [hout₁]
      exact .shrBorrowDeadRight rfl rfl (by decide)
        (hctx.lftDead hdead)
        (ihforget hw (by lcv_close) hctx h₀ rfl)
        (hc.endLifetimesRec hD hw h₀ (hout₁ ▸ h₁))
  case mutLoanDeadLeft =>
      intros; intros
      rename_i he₀ he₁ hdead hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv h₀
      rw [hout₀]
      exact .mutLoanDeadLeft rfl rfl (by decide)
        (hctx.lftDead hdead) (ih (Value.WellFormedL.mutLoan_iff.mp hw) (by wfr_close)
          (by lcv_close) (by lcv_close) hctx ha h₁)
  case shrLoanDeadLeft =>
      intros; intros
      rename_i he₀ he₁ hdead hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      rw [hout₀]
      exact .shrLoanDeadLeft rfl rfl (by decide)
        (hctx.lftDead hdead) (ih (Value.WellFormedL.shrLoan_iff.mp hw) (by wfr_close)
          (by lcv_close) (by lcv_close) hctx ha h₁)
  case mutLoanRightForget =>
      intros; intros
      rename_i he₀ he₁ hinner hforget ih ihforget hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₁]
      exact .mutLoanRightForget rfl rfl (by decide)
        (ih hw (by wfr_close) (by lcv_close) (by lcv_close) (hctx.kill _) h₀ hb)
        (ihforget hw (by lcv_close) hctx h₀ rfl)
  case mutLoanRight =>
      intros; intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₁]
      exact .mutLoanRight rfl rfl (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ hb)
  case shrLoanRight =>
      intros; intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv h₁
      rw [hout₁]
      have hin : _ := ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ hb
      rw [Finset.image_insert] at hin
      exact .shrLoanRight rfl rfl hin
  case adt =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hlfts hlenτ hargs ih hw hwT hlS hlT Ξ Γ' _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv h₁
      subst hout₀
      subst hout₁
      refine .adt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (fun i hi => ?_) (by omega) (fun j hj => ?_)
      · have hlft := hlfts i (by simpa [endLftArgs] using hi)
        simpa only [endLftArgs_eq_map, List.getElem_map] using
          hctx.lftComp hlft
      · have hwj := (Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (n := j) (by omega))
        have hwj' := (Value.WellFormedL.adt_iff.mp hwT).2 _
          (List.getElem_mem (n := j) (by omega))
        exact SubtypeMode.casesOn_elimEnd (R := fun a => SubtypeMV D Δ Γ' a _ _ _)
          (Q := fun a => SubtypeMV D Δ _ a _ _ _) (ih j (by omega))
          (fun _ h => h hwj hwj' (by lcv_close) (by lcv_close) hctx
            (hend₀ j (by omega)) (hend₁ j (by omega)))
          (fun _ h => h hwj hwj' (by lcv_close) (by lcv_close) hctx
            (hend₀ j (by omega)) (hend₁ j (by omega)))
          (fun _ h => h hwj hwj' (by lcv_close) (by lcv_close) hctx
            (hend₀ j (by omega)) (hend₁ j (by omega)))
  case cons =>
      intros; intros
      rename_i he₀ he₁ hlenτ hcompat hlenυ hfields ihυ hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormedL.cons_iff.mp hw
      refine .cons rfl rfl (by omega) ?_ (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((Value.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx
          (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  case consAdt =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hf hlenυ hfields ihυ hw hwT hlS hlT Ξ _ _ _ hctx
        h₀ h₁
      -- `TypeDecl.fieldTypes_endLifetimes` says that instantiating the
      -- declared field types commutes with ending; the field induction
      -- hypothesis then applies at the ended field types.
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormedL.cons_iff.mp hw
      have hwa := Value.WellFormedL.adt_iff.mp
        ((SubtypeM.consAdt rfl rfl hd hlenα hlenτ hcompat hn hf hlenυ
          hfields).wellFormedL_iff hD |>.mp hw)
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen₁, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₁ j (by omega)).wellFormedL_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₁) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₁ j (by simpa using hj)).shape).symm),
          (by
            have hc := hlT
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlT
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact Value.EndLifetimes.closed hD (hend₁ j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf (AnnOk.of_ends hD hlena hlen₁
            (fun j hj => (hwa.2 _ (List.getElem_mem hj)).toWF (by lcv_close)) hend₁) hlen₁
          hend₁ hf
      refine .consAdt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (by omega) ?_ hn rfl (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans
            (((hend₁ j (by omega)).wellFormedL_compat hD).2
              (hwa.2 _ (List.getElem_mem (by omega)))))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((hf ▸ TypeDecl.fieldTypes_wellFormedL hD hd hwT) k (by omega))
          (by lcv_close) (fieldTypes_LC_of hD hd hlT hwT hf k (by omega)) hctx
          (hendυ₀ k (by omega)) (hendf k (by omega))
  case adtStruct =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hf hlenυ hfields ihυ hw hwT hlS hlT Ξ _ _ _ hctx
        h₀ h₁
      /- Mirror of `Subtype-Cons-Adt` with source and target swapped: the
         source ADT is unfolded at its own arguments, so its declared field
         types are the ones ended (via `TypeDecl.fieldTypes_endLifetimes`),
         and the target constructor application supplies the field endings on
         the other side. -/
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv h₁
      subst hout₀
      subst hout₁
      have hwa := Value.WellFormedL.adt_iff.mp hw
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hτfwf := hf ▸ TypeDecl.fieldTypes_wellFormedL hD hd hw
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen₀, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₀ j (by omega)).wellFormedL_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₀) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₀ j (by simpa using hj)).shape).symm),
          (by
            have hc := hlS
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlS
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact Value.EndLifetimes.closed hD (hend₀ j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf (AnnOk.of_ends hD hlena hlen₀
            (fun j hj => (hwa.2 _ (List.getElem_mem hj)).toWF (by lcv_close)) hend₀) hlen₀
          hend₀ hf
      refine .adtStruct rfl rfl hd (by simpa [endLftArgs] using hlenα)
        hone (by omega) ?_ rfl (by omega) (fun k hk => ?_)
      · intro j hj
        exact (((hend₀ j (by omega)).wellFormedL_compat hD).2
          (hwa.2 _ (List.getElem_mem (by omega)))).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hτfwf k (by omega))
          ((Value.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (fieldTypes_LC_of hD hd hlS hw hf k (by omega)) (by lcv_close) hctx
          (hendf k (by omega)) (hendυ₁ k (by omega))
  case covariant =>
      intros; intros
      rename_i hsub ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      exact .covariant (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ h₁)
  case contravariant =>
      intros; intros
      rename_i hsub ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      exact .contravariant (ih ((hsub.wellFormedL_iff hD).mpr hw) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx h₁ h₀)
  case invariant =>
      intros; intros
      rename_i hsub hsub' ih ih' hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      exact .invariant (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ h₁)
        (ih' ((hsub.wellFormedL_iff hD).mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx h₁
            h₀)
  case fSubtype =>
      intros; intros
      rename_i ht _ iht ihf hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      have hlT := (ht.closed_iff hD).mp hlS
      have hwT := (ht.wellFormedL_iff hD hlS).mp hw
      obtain ⟨m, hm⟩ := Value.exists_endLifetimes hD Ξ _ (hwT.toWF hlT)
      exact .subtype (iht hw hwT hlS hlT hctx hend hm) (ihf hwT hlT hctx hm rfl)
  case fVar =>
      intros; intros
      rename_i hv hconstraint hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      rw [Value.EndLifetimes.var_inv hend]
      exact .var rfl hconstraint
  case fBox =>
      intros; intros
      rename_i hv hinner ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨a, hout, ha⟩ :=
        Value.EndLifetimes.box_inv hend
      subst hout
      exact .box rfl (ih (Value.WellFormedL.box_iff.mp hw) (by lcv_close) hctx ha rfl)
  case fTuple =>
      intros; intros
      rename_i hv hsubs ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨a, hout, hlenA, ha⟩ :=
        Value.EndLifetimes.tuple_inv hend
      subst hout
      exact .tuple rfl
        (fun i hi => ih i (by omega) (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem (by omega)))
          (by lcv_close) hctx (ha i (by omega)) rfl)
  case fLit =>
      intros; intros
      rename_i hv hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      rw [Value.EndLifetimes.lit_inv hend]
      exact .lit rfl
  case fMutBorrow =>
      intros; intros
      rename_i hv hsub hcurrent ihsub ihcurrent hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out_p, out_c, hout, hp, hc⟩ :=
        Value.EndLifetimes.mutBorrow_inv hend
      rw [hout]
      have hwb := Value.WellFormedL.mutBorrow_iff.mp hw
      exact .mutBorrow rfl
        (ihsub hwb.2.2 hwb.2.1 (by lcv_close) (by lcv_close) (hctx.kill _) hc hp)
        ((ihcurrent hwb.2.2 (by lcv_close) hctx hc rfl).change_alpha
          (LftSet.Retarget.of_mem_or_dead hctx.filterLe))
  case fShrBorrow =>
      intros; intros
      rename_i hv hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, hinner⟩ :=
        Value.EndLifetimes.shrBorrow_inv hend
      rw [hout]
      exact .shrBorrow rfl
  case fMutLoan =>
      intros; intros
      rename_i hv hinner hallow ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, houtInner⟩ :=
        Value.EndLifetimes.mutLoan_inv hend
      rw [hout]
      exact .mutLoan rfl (ih (Value.WellFormedL.mutLoan_iff.mp hw) (by lcv_close) hctx houtInner
          rfl)
        (hallow.imp_right hctx.lftDead)
  case fShrLoan =>
      intros; intros
      rename_i hv hinner hallow ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, houtInner⟩ :=
        Value.EndLifetimes.shrLoan_inv hend
      rw [hout]
      have hin := ih (Value.WellFormedL.shrLoan_iff.mp hw) (by lcv_close) hctx houtInner rfl
      rw [Finset.image_insert] at hin
      refine .shrLoan rfl hin ?_
      rcases hallow with hins | hdead | ⟨γ, hγ, hle⟩
      · exact Or.inl hins
      · exact Or.inr (Or.inl (hctx.lftDead hdead))
      · exact Or.inr (Or.inr ⟨LftCtx.endLft Ξ γ,
          Finset.mem_image_of_mem _ hγ, hctx.lftLe hle⟩)
  case fAdt =>
      intros; intros
      rename_i hv hd hlenα hlenτ hlft hvars ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨τe, hout, hlen, hends⟩ :=
        Value.EndLifetimes.adt_inv hend
      subst hout
      exact .adt rfl hd (by simpa only [endLftArgs, List.length_map] using hlenα)
        (hlenτ.trans hlen)
        (AdtLftForgettable.endLifetimes hlft hctx)
        (fun j hj hC =>
          ih j (by omega) hC ((Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (by omega)))
            (by lcv_close) hctx
            (hends j (by omega)) rfl)
  case fCons =>
      intros; intros
      rename_i hv hd hlenτd hn hlenυd hfields ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨τe, υe, hout, hlenτ, hlenυ, hendτ, hendυ⟩ :=
        Value.EndLifetimes.cons_inv hend
      subst hout
      exact .cons rfl hd (hlenτd.trans hlenτ) hn
        (by rw [← hlenυ]; exact hlenυd) (fun k hk =>
        ih k (by omega) ((Value.WellFormedL.cons_iff.mp hw).2.2 _ (List.getElem_mem (by omega))) (by
            lcv_close) hctx
          (hendυ k (by omega)) rfl)
  case fStruct =>
      intros; intros
      rename_i τf hv hd hlenα hlenτ hone hτf _ ih hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨τe, hout, hlen, hends⟩ :=
        Value.EndLifetimes.adt_inv hend
      subst hout
      have hwa := Value.WellFormedL.adt_iff.mp hw
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hτfwf := hτf ▸ TypeDecl.fieldTypes_wellFormedL hD hd hw
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hends j (by omega)).wellFormedL_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hends j (by simpa using hj)).shape).symm),
          (by
            have hc := hlS
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlS
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact Value.EndLifetimes.closed hD (hends j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (D := D) (Δ := Δ)
          (hD.wellFormedCtors hd) hokf
          (AnnOk.of_ends hD hlena hlen
            (fun j hj => (hwa.2 _ (List.getElem_mem hj)).toWF (by lcv_close)) hends)
          hlen hends hτf
      exact .struct rfl hd (by simpa only [endLftArgs, List.length_map] using hlenα)
        (hlenτ.trans hlen) hone rfl (fun k hk =>
        ih k (by omega) (hτfwf k (by omega)) (fieldTypes_LC_of hD hd hlS hw hτf k (by omega)) hctx
          (hendf k (by omega)) rfl)
  case fBot =>
      intros; intros
      rename_i hv hw hlS Ξ _ _ _ hctx hend heq
      subst heq
      subst hv
      obtain ⟨out, hout, hcompat⟩ :=
        Value.EndLifetimes.bot_inv hend
      subst hout
      exact .bot rfl
  case fnPtr =>
    intros; intros
    rename_i hγ hΓ' hr₀ hr₁ hlen hfr hC' hΓ'' hδ hΓ₃ hιlen hιlive hC hsat hargs hret _ _
      hw₀ hw₁ hl₀ hl₁ Ξ Γ' σ₀ σ₁
      hctx h₀ h₁
    have hsrc := fun Α₀ => SubtypeM.fnPtr (Α := Α₀) (m := .regular) hγ hΓ' hr₀ hr₁ hlen hfr hC'
      hΓ'' hδ hΓ₃ hιlen hιlive hC hsat hargs hret
    obtain ⟨C₀, τs₀, τ₀, rfl, -⟩ := Value.mapOptLifetimes_eq_fnPtr hr₀
    obtain ⟨C₁, τs₁, τ₁, rfl, -⟩ := Value.mapOptLifetimes_eq_fnPtr hr₁
    exact Subtype.fnPtr_endTransport hD hsrc hctx hw₀ hl₀ hw₁ hl₁ h₀ h₁
  case fFnPtr =>
    intros; intros
    rename_i hv hw hlS Ξ _ _ _ hctx hend heq
    subst heq; subst hv
    cases hend with
    | fnPtr he ho => subst ho; exact .fnPtr rfl
    | lit he | var he | tuple he | box he | bot he | adt he | cons he
    | mutBorrowDead he | mutBorrowLive he | shrBorrowDead he | shrBorrowLive he
    | mutLoanDead he | mutLoanLive he | shrLoanDead he | shrLoanLive he
    | resLoan he | resBorrow he | ifThenElse he | symbolic he => cases he
  case fnRefl =>
      intros; intros
      rename_i he₀ hw hwT hlS hlT Ξ _ _ _ _ h₀ h₁
      subst he₀
      -- `End-Bottom` is non-deterministic, so the two endings need not be
      -- equal; they are however related by subtyping
      exact (h₀.relatedRecM hD .fnptr hw (by lcv_close) h₁).1.of_empty_alpha
  case fnLiteralValue =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      rw [h₀.lit_inv, h₁.lit_inv]
      exact .literalValue rfl rfl
  case fnMutBorrow =>
      intros; intros
      rename_i he₀ he₁ hle hp hc ihp ihc hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a_p, a_c, hout₀, ha_p, ha_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv h₀
      obtain ⟨b_p, b_c, hout₁, hb_p, hb_c⟩ :=
        Value.EndLifetimes.mutBorrow_inv h₁
      rw [hout₀, hout₁]
      have hw' := ((SubtypeM.mutBorrow (D := D) (Δ := Δ)
        rfl rfl hle hp hc).wellFormedL_iff hD).mp hw
      have hsp : _ := ihp (Value.WellFormedL.mutBorrow_iff.mp hw').2.1 (by wfr_close)
        (by lcv_close) (by lcv_close) hctx hb_p ha_p
      have hsc : _ := ihc (Value.WellFormedL.mutBorrow_iff.mp hw).2.2 (by wfr_close)
        (by lcv_close) (by lcv_close) hctx ha_c hb_c
      rw [Finset.image_empty] at hsp
      exact .mutBorrow rfl rfl (hctx.lftLe hle) hsp
        (hsc.change_alpha hctx.filterLe)
  case fnShrBorrow =>
      intros; intros
      rename_i he₀ he₁ hle _ ihs hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrBorrow_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrBorrow_inv h₁
      rw [hout₀, hout₁]
      exact .shrBorrow rfl rfl (hctx.lftLe hle)
        (ihs (Value.WellFormedL.shrBorrow_iff.mp hw) (by wfr_close) (by lcv_close) (by lcv_close)
            hctx ha hb)
  case fnMutLoan =>
      intros; intros
      rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.mutLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₀, hout₁]
      exact .mutLoan rfl rfl (hctx.lftLe hle) (ih (Value.WellFormedL.mutLoan_iff.mp hw)
        (by wfr_close) (by lcv_close) (by lcv_close) hctx ha hb)
  case fnShrLoan =>
      intros; intros
      rename_i he₀ he₁ hle hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.shrLoan_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv h₁
      rw [hout₀, hout₁]
      have hin : _ := ih (Value.WellFormedL.shrLoan_iff.mp hw) (by wfr_close) (by lcv_close) (by
          lcv_close) hctx ha hb
      rw [Finset.image_insert] at hin
      exact .shrLoan rfl rfl (hctx.lftLe hle) hin
  case fnResBorrow =>
      intros; intros; rename_i he₀ he₁ hα hβ hp hf ihp ihf hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, af, ho₀, hep₀, hef₀⟩ := h₀.resBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resBorrow_iff.mp hw
      have hsp := ihp hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hep₀ hep₁
      have hsf := ihf ((hf.wellFormedL_iff hD).mpr hr.2.2) (by wfr_close) (by lcv_close) (by
          lcv_close) hctx hef₁ hef₀
      rw [Finset.image_empty] at hsf
      exact .resBorrow rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ)
        (hsp.change_alpha hctx.filterLe) hsf
  case fnResBorrowRight =>
      intros; intros; rename_i he₀ he₁ hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨af, ap, ho₀, hef₀, hep₀⟩ := h₀.mutBorrow_inv
      obtain ⟨bp, bf, ho₁, hep₁, hef₁⟩ := h₁.resBorrow_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.mutBorrow_iff.mp hw
      exact .transRule
        (.mutBorrow rfl rfl (.refl rfl)
          (hef₀.relatedRecM hD .fnptr hr.2.1 (by lcv_close) hef₁).2
          (hep₀.relatedRecM hD .fnptr hr.2.2 (by lcv_close) hep₁).1.of_empty_alpha)
        (.resBorrowRight rfl rfl)
  case fnResLoan =>
      intros; intros; rename_i he₀ he₁ hα hβ hp hc hf ihp ihc ihf hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨ap, ac, af, ho₀, hep₀, hec₀, hef₀⟩ := h₀.resLoan_inv
      obtain ⟨bp, bc, bf, ho₁, hep₁, hec₁, hef₁⟩ := h₁.resLoan_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.resLoan_iff.mp hw
      have hsp := ihp ((hp.wellFormedL_iff hD).mpr hr.2.2.1) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx hep₁ hep₀
      have hsc := ihc hr.2.2.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx hec₀ hec₁
      rw [Finset.image_empty] at hsp
      exact .resLoan rfl rfl (hctx.lftLe hα) (hctx.lftLe hβ) hsp
        (hsc.change_alpha hctx.filterLe)
        (ihf hr.2.2.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx hef₀ hef₁)
  case fnBox =>
      intros; intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, ha⟩ :=
        Value.EndLifetimes.box_inv h₀
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.box_inv h₁
      rw [hout₀, hout₁]
      exact .box rfl rfl (ih (Value.WellFormedL.box_iff.mp hw) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx ha hb)
  case fnTuple =>
      intros; intros
      rename_i he₀ he₁ hlen hsubs ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨a, hout₀, hlenA, ha⟩ :=
        Value.EndLifetimes.tuple_inv h₀
      obtain ⟨b, hout₁, hlenB, hb⟩ :=
        Value.EndLifetimes.tuple_inv h₁
      subst hout₀
      subst hout₁
      exact .tuple rfl rfl (by omega)
        (fun i hi => ih i (by omega) (Value.WellFormedL.tuple_iff.mp hw _ (List.getElem_mem (by
            omega)))
          (by wfr_close) (by lcv_close) (by lcv_close) hctx
          (ha i (by omega)) (hb i (by omega)))
  case fnBot =>
      intros; intros
      rename_i he₀ he₁ hforget hc hbot ihforget hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hcb⟩ :=
        Value.EndLifetimes.bot_inv h₁
      subst hout₁
      exact .bot rfl rfl (ihforget hw (by lcv_close) hctx h₀ rfl)
        (Compat.trans hcb.symm
          (Compat.trans hc ((h₀.wellFormedL_compat hD (Δ := Δ)).2 hw))) (fun hm => by
            obtain ⟨τ'', rfl⟩ := hbot hm
            obtain ⟨b', hb', -⟩ := Value.EndLifetimes.bot_inv h₀
            exact ⟨b', hb'⟩)
  case fnMutLoanRight =>
      intros; intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.mutLoan_inv h₁
      rw [hout₁]
      exact .mutLoanRight rfl rfl (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ hb)
  case fnShrLoanRight =>
      intros; intros
      rename_i he₀ he₁ hinner ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨b, hout₁, hb⟩ :=
        Value.EndLifetimes.shrLoan_inv h₁
      rw [hout₁]
      have hin : _ := ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ hb
      rw [Finset.image_insert] at hin
      exact .shrLoanRight rfl rfl hin
  case fnAdt =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hlfts hlenτ hargs ih hw hwT hlS hlT Ξ Γ' _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv h₁
      subst hout₀
      subst hout₁
      refine .adt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (fun i hi => ?_) (by omega) (fun j hj => ?_)
      · have hlft := hlfts i (by simpa [endLftArgs] using hi)
        simpa only [endLftArgs_eq_map, List.getElem_map] using
          hctx.lftComp hlft
      · have hwj := (Value.WellFormedL.adt_iff.mp hw).2 _ (List.getElem_mem (n := j) (by omega))
        have hwj' := (Value.WellFormedL.adt_iff.mp hwT).2 _
          (List.getElem_mem (n := j) (by omega))
        exact SubtypeMode.casesOn_elimEnd (R := fun a => SubtypeMV D Δ Γ' a _ _ _)
          (Q := fun a => SubtypeMV D Δ _ a _ _ _) (ih j (by omega))
          (fun _ h => h hwj hwj' (by lcv_close) (by lcv_close) hctx
            (hend₀ j (by omega)) (hend₁ j (by omega)))
          (fun _ h => h hwj hwj' (by lcv_close) (by lcv_close) hctx
            (hend₀ j (by omega)) (hend₁ j (by omega)))
          (fun _ h => h hwj hwj' (by lcv_close) (by lcv_close) hctx
            (hend₀ j (by omega)) (hend₁ j (by omega)))
  case fnCons =>
      intros; intros
      rename_i he₀ he₁ hlenτ hcompat hlenυ hfields ihυ hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormedL.cons_iff.mp hw
      refine .cons rfl rfl (by omega) ?_ (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((Value.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (by lcv_close) (by lcv_close) hctx
          (hendυ₀ k (by omega)) (hendυ₁ k (by omega))
  case fnConsAdt =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hlenτ hcompat hn hf hlenυ hfields ihυ hw hwT hlS hlT Ξ _ _ _ hctx
        h₀ h₁
      -- `TypeDecl.fieldTypes_endLifetimes` says that instantiating the
      -- declared field types commutes with ending; the field induction
      -- hypothesis then applies at the ended field types.
      subst he₀
      subst he₁
      obtain ⟨τe₀, υe₀, hout₀, hlenτ₀, hlenυ₀, hendτ₀, hendυ₀⟩ :=
        Value.EndLifetimes.cons_inv h₀
      obtain ⟨τe₁, hout₁, hlen₁, hend₁⟩ :=
        Value.EndLifetimes.adt_inv h₁
      subst hout₀
      subst hout₁
      have hwc := Value.WellFormedL.cons_iff.mp hw
      have hwa := Value.WellFormedL.adt_iff.mp
        ((SubtypeM.consAdt rfl rfl hd hlenα hlenτ hcompat hn hf hlenυ
          hfields).wellFormedL_iff hD |>.mp hw)
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen₁, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₁ j (by omega)).wellFormedL_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₁) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₁ j (by simpa using hj)).shape).symm),
          (by
            have hc := hlT
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlT
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact Value.EndLifetimes.closed hD (hend₁ j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf (AnnOk.of_ends hD hlena hlen₁
            (fun j hj => (hwa.2 _ (List.getElem_mem hj)).toWF (by lcv_close)) hend₁) hlen₁
          hend₁ hf
      refine .consAdt rfl rfl hd (by simpa [endLftArgs] using hlenα)
        (by omega) ?_ hn rfl (by omega) (fun k hk => ?_)
      · intro j hj
        exact (hendτ₀ j (by omega)).symm.trans
          ((hcompat j (by omega)).trans
            (((hend₁ j (by omega)).wellFormedL_compat hD).2
              (hwa.2 _ (List.getElem_mem (by omega)))))
      · exact ihυ k (by omega) (hwc.2.2 _ (List.getElem_mem (by omega)))
          ((hf ▸ TypeDecl.fieldTypes_wellFormedL hD hd hwT) k (by omega))
          (by lcv_close) (fieldTypes_LC_of hD hd hlT hwT hf k (by omega)) hctx
          (hendυ₀ k (by omega)) (hendf k (by omega))
  case fnAdtStruct =>
      intros; intros
      rename_i he₀ he₁ hd hlenα hone hlenτ hcompat hf hlenυ hfields ihυ hw hwT hlS hlT Ξ _ _ _ hctx
        h₀ h₁
      /- Mirror of `Subtype-Cons-Adt` with source and target swapped: the
         source ADT is unfolded at its own arguments, so its declared field
         types are the ones ended (via `TypeDecl.fieldTypes_endLifetimes`),
         and the target constructor application supplies the field endings on
         the other side. -/
      subst he₀
      subst he₁
      obtain ⟨τe₀, hout₀, hlen₀, hend₀⟩ :=
        Value.EndLifetimes.adt_inv h₀
      obtain ⟨τe₁, υe₁, hout₁, hlenτ₁, hlenυ₁, hendτ₁, hendυ₁⟩ :=
        Value.EndLifetimes.cons_inv h₁
      subst hout₀
      subst hout₁
      have hwa := Value.WellFormedL.adt_iff.mp hw
      obtain ⟨T_da, hda, _, hlena⟩ := hwa.1
      obtain rfl := hda.unique hd
      have hτfwf := hf ▸ TypeDecl.fieldTypes_wellFormedL hD hd hw
      have hokf : SubstWfOk D T_da Δ _ _ :=
        ⟨hD, hlena, hlena.trans hlen₀, hwa.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₀ j (by omega)).wellFormedL_iff hD).mp
              (hwa.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₀) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₀ j (by simpa using hj)).shape).symm),
          (by
            have hc := hlS
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact hc.2),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            have hc := hlS
            simp only [Value.ClosedIn, Values.LC_iff] at hc
            exact Value.EndLifetimes.closed hD (hend₀ j (by omega))
              (hc.2 _ (List.getElem_mem (by omega))))⟩
      obtain ⟨hlenf, hendf⟩ :=
        TypeDecl.fieldTypes_endLifetimes (Δ := Δ)
          (hD.wellFormedCtors hd) hokf (AnnOk.of_ends hD hlena hlen₀
            (fun j hj => (hwa.2 _ (List.getElem_mem hj)).toWF (by lcv_close)) hend₀) hlen₀
          hend₀ hf
      refine .adtStruct rfl rfl hd (by simpa [endLftArgs] using hlenα)
        hone (by omega) ?_ rfl (by omega) (fun k hk => ?_)
      · intro j hj
        exact (((hend₀ j (by omega)).wellFormedL_compat hD).2
          (hwa.2 _ (List.getElem_mem (by omega)))).symm.trans
          ((hcompat j (by omega)).trans (hendτ₁ j (by omega)))
      · exact ihυ k (by omega) (hτfwf k (by omega))
          ((Value.WellFormedL.cons_iff.mp hwT).2.2 _ (List.getElem_mem (by omega)))
          (fieldTypes_LC_of hD hd hlS hw hf k (by omega)) (by lcv_close) hctx
          (hendf k (by omega)) (hendυ₁ k (by omega))
  case fnFnPtr =>
    intros; intros
    rename_i hγ hΓ' hr₀ hr₁ hlen hfr hC' hΓ'' hδ hΓ₃ hιlen hιlive hC hsat hargs hret _ _
      hw₀ hw₁ hl₀ hl₁ Ξ Γ' σ₀ σ₁
      hctx h₀ h₁
    have hsrc := fun Α₀ => SubtypeM.fnPtr (Α := Α₀) (m := .fnptr) hγ hΓ' hr₀ hr₁ hlen hfr hC'
      hΓ'' hδ hΓ₃ hιlen hιlive hC hsat hargs hret
    obtain ⟨C₀, τs₀, τ₀, rfl, -⟩ := Value.mapOptLifetimes_eq_fnPtr hr₀
    obtain ⟨C₁, τs₁, τ₁, rfl, -⟩ := Value.mapOptLifetimes_eq_fnPtr hr₁
    exact SubtypeM.fnPtr_endTransportM hD hsrc hctx hw₀ hl₀ hw₁ hl₁ h₀ h₁
  case fnIfThenElse =>
      intros; intros; rename_i he₀ he₁ hs₀ hs₁ ih₀ ih₁ hw hwT hlS hlT Ξ Γ' σ₀ σ₁ hctx h₀ h₁
      subst he₀; subst he₁
      obtain ⟨a₀, a₁, ho₀, ha₀, ha₁⟩ := h₀.ifThenElse_inv
      obtain ⟨b₀, b₁, ho₁, hb₀, hb₁⟩ := h₁.ifThenElse_inv
      rw [ho₀, ho₁]
      have hr := Value.WellFormedL.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hr.2.1 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha₀
          hb₀)
        (ih₁ hr.2.2 (by wfr_close) (by lcv_close) (by lcv_close) hctx ha₁ hb₁)
  case fnCovariant =>
      intros; intros
      rename_i hsub ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      exact .covariant (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ h₁)
  case fnContravariant =>
      intros; intros
      rename_i hsub ih hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      exact .contravariant (ih ((hsub.wellFormedL_iff hD).mpr hw) (by wfr_close) (by lcv_close)
        (by lcv_close) hctx h₁ h₀)
  case fnInvariant =>
      intros; intros
      rename_i hsub hsub' ih ih' hw hwT hlS hlT Ξ _ _ _ hctx h₀ h₁
      exact .invariant (ih hw (by wfr_close) (by lcv_close) (by lcv_close) hctx h₀ h₁)
        (ih' ((hsub.wellFormedL_iff hD).mp hw) (by wfr_close) (by lcv_close) (by lcv_close) hctx h₁
            h₀)

/-- **Transport along lifetime ending**, between closed values:
    `subtypeBlock_endTransportSanitized`, sanitizing being the identity on
    closed values. -/
private theorem subtypeBlock_endTransport {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} :
    (∀ {Γ : LftCtx} {v₀ v₁ : Value}, SharedSubtype D Δ Γ v₀ v₁ →
      v₀.WellFormedL D Δ → v₀.ClosedIn [] → v₁.ClosedIn [] →
      ∀ {Ξ Γ' : LftCtx} {τ'₀ τ'₁ : Value}, EndCtx Γ Γ' Ξ →
        v₀.EndLifetimes D Ξ τ'₀ → v₁.EndLifetimes D Ξ τ'₁ →
        SharedSubtype D Δ Γ' τ'₀ τ'₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}, Subtype D Δ Γ Α v₀ v₁ →
      v₀.WellFormedL D Δ → v₀.ClosedIn [] → v₁.ClosedIn [] →
      ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        v₀.EndLifetimes D Ξ σ₀ → v₁.EndLifetimes D Ξ σ₁ →
        Subtype D Δ Γ' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {v₀ v₁ : Value}, SubtypeM D Δ Γ Α .fnptr v₀ v₁ →
      v₀.WellFormedL D Δ → v₀.ClosedIn [] → v₁.ClosedIn [] →
      ∀ {Ξ Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
        v₀.EndLifetimes D Ξ σ₀ → v₁.EndLifetimes D Ξ σ₁ →
        SubtypeM D Δ Γ' (Α.image (LftCtx.endLft Ξ)) .fnptr σ₀ σ₁) ∧
    (∀ {Γ : LftCtx} {Α : LftSet} {inside : Bool} {v : Value},
      Forgettable D Δ Γ Α inside v → v.WellFormedL D Δ → v.ClosedIn [] →
      ∀ {Ξ Γ' : LftCtx} {σ : Value}, EndCtx Γ Γ' Ξ → v.EndLifetimes D Ξ σ →
        Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ)) inside σ) := by
  obtain ⟨hS, hT, hM, hF⟩ := subtypeBlock_endTransportSanitized (Δ := Δ) hD
  refine ⟨fun h hw hl₀ hl₁ Ξ Γ' _ _ hctx h₀ h₁ => ?_,
    fun h hw hl₀ hl₁ Ξ Γ' _ _ hctx h₀ h₁ => ?_, fun h hw hl₀ hl₁ Ξ Γ' _ _ hctx h₀ h₁ => ?_,
    fun h hw hl Ξ Γ' _ hctx h₀ => ?_⟩
  · have hw₁ := (h.wellFormedL_iff hD).mp hw
    rw [← Value.sanitize_of_LC _ [] hl₀] at h₀
    rw [← Value.sanitize_of_LC _ [] hl₁] at h₁
    exact hS h hw hw₁ hl₀ hl₁ hctx h₀ h₁
  · have hw₁ := (h.wellFormedL_iff hD).mp hw
    rw [← Value.sanitize_of_LC _ [] hl₀] at h₀
    rw [← Value.sanitize_of_LC _ [] hl₁] at h₁
    exact hT h hw hw₁ hl₀ hl₁ hctx h₀ h₁
  · have hw₁ := (h.wellFormedL_iff hD).mp hw
    rw [← Value.sanitize_of_LC _ [] hl₀] at h₀
    rw [← Value.sanitize_of_LC _ [] hl₁] at h₁
    exact hM h hw hw₁ hl₀ hl₁ hctx h₀ h₁
  · rw [← Value.sanitize_of_LC _ [] hl] at h₀
    exact hF h hw hl hctx h₀ rfl


/-- `SharedSubtype.endLifetimes` under structural well-formedness and local
    closedness outside the layout annotations (local closure is not preserved
    by lifetime ending). -/
theorem SharedSubtype.endLifetimesRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₀ : τ₀.ClosedIn [] := by lcv_close)
    (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    SharedSubtype D Δ Γ' τ'₀ τ'₁ :=
  (subtypeBlock_endTransport hD).1 h hw hl₀ hl₁ hctx h₀ h₁

/-- `SharedSubtype.endLifetimesRec` between endings of the sanitized endpoints
    (`subtypeBlock_endTransportSanitized`). -/
theorem SharedSubtype.endLifetimesSan {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {Ξ : LftCtx} (hctx : EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (hw : τ₀.WellFormedL D Δ)
    (h₀ : (τ₀.sanitize []).EndLifetimes D Ξ τ'₀)
    (h₁ : (τ₁.sanitize []).EndLifetimes D Ξ τ'₁) (hl₀ : τ₀.Closed := by lcv_close)
    (hl₁ : τ₁.Closed := by lcv_close) :
    SharedSubtype D Δ Γ' τ'₀ τ'₁ :=
  (subtypeBlock_endTransportSanitized hD).1 h hw ((h.wellFormedL_iff hD hl₀).mp hw) hl₀
    hl₁ hctx h₀ h₁

/-- Transporting subtyping along lifetime ending (`subtypeBlock_endTransport`). -/
private theorem Subtype.endTransport {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx}
    {Ξ : LftCtx} {Γ : LftCtx} {Α : LftSet} {τ₀ τ₁ : Value}
    (h : Subtype D Δ Γ Α τ₀ τ₁) :
    ∀ {Γ' : LftCtx} {σ₀ σ₁ : Value}, EndCtx Γ Γ' Ξ →
      τ₀.WellFormedL D Δ → τ₀.ClosedIn [] → τ₁.ClosedIn [] →
      τ₀.EndLifetimes D Ξ σ₀ → τ₁.EndLifetimes D Ξ σ₁ →
      Subtype D Δ Γ' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁ :=
  fun hctx hw hl₀ hl₁ h₀ h₁ => (subtypeBlock_endTransport hD).2.1 h hw hl₀ hl₁ hctx h₀ h₁

/-- `Subtype.endLifetimesCtx_image` under structural well-formedness only. -/
theorem Subtype.endLifetimesCtx_imageRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ) {τ₀ τ₁ σ₀ σ₁ : Value}
    (h : Subtype D Δ Γ Α τ₀ τ₁) (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ σ₀) (h₁ : τ₁.EndLifetimes D Ξ σ₁)
    (hl₀ : τ₀.ClosedIn [] := by lcv_close) (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    Subtype D Δ Γ' (Α.image (LftCtx.endLft Ξ)) σ₀ σ₁ :=
  h.endTransport hD hctx hw hl₀ hl₁ h₀ h₁


/-- The transport of subtyping across `Value.EndLifetimes`, at an arbitrary
    enclosing shared-loan index.

    `Subtype.endTransport` lands at `Α.image (LftCtx.endLft Ξ)`; the premise
    `hΑ` says the ending map is the identity on `Α`, which is exactly the case
    when no lifetime of `Α` is being ended — the situation of the terminal phase
    of `Reorg-EndLifetimes`, where the values involved satisfy
    `Value.noLifetimeFor Ξ`. -/
theorem Subtype.endLifetimesCtx_alpha {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, LftCtx.endLft Ξ β = β)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ Α τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    Subtype D Δ Γ' Α τ'₀ τ'₁ := by
  have hs := h.endTransport hD hctx hw.toL hw.closed hl₁ h₀ h₁
  have himg : Α.image (LftCtx.endLft Ξ) = Α := by
    rw [Finset.image_congr (g := id) (fun β hβ => hΑ β hβ), Finset.image_id]
  rwa [himg] at hs

/-- `Subtype.endLifetimesCtx` under structural well-formedness only. -/
theorem Subtype.endLifetimesCtxRec {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₀ : τ₀.ClosedIn [] := by lcv_close)
    (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    Subtype D Δ Γ' ∅ τ'₀ τ'₁ := by
  have h' : _ := h.endTransport hD hctx hw hl₀ hl₁ h₀ h₁
  rwa [Finset.image_empty] at h'

theorem Subtype.endLifetimesCtx {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Γ' : LftCtx} {Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ)
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D Ξ τ'₀)
    (h₁ : τ₁.EndLifetimes D Ξ τ'₁) (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    Subtype D Δ Γ' ∅ τ'₀ τ'₁ :=
  Subtype.endLifetimesCtx_alpha hD hctx (fun _ hx => absurd hx (by simp)) h hw
    h₀ h₁ hl₁

/-- The forgettable half of the transport (`subtypeBlock_endTransport`). -/
private theorem endForget {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Ξ : LftCtx} {Α : LftSet}
    {inside : Bool} {τ : Value}
    (hforget : Forgettable D Δ Γ Α inside τ) :
    ∀ {Γ' : LftCtx} {τ' : Value}, EndCtx Γ Γ' Ξ → τ.WellFormedL D Δ → τ.ClosedIn [] →
      τ.EndLifetimes D Ξ τ' →
      Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ)) inside τ' :=
  fun hctx hw hl hend => (subtypeBlock_endTransport hD).2.2.2 hforget hw hl hctx hend

/-- `Forgettable.endLifetimesCtx_image` under structural well-formedness only. -/
theorem Forgettable.endLifetimesCtx_imageRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ) {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormedL D Δ)
    (hend : τ.EndLifetimes D Ξ τ') (hl : τ.ClosedIn [] := by lcv_close) :
    Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ)) inside τ' :=
  endForget hD h hctx hw hl hend

/-- The forgettability projection with the actual normalized ambient index. -/
theorem Forgettable.endLifetimesCtx_image {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ) {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Ξ τ') :
    Forgettable D Δ Γ' (Α.image (LftCtx.endLft Ξ)) inside τ' :=
  endForget hD h hctx hw.toL hw.closed hend

/-- The forgettable half of `Subtype.endLifetimesCtx_alpha`. -/
theorem Forgettable.endLifetimesCtx_alpha {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : LftCtx} {Α : LftSet}
    (hctx : EndCtx Γ Γ' Ξ)
    (hΑ : ∀ β ∈ Α, LftCtx.endLft Ξ β = β)
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ Α inside τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Ξ τ') :
    Forgettable D Δ Γ' Α inside τ' := by
  have hs := endForget hD h hctx hw.toL hw.closed hend
  have himg : Α.image (LftCtx.endLft Ξ) = Α := by
    rw [Finset.image_congr (g := id) (fun β hβ => hΑ β hβ), Finset.image_id]
  rwa [himg] at hs

theorem Forgettable.endLifetimesCtx {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ)
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ ∅ inside τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Ξ τ') :
    Forgettable D Δ Γ' ∅ inside τ' :=
  Forgettable.endLifetimesCtx_alpha hD hctx (fun _ hx => absurd hx (by simp)) h
    hw hend

private theorem Forgettable.endLifetimesCtxRec {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ Γ' : LftCtx} {Ξ : LftCtx}
    (hctx : EndCtx Γ Γ' Ξ)
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ ∅ inside τ) (hw : τ.WellFormedL D Δ)
    (hend : τ.EndLifetimes D Ξ τ') (hl : τ.ClosedIn [] := by lcv_close) :
    Forgettable D Δ Γ' ∅ inside τ' := by
  have h' : _ := endForget hD h hctx hw hl hend
  rwa [Finset.image_empty] at h'

theorem Subtype.endLifetimes {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormed D Δ)
    (h₀ : τ₀.EndLifetimes D (Γ.killSet Alpha) τ'₀)
    (h₁ : τ₁.EndLifetimes D (Γ.killSet Alpha) τ'₁) (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    Subtype D Δ (Γ.killSet Alpha) ∅ τ'₀ τ'₁ :=
  h.endLifetimesCtx hD (EndCtx.of_killSet Γ Alpha) hw h₀ h₁ hl₁

/-- `Subtype.endLifetimes` under structural well-formedness only. -/
theorem Subtype.endLifetimesRec {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : Subtype D Δ Γ ∅ τ₀ τ₁) (hw : τ₀.WellFormedL D Δ)

    (h₀ : τ₀.EndLifetimes D (Γ.killSet Alpha) τ'₀)
    (h₁ : τ₁.EndLifetimes D (Γ.killSet Alpha) τ'₁) (hl₀ : τ₀.ClosedIn [] := by lcv_close)
    (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    Subtype D Δ (Γ.killSet Alpha) ∅ τ'₀ τ'₁ :=
  h.endLifetimesCtxRec hD (EndCtx.of_killSet Γ Alpha) hw h₀ h₁ hl₀ hl₁

private theorem SharedSubtype.endLifetimes_killSet {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {Alpha : Finset Lifetime}
    {τ₀ τ₁ τ'₀ τ'₁ : Value} (h : SharedSubtype D Δ Γ τ₀ τ₁)
    (hw : τ₀.WellFormedL D Δ)
    (h₀ : τ₀.EndLifetimes D (Γ.killSet Alpha) τ'₀)
    (h₁ : τ₁.EndLifetimes D (Γ.killSet Alpha) τ'₁) (hl₀ : τ₀.ClosedIn [] := by lcv_close)
    (hl₁ : τ₁.ClosedIn [] := by lcv_close) :
    SharedSubtype D Δ (Γ.killSet Alpha) τ'₀ τ'₁ :=
  (subtypeBlock_endTransport hD).1 h hw hl₀ hl₁ (EndCtx.of_killSet Γ Alpha) h₀ h₁

private theorem Forgettable.endLifetimes {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    {inside : Bool} {τ τ' : Value}
    (h : Forgettable D Δ Γ ∅ inside τ) (hw : τ.WellFormedL D Δ)
    (hend : τ.EndLifetimes D (Γ.killSet Alpha) τ') (hl : τ.ClosedIn [] := by lcv_close) :
    Forgettable D Δ (Γ.killSet Alpha) ∅ inside τ' := by
  have h' : _ := endForget hD h (EndCtx.of_killSet Γ Alpha) hw hl hend
  rwa [Finset.image_empty] at h'

private theorem Forgettable.endLifetimes_top {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx}
    {Alpha : Finset Lifetime}
    {τ τ' : Value} (h : Forgettable D Δ Γ ∅ false τ) (hw : τ.WellFormedL D Δ)

    (hend : τ.EndLifetimes D (Γ.killSet Alpha) τ') (hl : τ.ClosedIn [] := by lcv_close) :
    Forgettable D Δ (Γ.killSet Alpha) ∅ false τ' :=
  h.endLifetimes hD hw hend hl

/-- Polarity of a position, for comparing the two endings: at a positive
    position the regularly ended value is below the strongly ended one, at a
    negative position it is above it. -/
private inductive EndPol where
  | positive
  | negative

private def EndingSubtype (D : DeclCtx) (Δ : TyVarCtx) (polarity : EndPol)
    (Γ : LftCtx) (regular strong : Value) : Prop :=
  match polarity with
  | .positive => Subtype D Δ Γ ∅ regular strong
  | .negative => Subtype D Δ Γ ∅ strong regular

/-- The proof-side invariant of the comparison: at a negative position nothing
    may use a dead lifetime. Every polarity flip happens below a node that strong
    ending does not replace, hence that does not use a dead lifetime. -/
private def NegClean (D : DeclCtx) (Γ : LftCtx) (polarity : EndPol) (τ : Value) : Prop :=
  polarity = .negative → ¬ τ.HasDeadBorrow D Γ

private theorem NegClean.mono {D : DeclCtx} {Γ : LftCtx} {polarity : EndPol} {τ σ : Value}
    (h : NegClean D Γ polarity τ) (hl : σ.HasDeadBorrow D Γ → τ.HasDeadBorrow D Γ) :
    NegClean D Γ polarity σ :=
  fun hp hs => h hp (hl hs)

/-- The hypotheses on the compared type of `Value.endLifetimes_strongEnd`: its
    well-formedness and a bound `N` on its size, for the recursion on the
    opened components of function pointers. Proof-only. -/
private def EndGood (D : DeclCtx) (Δ : TyVarCtx) (N : Nat) (τ : Value) : Prop :=
  τ.WellFormed D Δ ∧ τ.nodes ≤ N

private theorem Values.nodes_mem_le {τs : List Value} {τ : Value} (h : τ ∈ τs) :
    τ.nodes ≤ Values.nodes τs := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp h
  exact Values.nodes_getElem_le τs i hi

private theorem EndGood.box {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {τ : Value}
    (h : EndGood D Δ N (.box τ)) : EndGood D Δ N τ := by
  obtain ⟨hw, hN⟩ := h
  simp only [Value.nodes] at hN
  exact ⟨Value.WellFormed.box_iff.mp hw, by omega⟩

private theorem EndGood.ifThenElse {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {s : SymbolId}
    {τ₀ τ₁ : Value} (h : EndGood D Δ N (.ifThenElse s τ₀ τ₁)) :
    Compat D τ₀ τ₁ ∧ EndGood D Δ N τ₀ ∧ EndGood D Δ N τ₁ := by
  obtain ⟨hw, hN⟩ := h
  have hw' := Value.WellFormed.ifThenElse_iff.mp hw
  simp only [Value.nodes] at hN
  exact ⟨hw'.1, ⟨hw'.2.1, by omega⟩, ⟨hw'.2.2, by omega⟩⟩

private theorem EndGood.tuple {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {τs : List Value}
    (h : EndGood D Δ N (.tuple τs)) : ∀ τ ∈ τs, EndGood D Δ N τ := by
  obtain ⟨hw, hN⟩ := h
  simp only [Value.WellFormed.tuple_iff] at hw
  simp only [Value.nodes] at hN
  exact fun τ hτ => ⟨hw τ hτ, by have := Values.nodes_mem_le hτ; omega⟩

private theorem EndGood.shrBorrow {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {α : Option LftVar}
    {τ : Value} (h : EndGood D Δ N (.shrBorrow α τ)) : EndGood D Δ N τ := by
  obtain ⟨hw, hN⟩ := h
  simp only [Value.nodes] at hN
  exact ⟨(Value.WellFormed.shrBorrow_iff.mp hw).1, by omega⟩

private theorem EndGood.mutLoan {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {α : Option LftVar}
    {τ : Value} (h : EndGood D Δ N (.mutLoan α τ)) : EndGood D Δ N τ := by
  obtain ⟨hw, hN⟩ := h
  simp only [Value.nodes] at hN
  exact ⟨(Value.WellFormed.mutLoan_iff.mp hw).1, by omega⟩

private theorem EndGood.shrLoan {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {α : Option LftVar}
    {τ : Value} (h : EndGood D Δ N (.shrLoan α τ)) : EndGood D Δ N τ := by
  obtain ⟨hw, hN⟩ := h
  simp only [Value.nodes] at hN
  exact ⟨(Value.WellFormed.shrLoan_iff.mp hw).1, by omega⟩

private theorem EndGood.mutBorrow {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {α : Option LftVar}
    {p c : Value} (h : EndGood D Δ N (.mutBorrow α p c)) :
    Compat D p c ∧ EndGood D Δ N p ∧ EndGood D Δ N c := by
  obtain ⟨hw, hN⟩ := h
  have hw' := Value.WellFormed.mutBorrow_iff.mp hw
  simp only [Value.nodes] at hN
  exact ⟨hw'.1, ⟨hw'.2.1, by omega⟩, ⟨hw'.2.2.1, by omega⟩⟩

private theorem EndGood.resBorrow {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    {α β : Option LftVar} {p f : Value} (h : EndGood D Δ N (.resBorrow α p β f)) :
    Compat D p f ∧ EndGood D Δ N p ∧ EndGood D Δ N f := by
  obtain ⟨hw, hN⟩ := h
  have hw' := Value.WellFormed.resBorrow_iff.mp hw
  simp only [Value.nodes] at hN
  exact ⟨hw'.1, ⟨hw'.2.1, by omega⟩, ⟨hw'.2.2.1, by omega⟩⟩

private theorem EndGood.resLoan {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    {α β : Option LftVar} {p c f : Value} (h : EndGood D Δ N (.resLoan α p c β f)) :
    Compat D p c ∧ Compat D p f ∧ EndGood D Δ N p ∧ EndGood D Δ N c ∧ EndGood D Δ N f := by
  obtain ⟨hw, hN⟩ := h
  have hw' := Value.WellFormed.resLoan_iff.mp hw
  simp only [Value.nodes] at hN
  exact ⟨hw'.1, hw'.2.1, ⟨hw'.2.2.1, by omega⟩, ⟨hw'.2.2.2.1, by omega⟩,
    ⟨hw'.2.2.2.2.1, by omega⟩⟩

private theorem EndGood.adt {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {T : String}
    {αs : List (Option LftVar)} {τs : List Value} (h : EndGood D Δ N (.adt T αs τs)) :
    (∃ T_d, D.HasTypeDecl T T_d ∧ T_d.lifetimes.length = αs.length ∧
      T_d.typeVars.length = τs.length) ∧ ∀ τ ∈ τs, EndGood D Δ N τ := by
  obtain ⟨hw, hN⟩ := h
  obtain ⟨hT, hargs, -⟩ := Value.WellFormed.adt_iff.mp hw
  simp only [Value.nodes] at hN
  exact ⟨hT, fun τ hτ' => ⟨hargs τ hτ', by have := Values.nodes_mem_le hτ'; omega⟩⟩

private theorem EndGood.cons {D : DeclCtx} {Δ : TyVarCtx} {N : Nat} {T : String} {n : Nat}
    {τs υs : List Value} (h : EndGood D Δ N (.cons T n τs υs)) :
    ∀ υ ∈ υs, EndGood D Δ N υ := by
  obtain ⟨hw, hN⟩ := h
  have hw' := (Value.WellFormed.cons_iff.mp hw).2.2
  simp only [Value.nodes] at hN
  exact fun υ hυ => ⟨hw' υ hυ, by have := Values.nodes_mem_le hυ; omega⟩

/-- The activated reserved borrow is as large as the reserved borrow. -/
private theorem EndGood.resBorrow_activate {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    {α β : Option LftVar} {p f : Value} (h : EndGood D Δ N (.resBorrow α p β f)) :
    EndGood D Δ N (.mutBorrow β f p) := by
  obtain ⟨hw, hN⟩ := h
  have hw' := Value.WellFormed.resBorrow_iff.mp hw
  simp only [Value.nodes] at hN
  refine ⟨Value.WellFormed.mutBorrow_iff.mpr ⟨hw'.1.symm, hw'.2.2.1, hw'.2.1, hw'.2.2.2.2⟩, ?_⟩
  simp only [Value.nodes]
  omega

private theorem EndGood.resLoan_activate {D : DeclCtx} {Δ : TyVarCtx} {N : Nat}
    {α β : Option LftVar} {p c f : Value} (h : EndGood D Δ N (.resLoan α p c β f)) :
    EndGood D Δ N (.mutLoan β f) := by
  obtain ⟨hw, hN⟩ := h
  have hw' := Value.WellFormed.resLoan_iff.mp hw
  simp only [Value.nodes] at hN
  refine ⟨Value.WellFormed.mutLoan_iff.mpr ⟨hw'.2.2.2.2.1, hw'.2.2.2.2.2.2⟩, ?_⟩
  simp only [Value.nodes]
  omega

/-! #### Inverting strong endability -/

private theorem Value.StrongEndable.ifThenElse_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {s : SymbolId} {τ₀ τ₁ : Value}
    (h : (Value.ifThenElse s τ₀ τ₁).StrongEndable D Δ Γ) :
    τ₀.StrongEndable D Δ Γ ∧ τ₁.StrongEndable D Δ Γ := by
  cases h with
  | ifThenElse he h₀ h₁ => cases he; exact ⟨h₀, h₁⟩
  | _ => cases ‹_ = _›

private theorem Value.StrongEndable.box_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {τ : Value} (h : (Value.box τ).StrongEndable D Δ Γ) :
    τ.StrongEndable D Δ Γ := by
  cases h with
  | box he h => cases he; exact h
  | _ => cases ‹_ = _›

private theorem Value.StrongEndable.tuple_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {τs : List Value} (h : (Value.tuple τs).StrongEndable D Δ Γ) :
    ∀ i (hi : i < τs.length), τs[i].StrongEndable D Δ Γ := by
  cases h with
  | tuple he h => cases he; exact h
  | _ => cases ‹_ = _›

private theorem Value.StrongEndable.cons_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {T : String} {n : Nat} {τs υs : List Value}
    (h : (Value.cons T n τs υs).StrongEndable D Δ Γ) :
    ∀ k (hk : k < υs.length), υs[k].StrongEndable D Δ Γ := by
  cases h with
  | cons he h => cases he; exact h
  | _ => cases ‹_ = _›

private theorem Value.StrongEndable.mutLoan_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {α : Option Lifetime} {τ : Value}
    (h : (Value.mutLoan α τ).StrongEndable D Δ Γ) : τ.StrongEndable D Δ Γ := by
  cases h with
  | mutLoan he h =>
      injection he with hα hτ
      rw [LftVar.monadLift_inj] at hα
      subst hα hτ
      exact h
  | _ => cases ‹_ = _›

private theorem Value.StrongEndable.shrLoan_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {α : Option Lifetime} {τ : Value}
    (h : (Value.shrLoan α τ).StrongEndable D Δ Γ) : τ.StrongEndable D Δ Γ := by
  cases h with
  | shrLoan he h =>
      injection he with hα hτ
      rw [LftVar.monadLift_inj] at hα
      subst hα hτ
      exact h
  | _ => cases ‹_ = _›

private theorem Value.StrongEndable.mutBorrow_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {α : Option Lifetime} {τ_p τ_c : Value}
    (h : (Value.mutBorrow α τ_p τ_c).StrongEndable D Δ Γ) :
    ((Value.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ ∧
        Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c)) ∨
      (¬ (Value.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ ∧
        τ_p.StrongEndable D Δ Γ ∧ τ_c.StrongEndable D Δ Γ) := by
  cases h with
  | mutBorrowDead he hd hf =>
      injection he with hα hp hc
      rw [LftVar.monadLift_inj] at hα
      subst hα hp hc
      exact .inl ⟨hd, hf⟩
  | mutBorrowLive he hcl hp hc =>
      injection he with hα hp' hc'
      rw [LftVar.monadLift_inj] at hα
      subst hα hp' hc'
      exact .inr ⟨hcl, hp, hc⟩
  | _ => cases ‹_ = _›

private theorem Value.StrongEndable.shrBorrow_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {α : Option Lifetime} {τ : Value}
    (h : (Value.shrBorrow α τ).StrongEndable D Δ Γ) :
    ((Value.shrBorrow α τ).HasDeadBorrow D Γ ∧
        Forgettable D Δ Γ ∅ false (.shrBorrow α τ)) ∨
      (¬ (Value.shrBorrow α τ).HasDeadBorrow D Γ ∧ τ.StrongEndable D Δ Γ) := by
  cases h with
  | shrBorrowDead he hd hf =>
      injection he with hα hτ
      rw [LftVar.monadLift_inj] at hα
      subst hα hτ
      exact .inl ⟨hd, hf⟩
  | shrBorrowLive he hcl h =>
      injection he with hα hτ
      rw [LftVar.monadLift_inj] at hα
      subst hα hτ
      exact .inr ⟨hcl, h⟩
  | _ => cases ‹_ = _›

private theorem Value.StrongEndable.adt_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {T : String} {αs : List (Option Lifetime)} {τs : List Value}
    (h : (Value.adt T (αs.map LftVar.ofOpt) τs).StrongEndable D Δ Γ) :
    ((Value.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ ∧
        Forgettable D Δ Γ ∅ false (.adt T (αs.map LftVar.ofOpt) τs)) ∨
      (¬ (Value.adt T (αs.map LftVar.ofOpt) τs).HasDeadBorrow D Γ ∧
        ∀ j (hj : j < τs.length), τs[j].StrongEndable D Δ Γ) := by
  cases h with
  | adtDead he hd hf =>
      injection he with hT hα hτ
      rw [LftVar.map_ofOpt_inj] at hα
      subst hT hα hτ
      exact .inl ⟨hd, hf⟩
  | adt he hcl h =>
      injection he with hT hα hτ
      rw [LftVar.map_ofOpt_inj] at hα
      subst hT hα hτ
      exact .inr ⟨hcl, h⟩
  | _ => cases ‹_ = _›

private theorem Value.StrongEndable.resBorrow_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {α β : Option Lifetime} {τ_p τ_f : Value}
    (h : (Value.resBorrow α τ_p β τ_f).StrongEndable D Δ Γ) :
    (LftDead Γ α ∧ (Value.mutBorrow β τ_f τ_p).StrongEndable D Δ Γ) ∨
      (¬ LftDead Γ α ∧ (Value.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ ∧
        Forgettable D Δ Γ ∅ false (.resBorrow α τ_p β τ_f)) ∨
      (¬ LftDead Γ α ∧ ¬ (Value.resBorrow α τ_p β τ_f).HasDeadBorrow D Γ ∧
        τ_p.StrongEndable D Δ Γ ∧ τ_f.StrongEndable D Δ Γ) := by
  cases h with
  | resBorrowActivate he _ hd h =>
      injection he with hα hp hβ hf
      rw [LftVar.monadLift_inj] at hα hβ
      subst hα hp hβ hf
      exact .inl ⟨hd, h⟩
  | resBorrowDead he _ hl hd hf =>
      injection he with hα hp hβ hf'
      rw [LftVar.monadLift_inj] at hα hβ
      subst hα hp hβ hf'
      exact .inr (.inl ⟨hl, hd, hf⟩)
  | resBorrowLive he _ hl hcl hp hf =>
      injection he with hα hp' hβ hf'
      rw [LftVar.monadLift_inj] at hα hβ
      subst hα hp' hβ hf'
      exact .inr (.inr ⟨hl, hcl, hp, hf⟩)
  | _ => cases ‹_ = _›

private theorem Value.StrongEndable.resLoan_inv {D : DeclCtx} {Δ : TyVarCtx}
    {Γ : LftCtx} {α β : Option Lifetime} {τ_p τ_c τ_f : Value}
    (h : (Value.resLoan α τ_p τ_c β τ_f).StrongEndable D Δ Γ) :
    (LftDead Γ α ∧ Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c) ∧
        (Value.mutLoan β τ_f).StrongEndable D Δ Γ) ∨
      (LftLe Γ α β ∧ ¬ LftDead Γ α ∧ ¬ τ_p.HasDeadBorrow D Γ ∧ τ_p.StrongEndable D Δ Γ ∧
        τ_c.StrongEndable D Δ Γ ∧ τ_f.StrongEndable D Δ Γ) := by
  cases h with
  | resLoanActivate he _ hd hfg h =>
      injection he with hα hp hc hβ hf
      rw [LftVar.monadLift_inj] at hα hβ
      subst hα hp hc hβ hf
      exact .inl ⟨hd, hfg, h⟩
  | resLoanLive he hle hl hcl hp hc hf =>
      injection he with hα hp' hc' hβ hf'
      rw [LftVar.monadLift_inj] at hα hβ
      subst hα hp' hc' hβ hf'
      exact .inr ⟨hle, hl, hcl, hp, hc, hf⟩
  | _ => cases ‹_ = _›

/-- A mutable borrow using a dead lifetime. -/
private theorem Value.HasDeadBorrow.mutBorrow_inv {D : DeclCtx} {Γ : LftCtx} {α : Option Lifetime}
    {τ_p τ_c : Value} (h : (Value.mutBorrow α τ_p τ_c).HasDeadBorrow D Γ) :
    LftDead Γ α ∨ τ_p.HasDeadBorrow D Γ ∨ τ_c.HasDeadBorrow D Γ := by
  cases h with
  | mutBorrowDead he hd =>
      injection he with hα
      rw [LftVar.monadLift_inj] at hα
      subst hα
      exact .inl hd
  | mutBorrowPromised he h => injection he with _ hp; subst hp; exact .inr (.inl h)
  | mutBorrowCurrent he h => injection he with _ _ hc; subst hc; exact .inr (.inr h)
  | _ => cases ‹_ = _›

/-! #### Strong ending of well-formed types -/

/-- Strong ending keeps a well-formed type in its compatibility class. -/
private theorem Value.StrongEndLifetimes.compat_of_wf {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value}
    (h : τ.StrongEndLifetimes D Δ Γ τ') (hw : τ.WellFormed D Δ) : Compat D τ τ' := by
  induction h with
  | symbolic he he' => subst_vars; exact .refl rfl
  | ifThenElse he he' h₀ h₁ ih₀ ih₁ =>
      subst he; subst he'
      rename_i τ₀ τ₁ τ'₀ τ'₁ s
      have hr := Value.WellFormed.ifThenElse_iff.mp hw
      have hc₀ := ih₀ hr.2.1
      have hc₁ := ih₁ hr.2.2
      have htarget := Compat.ifThenElse (s := s) rfl (Compat.refl rfl)
        (hc₁.symm.trans (hr.1.symm.trans hc₀))
      exact .ifThenElse rfl (hc₀.trans htarget.symm)
        ((hr.1.symm.trans hc₀).trans htarget.symm)
  | resLoanLive he he' _ _ _ _ ihp ihc ihf =>
      subst he; subst he'
      have hr := Value.WellFormed.resLoan_iff.mp hw
      have hp := ihp hr.2.2.1
      have hc := ihc hr.2.2.2.1
      have hf := ihf hr.2.2.2.2.1
      exact .resLoan rfl hr.1 (hr.1.symm.trans hr.2.1)
        (hc.trans (.symm (.resLoan rfl
          (hp.symm.trans (hr.1.trans hc))
          (hc.symm.trans ((hr.1.symm.trans hr.2.1).trans hf)) (.refl rfl))))
  | resBorrowLive he he' _ _ _ _ ihp ihf =>
      subst he; subst he'
      have hr := Value.WellFormed.resBorrow_iff.mp hw
      exact .resBorrow rfl ((Compat.mutBorrow rfl rfl (ihf hr.2.2.1) (ihp hr.2.1)).trans
        (.symm (.resBorrow rfl (.refl rfl))))
  | resLoanActivate he hd hinner ih =>
      subst he
      have hr := Value.WellFormed.resLoan_iff.mp hw
      have hc := ih (Value.WellFormed.mutLoan_iff.mpr ⟨hr.2.2.2.2.1, hr.2.2.2.2.2.2⟩)
      exact .resLoan rfl hr.1 (hr.1.symm.trans hr.2.1)
        ((hr.1.symm.trans hr.2.1).trans (Compat.mutLoan_left hc))
  | resBorrowActivate he _ _ ih =>
      subst he
      have hr := Value.WellFormed.resBorrow_iff.mp hw
      exact .resBorrow rfl (ih (Value.WellFormed.mutBorrow_iff.mpr
        ⟨hr.1.symm, hr.2.2.1, hr.2.1, hr.2.2.2.2⟩))
  | lit he he' => subst he; subst he'; exact .refl rfl
  | var he he' => subst he; subst he'; exact .refl rfl
  | @tuple _ _ _ τs τs' he he' hlen _ ih =>
      subst he; subst he'
      exact .tuple rfl rfl hlen (fun i hi =>
        ih i hi (Value.WellFormed.tuple_iff.mp hw τs[i] (List.getElem_mem hi)))
  | box he he' _ ih =>
      subst he; subst he'
      exact .box rfl rfl (ih (Value.WellFormed.box_iff.mp hw))
  | @adt _ _ _ T αs τs τs' he he' _ hlen _ ih =>
      subst he; subst he'
      exact .adt rfl rfl rfl hlen (fun j hj =>
        ih j hj ((Value.WellFormed.adt_iff.mp hw).2.1 τs[j] (List.getElem_mem hj)))
  | adtDead he he' _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | resBorrowDead he he' _ _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | @cons _ _ _ T n τs τs' υs υs' he he' hlenτ hτ hlenυ _ ihυ =>
      subst he; subst he'
      have hfields := (Value.WellFormed.cons_iff.mp hw).2.2
      exact (consEnd_wellFormedL_compat hD hlenτ hτ hlenυ
        (fun k hk => ⟨Compat.wellFormedL_iff hD (ihυ k hk (hfields _ (List.getElem_mem hk))),
          fun _ => ihυ k hk (hfields _ (List.getElem_mem hk))⟩) (hw.closed _)).2 hw.toL
  | mutBorrowDead he he' _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | shrBorrowDead he he' _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | mutBorrowLive he he' _ _ _ ihp ihc =>
      subst he; subst he'
      have hr := Value.WellFormed.mutBorrow_iff.mp hw
      exact .mutBorrow rfl rfl (ihp hr.2.1) (ihc hr.2.2.1)
  | shrBorrowLive he he' _ _ ih =>
      subst he; subst he'
      exact .shrBorrow rfl rfl (ih (Value.WellFormed.shrBorrow_iff.mp hw).1)
  | mutLoanDead he he' _ _ ih =>
      subst he; subst he'
      exact .mutLoan rfl (ih (Value.WellFormed.mutLoan_iff.mp hw).1)
  | shrLoanDead he he' _ _ ih =>
      subst he; subst he'
      exact .shrLoan rfl (ih (Value.WellFormed.shrLoan_iff.mp hw).1)
  | mutLoanLive he he' _ _ ih =>
      subst he; subst he'
      exact .mutLoan rfl ((ih (Value.WellFormed.mutLoan_iff.mp hw).1).trans
        (Compat.mutLoan rfl (.refl rfl)).symm)
  | shrLoanLive he he' _ _ ih =>
      subst he; subst he'
      exact .shrLoan rfl ((ih (Value.WellFormed.shrLoan_iff.mp hw).1).trans
        (Compat.shrLoan rfl (.refl rfl)).symm)
  | bot he he' hc =>
      subst he; subst he'
      exact (Compat.bot rfl (Compat.symm (Compat.bot rfl hc))).symm
  | fnPtrDead he he' _ hc =>
      subst he; subst he'
      exact (Compat.bot rfl hc).symm
  | @fnPtrLive Γ Γ' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs he he' _ hfr hΓ' hlen hlen' _
      hτs' _ hτ'₀ hC hC' ihs ih =>
      subst he he' hΓ' hτ'₀ hC'
      obtain ⟨-, hwS, hwS₀⟩ := hw.fnPtr_at hD hfr.1
      have hcs : ∀ k (hk : k < τs.length),
          Compat D (τs[k].openBody (βs.map some)) (τs''[k]'(hlen ▸ hk)) :=
        fun k hk => ihs k hk (hwS _ (List.getElem_mem hk))
      have hc₀ := ih hwS₀
      refine .fnPtr (γs := βs) (γs' := βs) rfl rfl hfr.1 hfr.1 hlen' hC ?_ (fun k hk => ?_) ?_
      · rw [LftOptConstraint.openBody_closeBody]
        exact LftVarConstraint.closed_map_toVar _
      · rw [hτs' k hk, Value.openBody_closeBody βs
          ((Compat.closed_iff hD (hcs k hk)).mp (hwS _ (List.getElem_mem hk)).closed)]
        exact hcs k hk
      · rw [Value.openBody_closeBody βs ((Compat.closed_iff hD hc₀).mp hwS₀.closed)]
        exact hc₀

/-- Strong lifetime ending preserves well-formedness, closedness included. -/
private theorem Value.StrongEndLifetimes.wf_fwd {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value} (h : τ.StrongEndLifetimes D Δ Γ τ')
    (hw : τ.WellFormed D Δ) : τ'.WellFormed D Δ :=
  (h.compat_of_wf hD hw).wf_fwd hD hw

/-- A type all of whose lifetimes are live has no dead borrow: every case of
    `has_dead_borrow` exhibits a dead lifetime, or a component that is not all live. -/
private theorem Value.AllLiveLifetimes.not_hasDeadBorrow {D : DeclCtx} {Γ : LftCtx}
    {τ : Value} (hall : τ.AllLiveLifetimes Γ) : ¬ τ.HasDeadBorrow D Γ := by
  intro h
  induction h with
  | tuple he hi _ ih =>
      subst he
      exact ih (Value.AllLiveLifetimes_tuple.mp hall _ (List.getElem_mem hi))
  | adtLifetime he hi hd =>
      subst he
      cases hall with
      | adt he' hα _ =>
          simp only [Value.adt.injEq] at he'
          obtain ⟨-, hαs, -⟩ := he'
          rw [LftVar.map_ofOpt_inj] at hαs
          subst hαs
          exact (hα _ hi).not_dead hd
      | _ => cases ‹_ = _›
  | adtArg he hj _ ih =>
      subst he
      exact ih ((Value.AllLiveLifetimes_adt.mp hall).2 _ (List.getElem_mem hj))
  | adtCall he _ hj _ hnl =>
      subst he
      exact hnl ((Value.AllLiveLifetimes_adt.mp hall).2 _ (List.getElem_mem hj))
  | cons he hk _ ih =>
      subst he
      exact ih (Value.AllLiveLifetimes_cons.mp hall _ (List.getElem_mem hk))
  | box he _ ih =>
      subst he
      exact ih (Value.AllLiveLifetimes_box.mp hall)
  | mutBorrowDead he hd =>
      subst he
      cases hall with
      | mutBorrow he' hl _ _ =>
          injection he' with hα
          rw [LftVar.monadLift_inj] at hα
          subst hα
          exact hl.not_dead hd
      | _ => cases ‹_ = _›
  | mutBorrowPromised he _ ih =>
      subst he
      exact ih (Value.AllLiveLifetimes_mutBorrow.mp hall).2.1
  | mutBorrowCurrent he _ ih =>
      subst he
      exact ih (Value.AllLiveLifetimes_mutBorrow.mp hall).2.2
  | shrBorrowDead he hd =>
      subst he
      cases hall with
      | shrBorrow he' hl _ =>
          injection he' with hα
          rw [LftVar.monadLift_inj] at hα
          subst hα
          exact hl.not_dead hd
      | _ => cases ‹_ = _›
  | shrBorrow he _ ih =>
      subst he
      exact ih (Value.AllLiveLifetimes_shrBorrow.mp hall).2
  | mutLoan he _ ih =>
      subst he
      exact ih (Value.AllLiveLifetimes_mutLoan.mp hall).2
  | shrLoan he _ ih =>
      subst he
      exact ih (Value.AllLiveLifetimes_shrLoan.mp hall).2
  | fnPtr he hnl =>
      subst he
      exact hnl hall
  | resBorrowDead he hd =>
      subst he
      cases hall with
      | resBorrow he' _ hl _ _ =>
          injection he' with _ _ hβ
          rw [LftVar.monadLift_inj] at hβ
          subst hβ
          exact hl.not_dead hd
      | _ => cases ‹_ = _›
  | resBorrowPromised he _ ih =>
      subst he
      exact ih (Value.AllLiveLifetimes_resBorrow.mp hall).2.2.1
  | resBorrowFuture he _ ih =>
      subst he
      exact ih (Value.AllLiveLifetimes_resBorrow.mp hall).2.2.2
  | resLoanDead he hd _ _ =>
      subst he
      cases hall with
      | resLoan he' hl _ _ _ _ =>
          injection he' with hα
          rw [LftVar.monadLift_inj] at hα
          subst hα
          exact hl.not_dead hd
      | _ => cases ‹_ = _›
  | resLoanPromised he _ _ ih =>
      subst he
      exact ih (Value.AllLiveLifetimes_resLoan.mp hall).2.2.1
  | resLoanCurrent he _ _ ih =>
      subst he
      exact ih (Value.AllLiveLifetimes_resLoan.mp hall).2.2.2.1
  | resLoanFuture he _ _ ih =>
      subst he
      exact ih (Value.AllLiveLifetimes_resLoan.mp hall).2.2.2.2
  | ifThenElseLeft he _ ih =>
      subst he
      exact ih (Value.AllLiveLifetimes_ifThenElse.mp hall).1
  | ifThenElseRight he _ ih =>
      subst he
      exact ih (Value.AllLiveLifetimes_ifThenElse.mp hall).2

/-- A function pointer without dead borrow is all live. -/
private theorem Value.HasDeadBorrow.fnPtr_allLive {D : DeclCtx} {Γ : LftCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (h : ¬ (Value.fnPtr n C τs τ).HasDeadBorrow D Γ) :
    (Value.fnPtr n C τs τ).AllLiveLifetimes Γ :=
  Classical.byContradiction fun hnl => h (.fnPtr rfl hnl)

/-- Strong lifetime ending of a type all of whose lifetimes are live is a (regular)
    lifetime ending: the rules that differ need a dead lifetime or a dead borrow. -/
private theorem Value.StrongEndLifetimes.toEnd {D : DeclCtx}
    {Δ : TyVarCtx} {Γ : LftCtx} {τ τ' : Value} (h : τ.StrongEndLifetimes D Δ Γ τ')
    (hall : τ.AllLiveLifetimes Γ) : τ.EndLifetimes D Γ τ' := by
  induction h with
  | symbolic he he' => exact .symbolic he he'
  | ifThenElse he he' _ _ ih₀ ih₁ =>
      subst he
      have hr := Value.AllLiveLifetimes_ifThenElse.mp hall
      exact .ifThenElse rfl he' (ih₀ hr.1) (ih₁ hr.2)
  | resLoanLive he he' _ _ _ _ ihp ihc ihf =>
      subst he he'
      cases hall with
      | resLoan he₀ hα hβ hp hc hf =>
          injection he₀ with hα₀ hp₀ hc₀ hβ₀ hf₀
          rw [LftVar.monadLift_inj] at hα₀ hβ₀
          subst hα₀ hp₀ hc₀ hβ₀ hf₀
          exact .resLoan rfl rfl (by unfold LftCtx.endLft; rw [if_neg hα.not_dead])
            (by unfold LftCtx.endLft; rw [if_neg hβ.not_dead]) (ihp hp) (ihc hc) (ihf hf)
      | _ => cases ‹_ = _›
  | resBorrowLive he he' _ _ _ _ ihp ihf =>
      subst he he'
      cases hall with
      | resBorrow he₀ hα hβ hp hf =>
          injection he₀ with hα₀ hp₀ hβ₀ hf₀
          rw [LftVar.monadLift_inj] at hα₀ hβ₀
          subst hα₀ hp₀ hβ₀ hf₀
          exact .resBorrow rfl rfl (by unfold LftCtx.endLft; rw [if_neg hα.not_dead])
            (by unfold LftCtx.endLft; rw [if_neg hβ.not_dead]) (ihp hp) (ihf hf)
      | _ => cases ‹_ = _›
  | resLoanActivate he hd _ _ =>
      subst he
      cases hall with
      | resLoan he' hl _ _ _ _ =>
          injection he' with hα
          rw [LftVar.monadLift_inj] at hα
          subst hα
          exact absurd hd hl.not_dead
      | _ => cases ‹_ = _›
  | resBorrowActivate he hd _ _ =>
      subst he
      cases hall with
      | resBorrow he' hl _ _ _ =>
          injection he' with hα
          rw [LftVar.monadLift_inj] at hα
          subst hα
          exact absurd hd hl.not_dead
      | _ => cases ‹_ = _›
  | resBorrowDead he _ _ hdb _ =>
      subst he
      exact absurd hdb hall.not_hasDeadBorrow
  | mutLoanDead he _ hd _ _ =>
      subst he
      cases hall with
      | mutLoan he' hl _ =>
          injection he' with hα
          rw [LftVar.monadLift_inj] at hα
          subst hα
          exact absurd hd hl.not_dead
      | _ => cases ‹_ = _›
  | mutLoanLive he he' hl _ ih =>
      subst he he'
      exact .mutLoanLive rfl rfl hl (ih (Value.AllLiveLifetimes_mutLoan.mp hall).2)
  | shrLoanDead he _ hd _ _ =>
      subst he
      cases hall with
      | shrLoan he' hl _ =>
          injection he' with hα
          rw [LftVar.monadLift_inj] at hα
          subst hα
          exact absurd hd hl.not_dead
      | _ => cases ‹_ = _›
  | shrLoanLive he he' hl _ ih =>
      subst he he'
      exact .shrLoanLive rfl rfl hl (ih (Value.AllLiveLifetimes_shrLoan.mp hall).2)
  | bot he he' hc => exact .bot he he' hc
  | lit he he' => exact .lit he he'
  | var he he' => exact .var he he'
  | adtDead he _ hdb _ =>
      subst he
      exact absurd hdb hall.not_hasDeadBorrow
  | mutBorrowDead he _ hdb _ =>
      subst he
      exact absurd hdb hall.not_hasDeadBorrow
  | shrBorrowDead he _ hdb _ =>
      subst he
      exact absurd hdb hall.not_hasDeadBorrow
  | fnPtrDead he _ hdb _ =>
      subst he
      exact absurd hdb hall.not_hasDeadBorrow
  | @tuple _ _ _ τs τs' he he' hlen _ ih =>
      subst he he'
      exact .tuple rfl rfl hlen (fun i hi =>
        ih i hi (Value.AllLiveLifetimes_tuple.mp hall _ (List.getElem_mem _)))
  | box he he' _ ih =>
      subst he he'
      exact .box rfl rfl (ih (Value.AllLiveLifetimes_box.mp hall))
  | @adt _ _ _ T αs τs τs' he he' hnd hlen _ ih =>
      subst he he'
      refine .adt rfl rfl rfl (fun i hi => ?_) hlen (fun j hj => ih j hj
        ((Value.AllLiveLifetimes_adt.mp hall).2 _ (List.getElem_mem _)))
      unfold LftCtx.endLft
      rw [if_neg (fun hdead => hnd (.adtLifetime rfl hi hdead))]
  | @cons _ _ _ T n τs τs' υs υs' he he' hlenτ hc hlenυ _ ihυ =>
      subst he he'
      exact .cons rfl rfl hlenτ hc hlenυ (fun k hk => ihυ k hk
        (Value.AllLiveLifetimes_cons.mp hall _ (List.getElem_mem _)))
  | mutBorrowLive he he' hnd _ _ ihp ihc =>
      subst he he'
      have hr := Value.AllLiveLifetimes_mutBorrow.mp hall
      exact .mutBorrowLive rfl rfl
        (LftLiveNonempty.of_not_dead fun hd => hnd (.mutBorrowDead rfl hd))
        (ihp hr.2.1) (ihc hr.2.2)
  | shrBorrowLive he he' hnd _ ih =>
      subst he he'
      exact .shrBorrowLive rfl rfl
        (LftLiveNonempty.of_not_dead fun hd => hnd (.shrBorrowDead rfl hd))
        (ih (Value.AllLiveLifetimes_shrBorrow.mp hall).2)
  | @fnPtrLive Γ Γ' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs he he' hnd hfr hΓ' hlen hlen'
      hends hτs' hend hτ'₀ hC hC' ihs ih =>
      subst he he' hΓ'
      obtain ⟨-, hτs, hτ⟩ := hall.fnPtr_forall hfr
      exact .fnPtr rfl rfl hfr rfl hlen hlen'
        (fun k hk => ihs k hk (hτs _ (List.getElem_mem hk)))
        hτs' (ih hτ) hτ'₀ hC hC'

/-- A forgettable type ends below any bottom compatible with it. -/
private theorem Value.endLifetimes_below_bot {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Ξ : LftCtx} {τ τ_e τ_b : Value}
    (hforget : Forgettable D Δ Ξ ∅ false τ) (hw : τ.WellFormed D Δ)
    (hend : τ.EndLifetimes D Ξ τ_e) (hcompat : Compat D τ_b τ) :
    Subtype D Δ Ξ ∅ τ_e (.bot τ_b) :=
  SubtypeM.bot rfl rfl
    (hforget.endLifetimesCtxRec hD (EndCtx.refl Ξ) hw.toL hend hw.closed)
    (hcompat.trans ((hend.wellFormedL_compat hD (Δ := Δ)).2 hw.toL)) nofun

/-- Subtyping in both directions gives variance-indexed subtyping at every variance. -/
private theorem SubtypeMV.of_both {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {m : SubtypeMode}
    {p : Variance} {τ τ' : Value} (h₁ : SubtypeM D Δ Γ ∅ m τ τ')
    (h₂ : SubtypeM D Δ Γ ∅ m τ' τ) : SubtypeMV D Δ Γ m p τ τ' := by
  cases p with
  | covariant => exact .covariant h₁
  | contravariant => exact .contravariant h₂
  | invariant => exact .invariant h₁ h₂

private theorem EndingSubtype.mono {D : DeclCtx} {Δ : TyVarCtx} {polarity : EndPol}
    {Γ Γ' : LftCtx} {τ σ : Value} (hle : Ctx.Le Γ Γ')
    (h : EndingSubtype D Δ polarity Γ τ σ) : EndingSubtype D Δ polarity Γ' τ σ := by
  cases polarity with
  | positive => exact Subtype.mono hle h
  | negative => exact Subtype.mono hle h

private theorem NegClean.of_clean {Γ : LftCtx} {polarity : EndPol} {τ : Value}
    (h : ¬ τ.HasDeadBorrow D Γ) : NegClean D Γ polarity τ := fun _ => h

private theorem Value.endLifetimes_strongEnd {D : DeclCtx}
    (hD : D.WellFormed) {Δ : TyVarCtx} (N : Nat) :
    ∀ {Ξ : LftCtx} {τ τ_e τ_s : Value},
    τ.EndLifetimes D Ξ τ_e → τ.StrongEndLifetimes D Δ Ξ τ_s → ∀ (polarity : EndPol),
    EndGood D Δ N τ → τ.StrongEndable D Δ Ξ → NegClean D Ξ polarity τ →
    EndingSubtype D Δ polarity Ξ τ_e τ_s := by
  induction N using Nat.strong_induction_on with
  | _ N IHN =>
  intro Ξ τ τ_e τ_s hend hstrong polarity hvalueWf hendable hneg
  induction hstrong generalizing τ_e polarity with
  | symbolic he he' =>
      subst he; subst he'
      rw [hend.symbolic_inv]
      cases polarity with
      | positive => exact .refl rfl
      | negative => exact .refl rfl
  | ifThenElse he he' hs₀ hs₁ ih₀ ih₁ =>
      subst he; subst he'
      obtain ⟨e₀, e₁, ho, he₀, he₁⟩ := hend.ifThenElse_inv
      rw [ho]
      have hw := EndGood.ifThenElse hvalueWf
      replace hendable := hendable.ifThenElse_inv
      have hn₀ := hneg.mono fun h => .ifThenElseLeft rfl h
      have hn₁ := hneg.mono fun h => .ifThenElseRight rfl h
      cases polarity with
      | positive =>
          exact .ifThenElse rfl rfl
            (ih₀ he₀ .positive hw.2.1 hendable.1 hn₀) (ih₁ he₁ .positive hw.2.2 hendable.2 hn₁)
      | negative =>
          exact .ifThenElse rfl rfl
            (ih₀ he₀ .negative hw.2.1 hendable.1 hn₀) (ih₁ he₁ .negative hw.2.2 hendable.2 hn₁)
  | @resLoanLive Γ τ τ' τ_p τ'_p τ_c τ'_c τ_f τ'_f α β hτ hτs hlive hstrongp hstrongc hstrongf
      ihp ihc ihf =>
      subst hτ; subst hτs
      obtain ⟨ep, ec, ef, ho, hp, hc, hf⟩ := hend.resLoan_inv
      have hw := EndGood.resLoan hvalueWf
      obtain ⟨hle, hnd, hcleanp, hsp, hsc, hsf⟩ : LftLe Γ α β ∧ ¬ LftDead Γ α ∧
          ¬ τ_p.HasDeadBorrow D Γ ∧ τ_p.StrongEndable D Δ Γ ∧ τ_c.StrongEndable D Δ Γ ∧
          τ_f.StrongEndable D Δ Γ := by
        rcases hendable.resLoan_inv with ⟨hd, -⟩ | h
        · exact absurd hd hlive.not_dead
        · exact h
      have hβ : ¬ LftDead Γ β := fun hd => hnd (hd.leDead hle)
      have hnc := hneg.mono fun h => .resLoanCurrent rfl hnd h
      have hnf := hneg.mono fun h => .resLoanFuture rfl hnd h
      rw [ho, LftCtx.endLft, if_neg hnd, LftCtx.endLft, if_neg hβ]
      cases polarity with
      | positive =>
          exact .resLoan rfl rfl (.refl rfl) (.refl rfl)
            (ihp hp .negative hw.2.2.1 hsp (.of_clean hcleanp))
            (Subtype.of_empty_alpha (ihc hc .positive hw.2.2.2.1 hsc hnc))
            (ihf hf .positive hw.2.2.2.2 hsf hnf)
      | negative =>
          exact .resLoan rfl rfl (.refl rfl) (.refl rfl)
            (ihp hp .positive hw.2.2.1 hsp (.of_clean hcleanp))
            (Subtype.of_empty_alpha (ihc hc .negative hw.2.2.2.1 hsc hnc))
            (ihf hf .negative hw.2.2.2.2 hsf hnf)
  | @resBorrowLive Γ τ τ' τ_p τ'_p τ_f τ'_f α β hτ hτs hlive hclean hstrongp hstrongf ihp ihf =>
      subst hτ; subst hτs
      obtain ⟨ep, ef, ho, hp, hf⟩ := hend.resBorrow_inv
      have hw := EndGood.resBorrow hvalueWf
      obtain ⟨hsp, hsf⟩ : τ_p.StrongEndable D Δ Γ ∧ τ_f.StrongEndable D Δ Γ := by
        rcases hendable.resBorrow_inv with ⟨hd, -⟩ | ⟨-, hd, -⟩ | ⟨-, -, h⟩
        · exact absurd hd hlive.not_dead
        · exact absurd hd hclean
        · exact h
      have hnd : ¬ LftDead Γ α := hlive.not_dead
      have hβ : ¬ LftDead Γ β := fun hd => hclean (.resBorrowDead rfl hd)
      have hnp : ¬ τ_p.HasDeadBorrow D Γ := fun h => hclean (.resBorrowPromised rfl h)
      have hnf : ¬ τ_f.HasDeadBorrow D Γ := fun h => hclean (.resBorrowFuture rfl h)
      rw [ho, LftCtx.endLft, if_neg hnd, LftCtx.endLft, if_neg hβ]
      cases polarity with
      | positive =>
          exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
            (Subtype.of_empty_alpha (ihp hp .positive hw.2.1 hsp (.of_clean hnp)))
            (ihf hf .negative hw.2.2 hsf (.of_clean hnf))
      | negative =>
          exact .resBorrow rfl rfl (.refl rfl) (.refl rfl)
            (Subtype.of_empty_alpha (ihp hp .negative hw.2.1 hsp (.of_clean hnp)))
            (ihf hf .positive hw.2.2 hsf (.of_clean hnf))
  | @resLoanActivate Γ τ τ' τ_p τ_c τ_f α β hτ hd hs ih =>
      subst hτ
      obtain ⟨ep, ec, ef, ho, hp, hc, hf⟩ := hend.resLoan_inv
      have hα : LftCtx.endLft Γ α = none := by simp [LftCtx.endLft, hd]
      rw [ho, hα]
      have hw := EndGood.resLoan hvalueWf
      obtain ⟨hfg, hmlEndable⟩ : Forgettable D Δ Γ ∅ false (.mutBorrow α τ_p τ_c) ∧
          (Value.mutLoan β τ_f).StrongEndable D Δ Γ := by
        rcases hendable.resLoan_inv with ⟨-, hfg, h⟩ | ⟨-, hnd, -⟩
        · exact ⟨hfg, h⟩
        · exact absurd hd hnd
      have heml := Value.EndLifetimes.mutLoan_normalize (α := β) hf
      have hwml : EndGood D Δ N (Value.mutLoan β τ_f) := EndGood.resLoan_activate hvalueWf
      have hn : NegClean D _ polarity (Value.mutLoan β τ_f) := hneg.mono fun h => by
        cases h with
        | mutLoan he h => injection he with _ he; subst he; exact .resLoanDead rfl hd h
        | _ => cases ‹_ = _›
      have hcf₀ : Compat D τ_c τ_f := hw.1.symm.trans hw.2.1
      have hpc := Compat.endLifetimesRec hD hw.1 hw.2.2.1.1.toL hp hc hw.2.2.1.1.closed
      have hcf := Compat.endLifetimesRec hD hcf₀ hw.2.2.2.1.1.toL hc hf hw.2.2.2.1.1.closed
      cases polarity with
      | positive =>
          have hemb := Value.EndLifetimes.mutBorrow_normalize (α := α) hp hc
          rw [hα] at hemb
          have hwmb : (Value.mutBorrow α τ_p τ_c).WellFormed D Δ :=
            Value.WellFormed.mutBorrow_iff.mpr ⟨hw.1, hw.2.2.1.1, hw.2.2.2.1.1,
              (Value.WellFormed.resLoan_iff.mp hvalueWf.1).2.2.2.2.2.1⟩
          have hfg' := hfg.endLifetimesCtxRec hD (EndCtx.refl Γ) hwmb.toL hemb hwmb.closed
          exact .transRule (.resLoanActivate rfl rfl (by decide) .empty hcf hfg')
            (ih heml .positive hwml hmlEndable hn)
      | negative =>
          exact .transRule (ih heml .negative hwml hmlEndable hn)
            (.resLoanDeadRight rfl rfl (by decide) .empty hpc hcf)
  | @resBorrowActivate Γ τ τ' τ_p τ_f α β hτ hd hs ih =>
      subst hτ
      obtain ⟨ep, ef, ho, hp, hf⟩ := hend.resBorrow_inv
      have hα : LftCtx.endLft Γ α = none := by simp [LftCtx.endLft, hd]
      rw [ho, hα]
      have hemb := Value.EndLifetimes.mutBorrow_normalize (α := β) hf hp
      have hwmb : EndGood D Δ N (Value.mutBorrow β τ_f τ_p) := EndGood.resBorrow_activate hvalueWf
      have hmbEndable : (Value.mutBorrow β τ_f τ_p).StrongEndable D Δ Γ := by
        rcases hendable.resBorrow_inv with ⟨-, h⟩ | ⟨hnd, -⟩ | ⟨hnd, -⟩
        · exact h
        · exact absurd hd hnd
        · exact absurd hd hnd
      have hn : NegClean D _ polarity (Value.mutBorrow β τ_f τ_p) := hneg.mono fun h => by
        rcases h.mutBorrow_inv with h | h | h
        · exact .resBorrowDead rfl h
        · exact .resBorrowFuture rfl h
        · exact .resBorrowPromised rfl h
      cases polarity with
      | positive =>
          exact .transRule (.resBorrowActivate rfl rfl (by decide) .empty)
            (ih hemb .positive hwmb hmbEndable hn)
      | negative =>
          exact .transRule (ih hemb .negative hwmb hmbEndable hn)
            (.resBorrowRight rfl rfl)
  | lit hτ hτs =>
      subst hτ
      subst hτs
      cases hend with
      | lit hsource hout =>
        injection hsource
        subst_vars
        cases polarity
        · exact SubtypeM.refl rfl
        · exact SubtypeM.refl rfl
      | _ => simp only [reduceCtorEq] at *
  | var hτ hτs =>
      subst hτ
      subst hτs
      cases hend with
      | var hsource hout =>
        injection hsource
        subst_vars
        cases polarity
        · exact SubtypeM.refl rfl
        · exact SubtypeM.refl rfl
      | _ => simp only [reduceCtorEq] at *
  | @tuple Γ τ τ' τs ss hτ hτs hlenStrong hstrongs ih =>
      subst hτ
      subst hτs
      have hn : ∀ i (hi : i < τs.length), NegClean D Γ polarity τs[i] :=
        fun i hi => hneg.mono fun h => .tuple rfl hi h
      replace hvalueWf := EndGood.tuple hvalueWf
      replace hendable := hendable.tuple_inv
      cases hend with
      | tuple hsource hout hlenEnd hends =>
        injection hsource
        subst_vars
        cases polarity
        · exact .tuple rfl rfl
            (hlenEnd.symm.trans hlenStrong)
            (fun i hi =>
              ih i (by grind) (hends i (by grind)) .positive
                (hvalueWf _ (List.getElem_mem (by omega)))
                (hendable i (by omega)) (hn i (by omega)))
        · exact .tuple rfl rfl
            (hlenStrong.symm.trans hlenEnd)
            (fun i hi =>
              ih i (by grind) (hends i (by grind)) .negative
                (hvalueWf _ (List.getElem_mem (by omega)))
                (hendable i (by omega)) (hn i (by omega)))
      | _ => simp only [reduceCtorEq] at *
  | box hτ hτs hstrong ih =>
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => .box rfl h
      replace hvalueWf := EndGood.box hvalueWf
      replace hendable := hendable.box_inv
      cases hend with
      | box hsource hout hended =>
        injection hsource
        subst_vars
        cases polarity
        · exact .box rfl rfl (ih hended .positive hvalueWf hendable hn)
        · exact .box rfl rfl (ih hended .negative hvalueWf hendable hn)
      | _ => simp only [reduceCtorEq] at *
  | mutBorrowDead hτ hτs hdead hcompat =>
      subst hτ
      subst hτs
      cases polarity with
      | positive =>
          rcases hendable.mutBorrow_inv with ⟨-, hfg⟩ | ⟨hcl, -⟩
          · exact Value.endLifetimes_below_bot hD hfg hvalueWf.1 hend hcompat
          · exact absurd hdead hcl
      | negative => exact (hneg rfl hdead).elim
  | @mutBorrowLive Γ τ τ' τ_p τ_c τ'_p τ'_c α hτ hτs hclean hstrongp hstrongc ihp ihc =>
      subst hτ
      subst hτs
      replace hvalueWf := EndGood.mutBorrow hvalueWf
      obtain ⟨hsp, hsc⟩ : τ_p.StrongEndable D Δ Γ ∧ τ_c.StrongEndable D Δ Γ := by
        rcases hendable.mutBorrow_inv with ⟨hd, -⟩ | ⟨-, h⟩
        · exact absurd hd hclean
        · exact h
      have hnα : ¬ LftDead Γ α := fun h => hclean (.mutBorrowDead rfl h)
      have hnp : ¬ τ_p.HasDeadBorrow D Γ := fun h => hclean (.mutBorrowPromised rfl h)
      have hnc : ¬ τ_c.HasDeadBorrow D Γ := fun h => hclean (.mutBorrowCurrent rfl h)
      obtain ⟨τ_ep, τ_ec, hout, hp, hc⟩ := Value.EndLifetimes.mutBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : LftCtx.endLft Γ α = α := by simp [LftCtx.endLft, hnα]
      rw [hα]
      cases polarity
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          (ihp hp .negative hvalueWf.2.1 hsp (.of_clean hnp))
          (Subtype.of_empty_alpha (ihc hc .positive hvalueWf.2.2 hsc (.of_clean hnc)))
      · exact .mutBorrow rfl rfl (LftLe.refl rfl)
          (ihp hp .positive hvalueWf.2.1 hsp (.of_clean hnp))
          (Subtype.of_empty_alpha (ihc hc .negative hvalueWf.2.2 hsc (.of_clean hnc)))
  | shrBorrowDead hτ hτs hdead hcompat =>
      subst hτ
      subst hτs
      cases polarity with
      | positive =>
          rcases hendable.shrBorrow_inv with ⟨-, hfg⟩ | ⟨hcl, -⟩
          · exact Value.endLifetimes_below_bot hD hfg hvalueWf.1 hend hcompat
          · exact absurd hdead hcl
      | negative => exact (hneg rfl hdead).elim
  | @shrBorrowLive Γ τ τ' τ₀ τ'₀ α hτ hτs hclean hstrong ih =>
      subst hτ
      subst hτs
      have hwτ := hvalueWf.1
      replace hvalueWf := EndGood.shrBorrow hvalueWf
      have hse : τ₀.StrongEndable D Δ Γ := by
        rcases hendable.shrBorrow_inv with ⟨hd, -⟩ | ⟨-, h⟩
        · exact absurd hd hclean
        · exact h
      have hnα : ¬ LftDead Γ α := fun h => hclean (.shrBorrowDead rfl h)
      have hn : ¬ τ₀.HasDeadBorrow D Γ := fun h => hclean (.shrBorrow rfl h)
      obtain ⟨τ_ei, hout, hi⟩ := Value.EndLifetimes.shrBorrow_inv (out := τ_e) hend
      rw [hout]
      have hα : LftCtx.endLft Γ α = α := by simp [LftCtx.endLft, hnα]
      rw [hα]
      have hwe : τ_ei.WellFormed D Δ := hi.wf_fwd hD hvalueWf.1
      have hws : τ'₀.WellFormed D Δ := hstrong.wf_fwd hD hvalueWf.1
      cases polarity
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          ((ih hi .positive hvalueWf hse (.of_clean hn)).toShared)
      · exact .shrBorrow rfl rfl (LftLe.refl rfl)
          ((ih hi .negative hvalueWf hse (.of_clean hn)).toShared)
  | @mutLoanDead Γ τ τ' τ₀ τ'₀ α hτ hτs hdead hstrong ih =>
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => .mutLoan rfl h
      replace hvalueWf := EndGood.mutLoan hvalueWf
      replace hendable := hendable.mutLoan_inv
      obtain ⟨τ_ei, hout, hi⟩ := Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : LftCtx.endLft Γ α = none := by simp [LftCtx.endLft, hdead]
      rw [hα]
      cases polarity
      · exact .mutLoanDeadLeft rfl rfl (by decide) LftDead.empty
          (ih hi .positive hvalueWf hendable hn)
      · exact .mutLoanRight rfl rfl
          (ih hi .negative hvalueWf hendable hn)
  | @mutLoanLive Γ τ τ' τ₀ τ'₀ α hτ hτs hlive hstrong ih =>
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => .mutLoan rfl h
      replace hvalueWf := EndGood.mutLoan hvalueWf
      replace hendable := hendable.mutLoan_inv
      obtain ⟨τ_ei, hout, hi⟩ := Value.EndLifetimes.mutLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : LftCtx.endLft Γ α = α := by simp [LftCtx.endLft, hlive.not_dead]
      rw [hα]
      cases polarity
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .positive hvalueWf hendable hn)
      · exact .mutLoan rfl rfl (LftLe.refl rfl)
          (ih hi .negative hvalueWf hendable hn)
  | @shrLoanDead Γ τ τ' τ₀ τ'₀ α hτ hτs hdead hstrong ih =>
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => .shrLoan rfl h
      replace hvalueWf := EndGood.shrLoan hvalueWf
      replace hendable := hendable.shrLoan_inv
      obtain ⟨τ_ei, hout, hi⟩ := Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : LftCtx.endLft Γ α = none := by simp [LftCtx.endLft, hdead]
      rw [hα]
      cases polarity
      · exact .shrLoanDeadLeft rfl rfl (by decide) LftDead.empty
          (ih hi .positive hvalueWf hendable hn)
      · exact .shrLoanRight rfl rfl
          (Subtype.of_empty_alpha (ih hi .negative hvalueWf hendable hn))
  | @shrLoanLive Γ τ τ' τ₀ τ'₀ α hτ hτs hlive hstrong ih =>
      subst hτ
      subst hτs
      have hn := hneg.mono fun h => .shrLoan rfl h
      replace hvalueWf := EndGood.shrLoan hvalueWf
      replace hendable := hendable.shrLoan_inv
      obtain ⟨τ_ei, hout, hi⟩ := Value.EndLifetimes.shrLoan_inv (out := τ_e) hend
      rw [hout]
      have hα : LftCtx.endLft Γ α = α := by simp [LftCtx.endLft, hlive.not_dead]
      rw [hα]
      cases polarity
      · exact .shrLoan rfl rfl (LftLe.refl rfl)
          (Subtype.of_empty_alpha (ih hi .positive hvalueWf hendable hn))
      · exact .shrLoan rfl rfl (LftLe.refl rfl)
          (Subtype.of_empty_alpha (ih hi .negative hvalueWf hendable hn))
  | bot hτ hτs hcs =>
      subst hτ
      subst hτs
      cases hend with
      | bot hsource hout hce =>
        injection hsource with hsource
        subst hsource
        subst hout
        cases polarity
        · exact SubtypeM.bot rfl rfl (Forgettable.bot rfl)
            (Compat.symm (Compat.bot rfl (hce.symm.trans hcs))) nofun
        · exact SubtypeM.bot rfl rfl (Forgettable.bot rfl)
            (Compat.symm (Compat.bot rfl (hcs.symm.trans hce))) nofun
      | _ => simp only [reduceCtorEq] at *
  | fnPtrDead hτ hτs hdead hcompat =>
      subst hτ
      subst hτs
      cases polarity with
      | positive =>
          exact Value.endLifetimes_below_bot hD (.fnPtr rfl) hvalueWf.1 hend hcompat
      | negative => exact (hneg rfl hdead).elim
  | @fnPtrLive Γ Γ' τ₁ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs he he' hnd hfr hΓ' hlen hlen'
      hends hτs' hend' hτ'₀ hC hC' _ _ =>
      -- `τ` has no dead borrow, so all its lifetimes are live and its strong ending is a
      -- regular ending: both endings are layout equivalent and well formed, hence subtypes
      -- of each other in any context.
      have hstrong : τ₁.StrongEndLifetimes D Δ Γ τ' :=
        .fnPtrLive he he' hnd hfr hΓ' hlen hlen' hends hτs' hend' hτ'₀ hC hC'
      subst he
      have hw := hvalueWf.1
      have hend₂ := hstrong.toEnd (Value.HasDeadBorrow.fnPtr_allLive hnd)
      have hle := hend.layoutEquivalentAux hD _ le_rfl hw.toL hw.closed hend₂
      obtain ⟨h₁, h₂⟩ := hle.subtype hD Δ Γ ∅ (hend.wf_fwd hD hw) (hend₂.wf_fwd hD hw)
      cases polarity with
      | positive => exact h₁
      | negative => exact h₂
  | adtDead hτ hτs hdead hcompat =>
      subst hτ
      subst hτs
      cases polarity with
      | positive =>
          rcases hendable.adt_inv with ⟨-, hfg⟩ | ⟨hcl, -⟩
          · exact Value.endLifetimes_below_bot hD hfg hvalueWf.1 hend hcompat
          · exact absurd hdead hcl
      | negative => exact (hneg rfl hdead).elim
  | resBorrowDead hτ hτs hlive hdead hcompat =>
      subst hτ
      subst hτs
      cases polarity with
      | positive =>
          rcases hendable.resBorrow_inv with ⟨hd, -⟩ | ⟨-, -, hfg⟩ | ⟨-, hcl, -⟩
          · exact absurd hd hlive.not_dead
          · exact Value.endLifetimes_below_bot hD hfg hvalueWf.1 hend hcompat
          · exact absurd hdead hcl
      | negative => exact (hneg rfl hdead).elim
  | @adt Γ τ τ' T αs τs ss hτ hτs hclean hlenStrong hstrongs ih =>
      subst hτ
      subst hτs
      obtain ⟨⟨T_d, hd, hlenαd, hlenτd⟩, hargsWf⟩ := EndGood.adt hvalueWf
      have hendable' : ∀ j (hj : j < τs.length), τs[j].StrongEndable D Δ Γ := by
        rcases hendable.adt_inv with ⟨h, -⟩ | ⟨-, h⟩
        · exact absurd h hclean
        · exact h
      obtain ⟨τe, hout, hlenEnd, hends⟩ :=
        Value.EndLifetimes.adt_inv (out := τ_e) hend
      have hαs : endLftArgs Γ αs = αs := by
        rw [endLftArgs]
        conv_rhs => rw [← List.map_id αs]
        refine List.map_congr_left (fun α hα => ?_)
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hα
        have hnd : ¬ LftDead Γ αs[i] := fun h => hclean (.adtLifetime rfl hi h)
        simp [LftCtx.endLft, hnd]
      rw [hαs] at hout
      subst hout
      have hargWf : ∀ j (hj : j < τs.length), EndGood D Δ N τs[j] :=
        fun j hj => hargsWf _ (List.getElem_mem hj)
      have hn : ∀ (p : EndPol) j (hj : j < τs.length), NegClean D Γ p τs[j] :=
        fun _ j hj => .of_clean (fun h => hclean (.adtArg rfl hj h))
      -- A `Call` argument is compared at `fnptr`: it is all live (no dead borrow), so
      -- its strong ending is a regular ending, layout equivalent to `τe[j]`.
      have hcall : ∀ j (hj : j < τs.length), T_d.callClause j = true →
          SubtypeM D Δ Γ ∅ .fnptr (τe[j]'(by omega)) (ss[j]'(by omega)) ∧
            SubtypeM D Δ Γ ∅ .fnptr (ss[j]'(by omega)) (τe[j]'(by omega)) := by
        intro j hj hcj
        have hwj := (hargWf j hj).1
        have hall : τs[j].AllLiveLifetimes Γ := Classical.byContradiction fun hnl =>
          hclean (.adtCall rfl hd hj hcj hnl)
        have hend₂ := (hstrongs j hj).toEnd hall
        have hle := (hends j hj).layoutEquivalentAux hD _ le_rfl hwj.toL hwj.closed hend₂
        have hwe := (hends j hj).wf_fwd hD hwj
        have hws := hend₂.wf_fwd hD hwj
        exact hle.subtypeRecCS hD .fnptr Δ Γ ∅ hwe.closed hws.closed hwe.toL hws.toL
      cases polarity with
      | positive =>
        refine .adt rfl rfl hd rfl (fun _ _ => LftComp.refl_self)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        by_cases hcj : T_d.callClause j = true
        · rw [TypeDecl.adtMode, if_pos hcj]
          obtain ⟨h₁, h₂⟩ := hcall j hj₀ hcj
          exact SubtypeMV.of_both h₁ h₂
        rw [TypeDecl.adtMode, if_neg hcj]
        generalize T_d.tyVarVariance j = p
        cases p with
        | covariant =>
            exact .covariant (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
              (hendable' j hj₀) (hn _ j hj₀))
        | contravariant =>
            exact .contravariant
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
                (hendable' j hj₀) (hn _ j hj₀))
        | invariant =>
            exact .invariant
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
                (hendable' j hj₀) (hn _ j hj₀))
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
                (hendable' j hj₀) (hn _ j hj₀))
      | negative =>
        refine .adt rfl rfl hd rfl (fun _ _ => LftComp.refl_self)
          (by omega) (fun j hj => ?_)
        have hj₀ : j < τs.length := by omega
        by_cases hcj : T_d.callClause j = true
        · rw [TypeDecl.adtMode, if_pos hcj]
          obtain ⟨h₁, h₂⟩ := hcall j hj₀ hcj
          exact SubtypeMV.of_both h₂ h₁
        rw [TypeDecl.adtMode, if_neg hcj]
        generalize T_d.tyVarVariance j = p
        cases p with
        | covariant =>
            exact .covariant (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
              (hendable' j hj₀) (hn _ j hj₀))
        | contravariant =>
            exact .contravariant
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
                (hendable' j hj₀) (hn _ j hj₀))
        | invariant =>
            exact .invariant
              (ih j hj₀ (hends j hj₀) .negative (hargWf j hj₀)
                (hendable' j hj₀) (hn _ j hj₀))
              (ih j hj₀ (hends j hj₀) .positive (hargWf j hj₀)
                (hendable' j hj₀) (hn _ j hj₀))
  | @cons Γ τ τ' T n τs ss υs υss hτ hτs hlenτStrong hstrongτ hlenυStrong hstrongυ ihυ =>
      subst hτ
      subst hτs
      have hn : ∀ k (hk : k < υs.length), NegClean D Γ polarity υs[k] := fun k hk =>
        hneg.mono fun h => .cons rfl hk h
      have hfieldsWf := EndGood.cons hvalueWf
      obtain ⟨τe, υe, hout, hlenτEnd, hlenυEnd, hendsτ, hendsυ⟩ :=
        Value.EndLifetimes.cons_inv (out := τ_e) hend
      subst hout
      replace hendable := hendable.cons_inv
      cases polarity with
      | positive =>
          exact .cons rfl rfl (by omega)
            (fun j hj => (hendsτ j (by omega)).symm.trans (hstrongτ j (by omega)))
            (by omega) (fun k hk =>
              ihυ k (by omega) (hendsυ k (by omega)) .positive
                (hfieldsWf _ (List.getElem_mem (by omega)))
                (hendable k (by omega)) (hn k (by omega)))
      | negative =>
          exact .cons rfl rfl (by omega)
            (fun j hj => (hstrongτ j (by omega)).symm.trans (hendsτ j (by omega)))
            (by omega) (fun k hk =>
              ihυ k (by omega) (hendsυ k (by omega)) .negative
                (hfieldsWf _ (List.getElem_mem (by omega)))
                (hendable k (by omega)) (hn k (by omega)))

theorem Env.regularEndingBelowStrongEnding {D : DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx}
    {Γ : LftCtx} {Alpha : Finset Lifetime} {Ω Ω' Ω'' : Env}
    (hΩwf : Ω.WellFormed D Δ)
    (hendable : Ω.StrongEndable D Δ (Γ.killSet Alpha))
    (hend : Ω.EndLifetimes D (Γ.killSet Alpha) Ω')
    (hstrong : Ω.StrongEndLifetimes D Δ (Γ.killSet Alpha) Ω'') :
    EnvSubtype D Δ (Γ.endLifetimes Alpha) Ω' Ω'' := by
  rcases Ω with ⟨bindings⟩
  rcases Ω' with ⟨bindings'⟩
  rcases Ω'' with ⟨bindings''⟩
  change List.Forall₂
    (fun p p' => p.1 = p'.1 ∧
      Value.EndLifetimes D (Γ.killSet Alpha) p.2 p'.2)
    bindings bindings' at hend
  change List.Forall₂
    (fun p p' => p.1 = p'.1 ∧
      Value.StrongEndLifetimes D Δ (Γ.killSet Alpha) p.2 p'.2)
    bindings bindings'' at hstrong
  change bindings.Forall
    (fun p => p.2.StrongEndable D Δ (Γ.killSet Alpha)) at hendable
  change bindings.Forall
    (fun p => p.2.WellFormed D Δ) at hΩwf
  change List.Forall₂
    (fun p p' => p.1 = p'.1 ∧
      Subtype D Δ (Γ.endLifetimes Alpha) ∅ p.2 p'.2)
    bindings' bindings''
  induction hend generalizing bindings'' with
  | nil =>
      cases hstrong
      exact .nil
  | cons hhead htail ih =>
      cases hstrong with
      | cons hstrongHead hstrongTail =>
          simp only [List.forall_cons] at hΩwf hendable
          exact .cons
            ⟨hhead.1.symm.trans hstrongHead.1,
              Value.endLifetimes_strongEnd hD _
                hhead.2 hstrongHead.2 .positive
                ⟨hΩwf.1, Nat.le_refl _⟩ hendable.1 (fun h => nomatch h)⟩
            (ih _ hstrongTail hendable.2 hΩwf.2)


end BorrowCheck.BC

end
