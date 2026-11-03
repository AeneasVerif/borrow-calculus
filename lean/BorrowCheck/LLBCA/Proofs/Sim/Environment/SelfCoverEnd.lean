/-
  BorrowCheck.LLBCA.Proofs.Sim.Environment.SelfCoverEnd — O-end for `self_cover`
  (`reports/p19-restate.md`, Checkpoint 11): ending lifetimes (`End`) commutes with
  `uread` and `strip`, and preserves plain subtyping (`BC.Subtype.endLifetimesCtx`), so the
  deep cover of a cyclic loan's base future type by its ghost survives `End` on both.
-/
module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.SelfCover
public import BorrowCheck.BC.Proofs.StrongEnd.Transport
public import BorrowCheck.BC.Proofs.ForgetInversion

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx}

/-- One `uread` step keeps well-formedness. -/
theorem SelfCover.URead.wellFormed (hD : D.WellFormed) {τ σ : BC.Value} {Pi : List SelfCover.UProj}
    (h : SelfCover.URead D τ Pi σ) (hwf : τ.WellFormed D Δ) : σ.WellFormed D Δ := by
  induction h with
  | nil he => exact he ▸ hwf
  | mutLoan he _ _ ih =>
      subst he
      exact ih (BC.Value.WellFormed.mutLoan_iff.mp hwf).1
  | shrLoan he _ _ ih =>
      subst he
      exact ih (BC.Value.WellFormed.shrLoan_iff.mp hwf).1
  | resLoan he _ _ ih =>
      subst he
      exact ih (BC.Value.WellFormed.resLoan_iff.mp hwf).2.2.2.2.1
  | box he _ _ ih =>
      subst he
      exact ih (BC.Value.WellFormed.box_iff.mp hwf)
  | mutBorrow he _ _ ih =>
      subst he
      exact ih (BC.Value.WellFormed.mutBorrow_iff.mp hwf).2.2.1
  | resBorrow he _ _ ih =>
      subst he
      exact ih (BC.Value.WellFormed.resBorrow_iff.mp hwf).2.1
  | tuple he _ hk _ ih =>
      subst he
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      exact ih (BC.Value.WellFormed.tuple_iff.mp hwf _ (List.getElem_mem hlt))
  | cons he _ hk _ ih =>
      subst he
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      exact ih ((BC.Value.WellFormed.cons_iff.mp hwf).2.2 _ (List.getElem_mem hlt))
  | @adt τ τ_k τ' T T_d n k αs τs ηs Pi Pi' he _ hd _ hk _ ih =>
      subst he
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      exact ih (BC.TypeDecl.fieldTypes_wellFormed hD hd hwf k hlt)

/-- Ending fixes live lifetimes. -/
private theorem endLftArgs_live {Ξ : BC.LftCtx} {ηs : List Lifetime}
    (h : ∀ η ∈ ηs, η ∈ Ξ.live) : BC.endLftArgs Ξ (ηs.map some) = ηs.map some := by
  rw [BC.endLftArgs_eq_map, List.map_map]
  refine List.map_congr_left fun η hη => ?_
  have hnd : ¬ BC.LftDead Ξ (some η) := fun hd => by
    cases hd with
    | mem hn => exact hn (h η hη)
  simp [BC.LftCtx.endLft, hnd]

/-- **`End` commutes with one `uread` step** (forward): a type read in `τ` along `Π` is
    ended into a type read along `Π` in the ending of `τ`. -/
theorem SelfCover.URead.endLifetimes (hD : D.WellFormed) {Ξ : BC.LftCtx} {τ σ : BC.Value}
    {Pi : List SelfCover.UProj} (h : SelfCover.URead D τ Pi σ) :
    ∀ {τ' : BC.Value}, τ.WellFormed D Δ → τ.EndLifetimes D Ξ τ' → SelfCover.InstLive Ξ Pi →
      ∃ σ', SelfCover.URead D τ' Pi σ' ∧ σ.EndLifetimes D Ξ σ' := by
  induction h with
  | nil he =>
      intro τ' _ hend _
      subst he
      exact ⟨τ', .nil rfl, hend⟩
  | mutLoan he hPi _ ih =>
      intro τ' hwf hend hinst
      subst he
      obtain ⟨σ', rfl, hσ⟩ := hend.mutLoan_inv
      obtain ⟨ρ, hρ, hend'⟩ := ih (BC.Value.WellFormed.mutLoan_iff.mp hwf).1 hσ hinst
      exact ⟨ρ, .mutLoan rfl hPi hρ, hend'⟩
  | shrLoan he hPi _ ih =>
      intro τ' hwf hend hinst
      subst he
      obtain ⟨σ', rfl, hσ⟩ := hend.shrLoan_inv
      obtain ⟨ρ, hρ, hend'⟩ := ih (BC.Value.WellFormed.shrLoan_iff.mp hwf).1 hσ hinst
      exact ⟨ρ, .shrLoan rfl hPi hρ, hend'⟩
  | resLoan he hPi _ ih =>
      intro τ' hwf hend hinst
      subst he
      cases hend with
      | resLoan hτ hτ' _ _ _ _ hf =>
          injection hτ with h₁ h₂ h₃ h₄ h₅
          subst h₂ h₃ h₅ hτ'
          obtain ⟨ρ, hρ, hend'⟩ := ih (BC.Value.WellFormed.resLoan_iff.mp hwf).2.2.2.2.1 hf hinst
          exact ⟨ρ, .resLoan rfl hPi hρ, hend'⟩
      | _ => simp_all
  | box he hPi _ ih =>
      intro τ' hwf hend hinst
      subst he
      obtain ⟨σ', rfl, hσ⟩ := hend.box_inv
      obtain ⟨ρ, hρ, hend'⟩ := ih (BC.Value.WellFormed.box_iff.mp hwf) hσ (hinst.tail hPi)
      exact ⟨ρ, .box rfl hPi hρ, hend'⟩
  | mutBorrow he hPi _ ih =>
      intro τ' hwf hend hinst
      subst he
      obtain ⟨σ'_p, σ'_c, rfl, -, hσ⟩ := hend.mutBorrow_inv
      obtain ⟨ρ, hρ, hend'⟩ := ih (BC.Value.WellFormed.mutBorrow_iff.mp hwf).2.2.1 hσ
          (hinst.tail hPi)
      exact ⟨ρ, .mutBorrow rfl hPi hρ, hend'⟩
  | resBorrow he hPi _ ih =>
      intro τ' hwf hend hinst
      subst he
      cases hend with
      | resBorrow hτ hτ' _ _ hp _ =>
          injection hτ with h₁ h₂ h₃ h₄
          subst h₂ h₄ hτ'
          obtain ⟨ρ, hρ, hend'⟩ := ih (BC.Value.WellFormed.resBorrow_iff.mp hwf).2.1 hp
            (hinst.tail hPi)
          exact ⟨ρ, .resBorrow rfl hPi hρ, hend'⟩
      | _ => simp_all
  | tuple he hPi hk _ ih =>
      intro τ' hwf hend hinst
      subst he
      obtain ⟨τe, rfl, hlen, hends⟩ := hend.tuple_inv
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      obtain ⟨ρ, hρ, hend'⟩ :=
        ih (BC.Value.WellFormed.tuple_iff.mp hwf _ (List.getElem_mem hlt)) (hends _ hlt)
          (hinst.tail hPi)
      exact ⟨ρ, .tuple rfl hPi (List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩) hρ, hend'⟩
  | cons he hPi hk _ ih =>
      intro τ' hwf hend hinst
      subst he
      obtain ⟨τe, υe, rfl, -, hlenυ, -, hends⟩ := hend.cons_inv
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      obtain ⟨ρ, hρ, hend'⟩ :=
        ih ((BC.Value.WellFormed.cons_iff.mp hwf).2.2 _ (List.getElem_mem hlt)) (hends _ hlt)
          (hinst.tail hPi)
      exact ⟨ρ, .cons rfl hPi (List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩) hρ, hend'⟩
  | @adt τ τ_k τ' T T_d n k αs τs ηs Pi Pi' he hPi hd hlenη hk _ ih =>
      intro τ'' hwf hend hinst
      subst he
      obtain ⟨τe, rfl, hlen₁, hend₁⟩ := hend.adt_inv
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      have hwa := BC.Value.WellFormed.adt_iff.mp hwf
      obtain ⟨T_da, hda, -, hlena⟩ := hwa.1
      obtain rfl := hd.unique hda
      have hwfL := hwf.toL
      have hwaL := BC.Value.WellFormedL.adt_iff.mp hwfL
      have hokf : BC.SubstWfOk D T_d Δ τs τe :=
        ⟨hD, hlena, hlena.trans hlen₁, hwaL.2,
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact ((hend₁ j (by omega)).wellFormedL_iff hD).mp
              (hwaL.2 _ (List.getElem_mem (by omega)))),
          List.ext_getElem (by simpa using hlen₁) (fun j hj _ => by
            simp only [List.getElem_map]
            exact ((hend₁ j (by simpa using hj)).shape).symm),
          (fun v hv => (hwa.2.1 v hv).closed),
          (fun v hv => by
            obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
            exact BC.Value.EndLifetimes.closed hD (hend₁ j (by omega))
              (hwa.2.1 _ (List.getElem_mem (by omega))).closed)⟩
      obtain ⟨hlenf, hendf⟩ :=
        BC.TypeDecl.fieldTypes_endLifetimes (Δ := Δ) (n := n) (αs := αs)
          (hD.wellFormedCtors hd) hokf
          (BC.AnnOk.of_ends hD hlena hlen₁ (fun j hj => hwa.2.1 _ (List.getElem_mem hj)) hend₁)
          hlen₁ hend₁ (γs := ηs.map some) rfl
      simp only [endLftArgs_live (hinst.head hPi)] at hlenf hendf
      obtain ⟨ρ, hρ, hend'⟩ :=
        ih (BC.TypeDecl.fieldTypes_wellFormed hD hd hwf k hlt) (hendf k hlt) (hinst.tail hPi)
      refine ⟨ρ, .adt rfl hPi hd hlenη ?_ hρ, hend'⟩
      exact List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩

/-- **`End` commutes with one `uread` step** (backward): a type read along `Π` in the ending
    of `τ` is the ending of a type read along `Π` in `τ`. -/
theorem SelfCover.URead.of_endLifetimes (hD : D.WellFormed) {Ξ : BC.LftCtx} {τ' σ' : BC.Value}
    {Pi : List SelfCover.UProj} (h : SelfCover.URead D τ' Pi σ') :
    ∀ {τ : BC.Value}, τ.WellFormed D Δ → τ.EndLifetimes D Ξ τ' → SelfCover.InstLive Ξ Pi →
      ∃ σ, SelfCover.URead D τ Pi σ ∧ σ.EndLifetimes D Ξ σ' := by
  induction h with
  | nil he =>
      intro τ _ hend _
      subst he
      exact ⟨τ, .nil rfl, hend⟩
  | mutLoan he hPi _ ih =>
      intro τ hwf hend hinst
      subst he
      cases hend with
      | mutLoanDead hτ hτ' _ hinner =>
          injection hτ' with _ h₂
          subst hτ h₂
          obtain ⟨ρ, hρ, hend'⟩ := ih (BC.Value.WellFormed.mutLoan_iff.mp hwf).1 hinner hinst
          exact ⟨ρ, .mutLoan rfl hPi hρ, hend'⟩
      | mutLoanLive hτ hτ' _ hinner =>
          injection hτ' with _ h₂
          subst hτ h₂
          obtain ⟨ρ, hρ, hend'⟩ := ih (BC.Value.WellFormed.mutLoan_iff.mp hwf).1 hinner hinst
          exact ⟨ρ, .mutLoan rfl hPi hρ, hend'⟩
      | _ => simp_all
  | shrLoan he hPi _ ih =>
      intro τ hwf hend hinst
      subst he
      cases hend with
      | shrLoanDead hτ hτ' _ hinner =>
          injection hτ' with _ h₂
          subst hτ h₂
          obtain ⟨ρ, hρ, hend'⟩ := ih (BC.Value.WellFormed.shrLoan_iff.mp hwf).1 hinner hinst
          exact ⟨ρ, .shrLoan rfl hPi hρ, hend'⟩
      | shrLoanLive hτ hτ' _ hinner =>
          injection hτ' with _ h₂
          subst hτ h₂
          obtain ⟨ρ, hρ, hend'⟩ := ih (BC.Value.WellFormed.shrLoan_iff.mp hwf).1 hinner hinst
          exact ⟨ρ, .shrLoan rfl hPi hρ, hend'⟩
      | _ => simp_all
  | resLoan he hPi _ ih =>
      intro τ hwf hend hinst
      subst he
      cases hend with
      | resLoan hτ hτ' _ _ _ _ hf =>
          injection hτ' with _ _ _ _ h₅
          subst hτ h₅
          obtain ⟨ρ, hρ, hend'⟩ := ih (BC.Value.WellFormed.resLoan_iff.mp hwf).2.2.2.2.1 hf hinst
          exact ⟨ρ, .resLoan rfl hPi hρ, hend'⟩
      | _ => simp_all
  | box he hPi _ ih =>
      intro τ hwf hend hinst
      subst he
      cases hend with
      | box hτ hτ' hinner =>
          injection hτ' with h₁
          subst hτ h₁
          obtain ⟨ρ, hρ, hend'⟩ := ih (BC.Value.WellFormed.box_iff.mp hwf) hinner
            (hinst.tail hPi)
          exact ⟨ρ, .box rfl hPi hρ, hend'⟩
      | _ => simp_all
  | mutBorrow he hPi _ ih =>
      intro τ hwf hend hinst
      subst he
      cases hend with
      | mutBorrowDead hτ hτ' _ _ hc =>
          injection hτ' with _ _ h₃
          subst hτ h₃
          obtain ⟨ρ, hρ, hend'⟩ := ih (BC.Value.WellFormed.mutBorrow_iff.mp hwf).2.2.1 hc
            (hinst.tail hPi)
          exact ⟨ρ, .mutBorrow rfl hPi hρ, hend'⟩
      | mutBorrowLive hτ hτ' _ _ hc =>
          injection hτ' with _ _ h₃
          subst hτ h₃
          obtain ⟨ρ, hρ, hend'⟩ := ih (BC.Value.WellFormed.mutBorrow_iff.mp hwf).2.2.1 hc
            (hinst.tail hPi)
          exact ⟨ρ, .mutBorrow rfl hPi hρ, hend'⟩
      | _ => simp_all
  | resBorrow he hPi _ ih =>
      intro τ hwf hend hinst
      subst he
      cases hend with
      | resBorrow hτ hτ' _ _ hp _ =>
          injection hτ' with _ h₂
          subst hτ h₂
          obtain ⟨ρ, hρ, hend'⟩ := ih (BC.Value.WellFormed.resBorrow_iff.mp hwf).2.1 hp
            (hinst.tail hPi)
          exact ⟨ρ, .resBorrow rfl hPi hρ, hend'⟩
      | _ => simp_all
  | tuple he hPi hk _ ih =>
      intro τ hwf hend hinst
      subst he
      cases hend with
      | tuple hτ hτ' hlen hcomp =>
          injection hτ' with h₁
          subst hτ h₁
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
          obtain ⟨ρ, hρ, hend'⟩ :=
            ih (BC.Value.WellFormed.tuple_iff.mp hwf _ (List.getElem_mem (by omega)))
              (hcomp _ (by omega)) (hinst.tail hPi)
          exact ⟨ρ, .tuple rfl hPi (List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩) hρ, hend'⟩
      | _ => simp_all
  | cons he hPi hk _ ih =>
      intro τ hwf hend hinst
      subst he
      cases hend with
      | cons hτ hτ' _ _ hlenυ hυ =>
          injection hτ' with h₁ h₂ h₃ h₄
          subst hτ h₁ h₂ h₄
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
          obtain ⟨ρ, hρ, hend'⟩ :=
            ih ((BC.Value.WellFormed.cons_iff.mp hwf).2.2 _ (List.getElem_mem (by omega)))
              (hυ _ (by omega)) (hinst.tail hPi)
          exact ⟨ρ, .cons rfl hPi (List.getElem?_eq_some_iff.mpr ⟨by omega, rfl⟩) hρ, hend'⟩
      | _ => simp_all
  | @adt τ' τ_k σ' T T_d n k αs' τs' ηs Pi Pi' he hPi hd hlenη hk _ ih =>
      intro τ hwf hend hinst
      subst he
      cases hend with
      | @adt _ _ _ T₀ αs αs'' τs τe hτ hτ' hlenα hαs hlen₁ hend₁ =>
          injection hτ' with h₁ h₂ h₃
          rw [BC.LftVar.map_ofOpt_inj] at h₂
          subst hτ h₁ h₂ h₃
          have hαeq : αs' = BC.endLftArgs Ξ αs :=
            (BC.endLftArgs_of_pointwise hlenα hαs)
          rw [hαeq] at hk
          obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
          have hwa := BC.Value.WellFormed.adt_iff.mp hwf
          obtain ⟨T_da, hda, -, hlena⟩ := hwa.1
          obtain rfl := hd.unique hda
          have hwaL := BC.Value.WellFormedL.adt_iff.mp hwf.toL
          have hokf : BC.SubstWfOk D T_d Δ τs τs' :=
            ⟨hD, hlena, hlena.trans hlen₁, hwaL.2,
              (fun v hv => by
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
                exact ((hend₁ j (by omega)).wellFormedL_iff hD).mp
                  (hwaL.2 _ (List.getElem_mem (by omega)))),
              List.ext_getElem (by simpa using hlen₁) (fun j hj _ => by
                simp only [List.getElem_map]
                exact ((hend₁ j (by simpa using hj)).shape).symm),
              (fun v hv => (hwa.2.1 v hv).closed),
              (fun v hv => by
                obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
                exact BC.Value.EndLifetimes.closed hD (hend₁ j (by omega))
                  (hwa.2.1 _ (List.getElem_mem (by omega))).closed)⟩
          obtain ⟨hlenf, hendf⟩ :=
            BC.TypeDecl.fieldTypes_endLifetimes (Δ := Δ) (n := n) (αs := αs)
              (hD.wellFormedCtors hd) hokf
              (BC.AnnOk.of_ends hD hlena hlen₁ (fun j hj => hwa.2.1 _ (List.getElem_mem hj))
                hend₁)
              hlen₁ hend₁ (γs := ηs.map some) rfl
          simp only [endLftArgs_live (hinst.head hPi)] at hlenf hendf
          have hk' : k < (T_d.fieldTypes n αs τs (ηs.map some)).length := by omega
          obtain ⟨ρ, hρ, hend'⟩ :=
            ih (BC.TypeDecl.fieldTypes_wellFormed hD hd hwf k hk') (hendf k hk') (hinst.tail hPi)
          refine ⟨ρ, .adt rfl hPi hd hlenη ?_ hρ, hend'⟩
          exact List.getElem?_eq_some_iff.mpr ⟨hk', rfl⟩
      | _ => simp_all

/-- `End` commutes with `strip`. -/
theorem SelfCover.strip_endLifetimes {Ξ : BC.LftCtx} {τ τ' : BC.Value}
    (h : τ.EndLifetimes D Ξ τ') :
    (SelfCover.strip τ).EndLifetimes D Ξ (SelfCover.strip τ') := by
  induction τ using SelfCover.strip_induct generalizing τ' with
  | case1 α σ ih =>
      cases h with
      | mutLoanDead hτ hτ' _ hinner =>
          injection hτ with _ h₂
          subst h₂ hτ'
          simpa only [SelfCover.strip_mutLoan, SelfCover.strip_shrLoan, SelfCover.strip_resLoan,
            SelfCover.strip_mutLoan_none, SelfCover.strip_shrLoan_none] using ih hinner
      | mutLoanLive hτ hτ' _ hinner =>
          injection hτ with _ h₂
          subst h₂ hτ'
          simpa only [SelfCover.strip_mutLoan, SelfCover.strip_shrLoan, SelfCover.strip_resLoan,
            SelfCover.strip_mutLoan_none, SelfCover.strip_shrLoan_none] using ih hinner
      | _ => simp_all
  | case2 α σ ih =>
      cases h with
      | shrLoanDead hτ hτ' _ hinner =>
          injection hτ with _ h₂
          subst h₂ hτ'
          simpa only [SelfCover.strip_mutLoan, SelfCover.strip_shrLoan, SelfCover.strip_resLoan,
            SelfCover.strip_mutLoan_none, SelfCover.strip_shrLoan_none] using ih hinner
      | shrLoanLive hτ hτ' _ hinner =>
          injection hτ with _ h₂
          subst h₂ hτ'
          simpa only [SelfCover.strip_mutLoan, SelfCover.strip_shrLoan, SelfCover.strip_resLoan,
            SelfCover.strip_mutLoan_none, SelfCover.strip_shrLoan_none] using ih hinner
      | _ => simp_all
  | case3 α p c β f ih =>
      cases h with
      | resLoan hτ hτ' _ _ _ _ hf =>
          injection hτ with _ _ _ _ h₅
          subst h₅ hτ'
          simpa only [SelfCover.strip_mutLoan, SelfCover.strip_shrLoan, SelfCover.strip_resLoan,
            SelfCover.strip_mutLoan_none, SelfCover.strip_shrLoan_none] using ih hf
      | _ => simp_all
  | case4 τ h₁ h₂ h₃ =>
      rw [SelfCover.strip_eq_self τ h₁ h₂ h₃]
      have h₁' : ∀ (α : Option Lifetime) (σ : BC.Value), τ' ≠ .mutLoan α σ := by
        intro α σ he
        subst he
        cases h with
        | mutLoanDead hτ => exact h₁ _ _ hτ
        | mutLoanLive hτ => exact h₁ _ _ hτ
        | _ => simp_all
      have h₂' : ∀ (α : Option Lifetime) (σ : BC.Value), τ' ≠ .shrLoan α σ := by
        intro α σ he
        subst he
        cases h with
        | shrLoanDead hτ => exact h₂ _ _ hτ
        | shrLoanLive hτ => exact h₂ _ _ hτ
        | _ => simp_all
      have h₃' : ∀ (α : Option Lifetime) (p c : BC.Value) (β : Option Lifetime)
          (f : BC.Value), τ' ≠ .resLoan α p c β f := by
        intro α p c β f he
        subst he
        cases h with
        | resLoan hτ => exact h₃ _ _ _ _ _ hτ
        | _ => simp_all
      rw [SelfCover.strip_eq_self τ' h₁' h₂' h₃']
      exact h

/-- `End` commutes with `uread^k` (forward). -/
theorem SelfCover.UReadIter.endLifetimes (hD : D.WellFormed) {Ξ : BC.LftCtx}
    {τ τ' σ : BC.Value} {Pi : List SelfCover.UProj} {k : Nat} (h : SelfCover.UReadIter D τ Pi k σ)
    (hwf : τ.WellFormed D Δ) (hend : τ.EndLifetimes D Ξ τ') (hinst : SelfCover.InstLive Ξ Pi) :
    ∃ σ', SelfCover.UReadIter D τ' Pi k σ' ∧ σ.EndLifetimes D Ξ σ' ∧ σ.WellFormed D Δ := by
  induction h with
  | zero he =>
      subst he
      exact ⟨τ', .zero rfl, hend, hwf⟩
  | succ _ hr ih =>
      obtain ⟨ρ', hρ', hendρ, hwfρ⟩ := ih
      obtain ⟨σ', hσ', hendσ⟩ := hr.endLifetimes hD hwfρ hendρ hinst
      exact ⟨σ', .succ hρ' hσ', hendσ, hr.wellFormed hD hwfρ⟩

/-- `End` commutes with `uread^k` (backward). -/
theorem SelfCover.UReadIter.of_endLifetimes (hD : D.WellFormed) {Ξ : BC.LftCtx}
    {τ τ' σ' : BC.Value} {Pi : List SelfCover.UProj} {k : Nat} (h : SelfCover.UReadIter D τ' Pi k σ')
    (hwf : τ.WellFormed D Δ) (hend : τ.EndLifetimes D Ξ τ') (hinst : SelfCover.InstLive Ξ Pi) :
    ∃ σ, SelfCover.UReadIter D τ Pi k σ ∧ σ.EndLifetimes D Ξ σ' ∧ σ.WellFormed D Δ := by
  induction h with
  | zero he =>
      subst he
      exact ⟨τ, .zero rfl, hend, hwf⟩
  | succ _ hr ih =>
      obtain ⟨ρ, hρ, hendρ, hwfρ⟩ := ih
      obtain ⟨σ, hσ, hendσ⟩ := hr.of_endLifetimes hD hwfρ hendρ hinst
      exact ⟨σ, .succ hρ hσ, hendσ, hσ.wellFormed hD hwfρ⟩

/-- `SelfCover.Covers` (`covers(Γ, τ_f, τ_c)`) over BC contexts, with the hidden lifetimes
    `H`: `SelfCover.Covers D Δ Γ = SelfCover.CoversBC D Δ.toBC Γ.toLftCtx Γ.hidden`
    (`SelfCover.covers_eq`). -/
def SelfCover.CoversBC (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (H : Finset Lifetime)
    (τ_f τ_c : BC.Value) : Prop :=
  (∃ τ' Α Α', BC.Subtype D Δ Γ Α τ_f τ' ∧ BC.Forgettable D Δ Γ Α' true τ') ∨
    ∃ (Pi : List SelfCover.UProj) (k₀ : Nat), Pi ≠ [] ∧
      (∀ {n k : Nat} {ηs : List Lifetime}, .ctorField n k ηs ∈ Pi → ηs.toFinset ⊆ H) ∧
      ∀ k ≥ k₀,
      (∃ τ, SelfCover.UReadIter D τ_c Pi k τ) ∧
      ∀ τ, SelfCover.UReadIter D τ_c Pi k τ → ∃ Α, BC.Subtype D Δ Γ Α τ_f (SelfCover.strip τ)

theorem SelfCover.covers_eq (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (τ_f τ_c : BC.Value) :
    SelfCover.Covers D Δ Γ τ_f τ_c = SelfCover.CoversBC D Δ.toBC Γ.toLftCtx Γ.hidden τ_f τ_c := rfl

/-- **O-end.** The cyclic-loan clause of `self_cover` survives ending the lifetimes of both
    the base future type and the ghost (`End` in `Ξ`, the context becoming `Γ'`), when the
    hidden lifetimes `H`, at which folded headers are read, are live in `Ξ`. -/
theorem SelfCover.CoversBC.endLifetimes (hD : D.WellFormed) {Γ Γ' Ξ : BC.LftCtx}
    {H : Finset Lifetime} (hctx : BC.EndCtx Γ Γ' Ξ) (hH : ∀ η ∈ H, η ∈ Ξ.live)
    {τ_f τ'_f τ_c τ'_c : BC.Value}
    (hwf_f : τ_f.WellFormed D Δ) (hwf_c : τ_c.WellFormed D Δ)
    (hend_f : τ_f.EndLifetimes D Ξ τ'_f) (hend_c : τ_c.EndLifetimes D Ξ τ'_c)
    (h : SelfCover.CoversBC D Δ Γ H τ_f τ_c) : SelfCover.CoversBC D Δ Γ' H τ'_f τ'_c := by
  rcases h with ⟨τ', Α, Α', hsub, hforget⟩ | ⟨Pi, k₀, hne, hinst, hcov⟩
  · have hcl : τ'.Closed := (hsub.closed_iff hD).mp (hwf_f.closed _)
    have hwf' : τ'.WellFormed D Δ :=
      BC.Value.WellFormed.iff_closed_L.mpr ⟨hcl, (hsub.wellFormedL_iff hD (hwf_f.closed _)).mp
        hwf_f.toL⟩
    obtain ⟨τ'', hend'⟩ := BC.Value.exists_endLifetimes hD Ξ τ' hwf'
    exact .inl ⟨τ'', Α.image (BC.LftCtx.endLft Ξ), Α'.image (BC.LftCtx.endLft Ξ),
      BC.Subtype.endLifetimesCtx_imageRec hD hctx hsub hwf_f.toL hend_f hend' (hwf_f.closed _) hcl,
      hforget.endLifetimesCtx_image hD hctx hwf' hend'⟩
  · have hlive : SelfCover.InstLive Ξ Pi := fun hm η hη =>
      hH η (hinst hm (List.mem_toFinset.mpr hη))
    refine .inr ⟨Pi, k₀, hne, hinst, fun k hk => ⟨?_, fun σ' hσ' => ?_⟩⟩
    · obtain ⟨τ, hτ⟩ := (hcov k hk).1
      obtain ⟨σ', hσ', -, -⟩ := hτ.endLifetimes hD hwf_c hend_c hlive
      exact ⟨σ', hσ'⟩
    · obtain ⟨σ, hσ, hendσ, -⟩ := hσ'.of_endLifetimes hD hwf_c hend_c hlive
      obtain ⟨Α, hsub⟩ := (hcov k hk).2 σ hσ
      have hcl : (SelfCover.strip σ).Closed := (hsub.closed_iff hD).mp (hwf_f.closed _)
      exact ⟨Α.image (BC.LftCtx.endLft Ξ), BC.Subtype.endLifetimesCtx_imageRec hD hctx hsub
        hwf_f.toL hend_f (SelfCover.strip_endLifetimes hendσ) (hwf_f.closed _) hcl⟩

/-- **O-forget-descent.** Forgettability descends along one `uread` step, at some
    shared-loan index and inside flag (`BC.ForgetHead`: a folded header gives its field
    types, at every instantiation of the existential lifetimes). -/
theorem SelfCover.URead.forgettable (hD : D.WellFormed) {Γ : BC.LftCtx} {τ σ : BC.Value}
    {Pi : List SelfCover.UProj} (h : SelfCover.URead D τ Pi σ) :
    ∀ {Α : BC.LftSet} {inside : Bool}, τ.WellFormed D Δ → BC.Forgettable D Δ Γ Α inside τ →
      ∃ (Α' : BC.LftSet) (inside' : Bool), BC.Forgettable D Δ Γ Α' inside' σ := by
  induction h with
  | nil he =>
      intro Α inside _ hf
      subst he
      exact ⟨Α, inside, hf⟩
  | mutLoan he _ _ ih =>
      intro Α inside hwf hf
      subst he
      have hH := hf.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      exact ih (BC.Value.WellFormed.mutLoan_iff.mp hwf).1 hH.2.1
  | shrLoan he _ _ ih =>
      intro Α inside hwf hf
      subst he
      have hH := hf.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      exact ih (BC.Value.WellFormed.shrLoan_iff.mp hwf).1 hH.2.1
  | resLoan he _ _ ih =>
      intro Α inside hwf hf
      subst he
      have hH := hf.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      exact ih (BC.Value.WellFormed.resLoan_iff.mp hwf).2.2.2.2.1 hH.2.2.1
  | box he _ _ ih =>
      intro Α inside hwf hf
      subst he
      have hH := hf.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      exact ih (BC.Value.WellFormed.box_iff.mp hwf) hH
  | mutBorrow he _ _ ih =>
      intro Α inside hwf hf
      subst he
      have hH := hf.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      exact ih (BC.Value.WellFormed.mutBorrow_iff.mp hwf).2.2.1 hH.2
  | resBorrow he _ _ ih =>
      intro Α inside hwf hf
      subst he
      have hH := hf.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      exact ih (BC.Value.WellFormed.resBorrow_iff.mp hwf).2.1 hH.2
  | tuple he _ hk _ ih =>
      intro Α inside hwf hf
      subst he
      have hH := hf.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      exact ih (BC.Value.WellFormed.tuple_iff.mp hwf _ (List.getElem_mem hlt))
        (hH _ (List.getElem_mem hlt))
  | cons he _ hk _ ih =>
      intro Α inside hwf hf
      subst he
      have hH := hf.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      exact ih ((BC.Value.WellFormed.cons_iff.mp hwf).2.2 _ (List.getElem_mem hlt))
        (hH _ (List.getElem_mem hlt))
  | @adt τ τ_k τ' T T_d n k αs τs ηs Pi Pi' he _ hd _ hk _ ih =>
      intro Α inside hwf hf
      subst he
      have hH := hf.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      have hαs : (αs.map BC.LftVar.ofOpt).map BC.LftVar.toFree? = αs := by
        simp [List.map_map, Function.comp_def]
      rw [hαs] at hH
      obtain ⟨hlt, rfl⟩ := List.getElem?_eq_some_iff.mp hk
      exact ih (BC.TypeDecl.fieldTypes_wellFormed hD hd hwf k hlt)
        (hH T_d hd n _ _ (List.getElem_mem hlt))

/-- O-forget-descent along `uread^k`. -/
theorem SelfCover.UReadIter.forgettable (hD : D.WellFormed) {Γ : BC.LftCtx}
    {τ σ : BC.Value} {Pi : List SelfCover.UProj} {k : Nat} (h : SelfCover.UReadIter D τ Pi k σ)
    {Α : BC.LftSet} {inside : Bool} (hwf : τ.WellFormed D Δ)
    (hf : BC.Forgettable D Δ Γ Α inside τ) :
    σ.WellFormed D Δ ∧ ∃ (Α' : BC.LftSet) (inside' : Bool), BC.Forgettable D Δ Γ Α' inside' σ := by
  induction h with
  | zero he =>
      subst he
      exact ⟨hwf, Α, inside, hf⟩
  | succ _ hr ih =>
      obtain ⟨hwfρ, Α', inside', hfρ⟩ := ih
      exact ⟨hr.wellFormed hD hwfρ, hr.forgettable hD hwfρ hfρ⟩

/-- O-forget-descent through `strip`. -/
theorem SelfCover.strip_forgettable (hD : D.WellFormed) {Γ : BC.LftCtx} (τ : BC.Value)
    {Α : BC.LftSet} {inside : Bool} (hwf : τ.WellFormed D Δ)
    (hf : BC.Forgettable D Δ Γ Α inside τ) :
    ∃ (Α' : BC.LftSet) (inside' : Bool), BC.Forgettable D Δ Γ Α' inside' (SelfCover.strip τ) := by
  induction τ using SelfCover.strip_induct generalizing Α inside with
  | case1 α σ ih =>
      have hH := hf.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      simpa only [SelfCover.strip_mutLoan] using ih (BC.Value.WellFormed.mutLoan_iff.mp hwf).1 hH.2.1
  | case2 α σ ih =>
      have hH := hf.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      simpa only [SelfCover.strip_shrLoan] using ih (BC.Value.WellFormed.shrLoan_iff.mp hwf).1 hH.2.1
  | case3 α p c β f ih =>
      have hH := hf.forgetHead hD hwf
      simp only [BC.ForgetHead] at hH
      simpa only [SelfCover.strip_resLoan] using
        ih (BC.Value.WellFormed.resLoan_iff.mp hwf).2.2.2.2.1 hH.2.2.1
  | case4 τ h₁ h₂ h₃ =>
      rw [SelfCover.strip_eq_self τ h₁ h₂ h₃]
      exact ⟨Α, inside, hf⟩

end BorrowCheck.LLBCA

end
