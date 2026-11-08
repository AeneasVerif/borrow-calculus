module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.OpenBinders
public import BorrowCheck.LLBCA.Reorganization
public import BorrowCheck.BC.Proofs.EndRename

@[expose] public section

/-!
# `Γ ⊢ valid(τ)` gives `no_lifetime_for(Γ, τ)` on closed types

`Γ ⊢ valid(τ)` ignores the bound lifetimes of `τ` and does not open the binders
of its function pointers (`BC.Value.AllValidLifetimes`), whereas
`no_lifetime_for(Γ, τ)` opens them at fresh lifetimes
(`BC.Value.noLifetimeFor`). They agree on closed types.
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Lifetime)

/-- A closed optional lifetime variable which is valid is the coercion of a
    valid optional lifetime. -/
private theorem liveOptV_closed {Γ : BC.LftCtx} {α : Option BC.LftVar}
    (h : BC.LftLiveOptV Γ α) (hc : BC.LftVar.Closed α) :
    ∃ a : Option Lifetime, α = (a >>= fun x => pure (BC.LftVar.free x)) ∧ BC.LftLiveOpt Γ a := by
  obtain ⟨a, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp hc
  exact ⟨a, (BC.LftVar.monadLift_eq_ofOpt a).symm, BC.LftLiveOptV_ofOpt.mp h⟩

/-- **`Γ ⊢ valid(τ)` implies `no_lifetime_for(Γ, τ)` for a closed `τ`.** -/
theorem BC.Value.AllValidLifetimes.noLifetimeFor_of_closed :
    ∀ (τ : BC.Value) {Γ : BC.LftCtx}, τ.AllValidLifetimes Γ → τ.ClosedIn [] →
      τ.noLifetimeFor Γ := by
  refine BC.Value.induct_open ?lit ?var ?mutBorrow ?mutLoan ?shrBorrow ?shrLoan ?resBorrow
    ?resLoan ?box ?tuple ?adt ?cons ?bot ?fnPtr ?symbolic ?ifThenElse
  case lit => intro _ _ _ _; exact .lit rfl
  case var => intro _ _ _ _; exact .var rfl
  case bot => intro _ _ _ _ _; exact .bot rfl
  case symbolic => intro _ _ _ _ _; exact .symbolic rfl
  case mutBorrow =>
    intro α τ_p τ_c ihp ihc Γ h hc
    obtain ⟨hα, hp, hcv⟩ := BC.Value.AllValidLifetimes_mutBorrow.mp h
    simp only [BC.Value.ClosedIn] at hc
    obtain ⟨a, rfl, ha⟩ := liveOptV_closed hα hc.1
    exact .mutBorrow rfl ha (ihp hp hc.2.1) (ihc hcv hc.2.2)
  case shrBorrow =>
    intro α τ ih Γ h hc
    obtain ⟨hα, hτ⟩ := BC.Value.AllValidLifetimes_shrBorrow.mp h
    simp only [BC.Value.ClosedIn] at hc
    obtain ⟨a, rfl, ha⟩ := liveOptV_closed hα hc.1
    exact .shrBorrow rfl ha (ih hτ hc.2)
  case mutLoan =>
    intro α τ ih Γ h hc
    obtain ⟨hα, hτ⟩ := BC.Value.AllValidLifetimes_mutLoan.mp h
    simp only [BC.Value.ClosedIn] at hc
    obtain ⟨a, rfl, ha⟩ := liveOptV_closed hα hc.1
    exact .mutLoan rfl ha (ih hτ hc.2)
  case shrLoan =>
    intro α τ ih Γ h hc
    obtain ⟨hα, hτ⟩ := BC.Value.AllValidLifetimes_shrLoan.mp h
    simp only [BC.Value.ClosedIn] at hc
    obtain ⟨a, rfl, ha⟩ := liveOptV_closed hα hc.1
    exact .shrLoan rfl ha (ih hτ hc.2)
  case resBorrow =>
    intro α τ_p β τ_f ihp ihf Γ h hc
    obtain ⟨hα, hβ, hp, hf⟩ := BC.Value.AllValidLifetimes_resBorrow.mp h
    simp only [BC.Value.ClosedIn] at hc
    obtain ⟨a, rfl, ha⟩ := liveOptV_closed hα hc.1
    obtain ⟨b, rfl, hb⟩ := liveOptV_closed hβ hc.2.2.1
    exact .resBorrow rfl ha hb (ihp hp hc.2.1) (ihf hf hc.2.2.2)
  case resLoan =>
    intro α τ_p τ_c β τ_f ihp ihc ihf Γ h hc
    obtain ⟨hα, hβ, hp, hcv, hf⟩ := BC.Value.AllValidLifetimes_resLoan.mp h
    simp only [BC.Value.ClosedIn] at hc
    obtain ⟨a, rfl, ha⟩ := liveOptV_closed hα hc.1
    obtain ⟨b, rfl, hb⟩ := liveOptV_closed hβ hc.2.2.2.1
    exact .resLoan rfl ha hb (ihp hp hc.2.1) (ihc hcv hc.2.2.1) (ihf hf hc.2.2.2.2)
  case box =>
    intro τ ih Γ h hc
    simp only [BC.Value.ClosedIn] at hc
    exact .box rfl (ih (BC.Value.AllValidLifetimes_box.mp h) hc)
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ Γ h hc
    obtain ⟨h₀, h₁⟩ := BC.Value.AllValidLifetimes_ifThenElse.mp h
    simp only [BC.Value.ClosedIn] at hc
    exact .ifThenElse rfl (ih₀ h₀ hc.1) (ih₁ h₁ hc.2)
  case tuple =>
    intro τs ih Γ h hc
    have hτs := BC.Value.AllValidLifetimes_tuple.mp h
    simp only [BC.Value.ClosedIn, BC.Values.LC_iff] at hc
    exact .tuple rfl fun i hi =>
      ih _ (List.getElem_mem hi) (hτs _ (List.getElem_mem hi)) (hc _ (List.getElem_mem hi))
  case cons =>
    intro T n τs υs _ ihυ Γ h hc
    have hυs := BC.Value.AllValidLifetimes_cons.mp h
    simp only [BC.Value.ClosedIn, BC.Values.LC_iff] at hc
    exact .cons rfl fun k hk =>
      ihυ _ (List.getElem_mem hk) (hυs _ (List.getElem_mem hk)) (hc.2 _ (List.getElem_mem hk))
  case adt =>
    intro T αs τs ih Γ h hc
    obtain ⟨hαs, hτs⟩ := BC.Value.AllValidLifetimes_adt.mp h
    simp only [BC.Value.ClosedIn, BC.Values.LC_iff] at hc
    have hex : ∀ α ∈ αs, ∃ a : Option Lifetime, α = BC.LftVar.ofOpt a ∧ BC.LftLiveOpt Γ a :=
      fun α hα => by
        obtain ⟨a, rfl⟩ := BC.LftVar.closed_iff_exists_ofOpt.mp (hc.1 α hα)
        exact ⟨a, rfl, BC.LftLiveOptV_ofOpt.mp (hαs _ hα)⟩
    choose! g hg using hex
    have hαs_eq : αs = (αs.map g).map BC.LftVar.ofOpt := by
      rw [List.map_map]
      conv_lhs => rw [← List.map_id αs]
      exact List.map_congr_left fun α hα => (hg α hα).1
    refine .adt (αs := αs.map g) (by rw [← hαs_eq]) (fun i hi => ?_) fun j hj =>
      ih _ (List.getElem_mem hj) (hτs _ (List.getElem_mem hj)) (hc.2 _ (List.getElem_mem hj))
    rw [List.getElem_map]
    exact (hg _ (List.getElem_mem (by simpa using hi))).2
  case fnPtr =>
    intro n C τs τ _ _ ihop Γ h hc
    obtain ⟨βs, hfr⟩ := BC.Fresh.exists (Γ.lifetimes ∪ (BC.Value.fnPtr n C τs τ).lifetimes) n
    simp only [BC.Value.ClosedIn, BC.Values.LC_iff] at hc
    have hlen : βs.length = n := hfr.1
    obtain ⟨hC, hτs, hτ⟩ := BC.Value.AllValidLifetimes.fnPtr_at h
      (BC.LftVarConstraint.closed_openBody_of_closedIn hlen hc.1)
    refine .fnPtr rfl hfr hC (fun k hk => ?_) ?_
    · exact (ihop 0 (βs.map some)).1 _ (List.getElem_mem hk)
        (hτs _ (List.mem_map_of_mem (List.getElem_mem hk)))
        (BC.Value.closed_openBody hlen (hc.2.1 _ (List.getElem_mem hk)))
    · exact (ihop 0 (βs.map some)).2 hτ (BC.Value.closed_openBody hlen hc.2.2)

end BorrowCheck.LLBCA
