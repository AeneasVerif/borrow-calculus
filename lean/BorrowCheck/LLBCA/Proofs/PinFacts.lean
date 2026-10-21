module

public import BorrowCheck.LLBCA.Pin
public import BorrowCheck.LLBCA.Proofs.ReinstDead
public import BorrowCheck.LLBCA.Proofs.Lifetime
public import BorrowCheck.BC.Proofs.LftDrop
public import BorrowCheck.BC.Proofs.LftMapTransport
public import BorrowCheck.BC.Proofs.Callable
public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.BC.Proofs.HR.Ctx

@[expose] public section

/-!
# Facts on the pin of a function pointer (`doc/Proofs/llbca.typ`, Definition (pin))

Pin-level lemmas of design PN (`reports/pn-spec.md` § 7), and the forget clause of a pin at its
signature instance (RC-21, `PinForgetCl`).
-/

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (Lifetime)

/-- Ending the dead lifetimes keeps live lifetimes and drops the others. -/
theorem endLft_lftOptDrop (Γ : BC.LftCtx) (o : Option BC.Lifetime) :
    BC.LftOptDrop (BC.LftLive Γ) o (Γ.endLft o) := by
  by_cases hd : BC.LftDead Γ o
  · exact Or.inl (if_pos hd)
  · refine Or.inr ⟨if_neg hd, fun x hx => ?_⟩
    rw [show Γ.endLft o = o from if_neg hd] at hx
    subst hx
    exact by_contra fun hn => hd (BC.LftDead.some_iff.mpr hn)

/-- The forget clause of a pin at its signature instance (RC-21, the last conjunct of
    `PinProt`), for the signature `sig` and the stored type arguments `τs`. -/
def PinForgetCl (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (f_d : BC.FunDecl) (n : Nat)
    (sig : BC.Value) (τs : List BC.Value) : Prop :=
  ∀ γ, Γ.fresh γ → ∀ j τ_j, τs[j]? = some τ_j → f_d.forgetClause j = true →
    ∃ (C_κ : List BC.LftVarConstraint) (τs_s : List BC.Value) (τ_s : BC.Value)
      (βs' : List BC.Lifetime),
      sig = .fnPtr n C_κ τs_s τ_s ∧
      let Γ' := Γ.extend βs' (BC.LftVarConstraint.openFree (βs'.map some) C_κ)
      let τγ_j := Value.collapse Γ' γ τ_j
      BC.Value.WellFormed D Δ.toBC τ_j ∧
      BC.Fresh n βs' (Γ.lifetimes ∪ {γ} ∪ sig.allLifetimes ∪ τ_j.allLifetimes) ∧
      BC.Forgettable D Δ.toBC (Γ'.freshBelow γ) ∅ false τγ_j

/-- A lifetime dead in `Γ` and not opened stays dead in an extension of `Γ`. -/
theorem extend_dead_of_dead {Γ : BC.LftCtx} {βs : List Lifetime} {C : List BC.LftOptConstraint}
    {x : Lifetime} (hx : x ∉ βs) (hd : BC.LftDead Γ (some x)) :
    BC.LftDead (Γ.extend βs C) (some x) := by
  refine BC.LftDead.some_iff.mpr (fun hl₀ => ?_)
  have hl : x ∈ (Γ.extend βs C).live := hl₀
  rw [BC.LftCtx.extend_eq_killSet] at hl
  simp only [BC.LftCtx.killSet, Finset.mem_filter] at hl
  rcases BC.LftCtx.mem_extendPre_live.mp hl.1 with h | h
  · exact BC.LftDead.some_iff.mp hd h
  · exact hx h

/-- Ending first the lifetimes dead in `Γ` does not change a collapse in a context where they
    are dead too. -/
theorem collapse_endDead_eq {Γ E : BC.LftCtx} {γ : Lifetime} {u : BC.Value}
    (h : ∀ x ∈ u.allLifetimes, BC.LftDead Γ (some x) → BC.LftDead E (some x)) :
    Value.collapse E γ (u.endDeadLifetimes Γ) = Value.collapse E γ u := by
  unfold Value.collapse
  congr 1
  unfold BC.Value.endDeadLifetimes
  rw [BC.Value.mapOptLifetimesNoLayout_comp]
  refine BC.Value.mapOptLifetimesNoLayout_congr (by simp [BC.LftDead.empty]) u (fun x hx => ?_)
  by_cases hd : BC.LftDead Γ (some x)
  · simp only [Function.comp, if_pos hd, if_pos BC.LftDead.empty, if_pos (h x hx hd)]
  · simp only [Function.comp, if_neg hd]

/-- Ending introduces no lifetime. -/
theorem not_mem_allLifetimes_endDead' {Γ : BC.LftCtx} {x : Lifetime} {τ : BC.Value}
    (h : x ∉ τ.allLifetimes) : x ∉ (τ.endDeadLifetimes Γ).allLifetimes :=
  BC.Value.not_mem_allLifetimes_mapOptNoLayout (fun o ho => by
    by_cases hd : BC.LftDead Γ o
    · rw [if_pos hd] at ho; cases ho
    · rwa [if_neg hd] at ho) τ h

/-- The forget clause of a pin survives ending the lifetimes of its type arguments that are
    dead in a context `Ξ` whose dead lifetimes are dead in the reading context. -/
theorem PinForgetCl.endDeadArgs {D : BC.DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {Γ Ξ : BC.LftCtx}
    {f_d : BC.FunDecl} {n : Nat} {sig : BC.Value} {us : List BC.Value}
    (hΞ : ∀ x, BC.LftDead Ξ (some x) → BC.LftDead Γ (some x))
    (h : PinForgetCl D Δ Γ f_d n sig us) :
    PinForgetCl D Δ Γ f_d n sig (us.map (BC.Value.endDeadLifetimes Ξ)) := by
  intro γ hγ j τ_j hj hfc
  rw [List.getElem?_map] at hj
  obtain ⟨u, hu, rfl⟩ : ∃ u, us[j]? = some u ∧ u.endDeadLifetimes Ξ = τ_j := by
    cases hu : us[j]? with
    | none => simp [hu] at hj
    | some u => simp only [hu, Option.map_some, Option.some.injEq] at hj; exact ⟨u, rfl, hj⟩
  obtain ⟨C_κ, τs_s, τ_s, βs', hsig, hwu, hfr, hF⟩ := h γ hγ j u hu hfc
  refine ⟨C_κ, τs_s, τ_s, βs', hsig, ?_, ?_, ?_⟩
  · exact BC.Value.wellFormed_mapOptLifetimesNoLayout hD _ hwu
  · refine hfr.mono (fun x hx => ?_)
    simp only [Finset.mem_union, Finset.mem_singleton] at hx ⊢
    rcases hx with ((hx | hx) | hx) | hx
    · exact Or.inl (Or.inl (Or.inl hx))
    · exact Or.inl (Or.inl (Or.inr hx))
    · exact Or.inl (Or.inr hx)
    · exact Or.inr (by by_contra hn; exact not_mem_allLifetimes_endDead' hn hx)
  · rw [collapse_endDead_eq (fun x hx hd => extend_dead_of_dead (fun hxβ => ?_) (hΞ x hd))]
    · exact hF
    · exact hfr.not_mem hxβ (Finset.mem_union_right _ hx)

/-- The direction `←` of `Pin.allowDead_iff`, which holds for any type arguments: ending the
    dead lifetimes of the instantiation only drops lifetimes of a callable signature
    (`BC.Value.CallableAt.ofLftDrop`; the pattern of `FnPtrSig.toPermissive`). -/
theorem Pin.toAllowDead_of_strict {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {f : String}
    {τs : List BC.Value} {τ : BC.Value}
    (h : Pin D Δ Γ f τs τ false) : Pin D Δ Γ f τs τ true := by
  obtain ⟨f_d, n, C, τs_k, τ_o, βs, κs, τs', hf, hτ, hfr, hκ, hlen', hre, hsub, hcall, hcl⟩ := h
  refine ⟨f_d, n, C, τs_k, τ_o, βs, κs, τs', hf, hτ, hfr, hκ, hlen', hre, hsub, ?_, hcl⟩
  simp only [Bool.false_eq_true, if_false, if_true] at hcall ⊢
  refine BC.Value.CallableAt.ofLftDrop _ (fun _ ha => ha) hcall
    (BC.FunDecl.sig_lftDrop f_d βs (by simp) (fun i hi hi' => ?_) (by simp)
      (fun i hi hi' => ?_))
  · simp only [List.getElem_map]
    exact endLft_lftOptDrop Γ.toLftCtx _
  · simp only [List.getElem_map]
    have hd := BC.Value.lftDrop_mapOptNoLayout (P := BC.LftLive Γ.toLftCtx)
      (g := fun α => α) (g' := fun α => if BC.LftDead Γ.toLftCtx α then none else α)
      (fun o => endLft_lftOptDrop Γ.toLftCtx o)
      (τs'[i]'(by simpa using hi))
    rw [BC.Value.mapOptLifetimesNoLayout_id] at hd
    simpa only [List.getElem_map, BC.Value.endDeadLifetimes] using hd

/-- A pin of a function pointer holds with the flag `true` (the direction `←` of
    `Pin.allowDead_iff`, which needs no validity of the type arguments). -/
theorem Pin.toAllowDead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {f : String}
    {τs : List BC.Value} {τ : BC.Value} {allowDead : Bool}
    (h : Pin D Δ Γ f τs τ allowDead) : Pin D Δ Γ f τs τ true := by
  cases allowDead with
  | true => exact h
  | false => exact Pin.toAllowDead_of_strict h

end BorrowCheck.LLBCA

end
