module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.CallPtrInstance

@[expose] public section

/-!
# The output of a pointer call (B18, WP2)

The visible output `τ_out` of a pointer call is compared, through the pin of the function
pointer opened at the lifetimes `α⃗` of the statement (F-inst), with the output of the pinned
signature instance `sig(f)[β⃗, κ⃗, τ⃗'']`, renamed `β⃗ ↦ α⃗`. When `Γ` has no ghost, the typing
context of the pin is `Γ` itself, and the comparison is a BC subtyping in `Γ` (Lemma R: both
sides have no loan).
-/

namespace BorrowCheck.BC

/-- Renaming the lifetimes of a type without loan, along a renaming with finite support,
    gives a type without loan. -/
theorem Value.NoLoan.substLifetimes {D : DeclCtx} {τ : Value} (h : τ.NoLoan D)
    {ρ : Lifetime → Lifetime} {S : Finset Lifetime} (hS : ∀ x, x ∉ S → ρ x = x) :
    (τ.substLifetimes ρ).NoLoan D := by
  induction h with
  | lit => simp only [Value.substLifetimes]; exact .lit
  | var => simp only [Value.substLifetimes]; exact .var
  | tuple _ ih =>
      simp only [Value.substLifetimes]
      refine .tuple fun τ' hτ' => ?_
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
      exact ih τ₀ hτ₀
  | mutBorrow _ _ ihp ihc => simp only [Value.substLifetimes]; exact .mutBorrow ihp ihc
  | shrBorrow _ ih => simp only [Value.substLifetimes]; exact .shrBorrow ih
  | box _ ih => simp only [Value.substLifetimes]; exact .box ih
  | adt hd hc _ ih =>
      simp only [Value.substLifetimes]
      refine .adt hd hc fun τ' hτ' => ?_
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
      exact ih τ₀ hτ₀
  | cons _ ih =>
      simp only [Value.substLifetimes]
      refine .cons fun τ' hτ' => ?_
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
      exact ih τ₀ hτ₀
  | @fnPtr n C τs τ L _ _ ihs ih =>
      have hfr : ∀ βs, Fresh n βs (L ∪ S ∪
          ((Value.fnPtr n C τs τ).substLifetimes ρ).allLifetimes) →
          Fresh n βs (L ∪ (Value.fnPtr n C τs τ).allLifetimes) ∧ βs.map ρ = βs := by
        intro βs hβ
        have hβS : ∀ β ∈ βs, β ∉ S := fun β hb hs => hβ.not_mem hb (by
          simp only [Finset.mem_union]; exact Or.inl (Or.inr hs))
        refine ⟨⟨hβ.1, hβ.2.1, ?_⟩, ?_⟩
        · ext x
          simp only [Finset.mem_inter, List.mem_toFinset, Finset.mem_union, Finset.notMem_empty,
            iff_false, not_and, not_or]
          intro hx
          refine ⟨fun hL => hβ.not_mem hx (by simp only [Finset.mem_union]; tauto), fun hA => ?_⟩
          refine hβ.not_mem hx ?_
          simp only [Finset.mem_union, Value.allLifetimes_substLifetimes, Finset.mem_image]
          exact Or.inr ⟨x, hA, hS x (hβS x hx)⟩
        · exact List.map_congr_left (fun β hb => hS β (hβS β hb)) |>.trans (List.map_id _)
      simp only [Value.substLifetimes]
      refine .fnPtr (L ∪ S) (fun βs hβ τ' hτ' => ?_) (fun βs hβ => ?_)
      · obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
        obtain ⟨hβ', hmap⟩ := hfr βs (by simpa only [Value.substLifetimes] using hβ)
        have h := ihs βs hβ' τ₀ hτ₀
        rwa [Value.substLifetimes_openBody, hmap] at h
      · obtain ⟨hβ', hmap⟩ := hfr βs (by simpa only [Value.substLifetimes] using hβ)
        have h := ih βs hβ'
        rwa [Value.substLifetimes_openBody, hmap] at h

/-- `ofOpt` commutes with a renaming of the free lifetimes. -/
theorem LftVar.ofOpt_map_rename (ρ : Lifetime → Lifetime) (κs : List (Option Lifetime)) :
    (κs.map LftVar.ofOpt).map (Option.map (LftVar.rename ρ)) =
      (κs.map (Option.map ρ)).map LftVar.ofOpt := by
  simp only [List.map_map]
  refine List.map_congr_left (fun a _ => ?_)
  rcases a with _ | a <;> rfl

/-- **The output of a pinned signature instance, opened at the call lifetimes** (F-inst,
    output part, then Lemma R). The pin `sig(f)[β⃗, κ⃗, τ⃗'']` of a function pointer is a shared
    subtype of its visible type `fn⟨n, C⟩(τ⃗) → τ_o` in `Φ`; opened at lifetimes `α⃗`
    satisfying `open(α⃗, C)` there, the output of `f` instantiated at `κ⃗[β⃗ ↦ α⃗]` and
    `τ⃗''[β⃗ ↦ α⃗]` is a subtype of the opened visible output in `Φ`: the pinned signature is
    callable, so neither side has a loan. -/
theorem FunDecl.sig_output_inst {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    {f : String} {f_d : FunDecl} (hdecl : D.HasFunDecl f f_d)
    {Φ Ξ Γc : LftCtx} {βs : List Lifetime} {κs : List (Option Lifetime)} {τs'' : List Value}
    {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ_o : Value}
    (hK : SharedSubtype D Δ Φ (f_d.sig βs κs τs'') (.fnPtr n C τs τ_o))
    (hsigW : (f_d.sig βs κs τs'').WellFormed D Δ)
    (hsigC : (f_d.sig βs κs τs'').CallableAt (live := LftLiveOpt) D Δ Ξ)
    (hβ : Fresh βs.length βs Ξ.lifetimes) (hτs'' : ∀ τ ∈ τs'', τ.Closed)
    (hwτ : (Value.fnPtr n C τs τ_o).WellFormed D Δ)
    {αs : List Lifetime} (hαlen : αs.length = n)
    (hsat : Φ.SatisfiesList (LftVarConstraint.openFree (αs.map some) C))
    (hcall : (τ_o.openBody (αs.map some)).Callable D Δ Γc)
    {ρ : Lifetime → Lifetime} (hmap : βs.map ρ = αs) (hfix : ∀ x, x ∉ βs → ρ x = x) :
    Subtype D Δ Φ ∅
      (f_d.output.substDecl f_d.binders ((κs.map (Option.map ρ)).map LftVar.ofOpt)
        (τs''.map (Value.substLifetimes ρ)))
      (τ_o.openBody (αs.map some)) := by
  have hwf := hD.2 f f_d hdecl
  set c := f_d.output.substDecl f_d.binders (κs.map LftVar.ofOpt) τs'' with hc_def
  have hc : c.Closed := by
    have hdo : f_d.output.WellFormed D f_d.binders.boundTyVarCtx := by
      have hτwf : f_d.output.WellFormed D f_d.tyVarCtx :=
        hwf.2.2.2.2.2.2.2.2.2.2.1 f_d.output (by simp)
      exact (Value.WellFormed.names_congr (FunDecl.binders_boundTyVarCtx_names f_d) _).mpr hτwf
    exact Value.LC_substDecl f_d.output [] _ τs'' hdo.closed
      (fun _ hα => LftVar.closed_of_mem_map_ofOpt hα) (Values.LC_iff.mpr hτs'')
  -- the opened output of the pinned signature is `c` renamed
  have hX : (c.closeBody βs).openBody (αs.map some) = c.substLifetimes ρ := by
    have hcl : (c.closeBody βs).substLifetimes ρ = c.closeBody βs :=
      Value.substLifetimes_eq_self (fun x hx => hfix x
        (fun hb => Value.not_mem_allLifetimes_closeLft hb c 0 hx))
    have h := Value.substLifetimes_openBody ρ βs (c.closeBody βs)
    rw [hcl, hmap, Value.openBody_closeBody βs hc] at h
    exact h.symm
  have hKs := hK
  simp only [FunDecl.sig] at hKs
  have hsigW' := hsigW
  simp only [FunDecl.sig] at hsigW'
  obtain ⟨hn, -, -, -, -, hout⟩ := SharedSubtype.fnPtr_inst hD hKs hwτ hαlen hsat
  have hwX := (Value.WellFormed.fnPtr_at hD hsigW' (γs := αs) (by rw [hαlen, hn])).2.2
  have hwo := (Value.WellFormed.fnPtr_at hD hwτ hαlen).2.2
  rw [hX] at hout hwX
  -- neither side has a loan
  have hlo : ∀ (ρ : Equiv.Perm Lifetime) Γ α, LftLiveOpt Γ α →
      LftLiveOpt (Γ.substLifetimes ρ) (α.map ρ) :=
    fun ρ _ _ h => (LftLiveOpt.substLifetimes_iff (ρ := ρ)).mpr h
  have hln : ∀ (ρ : Equiv.Perm Lifetime) Γ α, LftLiveNonempty Γ α →
      LftLiveNonempty (Γ.substLifetimes ρ) (α.map ρ) := by
    intro ρ Γ α h
    rcases α with _ | a
    · exact h.elim
    · exact (LftLive.substLifetimes_iff (ρ := ρ)).mpr h
  have hsigC' := hsigC
  simp only [FunDecl.sig] at hsigC'
  have hfr : Fresh βs.length βs (Ξ.lifetimes ∪ (f_d.sig βs κs τs'').allLifetimes) :=
    Fresh.union_of_not_mem hβ (fun β hb => by
      have h := Value.not_mem_allLifetimes_fnPtr_closeBody hb βs.length (f_d.instConstraints κs)
        (f_d.inputs.map fun p => p.2.substDecl f_d.binders (κs.map LftVar.ofOpt) τs'') c
      simpa only [FunDecl.sig, List.map_map, Function.comp_def] using h)
  simp only [FunDecl.sig] at hfr
  have hcC := (Value.CallableAt.fnPtr_forall hlo hsigC' hfr).2
  rw [Value.openBody_closeBody βs hc] at hcC
  have hnX : (c.substLifetimes ρ).NoLoan D :=
    (hcC.noLoan hlo).substLifetimes (S := βs.toFinset)
      (fun x hx => hfix x (fun hb => hx (List.mem_toFinset.mpr hb)))
  have h := SharedDTF.toSubtype_noLoan hD (hout.toSharedDTF hD hwX.toL hwX.closed hwo.closed)
    hnX (hcall.noLoan hln) hwX.toL hwo.toL hwX.closed hwo.closed ∅
  rwa [hc_def, Value.substDecl_substLifetimes, LftVar.ofOpt_map_rename] at h

end BorrowCheck.BC

end
