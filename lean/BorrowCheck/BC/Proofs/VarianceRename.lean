/-
  BorrowCheck.BC.Proofs.VarianceRename — well-formed variance is invariant
  under renaming the lifetimes along a permutation fixing the binders of the
  declaration, hence does not depend on the choice of the fresh lifetimes
  opening a function pointer (`WfVariance.fnPtr_forall`). Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.Equivariance
public import BorrowCheck.BC.FunDeclWellFormed

@[expose] public section

namespace BorrowCheck.BC

section perm
variable (ρ : Equiv.Perm Lifetime)

/-- `wf_var_lft` is invariant under a permutation fixing the binders of `T_d`. -/
theorem WfVarLft.substLifetimes {T_d : TypeDecl} (hfix : ∀ x ∈ T_d.boundLifetimes, ρ x = x)
    {α : Option Lifetime} {q : Variance} (h : WfVarLft T_d α q) :
    WfVarLft T_d (α.map ρ) q := by
  rcases α with _ | a
  · exact h
  · simp only [Option.map_some, WfVarLft] at h ⊢
    rcases h with ha | ⟨i, hi, var, hname, hle⟩
    · left
      intro hρa
      apply ha
      have := hfix _ hρa
      rwa [ρ.injective this] at hρa
    · right
      have hb : a ∈ T_d.boundLifetimes := by
        simp only [TypeDecl.boundLifetimes, List.mem_toFinset, List.mem_map]
        exact ⟨_, List.getElem_mem hi, by rw [hname]⟩
      exact ⟨i, hi, var, by rw [hfix a hb, hname], hle⟩

/-- `wf_variance` is invariant under a permutation fixing the binders of `T_d`. -/
theorem WfVariance.substLifetimes {D : DeclCtx} {p : Variance}
    {T_d : TypeDecl} (hfix : ∀ x ∈ T_d.boundLifetimes, ρ x = x) {τ : Value}
    (h : WfVariance D p T_d τ) :
    WfVariance D p T_d (τ.substLifetimes ρ) := by
  induction h with
  | lit heq => subst heq; simp only [Value.substLifetimes]; exact .lit rfl
  | var hi heq hname hle => subst heq; simp only [Value.substLifetimes]; exact .varOld hi rfl hname hle
  | tuple heq _ ih =>
      subst heq
      simp only [Value.substLifetimes]
      refine .tuple rfl fun i hi => ?_
      simp only [List.length_map] at hi
      simpa only [List.getElem_map] using ih i hi hfix
  | mutBorrow heq hα _ _ ihp ihc =>
      subst heq
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutBorrow rfl (hα.substLifetimes ρ hfix) (ihp hfix) (ihc hfix)
  | shrBorrow heq hα _ ih =>
      subst heq
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrBorrow rfl (hα.substLifetimes ρ hfix) (ih hfix)
  | mutLoan heq hα _ ih =>
      subst heq
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .mutLoan rfl (hα.substLifetimes ρ hfix) (ih hfix)
  | resBorrow heq hα hβ _ _ ihp ihf =>
      subst heq
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resBorrow rfl (hα.substLifetimes ρ hfix) (hβ.substLifetimes ρ hfix) (ihp hfix)
        (ihf hfix)
  | resLoan heq hα hβ _ _ _ ihp ihc ihf =>
      subst heq
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .resLoan rfl (hα.substLifetimes ρ hfix) (hβ.substLifetimes ρ hfix)
        (ihp hfix) (ihc hfix) (ihf hfix)
  | shrLoan heq hα _ ih =>
      subst heq
      simp only [Value.substLifetimes, LftVar.map_rename_bind]
      exact .shrLoan rfl (hα.substLifetimes ρ hfix) (ih hfix)
  | box heq _ ih => subst heq; simp only [Value.substLifetimes]; exact .box rfl (ih hfix)
  | adt heq hd hlenα hlenτ hαs _ ih =>
      subst heq
      simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
      refine .adt rfl hd (by simpa using hlenα) (by simpa using hlenτ) (fun i hi => ?_)
        (fun j hj => ?_)
      · simp only [List.length_map] at hi
        simpa only [List.getElem_map] using (hαs i hi).substLifetimes ρ hfix
      · simp only [List.length_map] at hj
        simpa only [List.getElem_map] using ih j hj hfix
  | cons heq _ ih =>
      subst heq
      simp only [Value.substLifetimes]
      refine .cons rfl fun k hk => ?_
      simp only [List.length_map] at hk
      simpa only [List.getElem_map] using ih k hk hfix
  | @fnPtr _ T_d' _ n C τs τ₀ βs heq hfr _ _ hcl hC ihs ih =>
      subst heq
      rw [Value.substLifetimes_fnPtr]
      refine .fnPtrOld (βs := βs.map ρ) rfl ?_ (fun k hk => ?_) ?_ ?_ ?_
      · have := hfr.substLifetimes ρ
        rw [Finset.image_union, ← Value.lifetimes_substLifetimes,
          Value.substLifetimes_fnPtr] at this
        have himg : T_d'.boundLifetimes.image ρ = T_d'.boundLifetimes := by
          ext x
          simp only [Finset.mem_image]
          constructor
          · rintro ⟨y, hy, rfl⟩
            rw [hfix y hy]
            exact hy
          · intro hx
            exact ⟨x, hx, hfix x hx⟩
        rwa [himg] at this
      · simp only [List.length_map] at hk
        have := ihs k hk hfix
        rw [Value.substLifetimes_openBody] at this
        simpa only [List.getElem_map] using this
      · have := ih hfix
        rwa [Value.substLifetimes_openBody] at this
      · rw [← LftVarConstraint.substLifetimes_openBody]
        intro c hc
        obtain ⟨c₀, hc₀, rfl⟩ := LftVarConstraint.mem_substLifetimes.mp hc
        exact ⟨LftVar.closedIn_map_rename.mpr (hcl c₀ hc₀).1,
          LftVar.closedIn_map_rename.mpr (hcl c₀ hc₀).2⟩
      · rw [← LftVarConstraint.substLifetimes_openFree]
        intro c hc
        obtain ⟨c₀, hc₀, rfl⟩ := LftOptConstraint.mem_substLifetimes.mp hc
        exact ⟨(hC c₀ hc₀).1.substLifetimes ρ hfix, (hC c₀ hc₀).2.substLifetimes ρ hfix⟩
  | bot heq => subst heq; simp only [Value.substLifetimes]; exact .bot rfl

end perm

/-- `wf_variance` ignores the layout annotations: it holds of every type with the
    same erasure. -/
theorem WfVariance.of_eraseLayout_eq {D : DeclCtx} {p : Variance} {T_d : TypeDecl}
    {τ : Value} (h : WfVariance D p T_d τ) :
    ∀ {w : Value}, w.eraseLayout = τ.eraseLayout → WfVariance D p T_d w := by
  induction h with
  | lit heq => intro w hw; subst heq; exact .lit (Value.eraseLayout_eq_lit hw)
  | var hi heq hname hvar =>
      intro w hw; subst heq; exact .varOld hi (Value.eraseLayout_eq_var hw) hname hvar
  | tuple heq _ ih =>
      intro w hw
      subst heq
      obtain ⟨ws, rfl, hws⟩ := Value.eraseLayout_eq_tuple hw
      have hlen := List.length_eq_of_map_eraseLayout hws
      exact .tuple rfl fun i hi =>
        ih i (by omega) (List.apply_getElem_eq_of_map_eq hws i hi (by omega))
  | mutBorrow heq hα _ _ ihp ihc =>
      intro w hw
      subst heq
      obtain ⟨p', c', rfl, hp, hc⟩ := Value.eraseLayout_eq_mutBorrow hw
      exact .mutBorrow rfl hα (ihp hp) (ihc hc)
  | shrBorrow heq hα _ ih =>
      intro w hw
      subst heq
      obtain ⟨τ', rfl, hτ⟩ := Value.eraseLayout_eq_shrBorrow hw
      exact .shrBorrow rfl hα (ih hτ)
  | mutLoan heq hα _ ih =>
      intro w hw
      subst heq
      obtain ⟨τ', rfl, hτ⟩ := Value.eraseLayout_eq_mutLoan hw
      exact .mutLoan rfl hα (ih hτ)
  | resBorrow heq hα hβ _ _ ihp ihf =>
      intro w hw
      subst heq
      obtain ⟨p', f', rfl, hp, hf⟩ := Value.eraseLayout_eq_resBorrow hw
      exact .resBorrow rfl hα hβ (ihp hp) (ihf hf)
  | resLoan heq hα hβ _ _ _ ihp ihc ihf =>
      intro w hw
      subst heq
      obtain ⟨p', c', f', rfl, hp, hc, hf⟩ := Value.eraseLayout_eq_resLoan hw
      exact .resLoan rfl hα hβ (ihp hp) (ihc hc) (ihf hf)
  | shrLoan heq hα _ ih =>
      intro w hw
      subst heq
      obtain ⟨τ', rfl, hτ⟩ := Value.eraseLayout_eq_shrLoan hw
      exact .shrLoan rfl hα (ih hτ)
  | box heq _ ih =>
      intro w hw
      subst heq
      obtain ⟨τ', rfl, hτ⟩ := Value.eraseLayout_eq_box hw
      exact .box rfl (ih hτ)
  | adt heq hd hlenα hlenτ hα _ ih =>
      intro w hw
      subst heq
      obtain ⟨ws, rfl, hws⟩ := Value.eraseLayout_eq_adt hw
      have hlen := List.length_eq_of_map_eraseLayout hws
      exact .adt rfl hd hlenα (by omega) hα
        fun j hj => ih j (by omega) (List.apply_getElem_eq_of_map_eq hws j hj (by omega))
  | cons heq _ ih =>
      intro w hw
      subst heq
      obtain ⟨τs', υs', rfl, hυs⟩ := Value.eraseLayout_eq_cons hw
      have hlen := List.length_eq_of_map_eraseLayout hυs
      exact .cons rfl fun k hk =>
        ih k (by omega) (List.apply_getElem_eq_of_map_eq hυs k hk (by omega))
  | fnPtr heq hfr _ _ hcl hC ihs ih =>
      intro w hw
      subst heq
      obtain ⟨τs', τ₀', rfl, hτs, hτ₀⟩ := Value.eraseLayout_eq_fnPtr hw
      have hlen := List.length_eq_of_map_eraseLayout hτs
      refine .fnPtrOld rfl ?_ (fun k hk => ihs k (by omega) ?_) (ih ?_) hcl hC
      · rwa [Value.lifetimes_eq_of_eraseLayout_eq hw]
      · exact Value.eraseLayout_openBody_congr _
          (List.apply_getElem_eq_of_map_eq hτs k hk (by omega))
      · exact Value.eraseLayout_openBody_congr _ hτ₀
  | bot heq =>
      intro w hw
      subst heq
      obtain ⟨τ', rfl⟩ := Value.eraseLayout_eq_bot hw
      exact .bot rfl

/-- `wf_variance` of a function pointer holds at every fresh choice of opening
    lifetimes. -/
theorem WfVariance.fnPtr_forall {D : DeclCtx} {p : Variance}
    {T_d : TypeDecl} {n : Nat} {C : List LftVarConstraint} {τs : List Value} {τ₀ : Value}
    (h : WfVariance D p T_d (.fnPtr n C τs τ₀)) {βs' : List Lifetime}
    (hfr' : Fresh n βs' (T_d.boundLifetimes ∪ (Value.fnPtr n C τs τ₀).lifetimes)) :
    (∀ k (hk : k < τs.length),
      WfVariance D p.reverse T_d (τs[k].openBody (βs'.map some))) ∧
    WfVariance D p T_d (τ₀.openBody (βs'.map some)) ∧
    LftVarConstraint.Closed (LftVarConstraint.openBody (βs'.map some) C) ∧
    (∀ c ∈ LftVarConstraint.openFree (βs'.map some) C,
      WfVarLft T_d c.shorter p.reverse ∧ WfVarLft T_d c.longer p) := by
  cases h with
  | @fnPtr _ _ _ _ _ _ _ βs heq hfr hτs hτ hcl hC =>
      injection heq with hn hC' hτs' hτ'
      subst hn hC' hτs' hτ'
      obtain ⟨ρ, hβ, hfix⟩ := hfr.exists_perm hfr'
      have hT : ∀ x ∈ T_d.boundLifetimes, ρ x = x := fun x hx =>
        hfix x (Finset.mem_union_left _ hx)
      obtain ⟨hlC, hlτs, hlτ⟩ := Value.lifetimes_fnPtr_components (n := n) (C := C)
        (τs := τs) (τ := τ₀)
      -- the permutation fixes the components up to their layout annotations
      have hval : ∀ v : Value, (∀ x ∈ v.lifetimes, x ∈ (Value.fnPtr n C τs τ₀).lifetimes) →
          (v.substLifetimes ρ).eraseLayout = v.eraseLayout := fun v hv =>
        Value.eraseLayout_substLifetimes_eq_self fun x hx =>
          hfix x (Finset.mem_union_right _ (hv x hx))
      have hopen : ∀ {q : Variance} (v : Value),
          (v.substLifetimes ρ).eraseLayout = v.eraseLayout →
          WfVariance D q T_d (v.openBody (βs.map some)) →
          WfVariance D q T_d (v.openBody (βs'.map some)) := by
        intro q v hv hw
        have := hw.substLifetimes ρ hT
        rw [Value.substLifetimes_openBody, hβ] at this
        exact this.of_eraseLayout_eq (Value.eraseLayout_openBody_congr _ hv.symm)
      refine ⟨fun k hk => hopen _ (hval _ (hlτs _ (List.getElem_mem hk))) (hτs k hk),
        hopen _ (hval _ hlτ) hτ, ?_, ?_⟩
      · have hCρ : LftVarConstraint.substLifetimes ρ C = C :=
          LftVarConstraint.substLifetimes_eq_self fun x hx =>
            hfix x (Finset.mem_union_right _ (hlC x hx))
        rw [← hβ, ← hCρ, ← LftVarConstraint.substLifetimes_openBody]
        intro c hc
        obtain ⟨c₀, hc₀, rfl⟩ := LftVarConstraint.mem_substLifetimes.mp hc
        exact ⟨LftVar.closedIn_map_rename.mpr (hcl c₀ hc₀).1,
          LftVar.closedIn_map_rename.mpr (hcl c₀ hc₀).2⟩
      · have hCρ : LftVarConstraint.substLifetimes ρ C = C :=
          LftVarConstraint.substLifetimes_eq_self fun x hx =>
            hfix x (Finset.mem_union_right _ (hlC x hx))
        rw [← hβ, ← hCρ, ← LftVarConstraint.substLifetimes_openFree]
        intro c hc
        obtain ⟨c₀, hc₀, rfl⟩ := LftOptConstraint.mem_substLifetimes.mp hc
        exact ⟨(hC c₀ hc₀).1.substLifetimes ρ hT, (hC c₀ hc₀).2.substLifetimes ρ hT⟩
  | _ => simp only [reduceCtorEq] at *

end BorrowCheck.BC

end
