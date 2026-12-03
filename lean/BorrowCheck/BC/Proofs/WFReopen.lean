/-
  BorrowCheck.BC.Proofs.WFReopen — well-formedness does not depend on the
  lifetimes of a type, hence not on the lifetimes opening the binder of a
  function pointer.

  `Ty.WellFormed` opens the binder of a function pointer with *arbitrary*
  lifetimes (`WellFormed-FnPtr`), which may clash with the lifetimes of the
  pointer. Compatibility ignores lifetimes, so a well-formed type is compatible
  with any renaming of its lifetimes (`Ty.WellFormed.compat_substLifetimes`);
  hence well-formedness transfers between types with a common renaming
  (`Ty.WellFormed.of_substLifetimes_eq`), in particular between two openings
  of the same binder (`Ty.WellFormed.reopen`). Proof-only.
-/
module

public import BorrowCheck.BC.Proofs.SubtypingRename
public import BorrowCheck.BC.Proofs.SubstDecl

@[expose] public section

namespace BorrowCheck.BC

theorem TypeDecl.emptyLftArgs_map (T_d : TypeDecl) (σ : Lifetime → Lifetime) :
    T_d.emptyLftArgs.map (Option.map σ) = T_d.emptyLftArgs := by
  simp [TypeDecl.emptyLftArgs]

/-- **A well-formed layout is compatible with any renaming of its lifetimes.** -/
theorem Ty.WellFormedLayout.compat_substLifetimes {D : DeclCtx} {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime) {τ : Ty} (h : τ.WellFormedLayout D Δ) :
    Compat D τ (τ.substLifetimes σ) := by
  induction h with
  | lit h₀ => subst h₀; simp only [Ty.substLifetimes]; exact .refl
  | var h₀ _ => subst h₀; simp only [Ty.substLifetimes]; exact .refl
  | symbolic h₀ => subst h₀; simp only [Ty.substLifetimes]; exact .refl
  | tuple h₀ _ ih =>
    subst h₀
    simp only [Ty.substLifetimes]
    exact .tuple rfl rfl (by simp) (fun i hi => by
      simpa only [List.getElem_map] using ih _ (List.getElem_mem hi))
  | adt h₀ _ _ _ _ ih =>
    subst h₀
    simp only [Ty.substLifetimes, LftVar.map_map_ofOpt_rename]
    exact .adt rfl rfl (by simp) (by simp) (fun j hj => by
      simpa only [List.getElem_map] using ih _ (List.getElem_mem hj))
  | @cons v T n τs υs T_d h₀ _ hd hlenτ hn hlenυ hcomp _ ihτ ihυ =>
    subst h₀
    simp only [Ty.substLifetimes]
    have hfl : (T_d.fieldTypes n T_d.emptyLftArgs τs).length = υs.length := by
      simp only [TypeDecl.fieldTypes, Constructor.types, List.length_map]; exact hlenυ
    -- `cons T n τs υs ~ adt T ∅⃗ τs ~ adt T ∅⃗ σ(τs) ~ cons T n σ(τs) σ(υs)`
    have hl : Compat D (.cons T n τs υs) (.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) τs) :=
      .consAdtOld rfl rfl hd (by simp [TypeDecl.emptyLftArgs]) rfl (fun j _ => .refl) hn rfl
        hfl.symm (fun k hk => (hcomp k (by omega) hk).symm) hlenτ.symm
    have hr : Compat D (.cons T n (τs.map (Ty.substLifetimes σ)) (υs.map (Ty.substLifetimes σ)))
        (.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) (τs.map (Ty.substLifetimes σ))) := by
      have hf := TypeDecl.fieldTypes_substLifetimes (σ := σ)
        (rfl : T_d.fieldTypes n T_d.emptyLftArgs τs = _)
      rw [TypeDecl.emptyLftArgs_map] at hf
      refine .consAdtOld rfl rfl hd (by simp [TypeDecl.emptyLftArgs]) rfl (fun j _ => .refl) hn
        hf (by simp only [List.length_map]; exact hfl.symm) (fun k hk => ?_)
        (by simpa using hlenτ.symm)
      simp only [List.getElem_map]
      exact ((hcomp k (by simp at hk; omega) (by simpa using hk)).substLifetimes σ).symm
    have hm : Compat D (.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) τs)
        (.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) (τs.map (Ty.substLifetimes σ))) :=
      .adt rfl rfl rfl (by simp) (fun j hj => by
        simpa only [List.getElem_map] using ihτ _ (List.getElem_mem hj))
    exact hl.trans (hm.trans hr.symm)
  | box h₀ _ ih =>
    subst h₀
    simp only [Ty.substLifetimes]
    exact .box rfl rfl ih
  | mutBorrow h₀ _ _ _ ihp ihc =>
    subst h₀
    simp only [Ty.substLifetimes, LftVar.map_rename_bind]
    exact .mutBorrow rfl rfl ihp ihc
  | shrBorrow h₀ _ ih =>
    subst h₀
    simp only [Ty.substLifetimes, LftVar.map_rename_bind]
    exact .shrBorrow rfl rfl ih
  | mutLoan h₀ _ ih =>
    subst h₀
    simp only [Ty.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoan rfl (Compat.mutLoan rfl ih.symm).symm
  | shrLoan h₀ _ ih =>
    subst h₀
    simp only [Ty.substLifetimes, LftVar.map_rename_bind]
    exact .shrLoan rfl (Compat.shrLoan rfl ih.symm).symm
  | resBorrow h₀ _ _ _ ihp ihf =>
    subst h₀
    simp only [Ty.substLifetimes, LftVar.map_rename_bind]
    exact .resBorrow rfl (Compat.resBorrow rfl (.mutBorrow rfl rfl ihf.symm ihp.symm)).symm
  | resLoan h₀ hpc hpf _ _ _ ihp ihc ihf =>
    subst h₀
    simp only [Ty.substLifetimes, LftVar.map_rename_bind]
    have hcf : Compat D _ _ := hpc.symm.trans hpf
    exact .resLoan rfl hpc hcf
      (Compat.resLoan rfl (hpc.substLifetimes σ) (hcf.substLifetimes σ) ihc.symm).symm
  | bot h₀ _ ih =>
    subst h₀
    simp only [Ty.substLifetimes]
    exact .bot rfl (Compat.bot rfl ih.symm).symm
  | ifThenElse h₀ h01 _ _ ih₀ ih₁ =>
    subst h₀
    simp only [Ty.substLifetimes]
    refine .ifThenElse rfl ?_ ?_
    · exact (Compat.ifThenElse rfl ih₀.symm ((h01.substLifetimes σ).symm.trans ih₀.symm)).symm
    · exact (Compat.ifThenElse rfl (ih₀.symm.trans h01) ih₁.symm).symm
  | @fnPtr v n C τs τ βs h₀ hlen hC _ _ ihs ih =>
    subst h₀
    rw [Ty.substLifetimes_fnPtr]
    refine .fnPtr (γs := βs) (γs' := βs.map σ) rfl rfl hlen (by simpa using hlen) (by simp) hC
      ?_ (fun k hk => ?_) ?_
    · rw [← LftVarConstraint.substLifetimes_openBody, LftVarConstraint.closed_substLifetimes_iff]
      exact hC
    · simp only [List.getElem_map]
      rw [← Ty.substLifetimes_openBody]
      exact ihs _ (List.getElem_mem hk)
    · rw [← Ty.substLifetimes_openBody]
      exact ih
  | @variants v T τs V T_d h₀ _ hd hlenτ hV hne hlenυ hcomp _ ihτ _ =>
    subst h₀
    rw [Ty.substLifetimes_variants]
    have hl : Compat D (.variants T τs V) (.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) τs) :=
      .variantsAdt rfl rfl hd (by simp [TypeDecl.emptyLftArgs]) rfl hlenτ.symm (fun _ _ => .refl)
        hV.symm hne rfl (fun n υs hn => (hlenυ n υs hn).symm)
        (fun n υs hn k hk hk' => (hcomp n υs hn k hk hk').symm)
    have hr : Compat D (.variants T (τs.map (Ty.substLifetimes σ))
          (V.map (Option.map (List.map (Ty.substLifetimes σ)))))
        (.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) (τs.map (Ty.substLifetimes σ))) := by
      refine .variantsAdt rfl rfl hd (by simp [TypeDecl.emptyLftArgs]) rfl
        (by simpa using hlenτ.symm) (fun _ _ => .refl) (by simpa using hV.symm)
        (Variants.exists_ne_none_map_optMap hne) rfl ?_ ?_
      · intro n υs hn
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hn
        simpa using (hlenυ n υs₀ h₀).symm
      · intro n υs hn k hk hk'
        obtain ⟨υs₀, h₀, rfl⟩ := Variants.lookup_map_optMap_eq_some.mp hn
        simp only [List.getElem_map]
        rw [TypeDecl.subst_field_substLifetimes_empty hk']
        exact ((hcomp n υs₀ h₀ k (by simpa using hk) hk').substLifetimes σ).symm
    have hm : Compat D (.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) τs)
        (.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) (τs.map (Ty.substLifetimes σ))) :=
      .adt rfl rfl rfl (by simp) (fun j hj => by
        simpa only [List.getElem_map] using ihτ _ (List.getElem_mem hj))
    exact hl.trans (hm.trans hr.symm)

/-- Pointwise equality of two renamed lists. -/
private theorem List.map_eq_map_getElem {f : Ty → Ty} {xs ys : List Ty}
    (h : xs.map f = ys.map f) :
    ∃ hlen : xs.length = ys.length, ∀ i (hi : i < xs.length), f xs[i] = f (ys[i]'(hlen ▸ hi)) := by
  have hlen : xs.length = ys.length := by simpa using congrArg List.length h
  refine ⟨hlen, fun i hi => ?_⟩
  have := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (hlen ▸ hi), Option.map_some, Option.some.injEq] at this
  exact this

/-- Membership in two renamed lists. -/
private theorem List.map_eq_map_mem {f : Ty → Ty} {xs ys : List Ty}
    (h : xs.map f = ys.map f) {y : Ty} (hy : y ∈ ys) : ∃ x ∈ xs, f x = f y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  obtain ⟨hlen, hpt⟩ := List.map_eq_map_getElem h.symm
  exact ⟨xs[i]'(hlen ▸ hi), List.getElem_mem _, (hpt i hi).symm⟩

/-- **Well-formed layouts transfer between two types with a common renaming.** -/
theorem Ty.WellFormedLayout.of_substLifetimes_eq {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime) {v : Ty} (h : v.WellFormedLayout D Δ) :
    ∀ {w : Ty}, w.substLifetimes σ = v.substLifetimes σ → w.WellFormedLayout D Δ := by
  -- compatibility between two well-formed types only depends on their renamings
  have hC : ∀ {a b a' b' : Ty}, Compat D a b → a.WellFormedLayout D Δ → b.WellFormedLayout D Δ →
      a'.WellFormedLayout D Δ → b'.WellFormedLayout D Δ →
      a'.substLifetimes σ = a.substLifetimes σ → b'.substLifetimes σ = b.substLifetimes σ →
      Compat D a' b' := by
    intro a b a' b' hab _ _ ha' hb' hea heb
    have h₁ := ha'.compat_substLifetimes σ
    have h₂ := hb'.compat_substLifetimes σ
    rw [hea] at h₁
    rw [heb] at h₂
    exact h₁.trans ((hab.substLifetimes σ).trans h₂.symm)
  have hcl : ∀ {a b : Option LftVar}, a.map (LftVar.rename σ) = b.map (LftVar.rename σ) →
      LftVar.ClosedIn [] b → LftVar.ClosedIn [] a := fun heq hb => by
    rw [← LftVar.closedIn_map_rename (f := σ), heq, LftVar.closedIn_map_rename]
    exact hb
  induction h with
  | lit h₀ =>
    subst h₀; intro w heq
    cases w with
    | lit l => simp only [Ty.substLifetimes, Ty.lit.injEq] at heq; subst heq; exact .lit rfl
    | _ => simp [Ty.substLifetimes] at heq
  | var h₀ hmem =>
    subst h₀; intro w heq
    cases w with
    | var a => simp only [Ty.substLifetimes, Ty.var.injEq] at heq; subst heq; exact .var rfl hmem
    | _ => simp [Ty.substLifetimes] at heq
  | symbolic h₀ =>
    subst h₀; intro w heq
    cases w with
    | symbolic s l =>
      simp only [Ty.substLifetimes, Ty.symbolic.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact .symbolic rfl
    | _ => simp [Ty.substLifetimes] at heq
  | tuple h₀ _ ih =>
    subst h₀; intro w heq
    cases w with
    | tuple ws =>
      simp only [Ty.substLifetimes, Ty.tuple.injEq] at heq
      refine .tuple rfl (fun w hw => ?_)
      obtain ⟨x, hx, hfx⟩ := List.map_eq_map_mem heq.symm hw
      exact ih x hx hfx.symm
    | _ => simp [Ty.substLifetimes] at heq
  | @adt v T αs τs T_d h₀ hd hα hτ _ ih =>
    subst h₀; intro w heq
    cases w with
    | adt T₁ αs' ws =>
      simp only [Ty.substLifetimes, Ty.adt.injEq] at heq
      obtain ⟨hT, hαs, hws⟩ := heq
      subst T₁
      have hlenα : αs'.length = αs.length := by simpa using congrArg List.length hαs
      refine Ty.WellFormedLayout.adt_iff.mpr ⟨⟨T_d, hd, by omega, ?_⟩, fun w hw => ?_, fun a ha => ?_⟩
      · rw [hτ]; simpa using (congrArg List.length hws).symm
      · obtain ⟨x, hx, hfx⟩ := List.map_eq_map_mem hws.symm hw
        exact ih x hx hfx.symm
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
        have := congrArg (fun l => l[i]?) hαs
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem (by simpa [hlenα] using hi : i < (αs.map LftVar.ofOpt).length),
          Option.map_some, Option.some.injEq] at this
        exact hcl this (by simp)
    | _ => simp [Ty.substLifetimes] at heq
  | @cons v T n τs υs T_d h₀ _ hd hlenτ hn hlenυ hcomp _ ihτ ihυ =>
    subst h₀; intro w heq
    cases w with
    | cons T₁ n₁ τs' υs' =>
      simp only [Ty.substLifetimes, Ty.cons.injEq] at heq
      obtain ⟨hT, hnn, hτs, hυs⟩ := heq
      subst T₁ n₁
      obtain ⟨hlτ, hpτ⟩ := List.map_eq_map_getElem hτs
      obtain ⟨hlυ, hpυ⟩ := List.map_eq_map_getElem hυs
      have hwτ : ∀ τ ∈ τs', τ.WellFormedLayout D Δ := fun w hw => by
        obtain ⟨x, hx, hfx⟩ := List.map_eq_map_mem hτs.symm hw
        exact ihτ x hx hfx.symm
      have hwυ : ∀ υ ∈ υs', υ.WellFormedLayout D Δ := fun w hw => by
        obtain ⟨x, hx, hfx⟩ := List.map_eq_map_mem hυs.symm hw
        exact ihυ x hx hfx.symm
      have hwτ₀ : ∀ τ ∈ τs, τ.WellFormedLayout D Δ := ‹∀ τ ∈ τs, τ.WellFormedLayout D Δ›
      have hwυ₀ : ∀ υ ∈ υs, υ.WellFormedLayout D Δ := ‹∀ υ ∈ υs, υ.WellFormedLayout D Δ›
      have hadt : ∀ (xs : List Ty), (∀ τ ∈ xs, τ.WellFormedLayout D Δ) →
          T_d.typeVars.length = xs.length →
          (Ty.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) xs).WellFormedLayout D Δ :=
        fun xs hxs hlen => .adt rfl hd (by simp [TypeDecl.emptyLftArgs]) hlen hxs
      have hF := TypeDecl.fieldTypes_substLifetimes (σ := σ) (n := n)
        (rfl : T_d.fieldTypes n T_d.emptyLftArgs τs = _)
      have hF' := TypeDecl.fieldTypes_substLifetimes (σ := σ) (n := n)
        (rfl : T_d.fieldTypes n T_d.emptyLftArgs τs' = _)
      rw [TypeDecl.emptyLftArgs_map, hτs] at hF'
      rw [TypeDecl.emptyLftArgs_map] at hF
      rw [hF] at hF'
      obtain ⟨hlF, hpF⟩ := List.map_eq_map_getElem hF'
      refine .cons rfl hwτ hd (by omega) hn (by omega) (fun k hk hk' => ?_) hwυ
      have hk₀ : k < (T_d.fieldTypes n T_d.emptyLftArgs τs).length := by omega
      exact hC (hcomp k hk₀ (by omega))
        (TypeDecl.fieldTypes_wellFormedLayout hD hd (hadt τs hwτ₀ hlenτ) k hk₀)
        (hwυ₀ _ (List.getElem_mem _))
        (TypeDecl.fieldTypes_wellFormedLayout hD hd (hadt τs' hwτ (by omega)) k hk)
        (hwυ _ (List.getElem_mem _)) (hpF k hk₀).symm (hpυ k (by omega))
    | _ => simp [Ty.substLifetimes] at heq
  | box h₀ _ ih =>
    subst h₀; intro w heq
    cases w with
    | box x =>
      simp only [Ty.substLifetimes, Ty.box.injEq] at heq
      exact .box rfl (ih heq)
    | _ => simp [Ty.substLifetimes] at heq
  | mutBorrow h₀ hpc hp hc ihp ihc =>
    subst h₀; intro w heq
    cases w with
    | mutBorrow a p c =>
      simp only [Ty.substLifetimes, Ty.mutBorrow.injEq] at heq
      obtain ⟨ha, hp', hc'⟩ := heq
      exact Ty.WellFormedLayout.mutBorrow_iff.mpr ⟨hC hpc hp hc (ihp hp') (ihc hc') hp' hc',
        ihp hp', ihc hc', hcl ha (by simp)⟩
    | _ => simp [Ty.substLifetimes] at heq
  | shrBorrow h₀ _ ih =>
    subst h₀; intro w heq
    cases w with
    | shrBorrow a x =>
      simp only [Ty.substLifetimes, Ty.shrBorrow.injEq] at heq
      exact Ty.WellFormedLayout.shrBorrow_iff.mpr ⟨ih heq.2, hcl heq.1 (by simp)⟩
    | _ => simp [Ty.substLifetimes] at heq
  | mutLoan h₀ _ ih =>
    subst h₀; intro w heq
    cases w with
    | mutLoan a x =>
      simp only [Ty.substLifetimes, Ty.mutLoan.injEq] at heq
      exact Ty.WellFormedLayout.mutLoan_iff.mpr ⟨ih heq.2, hcl heq.1 (by simp)⟩
    | _ => simp [Ty.substLifetimes] at heq
  | shrLoan h₀ _ ih =>
    subst h₀; intro w heq
    cases w with
    | shrLoan a x =>
      simp only [Ty.substLifetimes, Ty.shrLoan.injEq] at heq
      exact Ty.WellFormedLayout.shrLoan_iff.mpr ⟨ih heq.2, hcl heq.1 (by simp)⟩
    | _ => simp [Ty.substLifetimes] at heq
  | resBorrow h₀ hpf hp hf ihp ihf =>
    subst h₀; intro w heq
    cases w with
    | resBorrow a p b f =>
      simp only [Ty.substLifetimes, Ty.resBorrow.injEq] at heq
      obtain ⟨ha, hp', hb, hf'⟩ := heq
      exact Ty.WellFormedLayout.resBorrow_iff.mpr ⟨hC hpf hp hf (ihp hp') (ihf hf') hp' hf',
        ihp hp', ihf hf', hcl ha (by simp), hcl hb (by simp)⟩
    | _ => simp [Ty.substLifetimes] at heq
  | resLoan h₀ hpc hpf hp hc hf ihp ihc ihf =>
    subst h₀; intro w heq
    cases w with
    | resLoan a p c b f =>
      simp only [Ty.substLifetimes, Ty.resLoan.injEq] at heq
      obtain ⟨ha, hp', hc', hb, hf'⟩ := heq
      exact Ty.WellFormedLayout.resLoan_iff.mpr ⟨hC hpc hp hc (ihp hp') (ihc hc') hp' hc',
        hC hpf hp hf (ihp hp') (ihf hf') hp' hf', ihp hp', ihc hc', ihf hf',
        hcl ha (by simp), hcl hb (by simp)⟩
    | _ => simp [Ty.substLifetimes] at heq
  | bot h₀ _ ih =>
    subst h₀; intro w heq
    cases w with
    | bot x =>
      simp only [Ty.substLifetimes, Ty.bot.injEq] at heq
      exact .bot rfl (ih heq)
    | _ => simp [Ty.substLifetimes] at heq
  | ifThenElse h₀ h01 h₀w h₁w ih₀ ih₁ =>
    subst h₀; intro w heq
    cases w with
    | ifThenElse s x y =>
      simp only [Ty.substLifetimes, Ty.ifThenElse.injEq] at heq
      obtain ⟨rfl, hx, hy⟩ := heq
      exact .ifThenElse rfl (hC h01 h₀w h₁w (ih₀ hx) (ih₁ hy) hx hy) (ih₀ hx) (ih₁ hy)
    | _ => simp [Ty.substLifetimes] at heq
  | @fnPtr v n C τs τ βs h₀ hlen hClosed _ _ ihs ih =>
    subst h₀; intro w heq
    cases w with
    | fnPtr n' C' τs' τ' =>
      rw [Ty.substLifetimes_fnPtr, Ty.substLifetimes_fnPtr, Ty.fnPtr.injEq] at heq
      obtain ⟨rfl, hCs, hτs, hτ⟩ := heq
      refine .fnPtr rfl hlen ?_ (fun x hx => ?_) ?_
      · rw [← LftVarConstraint.closed_substLifetimes_iff (f := σ),
          LftVarConstraint.substLifetimes_openBody]
        have hCs' : LftVarConstraint.substLifetimes σ C' = LftVarConstraint.substLifetimes σ C :=
          hCs
        rw [hCs', ← LftVarConstraint.substLifetimes_openBody,
          LftVarConstraint.closed_substLifetimes_iff]
        exact hClosed
      · obtain ⟨y, hy, hfy⟩ := List.map_eq_map_mem hτs.symm hx
        exact ihs y hy (by rw [Ty.substLifetimes_openBody, Ty.substLifetimes_openBody, hfy])
      · exact ih (by rw [Ty.substLifetimes_openBody, Ty.substLifetimes_openBody, hτ])
    | _ => simp [Ty.substLifetimes] at heq
  | @variants v T τs V T_d h₀ hwτ₀ hd hlenτ hV hne hlenυ hcomp hwυ₀ ihτ ihυ =>
    subst h₀; intro w heq
    cases w with
    | variants T₁ τs' V' =>
      rw [Ty.substLifetimes_variants, Ty.substLifetimes_variants, Ty.variants.injEq] at heq
      obtain ⟨hT, hτs, hVs⟩ := heq
      subst T₁
      have hlτ : τs'.length = τs.length := by simpa using congrArg List.length hτs
      have hlenV : V'.length = V.length := by simpa using congrArg List.length hVs
      have hwτ : ∀ τ ∈ τs', τ.WellFormedLayout D Δ := fun w hw => by
        obtain ⟨x, hx, hfx⟩ := List.map_eq_map_mem hτs.symm hw
        exact ihτ x hx hfx.symm
      have hwυ : ∀ υs', some υs' ∈ V' → ∀ υ ∈ υs', υ.WellFormedLayout D Δ := by
        intro υs' hυs' υ hυ
        obtain ⟨n, hn⟩ := Variants.exists_lookup_of_mem hυs'
        obtain ⟨υs, hυs₀, he⟩ := Variants.lookup_of_map_optMap_eq hVs.symm hn
        obtain ⟨x, hx, hfx⟩ := List.map_eq_map_mem he hυ
        exact ihυ υs (Variants.lookup_mem hυs₀) x hx hfx.symm
      have hadt : ∀ (xs : List Ty), (∀ τ ∈ xs, τ.WellFormedLayout D Δ) →
          T_d.typeVars.length = xs.length →
          (Ty.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) xs).WellFormedLayout D Δ :=
        fun xs hxs hlen => .adt rfl hd (by simp [TypeDecl.emptyLftArgs]) hlen hxs
      refine .variants rfl hwτ hd (by omega) (by omega)
        (Variants.exists_ne_none_of_map_eq hVs.symm hne) ?_ ?_ hwυ
      · intro n υs' hn
        obtain ⟨υs, hυs₀, he⟩ := Variants.lookup_of_map_optMap_eq hVs.symm hn
        rw [hlenυ n υs hυs₀]
        simpa using congrArg List.length he
      · intro n υs' hn k hk hk'
        obtain ⟨υs, hυs₀, he⟩ := Variants.lookup_of_map_optMap_eq hVs.symm hn
        obtain ⟨hlυ, hpυ⟩ := List.map_eq_map_getElem he
        have hk₀ : k < υs.length := by omega
        have hkf : k < (T_d.fieldTypes n T_d.emptyLftArgs τs).length := by
          simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
        have hkf' : k < (T_d.fieldTypes n T_d.emptyLftArgs τs').length := by
          simpa [TypeDecl.fieldTypes, Constructor.types] using hk'
        have hW := TypeDecl.fieldTypes_wellFormedLayout hD hd (hadt τs hwτ₀ hlenτ) k hkf
        have hW' := TypeDecl.fieldTypes_wellFormedLayout hD hd (hadt τs' hwτ (by omega)) k hkf'
        rw [TypeDecl.getElem_fieldTypes hkf hk'] at hW
        rw [TypeDecl.getElem_fieldTypes hkf' hk'] at hW'
        have hren : (Ty.subst (T_d.substParams T_d.emptyLftArgs τs')
              (T_d.ctor n).fields[k]).substLifetimes σ =
            (Ty.subst (T_d.substParams T_d.emptyLftArgs τs)
              (T_d.ctor n).fields[k]).substLifetimes σ := by
          rw [← TypeDecl.subst_field_substLifetimes_empty hk',
            ← TypeDecl.subst_field_substLifetimes_empty hk', hτs]
        exact hC (hcomp n υs hυs₀ k hk₀ hk') hW
          (hwυ₀ υs (Variants.lookup_mem hυs₀) _ (List.getElem_mem hk₀)) hW'
          (hwυ υs' (Variants.lookup_mem hn) _ (List.getElem_mem hk)) hren (hpυ k hk₀).symm
    | _ => simp [Ty.substLifetimes] at heq

/-- **Well-formed layouts do not depend on the lifetimes opening a binder.** -/
theorem Ty.WellFormedLayout.reopen {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {τ : Ty}
    {βs γs : List Lifetime} (hlen : βs.length = γs.length)
    (h : (τ.open (βs.map some)).WellFormedLayout D Δ) :
    (τ.open (γs.map some)).WellFormedLayout D Δ := by
  obtain ⟨c⟩ : Nonempty Lifetime := inferInstance
  refine h.of_substLifetimes_eq hD (fun _ => c) ?_
  rw [Ty.substLifetimes_openBody, Ty.substLifetimes_openBody]
  congr 2
  apply List.ext_getElem (by simp [hlen])
  intro i _ _
  simp

/-- The premises of `WellFormed-FnPtr` hold at every choice of opening
    lifetimes. -/
theorem Ty.WellFormedLayout.fnPtr_at {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Ty} {τ : Ty}
    (h : (Ty.fnPtr n C τs τ).WellFormedLayout D Δ) {γs : List Lifetime} (hγ : γs.length = n) :
    LftVarConstraint.Closed (LftVarConstraint.open (γs.map some) 0 C) ∧
      (∀ τ' ∈ τs, (τ'.open (γs.map some)).WellFormedLayout D Δ) ∧
      (τ.open (γs.map some)).WellFormedLayout D Δ := by
  obtain ⟨βs, hlen, hC, hτs, hτ⟩ := Ty.WellFormedLayout.fnPtr_iff.mp h
  have hl : βs.length = γs.length := by omega
  refine ⟨?_, fun τ' hτ' => (hτs τ' hτ').reopen hD hl, hτ.reopen hD hl⟩
  have := (LftVarConstraint.closed_openLft_congr (k := 0) (a := βs.map some)
    (a' := γs.map some) (by simp [hl]) C).mp hC
  exact this

/-- **A well-formed type is compatible with any renaming of its lifetimes.** -/
theorem Ty.WellFormed.compat_substLifetimes {D : DeclCtx} {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime) {τ : Ty} (h : τ.WellFormed D Δ) :
    Compat D τ (τ.substLifetimes σ) :=
  h.toLayout.compat_substLifetimes σ

/-- **Well-formedness transfers between two types with a common renaming.** -/
theorem Ty.WellFormed.of_substLifetimes_eq {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime) {v : Ty} (h : v.WellFormed D Δ) {w : Ty}
    (heq : w.substLifetimes σ = v.substLifetimes σ) : w.WellFormed D Δ :=
  (h.toLayout.of_substLifetimes_eq hD σ heq).toWF

/-- **Well-formedness does not depend on the lifetimes opening a binder.** -/
theorem Ty.WellFormed.reopen {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {τ : Ty}
    {βs γs : List Lifetime} (hlen : βs.length = γs.length)
    (h : (τ.open (βs.map some)).WellFormed D Δ) :
    (τ.open (γs.map some)).WellFormed D Δ :=
  (h.toLayout.reopen hD hlen).toWF

/-- The premises of `WellFormed-FnPtr` hold at every choice of opening
    lifetimes. -/
theorem Ty.WellFormed.fnPtr_at {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Ty} {τ : Ty}
    (h : (Ty.fnPtr n C τs τ).WellFormed D Δ) {γs : List Lifetime} (hγ : γs.length = n) :
    LftVarConstraint.Closed (LftVarConstraint.open (γs.map some) 0 C) ∧
      (∀ τ' ∈ τs, (τ'.open (γs.map some)).WellFormed D Δ) ∧
      (τ.open (γs.map some)).WellFormed D Δ := by
  obtain ⟨βs, hlen, hC, hτs, hτ⟩ := Ty.WellFormed.fnPtr_iff.mp h
  have hl : βs.length = γs.length := by omega
  refine ⟨?_, fun τ' hτ' => (hτs τ' hτ').reopen hD hl, hτ.reopen hD hl⟩
  have := (LftVarConstraint.closed_openLft_congr (k := 0) (a := βs.map some)
    (a' := γs.map some) (by simp [hl]) C).mp hC
  exact this

end BorrowCheck.BC

end
