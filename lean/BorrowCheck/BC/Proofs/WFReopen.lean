/-
  BorrowCheck.BC.Proofs.WFReopen — well-formedness does not depend on the
  lifetimes of a type, hence not on the lifetimes opening the binder of a
  function pointer.

  `Value.WellFormed` opens the binder of a function pointer with *arbitrary*
  lifetimes (`WellFormed-FnPtr`), which may clash with the lifetimes of the
  pointer. Compatibility ignores lifetimes, so a well-formed type is compatible
  with any renaming of its lifetimes (`Value.WellFormed.compat_substLifetimes`);
  hence well-formedness transfers between types with a common renaming
  (`Value.WellFormed.of_substLifetimes_eq`), in particular between two openings
  of the same binder (`Value.WellFormed.reopen`). Proof-only.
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
theorem Value.WellFormedLayout.compat_substLifetimes {D : DeclCtx} {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime) {τ : Value} (h : τ.WellFormedLayout D Δ) :
    Compat D τ (τ.substLifetimes σ) := by
  induction h with
  | lit h₀ => subst h₀; simp only [Value.substLifetimes]; exact .refl rfl
  | var h₀ _ => subst h₀; simp only [Value.substLifetimes]; exact .refl rfl
  | symbolic h₀ => subst h₀; simp only [Value.substLifetimes]; exact .refl rfl
  | tuple h₀ _ ih =>
    subst h₀
    simp only [Value.substLifetimes]
    exact .tuple rfl rfl (by simp) (fun i hi => by
      simpa only [List.getElem_map] using ih _ (List.getElem_mem hi))
  | adt h₀ _ _ _ _ ih =>
    subst h₀
    simp only [Value.substLifetimes, LftVar.map_map_ofOpt_rename]
    exact .adt rfl rfl (by simp) (by simp) (fun j hj => by
      simpa only [List.getElem_map] using ih _ (List.getElem_mem hj))
  | @cons v T n τs υs T_d h₀ _ hd hlenτ hn hlenυ hcomp _ ihτ ihυ =>
    subst h₀
    simp only [Value.substLifetimes]
    have hfl : (T_d.fieldTypes n T_d.emptyLftArgs τs).length = υs.length := by
      simp only [TypeDecl.fieldTypes, List.length_map]; exact hlenυ
    -- `cons T n τs υs ~ adt T ∅⃗ τs ~ adt T ∅⃗ σ(τs) ~ cons T n σ(τs) σ(υs)`
    have hl : Compat D (.cons T n τs υs) (.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) τs) :=
      .consAdt rfl rfl hd (by simp [TypeDecl.emptyLftArgs]) rfl (fun j _ => .refl rfl) hn rfl
        hfl.symm (fun k hk => (hcomp k (by omega) hk).symm)
    have hr : Compat D (.cons T n (τs.map (Value.substLifetimes σ)) (υs.map (Value.substLifetimes σ)))
        (.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) (τs.map (Value.substLifetimes σ))) := by
      have hf := TypeDecl.fieldTypes_substLifetimes (σ := σ)
        (rfl : T_d.fieldTypes n T_d.emptyLftArgs τs = _)
      rw [TypeDecl.emptyLftArgs_map] at hf
      refine .consAdt rfl rfl hd (by simp [TypeDecl.emptyLftArgs]) rfl (fun j _ => .refl rfl) hn
        hf (by simp only [List.length_map]; exact hfl.symm) (fun k hk => ?_)
      simp only [List.getElem_map]
      exact ((hcomp k (by simp at hk; omega) (by simpa using hk)).substLifetimes σ).symm
    have hm : Compat D (.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) τs)
        (.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) (τs.map (Value.substLifetimes σ))) :=
      .adt rfl rfl rfl (by simp) (fun j hj => by
        simpa only [List.getElem_map] using ihτ _ (List.getElem_mem hj))
    exact hl.trans (hm.trans hr.symm)
  | box h₀ _ ih =>
    subst h₀
    simp only [Value.substLifetimes]
    exact .box rfl rfl ih
  | mutBorrow h₀ _ _ _ ihp ihc =>
    subst h₀
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutBorrow rfl rfl ihp ihc
  | shrBorrow h₀ _ ih =>
    subst h₀
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrBorrow rfl rfl ih
  | mutLoan h₀ _ ih =>
    subst h₀
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .mutLoan rfl (Compat.mutLoan rfl ih.symm).symm
  | shrLoan h₀ _ ih =>
    subst h₀
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .shrLoan rfl (Compat.shrLoan rfl ih.symm).symm
  | resBorrow h₀ _ _ _ ihp ihf =>
    subst h₀
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    exact .resBorrow rfl (Compat.resBorrow rfl (.mutBorrow rfl rfl ihf.symm ihp.symm)).symm
  | resLoan h₀ hpc hpf _ _ _ ihp ihc ihf =>
    subst h₀
    simp only [Value.substLifetimes, LftVar.map_rename_bind]
    have hcf : Compat D _ _ := hpc.symm.trans hpf
    exact .resLoan rfl hpc hcf
      (Compat.resLoan rfl (hpc.substLifetimes σ) (hcf.substLifetimes σ) ihc.symm).symm
  | bot h₀ _ ih =>
    subst h₀
    simp only [Value.substLifetimes]
    exact .bot rfl (Compat.bot rfl ih.symm).symm
  | ifThenElse h₀ h01 _ _ ih₀ ih₁ =>
    subst h₀
    simp only [Value.substLifetimes]
    refine .ifThenElse rfl ?_ ?_
    · exact (Compat.ifThenElse rfl ih₀.symm ((h01.substLifetimes σ).symm.trans ih₀.symm)).symm
    · exact (Compat.ifThenElse rfl (ih₀.symm.trans h01) ih₁.symm).symm
  | @fnPtr v n C τs τ βs h₀ hlen hC _ _ ihs ih =>
    subst h₀
    rw [Value.substLifetimes_fnPtr]
    refine .fnPtr (γs := βs) (γs' := βs.map σ) rfl rfl hlen (by simpa using hlen) (by simp) hC
      ?_ (fun k hk => ?_) ?_
    · rw [← LftVarConstraint.substLifetimes_openBody, LftVarConstraint.closed_substLifetimes_iff]
      exact hC
    · simp only [List.getElem_map]
      rw [← Value.substLifetimes_openBody]
      exact ihs _ (List.getElem_mem hk)
    · rw [← Value.substLifetimes_openBody]
      exact ih

/-- Pointwise equality of two renamed lists. -/
private theorem List.map_eq_map_getElem {f : Value → Value} {xs ys : List Value}
    (h : xs.map f = ys.map f) :
    ∃ hlen : xs.length = ys.length, ∀ i (hi : i < xs.length), f xs[i] = f (ys[i]'(hlen ▸ hi)) := by
  have hlen : xs.length = ys.length := by simpa using congrArg List.length h
  refine ⟨hlen, fun i hi => ?_⟩
  have := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (hlen ▸ hi), Option.map_some, Option.some.injEq] at this
  exact this

/-- Membership in two renamed lists. -/
private theorem List.map_eq_map_mem {f : Value → Value} {xs ys : List Value}
    (h : xs.map f = ys.map f) {y : Value} (hy : y ∈ ys) : ∃ x ∈ xs, f x = f y := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hy
  obtain ⟨hlen, hpt⟩ := List.map_eq_map_getElem h.symm
  exact ⟨xs[i]'(hlen ▸ hi), List.getElem_mem _, (hpt i hi).symm⟩

/-- **Well-formed layouts transfer between two types with a common renaming.** -/
theorem Value.WellFormedLayout.of_substLifetimes_eq {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime) {v : Value} (h : v.WellFormedLayout D Δ) :
    ∀ {w : Value}, w.substLifetimes σ = v.substLifetimes σ → w.WellFormedLayout D Δ := by
  -- compatibility between two well-formed types only depends on their renamings
  have hC : ∀ {a b a' b' : Value}, Compat D a b → a.WellFormedLayout D Δ → b.WellFormedLayout D Δ →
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
    | lit l => simp only [Value.substLifetimes, Value.lit.injEq] at heq; subst heq; exact .lit rfl
    | _ => simp [Value.substLifetimes] at heq
  | var h₀ hmem =>
    subst h₀; intro w heq
    cases w with
    | var a => simp only [Value.substLifetimes, Value.var.injEq] at heq; subst heq; exact .var rfl hmem
    | _ => simp [Value.substLifetimes] at heq
  | symbolic h₀ =>
    subst h₀; intro w heq
    cases w with
    | symbolic s l =>
      simp only [Value.substLifetimes, Value.symbolic.injEq] at heq
      obtain ⟨rfl, rfl⟩ := heq
      exact .symbolic rfl
    | _ => simp [Value.substLifetimes] at heq
  | tuple h₀ _ ih =>
    subst h₀; intro w heq
    cases w with
    | tuple ws =>
      simp only [Value.substLifetimes, Value.tuple.injEq] at heq
      refine .tuple rfl (fun w hw => ?_)
      obtain ⟨x, hx, hfx⟩ := List.map_eq_map_mem heq.symm hw
      exact ih x hx hfx.symm
    | _ => simp [Value.substLifetimes] at heq
  | @adt v T αs τs T_d h₀ hd hα hτ _ ih =>
    subst h₀; intro w heq
    cases w with
    | adt T₁ αs' ws =>
      simp only [Value.substLifetimes, Value.adt.injEq] at heq
      obtain ⟨hT, hαs, hws⟩ := heq
      subst T₁
      have hlenα : αs'.length = αs.length := by simpa using congrArg List.length hαs
      refine Value.WellFormedLayout.adt_iff.mpr ⟨⟨T_d, hd, by omega, ?_⟩, fun w hw => ?_, fun a ha => ?_⟩
      · rw [hτ]; simpa using (congrArg List.length hws).symm
      · obtain ⟨x, hx, hfx⟩ := List.map_eq_map_mem hws.symm hw
        exact ih x hx hfx.symm
      · obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
        have := congrArg (fun l => l[i]?) hαs
        simp only [List.getElem?_map, List.getElem?_eq_getElem hi,
          List.getElem?_eq_getElem (by simpa [hlenα] using hi : i < (αs.map LftVar.ofOpt).length),
          Option.map_some, Option.some.injEq] at this
        exact hcl this (by simp)
    | _ => simp [Value.substLifetimes] at heq
  | @cons v T n τs υs T_d h₀ _ hd hlenτ hn hlenυ hcomp _ ihτ ihυ =>
    subst h₀; intro w heq
    cases w with
    | cons T₁ n₁ τs' υs' =>
      simp only [Value.substLifetimes, Value.cons.injEq] at heq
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
      have hadt : ∀ (xs : List Value), (∀ τ ∈ xs, τ.WellFormedLayout D Δ) →
          T_d.typeVars.length = xs.length →
          (Value.adt T (T_d.emptyLftArgs.map LftVar.ofOpt) xs).WellFormedLayout D Δ :=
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
    | _ => simp [Value.substLifetimes] at heq
  | box h₀ _ ih =>
    subst h₀; intro w heq
    cases w with
    | box x =>
      simp only [Value.substLifetimes, Value.box.injEq] at heq
      exact .box rfl (ih heq)
    | _ => simp [Value.substLifetimes] at heq
  | mutBorrow h₀ hpc hp hc ihp ihc =>
    subst h₀; intro w heq
    cases w with
    | mutBorrow a p c =>
      simp only [Value.substLifetimes, Value.mutBorrow.injEq] at heq
      obtain ⟨ha, hp', hc'⟩ := heq
      exact Value.WellFormedLayout.mutBorrow_iff.mpr ⟨hC hpc hp hc (ihp hp') (ihc hc') hp' hc',
        ihp hp', ihc hc', hcl ha (by simp)⟩
    | _ => simp [Value.substLifetimes] at heq
  | shrBorrow h₀ _ ih =>
    subst h₀; intro w heq
    cases w with
    | shrBorrow a x =>
      simp only [Value.substLifetimes, Value.shrBorrow.injEq] at heq
      exact Value.WellFormedLayout.shrBorrow_iff.mpr ⟨ih heq.2, hcl heq.1 (by simp)⟩
    | _ => simp [Value.substLifetimes] at heq
  | mutLoan h₀ _ ih =>
    subst h₀; intro w heq
    cases w with
    | mutLoan a x =>
      simp only [Value.substLifetimes, Value.mutLoan.injEq] at heq
      exact Value.WellFormedLayout.mutLoan_iff.mpr ⟨ih heq.2, hcl heq.1 (by simp)⟩
    | _ => simp [Value.substLifetimes] at heq
  | shrLoan h₀ _ ih =>
    subst h₀; intro w heq
    cases w with
    | shrLoan a x =>
      simp only [Value.substLifetimes, Value.shrLoan.injEq] at heq
      exact Value.WellFormedLayout.shrLoan_iff.mpr ⟨ih heq.2, hcl heq.1 (by simp)⟩
    | _ => simp [Value.substLifetimes] at heq
  | resBorrow h₀ hpf hp hf ihp ihf =>
    subst h₀; intro w heq
    cases w with
    | resBorrow a p b f =>
      simp only [Value.substLifetimes, Value.resBorrow.injEq] at heq
      obtain ⟨ha, hp', hb, hf'⟩ := heq
      exact Value.WellFormedLayout.resBorrow_iff.mpr ⟨hC hpf hp hf (ihp hp') (ihf hf') hp' hf',
        ihp hp', ihf hf', hcl ha (by simp), hcl hb (by simp)⟩
    | _ => simp [Value.substLifetimes] at heq
  | resLoan h₀ hpc hpf hp hc hf ihp ihc ihf =>
    subst h₀; intro w heq
    cases w with
    | resLoan a p c b f =>
      simp only [Value.substLifetimes, Value.resLoan.injEq] at heq
      obtain ⟨ha, hp', hc', hb, hf'⟩ := heq
      exact Value.WellFormedLayout.resLoan_iff.mpr ⟨hC hpc hp hc (ihp hp') (ihc hc') hp' hc',
        hC hpf hp hf (ihp hp') (ihf hf') hp' hf', ihp hp', ihc hc', ihf hf',
        hcl ha (by simp), hcl hb (by simp)⟩
    | _ => simp [Value.substLifetimes] at heq
  | bot h₀ _ ih =>
    subst h₀; intro w heq
    cases w with
    | bot x =>
      simp only [Value.substLifetimes, Value.bot.injEq] at heq
      exact .bot rfl (ih heq)
    | _ => simp [Value.substLifetimes] at heq
  | ifThenElse h₀ h01 h₀w h₁w ih₀ ih₁ =>
    subst h₀; intro w heq
    cases w with
    | ifThenElse s x y =>
      simp only [Value.substLifetimes, Value.ifThenElse.injEq] at heq
      obtain ⟨rfl, hx, hy⟩ := heq
      exact .ifThenElse rfl (hC h01 h₀w h₁w (ih₀ hx) (ih₁ hy) hx hy) (ih₀ hx) (ih₁ hy)
    | _ => simp [Value.substLifetimes] at heq
  | @fnPtr v n C τs τ βs h₀ hlen hClosed _ _ ihs ih =>
    subst h₀; intro w heq
    cases w with
    | fnPtr n' C' τs' τ' =>
      rw [Value.substLifetimes_fnPtr, Value.substLifetimes_fnPtr, Value.fnPtr.injEq] at heq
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
        exact ihs y hy (by rw [Value.substLifetimes_openBody, Value.substLifetimes_openBody, hfy])
      · exact ih (by rw [Value.substLifetimes_openBody, Value.substLifetimes_openBody, hτ])
    | _ => simp [Value.substLifetimes] at heq

/-- **Well-formed layouts do not depend on the lifetimes opening a binder.** -/
theorem Value.WellFormedLayout.reopen {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {τ : Value}
    {βs γs : List Lifetime} (hlen : βs.length = γs.length)
    (h : (τ.openBody (βs.map some)).WellFormedLayout D Δ) :
    (τ.openBody (γs.map some)).WellFormedLayout D Δ := by
  obtain ⟨c⟩ : Nonempty Lifetime := inferInstance
  refine h.of_substLifetimes_eq hD (fun _ => c) ?_
  rw [Value.substLifetimes_openBody, Value.substLifetimes_openBody]
  congr 2
  apply List.ext_getElem (by simp [hlen])
  intro i _ _
  simp

/-- The premises of `WellFormed-FnPtr` hold at every choice of opening
    lifetimes. -/
theorem Value.WellFormedLayout.fnPtr_at {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (h : (Value.fnPtr n C τs τ).WellFormedLayout D Δ) {γs : List Lifetime} (hγ : γs.length = n) :
    LftVarConstraint.Closed (LftVarConstraint.openBody (γs.map some) C) ∧
      (∀ τ' ∈ τs, (τ'.openBody (γs.map some)).WellFormedLayout D Δ) ∧
      (τ.openBody (γs.map some)).WellFormedLayout D Δ := by
  obtain ⟨βs, hlen, hC, hτs, hτ⟩ := Value.WellFormedLayout.fnPtr_iff.mp h
  have hl : βs.length = γs.length := by omega
  refine ⟨?_, fun τ' hτ' => (hτs τ' hτ').reopen hD hl, hτ.reopen hD hl⟩
  have := (LftVarConstraint.closed_openLft_congr (k := 0) (a := βs.map some)
    (a' := γs.map some) (by simp [hl]) C).mp hC
  exact this

/-- **A well-formed type is compatible with any renaming of its lifetimes.** -/
theorem Value.WellFormed.compat_substLifetimes {D : DeclCtx} {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime) {τ : Value} (h : τ.WellFormed D Δ) :
    Compat D τ (τ.substLifetimes σ) :=
  h.toLayout.compat_substLifetimes σ

/-- **Well-formedness transfers between two types with a common renaming.** -/
theorem Value.WellFormed.of_substLifetimes_eq {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx}
    (σ : Lifetime → Lifetime) {v : Value} (h : v.WellFormed D Δ) {w : Value}
    (heq : w.substLifetimes σ = v.substLifetimes σ) : w.WellFormed D Δ := by
  refine Value.WellFormed.iff_layout_CS.mpr ⟨h.toLayout.of_substLifetimes_eq hD σ heq, ?_⟩
  have h₁ := h.toCS.mapOpt _ (Option.map σ)
  rw [← Value.substLifetimes_eq_mapOpt, ← heq, Value.substLifetimes_eq_mapOpt] at h₁
  exact Value.WellFormedCS.of_mapOpt _ _ h₁

/-- **Well-formedness does not depend on the lifetimes opening a binder.** -/
theorem Value.WellFormed.reopen {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {τ : Value}
    {βs γs : List Lifetime} (hlen : βs.length = γs.length)
    (h : (τ.openBody (βs.map some)).WellFormed D Δ) :
    (τ.openBody (γs.map some)).WellFormed D Δ :=
  Value.WellFormed.iff_layout_CS.mpr
    ⟨h.toLayout.reopen hD hlen, Value.WellFormedCS.reopen hlen h.toCS⟩

/-- The premises of `WellFormed-FnPtr` hold at every choice of opening
    lifetimes. -/
theorem Value.WellFormed.fnPtr_at {D : DeclCtx} (hD : D.WellFormed) {Δ : TyVarCtx} {n : Nat}
    {C : List LftVarConstraint} {τs : List Value} {τ : Value}
    (h : (Value.fnPtr n C τs τ).WellFormed D Δ) {γs : List Lifetime} (hγ : γs.length = n) :
    LftVarConstraint.Closed (LftVarConstraint.openBody (γs.map some) C) ∧
      (∀ τ' ∈ τs, (τ'.openBody (γs.map some)).WellFormed D Δ) ∧
      (τ.openBody (γs.map some)).WellFormed D Δ := by
  obtain ⟨-, βs, hlen, hC, hτs, hτ⟩ := Value.WellFormed.fnPtr_iff.mp h
  have hl : βs.length = γs.length := by omega
  refine ⟨?_, fun τ' hτ' => (hτs τ' hτ').reopen hD hl, hτ.reopen hD hl⟩
  have := (LftVarConstraint.closed_openLft_congr (k := 0) (a := βs.map some)
    (a' := γs.map some) (by simp [hl]) C).mp hC
  exact this

end BorrowCheck.BC

end
