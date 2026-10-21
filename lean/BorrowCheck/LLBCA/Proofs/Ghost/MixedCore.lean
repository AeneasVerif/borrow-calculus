module

public import BorrowCheck.LLBCA.Proofs.Ghost.MixedMeta

/-!
# The core comparison `⊢_ghost τ₀ ≤ˢ^fn τ` (RC-19)

Structural facts on `SharedSubtypeCore`: it contains `⊢_ghost ≤ˢ`, composes with it on the
right, and is preserved by every transformation of the comparison of `τ_m` with `τ` that keeps
the declaration and type-variable contexts (context weakening in particular).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- The core comparison is preserved by any transformation of its `⊢_ghost` part. -/
theorem SharedSubtypeCore.imp {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {τ₀ τ τ' : BC.Value} (h : SharedSubtypeCore D Δ Γ τ₀ τ)
    (f : ∀ {τ_m}, SharedSubtypeGhost D Δ Γ τ_m τ → SharedSubtypeGhost D Δ Γ' τ_m τ') :
    SharedSubtypeCore D Δ Γ' τ₀ τ' := by
  obtain ⟨τ_m, he, hc, hw, hs⟩ := h
  exact ⟨τ_m, he, hc, hw, f hs⟩

/-- `⊢_ghost τ₀ ≤ˢ τ` implies the core comparison for a well-formed `τ₀` (`τ_m = τ₀`). -/
theorem SharedSubtypeCore.of_ghost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ₀ τ : BC.Value} (h : SharedSubtypeGhost D Δ Γ τ₀ τ) (hw : τ₀.WellFormed D Δ.toBC) :
    SharedSubtypeCore D Δ Γ τ₀ τ :=
  ⟨τ₀, rfl, .refl rfl, hw, h⟩

/-- The core comparison composes with `⊢_ghost ≤ˢ` on the right. -/
theorem SharedSubtypeCore.transGhost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ₀ τ τ' : BC.Value} (h : SharedSubtypeCore D Δ Γ τ₀ τ)
    (h' : SharedSubtypeGhost D Δ Γ τ τ') : SharedSubtypeCore D Δ Γ τ₀ τ' :=
  h.imp fun hs => .transRule hs h'

/-- `SharedSubtypeCore.transGhost` under the name of the transitivity rule of `≤ˢ`. -/
theorem SharedSubtypeCore.transRule {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ₀ τ τ' : BC.Value} (h : SharedSubtypeCore D Δ Γ τ₀ τ)
    (h' : SharedSubtypeGhost D Δ Γ τ τ') : SharedSubtypeCore D Δ Γ τ₀ τ' :=
  h.transGhost h'

/-- Context weakening of the core comparison (`SharedSubtypeMixed.mono`). -/
theorem SharedSubtypeCore.mono {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {τ₀ τ : BC.Value} (h : SharedSubtypeCore D Δ Γ τ₀ τ)
    (hΓ : BC.Ctx.Le Γ.toLftCtx Γ'.toLftCtx)
    (hK : BC.Ctx.Le (Γ.toLftCtx.killSet Γ.ghosts) (Γ'.toLftCtx.killSet Γ'.ghosts)) :
    SharedSubtypeCore D Δ Γ' τ₀ τ :=
  h.imp fun hs => hs.mono hΓ hK

/-- The two sides of a core comparison are compatible. -/
theorem SharedSubtypeCore.toCompat {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ₀ τ : BC.Value} (h : SharedSubtypeCore D Δ Γ τ₀ τ) (hD : D.WellFormed) :
    BC.Compat D τ₀ τ := by
  obtain ⟨τ_m, -, hc, hwm, hs⟩ := h
  exact hc.trans (hs.wf_compat hD hwm)

/-- The upper side of a core comparison is well formed. -/
theorem SharedSubtypeCore.wf_fwd {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ₀ τ : BC.Value} (h : SharedSubtypeCore D Δ Γ τ₀ τ) (hD : D.WellFormed) :
    τ.WellFormed D Δ.toBC := by
  obtain ⟨τ_m, -, -, hwm, hs⟩ := h
  exact hs.wf_fwd hD hwm

/-- The two sides of a core comparison have the same shape. -/
theorem SharedSubtypeCore.toShape {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ₀ τ : BC.Value} (h : SharedSubtypeCore D Δ Γ τ₀ τ) : τ₀.shape = τ.shape := by
  obtain ⟨τ_m, -, hc, -, hs⟩ := h
  exact hc.toShape.trans hs.toShape

/-- Erasing the function-pointer types commutes with lifetime substitution. -/
theorem fnErase_substLifetimes (σ : BC.Lifetime → BC.Lifetime) :
    ∀ τ : BC.Value, fnErase (τ.substLifetimes σ) = (fnErase τ).substLifetimes σ
  | .lit _ | .var _ | .symbolic _ _ | .bot _ | .fnPtr _ _ _ _ => by
      simp only [BC.Value.substLifetimes, fnErase, List.map_nil]
  | .tuple τs => by
      simp only [BC.Value.substLifetimes, fnErase, List.map_map]
      congr 1
      exact List.map_congr_left fun τ _ => fnErase_substLifetimes σ τ
  | .mutBorrow α τ_p τ_c => by
      simp only [BC.Value.substLifetimes, fnErase, fnErase_substLifetimes σ τ_p,
        fnErase_substLifetimes σ τ_c]
  | .shrBorrow α τ => by
      simp only [BC.Value.substLifetimes, fnErase, fnErase_substLifetimes σ τ]
  | .mutLoan α τ => by
      simp only [BC.Value.substLifetimes, fnErase, fnErase_substLifetimes σ τ]
  | .shrLoan α τ => by
      simp only [BC.Value.substLifetimes, fnErase, fnErase_substLifetimes σ τ]
  | .resBorrow α τ_p β τ_f => by
      simp only [BC.Value.substLifetimes, fnErase, fnErase_substLifetimes σ τ_p,
        fnErase_substLifetimes σ τ_f]
  | .resLoan α τ_p τ_c β τ_f => by
      simp only [BC.Value.substLifetimes, fnErase, fnErase_substLifetimes σ τ_p,
        fnErase_substLifetimes σ τ_c, fnErase_substLifetimes σ τ_f]
  | .box τ => by simp only [BC.Value.substLifetimes, fnErase, fnErase_substLifetimes σ τ]
  | .adt T αs τs => by
      simp only [BC.Value.substLifetimes, fnErase, List.map_map]
      congr 1
      exact List.map_congr_left fun τ _ => fnErase_substLifetimes σ τ
  | .cons T n τs υs => by
      simp only [BC.Value.substLifetimes, fnErase, List.map_map]
      congr 1
      exact List.map_congr_left fun τ _ => fnErase_substLifetimes σ τ
  | .ifThenElse s τ₀ τ₁ => by
      simp only [BC.Value.substLifetimes, fnErase, fnErase_substLifetimes σ τ₀,
        fnErase_substLifetimes σ τ₁]

/-! ### Agreement outside the function-pointer types -/

/-- One witness per index of a list. -/
theorem exists_list_witness {β : Type} {n : Nat}
    {P : (i : Nat) → i < n → β → Prop} (h : ∀ i (hi : i < n), ∃ m, P i hi m) :
    ∃ ms : List β, ∃ hlen : ms.length = n, ∀ i (hi : i < ms.length), P i (hlen ▸ hi) ms[i] := by
  choose f hf using h
  exact ⟨List.ofFn (fun i : Fin n => f i i.2), by simp,
    fun i hi => by simpa only [List.getElem_ofFn] using hf i (by simpa using hi)⟩

theorem map_fnErase_eq {ms τs : List BC.Value} (hlen : ms.length = τs.length)
    (h : ∀ i (hi : i < ms.length), fnErase ms[i] = fnErase (τs[i]'(hlen ▸ hi))) :
    ms.map fnErase = τs.map fnErase := by
  apply List.ext_getElem (by simp [hlen])
  intro i h₁ _
  simp only [List.getElem_map]
  exact h i (by simpa using h₁)

theorem fnErase_inv_lit {l} {m : BC.Value}
    (h : fnErase (.lit l) = fnErase m) :
    m = .lit l := by
  cases m with
  | lit x0 =>
      simp only [fnErase, BC.Value.lit.injEq] at h
      subst h
      exact rfl
  | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow
  | resLoan | box | adt | cons | bot | fnPtr | symbolic | ifThenElse =>
      simp only [fnErase, reduceCtorEq] at h

theorem fnErase_inv_var {a} {m : BC.Value}
    (h : fnErase (.var a) = fnErase m) :
    m = .var a := by
  cases m with
  | var x0 =>
      simp only [fnErase, BC.Value.var.injEq] at h
      subst h
      exact rfl
  | lit | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow
  | resLoan | box | adt | cons | bot | fnPtr | symbolic | ifThenElse =>
      simp only [fnErase, reduceCtorEq] at h

theorem fnErase_inv_tuple {τs} {m : BC.Value}
    (h : fnErase (.tuple τs) = fnErase m) :
    ∃ τs', m = .tuple τs' ∧ τs.map fnErase = τs'.map fnErase := by
  cases m with
  | tuple x0 =>
      simp only [fnErase, BC.Value.tuple.injEq] at h
      exact ⟨_, rfl, h⟩
  | lit | var | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow
  | resLoan | box | adt | cons | bot | fnPtr | symbolic | ifThenElse =>
      simp only [fnErase, reduceCtorEq] at h

theorem fnErase_inv_mutBorrow {α} {τ_p} {τ_c} {m : BC.Value}
    (h : fnErase (.mutBorrow α τ_p τ_c) = fnErase m) :
    ∃ τ_p' τ_c', m = .mutBorrow α τ_p' τ_c' ∧ fnErase τ_p = fnErase τ_p' ∧
      fnErase τ_c = fnErase τ_c' := by
  cases m with
  | mutBorrow x0 x1 x2 =>
      simp only [fnErase, BC.Value.mutBorrow.injEq] at h
      obtain ⟨rfl, h1, h2⟩ := h
      exact ⟨_, _, rfl, h1, h2⟩
  | lit | var | tuple | shrBorrow | mutLoan | shrLoan | resBorrow
  | resLoan | box | adt | cons | bot | fnPtr | symbolic | ifThenElse =>
      simp only [fnErase, reduceCtorEq] at h

theorem fnErase_inv_shrBorrow {α} {τ} {m : BC.Value}
    (h : fnErase (.shrBorrow α τ) = fnErase m) :
    ∃ τ', m = .shrBorrow α τ' ∧ fnErase τ = fnErase τ' := by
  cases m with
  | shrBorrow x0 x1 =>
      simp only [fnErase, BC.Value.shrBorrow.injEq] at h
      obtain ⟨rfl, h1⟩ := h
      exact ⟨_, rfl, h1⟩
  | lit | var | tuple | mutBorrow | mutLoan | shrLoan | resBorrow
  | resLoan | box | adt | cons | bot | fnPtr | symbolic | ifThenElse =>
      simp only [fnErase, reduceCtorEq] at h

theorem fnErase_inv_mutLoan {α} {τ} {m : BC.Value}
    (h : fnErase (.mutLoan α τ) = fnErase m) :
    ∃ τ', m = .mutLoan α τ' ∧ fnErase τ = fnErase τ' := by
  cases m with
  | mutLoan x0 x1 =>
      simp only [fnErase, BC.Value.mutLoan.injEq] at h
      obtain ⟨rfl, h1⟩ := h
      exact ⟨_, rfl, h1⟩
  | lit | var | tuple | mutBorrow | shrBorrow | shrLoan | resBorrow
  | resLoan | box | adt | cons | bot | fnPtr | symbolic | ifThenElse =>
      simp only [fnErase, reduceCtorEq] at h

theorem fnErase_inv_shrLoan {α} {τ} {m : BC.Value}
    (h : fnErase (.shrLoan α τ) = fnErase m) :
    ∃ τ', m = .shrLoan α τ' ∧ fnErase τ = fnErase τ' := by
  cases m with
  | shrLoan x0 x1 =>
      simp only [fnErase, BC.Value.shrLoan.injEq] at h
      obtain ⟨rfl, h1⟩ := h
      exact ⟨_, rfl, h1⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | resBorrow
  | resLoan | box | adt | cons | bot | fnPtr | symbolic | ifThenElse =>
      simp only [fnErase, reduceCtorEq] at h

theorem fnErase_inv_resBorrow {α} {τ_p} {β} {τ_f} {m : BC.Value}
    (h : fnErase (.resBorrow α τ_p β τ_f) = fnErase m) :
    ∃ τ_p' τ_f', m = .resBorrow α τ_p' β τ_f' ∧ fnErase τ_p = fnErase τ_p' ∧
      fnErase τ_f = fnErase τ_f' := by
  cases m with
  | resBorrow x0 x1 x2 x3 =>
      simp only [fnErase, BC.Value.resBorrow.injEq] at h
      obtain ⟨rfl, h1, rfl, h3⟩ := h
      exact ⟨_, _, rfl, h1, h3⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan
  | resLoan | box | adt | cons | bot | fnPtr | symbolic | ifThenElse =>
      simp only [fnErase, reduceCtorEq] at h

theorem fnErase_inv_resLoan {α} {τ_p} {τ_c} {β} {τ_f} {m : BC.Value}
    (h : fnErase (.resLoan α τ_p τ_c β τ_f) = fnErase m) :
    ∃ τ_p' τ_c' τ_f', m = .resLoan α τ_p' τ_c' β τ_f' ∧ fnErase τ_p = fnErase τ_p' ∧
      fnErase τ_c = fnErase τ_c' ∧ fnErase τ_f = fnErase τ_f' := by
  cases m with
  | resLoan x0 x1 x2 x3 x4 =>
      simp only [fnErase, BC.Value.resLoan.injEq] at h
      obtain ⟨rfl, h1, h2, rfl, h4⟩ := h
      exact ⟨_, _, _, rfl, h1, h2, h4⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan
  | resBorrow | box | adt | cons | bot | fnPtr | symbolic | ifThenElse =>
      simp only [fnErase, reduceCtorEq] at h

theorem fnErase_inv_box {τ} {m : BC.Value}
    (h : fnErase (.box τ) = fnErase m) :
    ∃ τ', m = .box τ' ∧ fnErase τ = fnErase τ' := by
  cases m with
  | box x0 =>
      simp only [fnErase, BC.Value.box.injEq] at h
      exact ⟨_, rfl, h⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan
  | resBorrow | resLoan | adt | cons | bot | fnPtr | symbolic | ifThenElse =>
      simp only [fnErase, reduceCtorEq] at h

theorem fnErase_inv_adt {T} {αs} {τs} {m : BC.Value}
    (h : fnErase (.adt T αs τs) = fnErase m) :
    ∃ τs', m = .adt T αs τs' ∧ τs.map fnErase = τs'.map fnErase := by
  cases m with
  | adt x0 x1 x2 =>
      simp only [fnErase, BC.Value.adt.injEq] at h
      obtain ⟨rfl, rfl, h2⟩ := h
      exact ⟨_, rfl, h2⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan
  | resBorrow | resLoan | box | cons | bot | fnPtr | symbolic | ifThenElse =>
      simp only [fnErase, reduceCtorEq] at h

theorem fnErase_inv_cons {T} {n} {τs} {υs} {m : BC.Value}
    (h : fnErase (.cons T n τs υs) = fnErase m) :
    ∃ υs', m = .cons T n τs υs' ∧ υs.map fnErase = υs'.map fnErase := by
  cases m with
  | cons x0 x1 x2 x3 =>
      simp only [fnErase, BC.Value.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl, h3⟩ := h
      exact ⟨_, rfl, h3⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan
  | resBorrow | resLoan | box | adt | bot | fnPtr | symbolic | ifThenElse =>
      simp only [fnErase, reduceCtorEq] at h

theorem fnErase_inv_bot {τ} {m : BC.Value}
    (h : fnErase (.bot τ) = fnErase m) :
    m = .bot τ := by
  cases m with
  | bot x0 =>
      simp only [fnErase, BC.Value.bot.injEq] at h
      subst h
      exact rfl
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan
  | resBorrow | resLoan | box | adt | cons | fnPtr | symbolic | ifThenElse =>
      simp only [fnErase, reduceCtorEq] at h

theorem fnErase_inv_symbolic {s} {l} {m : BC.Value}
    (h : fnErase (.symbolic s l) = fnErase m) :
    m = .symbolic s l := by
  cases m with
  | symbolic x0 x1 =>
      simp only [fnErase, BC.Value.symbolic.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rfl
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan
  | resBorrow | resLoan | box | adt | cons | bot | fnPtr | ifThenElse =>
      simp only [fnErase, reduceCtorEq] at h

theorem fnErase_inv_ifThenElse {s} {τ₀} {τ₁} {m : BC.Value}
    (h : fnErase (.ifThenElse s τ₀ τ₁) = fnErase m) :
    ∃ τ₀' τ₁', m = .ifThenElse s τ₀' τ₁' ∧ fnErase τ₀ = fnErase τ₀' ∧ fnErase τ₁ = fnErase τ₁' := by
  cases m with
  | ifThenElse x0 x1 x2 =>
      simp only [fnErase, BC.Value.ifThenElse.injEq] at h
      obtain ⟨rfl, h1, h2⟩ := h
      exact ⟨_, _, rfl, h1, h2⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan
  | resBorrow | resLoan | box | adt | cons | bot | fnPtr | symbolic =>
      simp only [fnErase, reduceCtorEq] at h

theorem fnErase_inv_fnPtr {n : Nat} {C : List BC.LftVarConstraint} {τs : List BC.Value}
    {τ m : BC.Value} (h : fnErase (.fnPtr n C τs τ) = fnErase m) :
    ∃ n' C' τs' τ', m = .fnPtr n' C' τs' τ' := by
  cases m with
  | fnPtr x0 x1 x2 x3 => exact ⟨_, _, _, _, rfl⟩
  | lit | var | tuple | mutBorrow | shrBorrow | mutLoan | shrLoan
  | resBorrow | resLoan | box | adt | cons | bot | symbolic | ifThenElse =>
      simp only [fnErase, reduceCtorEq] at h


/-- Two lists agreeing outside their function-pointer types agree pointwise. -/
theorem map_fnErase_getElem {xs ys : List BC.Value} (h : xs.map fnErase = ys.map fnErase)
    (i : Nat) (hx : i < xs.length) (hy : i < ys.length) : fnErase xs[i] = fnErase ys[i] := by
  have := List.getElem_of_eq h (by simpa using hx)
  simpa only [List.getElem_map] using this

private theorem mirror_list {D : BC.DeclCtx} {Ξ : BC.LftCtx} {τs τs' ms : List BC.Value}
    (hlen : τs.length = τs'.length) (hms : τs.map fnErase = ms.map fnErase)
    (hm : BC.Values.LCv [] ms)
    (ih : ∀ i (hi : i < τs.length), ∀ {m : BC.Value}, fnErase τs[i] = fnErase m → m.LCv [] →
      ∃ m', m.EndLifetimes D Ξ m' ∧ fnErase (τs'[i]'(hlen ▸ hi)) = fnErase m') :
    ∃ ms' : List BC.Value, ∃ hl : ms.length = ms'.length,
      (∀ i (hi : i < ms.length), ms[i].EndLifetimes D Ξ (ms'[i]'(hl ▸ hi))) ∧
        τs'.map fnErase = ms'.map fnErase := by
  have hlm : ms.length = τs.length := by simpa using (congrArg List.length hms).symm
  obtain ⟨ms', hl', hms'⟩ := exists_list_witness (n := ms.length)
    (P := fun i hi m' => ms[i].EndLifetimes D Ξ m' ∧
      fnErase (τs'[i]'(by omega)) = fnErase m')
    (fun i hi => ih i (by omega) (map_fnErase_getElem hms i (by omega) hi)
      (BC.Values.LCv_iff.mp hm _ (List.getElem_mem hi)))
  refine ⟨ms', hl'.symm, fun i hi => (hms' i (by omega)).1, ?_⟩
  apply List.ext_getElem (by simp; omega)
  intro i h₁ h₂
  simp only [List.getElem_map]
  exact (hms' i (by simpa using h₂)).2

/-- **Endings are mirrored outside the function-pointer types** (RC-19): an ending of `a` is
    mirrored by an ending of every closed `m` agreeing with `a` outside its function-pointer
    types, and the two endings agree outside their function-pointer types. -/
theorem fnErase_endLifetimes_mirror {D : BC.DeclCtx} {Ξ : BC.LftCtx} {a a' : BC.Value}
    (h : a.EndLifetimes D Ξ a') :
    ∀ {m : BC.Value}, fnErase a = fnErase m → m.LCv [] →
      ∃ m', m.EndLifetimes D Ξ m' ∧ fnErase a' = fnErase m' := by
  induction h with
  | lit ha ha' =>
      intro m he _
      subst ha ha'
      obtain rfl := fnErase_inv_lit he
      exact ⟨_, .lit rfl rfl, rfl⟩
  | var ha ha' =>
      intro m he _
      subst ha ha'
      obtain rfl := fnErase_inv_var he
      exact ⟨_, .var rfl rfl, rfl⟩
  | @tuple Γ τ τ' τs τs' ha ha' hlen hs ih =>
      intro m he hm
      subst ha ha'
      obtain ⟨ms, rfl, hms⟩ := fnErase_inv_tuple he
      obtain ⟨ms', hl, hend, he'⟩ := mirror_list hlen hms hm ih
      exact ⟨_, .tuple rfl rfl hl hend, by simp only [fnErase, he']⟩
  | @adt Γ τ τ' T αs αs' τs τs' ha ha' hlenα hα hlen hs ih =>
      intro m he hm
      subst ha ha'
      obtain ⟨ms, rfl, hms⟩ := fnErase_inv_adt he
      obtain ⟨ms', hl, hend, he'⟩ := mirror_list hlen hms hm.2 ih
      exact ⟨_, .adt rfl rfl hlenα hα hl hend, by simp only [fnErase, he']⟩
  | @cons Γ τ τ' T n τs τs' υs υs' ha ha' hlenτ hcompat hlenυ hs ih =>
      intro m he hm
      subst ha ha'
      obtain ⟨ms, rfl, hms⟩ := fnErase_inv_cons he
      obtain ⟨ms', hl, hend, he'⟩ := mirror_list hlenυ hms hm ih
      exact ⟨_, .cons rfl rfl hlenτ hcompat hl hend, by simp only [fnErase, he']⟩
  | mutBorrowDead ha ha' hd hp hc ihp ihc =>
      intro m he hm
      subst ha ha'
      obtain ⟨p, c, rfl, hep, hec⟩ := fnErase_inv_mutBorrow he
      obtain ⟨p', hp', hep'⟩ := ihp hep hm.2.1
      obtain ⟨c', hc', hec'⟩ := ihc hec hm.2.2
      exact ⟨_, .mutBorrowDead rfl rfl hd hp' hc', by simp only [fnErase, hep', hec']⟩
  | mutBorrowLive ha ha' hl hp hc ihp ihc =>
      intro m he hm
      subst ha ha'
      obtain ⟨p, c, rfl, hep, hec⟩ := fnErase_inv_mutBorrow he
      obtain ⟨p', hp', hep'⟩ := ihp hep hm.2.1
      obtain ⟨c', hc', hec'⟩ := ihc hec hm.2.2
      exact ⟨_, .mutBorrowLive rfl rfl hl hp' hc', by simp only [fnErase, hep', hec']⟩
  | shrBorrowDead ha ha' hd h ih =>
      intro m he hm
      subst ha ha'
      obtain ⟨c, rfl, hec⟩ := fnErase_inv_shrBorrow he
      obtain ⟨c', hc', hec'⟩ := ih hec hm.2
      exact ⟨_, .shrBorrowDead rfl rfl hd hc', by simp only [fnErase, hec']⟩
  | shrBorrowLive ha ha' hl h ih =>
      intro m he hm
      subst ha ha'
      obtain ⟨c, rfl, hec⟩ := fnErase_inv_shrBorrow he
      obtain ⟨c', hc', hec'⟩ := ih hec hm.2
      exact ⟨_, .shrBorrowLive rfl rfl hl hc', by simp only [fnErase, hec']⟩
  | mutLoanDead ha ha' hd h ih =>
      intro m he hm
      subst ha ha'
      obtain ⟨c, rfl, hec⟩ := fnErase_inv_mutLoan he
      obtain ⟨c', hc', hec'⟩ := ih hec hm.2
      exact ⟨_, .mutLoanDead rfl rfl hd hc', by simp only [fnErase, hec']⟩
  | mutLoanLive ha ha' hl h ih =>
      intro m he hm
      subst ha ha'
      obtain ⟨c, rfl, hec⟩ := fnErase_inv_mutLoan he
      obtain ⟨c', hc', hec'⟩ := ih hec hm.2
      exact ⟨_, .mutLoanLive rfl rfl hl hc', by simp only [fnErase, hec']⟩
  | shrLoanDead ha ha' hd h ih =>
      intro m he hm
      subst ha ha'
      obtain ⟨c, rfl, hec⟩ := fnErase_inv_shrLoan he
      obtain ⟨c', hc', hec'⟩ := ih hec hm.2
      exact ⟨_, .shrLoanDead rfl rfl hd hc', by simp only [fnErase, hec']⟩
  | shrLoanLive ha ha' hl h ih =>
      intro m he hm
      subst ha ha'
      obtain ⟨c, rfl, hec⟩ := fnErase_inv_shrLoan he
      obtain ⟨c', hc', hec'⟩ := ih hec hm.2
      exact ⟨_, .shrLoanLive rfl rfl hl hc', by simp only [fnErase, hec']⟩
  | resBorrow ha ha' hα hβ hp hf ihp ihf =>
      intro m he hm
      subst ha ha'
      obtain ⟨p, f, rfl, hep, hef⟩ := fnErase_inv_resBorrow he
      obtain ⟨p', hp', hep'⟩ := ihp hep hm.2.1
      obtain ⟨f', hf', hef'⟩ := ihf hef hm.2.2.2
      exact ⟨_, .resBorrow rfl rfl hα hβ hp' hf', by simp only [fnErase, hep', hef']⟩
  | resLoan ha ha' hα hβ hp hc hf ihp ihc ihf =>
      intro m he hm
      subst ha ha'
      obtain ⟨p, c, f, rfl, hep, hec, hef⟩ := fnErase_inv_resLoan he
      obtain ⟨p', hp', hep'⟩ := ihp hep hm.2.1
      obtain ⟨c', hc', hec'⟩ := ihc hec hm.2.2.1
      obtain ⟨f', hf', hef'⟩ := ihf hef hm.2.2.2.2
      exact ⟨_, .resLoan rfl rfl hα hβ hp' hc' hf', by simp only [fnErase, hep', hec', hef']⟩
  | box ha ha' h ih =>
      intro m he hm
      subst ha ha'
      obtain ⟨c, rfl, hec⟩ := fnErase_inv_box he
      obtain ⟨c', hc', hec'⟩ := ih hec hm
      exact ⟨_, .box rfl rfl hc', by simp only [fnErase, hec']⟩
  | bot ha ha' hc =>
      intro m he _
      subst ha ha'
      obtain rfl := fnErase_inv_bot he
      exact ⟨_, .bot rfl rfl hc, by simp only [fnErase]⟩
  | @fnPtr Γ Γ' τ τ' τ₀ τ'₀ τ''₀ n C C' τs τs' τs'' βs ha ha' =>
      intro m he hm
      subst ha ha'
      obtain ⟨k, K, ρs, ρ, rfl⟩ := fnErase_inv_fnPtr he
      obtain ⟨m', hm'⟩ := BC.Value.exists_endLifetimes (D := D) Γ _ hm
      obtain ⟨K', ρe, ρ', rfl, -⟩ := hm'.fnPtr_inv
      exact ⟨_, hm', by simp only [fnErase]⟩
  | symbolic ha ha' =>
      intro m he _
      subst ha ha'
      obtain rfl := fnErase_inv_symbolic he
      exact ⟨_, .symbolic rfl rfl, rfl⟩
  | ifThenElse ha ha' h₀ h₁ ih₀ ih₁ =>
      intro m he hm
      subst ha ha'
      obtain ⟨c₀, c₁, rfl, he₀, he₁⟩ := fnErase_inv_ifThenElse he
      obtain ⟨c₀', hc₀', he₀'⟩ := ih₀ he₀ hm.1
      obtain ⟨c₁', hc₁', he₁'⟩ := ih₁ he₁ hm.2
      exact ⟨_, .ifThenElse rfl rfl hc₀' hc₁', by simp only [fnErase, he₀', he₁']⟩

end BorrowCheck.LLBCA

end
