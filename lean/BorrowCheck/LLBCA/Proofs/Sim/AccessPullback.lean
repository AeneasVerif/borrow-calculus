module

public import BorrowCheck.LLBCA.Proofs.Sim.ConstructorViewFrozen
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.SharedAccessHelpers
public import BorrowCheck.LLBCA.Proofs.Sim.WritePullback
public import BorrowCheck.LLBCA.Proofs.Sim.ConstructorRefinement

@[expose] public section

namespace BorrowCheck.BC

open LLBCA (BCValueAllFrozenDeep LftCtxWellFormed)

/-- An access through an equivalent expansion of the initial type. Its path
    belongs to that expansion, not to the current type's access. -/
def InitialAccess (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx)
    (τ₀ current : Value) (Q : Projs) (Pi_current : PathElems) (target : Value) : Prop :=
  ∃ expanded leaf Pi,
    SharedSubtype D Δ Γ expanded τ₀ ∧ SharedSubtype D Δ Γ τ₀ expanded ∧
    Access Γ expanded Q .immut leaf Pi ∧ SharedSubtype D Δ Γ leaf target ∧
    (∀ Γ', τ₀.AllValidLifetimes Γ' → expanded.AllValidLifetimes Γ') ∧
    (∀ Γ', BCValueAllFrozenDeep Γ' τ₀ → BCValueAllFrozenDeep Γ' expanded) ∧
    WriteRelated D Δ Γ expanded Pi current Pi_current ∧
    (τ₀.AllValidLifetimes Γ → ConstructorRefines D τ₀ expanded)

private theorem InitialAccess.refl
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ target : Value} {Q : Projs} {Pi : PathElems}
    (ha : Access Γ σ Q .immut target Pi) : InitialAccess D Δ Γ σ σ Q Pi target :=
  ⟨σ, target, Pi, .refl rfl, .refl rfl, ha, .refl rfl,
    fun Γ' h => (show σ.AllValidLifetimes Γ' from h),
    fun Γ' h => (show BCValueAllFrozenDeep Γ' σ from h), WriteRelated.refl σ Pi,
    by intro hl; exact ConstructorRefines.refl D σ⟩

private theorem InitialAccess.base
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {σ target : Value}
    (hs : SharedSubtype D Δ Γ σ target) : InitialAccess D Δ Γ σ target [] [] target :=
  ⟨σ, σ, [], .refl rfl, .refl rfl, .base rfl rfl rfl, hs,
    fun Γ' h => (show σ.AllValidLifetimes Γ' from h),
    fun Γ' h => (show BCValueAllFrozenDeep Γ' σ from h), WriteRelated.base σ target,
    by intro hl; exact ConstructorRefines.refl D σ⟩

private theorem InitialAccess.box
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ current target : Value} {Q : Projs} {Pi_current : PathElems}
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ (.box σ) (.box current) (.deref :: Q)
      (.deref :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw, hctor⟩ := h
  have hc (hal : (Value.box σ).AllValidLifetimes Γ) :
      ConstructorRefines D (.box σ) (.box e) := by
    rw [ConstructorRefines]
    exact hctor hal
  refine ⟨.box e, leaf, .deref :: Pi, .box rfl rfl hb, .box rfl rfl hr,
    .derefBox rfl rfl rfl ha, hs, hl, ?_, hw.box, hc⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact hf Γ' h

private theorem InitialAccess.mutBorrow
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ current target promise promise' : Value} {α : Lifetime} {β : Option Lifetime}
    {Q : Projs} {Pi_current : PathElems}
    (hle : LftGe Γ (some α) β) (hc : Compat D promise promise')
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ (.mutBorrow (some α) promise σ) (.mutBorrow β promise' current)
      (.deref :: Q) (.deref :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw, hctor⟩ := h
  have hctor' (hal : (Value.mutBorrow (some α) promise σ).AllValidLifetimes Γ) :
      ConstructorRefines D (.mutBorrow (some α) promise σ) (.mutBorrow (some α) promise e) := by
    rw [ConstructorRefines]
    exact ⟨rfl, rfl, hctor hal.2.2⟩
  refine ⟨.mutBorrow (some α) promise e, leaf, .deref :: Pi,
    .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hb,
    .mutBorrow rfl rfl (.refl rfl) (.refl rfl) hr,
    .derefMutBorrow rfl rfl rfl (.inr (.inl rfl)) ha, hs,
    fun Γ' h => ⟨h.1, h.2.1, hl Γ' h.2.2⟩, ?_, hw.mutBorrow hle hc, hctor'⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact ⟨h.1, h.2.1, hf Γ' h.2.2⟩

private theorem InitialAccess.shrBorrow
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ current target : Value} {α : Lifetime} {β : Option Lifetime}
    {Q : Projs} {Pi_current : PathElems} (hle : LftGe Γ (some α) β)
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ (.shrBorrow (some α) σ) (.shrBorrow β current)
      (.deref :: Q) (.deref :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw, hctor⟩ := h
  have hctor' (hal : (Value.shrBorrow (some α) σ).AllValidLifetimes Γ) :
      ConstructorRefines D (.shrBorrow (some α) σ) (.shrBorrow (some α) e) := by
    rw [ConstructorRefines]
    exact ⟨rfl, hctor hal.2⟩
  refine ⟨.shrBorrow (some α) e, leaf, .deref :: Pi,
    .shrBorrow rfl rfl (.refl rfl) hb, .shrBorrow rfl rfl (.refl rfl) hr,
    .derefSharedBorrow rfl rfl rfl (.inl rfl) ha, hs,
    fun Γ' h => ⟨h.1, hl Γ' h.2⟩, ?_, hw.shrBorrow hle, hctor'⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact ⟨h.1, hf Γ' h.2⟩

private theorem InitialAccess.mutLoan
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ current target : Value} {α : Option Lifetime} {Q : Projs} {Pi_current : PathElems}
    (hΓ : LftCtxWellFormed Γ) (hd : LftDead Γ α)
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ (.mutLoan α σ) current Q Pi_current target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw, hctor⟩ := h
  have hctor' (hal : (Value.mutLoan α σ).AllValidLifetimes Γ) :
      ConstructorRefines D (.mutLoan α σ) (.mutLoan α e) :=
    (hctor hal.2).mutLoan hΓ hd hal
  refine ⟨.mutLoan α e, leaf, .loan :: Pi,
    .mutLoan rfl rfl (.refl rfl) hb, .mutLoan rfl rfl (.refl rfl) hr,
    .enterMutableLoan rfl hd rfl rfl ha, hs,
    fun Γ' h => ⟨h.1, hl Γ' h.2⟩, ?_, hw.source_mutLoan hd, hctor'⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact ⟨h.1, hf Γ' h.2⟩

private theorem InitialAccess.shrLoan
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ current target : Value} {α : Option Lifetime} {Q : Projs} {Pi_current : PathElems}
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ (.shrLoan α σ) current Q Pi_current target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw, hctor⟩ := h
  have hctor' (hal : (Value.shrLoan α σ).AllValidLifetimes Γ) :
      ConstructorRefines D (.shrLoan α σ) (.shrLoan α e) := by
    rw [ConstructorRefines]
    exact ⟨rfl, hctor hal.2⟩
  refine ⟨.shrLoan α e, leaf, .loan :: Pi,
    .shrLoan rfl rfl hb, .shrLoan rfl rfl hr,
    .enterSharedLoan rfl (by decide) rfl rfl ha, hs,
    fun Γ' h => ⟨h.1, hl Γ' h.2⟩, ?_, hw.source_shrLoan, hctor'⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact ⟨h.1, hf Γ' h.2⟩

private theorem InitialAccess.target_mutLoan
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ current target : Value} {α : Option Lifetime} {Q : Projs} {Pi_current : PathElems}
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ σ (.mutLoan α current) Q (.loan :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw, hctor⟩ := h
  exact ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw.target_mutLoan, hctor⟩

private theorem InitialAccess.target_shrLoan
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ current target : Value} {α : Option Lifetime} {Q : Projs} {Pi_current : PathElems}
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ σ (.shrLoan α current) Q (.loan :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw, hctor⟩ := h
  exact ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw.target_shrLoan, hctor⟩

private theorem live_get {Γ : LftCtx} {vs : List Value}
    (h : Values.AllValidLifetimes Γ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].AllValidLifetimes Γ := by
  induction vs generalizing i with
  | nil => simp at hi
  | cons v vs ih =>
      cases i with
      | zero => exact h.1
      | succ i => exact ih h.2 i (by simpa using hi)

theorem Values.AllValidLifetimes.getElem {Γ : LftCtx} {vs : List Value}
    (h : Values.AllValidLifetimes Γ vs) (i : Nat) (hi : i < vs.length) :
    vs[i].AllValidLifetimes Γ := live_get h i hi

private theorem live_set {Γ : LftCtx} {vs : List Value} {v : Value}
    (h : Values.AllValidLifetimes Γ vs) (hv : v.AllValidLifetimes Γ) (i : Nat) :
    Values.AllValidLifetimes Γ (vs.set i v) := by
  induction vs generalizing i with
  | nil => trivial
  | cons w ws ih =>
      cases i with
      | zero => exact ⟨hv, h.2⟩
      | succ i => exact ⟨h.1, ih h.2 i⟩

private theorem frozen_set {Γ : LftCtx} {vs : List Value} {v : Value}
    (h : ∀ t ∈ vs, BCValueAllFrozenDeep Γ t) (hv : BCValueAllFrozenDeep Γ v)
    (i : Nat) : ∀ t ∈ vs.set i v, BCValueAllFrozenDeep Γ t := by
  induction vs generalizing i with
  | nil => simp
  | cons w ws ih =>
      cases i with
      | zero =>
          simpa only [List.set_cons_zero, List.forall_mem_cons] using
            And.intro hv (fun t ht => h t (List.mem_cons_of_mem _ ht))
      | succ i =>
          simpa only [List.set_cons_succ, List.forall_mem_cons] using
            And.intro (h w (List.mem_cons_self ..))
              (ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) i)

private theorem shared_set
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {vs : List Value}
    {i : Nat} {e : Value} (hi : i < vs.length)
    (hb : SharedSubtype D Δ Γ e vs[i]) (hr : SharedSubtype D Δ Γ vs[i] e) :
    (∀ j (hj : j < (vs.set i e).length),
      SharedSubtype D Δ Γ (vs.set i e)[j] (vs[j]'(by simpa using hj))) ∧
    (∀ j (hj : j < vs.length),
      SharedSubtype D Δ Γ vs[j] ((vs.set i e)[j]'(by simpa using hj))) := by
  constructor
  · intro j hj
    by_cases heq : j = i
    · subst j; simpa only [List.getElem_set_self] using hb
    · simp only [List.getElem_set, if_neg (Ne.symm heq)]
      exact .refl rfl
  · intro j hj
    by_cases heq : j = i
    · subst j; simpa only [List.getElem_set_self] using hr
    · simp only [List.getElem_set, if_neg (Ne.symm heq)]
      exact .refl rfl

private theorem InitialAccess.tuple
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {vs ws : List Value} {i : Nat} {target : Value} {Q : Projs} {Pi_current : PathElems}
    (hlen : vs.length = ws.length) (hi : i < vs.length)
    (hfields : ∀ j (hj : j < vs.length), SharedSubtype D Δ Γ vs[j] ws[j])
    (h : InitialAccess D Δ Γ vs[i] (ws[i]'(by omega)) Q Pi_current target) :
    InitialAccess D Δ Γ (.tuple vs) (.tuple ws) (.field i :: Q)
      (.field i :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw, hctor⟩ := h
  have hc (hal : (Value.tuple vs).AllValidLifetimes Γ) :
      ConstructorRefines D (.tuple vs) (.tuple (vs.set i e)) :=
    (hctor (live_get hal i hi)).tuple_set hi
  obtain ⟨hb', hr'⟩ := shared_set hi hb hr
  refine ⟨.tuple (vs.set i e), leaf, .field i :: Pi,
    .tuple rfl rfl (by simp) hb', .tuple rfl rfl (by simp) hr',
    .fieldTuple rfl (by simp [hi]) rfl rfl ha, hs,
    fun Γ' h => live_set h (hl Γ' (live_get h i hi)) i, ?_,
    hw.replace_tuple hlen hi hfields, hc⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact frozen_set h (hf Γ' (h _ (List.getElem_mem hi))) i

private theorem InitialAccess.cons
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T : String} {n i : Nat} {αs βs : List (Option Lifetime)}
    {τs σs vs ws : List Value} {target : Value} {Q : Projs} {Pi_current : PathElems}
    (hh : SharedSubtype D Δ Γ (.adt T αs τs) (.adt T βs σs))
    (hlen : vs.length = ws.length) (hi : i < vs.length)
    (hfields : ∀ j (hj : j < vs.length), SharedSubtype D Δ Γ vs[j] ws[j])
    (h : InitialAccess D Δ Γ vs[i] (ws[i]'(by omega)) Q Pi_current target) :
    InitialAccess D Δ Γ (.cons T n αs τs vs) (.cons T n βs σs ws)
      (.field i :: Q) (.field i :: Pi_current) target := by
  obtain ⟨e, leaf, Pi, hb, hr, ha, hs, hl, hf, hw, hctor⟩ := h
  have hc (hal : (Value.cons T n αs τs vs).AllValidLifetimes Γ) :
      ConstructorRefines D (.cons T n αs τs vs) (.cons T n αs τs (vs.set i e)) :=
    (hctor (live_get hal.2.2 i hi)).cons_set hi
  obtain ⟨hb', hr'⟩ := shared_set hi hb hr
  refine ⟨.cons T n αs τs (vs.set i e), leaf, .field i :: Pi,
    .cons rfl rfl (.refl rfl) (by simp) hb',
    .cons rfl rfl (.refl rfl) (by simp) hr',
    .fieldCons rfl (by simp [hi]) rfl rfl ha, hs,
    fun Γ' h => ⟨h.1, h.2.1, live_set h.2.2 (hl Γ' (live_get h.2.2 i hi)) i⟩, ?_,
    hw.replace_cons hh hlen hi hfields, hc⟩
  intro Γ' h
  simp only [BCValueAllFrozenDeep] at h ⊢
  exact ⟨h.1, h.2.1, frozen_set h.2.2 (hf Γ' (h.2.2 _ (List.getElem_mem hi))) i⟩

private theorem InitialAccess.equiv_source
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {σ source current target : Value} {Q : Projs} {Pi_current : PathElems}
    (hD : D.WellFormed) (hw : σ.WellFormed D Δ)
    (hb : SharedSubtype D Δ Γ σ source) (hr : SharedSubtype D Δ Γ source σ)
    (hl : ∀ Γ', source.AllValidLifetimes Γ' → σ.AllValidLifetimes Γ')
    (hf : ∀ Γ', BCValueAllFrozenDeep Γ' source → BCValueAllFrozenDeep Γ' σ)
    (hc : ConstructorRefines D source σ)
    (h : InitialAccess D Δ Γ σ current Q Pi_current target) :
    InitialAccess D Δ Γ source current Q Pi_current target := by
  obtain ⟨e, leaf, Pi, hb', hr', ha, hs, hl', hf', hwrite, hctor⟩ := h
  have hew := (hr'.wellFormed_iff hD).mp hw
  have hsource := (hb.wellFormed_iff hD).mp hw
  exact ⟨e, leaf, Pi, .trans hD hew hb' hb, .trans hD hsource hr hr', ha, hs,
    fun Γ' h => hl' Γ' (hl Γ' h), fun Γ' h => hf' Γ' (hf Γ' h), hwrite,
    fun hal => hc.trans (hctor (hl Γ hal))⟩

private theorem struct_equiv
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs : List (Option Lifetime)} {τs : List Value}
    (hT : D.HasTypeDecl T T_d) (hn : T_d.constructors.length = 1) :
    SharedSubtype D Δ Γ (.cons T 0 αs τs (T_d.fieldTypes 0 αs τs)) (.adt T αs τs) ∧
    SharedSubtype D Δ Γ (.adt T αs τs) (.cons T 0 αs τs (T_d.fieldTypes 0 αs τs)) := by
  exact ⟨.consAdt rfl rfl hT (.refl rfl) (by omega) rfl rfl
      (fun i hi => .refl rfl),
    .adtStruct rfl rfl hT hn (.refl rfl) rfl rfl (fun i hi => .refl rfl)⟩

private theorem InitialAccess.struct
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {T : String} {T_d : TypeDecl}
    {αs βs : List (Option Lifetime)} {τs σs ws : List Value} {i : Nat}
    {target : Value} {Q : Projs} {Pi_current : PathElems}
    (hD : D.WellFormed) (hT : D.HasTypeDecl T T_d) (hn : T_d.constructors.length = 1)
    (hw : (Value.adt T αs τs).WellFormed D Δ)
    (hh : SharedSubtype D Δ Γ (.adt T αs τs) (.adt T βs σs))
    (hlen : (T_d.fieldTypes 0 αs τs).length = ws.length)
    (hi : i < (T_d.fieldTypes 0 αs τs).length)
    (hfields : ∀ j (hj : j < (T_d.fieldTypes 0 αs τs).length),
      SharedSubtype D Δ Γ (T_d.fieldTypes 0 αs τs)[j] ws[j])
    (h : InitialAccess D Δ Γ (T_d.fieldTypes 0 αs τs)[i] (ws[i]'(by omega))
      Q Pi_current target) :
    InitialAccess D Δ Γ (.adt T αs τs) (.cons T 0 βs σs ws)
      (.field i :: Q) (.field i :: Pi_current) target := by
  obtain ⟨hb, hr⟩ := struct_equiv (Δ := Δ) (Γ := Γ) hT hn
  have hwe := (hr.wellFormed_iff hD).mp hw
  obtain ⟨hb', ht', hl⟩ :=
    (SharedSubtype.refl rfl).constructor_common_refinement
      (Γ := Γ) (c := 0) hD hT (by omega) hw
  exact (InitialAccess.cons hh hlen hi hfields h).equiv_source hD hwe hb hr hl
    (fun Γ' h => h.constructor hD hT (by omega) hw)
    (ConstructorRefines.fold hT (by omega))

private theorem InitialAccess.of_adt
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {source : Value}
    {T U : String} {αs βs : List (Option Lifetime)} {τs σs : List Value}
    {Q : Projs} {Pi : PathElems}
    (hs : SharedSubtype D Δ Γ source (.adt T αs τs))
    (ha : Access Γ (.adt T αs τs) Q .immut (.adt U βs σs) Pi) :
    InitialAccess D Δ Γ source (.adt T αs τs) Q Pi (.adt U βs σs) := by
  cases ha with
  | base hQ ht hPi => subst Q; subst Pi; rw [ht]; exact .base hs
  | derefBox hv hQ hPi ha | derefMutBorrow hv hQ hPi hk ha
  | derefSharedBorrow hv hQ hPi hk ha | enterMutableLoan hv hd hQ hPi ha
  | enterSharedLoan hv hk hQ hPi ha | fieldTuple hv hi hQ hPi ha
  | fieldCons hv hi hQ hPi ha => cases hv

/-- Pull an immutable ADT access back through initial-to-current shared
    subtyping. Folded structs expand at the INITIAL header's own arguments.
    The resulting initial-side path is constructed, not assumed equal to the
    current path; lifetime and deep-frozen support remain initial-relative.
    Paired writes at those two paths preserve every supplied shared bound
    between their replacement leaves. -/
theorem SharedSubtype.initial_access
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source current : Value} {Q : Projs} {Pi : PathElems}
    {T : String} {αs : List (Option Lifetime)} {τs : List Value}
    (hD : D.WellFormed) (hΓ : LftCtxWellFormed Γ)
    (hw : source.WellFormed D Δ) (hl : current.AllValidLifetimes Γ)
    (hs : SharedSubtype D Δ Γ source current)
    (ha : Access Γ current Q .immut (.adt T αs τs) Pi) :
    InitialAccess D Δ Γ source current Q Pi (.adt T αs τs) := by
  have hwhole := hs
  cases hs with
  | refl heq => subst source; exact .refl ha
  | box hv ht hs =>
      subst source
      subst current
      cases ha with
      | derefBox hv hQ hPi ha =>
          cases hv
          subst Q
          subst Pi
          simp only [Value.AllValidLifetimes] at hl
          exact (hs.initial_access hD hΓ (Value.WellFormed.box_iff.mp hw) hl ha).box
      | base hQ ht hPi => cases ht
      | derefMutBorrow hv hQ hPi hk ha | derefSharedBorrow hv hQ hPi hk ha
      | enterMutableLoan hv hd hQ hPi ha | enterSharedLoan hv hk hQ hPi ha
      | fieldTuple hv hi hQ hPi ha | fieldCons hv hi hQ hPi ha => cases hv
  | @mutBorrow _ _ _ α β promise promise' inner inner' hv ht hge hc hs =>
      subst source
      subst current
      cases ha with
      | derefMutBorrow hv hQ hPi hk ha =>
          cases hv
          subst Q
          subst Pi
          cases α with
          | none => exact (hΓ.not_le_none hl.1 hge).elim
          | some a =>
              exact (hs.initial_access hD hΓ
                (Value.WellFormed.mutBorrow_iff.mp hw).2.2 hl.2.2 ha).mutBorrow hge hc
      | base hQ ht hPi => cases ht
      | derefBox hv hQ hPi ha | derefSharedBorrow hv hQ hPi hk ha
      | enterMutableLoan hv hd hQ hPi ha | enterSharedLoan hv hk hQ hPi ha
      | fieldTuple hv hi hQ hPi ha | fieldCons hv hi hQ hPi ha => cases hv
  | @shrBorrow _ _ _ α β inner inner' hv ht hge hs =>
      subst source
      subst current
      cases ha with
      | derefSharedBorrow hv hQ hPi hk ha =>
          cases hv
          subst Q
          subst Pi
          cases α with
          | none => exact (hΓ.not_le_none hl.1 hge).elim
          | some a =>
              exact (hs.initial_access hD hΓ
                (Value.WellFormed.shrBorrow_iff.mp hw) hl.2 ha).shrBorrow hge
      | base hQ ht hPi => cases ht
      | derefBox hv hQ hPi ha | derefMutBorrow hv hQ hPi hk ha
      | enterMutableLoan hv hd hQ hPi ha | enterSharedLoan hv hk hQ hPi ha
      | fieldTuple hv hi hQ hPi ha | fieldCons hv hi hQ hPi ha => cases hv
  | mutLoan hv ht hle hs =>
      subst source
      subst current
      cases ha with
      | enterMutableLoan hv hd hQ hPi ha =>
          cases hv
          subst Q
          subst Pi
          exact ((hs.initial_access hD hΓ
            (Value.WellFormed.mutLoan_iff.mp hw) hl.2 ha).mutLoan
              hΓ (.leDead hd hle)).target_mutLoan
      | base hQ ht hPi => cases ht
      | derefBox hv hQ hPi ha | derefMutBorrow hv hQ hPi hk ha
      | derefSharedBorrow hv hQ hPi hk ha | enterSharedLoan hv hk hQ hPi ha
      | fieldTuple hv hi hQ hPi ha | fieldCons hv hi hQ hPi ha => cases hv
  | shrLoan hv ht hs =>
      subst source
      subst current
      cases ha with
      | enterSharedLoan hv hk hQ hPi ha =>
          cases hv
          subst Q
          subst Pi
          exact ((hs.initial_access hD hΓ
            (Value.WellFormed.shrLoan_iff.mp hw) hl.2 ha).shrLoan).target_shrLoan
      | base hQ ht hPi => cases ht
      | derefBox hv hQ hPi ha | derefMutBorrow hv hQ hPi hk ha
      | derefSharedBorrow hv hQ hPi hk ha | enterMutableLoan hv hd hQ hPi ha
      | fieldTuple hv hi hQ hPi ha | fieldCons hv hi hQ hPi ha => cases hv
  | mutLoanDeadLeft hv ht hd hs =>
      subst source
      subst current
      exact (hs.initial_access hD hΓ
        (Value.WellFormed.mutLoan_iff.mp hw) hl ha).mutLoan hΓ hd
  | shrLoanLeft hv ht hs =>
      subst source
      subst current
      exact (hs.initial_access hD hΓ (Value.WellFormed.shrLoan_iff.mp hw) hl ha).shrLoan
  | mutLoanRight hv ht hs =>
      subst source
      subst current
      cases ha with
      | enterMutableLoan hv hd hQ hPi ha =>
          cases hv
          subst Q
          subst Pi
          exact ((hs.mono (Ctx.Le.kill_dead hd)).initial_access hD hΓ hw hl.2 ha).target_mutLoan
      | base hQ ht hPi => cases ht
      | derefBox hv hQ hPi ha | derefMutBorrow hv hQ hPi hk ha
      | derefSharedBorrow hv hQ hPi hk ha | enterSharedLoan hv hk hQ hPi ha
      | fieldTuple hv hi hQ hPi ha | fieldCons hv hi hQ hPi ha => cases hv
  | shrLoanRight hv ht hs =>
      subst source
      subst current
      cases ha with
      | enterSharedLoan hv hk hQ hPi ha =>
          cases hv
          subst Q
          subst Pi
          exact (hs.initial_access hD hΓ hw hl.2 ha).target_shrLoan
      | base hQ ht hPi => cases ht
      | derefBox hv hQ hPi ha | derefMutBorrow hv hQ hPi hk ha
      | derefSharedBorrow hv hQ hPi hk ha | enterMutableLoan hv hd hQ hPi ha
      | fieldTuple hv hi hQ hPi ha | fieldCons hv hi hQ hPi ha => cases hv
  | adt hv ht hd hla hα hlt hτ | consAdt hv ht hd hh hn hf hlen hfields =>
      subst source
      subst current
      exact .of_adt hwhole ha
  | @tuple _ _ _ vs ws hv ht hlen hfields =>
      subst source
      subst current
      cases ha with
      | fieldTuple hv hget hQ hPi ha =>
          cases hv
          subst Q
          subst Pi
          obtain ⟨hi', heq⟩ := List.getElem?_eq_some_iff.mp hget
          have hi := hi'
          rw [← hlen] at hi
          rw [← heq] at ha
          have hsub := hfields _ hi
          have hfw := (Value.WellFormed.tuple_iff.mp hw) _ (List.getElem_mem hi)
          exact (hsub.initial_access hD hΓ hfw (live_get hl _ hi') ha).tuple hlen hi hfields
      | base hQ ht hPi => cases ht
      | derefBox hv hQ hPi ha | derefMutBorrow hv hQ hPi hk ha
      | derefSharedBorrow hv hQ hPi hk ha | enterMutableLoan hv hd hQ hPi ha
      | enterSharedLoan hv hk hQ hPi ha | fieldCons hv hi hQ hPi ha => cases hv
  | @cons _ _ _ U n βs βs' υs υs' vs ws hv ht hh hlen hfields =>
      subst source
      subst current
      cases ha with
      | fieldCons hv hget hQ hPi ha =>
          cases hv
          subst Q
          subst Pi
          obtain ⟨hi', heq⟩ := List.getElem?_eq_some_iff.mp hget
          have hi := hi'
          rw [← hlen] at hi
          rw [← heq] at ha
          have hsub := hfields _ hi
          have hfw := (Value.WellFormed.cons_iff.mp hw).2.2 _ (List.getElem_mem hi)
          exact (hsub.initial_access hD hΓ hfw (live_get hl.2.2 _ hi') ha).cons hh hlen hi hfields
      | base hQ ht hPi => cases ht
      | derefBox hv hQ hPi ha | derefMutBorrow hv hQ hPi hk ha
      | derefSharedBorrow hv hQ hPi hk ha | enterMutableLoan hv hd hQ hPi ha
      | enterSharedLoan hv hk hQ hPi ha | fieldTuple hv hi hQ hPi ha => cases hv
  | @adtStruct _ _ _ U T_d βs βs' υs υs' ws vs hv ht hd hn hh hf hlen hfields =>
      subst source
      subst current
      subst vs
      cases ha with
      | fieldCons hv hget hQ hPi ha =>
          cases hv
          subst Q
          subst Pi
          obtain ⟨hi', heq⟩ := List.getElem?_eq_some_iff.mp hget
          have hi := hi'
          rw [← hlen] at hi
          rw [← heq] at ha
          obtain ⟨hb, hr⟩ := struct_equiv (Δ := Δ) (Γ := Γ) hd hn
          have hwe := (hr.wellFormed_iff hD).mp hw
          have hfw := (Value.WellFormed.cons_iff.mp hwe).2.2 _ (List.getElem_mem hi)
          have hsub := hfields _ hi
          exact (hsub.initial_access hD hΓ hfw (live_get hl.2.2 _ hi') ha).struct
            hD hd hn hw hh hlen hi hfields
      | base hQ ht hPi => cases ht
      | derefBox hv hQ hPi ha | derefMutBorrow hv hQ hPi hk ha
      | derefSharedBorrow hv hQ hPi hk ha | enterMutableLoan hv hd hQ hPi ha
      | enterSharedLoan hv hk hQ hPi ha | fieldTuple hv hi hQ hPi ha => cases hv
  | bot hv ht hc =>
      subst current
      cases ha with
      | base hQ ht hPi => cases ht
      | derefBox hv hQ hPi ha | derefMutBorrow hv hQ hPi hk ha
      | derefSharedBorrow hv hQ hPi hk ha | enterMutableLoan hv hd hQ hPi ha
      | enterSharedLoan hv hk hQ hPi ha | fieldTuple hv hi hQ hPi ha
      | fieldCons hv hi hQ hPi ha => cases hv
  | mutBorrowDeadRight ht hd hc =>
      subst current
      cases ha with
      | derefMutBorrow hv hQ hPi hk ha =>
          cases hv
          exact (hΓ.not_live_of_dead hd hl.1).elim
      | base hQ ht hPi => cases ht
      | derefBox hv hQ hPi ha | derefSharedBorrow hv hQ hPi hk ha
      | enterMutableLoan hv hd hQ hPi ha | enterSharedLoan hv hk hQ hPi ha
      | fieldTuple hv hi hQ hPi ha | fieldCons hv hi hQ hPi ha => cases hv
  | shrBorrowDeadRight ht hd hc =>
      subst current
      cases ha with
      | derefSharedBorrow hv hQ hPi hk ha =>
          cases hv
          exact (hΓ.not_live_of_dead hd hl.1).elim
      | base hQ ht hPi => cases ht
      | derefBox hv hQ hPi ha | derefMutBorrow hv hQ hPi hk ha
      | enterMutableLoan hv hd hQ hPi ha | enterSharedLoan hv hk hQ hPi ha
      | fieldTuple hv hi hQ hPi ha | fieldCons hv hi hQ hPi ha => cases hv
termination_by (Q.length, sizeOf source + sizeOf current)
decreasing_by
  all_goals
    remove_invImage_assumptions
    subst_vars
    simp_wf
    omega

/-- Lift the replacement's initial-relative lifetime and deep-frozen support
    through the selected physical write, independently of the access context. -/
theorem Access.write_initial_support
    {Γ : LftCtx} {source old new out : Value} {Q : Projs} {Pi : PathElems} {k : Capa}
    (ha : Access Γ source Q k old Pi) (hw : Write source Pi new out)
    (hl : ∀ Γ', old.AllValidLifetimes Γ' → new.AllValidLifetimes Γ')
    (hf : ∀ Γ', BCValueAllFrozenDeep Γ' old → BCValueAllFrozenDeep Γ' new) :
    (∀ Γ', source.AllValidLifetimes Γ' → out.AllValidLifetimes Γ') ∧
    (∀ Γ', BCValueAllFrozenDeep Γ' source → BCValueAllFrozenDeep Γ' out) := by
  induction ha generalizing out with
  | base hQ ht hPi =>
      subst ht
      subst hPi
      rw [hw.nil_inv]
      exact ⟨hl, hf⟩
  | derefBox hv hQ hPi ha ih =>
      subst hv
      subst hPi
      obtain ⟨inner, rfl, hwrite⟩ := hw.cons_inv
      obtain ⟨hl', hf'⟩ := ih hwrite hl hf
      refine ⟨hl', ?_⟩
      intro Γ' h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact hf' Γ' h
  | derefMutBorrow hv hQ hPi hk ha ih =>
      subst hv
      subst hPi
      obtain ⟨inner, rfl, hwrite⟩ := hw.cons_inv
      obtain ⟨hl', hf'⟩ := ih hwrite hl hf
      refine ⟨fun Γ' h => ⟨h.1, h.2.1, hl' Γ' h.2.2⟩, ?_⟩
      intro Γ' h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨h.1, h.2.1, hf' Γ' h.2.2⟩
  | derefSharedBorrow hv hQ hPi hk ha ih
  | enterMutableLoan hv hd hQ hPi ha ih | enterSharedLoan hv hk hQ hPi ha ih =>
      subst hv
      subst hPi
      obtain ⟨inner, rfl, hwrite⟩ := hw.cons_inv
      obtain ⟨hl', hf'⟩ := ih hwrite hl hf
      refine ⟨fun Γ' h => ⟨h.1, hl' Γ' h.2⟩, ?_⟩
      intro Γ' h
      simp only [BCValueAllFrozenDeep] at h ⊢
      exact ⟨h.1, hf' Γ' h.2⟩
  | @fieldTuple source old leaf vs i Q P Pi R k hv hget hQ hPi ha ih =>
      subst hv
      subst hPi
      obtain ⟨old', inner, hget', rfl, hwrite⟩ := hw.cons_inv
      have heq := Option.some.inj (hget.symm.trans hget')
      subst old'
      obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp hget
      obtain ⟨hl', hf'⟩ := ih hwrite hl hf
      constructor
      · intro Γ' h
        have hchild := live_get h i hi
        rw [heq] at hchild
        exact live_set h (hl' Γ' hchild) i
      · intro Γ' h
        simp only [BCValueAllFrozenDeep] at h ⊢
        have hchild := h _ (List.getElem_mem hi)
        rw [heq] at hchild
        exact frozen_set h (hf' Γ' hchild) i
  | @fieldCons source leaf old T n αs τs vs i Q P Pi R k hv hget hQ hPi ha ih =>
      subst hv
      subst hPi
      obtain ⟨old', inner, hget', rfl, hwrite⟩ := hw.cons_inv
      have heq := Option.some.inj (hget.symm.trans hget')
      subst old'
      obtain ⟨hi, heq⟩ := List.getElem?_eq_some_iff.mp hget
      obtain ⟨hl', hf'⟩ := ih hwrite hl hf
      constructor
      · intro Γ' h
        have hchild := live_get h.2.2 i hi
        rw [heq] at hchild
        exact ⟨h.1, h.2.1, live_set h.2.2 (hl' Γ' hchild) i⟩
      · intro Γ' h
        simp only [BCValueAllFrozenDeep] at h ⊢
        have hchild := h.2.2 _ (List.getElem_mem hi)
        rw [heq] at hchild
        exact ⟨h.1, h.2.1, frozen_set h.2.2 (hf' Γ' hchild) i⟩

/-- Lift the replacement leaf's shared bounds to both the ORIGINAL initial and
    the ORIGINAL chosen current output. Lifetime/frozen obligations are also
    transported; this type-level theorem does not construct a runtime link. -/
theorem InitialAccess.finish_write
    {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {source current expanded leaf new new' out out' : Value}
    {Q : Projs} {Pi Pi_current : PathElems}
    (hD : D.WellFormed) (hw : source.WellFormed D Δ) (hl : source.AllValidLifetimes Γ)
    (hb : SharedSubtype D Δ Γ expanded source)
    (ha : Access Γ expanded Q .immut leaf Pi)
    (hlife : ∀ Γ', source.AllValidLifetimes Γ' → expanded.AllValidLifetimes Γ')
    (hfrozen : ∀ Γ', BCValueAllFrozenDeep Γ' source → BCValueAllFrozenDeep Γ' expanded)
    (hr : WriteRelated D Δ Γ expanded Pi current Pi_current)
    (hwrite : Write expanded Pi new out) (hwrite' : Write current Pi_current new' out')
    (hbelow : SharedSubtype D Δ Γ new leaf) (htarget : SharedSubtype D Δ Γ new new')
    (hlnew : ∀ Γ', leaf.AllValidLifetimes Γ' → new.AllValidLifetimes Γ')
    (hfnew : ∀ Γ', BCValueAllFrozenDeep Γ' leaf → BCValueAllFrozenDeep Γ' new) :
    SharedSubtype D Δ Γ out source ∧ SharedSubtype D Δ Γ out out' ∧
    (∀ Γ', source.AllValidLifetimes Γ' → out.AllValidLifetimes Γ') ∧
    (∀ Γ', BCValueAllFrozenDeep Γ' source → BCValueAllFrozenDeep Γ' out) := by
  have hwe := (hb.wellFormed_iff hD).mpr hw
  obtain ⟨hout, houtLive⟩ :=
    ha.write_shared_refinement hbelow (hlnew Γ) hwrite (hlife Γ hl)
  have hwo := (hout.wellFormed_iff hD).mpr hwe
  obtain ⟨hlo, hfo⟩ := ha.write_initial_support hwrite hlnew hfnew
  exact ⟨.trans hD hwo hout hb, hr hwrite hwrite' htarget,
    fun Γ' h => hlo Γ' (hlife Γ' h), fun Γ' h => hfo Γ' (hfrozen Γ' h)⟩

end BorrowCheck.BC

end
