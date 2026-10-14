/-
  BorrowCheck.BC.Proofs.Callable — monotonicity of callability and of
  endability.

  `Value.CallableAt` is monotone in its two liveness predicates. Endability is
  preserved by a context weakening that kills no lifetime (dead lifetimes of
  the weaker context are already dead): its premises only read deadness, the
  subtyping judgement and the forgettable judgement.
-/
module

public import BorrowCheck.BC.Callable
public import BorrowCheck.BC.Endable
public import BorrowCheck.BC.Proofs.Subtyping
public import BorrowCheck.BC.Proofs.Reorganization
public import BorrowCheck.BC.Proofs.EndableSubst
public import BorrowCheck.BC.Proofs.Variance
public import BorrowCheck.BC.Proofs.EndContext
public import BorrowCheck.BC.Proofs.HR.TrivEq

@[expose] public section

namespace BorrowCheck.BC

/-- Callability is monotone in the liveness predicates. -/
theorem Value.CallableAt.mono {D : DeclCtx} {Δ : TyVarCtx}
    {live live' : Option LftVar → List Nat → Prop} (hl : ∀ α A, live α A → live' α A) :
    ∀ (τ : Value) {A : List Nat}, τ.CallableAt D Δ live A → τ.CallableAt D Δ live' A := by
  intro τ
  induction τ using Value.induct with
  | lit => intro _ _; simp only [Value.CallableAt]
  | var => intro _ h; simpa only [Value.CallableAt] using h
  | tuple τs ih =>
      intro _ h
      simp only [Value.CallableAt] at h ⊢
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro _ h
      simp only [Value.CallableAt] at h ⊢
      exact ⟨hl _ _ h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro _ h
      simp only [Value.CallableAt] at h ⊢
      exact ⟨hl _ _ h.1, ih h.2⟩
  | box τ ih =>
      intro _ h
      simp only [Value.CallableAt] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro _ h
      simp only [Value.CallableAt] at h ⊢
      obtain ⟨T_d, hT, hC, hα, hτ⟩ := h
      exact ⟨T_d, hT, hC, fun α hα' => hl _ _ (hα α hα'), fun τ hτ' => ih τ hτ' (hτ τ hτ')⟩
  | cons T n τs υs ihτ ihυ =>
      intro _ h
      simp only [Value.CallableAt] at h ⊢
      exact fun υ hυ => ihυ υ hυ (h υ hυ)
  | fnPtr n C τs τ ihs ih =>
      intro _ h
      simp only [Value.CallableAt] at h ⊢
      exact ⟨fun τ' hτ' => ihs τ' hτ' (h.1 τ' hτ'), ih h.2⟩
  | mutLoan =>
      intro _ h
      simp only [Value.CallableAt] at h
  | shrLoan =>
      intro _ h
      simp only [Value.CallableAt] at h
  | resLoan =>
      intro _ h
      simp only [Value.CallableAt] at h
  | resBorrow =>
      intro _ h
      simp only [Value.CallableAt] at h
  | bot =>
      intro _ h
      simp only [Value.CallableAt] at h
  | symbolic =>
      intro _ h
      simp only [Value.CallableAt] at h
  | ifThenElse =>
      intro _ h
      simp only [Value.CallableAt] at h

/-- `EndableSel` is preserved entrywise. -/
theorem Values.EndableSel.map {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {τs : List Value} {bs : List Bool}
    (hf : ∀ τ ∈ τs, τ.Endable D Δ Γ → τ.Endable D Δ Γ')
    (h : Values.EndableSel D Δ Γ τs bs) :
    Values.EndableSel D Δ Γ' τs bs := by
  induction τs generalizing bs with
  | nil => trivial
  | cons τ τs ih =>
      cases bs with
      | nil => trivial
      | cons b bs =>
          exact ⟨fun hb => hf τ (by simp) (h.1 hb),
            ih (fun σ hσ => hf σ (by simp [hσ])) h.2⟩

/-- `EndableAll` is preserved entrywise. -/
theorem Values.EndableAll.map {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    {τs : List Value}
    (hf : ∀ τ ∈ τs, τ.Endable D Δ Γ → τ.Endable D Δ Γ')
    (h : Values.EndableAll D Δ Γ τs) :
    Values.EndableAll D Δ Γ' τs := by
  induction τs with
  | nil => trivial
  | cons τ τs ih =>
      exact ⟨hf τ (by simp) h.1, ih (fun σ hσ => hf σ (by simp [hσ])) h.2⟩

/-- Endability is preserved by a context weakening that kills no lifetime. -/
theorem Value.Endable.mono_deadBack {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' : LftCtx}
    (hΓΓ' : Ctx.Le Γ Γ') (hDeadBack : ∀ α : Option LftVar, LftDead Γ' α → LftDead Γ α) :
    ∀ (τ : Value), τ.Endable D Δ Γ → τ.Endable D Δ Γ' := by
  intro τ
  induction τ using Value.induct with
  | lit => intro _; simp only [Value.Endable]
  | var => intro _; simp only [Value.Endable]
  | tuple τs ih =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact Values.EndableAll.map ih h
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact ⟨fun hd => (h.1 (hDeadBack _ hd)).mono hΓΓ', ihc h.2⟩
  | shrBorrow => intro _; simp only [Value.Endable]
  | mutLoan α τ ih =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact ih h
  | shrLoan α τ ih =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact ih h
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact ⟨ihc h.1, ihf h.2.1, fun hd => (h.2.2 (hDeadBack _ hd)).mono hΓΓ'⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact ⟨ihp h.1, fun hd => (h.2 (hDeadBack _ hd)).mono hΓΓ'⟩
  | box τ ih =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro h
      simp only [Value.Endable] at h ⊢
      obtain ⟨T_d, hT, h⟩ := h
      refine ⟨T_d, hT, ?_⟩
      by_cases hp : AdtLftPending Γ' αs
      · have hp₀ : AdtLftPending Γ αs := by
          obtain ⟨i, hi, hd⟩ := hp
          exact ⟨i, hi, hDeadBack _ hd⟩
        rw [if_pos hp₀] at h
        rw [if_pos hp]
        exact h.mono hΓΓ'
      · have hp₀ : ¬ AdtLftPending Γ αs := by
          rintro ⟨i, hi, hd⟩
          exact hp ⟨i, hi, hΓΓ'.lftDead hd⟩
        rw [if_neg hp₀] at h
        rw [if_neg hp]
        exact Values.EndableSel.map ih h
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact Values.EndableAll.map ihυ h
  | bot => intro _; simp only [Value.Endable]
  | fnPtr => intro _; simp only [Value.Endable]
  | symbolic => intro _; simp only [Value.Endable]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.Endable] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

theorem Values.allValid_iff {Γ : LftCtx} {τs : List BC.Value} {A : List Nat} :
    BC.Values.AllValidLifetimes Γ τs A ↔ ∀ τ ∈ τs, τ.AllValidLifetimes Γ A := by
  induction τs with
  | nil => simp [BC.Values.AllValidLifetimes]
  | cons τ τs ih => simp [BC.Values.AllValidLifetimes, ih]

theorem LftLiveOpt.live_of_mem {Γ : LftCtx} {α : Lifetime} {β : Option LftVar} {A : List Nat}
    (h : BC.LftValidOrBound Γ β A) (hm : α ∈ LftVar.freeLifetimes β) : BC.LftLive Γ α := by
  rw [LftVar.mem_freeLifetimes] at hm
  subst hm
  exact h

/-- Every lifetime of a type with valid lifetimes is live. -/
theorem Value.AllValidLifetimes.live_of_mem {Γ : LftCtx} {α : Lifetime}
    {A : List Nat}
    (τ : BC.Value) (h : τ.AllValidLifetimes Γ A) (hm : α ∈ τ.lifetimes) : BC.LftLive Γ α :=
  Value.lifetimes_allLive h α hm

/-- The free lifetimes of the instantiated declared constraints come from the
    lifetime arguments. -/
theorem FunDecl.mem_instConstraints_lifetimes {f_d : FunDecl}
    {αs : List (Option LftVar)} {α : Lifetime} {C : List LftVarConstraint}
    (hC : ∀ c ∈ C, c ∈ f_d.instConstraints αs) (hα : α ∈ LftVarConstraint.lifetimes C) :
    some (.free α) ∈ αs := by
  obtain ⟨c, hc, hm⟩ := LftVarConstraint.mem_lifetimes_iff.mp hα
  obtain ⟨c₀, -, rfl⟩ := List.mem_map.mp (hC c hc)
  have hmem : ∀ {β : Lifetime}, f_d.binders.lftArg αs β = some (.free α) →
      some (.free α) ∈ αs := by
    intro β heq
    rcases TypeDecl.lftArg_eq_none_or_mem (T_d := f_d.binders) (αs := αs) (α := β) with h | h
    · rw [heq] at h
      cases h
    · rwa [heq] at h
  rcases hm with hm | hm
  · exact hmem (LftVar.mem_freeLifetimes.mp hm)
  · exact hmem (LftVar.mem_freeLifetimes.mp hm)

/-- A bound lifetime valid under the binders `A` stays valid under more outer
    binders. -/
theorem LftValidOrBound.of_prefix {Γ : LftCtx} {α : Option LftVar} {A : List Nat}
    (B : List Nat) (h : LftValidOrBound Γ α A) : LftValidOrBound Γ α (A ++ B) := by
  rcases α with _ | (a | ⟨d, i⟩)
  · exact h
  · exact h
  · simp only [LftValidOrBound, LftVar.LC] at h ⊢
    cases hd : A[d]? with
    | none => rw [hd] at h; exact h.elim
    | some m =>
        rw [hd] at h
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hd).1, hd]
        exact h

/-- A locally closed lifetime under the binders `A` stays locally closed under
    more outer binders. -/
theorem LftVar.LC.of_prefix {α : Option LftVar} {A : List Nat}
    (B : List Nat) (h : LftVar.LC A α) : LftVar.LC (A ++ B) α := by
  rcases α with _ | (a | ⟨d, i⟩)
  · trivial
  · trivial
  · simp only [LftVar.LC] at h ⊢
    cases hd : A[d]? with
    | none => rw [hd] at h; exact h.elim
    | some m =>
        rw [hd] at h
        rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hd).1, hd]
        exact h

/-- Valid lifetimes under the binders `A` stay valid under more outer binders. -/
theorem Value.AllValidLifetimes.of_prefix {Γ : LftCtx} (B : List Nat) :
    ∀ (τ : Value) {A : List Nat}, τ.AllValidLifetimes Γ A → τ.AllValidLifetimes Γ (A ++ B) := by
  intro τ
  induction τ using Value.induct with
  | lit | var | bot | symbolic => intro _ _; trivial
  | tuple τs ih =>
      intro _ h
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at h ⊢
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro _ h
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ⟨h.1.of_prefix B, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro _ h
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ⟨h.1.of_prefix B, ih h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro _ h
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ⟨h.1.of_prefix B, h.2.1.of_prefix B, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro _ h
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ⟨h.1.of_prefix B, h.2.1.of_prefix B, ihp h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      intro _ h
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro _ h
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at h ⊢
      exact ⟨fun α hα => (h.1 α hα).of_prefix B, fun τ hτ => ih τ hτ (h.2 τ hτ)⟩
  | cons T n τs υs _ ihυ =>
      intro _ h
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at h ⊢
      exact fun υ hυ => ihυ υ hυ (h υ hυ)
  | fnPtr n C τs τ ihs ih =>
      intro _ h
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at h ⊢
      exact ⟨h.1, fun c hc => ⟨(h.2.1 c hc).1.of_prefix B, (h.2.1 c hc).2.of_prefix B⟩,
        fun τ' hτ' => ihs τ' hτ' (h.2.2.1 τ' hτ'), ih h.2.2.2⟩
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro _ h
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- The signature of a well-formed function, instantiated at lifetimes valid
    under its binder and at valid type arguments, has valid lifetimes. -/
theorem FunDecl.sig_allValidLifetimes {D : DeclCtx} {Γ : LftCtx} {f_d : FunDecl} {n : Nat}
    {αs : List (Option LftVar)} {τs : List Value} (hwf : f_d.WellFormed D)
    (hαs : ∀ α ∈ αs, LftValidOrBound Γ α [n])
    (hτv : ∀ τ_j ∈ τs, Value.AllValidLifetimes Γ τ_j) :
    (f_d.sig n αs τs).type.AllValidLifetimes Γ := by
  have hαlive : ∀ α, some (.free α) ∈ αs → LftLive Γ α :=
    fun α hα => hαs _ hα
  have hτv' : Values.AllValidLifetimes Γ τs [n] :=
    Values.allValid_iff.mpr (fun τ hτ => (hτv τ hτ).of_prefix [n] τ)
  have hsub : ∀ τ ∈ (f_d.inputs ++ f_d.locals).map Prod.snd ++ [f_d.output],
      (τ.substDecl f_d.binders αs τs).AllValidLifetimes Γ [n] := fun τ hτ =>
    Value.substDecl_allValid τ
      ((Value.allValid_own (hwf.2.2.2.2.2.2.2.2.2.2.1 τ hτ).1).of_prefix [n] τ) hαs hτv'
  simp only [FunDecl.sig, Value.AllValidLifetimes]
  refine ⟨fun α hα => hαlive α (FunDecl.mem_instConstraints_lifetimes
      (fun c hc => (List.mem_filter.mp hc).1) hα), ?_, ?_, hsub _ (by simp)⟩
  · have hlc : ∀ a, LftVar.LC [n] (f_d.binders.lftArg αs a) := by
      intro a
      rcases TypeDecl.lftArg_eq_none_or_mem (T_d := f_d.binders) (αs := αs) (α := a) with h | h
      · rw [h]
        trivial
      · exact (hαs _ h).lc
    intro c hc
    obtain ⟨c₀, -, rfl⟩ := List.mem_map.mp (List.mem_filter.mp hc).1
    exact ⟨hlc _, hlc _⟩
  refine Values.allValid_iff.mpr (fun τ hτ => ?_)
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
  exact hsub _ (List.mem_append_left _
    (List.mem_map_of_mem (f := Prod.snd) (List.mem_append_left _ hp)))

/-- The instantiated signature of a function pointer has valid lifetimes. -/
theorem DeclCtx.fnSig_allValidLifetimes {D : DeclCtx} (hD : D.WellFormed) {Γ : LftCtx}
    {f : String} {n : Nat} {αs : List (Option LftVar)} {τs : List Value}
    (hαs : ∀ α ∈ αs, LftValidOrBound Γ α [n])
    (hτv : ∀ τ_j ∈ τs, Value.AllValidLifetimes Γ τ_j) :
    (D.fnSig f n αs τs).type.AllValidLifetimes Γ := by
  unfold DeclCtx.fnSig
  split
  · rename_i f_d hf
    exact FunDecl.sig_allValidLifetimes (hD.2 f f_d hf) hαs hτv
  · have hdef : (default : Value) = .lit .bool := rfl
    rw [hdef]
    trivial

/-- The type arguments related by the premises of `SharedSubtype-Adt` have the
    same shapes. -/
theorem TypeDecl.sharedArgs_shape {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {T_d : TypeDecl} {τs τs' : List Value} (hlen : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SharedSubtypeV D Δ Γ (T_d.tyVarVariance j) τs[j] (τs'[j]'(by omega))) :
    τs.map Value.shape = τs'.map Value.shape := by
  refine List.ext_getElem (by simpa using hlen) fun j hj _ => ?_
  simp only [List.length_map] at hj
  simp only [List.getElem_map]
  exact (hτ j hj).toShape

/-- Mapping the free part of an optional lifetime keeps it locally closed. -/
theorem LftVar.LC_mapFree (g : Option Lifetime → Option Lifetime) {A : List Nat} :
    ∀ {α : Option LftVar}, LftVar.LC A α → LftVar.LC A (LftVar.mapFree g α)
  | none, _ => LftVar.LC_ofOpt A (g none)
  | some (.free α), _ => LftVar.LC_ofOpt A (g (some α))
  | some (.bound _), h => h

/-- Mapping the free lifetimes of constraints keeps them locally closed. -/
theorem LftVarConstraint.LC_mapFree {g : Option Lifetime → Option Lifetime} {A : List Nat}
    {C : List LftVarConstraint}
    (h : ∀ c ∈ C, LftVar.LC A c.shorter ∧ LftVar.LC A c.longer) :
    ∀ c ∈ LftVarConstraint.mapFree g C, LftVar.LC A c.shorter ∧ LftVar.LC A c.longer := by
  intro c hc
  obtain ⟨γ, hγ, rfl⟩ := List.mem_map.mp hc
  exact ⟨LftVar.LC_mapFree g (h γ hγ).1, LftVar.LC_mapFree g (h γ hγ).2⟩

/-- A lifetime map preserving liveness preserves validity (bound lifetimes are
    left unchanged). -/
theorem LftValidOrBound.mapFree {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ (LftVar.ofOpt a) → LftLiveOpt Γ' (LftVar.ofOpt (g a)))
    {α : Option LftVar} {A : List Nat} (h : LftValidOrBound Γ α A) :
    LftValidOrBound Γ' (LftVar.mapFree g α) A := by
  rcases α with _ | (a | b)
  · have h' := hg none trivial
    simp only [LftVar.mapFree]
    cases hgn : g none with
    | none => trivial
    | some c => rw [hgn] at h'; exact h'
  · have h' := hg (some a) h
    simp only [LftVar.mapFree]
    cases hga : g (some a) with
    | none => trivial
    | some c => rw [hga] at h'; exact h'
  · exact h

/-- A free lifetime of a mapped lifetime is live, when the map preserves liveness
    and the free lifetimes of the source are live. -/
theorem LftVar.live_of_mem_mapFree {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ (LftVar.ofOpt a) → LftLiveOpt Γ' (LftVar.ofOpt (g a)))
    {x : Option LftVar} (hx : ∀ β ∈ LftVar.freeLifetimes x, LftLive Γ β) {α : Lifetime}
    (hα : α ∈ LftVar.freeLifetimes (LftVar.mapFree g x)) : LftLive Γ' α := by
  rcases x with _ | (a | b)
  · have h' := hg none trivial
    simp only [LftVar.mapFree, LftVar.mem_freeLifetimes, LftVar.ofOpt_eq_some_free] at hα
    rw [hα] at h'
    exact h'
  · have h' := hg (some a) (hx a (by simp))
    simp only [LftVar.mapFree, LftVar.mem_freeLifetimes, LftVar.ofOpt_eq_some_free] at hα
    rw [hα] at h'
    exact h'
  · simp [LftVar.mapFree] at hα

/-- `LftVar.live_of_mem_mapFree` for the free lifetimes of a constraint list. -/
theorem LftVarConstraint.live_of_mem_mapFree {Γ Γ' : LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ (LftVar.ofOpt a) → LftLiveOpt Γ' (LftVar.ofOpt (g a)))
    {C : List LftVarConstraint} (hC : ∀ β ∈ LftVarConstraint.lifetimes C, LftLive Γ β) :
    ∀ α ∈ LftVarConstraint.lifetimes (LftVarConstraint.mapFree g C), LftLive Γ' α := by
  intro α hα
  obtain ⟨c, hc, hm⟩ := LftVarConstraint.mem_lifetimes_iff.mp hα
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  rcases hm with hm | hm
  · exact LftVar.live_of_mem_mapFree hg (fun β hβ =>
      hC β (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inl hβ⟩)) hm
  · exact LftVar.live_of_mem_mapFree hg (fun β hβ =>
      hC β (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, Or.inr hβ⟩)) hm

/-- Valid lifetimes survive a lifetime map that sends valid lifetimes to valid
    lifetimes (`⊥` annotations and constructor layout arguments are not
    inspected). -/
theorem Value.AllValidLifetimes.mapOpt {Γ Γ' : LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ (LftVar.ofOpt a) → LftLiveOpt Γ' (LftVar.ofOpt (g a))) :
    ∀ (τ : Value) {A : List Nat}, τ.AllValidLifetimes Γ A →
      (τ.mapOptLifetimes g).AllValidLifetimes Γ' A := by
  intro τ
  induction τ using Value.induct with
  | lit => intro _ _; simp only [Value.mapOptLifetimes, Value.AllValidLifetimes]
  | var => intro _ _; simp only [Value.mapOptLifetimes, Value.AllValidLifetimes]
  | tuple τs ih =>
      intro _ h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      rw [Values.allValid_iff] at h ⊢
      intro τ hτ
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
      exact ih σ hσ (h σ hσ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro _ h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨LftValidOrBound.mapFree hg h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro _ h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨LftValidOrBound.mapFree hg h.1, ih h.2⟩
  | mutLoan α τ ih =>
      intro _ h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨LftValidOrBound.mapFree hg h.1, ih h.2⟩
  | shrLoan α τ ih =>
      intro _ h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨LftValidOrBound.mapFree hg h.1, ih h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro _ h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨LftValidOrBound.mapFree hg h.1, LftValidOrBound.mapFree hg h.2.1, ihp h.2.2.1, ihc h.2.2.2.1,
          ihf h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro _ h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨LftValidOrBound.mapFree hg h.1, LftValidOrBound.mapFree hg h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      intro _ h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro _ h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      rw [Values.allValid_iff] at h ⊢
      refine ⟨fun α hα => ?_, fun τ hτ => ?_⟩
      · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
        exact LftValidOrBound.mapFree hg (h.1 β hβ)
      · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
        exact ih σ hσ (h.2 σ hσ)
  | cons T n τs υs _ ihυ =>
      intro _ h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      rw [Values.allValid_iff] at h ⊢
      intro υ hυ
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hυ
      exact ihυ σ hσ (h σ hσ)
  | bot => intro _ _; simp only [Value.mapOptLifetimes, Value.AllValidLifetimes]
  | fnPtr n C τs τ ihs ih =>
      intro _ h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      rw [Values.allValid_iff] at h ⊢
      refine ⟨LftVarConstraint.live_of_mem_mapFree hg h.1, LftVarConstraint.LC_mapFree h.2.1,
        fun τ' hτ' => ?_, ih h.2.2.2⟩
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ'
      exact ihs σ hσ (h.2.2.1 σ hσ)
  | symbolic => intro _ _; simp only [Value.mapOptLifetimes, Value.AllValidLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro _ h
      simp only [Value.mapOptLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- `Value.AllValidLifetimes.mapOpt` for the map leaving layout annotations. -/
theorem Value.AllValidLifetimes.mapOptNoLayout {Γ Γ' : LftCtx}
    {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ (LftVar.ofOpt a) → LftLiveOpt Γ' (LftVar.ofOpt (g a))) :
    ∀ (τ : Value) {A : List Nat}, τ.AllValidLifetimes Γ A →
      (τ.mapOptLifetimesNoLayout g).AllValidLifetimes Γ' A := by
  intro τ
  induction τ using Value.induct with
  | lit => intro _ _; simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes]
  | var => intro _ _; simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes]
  | tuple τs ih =>
      intro _ h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      rw [Values.allValid_iff] at h ⊢
      intro τ hτ
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
      exact ih σ hσ (h σ hσ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro _ h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      exact ⟨LftValidOrBound.mapFree hg h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro _ h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      exact ⟨LftValidOrBound.mapFree hg h.1, ih h.2⟩
  | mutLoan α τ ih =>
      intro _ h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      exact ⟨LftValidOrBound.mapFree hg h.1, ih h.2⟩
  | shrLoan α τ ih =>
      intro _ h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      exact ⟨LftValidOrBound.mapFree hg h.1, ih h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro _ h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      exact ⟨LftValidOrBound.mapFree hg h.1, LftValidOrBound.mapFree hg h.2.1, ihp h.2.2.1, ihc h.2.2.2.1,
          ihf h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro _ h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      exact ⟨LftValidOrBound.mapFree hg h.1, LftValidOrBound.mapFree hg h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      intro _ h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro _ h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      rw [Values.allValid_iff] at h ⊢
      refine ⟨fun α hα => ?_, fun τ hτ => ?_⟩
      · obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp hα
        exact LftValidOrBound.mapFree hg (h.1 β hβ)
      · obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ
        exact ih σ hσ (h.2 σ hσ)
  | cons T n τs υs _ ihυ =>
      intro _ h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      rw [Values.allValid_iff] at h ⊢
      intro υ hυ
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hυ
      exact ihυ σ hσ (h σ hσ)
  | bot => intro _ _; simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes]
  | fnPtr n C τs τ ihs ih =>
      intro _ h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      rw [Values.allValid_iff] at h ⊢
      refine ⟨LftVarConstraint.live_of_mem_mapFree hg h.1, LftVarConstraint.LC_mapFree h.2.1,
        fun τ' hτ' => ?_, ih h.2.2.2⟩
      obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ'
      exact ihs σ hσ (h.2.2.1 σ hσ)
  | symbolic => intro _ _; simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro _ h
      simp only [Value.mapOptLifetimesNoLayout, Value.AllValidLifetimes] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- Replacing the dead lifetimes of `Ξ` by `∅` keeps the lifetimes valid. -/
theorem Value.AllValidLifetimes.endDead {Γ Γ' Ξ : LftCtx}
    (hmap : ∀ α, LftLive Γ α → LftLive Ξ α → LftLive Γ' α) {τ : Value} {A : List Nat}
    (h : τ.AllValidLifetimes Γ A) : (τ.endDeadLifetimes Ξ).AllValidLifetimes Γ' A := by
  refine Value.AllValidLifetimes.mapOptNoLayout (fun α hα => ?_) τ h
  by_cases hd : LftDead Ξ α
  · simp only [if_pos hd]
    trivial
  · simp only [if_neg hd]
    cases α with
    | none => trivial
    | some a => exact hmap a hα (by simpa using hd)

/-- Renaming lifetimes commutes with instantiating the bound constraints of a
    signature. -/
theorem FunDecl.boundConstraints_rename (f_d : FunDecl) (αs : List (Option LftVar))
    (σ : Lifetime → Lifetime) :
    (f_d.boundConstraints αs).map (fun c =>
        (⟨c.shorter.map (LftVar.rename σ), c.longer.map (LftVar.rename σ)⟩ : LftVarConstraint)) =
      f_d.boundConstraints (αs.map (Option.map (LftVar.rename σ))) := by
  have hb : ∀ x : Option LftVar, LftVar.isBound (x.map (LftVar.rename σ)) = LftVar.isBound x := by
    rintro (_ | (a | b))
    · rfl
    · rfl
    · rfl
  simp only [FunDecl.boundConstraints, FunDecl.instConstraints, List.filter_map, List.map_map,
    ← TypeDecl.lftArg_map (f := Option.map (LftVar.rename σ)) rfl]
  refine congrArg₂ List.map (funext fun c => rfl) (List.filter_congr (fun c _ => ?_))
  simp [LftVarConstraint.hasBound, hb]

/-- Renaming lifetimes commutes with instantiating a signature. -/
theorem DeclCtx.fnSig_substLifetimes {D : DeclCtx} {f : String} {n : Nat}
    {αs : List (Option LftVar)} {τs : List Value} (σ : Lifetime → Lifetime) :
    (D.fnSig f n αs τs).type.substLifetimes σ =
      (D.fnSig f n (αs.map (Option.map (LftVar.rename σ)))
        (τs.map (Value.substLifetimes σ))).type := by
  unfold DeclCtx.fnSig
  split
  · rename_i f_d _
    simp only [FunDecl.sig, Value.substLifetimes, List.map_map, Function.comp_def,
      Value.substDecl_substLifetimes, ← FunDecl.boundConstraints_rename f_d αs σ]
  · have hdef : (default : Value) = .lit .bool := rfl
    rw [hdef]
    simp only [Value.substLifetimes]

/-- Well-formedness only depends on the names of the type-variable context. -/
theorem Value.WellFormedRec.names_congr {D : DeclCtx} {Δ Δ' : TyVarCtx}
    (hn : Δ.names = Δ'.names) (v : Value) :
    v.WellFormedRec D Δ ↔ v.WellFormedRec D Δ' := by
  apply Value.rec
    (motive_1 := fun v => v.WellFormedRec D Δ ↔ v.WellFormedRec D Δ')
    (motive_2 := fun vs =>
      (∀ v ∈ vs, v.WellFormedRec D Δ) ↔ (∀ v ∈ vs, v.WellFormedRec D Δ'))
    (t := v)
  case lit | symbolic =>
    intros
    simp only [Value.WellFormedRec]
  case var =>
    intro a
    simp only [Value.WellFormedRec, hn]
  case tuple =>
    intro vs ih
    simpa only [Value.WellFormedRec] using ih
  case mutBorrow | resBorrow =>
    intros
    simp_all only [Value.WellFormedRec]
  case shrBorrow | mutLoan | shrLoan | box | bot =>
    intros
    simp_all only [Value.WellFormedRec]
  case resLoan =>
    intros
    simp_all only [Value.WellFormedRec]
  case adt =>
    intros
    simp_all only [Value.WellFormedRec]
  case cons =>
    intros
    simp_all only [Value.WellFormedRec]
  case ifThenElse =>
    intros
    simp_all only [Value.WellFormedRec]
  case fnPtr =>
    intros
    simp_all only [Value.WellFormedRec.fnPtr_iff]
  case nil => simp only [List.not_mem_nil, false_implies, implies_true]
  case cons =>
    intro v vs ih ihs
    simp only [List.forall_mem_cons, ih, ihs]

/-- Well-formedness only depends on the names of the type-variable context. -/
theorem Value.WellFormed.names_congr {D : DeclCtx} {Δ Δ' : TyVarCtx}
    (hn : Δ.names = Δ'.names) (v : Value) :
    v.WellFormed D Δ ↔ v.WellFormed D Δ' :=
  and_congr_right fun _ => Value.WellFormedRec.names_congr hn v

theorem Values.allLive_iff {Γ : LftCtx} {τs : List Value} {A : List Nat} :
    Values.AllLiveLifetimes Γ τs A ↔ ∀ τ ∈ τs, τ.AllLiveLifetimes Γ A := by
  induction τs with
  | nil => simp [Values.AllLiveLifetimes]
  | cons τ τs ih => simp [Values.AllLiveLifetimes, ih]

theorem LftLiveNonempty.liveOpt {Γ : LftCtx} {α : Option LftVar}
    (h : LftLiveNonempty Γ α) : LftLiveOpt Γ α := by
  rcases α with _ | (a | b)
  · exact h.elim
  · exact h
  · exact h.elim

/-- A live-or-bound lifetime is valid-or-bound. -/
theorem LftLiveOrBound.validOrBound {Γ : LftCtx} {α : Option LftVar} {A : List Nat}
    (h : LftLiveOrBound Γ α A) : LftValidOrBound Γ α A := by
  rcases α with _ | (a | b)
  · exact h.elim
  · exact h
  · exact h

/-- A live-or-bound lifetime is not dead. -/
theorem LftLiveOrBound.not_dead {Γ : LftCtx} {α : Option LftVar} {A : List Nat}
    (h : LftLiveOrBound Γ α A) : ¬ LftDead Γ α := by
  rcases α with _ | (a | b)
  · exact h.elim
  · exact LftLiveNonempty.not_dead h
  · intro hd
    cases hd

/-- Live lifetimes stay live in a context with more live lifetimes. -/
theorem Value.AllLiveLifetimes.monoLive {Γ Γ' : LftCtx}
    (hlive : ∀ α, LftLive Γ α → LftLive Γ' α) :
    ∀ (τ : Value) {A : List Nat}, τ.AllLiveLifetimes Γ A → τ.AllLiveLifetimes Γ' A := by
  have hne : ∀ α A, LftLiveOrBound Γ α A → LftLiveOrBound Γ' α A := by
    intro α A h
    rcases α with _ | (a | b)
    · exact h.elim
    · exact hlive a h
    · exact h
  intro τ
  induction τ using Value.induct with
  | lit => intro _ _; simp only [Value.AllLiveLifetimes]
  | var => intro _ _; simp only [Value.AllLiveLifetimes]
  | tuple τs ih =>
      intro _ h
      simp only [Value.AllLiveLifetimes] at h ⊢
      rw [Values.allLive_iff] at h ⊢
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro _ h
      simp only [Value.AllLiveLifetimes] at h ⊢
      exact ⟨hne _ _ h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro _ h
      simp only [Value.AllLiveLifetimes] at h ⊢
      exact ⟨hne _ _ h.1, ih h.2⟩
  | mutLoan α τ ih =>
      intro _ h
      simp only [Value.AllLiveLifetimes] at h ⊢
      exact ⟨hne _ _ h.1, ih h.2⟩
  | shrLoan α τ ih =>
      intro _ h
      simp only [Value.AllLiveLifetimes] at h ⊢
      exact ⟨hne _ _ h.1, ih h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro _ h
      simp only [Value.AllLiveLifetimes] at h ⊢
      exact ⟨hne _ _ h.1, hne _ _ h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro _ h
      simp only [Value.AllLiveLifetimes] at h ⊢
      exact ⟨hne _ _ h.1, hne _ _ h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      intro _ h
      simp only [Value.AllLiveLifetimes] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro _ h
      simp only [Value.AllLiveLifetimes] at h ⊢
      rw [Values.allLive_iff] at h ⊢
      exact ⟨fun α hα => hne _ _ (h.1 α hα), fun τ hτ => ih τ hτ (h.2 τ hτ)⟩
  | cons T n τs υs _ ihυ =>
      intro _ h
      simp only [Value.AllLiveLifetimes] at h ⊢
      rw [Values.allLive_iff] at h ⊢
      exact fun υ hυ => ihυ υ hυ (h υ hυ)
  | bot => intro _ _; simp only [Value.AllLiveLifetimes]
  | fnPtr n C τs τ ihs ih =>
      intro _ h
      simp only [Value.AllLiveLifetimes] at h ⊢
      rw [Values.allLive_iff] at h ⊢
      exact ⟨fun α hα => hlive α (h.1 α hα), h.2.1, fun τ' hτ' => ihs τ' hτ' (h.2.2.1 τ' hτ'),
        ih h.2.2.2⟩
  | symbolic => intro _ _; simp only [Value.AllLiveLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro _ h
      simp only [Value.AllLiveLifetimes] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- Live lifetimes do not depend on symbol names. -/
theorem Value.AllLiveLifetimes.substSymbols_iff {Γ : LftCtx} (ρ : SymbolId → SymbolId) :
    ∀ (τ : Value) {A : List Nat},
      (τ.substSymbols ρ).AllLiveLifetimes Γ A ↔ τ.AllLiveLifetimes Γ A := by
  have hlist : ∀ (τs : List Value) (A : List Nat), (∀ τ ∈ τs,
      ((τ.substSymbols ρ).AllLiveLifetimes Γ A ↔ τ.AllLiveLifetimes Γ A)) →
      (Values.AllLiveLifetimes Γ (τs.map (Value.substSymbols ρ)) A ↔
        Values.AllLiveLifetimes Γ τs A) := by
    intro τs A ih
    rw [Values.allLive_iff, Values.allLive_iff]
    constructor
    · intro h τ hτ
      exact (ih τ hτ).mp (h _ (List.mem_map_of_mem hτ))
    · intro h τ' hτ'
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
      exact (ih τ hτ).mpr (h τ hτ)
  intro τ A
  induction τ using Value.induct generalizing A with
  | lit => simp only [Value.substSymbols]
  | var => simp only [Value.substSymbols]
  | tuple τs ih =>
      simp only [Value.substSymbols, Value.AllLiveLifetimes]
      exact hlist τs _ (fun τ hτ => ih τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      simp only [Value.substSymbols, Value.AllLiveLifetimes, ihp, ihc]
  | shrBorrow α τ ih => simp only [Value.substSymbols, Value.AllLiveLifetimes, ih]
  | mutLoan α τ ih => simp only [Value.substSymbols, Value.AllLiveLifetimes, ih]
  | shrLoan α τ ih => simp only [Value.substSymbols, Value.AllLiveLifetimes, ih]
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      simp only [Value.substSymbols, Value.AllLiveLifetimes, ihp, ihc, ihf]
  | resBorrow α τ_p β τ_f ihp ihf =>
      simp only [Value.substSymbols, Value.AllLiveLifetimes, ihp, ihf]
  | box τ ih => simp only [Value.substSymbols, Value.AllLiveLifetimes, ih]
  | adt T αs τs ih =>
      simp only [Value.substSymbols, Value.AllLiveLifetimes]
      rw [hlist τs _ (fun τ hτ => ih τ hτ)]
  | cons T n τs υs _ ihυ =>
      simp only [Value.substSymbols, Value.AllLiveLifetimes]
      exact hlist υs _ (fun τ hτ => ihυ τ hτ)
  | bot => simp only [Value.substSymbols]
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.substSymbols, Value.AllLiveLifetimes]
      rw [hlist τs _ (fun τ hτ => ihs τ hτ), ih]
  | symbolic => simp only [Value.substSymbols, Value.AllLiveLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.substSymbols, Value.AllLiveLifetimes, ih₀, ih₁]

/-- Live lifetimes are valid. -/
theorem Value.AllLiveLifetimes.allValid {Γ : LftCtx} :
    ∀ (τ : Value) {A : List Nat}, τ.AllLiveLifetimes Γ A → τ.AllValidLifetimes Γ A := by
  intro τ
  induction τ using Value.induct with
  | lit => intro _ _; simp only [Value.AllValidLifetimes]
  | var => intro _ _; simp only [Value.AllValidLifetimes]
  | tuple τs ih =>
      intro _ h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      rw [Values.allLive_iff] at h
      rw [Values.allValid_iff]
      exact fun τ hτ => ih τ hτ (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro _ h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨h.1.validOrBound, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro _ h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨h.1.validOrBound, ih h.2⟩
  | mutLoan α τ ih =>
      intro _ h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨h.1.validOrBound, ih h.2⟩
  | shrLoan α τ ih =>
      intro _ h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨h.1.validOrBound, ih h.2⟩
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro _ h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨h.1.validOrBound, h.2.1.validOrBound, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro _ h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨h.1.validOrBound, h.2.1.validOrBound, ihp h.2.2.1, ihf h.2.2.2⟩
  | box τ ih =>
      intro _ h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro _ h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      rw [Values.allLive_iff] at h
      rw [Values.allValid_iff]
      exact ⟨fun α hα => (h.1 α hα).validOrBound, fun τ hτ => ih τ hτ (h.2 τ hτ)⟩
  | cons T n τs υs _ ihυ =>
      intro _ h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      rw [Values.allLive_iff] at h
      rw [Values.allValid_iff]
      exact fun υ hυ => ihυ υ hυ (h υ hυ)
  | bot => intro _ _; simp only [Value.AllValidLifetimes]
  | fnPtr n C τs τ ihs ih =>
      intro _ h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      rw [Values.allLive_iff] at h
      rw [Values.allValid_iff]
      exact ⟨h.1, h.2.1, fun τ' hτ' => ihs τ' hτ' (h.2.2.1 τ' hτ'), ih h.2.2.2⟩
  | symbolic => intro _ _; simp only [Value.AllValidLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro _ h
      simp only [Value.AllLiveLifetimes, Value.AllValidLifetimes] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- `Γ ⊢ live(τ)` implies `endable(𝒟, Δ, Γ, τ)` for a well-formed `τ`: every
    guard of `endable` asks for a dead (or empty) lifetime, which `live`
    excludes. Well-formedness supplies the declaration lookup of the ADT case.
    This is why `Rv-FnPtr` and `Eval-Call` need no endability premise on their
    type arguments (`doc/BC/10-rvalue.typ`, `doc/BC/13-statements.typ`). -/
theorem Value.AllLiveLifetimes.endableRec {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (τ : Value), τ.WellFormedRec D Δ → τ.AllLiveLifetimes Γ → τ.Endable D Δ Γ := by
  intro τ
  induction τ using Value.induct with
  | lit => intro _ _; simp only [Value.Endable]
  | var => intro _ _; simp only [Value.Endable]
  | tuple τs ih =>
      intro hw h
      simp only [Value.WellFormedRec] at hw
      simp only [Value.AllLiveLifetimes] at h
      rw [Values.allLive_iff] at h
      simp only [Value.Endable]
      exact Values.EndableAll.of_mem fun τ hτ => ih τ hτ (hw τ hτ) (h τ hτ)
  | mutBorrow α τ_p τ_c ihp ihc =>
      intro hw h
      simp only [Value.WellFormedRec] at hw
      simp only [Value.AllLiveLifetimes] at h
      simp only [Value.Endable]
      exact ⟨fun hd => absurd hd h.1.not_dead, ihc hw.2.2 h.2.2⟩
  | shrBorrow => intro _ _; simp only [Value.Endable]
  | mutLoan α τ ih =>
      intro hw h
      simp only [Value.WellFormedRec] at hw
      simp only [Value.AllLiveLifetimes] at h
      simp only [Value.Endable]
      exact ih hw h.2
  | shrLoan α τ ih =>
      intro hw h
      simp only [Value.WellFormedRec] at hw
      simp only [Value.AllLiveLifetimes] at h
      simp only [Value.Endable]
      exact ih hw h.2
  | resLoan α τ_p τ_c β τ_f ihp ihc ihf =>
      intro hw h
      simp only [Value.WellFormedRec] at hw
      simp only [Value.AllLiveLifetimes] at h
      simp only [Value.Endable]
      exact ⟨ihc hw.2.2.2.1 h.2.2.2.1, ihf hw.2.2.2.2 h.2.2.2.2,
        fun hd => absurd hd h.1.not_dead⟩
  | resBorrow α τ_p β τ_f ihp ihf =>
      intro hw h
      simp only [Value.WellFormedRec] at hw
      simp only [Value.AllLiveLifetimes] at h
      simp only [Value.Endable]
      exact ⟨ihp hw.2.1 h.2.2.1, fun hd => absurd hd h.2.1.not_dead⟩
  | box τ ih =>
      intro hw h
      simp only [Value.WellFormedRec] at hw
      simp only [Value.AllLiveLifetimes] at h
      simp only [Value.Endable]
      exact ih hw h
  | adt T αs τs ih =>
      intro hw h
      simp only [Value.WellFormedRec] at hw
      simp only [Value.AllLiveLifetimes] at h
      rw [Values.allLive_iff] at h
      obtain ⟨⟨T_d, hT, -, -⟩, hwτ⟩ := hw
      have hnp : ¬ AdtLftPending Γ αs := by
        rintro ⟨i, hi, hd⟩
        exact (h.1 _ (List.getElem_mem hi)).not_dead hd
      simp only [Value.Endable]
      exact ⟨T_d, hT, by
        rw [if_neg hnp]
        exact Values.EndableSel.of_mem fun τ hτ => ih τ hτ (hwτ τ hτ) (h.2 τ hτ)⟩
  | cons T n τs υs ihτ ihυ =>
      intro hw h
      simp only [Value.WellFormedRec] at hw
      simp only [Value.AllLiveLifetimes] at h
      rw [Values.allLive_iff] at h
      simp only [Value.Endable]
      exact Values.EndableAll.of_mem fun υ hυ => ihυ υ hυ (hw.2.2 υ hυ) (h υ hυ)
  | bot => intro _ _; simp only [Value.Endable]
  | fnPtr => intro _ _; simp only [Value.Endable]
  | symbolic => intro _ _; simp only [Value.Endable]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro hw h
      simp only [Value.WellFormedRec] at hw
      simp only [Value.AllLiveLifetimes] at h
      simp only [Value.Endable]
      exact ⟨ih₀ hw.2.1 h.1, ih₁ hw.2.2 h.2⟩

/-- `Value.AllLiveLifetimes.endableRec` from a well-formed type. -/
theorem Value.AllLiveLifetimes.endable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    (τ : Value) (hw : τ.WellFormed D Δ) (h : τ.AllLiveLifetimes Γ) : τ.Endable D Δ Γ :=
  Value.AllLiveLifetimes.endableRec τ hw.toRec h

/-- List version of `Value.AllLiveLifetimes.endable`. -/
theorem Values.AllLiveLifetimes.endable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τs : List Value} (hw : ∀ τ ∈ τs, τ.WellFormed D Δ)
    (h : ∀ τ ∈ τs, τ.AllLiveLifetimes Γ) : Values.Endable D Δ Γ τs :=
  fun τ hτ => Value.AllLiveLifetimes.endable τ (hw τ hτ) (h τ hτ)

/-- Callability implies callability where `∅` is considered live. -/
theorem Value.Callable.callableAtValid {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {τ : Value}
    (h : τ.Callable D Δ Γ) :
    τ.CallableAt D Δ (LftValidOrBound Γ · ·) :=
  Value.CallableAt.mono (fun _ _ hα => LftLiveOrBound.validOrBound hα) τ h

/-- A value locally closed under no binder is locally closed under one binder. -/
theorem Value.LC_single_of_nil {τ : Value} (h : τ.LC []) (n : Nat) : τ.LC [n] := by
  have hlc := Value.LC_shiftLft τ [] 0 n h
  rwa [Value.shiftLft_of_LC τ [] 0 h (Nat.le_refl 0)] at hlc

/-- The instantiated signature of a declared function at well-formed type
    arguments, and lifetime arguments locally closed under the binder of the
    pointer type, is well formed. -/
theorem FunDecl.sig_wellFormed {D : DeclCtx} (hD : D.WellFormed) {f : String}
    {f_d : FunDecl} (hf : D.HasFunDecl f f_d) {Δ : TyVarCtx} {n : Nat}
    {αs : List (Option LftVar)} {τs : List Value} (hαs : ∀ α ∈ αs, LftVar.LC [n] α)
    (hlτ : τs.length = f_d.typeVars.length) (hτw : ∀ τ ∈ τs, τ.WellFormed D Δ) :
    (f_d.sig n αs τs).type.WellFormed D Δ := by
  have hfw := hD.2 f f_d hf
  have hwdecl := hfw.2.2.2.2.2.2.2.2.2.2.1
  have hnames : f_d.tyVarCtx.names = f_d.binders.boundTyVarCtx.names := by
    ext a
    simp only [FunDecl.tyVarCtx, TypeDecl.boundTyVarCtx, FunDecl.binders,
      TypeDecl.boundTypeVars, Set.mem_ofPred_eq, List.mem_toFinset, List.mem_map]
    simp
  have hlen : f_d.binders.typeVars.length = τs.length := by
    simpa only [FunDecl.binders, List.length_map] using hlτ.symm
  have hτlc : Values.LC [n] τs :=
    Values.LC_iff.mpr (fun v hv => Value.LC_single_of_nil (hτw v hv).toLC n)
  have hone : ∀ τ : Value, τ.WellFormed D f_d.tyVarCtx →
      (τ.substDecl f_d.binders αs τs).LC [n] ∧
        (τ.substDecl f_d.binders αs τs).WellFormedRec D Δ := by
    intro τ hτ
    exact ⟨Value.LC_substDecl τ [n] αs τs (Value.LC_single_of_nil hτ.toLC n) hαs hτlc,
      Value.WellFormedRec.substDecl hD τ αs τs hlen (fun v hv => (hτw v hv).toRec)
        ((Value.WellFormedRec.names_congr hnames τ).mp hτ.toRec) (Value.WellFormed.arityOk hτ)⟩
  have hout := hone _ (hwdecl _ (List.mem_append_right _ (List.mem_singleton_self _)))
  have hin : ∀ τ ∈ f_d.inputs.map (fun p => p.2.substDecl f_d.binders αs τs),
      τ.LC [n] ∧ τ.WellFormedRec D Δ := by
    intro τ hτ
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
    exact hone _ (hwdecl _ (List.mem_append_left _ (List.mem_map.mpr
      ⟨p, List.mem_append_left _ hp, rfl⟩)))
  have harg : ∀ a : Lifetime, LftVar.LC [n] (f_d.binders.lftArg αs a) := by
    intro a
    rcases TypeDecl.lftArg_eq_none_or_mem (T_d := f_d.binders) (αs := αs) (α := a) with h | h
    · rw [h]
      trivial
    · exact hαs _ h
  simp only [FunDecl.sig]
  rw [Value.WellFormed.fnPtr_iff]
  refine ⟨⟨fun c hc => ?_, Values.LC_iff.mpr (fun τ hτ => (hin τ hτ).1), hout.1⟩,
    fun τ hτ => (hin τ hτ).2, hout.2⟩
  simp only [FunDecl.boundConstraints, FunDecl.instConstraints, List.mem_filter,
    List.mem_map] at hc
  obtain ⟨⟨c₀, -, rfl⟩, -⟩ := hc
  exact ⟨harg _, harg _⟩

/-- `FunDecl.sig_wellFormed` for the recursive part of well-formedness: it holds
    at any lifetime arguments. -/
theorem FunDecl.sig_wellFormedRec {D : DeclCtx} (hD : D.WellFormed) {f : String}
    {f_d : FunDecl} (hf : D.HasFunDecl f f_d) {Δ : TyVarCtx} (n : Nat)
    (αs : List (Option LftVar)) {τs : List Value}
    (hlτ : τs.length = f_d.typeVars.length) (hτw : ∀ τ ∈ τs, τ.WellFormedRec D Δ) :
    (f_d.sig n αs τs).type.WellFormedRec D Δ := by
  have hwdecl := (hD.2 f f_d hf).2.2.2.2.2.2.2.2.2.2.1
  have hnames : f_d.tyVarCtx.names = f_d.binders.boundTyVarCtx.names := by
    ext a
    simp only [FunDecl.tyVarCtx, TypeDecl.boundTyVarCtx, FunDecl.binders,
      TypeDecl.boundTypeVars, Set.mem_ofPred_eq, List.mem_toFinset, List.mem_map]
    simp
  have hlen : f_d.binders.typeVars.length = τs.length := by
    simpa only [FunDecl.binders, List.length_map] using hlτ.symm
  have hone : ∀ τ : Value, τ.WellFormed D f_d.tyVarCtx →
      (τ.substDecl f_d.binders αs τs).WellFormedRec D Δ := fun τ hτ =>
    Value.WellFormedRec.substDecl hD τ αs τs hlen hτw
      ((Value.WellFormedRec.names_congr hnames τ).mp hτ.toRec) (Value.WellFormed.arityOk hτ)
  simp only [FunDecl.sig]
  rw [Value.WellFormedRec.fnPtr_iff]
  refine ⟨fun τ hτ => ?_,
    hone _ (hwdecl _ (List.mem_append_right _ (List.mem_singleton_self _)))⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
  exact hone _ (hwdecl _ (List.mem_append_left _ (List.mem_map.mpr
    ⟨p, List.mem_append_left _ hp, rfl⟩)))

/-- The lifetime arguments of `Eval-Call` and `Rv-FnPtr` (free lifetimes, or
    lifetimes `⟨0, m⟩` with `m < n`) are locally closed under the binder of the
    pointer type. -/
theorem LftVar.LC_of_fnPtrArg {n : Nat} {ℓ : LftVar}
    (h : (∃ α, ℓ = .free α ∧ LftLive Γ α) ∨ (∃ m < n, ℓ = .bound ⟨0, m⟩)) :
    LftVar.LC [n] (some ℓ) := by
  rcases h with ⟨α, rfl, -⟩ | ⟨m, hm, rfl⟩
  · trivial
  · exact (LftVar.LC_bound_iff [n] ⟨0, m⟩).mpr ⟨n, rfl, hm⟩

/-- The instantiated signature of a declared function. -/
theorem DeclCtx.HasFunDecl.fnSig_eq {D : DeclCtx} {f : String} {f_d : FunDecl}
    (h : D.HasFunDecl f f_d) (n : Nat) (αs : List (Option LftVar)) (τs : List Value) :
    D.fnSig f n αs τs = f_d.sig n αs τs := by
  unfold DeclCtx.HasFunDecl at h
  simp only [DeclCtx.fnSig, h]

/-- The instantiated constraints of a signature hold exactly when every
    declared constraint without a bound instantiated endpoint holds for the
    instantiated lifetimes. -/
theorem FunDecl.satisfies_sig_iff {Γ : LftCtx} {f_d : FunDecl} {n : Nat}
    {αs : List (Option LftVar)} {τs : List Value} :
    Γ.Satisfies (f_d.sig n αs τs).constraints ↔
      ∀ c ∈ f_d.lifetimeConstraints,
        (LftVar.isBound (f_d.binders.lftArg αs c.shorter) ||
            LftVar.isBound (f_d.binders.lftArg αs c.longer)) = false →
        LftLe Γ (f_d.binders.lftArg αs c.shorter) (f_d.binders.lftArg αs c.longer) := by
  simp only [LftCtx.Satisfies, FunDecl.sig, FunDecl.instConstraints, Set.mem_ofPred_eq,
    List.mem_filter, List.mem_map, LftVarConstraint.hasBound, Bool.not_eq_eq_eq_not,
    Bool.not_true]
  constructor
  · intro h c hc hb
    exact h _ ⟨⟨c, hc, rfl⟩, hb⟩
  · rintro h _ ⟨⟨c, hc, rfl⟩, hb⟩
    exact h c hc hb

/-- At free (or erased) lifetime arguments, no instantiated endpoint is bound,
    so the instantiated constraints of a signature are all its declared
    constraints. -/
theorem FunDecl.satisfies_sig_ofOpt_iff {Γ : LftCtx} {f_d : FunDecl} {n : Nat}
    {αs : List (Option Lifetime)} {τs : List Value} :
    Γ.Satisfies (f_d.sig n (αs.map LftVar.ofOpt) τs).constraints ↔
      ∀ c ∈ f_d.lifetimeConstraints,
        LftLe Γ (LftVar.ofOpt (f_d.binders.lftArg αs c.shorter))
          (LftVar.ofOpt (f_d.binders.lftArg αs c.longer)) := by
  have hb : ∀ a : Option Lifetime, LftVar.isBound (LftVar.ofOpt a) = false := by
    rintro (_ | a)
    · rfl
    · rfl
  rw [FunDecl.satisfies_sig_iff]
  simp only [← TypeDecl.lftArg_map (f := LftVar.ofOpt) rfl, hb, Bool.or_false,
    forall_const]

/-- At present lifetime arguments, the lifetime substitution of a declaration
    agrees with its binder instantiation. -/
theorem FunDecl.lftSubst_eq_lftArg (f_d : FunDecl) (αs : List Lifetime) (α : Lifetime) :
    f_d.lftSubst αs α = f_d.binders.lftArg (αs.map some) α := by
  simp only [FunDecl.lftSubst, FunDecl.binders, TypeDecl.lftArg,
    List.findIdx?_map, Function.comp_def]
  cases f_d.lifetimes.findIdx? (fun β => β = α) with
  | none => rfl
  | some i =>
      simp only [List.getElem?_map]
      cases αs[i]? with
      | none => rfl
      | some β => rfl

/-- `FunDecl.satisfies_sig_ofOpt_iff` at present lifetime arguments, through
    `FunDecl.lftSubst`. -/
theorem FunDecl.satisfies_sig_map_some_iff {Γ : LftCtx} {f_d : FunDecl} {n : Nat}
    {αs : List Lifetime} {τs : List Value} :
    Γ.Satisfies (f_d.sig n (αs.map (fun α => some (LftVar.free α))) τs).constraints ↔
      ∀ c ∈ f_d.lifetimeConstraints,
        LftLe Γ (LftVar.ofOpt (f_d.lftSubst αs c.shorter))
          (LftVar.ofOpt (f_d.lftSubst αs c.longer)) := by
  have hmap : αs.map (fun α => some (LftVar.free α)) =
      (αs.map some).map LftVar.ofOpt := by
    simp [LftVar.ofOpt, Function.comp_def]
  rw [hmap, FunDecl.satisfies_sig_ofOpt_iff]
  simp only [FunDecl.lftSubst_eq_lftArg]


/-- The type heads reachable by shared subtyping from a function-pointer type:
    function pointers, `⊥` and type-level (mutable, shared or reserved) loans
    around them. -/
def Value.FnReachable : Value → Prop
  | .fnPtr _ _ _ _ => True
  | .bot _ => True
  | .mutLoan _ τ => τ.FnReachable
  | .shrLoan _ τ => τ.FnReachable
  | .resLoan _ _ _ _ τ_f => τ_f.FnReachable
  | _ => False

/-- Shared subtyping out of a function-pointer type only reaches function
    pointers, `⊥` and type-level loans around them. -/
theorem SharedSubtype.fnReachable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') :
    τ.FnReachable → τ'.FnReachable := by
  refine @SharedSubtype.rec D Δ
      (fun _ τ τ' _ => τ.FnReachable → τ'.FnReachable)
      (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse Γ τ τ' h
  case sRefl =>
    intro Γ v₀ τ he hr
    subst he
    exact hr
  case sTransRule =>
    intro Γ τ₀ τ₁ τ₂ _ _ ih₁ ih₂ hr
    exact ih₂ (ih₁ hr)
  case sMutLoan =>
    intro Γ v₀ v₁ α β τ τ' he he' _ _ ih hr
    subst he he'
    exact ih hr
  case sShrLoan =>
    intro Γ v₀ v₁ α β τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sMutLoanDeadLeft =>
    intro Γ v₀ v₁ α τ τ' he he' _ _ ih hr
    subst he he'
    exact ih hr
  case sShrLoanLeft =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sMutLoanRight =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sShrLoanRight =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sResLoan =>
    intro Γ v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he he' _ _ _ _ _ _ ih hr
    subst he he'
    exact ih hr
  case sResLoanActivate =>
    intro Γ v₀ v₁ α β τ_p τ_c τ_f he he' _ _ _ hr
    subst he he'
    exact hr
  case sResLoanDeadRight =>
    intro Γ v₀ v₁ α β τ_p τ_c τ_f he he' _ _ _ hr
    subst he he'
    exact hr
  case sBot =>
    intro Γ v₀ v₁ τ τ_p _ he' _ _
    subst he'
    trivial
  case sFnPtr =>
    intros
    subst_vars
    trivial
  case sLiteralValue | sMutBorrow | sShrBorrow | sResBorrow | sResBorrowActivate
    | sResBorrowRight | sBox | sTuple
    | sAdt | sCons | sConsAdt | sAdtStruct | sSymbolicElim | sSymbolicSubtype
    | sIfThenElse =>
    intros
    subst_vars
    simp_all [Value.FnReachable]
  case sCovariant | sContravariant | sInvariant | refl | transRule | literalValue
    | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resBorrowActivate
    | resBorrowRight | resLoan | resLoanActivate | resLoanDeadRight | shrLoanSubsumed
    | box | tuple | bot | mutLoanDeadLeft | shrLoanDeadLeft | mutLoanRight | mutLoanSame
    | shrLoanRight | adt | cons | consAdt | adtStruct | fnPtr | symbolicElim
    | symbolicSubtype | ifThenElse | covariant | contravariant | invariant | fVar | fBox
    | fTuple | fLit | fMutBorrow | fShrBorrow | fMutLoan | fShrLoan | fResBorrow
    | fResLoan | fAdt | fCons | fStruct | fBot | fFnPtr | fSymbolic | fIfThenElse =>
    intros
    trivial

/-- The shared views of a function-pointer type, relative to a lifetime
    context: function pointers, `⊥`, and type-level loans around them, where a
    mutable loan is only entered once its lifetime is dead and a reserved loan's
    reservation is dead (so BC cannot enter its current type). -/
def Value.FnView (Γ : LftCtx) : Value → Prop
  | .fnPtr _ _ _ _ => True
  | .bot _ => True
  | .mutLoan α τ => LftDead Γ α → τ.FnView Γ
  | .shrLoan _ τ => τ.FnView Γ
  | .resLoan α _ _ β τ_f => LftDead Γ α ∧ (LftDead Γ β → τ_f.FnView Γ)
  | _ => False

/-- Shared subtyping out of a function-pointer view stays a function-pointer
    view. -/
theorem SharedSubtype.fnView {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') :
    τ.FnView Γ → τ'.FnView Γ := by
  refine @SharedSubtype.rec D Δ
      (fun Γ τ τ' _ => τ.FnView Γ → τ'.FnView Γ)
      (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse Γ τ τ' h
  case sRefl =>
    intro Γ v₀ τ he hr
    subst he
    exact hr
  case sTransRule =>
    intro Γ τ₀ τ₁ τ₂ _ _ ih₁ ih₂ hr
    exact ih₂ (ih₁ hr)
  case sMutLoan =>
    intro Γ v₀ v₁ α β τ τ' he he' hle _ ih hr
    subst he he'
    intro hd
    exact ih (hr (hd.leDead hle))
  case sShrLoan =>
    intro Γ v₀ v₁ α β τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sResLoan =>
    intro Γ v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he he' hge hle _ _ _ _ ih hr
    subst he he'
    exact ⟨hr.1.leDead hge, fun hd => ih (hr.2 (hd.leDead hle))⟩
  case sResLoanActivate =>
    intro Γ v₀ v₁ α β τ_p τ_c τ_f he he' _ _ _ hr
    subst he he'
    exact hr.2
  case sResLoanDeadRight =>
    intro Γ v₀ v₁ α β τ_p τ_c τ_f he he' hd _ _ hr
    subst he he'
    exact ⟨hd, hr⟩
  case sMutLoanDeadLeft =>
    intro Γ v₀ v₁ α τ τ' he he' hd _ ih hr
    subst he he'
    exact ih (hr hd)
  case sShrLoanLeft =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sMutLoanRight =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    intro hd
    rw [LftCtx.kill_eq_of_dead hd] at ih
    exact ih hr
  case sShrLoanRight =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sBot =>
    intro Γ v₀ v₁ τ τ_p _ he' _ _
    subst he'
    trivial
  case sFnPtr =>
    intros
    subst_vars
    trivial
  case sLiteralValue | sMutBorrow | sShrBorrow | sResBorrow | sResBorrowActivate
    | sResBorrowRight | sBox | sTuple
    | sAdt | sCons | sConsAdt | sAdtStruct | sSymbolicElim | sSymbolicSubtype
    | sIfThenElse =>
    intros
    subst_vars
    simp_all [Value.FnView]
  case sCovariant | sContravariant | sInvariant | refl | transRule | literalValue
    | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resBorrowActivate
    | resBorrowRight | resLoan | resLoanActivate | resLoanDeadRight | shrLoanSubsumed
    | box | tuple | bot | mutLoanDeadLeft | shrLoanDeadLeft | mutLoanRight | mutLoanSame
    | shrLoanRight | adt | cons | consAdt | adtStruct | fnPtr | symbolicElim
    | symbolicSubtype | ifThenElse | covariant | contravariant | invariant | fVar | fBox
    | fTuple | fLit | fMutBorrow | fShrBorrow | fMutLoan | fShrLoan | fResBorrow
    | fResLoan | fAdt | fCons | fStruct | fBot | fFnPtr | fSymbolic | fIfThenElse =>
    intros
    trivial

/-- As `Value.FnView`, where every reachable function-pointer head binds `n`
    lifetimes. -/
def Value.FnArity (n : Nat) (Γ : LftCtx) : Value → Prop
  | .fnPtr n' _ _ _ => n' = n
  | .bot _ => True
  | .mutLoan α τ => LftDead Γ α → τ.FnArity n Γ
  | .shrLoan _ τ => τ.FnArity n Γ
  | .resLoan α _ _ β τ_f => LftDead Γ α ∧ (LftDead Γ β → τ_f.FnArity n Γ)
  | _ => False

/-- Shared subtyping preserves the binder arity of the reachable
    function-pointer heads (`SharedSubtype-FnPtr` relates pointers binding the
    same number of lifetimes). -/
theorem SharedSubtype.fnArity {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {n : Nat} {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') :
    τ.FnArity n Γ → τ'.FnArity n Γ := by
  refine @SharedSubtype.rec D Δ
      (fun Γ τ τ' _ => τ.FnArity n Γ → τ'.FnArity n Γ)
      (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse Γ τ τ' h
  case sRefl =>
    intro Γ v₀ τ he hr
    subst he
    exact hr
  case sTransRule =>
    intro Γ τ₀ τ₁ τ₂ _ _ ih₁ ih₂ hr
    exact ih₂ (ih₁ hr)
  case sMutLoan =>
    intro Γ v₀ v₁ α β τ τ' he he' hle _ ih hr
    subst he he'
    intro hd
    exact ih (hr (hd.leDead hle))
  case sShrLoan =>
    intro Γ v₀ v₁ α β τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sResLoan =>
    intro Γ v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he he' hge hle _ _ _ _ ih hr
    subst he he'
    exact ⟨hr.1.leDead hge, fun hd => ih (hr.2 (hd.leDead hle))⟩
  case sResLoanActivate =>
    intro Γ v₀ v₁ α β τ_p τ_c τ_f he he' _ _ _ hr
    subst he he'
    exact hr.2
  case sResLoanDeadRight =>
    intro Γ v₀ v₁ α β τ_p τ_c τ_f he he' hd _ _ hr
    subst he he'
    exact ⟨hd, hr⟩
  case sMutLoanDeadLeft =>
    intro Γ v₀ v₁ α τ τ' he he' hd _ ih hr
    subst he he'
    exact ih (hr hd)
  case sShrLoanLeft =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sMutLoanRight =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    intro hd
    rw [LftCtx.kill_eq_of_dead hd] at ih
    exact ih hr
  case sShrLoanRight =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih hr
    subst he he'
    exact ih hr
  case sBot =>
    intro Γ v₀ v₁ τ τ_p _ he' _ _
    subst he'
    trivial
  case sFnPtr =>
    intros
    subst_vars
    rfl
  case sLiteralValue | sMutBorrow | sShrBorrow | sResBorrow | sResBorrowActivate
    | sResBorrowRight | sBox | sTuple
    | sAdt | sCons | sConsAdt | sAdtStruct | sSymbolicElim | sSymbolicSubtype
    | sIfThenElse =>
    intros
    subst_vars
    simp_all [Value.FnArity]
  case sCovariant | sContravariant | sInvariant | refl | transRule | literalValue
    | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resBorrowActivate
    | resBorrowRight | resLoan | resLoanActivate | resLoanDeadRight | shrLoanSubsumed
    | box | tuple | bot | mutLoanDeadLeft | shrLoanDeadLeft | mutLoanRight | mutLoanSame
    | shrLoanRight | adt | cons | consAdt | adtStruct | fnPtr | symbolicElim
    | symbolicSubtype | ifThenElse | covariant | contravariant | invariant | fVar | fBox
    | fTuple | fLit | fMutBorrow | fShrBorrow | fMutLoan | fShrLoan | fResBorrow
    | fResLoan | fAdt | fCons | fStruct | fBot | fFnPtr | fSymbolic | fIfThenElse =>
    intros
    trivial

/-- The shared views of a function-pointer type `φ` that keep track of the
    shared subtyping relation: as `Value.FnView`, where every reachable
    function-pointer head is a shared supertype of `φ`. -/
def Value.FnSubView (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (φ : Value) : Value → Prop
  | .fnPtr n C τs τ => SharedSubtype D Δ Γ φ (.fnPtr n C τs τ)
  | .bot _ => True
  | .mutLoan α τ => LftDead Γ α → Value.FnSubView D Δ Γ φ τ
  | .shrLoan _ τ => Value.FnSubView D Δ Γ φ τ
  | .resLoan α _ _ β τ_f => LftDead Γ α ∧ (LftDead Γ β → Value.FnSubView D Δ Γ φ τ_f)
  | _ => False

/-- Shared subtyping out of a function-pointer view stays a function-pointer
    view, and the reachable function-pointer heads stay shared supertypes. -/
theorem SharedSubtype.fnSubView {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {τ τ' : Value} (h : SharedSubtype D Δ Γ τ τ') :
    ∀ φ, Value.FnSubView D Δ Γ φ τ → Value.FnSubView D Δ Γ φ τ' := by
  refine @SharedSubtype.rec D Δ
      (fun Γ τ τ' _ => ∀ φ, Value.FnSubView D Δ Γ φ τ → Value.FnSubView D Δ Γ φ τ')
      (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True) (fun _ _ _ _ _ => True)
      (fun _ _ _ _ _ => True)
      ?sRefl ?sTransRule ?sLiteralValue ?sMutBorrow ?sShrBorrow ?sMutLoan ?sShrLoan
      ?sResBorrow ?sResBorrowActivate ?sResBorrowRight ?sResLoan ?sResLoanActivate
      ?sResLoanDeadRight ?sBox ?sTuple ?sBot ?sMutLoanDeadLeft ?sShrLoanLeft
      ?sMutLoanRight ?sShrLoanRight ?sAdt ?sCons ?sConsAdt ?sAdtStruct ?sFnPtr
      ?sSymbolicElim ?sSymbolicSubtype ?sIfThenElse ?sCovariant ?sContravariant
      ?sInvariant ?refl ?transRule ?literalValue ?mutBorrow ?shrBorrow ?mutLoan
      ?shrLoan ?resBorrow ?resBorrowActivate ?resBorrowRight ?resLoan ?resLoanActivate
      ?resLoanDeadRight ?shrLoanSubsumed ?box ?tuple ?bot ?mutLoanDeadLeft
      ?shrLoanDeadLeft ?mutLoanRight ?mutLoanSame ?shrLoanRight ?adt ?cons ?consAdt
      ?adtStruct ?fnPtr ?symbolicElim ?symbolicSubtype ?ifThenElse ?covariant
      ?contravariant ?invariant ?fVar ?fBox ?fTuple ?fLit ?fMutBorrow ?fShrBorrow
      ?fMutLoan ?fShrLoan ?fResBorrow ?fResLoan ?fAdt ?fCons ?fStruct ?fBot ?fFnPtr
      ?fSymbolic ?fIfThenElse Γ τ τ' h
  case sRefl =>
    intro Γ v₀ τ he φ hr
    subst he
    exact hr
  case sTransRule =>
    intro Γ τ₀ τ₁ τ₂ _ _ ih₁ ih₂ φ hr
    exact ih₂ φ (ih₁ φ hr)
  case sMutLoan =>
    intro Γ v₀ v₁ α β τ τ' he he' hle _ ih φ hr
    subst he he'
    intro hd
    exact ih φ (hr (hd.leDead hle))
  case sShrLoan =>
    intro Γ v₀ v₁ α β τ τ' he he' _ ih φ hr
    subst he he'
    exact ih φ hr
  case sResLoan =>
    intro Γ v₀ v₁ α α' β β' τ_p τ'_p τ_c τ'_c τ_f τ'_f he he' hge hle _ _ _ _ ih φ hr
    subst he he'
    exact ⟨hr.1.leDead hge, fun hd => ih φ (hr.2 (hd.leDead hle))⟩
  case sResLoanActivate =>
    intro Γ v₀ v₁ α β τ_p τ_c τ_f he he' _ _ _ φ hr
    subst he he'
    exact hr.2
  case sResLoanDeadRight =>
    intro Γ v₀ v₁ α β τ_p τ_c τ_f he he' hd _ _ φ hr
    subst he he'
    exact ⟨hd, hr⟩
  case sMutLoanDeadLeft =>
    intro Γ v₀ v₁ α τ τ' he he' hd _ ih φ hr
    subst he he'
    exact ih φ (hr hd)
  case sShrLoanLeft =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih φ hr
    subst he he'
    exact ih φ hr
  case sMutLoanRight =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih φ hr
    subst he he'
    intro hd
    rw [LftCtx.kill_eq_of_dead hd] at ih
    exact ih φ hr
  case sShrLoanRight =>
    intro Γ v₀ v₁ α τ τ' he he' _ ih φ hr
    subst he he'
    exact ih φ hr
  case sBot =>
    intro Γ v₀ v₁ τ τ_p _ he' _ φ _
    subst he'
    trivial
  case sFnPtr =>
    intro Γ v₀ v₁ n C C' τs τs' τ τ' he he' hlen L hC hargs hout _ _ φ hr
    subst he he'
    exact .transRule hr (.fnPtr rfl rfl hlen L hC hargs hout)
  case sLiteralValue | sMutBorrow | sShrBorrow | sResBorrow | sResBorrowActivate
    | sResBorrowRight | sBox | sTuple
    | sAdt | sCons | sConsAdt | sAdtStruct | sSymbolicElim | sSymbolicSubtype
    | sIfThenElse =>
    intros
    subst_vars
    simp_all [Value.FnSubView]
  case sCovariant | sContravariant | sInvariant | refl | transRule | literalValue
    | mutBorrow | shrBorrow | mutLoan | shrLoan | resBorrow | resBorrowActivate
    | resBorrowRight | resLoan | resLoanActivate | resLoanDeadRight | shrLoanSubsumed
    | box | tuple | bot | mutLoanDeadLeft | shrLoanDeadLeft | mutLoanRight | mutLoanSame
    | shrLoanRight | adt | cons | consAdt | adtStruct | fnPtr | symbolicElim
    | symbolicSubtype | ifThenElse | covariant | contravariant | invariant | fVar | fBox
    | fTuple | fLit | fMutBorrow | fShrBorrow | fMutLoan | fShrLoan | fResBorrow
    | fResLoan | fAdt | fCons | fStruct | fBot | fFnPtr | fSymbolic | fIfThenElse =>
    intros
    trivial

/-- Copying a function-pointer view yields a function-pointer type that is a
    shared supertype of the viewed function-pointer type. -/
theorem Copy.fnSubView {D : DeclCtx} {Δ Δ' : TyVarCtx} {Γ : LftCtx} {φ τ τ' : Value}
    (hc : Copy Δ' τ τ') (hv : Value.FnSubView D Δ Γ φ τ) :
    (∃ n C τs τ_o, τ' = .fnPtr n C τs τ_o) ∧ SharedSubtype D Δ Γ φ τ' := by
  induction hc with
  | lit hs ht | var hs ht | shrBorrow hs ht | tuple hs ht | symbolic hs ht | ifThenElse hs ht =>
      subst hs
      simp only [Value.FnSubView] at hv
  | shrLoan hs _ ih =>
      subst hs
      exact ih hv
  | fnPtr hs ht =>
      subst hs ht
      exact ⟨⟨_, _, _, _, rfl⟩, hv⟩

/-- Mapping the free part of a lifetime by the option lift of a renaming is
    renaming it. -/
@[simp] theorem LftVar.mapFree_map (σ : Lifetime → Lifetime) (α : Option LftVar) :
    LftVar.mapFree (Option.map σ) α = α.map (LftVar.rename σ) := by
  rcases α with _ | (a | b)
  · rfl
  · rfl
  · rfl

/-- A lifetime renaming is the lifetime map of its option lift. -/
theorem Value.substLifetimes_eq_mapOpt (σ : Lifetime → Lifetime) :
    ∀ τ : Value, τ.substLifetimes σ = τ.mapOptLifetimes (Option.map σ) := by
  intro τ
  induction τ using Value.induct with
  | lit => simp only [Value.substLifetimes, Value.mapOptLifetimes]
  | var => simp only [Value.substLifetimes, Value.mapOptLifetimes]
  | tuple τs ih =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes]
      rw [List.map_congr_left ih]
  | mutBorrow α p c ihp ihc =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes, ihp, ihc, LftVar.mapFree_map]
  | shrBorrow α τ ih =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes, ih, LftVar.mapFree_map]
  | mutLoan α τ ih =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes, ih, LftVar.mapFree_map]
  | shrLoan α τ ih =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes, ih, LftVar.mapFree_map]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes, ihp, ihc, ihf, LftVar.mapFree_map]
  | resBorrow α p β f ihp ihf =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes, ihp, ihf, LftVar.mapFree_map]
  | box τ ih => simp only [Value.substLifetimes, Value.mapOptLifetimes, ih]
  | adt T αs τs ih =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes]
      rw [show LftVar.mapFree (Option.map σ) = Option.map (LftVar.rename σ) from
        funext (LftVar.mapFree_map σ), List.map_congr_left ih]
  | cons T n τs υs iht ihυ =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes]
      rw [List.map_congr_left iht, List.map_congr_left ihυ]
  | bot τ ih => simp only [Value.substLifetimes, Value.mapOptLifetimes, ih]
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes, ih, LftVarConstraint.mapFree,
        LftVar.mapFree_map]
      rw [List.map_congr_left ihs]
  | symbolic => simp only [Value.substLifetimes, Value.mapOptLifetimes]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.substLifetimes, Value.mapOptLifetimes, ih₀, ih₁]

/-- Moveability is preserved by a lifetime map that fixes `∅`. -/
theorem Value.isMoveable.mapOpt {D : DeclCtx} {Δ : TyVarCtx}
    {g : Option Lifetime → Option Lifetime} (hg : g none = none) :
    ∀ τ : Value, τ.isMoveable D Δ → (τ.mapOptLifetimes g).isMoveable D Δ := by
  have hg' : LftVar.mapFree g none = none := by
    simp only [LftVar.mapFree, hg]
    rfl
  have hall : ∀ τs : List Value, (∀ τ ∈ τs, τ.isMoveable D Δ →
        (τ.mapOptLifetimes g).isMoveable D Δ) →
      Values.isMoveable D Δ τs → Values.isMoveable D Δ (τs.map (Value.mapOptLifetimes g)) := by
    intro τs ih h
    induction τs with
    | nil => trivial
    | cons τ τs ihτs =>
        exact ⟨ih τ (by simp) h.1, ihτs (fun σ hσ => ih σ (by simp [hσ])) h.2⟩
  have hsel : ∀ (τs : List Value) (bs : List Bool), (∀ τ ∈ τs, τ.isMoveable D Δ →
        (τ.mapOptLifetimes g).isMoveable D Δ) →
      Values.isMoveableSel D Δ τs bs →
      Values.isMoveableSel D Δ (τs.map (Value.mapOptLifetimes g)) bs := by
    intro τs
    induction τs with
    | nil => intro _ _ _; trivial
    | cons τ τs ihτs =>
        intro bs ih h
        cases bs with
        | nil => trivial
        | cons b bs =>
            exact ⟨fun hb => ih τ (by simp) (h.1 hb),
              ihτs bs (fun σ hσ => ih σ (by simp [hσ])) h.2⟩
  intro τ
  induction τ using Value.induct with
  | lit => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | var => intro h; simpa only [Value.mapOptLifetimes, Value.isMoveable] using h
  | tuple τs ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.isMoveable] at h ⊢
      exact hall τs ih h
  | mutBorrow => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | shrBorrow => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | mutLoan α τ ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.isMoveable] at h ⊢
      exact ⟨by rw [h.1]; exact hg', ih h.2⟩
  | shrLoan α τ ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.isMoveable] at h ⊢
      exact ⟨by rw [h.1]; exact hg', ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [Value.mapOptLifetimes, Value.isMoveable] at h ⊢
      exact ⟨by rw [h.1]; exact hg', by rw [h.2.1]; exact hg', ihf h.2.2⟩
  | resBorrow => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | box => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | adt T αs τs ih =>
      intro h
      simp only [Value.mapOptLifetimes, Value.isMoveable] at h ⊢
      obtain ⟨T_d, C, hd, hC, hs⟩ := h
      exact ⟨T_d, C, hd, hC, hsel τs C ih hs⟩
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Value.mapOptLifetimes, Value.isMoveable] at h ⊢
      exact hall υs ihυ h
  | bot => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | fnPtr => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | symbolic => intro _; simp only [Value.mapOptLifetimes, Value.isMoveable]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.mapOptLifetimes, Value.isMoveable] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- `Value.isMoveable.mapOpt` for the map leaving layout annotations. -/
theorem Value.isMoveable.mapOptNoLayout {D : DeclCtx} {Δ : TyVarCtx}
    {g : Option Lifetime → Option Lifetime} (hg : g none = none) :
    ∀ τ : Value, τ.isMoveable D Δ → (τ.mapOptLifetimesNoLayout g).isMoveable D Δ := by
  have hg' : LftVar.mapFree g none = none := by
    simp only [LftVar.mapFree, hg]
    rfl
  have hall : ∀ τs : List Value, (∀ τ ∈ τs, τ.isMoveable D Δ →
        (τ.mapOptLifetimesNoLayout g).isMoveable D Δ) →
      Values.isMoveable D Δ τs → Values.isMoveable D Δ (τs.map (Value.mapOptLifetimesNoLayout g)) := by
    intro τs ih h
    induction τs with
    | nil => trivial
    | cons τ τs ihτs =>
        exact ⟨ih τ (by simp) h.1, ihτs (fun σ hσ => ih σ (by simp [hσ])) h.2⟩
  have hsel : ∀ (τs : List Value) (bs : List Bool), (∀ τ ∈ τs, τ.isMoveable D Δ →
        (τ.mapOptLifetimesNoLayout g).isMoveable D Δ) →
      Values.isMoveableSel D Δ τs bs →
      Values.isMoveableSel D Δ (τs.map (Value.mapOptLifetimesNoLayout g)) bs := by
    intro τs
    induction τs with
    | nil => intro _ _ _; trivial
    | cons τ τs ihτs =>
        intro bs ih h
        cases bs with
        | nil => trivial
        | cons b bs =>
            exact ⟨fun hb => ih τ (by simp) (h.1 hb),
              ihτs bs (fun σ hσ => ih σ (by simp [hσ])) h.2⟩
  intro τ
  induction τ using Value.induct with
  | lit => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | var => intro h; simpa only [Value.mapOptLifetimesNoLayout, Value.isMoveable] using h
  | tuple τs ih =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable] at h ⊢
      exact hall τs ih h
  | mutBorrow => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | shrBorrow => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | mutLoan α τ ih =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable] at h ⊢
      exact ⟨by rw [h.1]; exact hg', ih h.2⟩
  | shrLoan α τ ih =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable] at h ⊢
      exact ⟨by rw [h.1]; exact hg', ih h.2⟩
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable] at h ⊢
      exact ⟨by rw [h.1]; exact hg', by rw [h.2.1]; exact hg', ihf h.2.2⟩
  | resBorrow => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | box => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | adt T αs τs ih =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable] at h ⊢
      obtain ⟨T_d, C, hd, hC, hs⟩ := h
      exact ⟨T_d, C, hd, hC, hsel τs C ih hs⟩
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable] at h ⊢
      exact hall υs ihυ h
  | bot => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | fnPtr => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | symbolic => intro _; simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro h
      simp only [Value.mapOptLifetimesNoLayout, Value.isMoveable] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- Callability is transported along a lifetime map that transports both
    liveness predicates. -/
theorem Value.CallableAt.mapOpt {D : DeclCtx} {Δ : TyVarCtx}
    {live live' : Option LftVar → List Nat → Prop}
    {g : Option Lifetime → Option Lifetime}
    (hlive : ∀ α A, live α A → live' (LftVar.mapFree g α) A) :
    ∀ (τ : Value) {A : List Nat}, τ.CallableAt D Δ live A →
      (τ.mapOptLifetimes g).CallableAt D Δ live' A := by
  intro τ
  induction τ using Value.induct with
  | lit => intro _ _; simp only [Value.mapOptLifetimes, Value.CallableAt]
  | var => intro _ h; simpa only [Value.mapOptLifetimes, Value.CallableAt] using h
  | tuple τs ih =>
      intro _ h
      simp only [Value.mapOptLifetimes, Value.CallableAt] at h ⊢
      intro τ' hτ'
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.mp hτ'
      exact ih τ hτ (h τ hτ)
  | mutBorrow α p c ihp ihc =>
      intro _ h
      simp only [Value.mapOptLifetimes, Value.CallableAt] at h ⊢
      exact ⟨hlive α _ h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrow α τ ih =>
      intro _ h
      simp only [Value.mapOptLifetimes, Value.CallableAt] at h ⊢
      exact ⟨hlive α _ h.1, ih h.2⟩
  | box τ ih =>
      intro _ h
      simp only [Value.mapOptLifetimes, Value.CallableAt] at h ⊢
      exact ih h
  | adt T αs τs ih =>
      intro _ h
      simp only [Value.mapOptLifetimes, Value.CallableAt] at h ⊢
      obtain ⟨T_d, hd, hc, hα, hτ⟩ := h
      refine ⟨T_d, hd, hc, ?_, ?_⟩
      · intro α' hα'
        obtain ⟨α, hαm, rfl⟩ := List.mem_map.mp hα'
        exact hlive α _ (hα α hαm)
      · intro τ' hτ'
        obtain ⟨τ, hτm, rfl⟩ := List.mem_map.mp hτ'
        exact ih τ hτm (hτ τ hτm)
  | cons T n τs υs _ ihυ =>
      intro _ h
      simp only [Value.mapOptLifetimes, Value.CallableAt] at h ⊢
      intro υ' hυ'
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.mp hυ'
      exact ihυ υ hυ (h υ hυ)
  | fnPtr n C τs τ ihs ih =>
      intro _ h
      simp only [Value.mapOptLifetimes, Value.CallableAt] at h ⊢
      refine ⟨?_, ih h.2⟩
      intro τ' hτ'
      obtain ⟨τ₀, hτ₀, rfl⟩ := List.mem_map.mp hτ'
      exact ihs τ₀ hτ₀ (h.1 τ₀ hτ₀)
  | mutLoan | shrLoan | resLoan | resBorrow | bot | symbolic | ifThenElse =>
      intro _ h
      simp only [Value.CallableAt] at h

theorem Value.WellFormedRec.cons_transport {D : DeclCtx} {δ : TyVarCtx}
    {T : String} {n : Nat}
    {ts ts' vs vs' : List Value} (hD : D.WellFormed)
    (hw : (Value.cons T n ts vs).WellFormedRec D δ)
    (hh : List.Forall₂ (Compat D) ts ts')
    (hv : List.Forall₂ (Compat D) vs vs') :
    (Value.cons T n ts' vs').WellFormedRec D δ := by
  obtain ⟨hargs, ⟨T_d, hd, ht, hn, hlen, hfields⟩, hvalues⟩ :=
    Value.WellFormedRec.cons_iff.mp hw
  have hargs' : ∀ t ∈ ts', t.WellFormedRec D δ := by
    intro t hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    have hi' : i < ts.length := by simpa only [hh.length_eq] using hi
    exact ((hh.get hi' hi).wellFormedRec_iff hD).mp (hargs _ (List.getElem_mem hi'))
  have hheader : (Value.adt T (List.replicate T_d.lifetimes.length none) ts).WellFormedRec D δ :=
    Value.WellFormedRec.adt_iff.mpr ⟨⟨T_d, hd, by simp, ht⟩, hargs⟩
  have hheader' : (Value.adt T (List.replicate T_d.lifetimes.length none) ts').WellFormedRec D δ :=
    Value.WellFormedRec.adt_iff.mpr ⟨⟨T_d, hd, by simp, ht.trans hh.length_eq⟩, hargs'⟩
  have hshape : ts.map Value.shape = ts'.map Value.shape := by
    apply List.ext_getElem
    · simpa only [List.length_map] using hh.length_eq
    · intro i hi hi'
      simpa only [List.getElem_map, List.get_eq_getElem] using
        (hh.get (by simpa only [List.length_map] using hi)
          (by simpa only [List.length_map] using hi')).toShape
  have hlen' : (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) ts').length =
      vs'.length := by
    simpa only [TypeDecl.fieldTypes, List.length_map] using hlen.trans hv.length_eq
  apply Value.WellFormedRec.cons_iff.mpr
  refine ⟨hargs', ⟨T_d, hd, ht.trans hh.length_eq, hn, hlen', ?_⟩, ?_⟩
  · intro i hi hi'
    have hiv : i < vs.length := by simpa only [hv.length_eq] using hi'
    have hif : i < (T_d.fieldTypes n (List.replicate T_d.lifetimes.length none) ts).length := by omega
    have ht := TypeDecl.fieldTypes_compatRec hD hd hheader hheader' hshape i hif hi
    exact ht.symm.trans ((hfields i hif hiv).trans (hv.get hiv hi'))
  · intro v hv'
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hv'
    have hi₀ : i < vs.length := by simpa only [hv.length_eq] using hi
    exact (Compat.wellFormedRec_iff hD (hv.get hi₀ hi)).mp
      (hvalues _ (List.getElem_mem hi₀))

/-- `Value.WellFormedRec.cons_transport`, for well-formed (locally closed)
    types. -/
theorem Value.WellFormed.cons_transport {D : DeclCtx} {δ : TyVarCtx}
    {T : String} {n : Nat}
    {ts ts' vs vs' : List Value} (hD : D.WellFormed)
    (hw : (Value.cons T n ts vs).WellFormed D δ)
    (hh : List.Forall₂ (Compat D) ts ts')
    (hv : List.Forall₂ (Compat D) vs vs')
    (hlc : (Value.cons T n ts' vs').LC []) :
    (Value.cons T n ts' vs').WellFormed D δ :=
  ⟨hlc, Value.WellFormedRec.cons_transport hD hw.toRec hh hv⟩

/-- A lifetime map preserves compatibility. -/
theorem Value.compat_mapOptLifetimesRec {D : DeclCtx} {δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Option Lifetime → Option Lifetime) {τ : Value}
    (hw : τ.WellFormedRec D δ) : Compat D τ (τ.mapOptLifetimes σ) := by
  induction τ using Value.induct with
  | lit l => exact .refl (by simp [Value.mapOptLifetimes])
  | symbolic s l => exact .refl (by simp [Value.mapOptLifetimes])
  | fnPtr m C ts t ihs ih =>
      simp only [Value.WellFormedRec] at hw
      simp only [Value.mapOptLifetimes]
      refine .fnPtr rfl rfl (by simp) ?_ (ih hw.2)
      intro i hi
      simpa only [List.getElem_map] using ihs _ (List.getElem_mem hi) (hw.1 _ (List.getElem_mem hi))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      have hw := Value.WellFormedRec.ifThenElse_iff.mp hw
      have h₀ := ih₀ hw.2.1
      have h₁ := ih₁ hw.2.2
      simp only [Value.mapOptLifetimes]
      exact (Compat.ifThenElse rfl h₀ (hw.1.symm.trans h₀)).trans
        (Compat.ifThenElse rfl (.refl rfl)
          (h₁.symm.trans (hw.1.symm.trans h₀))).symm
  | var a => exact .refl (by simp [Value.mapOptLifetimes])
  | tuple ts ih =>
      simp only [Value.WellFormedRec] at hw
      simp only [Value.mapOptLifetimes]
      refine .tuple rfl rfl (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using ih _ (List.getElem_mem hi) (hw _ (List.getElem_mem hi))
  | mutBorrow α p c ihp ihc =>
      obtain ⟨hpc, hp, hc⟩ := Value.WellFormedRec.mutBorrow_iff.mp hw
      simp only [Value.mapOptLifetimes]
      exact .mutBorrow rfl rfl (ihp hp) (ihc hc)
  | resBorrow α p β f ihp ihf =>
      obtain ⟨hpf, hp, hf⟩ := Value.WellFormedRec.resBorrow_iff.mp hw
      simp only [Value.mapOptLifetimes]
      exact (Compat.resBorrow rfl (.mutBorrow rfl rfl (ihf hf) (ihp hp))).trans
        (Compat.resBorrow rfl (.refl rfl)).symm
  | resLoan α p c β f ihp ihc ihf =>
      obtain ⟨hpc, hpf, hp, hc, hf⟩ := Value.WellFormedRec.resLoan_iff.mp hw
      have hpc' := (ihp hp).symm.trans (hpc.trans (ihc hc))
      have hcf := hpc.symm.trans hpf
      have hcf' := (ihc hc).symm.trans (hcf.trans (ihf hf))
      simp only [Value.mapOptLifetimes]
      exact (Compat.resLoan rfl hpc hcf (ihc hc)).trans
        (Compat.resLoan rfl hpc' hcf' (.refl rfl)).symm
  | shrBorrow α τ ih =>
      simp only [Value.WellFormedRec] at hw
      simp only [Value.mapOptLifetimes]
      exact .shrBorrow rfl rfl (ih hw)
  | mutLoan α τ ih =>
      simp only [Value.WellFormedRec] at hw
      simp only [Value.mapOptLifetimes]
      exact (Compat.mutLoan rfl (ih hw)).trans (Compat.mutLoan rfl (.refl rfl)).symm
  | shrLoan α τ ih =>
      simp only [Value.WellFormedRec] at hw
      simp only [Value.mapOptLifetimes]
      exact (Compat.shrLoan rfl (ih hw)).trans (Compat.shrLoan rfl (.refl rfl)).symm
  | box τ ih =>
      simp only [Value.WellFormedRec] at hw
      simp only [Value.mapOptLifetimes]
      exact .box rfl rfl (ih hw)
  | adt T αs ts ih =>
      have hargs := (Value.WellFormedRec.adt_iff.mp hw).2
      simp only [Value.mapOptLifetimes]
      refine .adt rfl rfl (by simp) (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using ih _ (List.getElem_mem hi) (hargs _ (List.getElem_mem hi))
  | cons T n ts vs iht ihv =>
      obtain ⟨hargs, hfields, hvalues⟩ := Value.WellFormedRec.cons_iff.mp hw
      have hheader : List.Forall₂ (Compat D) ts (ts.map (Value.mapOptLifetimes σ)) := by
        apply List.forall₂_of_length_eq_of_get (by simp)
        intro i hi hi'
        simpa only [List.get_eq_getElem, List.getElem_map] using
          iht _ (List.getElem_mem hi) (hargs _ (List.getElem_mem hi))
      have hv : List.Forall₂ (Compat D) vs (vs.map (Value.mapOptLifetimes σ)) := by
        apply List.forall₂_of_length_eq_of_get (by simp)
        intro i hi hi'
        simpa only [List.get_eq_getElem, List.getElem_map] using
          ihv _ (List.getElem_mem hi) (hvalues _ (List.getElem_mem hi))
      have hw' := Value.WellFormedRec.cons_transport hD hw hheader hv
      have hshape : (Value.cons T n ts vs).shape =
          (Value.cons T n
            (ts.map (Value.mapOptLifetimes σ)) (vs.map (Value.mapOptLifetimes σ))).shape := by
        simp only [Value.shape]
        congr 1
        apply List.ext_getElem
        · simp
        · intro i hi hi'
          have hit : i < ts.length := by simpa only [List.length_map] using hi
          simpa only [List.getElem_map] using
            (iht _ (List.getElem_mem hit) (hargs _ (List.getElem_mem hit))).toShape
      simpa only [Value.mapOptLifetimes] using Compat.ofShapeRec hw hw' hshape
  | bot τ ih =>
      simp only [Value.WellFormedRec] at hw
      simp only [Value.mapOptLifetimes]
      exact (Compat.bot rfl (ih hw)).trans (Compat.bot rfl (.refl rfl)).symm

/-- `Value.compat_mapOptLifetimesRec`, for a well-formed type. -/
theorem Value.compat_mapOptLifetimes {D : DeclCtx} {δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Option Lifetime → Option Lifetime) {τ : Value}
    (hw : τ.WellFormed D δ) : Compat D τ (τ.mapOptLifetimes σ) :=
  Value.compat_mapOptLifetimesRec hD σ hw.toRec

/-- `Value.compat_mapOptLifetimes` for the map leaving layout annotations. -/
theorem Value.compat_mapOptLifetimesNoLayoutRec {D : DeclCtx} {δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Option Lifetime → Option Lifetime) {τ : Value}
    (hw : τ.WellFormedRec D δ) : Compat D τ (τ.mapOptLifetimesNoLayout σ) := by
  induction τ using Value.induct with
  | lit l => exact .refl (by simp [Value.mapOptLifetimesNoLayout])
  | symbolic s l => exact .refl (by simp [Value.mapOptLifetimesNoLayout])
  | fnPtr m C ts t ihs ih =>
      simp only [Value.WellFormedRec] at hw
      simp only [Value.mapOptLifetimesNoLayout]
      refine .fnPtr rfl rfl (by simp) ?_ (ih hw.2)
      intro i hi
      simpa only [List.getElem_map] using ihs _ (List.getElem_mem hi) (hw.1 _ (List.getElem_mem hi))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      have hw := Value.WellFormedRec.ifThenElse_iff.mp hw
      have h₀ := ih₀ hw.2.1
      have h₁ := ih₁ hw.2.2
      simp only [Value.mapOptLifetimesNoLayout]
      exact (Compat.ifThenElse rfl h₀ (hw.1.symm.trans h₀)).trans
        (Compat.ifThenElse rfl (.refl rfl)
          (h₁.symm.trans (hw.1.symm.trans h₀))).symm
  | var a => exact .refl (by simp [Value.mapOptLifetimesNoLayout])
  | tuple ts ih =>
      simp only [Value.WellFormedRec] at hw
      simp only [Value.mapOptLifetimesNoLayout]
      refine .tuple rfl rfl (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using ih _ (List.getElem_mem hi) (hw _ (List.getElem_mem hi))
  | mutBorrow α p c ihp ihc =>
      obtain ⟨hpc, hp, hc⟩ := Value.WellFormedRec.mutBorrow_iff.mp hw
      simp only [Value.mapOptLifetimesNoLayout]
      exact .mutBorrow rfl rfl (ihp hp) (ihc hc)
  | resBorrow α p β f ihp ihf =>
      obtain ⟨hpf, hp, hf⟩ := Value.WellFormedRec.resBorrow_iff.mp hw
      simp only [Value.mapOptLifetimesNoLayout]
      exact (Compat.resBorrow rfl (.mutBorrow rfl rfl (ihf hf) (ihp hp))).trans
        (Compat.resBorrow rfl (.refl rfl)).symm
  | resLoan α p c β f ihp ihc ihf =>
      obtain ⟨hpc, hpf, hp, hc, hf⟩ := Value.WellFormedRec.resLoan_iff.mp hw
      have hpc' := (ihp hp).symm.trans (hpc.trans (ihc hc))
      have hcf := hpc.symm.trans hpf
      have hcf' := (ihc hc).symm.trans (hcf.trans (ihf hf))
      simp only [Value.mapOptLifetimesNoLayout]
      exact (Compat.resLoan rfl hpc hcf (ihc hc)).trans
        (Compat.resLoan rfl hpc' hcf' (.refl rfl)).symm
  | shrBorrow α τ ih =>
      simp only [Value.WellFormedRec] at hw
      simp only [Value.mapOptLifetimesNoLayout]
      exact .shrBorrow rfl rfl (ih hw)
  | mutLoan α τ ih =>
      simp only [Value.WellFormedRec] at hw
      simp only [Value.mapOptLifetimesNoLayout]
      exact (Compat.mutLoan rfl (ih hw)).trans (Compat.mutLoan rfl (.refl rfl)).symm
  | shrLoan α τ ih =>
      simp only [Value.WellFormedRec] at hw
      simp only [Value.mapOptLifetimesNoLayout]
      exact (Compat.shrLoan rfl (ih hw)).trans (Compat.shrLoan rfl (.refl rfl)).symm
  | box τ ih =>
      simp only [Value.WellFormedRec] at hw
      simp only [Value.mapOptLifetimesNoLayout]
      exact .box rfl rfl (ih hw)
  | adt T αs ts ih =>
      have hargs := (Value.WellFormedRec.adt_iff.mp hw).2
      simp only [Value.mapOptLifetimesNoLayout]
      refine .adt rfl rfl (by simp) (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using ih _ (List.getElem_mem hi) (hargs _ (List.getElem_mem hi))
  | cons T n ts vs iht ihv =>
      obtain ⟨hargs, hfields, hvalues⟩ := Value.WellFormedRec.cons_iff.mp hw
      have hheader : List.Forall₂ (Compat D) ts ts := by
        apply List.forall₂_of_length_eq_of_get rfl
        intro i hi hi'
        exact .refl rfl
      have hv : List.Forall₂ (Compat D) vs (vs.map (Value.mapOptLifetimesNoLayout σ)) := by
        apply List.forall₂_of_length_eq_of_get (by simp)
        intro i hi hi'
        simpa only [List.get_eq_getElem, List.getElem_map] using
          ihv _ (List.getElem_mem hi) (hvalues _ (List.getElem_mem hi))
      have hw' := Value.WellFormedRec.cons_transport hD hw hheader hv
      have hshape : (Value.cons T n ts vs).shape =
          (Value.cons T n ts (vs.map (Value.mapOptLifetimesNoLayout σ))).shape := by
        simp only [Value.shape]
      simpa only [Value.mapOptLifetimesNoLayout] using Compat.ofShapeRec hw hw' hshape
  | bot τ _ =>
      exact .refl (by simp only [Value.mapOptLifetimesNoLayout])

/-- `Value.compat_mapOptLifetimesNoLayoutRec`, for a well-formed type. -/
theorem Value.compat_mapOptLifetimesNoLayout {D : DeclCtx} {δ : TyVarCtx}
    (hD : D.WellFormed) (σ : Option Lifetime → Option Lifetime) {τ : Value}
    (hw : τ.WellFormed D δ) : Compat D τ (τ.mapOptLifetimesNoLayout σ) :=
  Value.compat_mapOptLifetimesNoLayoutRec hD σ hw.toRec

/-- Replacing the dead lifetimes of a type by `∅` is an ending of its lifetimes
    (`End`). Every rule is structural, and the layout annotations of bottoms and
    constructor applications are kept. -/
theorem Value.EndLifetimes.endDead {D : DeclCtx} {Γ : LftCtx} :
    ∀ τ : Value, τ.EndLifetimes D Γ (τ.endDeadLifetimes Γ) := by
  let g : Option Lifetime → Option Lifetime := fun α => if LftDead Γ α then none else α
  have hmf : ∀ α : Option LftVar, LftVar.mapFree g α = if LftDead Γ α then none else α := by
    rintro (_ | (a | b))
    · simp [LftVar.mapFree, g, LftDead.empty]
    · by_cases hd : LftDead Γ (some (LftVar.free a))
      · simp [LftVar.mapFree, g, hd]
      · simp [LftVar.mapFree, g, hd]
    · have hnd : ¬ LftDead Γ (some (LftVar.bound b)) := by
        intro hd
        cases hd
      simp only [LftVar.mapFree, if_neg hnd]
  have hgd : ∀ {α : Option LftVar}, LftDead Γ α → LftVar.mapFree g α = none := by
    intro α hd
    rw [hmf, if_pos hd]
  have hgl : ∀ {α : Option LftVar}, ¬ LftDead Γ α → LftVar.mapFree g α = α := by
    intro α hd
    rw [hmf, if_neg hd]
  intro τ
  show τ.EndLifetimes D Γ (τ.mapOptLifetimesNoLayout g)
  induction τ using Value.induct with
  | lit l =>
      exact .lit rfl (by simp only [Value.mapOptLifetimesNoLayout])
  | var a =>
      exact .var rfl (by simp only [Value.mapOptLifetimesNoLayout])
  | symbolic s l =>
      exact .symbolic rfl (by simp only [Value.mapOptLifetimesNoLayout])
  | tuple τs ih =>
      refine .tuple (τs' := τs.map (fun τ => τ.mapOptLifetimesNoLayout g)) rfl
        (by simp only [Value.mapOptLifetimesNoLayout])
        (by simp) ?_
      intro i hi
      simpa only [List.getElem_map] using ih _ (List.getElem_mem hi)
  | mutBorrow α p c ihp ihc =>
      by_cases hd : LftDead Γ α
      · refine .mutBorrowDead rfl ?_ hd ihp ihc
        simp only [Value.mapOptLifetimesNoLayout, hgd hd]
      · refine .mutBorrowLive rfl ?_ hd ihp ihc
        simp only [Value.mapOptLifetimesNoLayout, hgl hd]
  | shrBorrow α τ ih =>
      by_cases hd : LftDead Γ α
      · refine .shrBorrowDead rfl ?_ hd ih
        simp only [Value.mapOptLifetimesNoLayout, hgd hd]
      · refine .shrBorrowLive rfl ?_ hd ih
        simp only [Value.mapOptLifetimesNoLayout, hgl hd]
  | mutLoan α τ ih =>
      by_cases hd : LftDead Γ α
      · refine .mutLoanDead rfl ?_ hd ih
        simp only [Value.mapOptLifetimesNoLayout, hgd hd]
      · refine .mutLoanLive rfl ?_ hd ih
        simp only [Value.mapOptLifetimesNoLayout, hgl hd]
  | shrLoan α τ ih =>
      by_cases hd : LftDead Γ α
      · refine .shrLoanDead rfl ?_ hd ih
        simp only [Value.mapOptLifetimesNoLayout, hgd hd]
      · refine .shrLoanLive rfl ?_ hd ih
        simp only [Value.mapOptLifetimesNoLayout, hgl hd]
  | resLoan α p c β f ihp ihc ihf =>
      exact .resLoan rfl (by simp only [Value.mapOptLifetimesNoLayout])
        (hmf α) (hmf β) ihp ihc ihf
  | resBorrow α p β f ihp ihf =>
      exact .resBorrow rfl (by simp only [Value.mapOptLifetimesNoLayout])
        (hmf α) (hmf β) ihp ihf
  | box τ ih =>
      exact .box rfl (by simp only [Value.mapOptLifetimesNoLayout]) ih
  | adt T αs τs ih =>
      refine .adt (τs' := τs.map (fun τ => τ.mapOptLifetimesNoLayout g)) rfl
        (by simp only [Value.mapOptLifetimesNoLayout, endLftArgs, ← funext hmf])
        (by simp) ?_
      intro j hj
      simpa only [List.getElem_map] using ih _ (List.getElem_mem hj)
  | cons T n τs υs _ ihυ =>
      refine .cons (τs' := τs)
        (υs' := υs.map (fun υ => υ.mapOptLifetimesNoLayout g)) rfl
        (by simp only [Value.mapOptLifetimesNoLayout])
        rfl (fun _ _ => .refl rfl) (by simp) ?_
      intro k hk
      simpa only [List.getElem_map] using ihυ _ (List.getElem_mem hk)
  | bot τ _ =>
      exact .bot (τ'₀ := τ) rfl
        (by simp only [Value.mapOptLifetimesNoLayout]) (.refl rfl)
  | fnPtr n C τs τ ihs ih =>
      refine .fnPtr (τs' := τs.map (fun τ => τ.mapOptLifetimesNoLayout g)) rfl
        ?_ (by simp) ?_ ih
      · simp only [Value.mapOptLifetimesNoLayout, Value.fnPtr.injEq, true_and, and_true]
        simp only [endConstraints, LftVarConstraint.mapFree, hmf]
      · intro k hk
        simpa only [List.getElem_map] using ihs _ (List.getElem_mem hk)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      exact .ifThenElse rfl (by simp only [Value.mapOptLifetimesNoLayout])
        ih₀ ih₁

/-- The type-argument lookup commutes with mapping the arguments. -/
private theorem TypeDecl.tyArg_map {T_d : TypeDecl} {τs : List Value} {e : Value → Value}
    {a : String} : T_d.tyArg (τs.map e) a = (T_d.tyArg τs a).map e := by
  cases h : T_d.typeVars.findIdx? (fun b => b.name = a) with
  | none => simp [TypeDecl.tyArg, h]
  | some j => simp [TypeDecl.tyArg, h, List.getElem?_map]

/-- Shifting does not change a lifetime without bound part. -/
@[simp] theorem LftVar.ofOpt_map_shift (c : Nat) (a : Option Lifetime) :
    (LftVar.ofOpt a).map (LftVar.shift c) = LftVar.ofOpt a := by
  rcases a with _ | a
  · rfl
  · rfl

/-- Mapping the free part of a lifetime commutes with shifting its bound part. -/
theorem LftVar.mapFree_map_shift (g : Option Lifetime → Option Lifetime) (c : Nat)
    (a : Option LftVar) :
    LftVar.mapFree g (a.map (LftVar.shift c)) = (LftVar.mapFree g a).map (LftVar.shift c) := by
  rcases a with _ | (a | ⟨d, i⟩)
  · exact (LftVar.ofOpt_map_shift c _).symm
  · exact (LftVar.ofOpt_map_shift c _).symm
  · by_cases h : c ≤ d
    · simp [LftVar.shift, h, LftVar.mapFree]
    · simp [LftVar.shift, h, LftVar.mapFree]

/-- A layout-preserving lifetime map commutes with shifting. -/
theorem Value.mapOptLifetimesNoLayout_shiftLft (g : Option Lifetime → Option Lifetime)
    (τ : Value) : ∀ c, (τ.shiftLft c).mapOptLifetimesNoLayout g =
      (τ.mapOptLifetimesNoLayout g).shiftLft c := by
  apply Value.rec
    (motive_1 := fun τ => ∀ c, (τ.shiftLft c).mapOptLifetimesNoLayout g =
      (τ.mapOptLifetimesNoLayout g).shiftLft c)
    (motive_2 := fun τs => ∀ c, (τs.map (Value.shiftLft c)).map (Value.mapOptLifetimesNoLayout g) =
      (τs.map (Value.mapOptLifetimesNoLayout g)).map (Value.shiftLft c))
    (t := τ)
  case lit | var | symbolic =>
    intros
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout]
  case tuple =>
    intro τs ih c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout, ih]
  case mutBorrow =>
    intro α p q ihp ihq c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout, ihp, ihq, LftVar.mapFree_map_shift]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout, ih, LftVar.mapFree_map_shift]
  case box =>
    intro τ ih c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout, ih]
  case bot =>
    intro τ _ c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout]
  case resBorrow =>
    intro α p β f ihp ihf c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout, ihp, ihf, LftVar.mapFree_map_shift]
  case resLoan =>
    intro α p q β f ihp ihq ihf c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout, ihp, ihq, ihf,
      LftVar.mapFree_map_shift]
  case adt =>
    intro T αs τs ih c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout, ih, List.map_map,
      Function.comp_def, LftVar.mapFree_map_shift]
  case cons =>
    intro T n τs υs _ ihυ c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout, ihυ]
  case fnPtr =>
    intro n C τs τ ihs ih c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout, ihs, ih, LftVarConstraint.shift,
      LftVarConstraint.mapFree, List.map_map, Function.comp_def, LftVar.mapFree_map_shift]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ c
    simp only [Value.shiftLft, Value.mapOptLifetimesNoLayout, ih₀, ih₁]
  case nil => intro c; rfl
  case cons =>
    intro τ τs ih ihs c
    simp only [List.map_cons, ih, ihs]

/-- A bound lifetime is never dead. -/
private theorem not_lftDead_bound {Γ : LftCtx} (b : BoundLft) :
    ¬ LftDead Γ (some (LftVar.bound b)) := by
  intro hd
  cases hd

/-- Ending lifetime arguments commutes with shifting them under a binder. -/
private theorem endLftArgs_shift (Γ : LftCtx) (αs : List (Option LftVar)) :
    (endLftArgs Γ αs).map (·.map (LftVar.shift 0)) =
      endLftArgs Γ (αs.map (·.map (LftVar.shift 0))) := by
  simp only [endLftArgs, List.map_map]
  refine List.map_congr_left (fun α _ => ?_)
  rcases α with _ | (a | ⟨d, i⟩)
  · simp [LftDead.empty]
  · by_cases hd : LftDead Γ (some (LftVar.free a))
    · simp [hd, LftVar.shift]
    · simp [hd, LftVar.shift]
  · simp [not_lftDead_bound, LftVar.shift]

/-- Ending the lifetimes of an instantiated declared type: instantiating with
    the ended lifetime arguments and the type arguments whose dead lifetimes
    are replaced by `∅` is an ending of the original instantiation. The layout annotations are related
    through the compatibility of their own endings. -/
theorem Value.substDecl_endLifetimes {D : DeclCtx} (hD : D.WellFormed) {δ : TyVarCtx}
    {Γ : LftCtx} {T_d : TypeDecl} :
    ∀ τ : Value, ∀ {αs : List (Option LftVar)} {τs : List Value},
      (τ.substDecl T_d αs τs).WellFormedRec D δ →
      (τ.substDecl T_d αs τs).EndLifetimes D Γ
        (τ.substDecl T_d (endLftArgs Γ αs) (τs.map (Value.endDeadLifetimes Γ))) := by
  have hx : ∀ (αs : List (Option LftVar)) (b : Option LftVar),
      T_d.substLftVar (endLftArgs Γ αs) b =
        if LftDead Γ (T_d.substLftVar αs b) then none else T_d.substLftVar αs b := by
    rintro αs (_ | (a | b))
    · simp [TypeDecl.substLftVar, LftDead.empty]
    · have hg : (fun α : Option LftVar => if LftDead Γ α then none else α) none = none := by
        simp [LftDead.empty]
      simp only [TypeDecl.substLftVar, endLftArgs]
      exact (TypeDecl.lftArg_map (f := fun α => if LftDead Γ α then none else α) hg).symm
    · simp only [TypeDecl.substLftVar]
      exact (if_neg (not_lftDead_bound b)).symm
  have hcomp : ∀ {σ σ' : Value}, σ.EndLifetimes D Γ σ' → σ.WellFormedRec D δ →
      Compat D σ σ' := fun he hw =>
    (he.wellFormedRec_compat hD (Δ := δ)).2 hw
  intro τ
  induction τ using Value.induct with
  | lit l =>
      intro αs τs _
      exact .lit (l := l) (by simp only [Value.substDecl])
        (by simp only [Value.substDecl])
  | symbolic s l =>
      intro αs τs _
      exact .symbolic (s := s) (τ_lit := l) (by simp only [Value.substDecl])
        (by simp only [Value.substDecl])
  | var a =>
      intro αs τs _
      simp only [Value.substDecl, TypeDecl.tyArg_map]
      cases T_d.tyArg τs a with
      | none => exact .var rfl (by simp only [Option.map_none, Option.getD_none])
      | some τ_j => exact Value.EndLifetimes.endDead τ_j
  | tuple vs ih =>
      intro αs τs hw
      simp only [Value.substDecl] at hw ⊢
      rw [Value.WellFormedRec.tuple_iff] at hw
      refine .tuple rfl rfl (by simp) ?_
      intro i hi
      have hi' : i < vs.length := by simpa using hi
      simpa only [List.getElem_map, Function.comp_apply] using
        ih _ (List.getElem_mem hi') (hw _ (List.mem_map_of_mem (List.getElem_mem hi')))
  | mutBorrow a p c ihp ihc =>
      intro αs τs hw
      simp only [Value.substDecl] at hw ⊢
      obtain ⟨-, hp, hc⟩ := Value.WellFormedRec.mutBorrow_iff.mp hw
      rw [hx αs a]
      by_cases hd : LftDead Γ (T_d.substLftVar αs a)
      · rw [if_pos hd]
        exact .mutBorrowDead rfl rfl hd (ihp hp) (ihc hc)
      · rw [if_neg hd]
        exact .mutBorrowLive rfl rfl hd (ihp hp) (ihc hc)
  | shrBorrow a τ ih =>
      intro αs τs hw
      simp only [Value.substDecl] at hw ⊢
      rw [Value.WellFormedRec] at hw
      rw [hx αs a]
      by_cases hd : LftDead Γ (T_d.substLftVar αs a)
      · rw [if_pos hd]
        exact .shrBorrowDead rfl rfl hd (ih hw)
      · rw [if_neg hd]
        exact .shrBorrowLive rfl rfl hd (ih hw)
  | mutLoan a τ ih =>
      intro αs τs hw
      simp only [Value.substDecl] at hw ⊢
      rw [Value.WellFormedRec] at hw
      rw [hx αs a]
      by_cases hd : LftDead Γ (T_d.substLftVar αs a)
      · rw [if_pos hd]
        exact .mutLoanDead rfl rfl hd (ih hw)
      · rw [if_neg hd]
        exact .mutLoanLive rfl rfl hd (ih hw)
  | shrLoan a τ ih =>
      intro αs τs hw
      simp only [Value.substDecl] at hw ⊢
      rw [Value.WellFormedRec] at hw
      rw [hx αs a]
      by_cases hd : LftDead Γ (T_d.substLftVar αs a)
      · rw [if_pos hd]
        exact .shrLoanDead rfl rfl hd (ih hw)
      · rw [if_neg hd]
        exact .shrLoanLive rfl rfl hd (ih hw)
  | resLoan a p c b f ihp ihc ihf =>
      intro αs τs hw
      simp only [Value.substDecl] at hw ⊢
      obtain ⟨-, -, hp, hc, hf⟩ := Value.WellFormedRec.resLoan_iff.mp hw
      rw [hx αs a, hx αs b]
      exact .resLoan rfl rfl rfl rfl (ihp hp) (ihc hc) (ihf hf)
  | resBorrow a p b f ihp ihf =>
      intro αs τs hw
      simp only [Value.substDecl] at hw ⊢
      obtain ⟨-, hp, hf⟩ := Value.WellFormedRec.resBorrow_iff.mp hw
      rw [hx αs a, hx αs b]
      exact .resBorrow rfl rfl rfl rfl (ihp hp) (ihf hf)
  | box τ ih =>
      intro αs τs hw
      simp only [Value.substDecl] at hw ⊢
      rw [Value.WellFormedRec] at hw
      exact .box rfl rfl (ih hw)
  | bot τ ih =>
      intro αs τs hw
      simp only [Value.substDecl] at hw ⊢
      rw [Value.WellFormedRec] at hw
      exact .bot rfl rfl (hcomp (ih hw) hw)
  | adt U βs υs ih =>
      intro αs τs hw
      simp only [Value.substDecl] at hw ⊢
      have hargs := (Value.WellFormedRec.adt_iff.mp hw).2
      refine .adt (τs' := υs.map (Value.substDecl T_d (endLftArgs Γ αs) (τs.map (Value.endDeadLifetimes Γ))))
        rfl ?_ (by simp) ?_
      · simp only [endLftArgs, List.map_map]
        congr 1
        apply List.map_congr_left
        intro b _
        exact hx αs b
      · intro j hj
        have hj' : j < υs.length := by simpa using hj
        simpa only [List.getElem_map, Function.comp_apply] using
          ih _ (List.getElem_mem hj') (hargs _ (List.mem_map_of_mem (List.getElem_mem hj')))
  | cons U n υs ws ihυ ihw =>
      intro αs τs hw
      simp only [Value.substDecl] at hw ⊢
      obtain ⟨hargs, -, hvalues⟩ := Value.WellFormedRec.cons_iff.mp hw
      refine .cons
        (τs' := υs.map (Value.substDecl T_d (endLftArgs Γ αs) (τs.map (Value.endDeadLifetimes Γ))))
        (υs' := ws.map (Value.substDecl T_d (endLftArgs Γ αs) (τs.map (Value.endDeadLifetimes Γ))))
        rfl rfl (by simp) ?_ (by simp) ?_
      · intro j hj
        have hj' : j < υs.length := by simpa using hj
        have hwj := hargs _ (List.mem_map_of_mem (List.getElem_mem hj'))
        simpa only [List.getElem_map] using hcomp (ihυ _ (List.getElem_mem hj') hwj) hwj
      · intro k hk
        have hk' : k < ws.length := by simpa using hk
        simpa only [List.getElem_map, Function.comp_apply] using
          ihw _ (List.getElem_mem hk') (hvalues _ (List.mem_map_of_mem (List.getElem_mem hk')))
  | fnPtr n C vs τ ihs ih =>
      intro αs τs hw
      have hτs : τs.map (Value.shiftLft 0 ∘ Value.endDeadLifetimes Γ) =
          (τs.map (Value.shiftLft 0)).map (Value.endDeadLifetimes Γ) := by
        rw [List.map_map]
        refine List.map_congr_left (fun σ _ => ?_)
        simp only [Function.comp_apply, Value.endDeadLifetimes]
        exact (Value.mapOptLifetimesNoLayout_shiftLft _ σ 0).symm
      simp only [Value.substDecl, List.map_map] at hw ⊢
      rw [endLftArgs_shift, hτs]
      rw [Value.WellFormedRec.fnPtr_iff] at hw
      refine .fnPtr (τs' := vs.map (Value.substDecl T_d (endLftArgs Γ (αs.map (·.map (LftVar.shift 0))))
            ((τs.map (Value.shiftLft 0)).map (Value.endDeadLifetimes Γ))))
        rfl ?_ (by simp) ?_ (ih hw.2)
      · simp only [Value.fnPtr.injEq, true_and, and_true, endConstraints,
          TypeDecl.substConstraints, List.map_map]
        congr 1
        funext c
        simp only [Function.comp_apply, hx]
      · intro k hk
        have hk' : k < vs.length := by simpa using hk
        simpa only [List.getElem_map, Function.comp_apply] using
          ihs _ (List.getElem_mem hk') (hw.1 _ (List.mem_map_of_mem (List.getElem_mem hk')))
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro αs τs hw
      simp only [Value.substDecl] at hw ⊢
      have hw := Value.WellFormedRec.ifThenElse_iff.mp hw
      exact .ifThenElse rfl rfl (ih₀ hw.2.1) (ih₁ hw.2.2)

/-- Ending the lifetime arguments of the bound constraints of a signature:
    the bound constraints instantiated with the ended arguments are the ended
    bound constraints. -/
private theorem FunDecl.boundConstraints_endLftArgs (f_d : FunDecl) (Γ : LftCtx)
    (αs : List (Option LftVar)) :
    f_d.boundConstraints (endLftArgs Γ αs) =
      endConstraints Γ (f_d.boundConstraints αs) := by
  have hg : (fun α : Option LftVar => if LftDead Γ α then none else α) none = none := by
    simp [LftDead.empty]
  have he : ∀ x, f_d.binders.lftArg (endLftArgs Γ αs) x =
      if LftDead Γ (f_d.binders.lftArg αs x) then none else f_d.binders.lftArg αs x :=
    fun x => (TypeDecl.lftArg_map (f := fun α => if LftDead Γ α then none else α) hg).symm
  have hbound : ∀ γ : Option LftVar,
      LftVar.isBound (if LftDead Γ γ then none else γ) = LftVar.isBound γ := by
    rintro (_ | (a | b))
    · simp [LftDead.empty]
    · by_cases hd : LftDead Γ (some (LftVar.free a))
      · simp [hd, LftVar.isBound]
      · simp [hd]
    · simp [not_lftDead_bound]
  have hmap : f_d.instConstraints (endLftArgs Γ αs) = (f_d.instConstraints αs).map
      (fun c => (⟨if LftDead Γ c.shorter then none else c.shorter,
        if LftDead Γ c.longer then none else c.longer⟩ : LftVarConstraint)) := by
    simp only [FunDecl.instConstraints, List.map_map]
    refine List.map_congr_left (fun c _ => ?_)
    simp only [Function.comp_apply, he]
  simp only [FunDecl.boundConstraints, endConstraints]
  rw [hmap, List.filter_map]
  congr 1
  exact List.filter_congr (fun c _ => by
    simp only [Function.comp_apply, LftVarConstraint.hasBound, hbound])

/-- Ending lifetimes in an instantiated signature: the signature instantiated
    with the ended lifetime arguments and the type arguments whose dead
    lifetimes are replaced by `∅` (`EndValue-FnPtr`) is an ending of the
    original instantiated signature. -/
theorem DeclCtx.fnSig_endLifetimesRec {D : DeclCtx} (hD : D.WellFormed) {δ : TyVarCtx}
    {Γ : LftCtx} {f : String} {n : Nat} {αs : List (Option LftVar)} {τs : List Value}
    (hw : (D.fnSig f n αs τs).type.WellFormedRec D δ) :
    (D.fnSig f n αs τs).type.EndLifetimes D Γ
      (D.fnSig f n (endLftArgs Γ αs) (τs.map (Value.endDeadLifetimes Γ))).type := by
  unfold DeclCtx.fnSig at hw ⊢
  cases hf : D.funs f with
  | some f_d =>
    simp only [hf, FunDecl.sig] at hw ⊢
    rw [Value.WellFormedRec.fnPtr_iff] at hw
    refine .fnPtr (τs' := f_d.inputs.map (fun p =>
      Value.substDecl f_d.binders (endLftArgs Γ αs) (τs.map (Value.endDeadLifetimes Γ)) p.2))
      rfl ?_ ?_ ?_ (Value.substDecl_endLifetimes hD _ hw.2)
    · rw [FunDecl.boundConstraints_endLftArgs]
    · simp
    · intro k hk
      have hk' : k < f_d.inputs.length := by simpa using hk
      simpa only [List.getElem_map, Function.comp_apply] using
        Value.substDecl_endLifetimes hD _
          (hw.1 _ (List.mem_map_of_mem (f := fun p => Value.substDecl f_d.binders αs τs p.2)
            (List.getElem_mem hk')))
  | none => exact .lit rfl rfl

/-- `DeclCtx.fnSig_endLifetimesRec` for a well-formed signature. -/
theorem DeclCtx.fnSig_endLifetimes {D : DeclCtx} (hD : D.WellFormed) {δ : TyVarCtx}
    {Γ : LftCtx} {f : String} {n : Nat} {αs : List (Option LftVar)} {τs : List Value}
    (hw : (D.fnSig f n αs τs).type.WellFormed D δ) :
    (D.fnSig f n αs τs).type.EndLifetimes D Γ
      (D.fnSig f n (endLftArgs Γ αs) (τs.map (Value.endDeadLifetimes Γ))).type :=
  DeclCtx.fnSig_endLifetimesRec hD hw.toRec

/-- Transport of a pointwise property along index-wise related lists. -/
theorem List.forall_mem_of_getElem_rel {α β : Type} {P : α → Prop} {Q : β → Prop}
    {xs : List α} {ys : List β} (hlen : xs.length = ys.length)
    (h : ∀ i (hi : i < xs.length), P xs[i] → Q (ys[i]'(hlen ▸ hi)))
    (hx : ∀ x ∈ xs, P x) : ∀ y ∈ ys, Q y := by
  intro y hy
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
  have hi' : i < xs.length := by omega
  exact h i hi' (hx _ (List.getElem_mem hi'))

/-- Ending constraints introduces no new free lifetime. -/
theorem endConstraints_lifetimes_subset {Γ : LftCtx} {C : List LftVarConstraint}
    {α : Lifetime} (hα : α ∈ LftVarConstraint.lifetimes (endConstraints Γ C)) :
    α ∈ LftVarConstraint.lifetimes C := by
  have hsub : ∀ γ : Option LftVar,
      α ∈ LftVar.freeLifetimes (if LftDead Γ γ then none else γ) →
        α ∈ LftVar.freeLifetimes γ := by
    intro γ h
    by_cases hd : LftDead Γ γ
    · simp [hd, LftVar.freeLifetimes, LftVar.toFree?] at h
    · simpa only [hd, if_false] using h
  obtain ⟨c, hc, hmem⟩ := LftVarConstraint.mem_lifetimes_iff.mp hα
  obtain ⟨c₀, hc₀, rfl⟩ := List.mem_map.mp hc
  refine LftVarConstraint.mem_lifetimes_iff.mpr ⟨c₀, hc₀, ?_⟩
  rcases hmem with hmem | hmem
  · exact Or.inl (hsub _ hmem)
  · exact Or.inr (hsub _ hmem)

/-- Ending lifetimes keeps the lifetimes valid (a dead lifetime becomes `∅`). -/
theorem Value.AllValidLifetimes.endLifetimes {D : DeclCtx} {Γ Γ' Ξ : LftCtx}
    (hlive : ∀ α, LftLiveOpt Γ α → LftLiveOpt Γ' α) {τ τ' : Value}
    (he : τ.EndLifetimes D Ξ τ') :
    ∀ {A : List Nat}, τ.AllValidLifetimes Γ A → τ'.AllValidLifetimes Γ' A := by
  have hvb : ∀ α A, LftValidOrBound Γ α A → LftValidOrBound Γ' α A := by
    rintro (_ | (a | b)) A hα
    · trivial
    · exact hlive (some (.free a)) hα
    · exact hα
  have hite : ∀ α A, LftValidOrBound Γ α A →
      LftValidOrBound Γ' (if LftDead Ξ α then none else α) A := by
    intro α A hα
    by_cases hd : LftDead Ξ α
    · rw [if_pos hd]
      trivial
    · rw [if_neg hd]
      exact hvb α A hα
  induction he with
  | lit he he' => intro _ _; subst he'; trivial
  | var he he' => intro _ _; subst he'; trivial
  | symbolic he he' => intro _ _; subst he'; trivial
  | bot he he' _ => intro _ _; subst he'; trivial
  | tuple he he' hlen _ ih =>
      intro _ h
      subst he he'
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at h ⊢
      exact List.forall_mem_of_getElem_rel hlen (fun i hi => ih i hi) h
  | adt he he' hlen _ ih =>
      intro _ h
      subst he he'
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at h ⊢
      refine ⟨?_, List.forall_mem_of_getElem_rel hlen (fun i hi => ih i hi) h.2⟩
      intro α hα
      simp only [endLftArgs, List.mem_map] at hα
      obtain ⟨α₀, hα₀, rfl⟩ := hα
      exact hite α₀ _ (h.1 α₀ hα₀)
  | cons he he' _ _ hlenυ _ ih =>
      intro _ h
      subst he he'
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at h ⊢
      exact List.forall_mem_of_getElem_rel hlenυ (fun i hi => ih i hi) h
  | fnPtr he he' hlen _ _ ihs ih =>
      intro _ h
      subst he he'
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at h ⊢
      refine ⟨?_, endConstraints_LC h.2.1,
        List.forall_mem_of_getElem_rel hlen (fun i hi => ihs i hi) h.2.2.1, ih h.2.2.2⟩
      intro α hα
      exact hlive (some (.free α)) (h.1 α (endConstraints_lifetimes_subset hα))
  | mutBorrowDead he he' _ _ _ ihp ihc =>
      intro _ h
      subst he he'
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ⟨trivial, ihp h.2.1, ihc h.2.2⟩
  | mutBorrowLive he he' _ _ _ ihp ihc =>
      intro _ h
      subst he he'
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ⟨hvb _ _ h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrowDead he he' _ _ ih | mutLoanDead he he' _ _ ih | shrLoanDead he he' _ _ ih =>
      intro _ h
      subst he he'
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ⟨trivial, ih h.2⟩
  | shrBorrowLive he he' _ _ ih | mutLoanLive he he' _ _ ih | shrLoanLive he he' _ _ ih =>
      intro _ h
      subst he he'
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ⟨hvb _ _ h.1, ih h.2⟩
  | resBorrow he he' hα hβ _ _ ihp ihf =>
      intro _ h
      subst he he' hα hβ
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ⟨hite _ _ h.1, hite _ _ h.2.1, ihp h.2.2.1, ihf h.2.2.2⟩
  | resLoan he he' hα hβ _ _ _ ihp ihc ihf =>
      intro _ h
      subst he he' hα hβ
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ⟨hite _ _ h.1, hite _ _ h.2.1, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2⟩
  | box he he' _ ih =>
      intro _ h
      subst he he'
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ih h
  | ifThenElse he he' _ _ ih₀ ih₁ =>
      intro _ h
      subst he he'
      simp only [Value.AllValidLifetimes] at h ⊢
      exact ⟨ih₀ h.1, ih₁ h.2⟩

/-- Ending lifetimes keeps callability "with `∅` as live". -/
theorem Value.CallableAt.endLifetimes {D : DeclCtx} {Δ : TyVarCtx} {Γ Γ' Ξ : LftCtx}
    (hlive : ∀ α, LftLiveOpt Γ α → LftLiveOpt Γ' α) {τ τ' : Value}
    (he : τ.EndLifetimes D Ξ τ') :
    ∀ {A : List Nat}, τ.CallableAt D Δ (fun α _ => LftLiveOpt Γ α) A →
      τ'.CallableAt D Δ (fun α _ => LftLiveOpt Γ' α) A := by
  have hite : ∀ α, LftLiveOpt Γ α → LftLiveOpt Γ' (if LftDead Ξ α then none else α) := by
    intro α hα
    by_cases hd : LftDead Ξ α
    · rw [if_pos hd]
      trivial
    · rw [if_neg hd]
      exact hlive α hα
  induction he with
  | lit he he' => intro _ _; subst he'; simp only [Value.CallableAt]
  | var he he' =>
      intro _ h
      subst he he'
      simp only [Value.CallableAt] at h ⊢
      exact h
  | symbolic he he' => intro _ h; subst he; simp only [Value.CallableAt] at h
  | bot he he' _ => intro _ h; subst he; simp only [Value.CallableAt] at h
  | tuple he he' hlen _ ih =>
      intro _ h
      subst he he'
      simp only [Value.CallableAt] at h ⊢
      exact List.forall_mem_of_getElem_rel hlen (fun i hi => ih i hi) h
  | adt he he' hlen hτs ih =>
      intro _ h
      subst he he'
      simp only [Value.CallableAt] at h ⊢
      obtain ⟨T_d, hd, hc, hα, hτ⟩ := h
      refine ⟨T_d, hd, hc, ?_, ?_⟩
      · intro α hαm
        simp only [endLftArgs, List.mem_map] at hαm
        obtain ⟨α₀, hα₀, rfl⟩ := hαm
        exact hite α₀ (hα α₀ hα₀)
      · exact List.forall_mem_of_getElem_rel hlen (fun i hi => ih i hi) hτ
  | cons he he' _ _ hlenυ _ ih =>
      intro _ h
      subst he he'
      simp only [Value.CallableAt] at h ⊢
      exact List.forall_mem_of_getElem_rel hlenυ (fun i hi => ih i hi) h
  | fnPtr he he' hlen _ _ ihs ih =>
      intro _ h
      subst he he'
      simp only [Value.CallableAt] at h ⊢
      exact ⟨List.forall_mem_of_getElem_rel hlen (fun i hi => ihs i hi) h.1, ih h.2⟩
  | mutBorrowDead he he' _ _ _ ihp ihc =>
      intro _ h
      subst he he'
      simp only [Value.CallableAt] at h ⊢
      exact ⟨trivial, ihp h.2.1, ihc h.2.2⟩
  | mutBorrowLive he he' _ _ _ ihp ihc =>
      intro _ h
      subst he he'
      simp only [Value.CallableAt] at h ⊢
      exact ⟨hlive _ h.1, ihp h.2.1, ihc h.2.2⟩
  | shrBorrowDead he he' _ _ ih =>
      intro _ h
      subst he he'
      simp only [Value.CallableAt] at h ⊢
      exact ⟨trivial, ih h.2⟩
  | shrBorrowLive he he' _ _ ih =>
      intro _ h
      subst he he'
      simp only [Value.CallableAt] at h ⊢
      exact ⟨hlive _ h.1, ih h.2⟩
  | mutLoanDead he he' | mutLoanLive he he' | shrLoanDead he he' | shrLoanLive he he'
  | resBorrow he he' | resLoan he he' | ifThenElse he he' =>
      intro _ h
      subst he
      simp only [Value.CallableAt] at h
  | box he he' _ ih =>
      intro _ h
      subst he he'
      simp only [Value.CallableAt] at h ⊢
      exact ih h

/-- Two types related by a lifetime map `g`, read everywhere except in the
    layout annotations (the type of a bottom and the type arguments of a
    constructor application), which are unconstrained. Proof-only. -/
inductive Value.LftMapRel (g : Option Lifetime → Option Lifetime) : Value → Value → Prop
  | lit (l : Literal.Ty) : LftMapRel g (.lit l) (.lit l)
  | var (a : String) : LftMapRel g (.var a) (.var a)
  | symbolic (s : SymbolId) (l : Literal.Ty) : LftMapRel g (.symbolic s l) (.symbolic s l)
  | tuple {τs τs' : List Value} (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length), LftMapRel g τs[i] (τs'[i]'(hlen ▸ hi))) :
      LftMapRel g (.tuple τs) (.tuple τs')
  | mutBorrow {α : Option LftVar} {p c p' c' : Value} :
      LftMapRel g p p' → LftMapRel g c c' →
      LftMapRel g (.mutBorrow α p c) (.mutBorrow (LftVar.mapFree g α) p' c')
  | shrBorrow {α : Option LftVar} {τ τ' : Value} :
      LftMapRel g τ τ' → LftMapRel g (.shrBorrow α τ) (.shrBorrow (LftVar.mapFree g α) τ')
  | mutLoan {α : Option LftVar} {τ τ' : Value} :
      LftMapRel g τ τ' → LftMapRel g (.mutLoan α τ) (.mutLoan (LftVar.mapFree g α) τ')
  | shrLoan {α : Option LftVar} {τ τ' : Value} :
      LftMapRel g τ τ' → LftMapRel g (.shrLoan α τ) (.shrLoan (LftVar.mapFree g α) τ')
  | resBorrow {α β : Option LftVar} {p f p' f' : Value} :
      LftMapRel g p p' → LftMapRel g f f' →
      LftMapRel g (.resBorrow α p β f)
        (.resBorrow (LftVar.mapFree g α) p' (LftVar.mapFree g β) f')
  | resLoan {α β : Option LftVar} {p c f p' c' f' : Value} :
      LftMapRel g p p' → LftMapRel g c c' → LftMapRel g f f' →
      LftMapRel g (.resLoan α p c β f)
        (.resLoan (LftVar.mapFree g α) p' c' (LftVar.mapFree g β) f')
  | box {τ τ' : Value} : LftMapRel g τ τ' → LftMapRel g (.box τ) (.box τ')
  | adt {T : String} {αs : List (Option LftVar)} {τs τs' : List Value}
      (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length), LftMapRel g τs[i] (τs'[i]'(hlen ▸ hi))) :
      LftMapRel g (.adt T αs τs) (.adt T (αs.map (LftVar.mapFree g)) τs')
  | cons {T : String} {n : Nat} {τs τs₂ υs υs' : List Value}
      (hlen : υs.length = υs'.length)
      (h : ∀ i (hi : i < υs.length), LftMapRel g υs[i] (υs'[i]'(hlen ▸ hi))) :
      LftMapRel g (.cons T n τs υs) (.cons T n τs₂ υs')
  | bot {τ τ' : Value} : LftMapRel g (.bot τ) (.bot τ')
  | fnPtr {n : Nat} {C : List LftVarConstraint} {τs τs' : List Value} {τ τ' : Value}
      (hlen : τs.length = τs'.length)
      (h : ∀ i (hi : i < τs.length), LftMapRel g τs[i] (τs'[i]'(hlen ▸ hi))) :
      LftMapRel g τ τ' →
      LftMapRel g (.fnPtr n C τs τ) (.fnPtr n (LftVarConstraint.mapFree g C) τs' τ')
  | ifThenElse {s : SymbolId} {τ₀ τ₁ τ'₀ τ'₁ : Value} :
      LftMapRel g τ₀ τ'₀ → LftMapRel g τ₁ τ'₁ →
      LftMapRel g (.ifThenElse s τ₀ τ₁) (.ifThenElse s τ'₀ τ'₁)

/-- The layout-preserving lifetime map is an instance of the relation. -/
theorem Value.LftMapRel.noLayout (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Value, Value.LftMapRel g τ (τ.mapOptLifetimesNoLayout g) := by
  intro τ
  induction τ using Value.induct with
  | lit l => simpa only [Value.mapOptLifetimesNoLayout] using Value.LftMapRel.lit l
  | var a => simpa only [Value.mapOptLifetimesNoLayout] using Value.LftMapRel.var a
  | symbolic s l => simpa only [Value.mapOptLifetimesNoLayout] using Value.LftMapRel.symbolic s l
  | tuple τs ih =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .tuple (by simp) (fun i hi => by
        simpa only [List.getElem_map] using ih _ (List.getElem_mem hi))
  | mutBorrow α p c ihp ihc =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .mutBorrow ihp ihc
  | shrBorrow α τ ih => simp only [Value.mapOptLifetimesNoLayout]; exact .shrBorrow ih
  | mutLoan α τ ih => simp only [Value.mapOptLifetimesNoLayout]; exact .mutLoan ih
  | shrLoan α τ ih => simp only [Value.mapOptLifetimesNoLayout]; exact .shrLoan ih
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .resLoan ihp ihc ihf
  | resBorrow α p β f ihp ihf =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .resBorrow ihp ihf
  | box τ ih => simp only [Value.mapOptLifetimesNoLayout]; exact .box ih
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .adt (by simp) (fun i hi => by
        simpa only [List.getElem_map] using ih _ (List.getElem_mem hi))
  | cons T n τs υs _ ihυ =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .cons (by simp) (fun i hi => by
        simpa only [List.getElem_map] using ihυ _ (List.getElem_mem hi))
  | bot τ _ => simp only [Value.mapOptLifetimesNoLayout]; exact .bot
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .fnPtr (by simp) (fun i hi => by
        simpa only [List.getElem_map] using ihs _ (List.getElem_mem hi)) ih
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.mapOptLifetimesNoLayout]
      exact .ifThenElse ih₀ ih₁

/-- A lifetime map commutes with shifting. -/
theorem Value.mapOptLifetimes_shiftLft (g : Option Lifetime → Option Lifetime)
    (τ : Value) : ∀ c, (τ.shiftLft c).mapOptLifetimes g =
      (τ.mapOptLifetimes g).shiftLft c := by
  apply Value.rec
    (motive_1 := fun τ => ∀ c, (τ.shiftLft c).mapOptLifetimes g =
      (τ.mapOptLifetimes g).shiftLft c)
    (motive_2 := fun τs => ∀ c, (τs.map (Value.shiftLft c)).map (Value.mapOptLifetimes g) =
      (τs.map (Value.mapOptLifetimes g)).map (Value.shiftLft c))
    (t := τ)
  case lit | var | symbolic =>
    intros
    simp only [Value.shiftLft, Value.mapOptLifetimes]
  case tuple =>
    intro τs ih c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ih]
  case mutBorrow =>
    intro α p q ihp ihq c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ihp, ihq, LftVar.mapFree_map_shift]
  case shrBorrow | mutLoan | shrLoan =>
    intros
    rename_i ih c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ih, LftVar.mapFree_map_shift]
  case box =>
    intro τ ih c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ih]
  case bot =>
    intro τ ih c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ih]
  case resBorrow =>
    intro α p β f ihp ihf c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ihp, ihf, LftVar.mapFree_map_shift]
  case resLoan =>
    intro α p q β f ihp ihq ihf c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ihp, ihq, ihf,
      LftVar.mapFree_map_shift]
  case adt =>
    intro T αs τs ih c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ih, List.map_map,
      Function.comp_def, LftVar.mapFree_map_shift]
  case cons =>
    intro T n τs υs ihτ ihυ c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ihτ, ihυ]
  case fnPtr =>
    intro n C τs τ ihs ih c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ihs, ih, LftVarConstraint.shift,
      LftVarConstraint.mapFree, List.map_map, Function.comp_def, LftVar.mapFree_map_shift]
  case ifThenElse =>
    intro s τ₀ τ₁ ih₀ ih₁ c
    simp only [Value.shiftLft, Value.mapOptLifetimes, ih₀, ih₁]
  case nil => intro c; rfl
  case cons =>
    intro τ τs ih ihs c
    simp only [List.map_cons, ih, ihs]

/-- Instantiating a lifetime with mapped arguments is mapping the instantiation,
    when the map fixes `∅`. -/
theorem TypeDecl.substLftVar_mapFree {T_d : TypeDecl} {αs : List (Option LftVar)}
    {g : Option Lifetime → Option Lifetime} (hg : g none = none) (a : Option LftVar) :
    T_d.substLftVar (αs.map (LftVar.mapFree g)) a = LftVar.mapFree g (T_d.substLftVar αs a) := by
  have h0 : LftVar.mapFree g none = none := by
    simp [LftVar.mapFree, hg, LftVar.ofOpt]
  rcases a with _ | (α | b)
  · exact h0.symm
  · exact (TypeDecl.lftArg_map (f := LftVar.mapFree g) h0).symm
  · rfl

/-- Instantiating a declared type with mapped arguments is related to the
    original instantiation. -/
theorem Value.LftMapRel.substDecl {g : Option Lifetime → Option Lifetime} (hg : g none = none)
    {T_d : TypeDecl} (τ : Value) :
    ∀ (αs : List (Option LftVar)) (τs : List Value), Value.LftMapRel g (τ.substDecl T_d αs τs)
      (τ.substDecl T_d (αs.map (LftVar.mapFree g)) (τs.map (Value.mapOptLifetimesNoLayout g))) := by
  have hopt := fun αs => TypeDecl.substLftVar_mapFree (T_d := T_d) (αs := αs) hg
  induction τ using Value.induct with
  | lit l => intros; simpa only [Value.substDecl] using Value.LftMapRel.lit (g := g) l
  | symbolic s l =>
      intros
      simpa only [Value.substDecl] using Value.LftMapRel.symbolic (g := g) s l
  | var a =>
      intro αs τs
      simp only [Value.substDecl, TypeDecl.tyArg_map]
      cases T_d.tyArg τs a with
      | none => exact .var a
      | some τ_j => exact Value.LftMapRel.noLayout g τ_j
  | tuple vs ih =>
      intro αs τs
      simp only [Value.substDecl]
      exact .tuple (by simp) (fun i hi => by
        have hi' : i < vs.length := by simpa using hi
        simpa only [List.getElem_map] using ih _ (List.getElem_mem hi') αs τs)
  | mutBorrow a p c ihp ihc =>
      intro αs τs
      simp only [Value.substDecl, hopt]
      exact .mutBorrow (ihp αs τs) (ihc αs τs)
  | shrBorrow a τ ih =>
      intro αs τs
      simp only [Value.substDecl, hopt]
      exact .shrBorrow (ih αs τs)
  | mutLoan a τ ih =>
      intro αs τs
      simp only [Value.substDecl, hopt]
      exact .mutLoan (ih αs τs)
  | shrLoan a τ ih =>
      intro αs τs
      simp only [Value.substDecl, hopt]
      exact .shrLoan (ih αs τs)
  | resLoan a p c b f ihp ihc ihf =>
      intro αs τs
      simp only [Value.substDecl, hopt]
      exact .resLoan (ihp αs τs) (ihc αs τs) (ihf αs τs)
  | resBorrow a p b f ihp ihf =>
      intro αs τs
      simp only [Value.substDecl, hopt]
      exact .resBorrow (ihp αs τs) (ihf αs τs)
  | box τ ih =>
      intro αs τs
      simp only [Value.substDecl]
      exact .box (ih αs τs)
  | bot τ _ => intros; simp only [Value.substDecl]; exact .bot
  | adt U βs υs ih =>
      intro αs τs
      simp only [Value.substDecl]
      have hβ : βs.map (T_d.substLftVar (αs.map (LftVar.mapFree g))) =
          (βs.map (T_d.substLftVar αs)).map (LftVar.mapFree g) := by
        simp only [List.map_map, Function.comp_def]
        exact List.map_congr_left (fun b _ => hopt αs b)
      rw [hβ]
      exact .adt (by simp) (fun i hi => by
        have hi' : i < υs.length := by simpa using hi
        simpa only [List.getElem_map] using ih _ (List.getElem_mem hi') αs τs)
  | cons U n υs ws _ ihw =>
      intro αs τs
      simp only [Value.substDecl]
      exact .cons (by simp) (fun i hi => by
        have hi' : i < ws.length := by simpa using hi
        simpa only [List.getElem_map] using ihw _ (List.getElem_mem hi') αs τs)
  | fnPtr n C vs τ ihs ih =>
      intro αs τs
      have hα : (αs.map (LftVar.mapFree g)).map (·.map (LftVar.shift 0)) =
          (αs.map (·.map (LftVar.shift 0))).map (LftVar.mapFree g) := by
        simp only [List.map_map, Function.comp_def, LftVar.mapFree_map_shift]
      have hτ : (τs.map (Value.mapOptLifetimesNoLayout g)).map (Value.shiftLft 0) =
          (τs.map (Value.shiftLft 0)).map (Value.mapOptLifetimesNoLayout g) := by
        simp only [List.map_map, Function.comp_def, Value.mapOptLifetimesNoLayout_shiftLft]
      have hC : ∀ αs' : List (Option LftVar),
          T_d.substConstraints (αs'.map (LftVar.mapFree g)) C =
            LftVarConstraint.mapFree g (T_d.substConstraints αs' C) := by
        intro αs'
        simp only [TypeDecl.substConstraints, LftVarConstraint.mapFree, List.map_map,
          Function.comp_def, hopt]
      simp only [Value.substDecl, hα, hτ, hC]
      exact .fnPtr (by simp) (fun i hi => by
        have hi' : i < vs.length := by simpa using hi
        simpa only [List.getElem_map] using ihs _ (List.getElem_mem hi') _ _) (ih _ _)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro αs τs
      simp only [Value.substDecl]
      exact .ifThenElse (ih₀ αs τs) (ih₁ αs τs)

/-- Valid lifetimes are transported along a lifetime map. -/
theorem Value.AllValidLifetimes.lftMapRel {Γ Γ' : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ (LftVar.ofOpt a) → LftLiveOpt Γ' (LftVar.ofOpt (g a)))
    {τ τ' : Value}
    (h : Value.LftMapRel g τ τ') :
    ∀ {A : List Nat}, τ.AllValidLifetimes Γ A → τ'.AllValidLifetimes Γ' A := by
  induction h with
  | lit | var | symbolic | bot => intro _ _; simp only [Value.AllValidLifetimes]
  | tuple hlen _ ih =>
      intro _ hv
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at hv ⊢
      exact List.forall_mem_of_getElem_rel hlen (fun i hi => ih i hi) hv
  | adt hlen _ ih =>
      intro _ hv
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at hv ⊢
      refine ⟨?_, List.forall_mem_of_getElem_rel hlen (fun i hi => ih i hi) hv.2⟩
      intro α hα
      obtain ⟨α₀, hα₀, rfl⟩ := List.mem_map.mp hα
      exact LftValidOrBound.mapFree hg (hv.1 α₀ hα₀)
  | cons hlen _ ih =>
      intro _ hv
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at hv ⊢
      exact List.forall_mem_of_getElem_rel hlen (fun i hi => ih i hi) hv
  | fnPtr hlen _ _ ihs ih =>
      intro _ hv
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at hv ⊢
      exact ⟨LftVarConstraint.live_of_mem_mapFree hg hv.1, LftVarConstraint.LC_mapFree hv.2.1,
        List.forall_mem_of_getElem_rel hlen (fun i hi => ihs i hi) hv.2.2.1, ih hv.2.2.2⟩
  | mutBorrow _ _ ihp ihc =>
      intro _ hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ⟨LftValidOrBound.mapFree hg hv.1, ihp hv.2.1, ihc hv.2.2⟩
  | shrBorrow _ ih | mutLoan _ ih | shrLoan _ ih =>
      intro _ hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ⟨LftValidOrBound.mapFree hg hv.1, ih hv.2⟩
  | resBorrow _ _ ihp ihf =>
      intro _ hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ⟨LftValidOrBound.mapFree hg hv.1, LftValidOrBound.mapFree hg hv.2.1,
        ihp hv.2.2.1, ihf hv.2.2.2⟩
  | resLoan _ _ _ ihp ihc ihf =>
      intro _ hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ⟨LftValidOrBound.mapFree hg hv.1, LftValidOrBound.mapFree hg hv.2.1,
        ihp hv.2.2.1, ihc hv.2.2.2.1, ihf hv.2.2.2.2⟩
  | box _ ih =>
      intro _ hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ih hv
  | ifThenElse _ _ ih₀ ih₁ =>
      intro _ hv
      simp only [Value.AllValidLifetimes] at hv ⊢
      exact ⟨ih₀ hv.1, ih₁ hv.2⟩

/-- Callability is transported along a lifetime map. -/
theorem Value.CallableAt.lftMapRel {D : DeclCtx} {Δ : TyVarCtx}
    {live live' : Option LftVar → List Nat → Prop}
    {g : Option Lifetime → Option Lifetime}
    (hlive : ∀ α A, live α A → live' (LftVar.mapFree g α) A) {τ τ' : Value}
    (h : Value.LftMapRel g τ τ') :
    ∀ {A : List Nat}, τ.CallableAt D Δ live A → τ'.CallableAt D Δ live' A := by
  induction h with
  | lit => intro _ _; simp only [Value.CallableAt]
  | var => intro _ hc; simpa only [Value.CallableAt] using hc
  | symbolic | bot | mutLoan | shrLoan | resBorrow | resLoan | ifThenElse =>
      intro _ hc
      simp only [Value.CallableAt] at hc
  | tuple hlen _ ih =>
      intro _ hc
      simp only [Value.CallableAt] at hc ⊢
      exact List.forall_mem_of_getElem_rel hlen (fun i hi => ih i hi) hc
  | adt hlen hrel ih =>
      intro _ hc
      simp only [Value.CallableAt] at hc ⊢
      obtain ⟨T_d, hd, hcl, hα, hτ⟩ := hc
      refine ⟨T_d, hd, hcl, ?_, ?_⟩
      · intro α hαm
        obtain ⟨α₀, hα₀, rfl⟩ := List.mem_map.mp hαm
        exact hlive α₀ _ (hα α₀ hα₀)
      · exact List.forall_mem_of_getElem_rel hlen (fun i hi => ih i hi) hτ
  | cons hlen _ ih =>
      intro _ hc
      simp only [Value.CallableAt] at hc ⊢
      exact List.forall_mem_of_getElem_rel hlen (fun i hi => ih i hi) hc
  | fnPtr hlen _ _ ihs ih =>
      intro _ hc
      simp only [Value.CallableAt] at hc ⊢
      exact ⟨List.forall_mem_of_getElem_rel hlen (fun i hi => ihs i hi) hc.1, ih hc.2⟩
  | mutBorrow _ _ ihp ihc =>
      intro _ hc
      simp only [Value.CallableAt] at hc ⊢
      exact ⟨hlive _ _ hc.1, ihp hc.2.1, ihc hc.2.2⟩
  | shrBorrow _ ih =>
      intro _ hc
      simp only [Value.CallableAt] at hc ⊢
      exact ⟨hlive _ _ hc.1, ih hc.2⟩
  | box _ ih =>
      intro _ hc
      simp only [Value.CallableAt] at hc ⊢
      exact ih hc

/-- Mapping the free lifetimes commutes with instantiating the bound constraints
    of a signature, when the map fixes `∅`. -/
theorem FunDecl.boundConstraints_mapFree {g : Option Lifetime → Option Lifetime}
    (hg : g none = none) (f_d : FunDecl) (αs : List (Option LftVar)) :
    LftVarConstraint.mapFree g (f_d.boundConstraints αs) =
      f_d.boundConstraints (αs.map (LftVar.mapFree g)) := by
  have h0 : LftVar.mapFree g none = none := by
    simp [LftVar.mapFree, hg, LftVar.ofOpt]
  have hb : ∀ x : Option LftVar, LftVar.isBound (LftVar.mapFree g x) = LftVar.isBound x := by
    intro x
    rcases x with _ | (a | b)
    · simp only [LftVar.mapFree]
      cases g none with
      | none => rfl
      | some c => rfl
    · simp only [LftVar.mapFree]
      cases g (some a) with
      | none => rfl
      | some c => rfl
    · rfl
  simp only [LftVarConstraint.mapFree, FunDecl.boundConstraints, FunDecl.instConstraints,
    List.filter_map, List.map_map, ← TypeDecl.lftArg_map (f := LftVar.mapFree g) h0]
  refine congrArg₂ List.map (funext fun c => rfl) (List.filter_congr (fun c _ => ?_))
  simp [LftVarConstraint.hasBound, hb]

/-- An instantiated signature is related to its instantiation with mapped
    arguments. -/
theorem FunDecl.sig_lftMapRel {g : Option Lifetime → Option Lifetime} (hg : g none = none)
    (f_d : FunDecl) (n : Nat) (αs : List (Option LftVar)) (τs : List Value) :
    Value.LftMapRel g (f_d.sig n αs τs).type
      (f_d.sig n (αs.map (LftVar.mapFree g)) (τs.map (Value.mapOptLifetimesNoLayout g))).type := by
  simp only [FunDecl.sig, ← FunDecl.boundConstraints_mapFree hg]
  refine .fnPtr (by simp) (fun i hi => ?_) (Value.LftMapRel.substDecl hg _ _ _)
  simpa only [List.getElem_map] using
    Value.LftMapRel.substDecl hg (f_d.inputs[i]'(by simpa using hi)).2 αs τs

/-- Mapping the free part of a lifetime without bound part. -/
@[simp] theorem LftVar.mapFree_ofOpt (g : Option Lifetime → Option Lifetime) (a : Option Lifetime) :
    LftVar.mapFree g (LftVar.ofOpt a) = LftVar.ofOpt (g a) := by
  rcases a with _ | a
  · rfl
  · rfl

/-- Mapping the free part of a lifetime twice composes the maps. -/
@[simp] theorem LftVar.mapFree_mapFree (g₁ g₂ : Option Lifetime → Option Lifetime)
    (α : Option LftVar) :
    LftVar.mapFree g₂ (LftVar.mapFree g₁ α) = LftVar.mapFree (g₂ ∘ g₁) α := by
  rcases α with _ | (a | b)
  · exact LftVar.mapFree_ofOpt g₂ _
  · exact LftVar.mapFree_ofOpt g₂ _
  · rfl

/-- Composition of layout-preserving lifetime maps. -/
theorem Value.mapOptLifetimesNoLayout_comp (g₁ g₂ : Option Lifetime → Option Lifetime) :
    ∀ τ : Value, (τ.mapOptLifetimesNoLayout g₁).mapOptLifetimesNoLayout g₂ =
      τ.mapOptLifetimesNoLayout (g₂ ∘ g₁) := by
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic | bot => simp only [Value.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimesNoLayout, List.map_map]
      congr 1
      exact List.map_congr_left ih
  | mutBorrow α p c ihp ihc =>
      simp only [Value.mapOptLifetimesNoLayout, ihp, ihc, LftVar.mapFree_mapFree]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [Value.mapOptLifetimesNoLayout, ih, LftVar.mapFree_mapFree]
  | box τ ih => simp only [Value.mapOptLifetimesNoLayout, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimesNoLayout, ihp, ihc, ihf, LftVar.mapFree_mapFree]
  | resBorrow α p β f ihp ihf =>
      simp only [Value.mapOptLifetimesNoLayout, ihp, ihf, LftVar.mapFree_mapFree]
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimesNoLayout, List.map_map, Function.comp_def,
        LftVar.mapFree_mapFree]
      congr 1
      exact List.map_congr_left ih
  | cons T n τs υs _ ihυ =>
      simp only [Value.mapOptLifetimesNoLayout, List.map_map]
      congr 1
      exact List.map_congr_left ihυ
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimesNoLayout, LftVarConstraint.mapFree, List.map_map,
        Function.comp_def, LftVar.mapFree_mapFree, ih]
      congr 1
      exact List.map_congr_left ihs
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Value.mapOptLifetimesNoLayout, ih₀, ih₁]

/-- The free lifetimes of the endpoints of a member constraint are live. -/
theorem LftVarConstraint.freeLive_of_mem {Γ : LftCtx} {C : List LftVarConstraint}
    (h : ∀ α ∈ LftVarConstraint.lifetimes C, LftLive Γ α) {c : LftVarConstraint}
    (hc : c ∈ C) : (∀ α ∈ LftVar.freeLifetimes c.shorter, LftLive Γ α) ∧
      ∀ α ∈ LftVar.freeLifetimes c.longer, LftLive Γ α :=
  ⟨fun α hα => h α (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inl hα⟩),
    fun α hα => h α (LftVarConstraint.mem_lifetimes_iff.mpr ⟨c, hc, Or.inr hα⟩)⟩

/-- A layout-preserving lifetime map fixing every valid lifetime fixes a type
    with valid lifetimes. -/
theorem Value.mapOptLifetimesNoLayout_eq_self {Γ : LftCtx} {g : Option Lifetime → Option Lifetime}
    (hg : ∀ a : Option Lifetime, LftLiveOpt Γ (LftVar.ofOpt a) → g a = a) :
    ∀ (τ : Value) {A : List Nat}, τ.AllValidLifetimes Γ A → τ.mapOptLifetimesNoLayout g = τ := by
  have hfree : ∀ α : Option LftVar, (∀ a ∈ LftVar.freeLifetimes α, LftLive Γ a) →
      LftVar.mapFree g α = α := by
    rintro (_ | (a | b)) hα
    · simp only [LftVar.mapFree, hg none trivial]
      rfl
    · simp only [LftVar.mapFree, hg (some a) (hα a (by simp [LftVar.freeLifetimes, LftVar.toFree?]))]
      rfl
    · rfl
  have hfix : ∀ α A, LftValidOrBound Γ α A → LftVar.mapFree g α = α := by
    rintro (_ | (a | b)) A hα
    · simp only [LftVar.mapFree, hg none trivial]
      rfl
    · simp only [LftVar.mapFree, hg (some a) hα]
      rfl
    · rfl
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic | bot => intro _ _; simp only [Value.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      intro _ h
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at h
      simp only [Value.mapOptLifetimesNoLayout]
      congr 1
      exact (List.map_congr_left (fun τ hτ => ih τ hτ (h τ hτ))).trans (List.map_id _)
  | mutBorrow α p c ihp ihc =>
      intro _ h
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.mapOptLifetimesNoLayout, ihp h.2.1, ihc h.2.2, hfix α _ h.1]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      intro _ h
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.mapOptLifetimesNoLayout, ih h.2, hfix α _ h.1]
  | box τ ih =>
      intro _ h
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.mapOptLifetimesNoLayout, ih h]
  | resLoan α p c β f ihp ihc ihf =>
      intro _ h
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.mapOptLifetimesNoLayout, ihp h.2.2.1, ihc h.2.2.2.1, ihf h.2.2.2.2,
        hfix α _ h.1, hfix β _ h.2.1]
  | resBorrow α p β f ihp ihf =>
      intro _ h
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.mapOptLifetimesNoLayout, ihp h.2.2.1, ihf h.2.2.2, hfix α _ h.1,
        hfix β _ h.2.1]
  | adt T αs τs ih =>
      intro _ h
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at h
      simp only [Value.mapOptLifetimesNoLayout]
      congr 1
      · exact (List.map_congr_left (fun α hα => hfix α _ (h.1 α hα))).trans (List.map_id _)
      · exact (List.map_congr_left (fun τ hτ => ih τ hτ (h.2 τ hτ))).trans (List.map_id _)
  | cons T n τs υs _ ihυ =>
      intro _ h
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at h
      simp only [Value.mapOptLifetimesNoLayout]
      congr 1
      exact (List.map_congr_left (fun τ hτ => ihυ τ hτ (h τ hτ))).trans (List.map_id _)
  | fnPtr n C τs τ ihs ih =>
      intro _ h
      simp only [Value.AllValidLifetimes, Values.allValid_iff] at h
      simp only [Value.mapOptLifetimesNoLayout, ih h.2.2.2]
      congr 1
      · refine (List.map_congr_left (fun c hc => ?_)).trans (List.map_id _)
        obtain ⟨hs, hl⟩ := LftVarConstraint.freeLive_of_mem h.1 hc
        rw [hfree _ hs, hfree _ hl]
        rfl
      · exact (List.map_congr_left (fun τ hτ => ihs τ hτ (h.2.2.1 τ hτ))).trans (List.map_id _)
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      intro _ h
      simp only [Value.AllValidLifetimes] at h
      simp only [Value.mapOptLifetimesNoLayout, ih₀ h.1, ih₁ h.2]

/-- A layout-preserving map after a full lifetime map commutes, when the two
    lifetime maps commute. -/
theorem Value.mapOptLifetimesNoLayout_mapOpt {g₁ g₂ h : Option Lifetime → Option Lifetime}
    (hc : ∀ α, g₂ (h α) = h (g₁ α)) :
    ∀ τ : Value, (τ.mapOptLifetimes h).mapOptLifetimesNoLayout g₂ =
      (τ.mapOptLifetimesNoLayout g₁).mapOptLifetimes h := by
  have hf : ∀ α : Option LftVar,
      LftVar.mapFree g₂ (LftVar.mapFree h α) = LftVar.mapFree h (LftVar.mapFree g₁ α) := by
    intro α
    simp only [LftVar.mapFree_mapFree]
    exact congrArg (fun k => LftVar.mapFree k α) (funext hc)
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic => simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout]
  | bot τ _ => simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, List.map_map]
      congr 1
      exact List.map_congr_left ih
  | mutBorrow α p c ihp ihc =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, ihp, ihc, hf]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, ih, hf]
  | box τ ih => simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, ihp, ihc, ihf, hf]
  | resBorrow α p β f ihp ihf =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, ihp, ihf, hf]
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, List.map_map]
      congr 1
      · exact List.map_congr_left (fun α _ => hf α)
      · exact List.map_congr_left ih
  | cons T n τs υs _ ihυ =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, List.map_map]
      congr 1
      exact List.map_congr_left ihυ
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, LftVarConstraint.mapFree,
        List.map_map, Function.comp_def, hf, ih]
      congr 1
      exact List.map_congr_left ihs
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ =>
      simp only [Value.mapOptLifetimes, Value.mapOptLifetimesNoLayout, ih₀, ih₁]

/-- Mapping a symbol-preserving function over a list preserves the folded
    symbols. -/
theorem Values.foldl_symbols_map {h : Value → Value} :
    ∀ (τs : List Value) (acc : Finset SymbolId), (∀ τ ∈ τs, (h τ).symbols = τ.symbols) →
      (τs.map h).foldl (fun acc τ => acc ∪ τ.symbols) acc =
        τs.foldl (fun acc τ => acc ∪ τ.symbols) acc := by
  intro τs
  induction τs with
  | nil => intro _ _; rfl
  | cons τ τs ih =>
      intro acc hτ
      simp only [List.map_cons, List.foldl_cons]
      rw [hτ τ (by simp)]
      exact ih _ (fun υ hυ => hτ υ (by simp [hυ]))

/-- A layout-preserving lifetime map does not change the symbols. -/
theorem Value.symbols_mapOptLifetimesNoLayout (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Value, (τ.mapOptLifetimesNoLayout g).symbols = τ.symbols := by
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic | bot => simp only [Value.mapOptLifetimesNoLayout]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimesNoLayout, Value.symbols]
      exact Values.foldl_symbols_map τs ∅ ih
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimesNoLayout, Value.symbols]
      exact Values.foldl_symbols_map τs ∅ ih
  | cons T n τs υs _ ihυ =>
      simp only [Value.mapOptLifetimesNoLayout, Value.symbols]
      exact Values.foldl_symbols_map υs ∅ ihυ
  | mutBorrow α p c ihp ihc => simp only [Value.mapOptLifetimesNoLayout, Value.symbols, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      simp only [Value.mapOptLifetimesNoLayout, Value.symbols, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimesNoLayout, Value.symbols, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [Value.mapOptLifetimesNoLayout, Value.symbols, ihp, ihf]
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimesNoLayout, Value.symbols, ih]
      rw [Values.foldl_symbols_map τs ∅ ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Value.mapOptLifetimesNoLayout, Value.symbols, ih₀, ih₁]

/-- A lifetime map does not change the symbols. -/
theorem Value.symbols_mapOptLifetimes (g : Option Lifetime → Option Lifetime) :
    ∀ τ : Value, (τ.mapOptLifetimes g).symbols = τ.symbols := by
  intro τ
  induction τ using Value.induct with
  | lit | var | symbolic => simp only [Value.mapOptLifetimes]
  | bot τ _ => simp only [Value.mapOptLifetimes, Value.symbols]
  | tuple τs ih =>
      simp only [Value.mapOptLifetimes, Value.symbols]
      exact Values.foldl_symbols_map τs ∅ ih
  | adt T αs τs ih =>
      simp only [Value.mapOptLifetimes, Value.symbols]
      exact Values.foldl_symbols_map τs ∅ ih
  | cons T n τs υs _ ihυ =>
      simp only [Value.mapOptLifetimes, Value.symbols]
      exact Values.foldl_symbols_map υs ∅ ihυ
  | mutBorrow α p c ihp ihc => simp only [Value.mapOptLifetimes, Value.symbols, ihp, ihc]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      simp only [Value.mapOptLifetimes, Value.symbols, ih]
  | resLoan α p c β f ihp ihc ihf =>
      simp only [Value.mapOptLifetimes, Value.symbols, ihp, ihc, ihf]
  | resBorrow α p β f ihp ihf => simp only [Value.mapOptLifetimes, Value.symbols, ihp, ihf]
  | fnPtr n C τs τ ihs ih =>
      simp only [Value.mapOptLifetimes, Value.symbols, ih]
      rw [Values.foldl_symbols_map τs ∅ ihs]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => simp only [Value.mapOptLifetimes, Value.symbols, ih₀, ih₁]

/-- The folded symbols of a list are empty iff those of every element are. -/
theorem Values.foldl_symbols_eq_empty :
    ∀ (τs : List Value) (acc : Finset SymbolId),
      τs.foldl (fun acc τ => acc ∪ τ.symbols) acc = ∅ ↔
        acc = ∅ ∧ ∀ τ ∈ τs, τ.symbols = ∅ := by
  intro τs
  induction τs with
  | nil => intro acc; simp
  | cons τ τs ih =>
      intro acc
      simp only [List.foldl_cons, ih, Finset.union_eq_empty, List.mem_cons, forall_eq_or_imp]
      tauto

/-- Renaming the symbols of a symbol-free type changes nothing. -/
theorem Value.substSymbols_eq_self_of_symbols {η : SymbolId → SymbolId} :
    ∀ τ : Value, τ.symbols = ∅ → τ.substSymbols η = τ := by
  have hl : ∀ τs : List Value, (∀ τ ∈ τs, τ.symbols = ∅ → τ.substSymbols η = τ) →
      (∀ τ ∈ τs, τ.symbols = ∅) → τs.map (Value.substSymbols η) = τs := by
    intro τs ih h
    exact (List.map_congr_left (fun τ hτ => ih τ hτ (h τ hτ))).trans (List.map_id _)
  intro τ
  induction τ using Value.induct with
  | lit | var => intro _; simp only [Value.substSymbols]
  | bot τ _ => intro _; simp only [Value.substSymbols]
  | symbolic s l => intro h; simp [Value.symbols] at h
  | ifThenElse s τ₀ τ₁ _ _ => intro h; simp [Value.symbols] at h
  | tuple τs ih =>
      intro h
      simp only [Value.symbols, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substSymbols, hl τs ih h.2]
  | adt T αs τs ih =>
      intro h
      simp only [Value.symbols, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substSymbols, hl τs ih h.2]
  | cons T n τs υs _ ihυ =>
      intro h
      simp only [Value.symbols, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substSymbols, hl υs ihυ h.2]
  | mutBorrow α p c ihp ihc =>
      intro h
      simp only [Value.symbols, Finset.union_eq_empty] at h
      simp only [Value.substSymbols, ihp h.1, ihc h.2]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      intro h
      simp only [Value.symbols] at h
      simp only [Value.substSymbols, ih h]
  | resBorrow α p β f ihp ihf =>
      intro h
      simp only [Value.symbols, Finset.union_eq_empty] at h
      simp only [Value.substSymbols, ihp h.1, ihf h.2]
  | resLoan α p c β f ihp ihc ihf =>
      intro h
      simp only [Value.symbols, Finset.union_eq_empty] at h
      simp only [Value.substSymbols, ihp h.1.1, ihc h.1.2, ihf h.2]
  | fnPtr n C τs τ ihs ih =>
      intro h
      simp only [Value.symbols, Finset.union_eq_empty, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substSymbols, hl τs ihs h.1.2, ih h.2]

/-- Shifting does not change the symbols. -/
theorem Value.symbols_shiftLft (τ : Value) : ∀ c, (τ.shiftLft c).symbols = τ.symbols := by
  induction τ using Value.induct with
  | lit | var | symbolic => intro c; simp only [Value.shiftLft]
  | bot τ _ => intro c; simp only [Value.shiftLft, Value.symbols]
  | tuple τs ih =>
      intro c
      simp only [Value.shiftLft, Value.symbols]
      exact Values.foldl_symbols_map τs ∅ (fun τ hτ => ih τ hτ c)
  | adt T αs τs ih =>
      intro c
      simp only [Value.shiftLft, Value.symbols]
      exact Values.foldl_symbols_map τs ∅ (fun τ hτ => ih τ hτ c)
  | cons T n τs υs _ ihυ =>
      intro c
      simp only [Value.shiftLft, Value.symbols]
      exact Values.foldl_symbols_map υs ∅ (fun τ hτ => ihυ τ hτ c)
  | mutBorrow α p q ihp ihq => intro c; simp only [Value.shiftLft, Value.symbols, ihp, ihq]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      intro c
      simp only [Value.shiftLft, Value.symbols, ih]
  | resLoan α p q β f ihp ihq ihf =>
      intro c
      simp only [Value.shiftLft, Value.symbols, ihp, ihq, ihf]
  | resBorrow α p β f ihp ihf => intro c; simp only [Value.shiftLft, Value.symbols, ihp, ihf]
  | fnPtr n C τs τ ihs ih =>
      intro c
      simp only [Value.shiftLft, Value.symbols, ih]
      rw [Values.foldl_symbols_map τs ∅ (fun τ hτ => ihs τ hτ (c + 1))]
  | ifThenElse s τ₀ τ₁ ih₀ ih₁ => intro c; simp only [Value.shiftLft, Value.symbols, ih₀, ih₁]

private theorem Value.symbols_substDecl_empty_aux {T_d : TypeDecl} (τ : Value) :
    ∀ (αs : List (Option LftVar)) (τs : List Value), (∀ τ ∈ τs, τ.symbols = ∅) →
      τ.symbols = ∅ → (τ.substDecl T_d αs τs).symbols = ∅ := by
  have hl : ∀ (αs : List (Option LftVar)) (τs : List Value) (vs : List Value),
      (∀ v ∈ vs, v.symbols = ∅ → (v.substDecl T_d αs τs).symbols = ∅) →
      (∀ v ∈ vs, v.symbols = ∅) →
      (vs.map (Value.substDecl T_d αs τs)).foldl (fun acc τ => acc ∪ τ.symbols) ∅ = ∅ := by
    intro αs τs vs ih h
    rw [Values.foldl_symbols_eq_empty]
    refine ⟨rfl, fun v hv => ?_⟩
    obtain ⟨v₀, hv₀, rfl⟩ := List.mem_map.mp hv
    exact ih v₀ hv₀ (h v₀ hv₀)
  induction τ using Value.induct with
  | lit | symbolic => intro αs τs _ h; simpa only [Value.substDecl] using h
  | var a =>
      intro αs τs hτs _
      simp only [Value.substDecl, TypeDecl.tyArg]
      split
      · rename_i j _
        cases hj : τs[j]? with
        | none => simp [Value.symbols]
        | some τ_j =>
            simp only [Option.getD_some]
            exact hτs τ_j (List.mem_of_getElem? hj)
      · simp [Value.symbols]
  | bot τ _ => intros; simp only [Value.substDecl, Value.symbols]
  | ifThenElse s τ₀ τ₁ _ _ => intro αs τs _ h; simp [Value.symbols] at h
  | tuple vs ih =>
      intro αs τs hτs h
      simp only [Value.symbols, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substDecl, Value.symbols]
      exact hl αs τs vs (fun v hv => ih v hv αs τs hτs) h.2
  | adt T βs vs ih =>
      intro αs τs hτs h
      simp only [Value.symbols, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substDecl, Value.symbols]
      exact hl αs τs vs (fun v hv => ih v hv αs τs hτs) h.2
  | cons T n vs ws _ ihw =>
      intro αs τs hτs h
      simp only [Value.symbols, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substDecl, Value.symbols]
      exact hl αs τs ws (fun v hv => ihw v hv αs τs hτs) h.2
  | mutBorrow α p c ihp ihc =>
      intro αs τs hτs h
      simp only [Value.symbols, Finset.union_eq_empty] at h
      simp only [Value.substDecl, Value.symbols, ihp αs τs hτs h.1, ihc αs τs hτs h.2,
        Finset.union_empty]
  | shrBorrow α τ ih | mutLoan α τ ih | shrLoan α τ ih | box τ ih =>
      intro αs τs hτs h
      simp only [Value.symbols] at h
      simp only [Value.substDecl, Value.symbols, ih αs τs hτs h]
  | resBorrow α p β f ihp ihf =>
      intro αs τs hτs h
      simp only [Value.symbols, Finset.union_eq_empty] at h
      simp only [Value.substDecl, Value.symbols, ihp αs τs hτs h.1, ihf αs τs hτs h.2,
        Finset.union_empty]
  | resLoan α p c β f ihp ihc ihf =>
      intro αs τs hτs h
      simp only [Value.symbols, Finset.union_eq_empty] at h
      simp only [Value.substDecl, Value.symbols, ihp αs τs hτs h.1.1, ihc αs τs hτs h.1.2,
        ihf αs τs hτs h.2, Finset.union_empty]
  | fnPtr n C vs τ ihs ih =>
      intro αs τs hτs h
      have hτs' : ∀ τ ∈ τs.map (Value.shiftLft 0), τ.symbols = ∅ := by
        intro τ' hτ'
        obtain ⟨σ, hσ, rfl⟩ := List.mem_map.mp hτ'
        rw [Value.symbols_shiftLft]
        exact hτs σ hσ
      simp only [Value.symbols, Finset.union_eq_empty, Values.foldl_symbols_eq_empty] at h
      simp only [Value.substDecl, Value.symbols, ih _ _ hτs' h.2, Finset.union_empty]
      exact hl _ _ vs (fun v hv => ihs v hv _ _ hτs') h.1.2

/-- Instantiating a symbol-free type with symbol-free arguments is symbol free. -/
theorem Value.symbols_substDecl_empty {T_d : TypeDecl} {αs : List (Option LftVar)}
    {τs : List Value} (hτs : ∀ τ ∈ τs, τ.symbols = ∅) (τ : Value) (h : τ.symbols = ∅) :
    (τ.substDecl T_d αs τs).symbols = ∅ :=
  Value.symbols_substDecl_empty_aux τ αs τs hτs h

/-- The instantiated signature of a well-formed function at symbol-free type
    arguments is symbol free. -/
theorem FunDecl.sig_symbols {D : DeclCtx} {f_d : FunDecl} (hwf : f_d.WellFormed D)
    {n : Nat} {αs : List (Option LftVar)} {τs : List Value} (hτs : ∀ τ ∈ τs, τ.symbols = ∅) :
    (f_d.sig n αs τs).type.symbols = ∅ := by
  have hdecl := hwf.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  simp only [FunDecl.sig, Value.symbols, Finset.union_eq_empty, Values.foldl_symbols_eq_empty]
  refine ⟨⟨trivial, fun τ hτ => ?_⟩, Value.symbols_substDecl_empty hτs _
    (hdecl _ (List.mem_append_right _ (List.mem_singleton_self _)))⟩
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hτ
  exact Value.symbols_substDecl_empty hτs _
    (hdecl _ (List.mem_append_left _ (List.mem_map_of_mem hp)))

end BorrowCheck.BC

end
