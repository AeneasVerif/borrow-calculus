module

public import BorrowCheck.BL.Typing.Invariants
public import BorrowCheck.BL.Spec.FormedSub
public import BorrowCheck.BC.Proofs.SymbolsAccess

/-! BC's judgements keep every type of the environment formed (`Env.Formed`). -/

@[expose] public section

namespace BorrowCheck.BL.Inv

open BorrowCheck.BC

variable {D : DeclCtx} {Δ : TyVarCtx}

section Ty

theorem tyPlaceProj_formed {Γ : LftCtx} :
    ∀ {τ τ' : Ty} {P : List Proj} {k : Capa} {Pi : PathElems},
      Ty.PlaceProj Γ τ P k τ' Pi → τ.Formed D → τ'.Formed D
  | _, _, _, _, _, .base _ _, h => h
  | _, _, _, _, _, .derefBox e _ _ hp, h => by
    subst e; cases h with | box h => exact tyPlaceProj_formed hp h
  | _, _, _, _, _, .derefMutBorrow e _ _ hp _, h => by
    subst e; cases h with | mutBorrow _ _ h => exact tyPlaceProj_formed hp h
  | _, _, _, _, _, .derefShrBorrow e _ _ hp _, h => by
    subst e; cases h with | shrBorrow _ h => exact tyPlaceProj_formed hp h
  | _, _, _, _, _, .enterMutLoan e _ _ hp, h => by
    subst e; cases h with | mutLoan _ h => exact tyPlaceProj_formed hp h
  | _, _, _, _, _, .enterShrLoan e _ _ hp, h => by
    subst e; cases h with | shrLoan _ h => exact tyPlaceProj_formed hp h
  | _, _, _, _, _, .enterResLoan e _ _ _ hp, h => by
    subst e; cases h with | resLoan _ _ _ h _ => exact tyPlaceProj_formed hp h
  | _, _, _, _, _, .fieldTuple e _ _ hi hp, h => by
    subst e; cases h with | tuple h => exact tyPlaceProj_formed hp (h _ (List.getElem_mem hi))
  | _, _, _, _, _, .fieldCons e _ _ hf hp, h => by
    subst e; cases h with | cons _ h => exact tyPlaceProj_formed hp (h _ (List.getElem_mem hf))

theorem read_tuple_inv {τs : List Ty} {f : Nat} {Pi : PathElems} {τo : Ty}
    (h : Ty.Read (.tuple τs) (.field f :: Pi) τo) : ∃ hf : f < τs.length, Ty.Read τs[f] Pi τo := by
  cases h with
  | fieldTuple e e₁ hp hr =>
    injection e with e; subst e
    injection hp with h₁ h₂; injection h₁ with h₃; subst h₂ h₃
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp e₁
    subst heq; exact ⟨hlt, hr⟩
  | empty e => cases e
  | derefBox e => cases e
  | mutBorrow e => cases e
  | shrBorrow e => cases e
  | mutLoan e => cases e
  | shrLoan e => cases e
  | resLoan e => cases e
  | fieldCons e => cases e

theorem tyWrite_shape : ∀ {τ τn τ' τo : Ty} {Pi : PathElems},
    Ty.Write τ Pi τn τ' → Ty.Read τ Pi τo → τn.shape = τo.shape → τ'.shape = τ.shape
  | _, _, _, _, _, .empty e, hr, hs => by
    subst e; cases hr <;> (try injections) <;> (try subst_vars) <;> first | exact hs | simp_all
  | _, _, _, _, _, .derefBox e e₁ e' hw, hr, hs => by
    subst e e₁ e'
    cases hr <;> (try injections) <;> (try subst_vars)
    all_goals first | (simp only [Ty.shape]; rw [tyWrite_shape hw ‹_› hs]) | simp_all
  | _, _, _, _, _, .mutBorrow e e₁ e' hw, hr, hs => by
    subst e e₁ e'
    cases hr <;> (try injections) <;> (try subst_vars)
    all_goals first | (simp only [Ty.shape]; rw [tyWrite_shape hw ‹_› hs]) | simp_all
  | _, _, _, _, _, .shrBorrow e e₁ e' hw, hr, hs => by
    subst e e₁ e'
    cases hr <;> (try injections) <;> (try subst_vars)
    all_goals first | (simp only [Ty.shape]; rw [tyWrite_shape hw ‹_› hs]) | simp_all
  | _, _, _, _, _, .mutLoan e e₁ e' hw, hr, hs => by
    subst e e₁ e'
    cases hr <;> (try injections) <;> (try subst_vars)
    all_goals first | (simp only [Ty.shape]; rw [tyWrite_shape hw ‹_› hs]) | simp_all
  | _, _, _, _, _, .shrLoan e e₁ e' hw, hr, hs => by
    subst e e₁ e'
    cases hr <;> (try injections) <;> (try subst_vars)
    all_goals first | (simp only [Ty.shape]; rw [tyWrite_shape hw ‹_› hs]) | simp_all
  | _, _, _, _, _, .resLoan e e₁ e' hw, hr, hs => by
    subst e e₁ e'
    cases hr <;> (try injections) <;> (try subst_vars)
    all_goals first | (simp only [Ty.shape]; rw [tyWrite_shape hw ‹_› hs]) | simp_all
  | _, _, _, _, _, .fieldTuple e e₁ e' hf hw, hr, hs => by
    subst e e₁ e'
    obtain ⟨_, hr⟩ := read_tuple_inv hr
    simp only [Ty.shape, List.map_set, tyWrite_shape hw hr hs]
    congr 1; apply List.ext_getElem (by simp); intro j h₁ h₂; simp only [List.getElem_set, List.getElem_map]
    split <;> simp_all
  | _, _, _, _, _, .fieldCons e e₁ e' hf hw, hr, hs => by
    subst e e₁ e'; simp only [Ty.shape]
theorem read_cons_inv {T : String} {n : Nat} {τs υs : List Ty} {f : Nat} {Pi : PathElems} {τo : Ty}
    (h : Ty.Read (.cons T n τs υs) (.field f :: Pi) τo) : ∃ hf : f < υs.length, Ty.Read υs[f] Pi τo := by
  cases h with
  | fieldCons e e₁ hp hr =>
    injection e with e₀ e₂ e₃ e; subst e
    injection hp with h₁ h₂; injection h₁ with h₃; subst h₂ h₃
    obtain ⟨hlt, heq⟩ := List.getElem?_eq_some_iff.mp e₁
    subst heq; exact ⟨hlt, hr⟩
  | empty e => cases e
  | derefBox e => cases e
  | mutBorrow e => cases e
  | shrBorrow e => cases e
  | mutLoan e => cases e
  | shrLoan e => cases e
  | resLoan e => cases e
  | fieldTuple e => cases e

/-- Writing a type of the shape of what it replaces keeps a formed type formed. -/
theorem tyWrite_formed : ∀ {τ τn τ' τo : Ty} {Pi : PathElems},
    Ty.Write τ Pi τn τ' → τ.Formed D → τn.Formed D → Ty.Read τ Pi τo → τn.shape = τo.shape → τ'.Formed D
  | _, _, _, _, _, .empty _, _, hn, _, _ => hn
  | _, _, _, _, _, .derefBox e e₁ e' hw, h, hn, hr, hs => by
    subst e e₁ e'
    cases hr <;> (try injections) <;> (try subst_vars)
    all_goals first | (cases h with | box h => exact .box (tyWrite_formed hw h hn ‹_› hs)) | simp_all
  | _, _, _, _, _, .mutBorrow e e₁ e' hw, h, hn, hr, hs => by
    subst e e₁ e'
    cases hr <;> (try injections) <;> (try subst_vars)
    all_goals first | (cases h with | mutBorrow _ hp hc => exact .mutBorrow _ hp (tyWrite_formed hw hc hn ‹_› hs)) | simp_all
  | _, _, _, _, _, .shrBorrow e e₁ e' hw, h, hn, hr, hs => by
    subst e e₁ e'
    cases hr <;> (try injections) <;> (try subst_vars)
    all_goals first | (cases h with | shrBorrow _ h => exact .shrBorrow _ (tyWrite_formed hw h hn ‹_› hs)) | simp_all
  | _, _, _, _, _, .mutLoan e e₁ e' hw, h, hn, hr, hs => by
    subst e e₁ e'
    cases hr <;> (try injections) <;> (try subst_vars)
    all_goals first | (cases h with | mutLoan _ h => exact .mutLoan _ (tyWrite_formed hw h hn ‹_› hs)) | simp_all
  | _, _, _, _, _, .shrLoan e e₁ e' hw, h, hn, hr, hs => by
    subst e e₁ e'
    cases hr <;> (try injections) <;> (try subst_vars)
    all_goals first | (cases h with | shrLoan _ h => exact .shrLoan _ (tyWrite_formed hw h hn ‹_› hs)) | simp_all
  | _, _, _, _, _, .resLoan e e₁ e' hw, h, hn, hr, hs => by
    subst e e₁ e'
    cases hr <;> (try injections) <;> (try subst_vars)
    all_goals first | (cases h with | resLoan _ _ hp hc hf e => exact .resLoan _ _ hp (tyWrite_formed hw hc hn ‹_› hs) hf ((tyWrite_shape hw ‹_› hs).trans e)) | simp_all
  | _, _, _, _, _, .fieldTuple e e₁ e' hf hw, h, hn, hr, hs => by
    subst e e₁ e'
    obtain ⟨_, hr⟩ := read_tuple_inv hr
    cases h with
    | tuple h =>
      refine .tuple fun σ hσ => ?_
      rcases List.mem_or_eq_of_mem_set hσ with hσ | rfl
      · exact h σ hσ
      · exact tyWrite_formed hw (h _ (List.getElem_mem hf)) hn hr hs
  | _, _, _, _, _, .fieldCons e e₁ e' hf hw, h, hn, hr, hs => by
    subst e e₁ e'
    obtain ⟨_, hr⟩ := read_cons_inv hr
    cases h with
    | cons hτ h =>
      refine .cons hτ fun σ hσ => ?_
      rcases List.mem_or_eq_of_mem_set hσ with hσ | rfl
      · exact h σ hσ
      · exact tyWrite_formed hw (h _ (List.getElem_mem hf)) hn hr hs

theorem copy_shape : ∀ {τ τ' : Ty}, Copy D Δ τ τ' → τ'.shape = τ.shape
  | _, _, .lit e e' => by subst e e'; rfl
  | _, _, .var e e' _ => by subst e e'; rfl
  | _, _, .shrBorrow e e' => by subst e e'; rfl
  | _, _, .tuple e e' hlen hc => by
    subst e e'
    simp only [Ty.shape, Shape.tuple.injEq]
    refine List.ext_getElem (by simp [hlen]) fun i h₁ h₂ => ?_
    simp only [List.getElem_map]
    exact copy_shape (hc i (by simpa using h₂))
  | _, _, .shrLoan e hc => by subst e; simp only [Ty.shape]; exact copy_shape hc
  | _, _, .symbolic e e' => by subst e e'; rfl
  | _, _, .ifThenElse e e' h₀ _ => by subst e e'; simp only [Ty.shape]; exact copy_shape h₀
  | _, _, .fnPtr e e' => by subst e e'; rfl
  | _, _, .adt e e' _ _ _ _ => by subst e e'; rfl
  | _, _, .cons e e' _ _ => by subst e e'; simp only [Ty.shape]
  | _, _, .variants e e' _ _ _ _ => by subst e e'; simp only [Ty.shape]

theorem copy_formed : ∀ {τ τ' : Ty}, Copy D Δ τ τ' → τ.Formed D → τ'.Formed D
  | _, _, .lit _ e', _ => by subst e'; exact .lit _
  | _, _, .var _ e' _, _ => by subst e'; exact .var _
  | _, _, .shrBorrow e e', h => by subst e e'; exact h
  | _, _, .tuple e e' hlen hc, h => by
    subst e e'
    cases h with
    | tuple h =>
      refine .tuple fun σ hσ => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
      exact copy_formed (hc i (hlen ▸ hi)) (h _ (List.getElem_mem _))
  | _, _, .shrLoan e hc, h => by
    subst e; cases h with | shrLoan _ h => exact copy_formed hc h
  | _, _, .symbolic _ e', _ => by subst e'; exact .symbolic _ _
  | _, _, .ifThenElse e e' h₀ h₁, h => by
    subst e e'
    cases h with
    | ifThenElse _ f₀ f₁ hs =>
      exact .ifThenElse _ (copy_formed h₀ f₀) (copy_formed h₁ f₁) (by rw [copy_shape h₀, copy_shape h₁, hs])
  | _, _, .fnPtr e e', h => by subst e e'; exact h
  | _, _, .adt e e' _ _ _ _, h => by subst e e'; exact h
  | _, _, .cons e e' hlen hc, h => by
    subst e e'
    cases h with
    | cons hτ h =>
      refine .cons hτ fun σ hσ => ?_
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
      exact copy_formed (hc i (hlen ▸ hi)) (h _ (List.getElem_mem _))
  | _, _, .variants e e' _ hnone hlen hc, h => by
    subst e e'
    cases h with
    | variants hτ hV =>
      refine .variants hτ fun υs' hυs' υ hυ => ?_
      obtain ⟨n, hlu'⟩ := Variants.exists_lookup_of_mem hυs'
      cases hlu : Variants.lookup _ n with
      | none =>
        have := (hnone n).mp hlu
        rw [hlu'] at this
        cases this
      | some υs =>
        obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hυ
        have hkl := hlen n υs υs' ⟨hlu, hlu'⟩
        exact copy_formed (hc n υs υs' ⟨hlu, hlu'⟩ k (by omega) hk')
          (hV υs (Variants.lookup_mem hlu) _ (List.getElem_mem (by omega)))

theorem ofParams_formed {ls : List Lifetime} {tvs : List String} {αs : List (Option Lifetime)} {τs : List Ty}
    (h : ∀ τ ∈ τs, τ.Formed D) (a : String) : ((Subst.ofParams ls tvs αs τs).tyVars a).Formed D := by
  simp only [Subst.ofParams]
  split
  · rename_i j _
    cases hj : τs[j]? with
    | none => exact .var _
    | some τ => exact h τ (List.mem_of_getElem? hj)
  · exact .var _

theorem callSubst_formed {f_d : FunDecl} {αs : List (Option Lifetime)} {τs : List Ty}
    (hτs : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ) {τ : Ty} (hτ : τ.Formed D) :
    (Ty.subst (f_d.substParams αs τs) τ).Formed D := by
  refine hτ.subst (ofParams_formed fun τ' hτ' => ?_)
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ'
  exact (hτs j hj).formed

theorem funDecl_sig_formed {f_d : FunDecl} (hwf : f_d.WellFormed D) :
    ∀ τ ∈ f_d.inputs.map Prod.snd ++ [f_d.output], τ.Formed D := by
  intro τ hτ
  refine (hwf.typesWf τ ?_).formed
  simp only [List.mem_append, List.mem_map, List.mem_singleton] at hτ ⊢
  rcases hτ with ⟨p, hp, rfl⟩ | rfl
  · exact .inl ⟨p, .inl hp, rfl⟩
  · exact .inr rfl

/-- The output of a call instantiated at well-formed type arguments is formed. -/
theorem callOutput_formed (hD : D.WellFormed) {f : String} {f_d : FunDecl} (hf : D.HasFunDecl f f_d)
    {αs : List (Option Lifetime)} {τs : List Ty} (hτs : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ) :
    (Ty.subst (f_d.substParams αs τs) f_d.output).Formed D :=
  callSubst_formed hτs (funDecl_sig_formed (hD.funDecl hf) _ (by simp))

theorem fnSig_formed (hD : D.WellFormed) {f : String} {f_d : FunDecl} (hf : D.HasFunDecl f f_d)
    {γs : List Lifetime} {αs : List (Option Lifetime)} {τs : List Ty}
    (hτs : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ) : (D.fnSig f γs αs τs).Formed D := by
  rw [hf.fnSig_eq]
  refine .fnPtr (fun τ' hτ' => ?_) ((Ty.Formed.close_iff _ _ _).mpr (callOutput_formed hD hf hτs))
  simp only [List.mem_map] at hτ'
  obtain ⟨p, hp, rfl⟩ := hτ'
  refine (Ty.Formed.close_iff _ _ _).mpr (callSubst_formed hτs ?_)
  exact funDecl_sig_formed (hD.funDecl hf) _ (List.mem_append_left _ (List.mem_map_of_mem hp))

end Ty

section Env

theorem placeProj_formed {Γ : LftCtx} {Ω : Env} {p : Place} {k : Capa} {τ : Ty} {π : Path}
    (hΩ : Env.Formed D Ω) (h : Env.PlaceProj Γ Ω p k τ π) : τ.Formed D := by
  obtain ⟨_, _, _, hl, hp⟩ := h
  obtain ⟨x, hx⟩ := lookup_mem hl
  exact tyPlaceProj_formed hp (hΩ _ _ hx)

theorem envWrite_formed {Ω Ω' : Env} {π : Path} {τ τo : Ty}
    (hΩ : Env.Formed D Ω) (hτ : τ.Formed D) (hr : Env.Read Ω π τo) (hs : τ.shape = τo.shape)
    (h : Env.Write Ω π τ Ω') : Env.Formed D Ω' := by
  obtain ⟨e, rfl, hl, hw⟩ := h
  obtain ⟨e', hl', hr⟩ := hr
  rw [e] at e'; cases e'
  rw [hl] at hl'; cases hl'
  obtain ⟨x, hx⟩ := lookup_mem hl
  intro y σ hσ
  rcases update_mem hσ with hσ | rfl
  · exact hΩ _ _ hσ
  · exact tyWrite_formed hw (hΩ _ _ hx) hτ hr hs

/-- Writing a type compatible with the type of a place keeps the environment formed. -/
theorem write_formed (hD : D.WellFormed) {Γ : LftCtx} {Ω Ω' : Env} {p : Place} {k : Capa} {π : Path}
    {τ τ_d : Ty} (hΩ : Env.Formed D Ω) (hp : Env.PlaceProj Γ Ω p k τ_d π) (hc : Compat D τ τ_d)
    (hw : Env.Write Ω π τ Ω') : Env.Formed D Ω' :=
  envWrite_formed hΩ ((Compat.formed_iff hD hc).mpr (placeProj_formed hΩ hp)) hp.toRead hc.toShape hw

theorem matchCons_formed (hD : D.WellFormed) {Γ : LftCtx} {Ω Ω' : Env} {p : Place} {π : Path} {T : String}
    {T_d : TypeDecl} {k : Nat} {αs : List (Option Lifetime)} {τs : List Ty} (hΩ : Env.Formed D Ω)
    (hp : Env.PlaceProj Γ Ω p .immut (.adt T (αs.map LftVar.ofOpt) τs) π) (hT : D.HasTypeDecl T T_d)
    (hw : Env.Write Ω π (.cons T k τs ((T_d.ctor k).types.map (Ty.subst (T_d.substParams αs τs)))) Ω') :
    Env.Formed D Ω' :=
  envWrite_formed hΩ ((placeProj_formed hΩ hp).matchCons hD hT) hp.toRead (by simp [Ty.shape]) hw

theorem matchVariants_formed {Γ : LftCtx} {Ω Ω' : Env} {p : Place} {π : Path} {T : String}
    {k : Nat} {τs : List Ty} {V : List (Option (List Ty))} {υs : List Ty} (hΩ : Env.Formed D Ω)
    (hp : Env.PlaceProj Γ Ω p .immut (.variants T τs V) π) (hlu : Variants.lookup V k = some υs)
    (hw : Env.Write Ω π (.cons T k τs υs) Ω') :
    Env.Formed D Ω' := by
  cases placeProj_formed hΩ hp with
  | variants hτ hV =>
    exact envWrite_formed hΩ (.cons hτ (hV υs (Variants.lookup_mem hlu))) hp.toRead (by simp [Ty.shape]) hw

/-- The condition `τ_c.shape = τ_f.shape` of the case `enterResLoan` of `placeProj_sound`, at a formed reserved loan. -/
theorem enterResLoan_shape_of_formed {α β : Option LftVar} {τ_p τ_c τ_f : Ty}
    (h : (Ty.resLoan α τ_p τ_c β τ_f).Formed D) : τ_c.shape = τ_f.shape :=
  ((Ty.Formed.resLoan_iff ..).1 h).2.2.2

end Env

section Judgements

theorem evalOp_formed {Γ : LftCtx} {Ω Ω' : Env} {op : Operand} {τ : Ty} (h : EvalOp D Δ Γ Ω op τ Ω')
    (hΩ : Env.Formed D Ω) : Env.Formed D Ω' ∧ τ.Formed D := by
  induction h using EvalOp.rec with
  | move _ hp _ hw =>
    have hτ := placeProj_formed hΩ hp
    exact ⟨envWrite_formed hΩ (.bot hτ) hp.toRead (by simp [Ty.shape]) hw, hτ⟩
  | copy _ hp hc => exact ⟨hΩ, copy_formed hc (placeProj_formed hΩ hp)⟩
  | literal _ e => subst e; exact ⟨hΩ, .lit _⟩
  | literalValue _ e => subst e; exact ⟨hΩ, .lit _⟩
  | tuple _ e hops hτs hΩs h0 hn _ ih =>
    subst e hn
    have hc := chain (I := Env.Formed D) hΩs (by rw [h0]; exact hΩ) (fun i hi hvi => (ih i hi hvi).1)
    refine ⟨hc _ le_rfl, .tuple fun σ hσ => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
    exact (ih i (by omega) (hc i (by omega))).2
  | cons _ e _ _ _ hwf _ _ hυs hΩs h0 hm _ _ _ ih =>
    subst e hm
    have hc := chain (I := Env.Formed D) hΩs (by rw [h0]; exact hΩ) (fun i hi hvi => (ih i hi hvi).1)
    refine ⟨hc _ le_rfl, .cons (fun τ hτ => ?_) fun σ hσ => ?_⟩
    · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hτ
      exact (hwf j hj).formed
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hσ
      exact (ih i (by omega) (hc i (by omega))).2

theorem evalRv_formed (hD : D.WellFormed) {Γ : LftCtx} {Ω Ω' : Env} {rv : Rvalue} {τ : Ty}
    (h : EvalRv D Δ Γ Ω rv τ Ω') (hΩ : Env.Formed D Ω) : Env.Formed D Ω' ∧ τ.Formed D := by
  cases h with
  | op _ hop => exact evalOp_formed hop hΩ
  | mutBorrow _ hp hc _ _ _ hw e =>
    subst e
    have hτc := placeProj_formed hΩ hp
    have hτp := (Compat.formed_iff hD hc).mpr hτc
    exact ⟨envWrite_formed hΩ (.mutLoan _ hτp) hp.toRead (by simpa [Ty.shape] using hc.toShape) hw, .mutBorrow _ hτp hτc⟩
  | shrBorrowFresh _ hp _ _ _ hw e =>
    subst e
    have hτ := placeProj_formed hΩ hp
    exact ⟨envWrite_formed hΩ (.shrLoan _ hτ) hp.toRead (by simp [Ty.shape]) hw, .shrBorrow _ hτ⟩
  | shrBorrowBorrow _ hp _ _ hpp _ e =>
    subst e
    cases placeProj_formed hΩ hp with
    | shrBorrow _ hl => exact ⟨hΩ, .shrBorrow _ (tyPlaceProj_formed hpp hl)⟩
  | shrBorrowLoan _ hp _ _ hpp _ e =>
    subst e
    cases placeProj_formed hΩ hp with
    | shrLoan _ hl => exact ⟨hΩ, .shrBorrow _ (tyPlaceProj_formed hpp hl)⟩
  | resBorrow _ hp _ _ hc₁ hc₂ _ _ hw e =>
    subst e
    have hτc := placeProj_formed hΩ hp
    have hτp := (Compat.formed_iff hD hc₁).mpr hτc
    have hτf := (Compat.formed_iff hD hc₂).mp hτp
    exact ⟨envWrite_formed hΩ (.resLoan _ _ hτp hτc hτf (hc₁.toShape.symm.trans hc₂.toShape)) hp.toRead (by simp [Ty.shape]) hw,
      .resBorrow _ _ hτp hτf⟩
  | fnPtr _ hf _ _ _ e _ _ _ _ _ hwf =>
    subst e
    exact ⟨hΩ, fnSig_formed hD hf hwf⟩
  | boolNot _ hop e => subst e; exact ⟨(evalOp_formed hop hΩ).1, .lit _⟩
  | binOpArith _ h₁ h₂ e => subst e; exact ⟨(evalOp_formed h₂ (evalOp_formed h₁ hΩ).1).1, .lit _⟩
  | binOpCmp _ h₁ h₂ e => subst e; exact ⟨(evalOp_formed h₂ (evalOp_formed h₁ hΩ).1).1, .lit _⟩
  | binOpBoolCmp _ h₁ h₂ e => subst e; exact ⟨(evalOp_formed h₂ (evalOp_formed h₁ hΩ).1).1, .lit _⟩
  | intNot _ hop e => subst e; exact ⟨(evalOp_formed hop hΩ).1, .lit _⟩
  | intNeg _ hop _ e => subst e; exact ⟨(evalOp_formed hop hΩ).1, .lit _⟩
  | binOpBit _ h₁ h₂ e => subst e; exact ⟨(evalOp_formed h₂ (evalOp_formed h₁ hΩ).1).1, .lit _⟩
  | binOpBoolBit _ h₁ h₂ e => subst e; exact ⟨(evalOp_formed h₂ (evalOp_formed h₁ hΩ).1).1, .lit _⟩
  | binOpShift _ h₁ h₂ e => subst e; exact ⟨(evalOp_formed h₂ (evalOp_formed h₁ hΩ).1).1, .lit _⟩
  | intCast _ hop e => subst e; exact ⟨(evalOp_formed hop hΩ).1, .lit _⟩
  | boolCast _ hop e => subst e; exact ⟨(evalOp_formed hop hΩ).1, .lit _⟩
  | new _ hop e =>
    subst e
    obtain ⟨h₁, h₂⟩ := evalOp_formed hop hΩ
    exact ⟨h₁, .box h₂⟩

theorem substLifetimes_formed (σ : Lifetime → Lifetime) {Ω : Env} (hΩ : Env.Formed D Ω) :
    Env.Formed D (Env.substLifetimes σ Ω) := by
  intro x τ' hx
  simp only [Env.substLifetimes, List.mem_map, Prod.mk.injEq] at hx
  obtain ⟨⟨y, τ⟩, hy, rfl, rfl⟩ := hx
  exact (Ty.Formed.substLifetimes_iff σ τ).mpr (hΩ _ _ hy)

theorem reorg_formed (hD : D.WellFormed) {Γ Γ' : LftCtx} {Ω Ω' : Env} (h : Reorg D Δ Γ Ω Γ' Ω')
    (hΩ : Env.Formed D Ω) : Env.Formed D Ω' := by
  induction h using Reorg.rec with
  | refl => exact hΩ
  | trans _ _ ih₁ ih₂ => exact ih₂ (ih₁ hΩ)
  | endLifetimes _ _ hend _ =>
    intro x τ' hx
    obtain ⟨⟨y, τ⟩, hm, _, hτ⟩ := forall₂_mem hend hx
    exact hτ.formed hD (hΩ _ _ hm)
  | equiv _ _ => exact hΩ
  | freshLifetime _ => exact hΩ
  | addConstraint _ _ => exact hΩ
  | collapseLifetimes _ _ _ _ => exact substLifetimes_formed _ hΩ
  | substLifetimes _ _ _ eΩ => subst eΩ; exact substLifetimes_formed _ hΩ
  | subtype hs _ => exact hs.formed hD hΩ
  | freshSymbolic _ hp hw => exact envWrite_formed hΩ (.symbolic _ _) hp.toRead (by simp [Ty.shape]) hw
  | addIfThenElseTrue _ hp hc _ hwf hw =>
    exact envWrite_formed hΩ (.ifThenElse _ (placeProj_formed hΩ hp) hwf.formed hc.toShape) hp.toRead (by simp [Ty.shape]) hw
  | addIfThenElseFalse _ hp hc _ hwf hw =>
    exact envWrite_formed hΩ (.ifThenElse _ hwf.formed (placeProj_formed hΩ hp) hc.toShape.symm) hp.toRead
      (by simpa [Ty.shape] using hc.toShape.symm) hw

theorem fnEnv_formed {f_d : FunDecl} (hwf : f_d.WellFormed D) : Env.Formed D f_d.env := by
  intro x τ hx
  have hty := hwf.typesWf
  simp only [FunDecl.env, List.mem_append, List.mem_map, List.mem_reverse, List.mem_singleton] at hx
  rcases hx with (⟨p, hp, e⟩ | hx) | e
  · cases e
    exact .bot (hty _ (by simp only [List.mem_append, List.mem_map]; exact .inl ⟨p, .inr hp, rfl⟩)).formed
  · exact (hty _ (by simp only [List.mem_append, List.mem_map]; exact .inl ⟨_, .inl hx, rfl⟩)).formed
  · cases e
    exact .bot (hty _ (by simp)).formed

end Judgements

end BorrowCheck.BL.Inv
