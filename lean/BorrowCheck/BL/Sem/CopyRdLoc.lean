module

public import BorrowCheck.BL.Spec.DupRead
public import BorrowCheck.BL.Sem.CopyI

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false

/-! L4 (located): BC's `Copy` for the reader's value law — every reference leaf on a copy route is a
    live lifetime of the context or a leaf of a copyable type argument. -/

namespace BorrowCheck.BL.RawI

variable [Adts]

open BorrowCheck.BC FromBC
open Sound (unfoldEx_adt getD_lt lftIdx_spec declLfts_app codeAtoms_len declCa_slots)

private theorem noExists_of_copy {D : DeclCtx} (hD : D.WellFormed) {T : String} {T_d : TypeDecl} {C : List Bool}
    (hT : D.HasTypeDecl T T_d) (hC : T_d.copy = some C) : ∀ ctor ∈ T_d.constructors, ctor.exists = [] := by
  intro ctor hctor
  obtain ⟨n, hn, rfl⟩ := List.getElem_of_mem hctor
  have h0 := ((hD.typeDecl hT).2.2.2.2.1 C hC n hn).1
  simpa [TypeDecl.ctorExists, TypeDecl.ctor, List.getElem?_eq_getElem hn] using h0

private theorem copyable_of_copyField {D : DeclCtx} (hD : D.WellFormed) {T : String} {T_d : TypeDecl} {C : List Bool}
    (hT : D.HasTypeDecl T T_d) (hC : T_d.copy = some C) {n : Nat} (hn : n < T_d.constructors.length) {υ : Ty}
    (hυ : υ ∈ (T_d.ctor n).types) : Copyable D T_d.tyVarCtxCopy υ := by
  obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hυ
  rw [Constructor.getElem_types]
  exact ((hD.typeDecl hT).2.2.2.2.1 C hC n hn).2 k (by simpa [Constructor.length_types] using hk)

private theorem ctorExists_nil_of_copy {D : DeclCtx} (hD : D.WellFormed) {T : String} {T_d : TypeDecl} {C : List Bool}
    (hT : D.HasTypeDecl T T_d) (hC : T_d.copy = some C) {n : Nat} (hn : n < T_d.constructors.length) :
    T_d.ctorExists n = [] :=
  ((hD.typeDecl hT).2.2.2.2.1 C hC n hn).1

private theorem unfold_adt_noExists {D : DeclCtx} [AdtsDecls D] {U : String} {U_d : TypeDecl}
    (hU : D.HasTypeDecl U U_d) (hz : ∀ ctor ∈ U_d.constructors, ctor.exists = [])
    (ss : List Shape) (kc : BCLeaf) (a₀ : CAtom) (ats : List CAtom) (σs : List (Share CAtom BCK Shape)) :
    Leaf.unfold (Shape.adt U ss) kc (a₀ :: ats) σs = declAlts U_d ss kc.argSks a₀ ats σs := by
  simp only [Leaf.unfold, unfoldEx_adt hU]
  exact declAltsEx_toPlain_eq U_d ss kc.argSks a₀ ats σs hz

variable {D : DeclCtx} {Δ : TyVarCtx} {τ τ' : Ty}

/-! ### Copy routes -/

/-- The atom of a reference leaf on a copy route: a live lifetime of `Γ`, or a leaf of a copyable type argument. -/
def RdQ (Γ : LftCtx) (ι : Interp CAtom) (Δ : TyVarCtx) (b : CAtom) : Prop :=
  (∃ α, LftLive Γ α ∧ b = ι.lft (some α)) ∨ ∃ a, TyVarCopy Δ a ∧ (ι.args.ty a).CopyRd b

/-- One step of a copy route. -/
inductive RdStep (Q : CAtom → Prop) (P : Share CAtom BCK Shape → Prop) : Share CAtom BCK Shape → Prop
  | rd {b : Shape} {T : Share CAtom BCK Shape} {a : CAtom} {L : Layout Shape} :
      Q a → RdStep Q P (.ptr b (.life (.read T) a (.none L)))
  | tuple {σs : List (Share CAtom BCK Shape)} : (∀ σ ∈ σs, P σ) → RdStep Q P (.tuple σs)
  | variant {b : Shape} {alts : List (Nat × List (Share CAtom BCK Shape))} :
      (∀ al ∈ alts, ∀ σ ∈ al.2, P σ) → RdStep Q P (.variant b alts)
  | nom {b : Shape} {kc : BCK} {ats : List CAtom} {σs : List (Share CAtom BCK Shape)} :
      (∀ al ∈ Leaf.unfold b kc ats σs, ∀ σ ∈ al.2, P σ) → RdStep Q P (.nom b kc ats σs)
  | «show» {a : CAtom} {σ : Share CAtom BCK Shape} : P σ → RdStep Q P (.life .show a σ)
  | stop {σ : Share CAtom BCK Shape} : (∀ a, ¬ σ.CopyRd a) → RdStep Q P σ

theorem copyRd_of_step {Q : CAtom → Prop} {P : Share CAtom BCK Shape → Prop} (hs : ∀ x, P x → RdStep Q P x)
    {σ : Share CAtom BCK Shape} {b : CAtom} (h : σ.CopyRd b) (hp : P σ) : Q b := by
  induction h with
  | rd => cases hs _ hp with
    | rd hq => exact hq
    | stop hn => exact (hn _ .rd).elim
  | tuple hm hr ih => cases hs _ hp with
    | tuple hall => exact ih (hall _ hm)
    | stop hn => exact (hn _ (.tuple hm hr)).elim
  | variant ha hm hr ih => cases hs _ hp with
    | variant hall => exact ih (hall _ ha _ hm)
    | stop hn => exact (hn _ (.variant ha hm hr)).elim
  | nom ha hm hr ih => cases hs _ hp with
    | nom hall => exact ih (hall _ ha _ hm)
    | stop hn => exact (hn _ (.nom ha hm hr)).elim
  | «show» hr ih => cases hs _ hp with
    | «show» hp' => exact ih hp'
    | stop hn => exact (hn _ (.show hr)).elim

theorem rdStep_of_sem {Q : CAtom → Prop} {P : Share CAtom BCK Shape → Prop}
    (hP : ∀ σ, (∀ b, σ.CopyRd b → Q b) → P σ) {σ : Share CAtom BCK Shape} (h : ∀ b, σ.CopyRd b → Q b) :
    RdStep Q P σ := by
  cases σ with
  | tuple σs => exact .tuple fun σ hσ => hP σ fun b hb => h b (.tuple hσ hb)
  | variant b alts => exact .variant fun al ha σ hσ => hP σ fun b hb => h b (.variant ha hσ hb)
  | nom b kc ats σs => exact .nom fun al ha σ hσ => hP σ fun b hb => h b (.nom ha hσ hb)
  | ptr b τ =>
    cases τ with
    | life π a X =>
      cases π with
      | read T =>
        cases X with
        | none L => exact .rd (h a .rd)
        | _ => exact .stop fun _ h => by cases h
      | _ => exact .stop fun _ h => by cases h
    | _ => exact .stop fun _ h => by cases h
  | life π a σ =>
    cases π with
    | «show» => exact .show (hP σ fun b hb => h b (.show hb))
    | _ => exact .stop fun _ h => by cases h
  | _ => exact .stop fun _ h => by cases h

/-- The shares whose copy routes end at `RdQ` atoms: a copyable type of the context read through `ι`, or a field of
    a declaration with a copy clause, its lifetimes read at `RdQ` atoms and its selected arguments of this kind. -/
inductive Good (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (ι : Interp CAtom) : Share CAtom BCK Shape → Prop
  | base {σ : Share CAtom BCK Shape} : (∀ b, σ.CopyRd b → RdQ Γ ι Δ b) → Good D Δ Γ ι σ
  | top {υ : Ty} : Copyable D Δ υ → υ.ValidLifetimes Γ → υ.Formed D → Good D Δ Γ ι (shareIn ι υ)
  | field {U : String} {U_d : TypeDecl} {C : List Bool} {p : Variance} {υ : Ty} {ss : List Shape} {sks : List Ty}
      {a₀ : CAtom} {xs : List CAtom} {σs : List (Share CAtom BCK Shape)} :
      D.HasTypeDecl U U_d → U_d.copy = some C → Copyable D U_d.tyVarCtxCopy υ → WfVariance D p U_d υ →
      υ.WellFormed D U_d.tyVarCtx →
      υ.allLifetimes (fun x => ∀ β : Lifetime, x = some (.free β) → β ∈ U_d.boundLifetimes) →
      declCodeLen sks ≤ xs.length →
      (∀ β ∈ U_d.boundLifetimes, RdQ Γ ι Δ (declLft U_d a₀ (declLfts sks xs) (some β))) →
      U_d.typeVars.length ≤ σs.length →
      (∀ j (hj : j < σs.length), C[j]? = some true → Good D Δ Γ ι σs[j]) →
      Good D Δ Γ ι (shareR (declLft U_d a₀ (declLfts sks xs)) (declShp U_d ss) (declCk U_d sks) (declCa U_d sks xs)
        (declTy U_d ss σs) (fun _ _ => default) υ)

theorem lftIdx_of_bound {T_d : TypeDecl} {β : Lifetime} (h : β ∈ T_d.boundLifetimes) : ∃ k, T_d.lftIdx β = some k := by
  simp only [TypeDecl.boundLifetimes, List.mem_toFinset] at h
  cases e : T_d.lftIdx β with
  | some k => exact ⟨k, rfl⟩
  | none => exact absurd (List.findIdx?_eq_none_iff.1 e β h) (by simp)

theorem live_of_valid {Γ : LftCtx} {α : Lifetime} (h : LftValid Γ (some α)) : LftLive Γ α := by
  rcases h with h | h
  · cases h
  · exact h

theorem fieldLft (hD : D.WellFormed) {U : String} {U_d : TypeDecl} (hU : D.HasTypeDecl U U_d) {n : Nat}
    (hex0 : U_d.ctorExists n = []) {υ : Ty} (hυ : υ ∈ (U_d.ctor n).types) :
    υ.allLifetimes (fun x => ∀ β : Lifetime, x = some (.free β) → β ∈ U_d.boundLifetimes) :=
  (Ty.allLifetimes_iff_lifetimes (P := fun x => ∀ β : Lifetime, x = some (.free β) → β ∈ U_d.boundLifetimes)
    (fun _ h => by cases h) (fun _ _ h => by cases h) υ).2 fun α hα β e => by
      cases e; exact hD.ctor_lftScoped hU n hex0 hυ α hα

theorem good_step [AdtsDecls D] (hD : D.WellFormed) {Γ : LftCtx} {ι : Interp CAtom} {x : Share CAtom BCK Shape}
    (h : Good D Δ Γ ι x) : RdStep (RdQ Γ ι Δ) (Good D Δ Γ ι) x := by
  induction h with
  | base h => exact rdStep_of_sem (fun σ h => .base h) h
  | @top υ hc hval hf =>
    induction hc with
    | lit e => subst e; exact .stop fun _ h => by cases h
    | var e hv => subst e; rw [shareIn_var]; exact rdStep_of_sem (fun σ h => .base h) fun b hb => .inr ⟨_, hv, hb⟩
    | @shrBorrow _ α _ e =>
      subst e; rw [shareIn_shrBorrow]
      simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
      exact .rd (.inl ⟨α, live_of_valid hval.1, rfl⟩)
    | shrLoan e hc _ =>
      subst e; rw [shareIn_shrLoan]
      simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
      exact .show (.top hc hval.2 ((Ty.Formed.shrLoan_iff ..).1 hf))
    | @tuple _ τs e hcs _ =>
      subst e; rw [shareIn_tuple]
      simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
      refine .tuple fun σ hσ => ?_
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hσ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      exact .top (hcs i hi) (hval _ hτ) ((Ty.Formed.tuple_iff _).1 hf _ hτ)
    | symbolic e =>
      subst e; rw [shareIn_symbolic]; unfold symLeaf; split
      · exact .stop fun _ h => by cases h
      · exact .variant (by simp)
    | ifThenElse e _ _ ih₀ ih₁ =>
      subst e
      simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
      obtain ⟨hf₀, hf₁, -⟩ := (Ty.Formed.ifThenElse_iff ..).1 hf
      rw [shareIn_ifThenElse]; split
      · split
        · exact ih₀ hval.1 hf₀
        · exact ih₁ hval.2 hf₁
      · exact .stop fun _ h => by cases h
    | fnPtr e => subst e; exact .stop fun _ h => by simp only [shareIn, shareR] at h; cases h
    | @adt _ T T_d C αs τs e hT hC hlen hcs _ =>
      subst e
      simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
      obtain ⟨hfl, hfτ⟩ := (Ty.Formed.adt_iff ..).1 hf
      have hll := (hfl T_d hT).1
      rw [shareIn_adt']
      refine .nom fun al hal σ hσ => ?_
      rw [unfold_shareIn_adt hT _ _ (noExists_of_copy hD hT hC)] at hal
      obtain ⟨n, hn, υ, hυ, rfl⟩ := mem_declAlts hal hσ
      have hdl := declLfts_app (l := (αs.map Option.some).map ι.lft) (argAtoms_length ι τs)
      refine .field hT hC (copyable_of_copyField hD hT hC hn hυ) (hD.ctor_wfVariance hT n hυ) (hD.ctor_wellFormed hT n hυ)
        (fieldLft hD hT (ctorExists_nil_of_copy hD hT hC hn) hυ) hdl.2 (fun β hβ => ?_) (by simp [hlen]) fun j hj hCj => ?_
      · rw [hdl.1]
        obtain ⟨k, hk⟩ := lftIdx_of_bound hβ
        obtain ⟨hk1, -⟩ := lftIdx_spec hk
        have hkα : k < αs.length := by simpa [hll] using hk1
        simp only [declLft, hk]
        rw [getD_lt _ (by simpa using hkα)]
        simp only [List.getElem_map]
        refine .inl ⟨αs[k], live_of_valid ?_, rfl⟩
        have := hval.1 _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, List.getElem_mem hkα, rfl⟩, rfl⟩)
        simpa [LftVar.ofOpt, LftVar.toFree?] using this
      · have hj' : j < τs.length := by simpa using hj
        simp only [List.getElem_map]
        exact .top (hcs j hj' hCj) (hval.2 _ (List.getElem_mem hj')) (hfτ _ (List.getElem_mem hj'))
    | @cons _ _ _ _ υs e hcs _ =>
      subst e; rw [shareIn_cons]
      simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
      have hfυ := ((Ty.Formed.cons_iff ..).1 hf).2
      refine .variant fun al ha σ hσ => ?_
      rw [List.mem_singleton] at ha; subst ha
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.1 hσ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hυ
      exact .top (hcs i hi) (hval _ hυ) (hfυ _ hυ)
    | @variants _ _ _ V e hcs _ =>
      subst e; rw [shareIn_variants]
      simp only [Ty.ValidLifetimes, Ty.allLifetimes] at hval
      have hfV := (Ty.Formed.variants_iff ..).1 hf |>.2
      refine .variant fun al ha σ hσ => ?_
      obtain ⟨υs, hlu, heq⟩ := mem_shareVariants_iff.mp ha
      rw [heq] at hσ
      obtain ⟨υ, hυ, rfl⟩ := List.mem_map.1 hσ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hυ
      exact .top (hcs al.1 υs hlu i hi) (hval υs (Variants.lookup_mem hlu) _ hυ)
        (hfV υs (Variants.lookup_mem hlu) _ hυ)
  | @field U U_d C p υ ss sks a₀ xs σs hU hC hc hw hwf hsc hcl hQl hl hargs ih =>
    cases hc with
    | lit e => subst e; exact .stop fun _ h => by simp only [shareR] at h; cases h
    | var e hv =>
      subst e
      obtain ⟨j, hj, hCj, he⟩ := declTy_copy hD hU hC hv
      simp only [shareR, he ss σs hl]
      exact ih j _ hCj
    | @shrBorrow _ α _ e =>
      subst e
      simp only [Ty.allLifetimes] at hsc
      simp only [shareR]
      exact .rd (hQl α (hsc.1 α rfl))
    | @shrLoan _ α τ e hc =>
      subst e
      simp only [Ty.allLifetimes] at hsc
      have hwi : WfVariance D p U_d τ := by cases hw <;> simp_all
      have hwfi := (Ty.WellFormed.shrLoan_iff.1 hwf).1
      simp only [shareR]
      exact .show (.field hU hC hc hwi hwfi hsc.2 hcl hQl hl hargs)
    | @tuple _ τs e hcs =>
      subst e
      simp only [Ty.allLifetimes] at hsc
      simp only [shareR, shareRs_eq]
      refine .tuple fun σ hσ => ?_
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hσ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      have hwi : WfVariance D p U_d τs[i] := by cases hw <;> simp_all
      have hwfi : τs[i].WellFormed D U_d.tyVarCtx := by
        cases hwf with
        | tuple e h => simp only [Ty.tuple.injEq] at e; subst e; exact h _ (List.getElem_mem hi)
        | _ => simp_all
      exact .field hU hC (hcs i hi) hwi hwfi (hsc _ hτ) hcl hQl hl hargs
    | symbolic e => subst e; cases hw <;> simp_all
    | ifThenElse e _ _ => subst e; cases hw <;> simp_all
    | fnPtr e => subst e; exact .stop fun _ h => by simp only [shareR] at h; cases h
    | @adt _ V V_d C' αs τs e hV hCV hlen hcs =>
      subst e
      simp only [Ty.allLifetimes] at hsc
      have hlenα : V_d.lifetimes.length = αs.length := by
        cases hwf with
        | adt e hV' hl' _ _ =>
          simp only [Ty.adt.injEq] at e
          obtain ⟨rfl, e₂, rfl⟩ := e
          obtain rfl : V_d = _ := Option.some.inj (hV.symm.trans hV')
          have := congrArg List.length e₂
          simp only [List.length_map] at this
          omega
        | _ => simp_all
      have hwfτ : ∀ j (hj : j < τs.length), τs[j].WellFormed D U_d.tyVarCtx := by
        cases hwf with
        | adt e hV' _ _ h =>
          simp only [Ty.adt.injEq] at e
          obtain ⟨-, -, rfl⟩ := e
          exact fun j hj => h _ (List.getElem_mem hj)
        | _ => simp_all
      simp only [shareR, shareRs_eq]
      refine .nom fun al hal σ hσ => ?_
      rw [List.cons_append, unfold_adt_noExists hV (noExists_of_copy hD hV hCV)] at hal
      obtain ⟨n, hn, υ', hυ', rfl⟩ := mem_declAlts hal hσ
      have hdl := declLfts_app (l := ((αs.map Option.some).map LftVar.ofOpt).map fun α =>
          declLft U_d a₀ (declLfts sks xs) (LftVar.toFree? α))
        (codeAtoms_len (declCa_slots (U_d := U_d) hcl) (fun _ _ => default) (declLft U_d a₀ (declLfts sks xs)) τs)
      refine .field hV hCV (copyable_of_copyField hD hV hCV hn hυ') (hD.ctor_wfVariance hV n hυ') (hD.ctor_wellFormed hV n hυ')
        (fieldLft hD hV (ctorExists_nil_of_copy hD hV hCV hn) hυ') hdl.2 (fun β hβ => ?_) (by simp [hlen]) fun j hj hCj => ?_
      · simp only [FromBC.BCLeaf.argSks]
        rw [hdl.1]
        obtain ⟨k, hk⟩ := lftIdx_of_bound hβ
        obtain ⟨hk1, -⟩ := lftIdx_spec hk
        have hkα : k < αs.length := by omega
        simp only [declLft, hk]
        rw [getD_lt _ (by simpa using hkα)]
        simp only [List.getElem_map, LftVar.ofOpt, LftVar.toFree?]
        exact hQl _ (hsc.1 _ (List.mem_map.2 ⟨_, List.mem_map.2 ⟨_, List.getElem_mem hkα, rfl⟩, rfl⟩) _ rfl)
      · have hj' : j < τs.length := by simpa using hj
        simp only [List.getElem_map]
        have hwj : WfVariance D (p.compose (V_d.tyVarVariance j)) U_d τs[j] := by
          cases hw with
          | adt e hV' _ _ _ hτ =>
            simp only [Ty.adt.injEq] at e
            obtain ⟨rfl, -, rfl⟩ := e
            obtain rfl : V_d = _ := Option.some.inj (hV.symm.trans hV')
            exact hτ j hj'
          | _ => simp_all
        exact .field hU hC (hcs j hj' hCj) hwj (hwfτ j hj') (hsc.2 _ (List.getElem_mem hj')) hcl hQl hl hargs
    | @cons _ _ _ _ υs e hcs =>
      subst e
      simp only [Ty.allLifetimes] at hsc
      simp only [shareR, shareRs_eq, Share.con]
      refine .variant fun al ha σ hσ => ?_
      rw [List.mem_singleton] at ha
      subst ha
      obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hσ
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hτ
      have hwi : WfVariance D p U_d υs[i] := by cases hw <;> simp_all
      have hwfi : υs[i].WellFormed D U_d.tyVarCtx := by
        cases hwf with
        | cons e _ _ _ _ _ _ h => simp only [Ty.cons.injEq] at e; obtain ⟨-, -, -, rfl⟩ := e; exact h _ (List.getElem_mem hi)
        | _ => simp_all
      exact .field hU hC (hcs i hi) hwi hwfi (hsc _ hτ) hcl hQl hl hargs
    | variants e _ => subst e; cases hw <;> simp_all

theorem copyable_of_copy (h : Copy D Δ τ τ') : Copyable D Δ τ' := by
  induction h with
  | lit _ e' => exact .lit e'
  | var _ e' hv => exact .var e' hv
  | shrBorrow _ e' => exact .shrBorrow e'
  | tuple _ e' hlen _ ih => exact .tuple e' fun i hi => ih i (hlen ▸ hi)
  | shrLoan _ _ ih => exact ih
  | symbolic _ e' => exact .symbolic e'
  | ifThenElse _ e' _ _ ih₀ ih₁ => exact .ifThenElse e' ih₀ ih₁
  | fnPtr _ e' => exact .fnPtr e'
  | adt _ e' hT hC hlen hcs => exact .adt e' hT hC hlen hcs
  | cons _ e' hlen _ ih => exact .cons e' fun k hk => ih k (hlen ▸ hk)
  | variants _ e' _ hnone hlen _ ih =>
    refine .variants e' fun n υs' hlu' k hk' => ?_
    cases hlu : Variants.lookup _ n with
    | none =>
      have := (hnone n).mp hlu
      rw [hlu'] at this
      cases this
    | some υs =>
      have hkl := hlen n υs υs' ⟨hlu, hlu'⟩
      exact ih n υs υs' ⟨hlu, hlu'⟩ k (by omega) hk'

theorem allLifetimes_of_copy {P : Option LftVar → Prop} (h : Copy D Δ τ τ') : τ.allLifetimes P → τ'.allLifetimes P := by
  induction h with
  | lit e e' => subst e e'; exact id
  | var e e' => subst e e'; exact id
  | shrBorrow e e' => subst e e'; exact id
  | @tuple _ _ τs τs' e e' hlen _ ih =>
    subst e e'; simp only [Ty.allLifetimes]
    intro hτ τ hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    exact ih i (hlen ▸ hi) (hτ _ (List.getElem_mem _))
  | shrLoan e _ ih => subst e; intro hτ; simp only [Ty.allLifetimes] at hτ; exact ih hτ.2
  | symbolic e e' => subst e e'; exact id
  | ifThenElse e e' _ _ ih₀ ih₁ =>
    subst e e'; simp only [Ty.allLifetimes]; exact fun hτ => ⟨ih₀ hτ.1, ih₁ hτ.2⟩
  | fnPtr e e' => subst e e'; exact id
  | adt e e' => subst e e'; exact id
  | @cons _ _ _ _ _ υs υs' e e' hlen _ ih =>
    subst e e'; simp only [Ty.allLifetimes]
    intro hτ τ hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hm
    exact ih i (hlen ▸ hi) (hτ _ (List.getElem_mem _))
  | @variants _ _ _ _ V V' e e' _ hnone hlen _ ih =>
    subst e e'; simp only [Ty.allLifetimes]
    intro hτ υs' hυs' υ hυ
    obtain ⟨n, hlu'⟩ := Variants.exists_lookup_of_mem hυs'
    cases hlu : Variants.lookup V n with
    | none =>
      have := (hnone n).mp hlu
      rw [hlu'] at this
      cases this
    | some υs =>
      obtain ⟨k, hk', rfl⟩ := List.getElem_of_mem hυ
      have hkl := hlen n υs υs' ⟨hlu, hlu'⟩
      exact ih n υs υs' ⟨hlu, hlu'⟩ k (by omega) hk'
        (hτ υs (Variants.lookup_mem hlu) _ (List.getElem_mem (by omega)))

/-- Every reference leaf on a copy route of BC's copy is a live lifetime of `Γ` or a leaf of a copyable type
    argument. -/
theorem copyRd_of_copy [AdtsDecls D] (hD : D.WellFormed) {Γ : LftCtx} {ι : Interp CAtom} (h : Copy D Δ τ τ')
    (hval : τ.ValidLifetimes Γ) (hf : τ'.Formed D) : ∀ b, (shareIn ι τ').CopyRd b → RdQ Γ ι Δ b := fun _ hb =>
  copyRd_of_step (fun _ hx => good_step hD hx) hb (.top (copyable_of_copy h) (allLifetimes_of_copy h hval) hf)

end BorrowCheck.BL.RawI
