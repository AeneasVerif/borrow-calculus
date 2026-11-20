module

public import BorrowCheck.LLBCA.Proofs.Typing.ActRealizedWalk269
public import BorrowCheck.LLBCA.Proofs.Typing.BotRegionPin
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WrapWalkEnv
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.ArlLoanPath

/-!
# The node fact across WRAP-V, on the spine view (round m275B)

`reports/bc3-wB-m275.md`, design `reports/bc3-wI-m271.md` cp. 4. WRAP-V wraps a node `N` of the
content of an activated reserved loan `ARL(…, β, τ_f, FML(γ, v))` as `VML(ρ, ρ, N, X, [])`. Under
the spine view the virtual loan keeps its head only (`mut_loan ρ ⊥`), so the node fact of the new
content asks one new walk: the walk to `N`'s position, extended by `ρ`. It is given by the stored
type passing `ρ` along that position's path (`TyPassesLoan_m275B`), which the producers have:

* `TyPassesLoan_m275B.of_structAt_m275B` (WRAP-V-IN, the stored type has `⌊ρ mut τ'⌋` at the
  structural path), `TyPassesLoan_m275B.of_arlPathAt_m275B` (WRAP-V-IN / -TOP through loan layers
  of the stored type, `BC.Ty.ArlPathAt`: m271's `fix_break`, generalized);
* `Value.ArlOk0_m257I.wrapVTop_m275B`, `Value.ArlOk0_m257I.wrapVIn_m275B`: the node fact of the new
  content.
-/

@[expose] public section

namespace BorrowCheck.LLBCA
open BorrowCheck

/-! ## The spine view along a structural path -/

/-- A read along a structural path is a structural read of the spine view (twin of
    `Read.structAt_toBC`). -/
theorem Read.structAt_spineView_m275B {v r : Value} {P : PathElems} (hr : Read v P r)
    (hs : v.StructAlong P) :
    BC.Ty.StructAt v.spineView_m275B (PathElems.toBCS P) r.spineView_m275B := by
  induction P generalizing v with
  | nil =>
      cases Read.det hr (.base rfl rfl)
      exact .nil
  | cons e P ih =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      cases v with
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c', hc', hs'⟩ := hs
              simp only [Value.childAt] at hc
              rw [hc] at hc'
              cases hc'
              simp only [Value.spineView_m275B, PathElems.toBCS]
              exact .tuple (by rw [List.getElem?_map, hc]; rfl) (ih hcr hs')
          | var | deref | loan | cycle | bot | ifThenElse => exact (show False from hs).elim
      | box d =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.spineView_m275B, PathElems.toBCS]
              exact .box (ih hcr hs)
          | var | field | loan | cycle | bot | ifThenElse => exact (show False from hs).elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p d =>
          cases e with
          | deref =>
              simp only [Value.childAt, Option.some.injEq] at hc
              subst hc
              simp only [Value.spineView_m275B, PathElems.toBCS]
              exact .mutBorrow (ih hcr hs)
          | var | field | loan | cycle | bot | ifThenElse => exact (show False from hs).elim
      | adt T n cons αs τs vs ηs ζ φ =>
          cases cons with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨c', hc', hs'⟩ := hs
                  simp only [Value.childAt] at hc
                  rw [hc] at hc'
                  cases hc'
                  simp only [Value.spineView_m275B, PathElems.toBCS]
                  exact .cons (by rw [List.getElem?_map, hc]; rfl) (ih hcr hs')
              | var | deref | loan | cycle | bot | ifThenElse =>
                  exact (show False from hs).elim
          | false =>
              cases e with
              | var | deref | field | loan | cycle | bot | ifThenElse =>
                  exact (show False from hs).elim
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | fakeMutLoan | shrLoan | shrBorrow | deadShrBorrow | resBorrow
      | activatedResBorrow | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | bot
      | fnPtr | ifThenElse =>
          cases e with
          | var | deref | field | loan | cycle | bot | ifThenElse =>
              exact (show False from hs).elim

/-- A write along a structural path is a structural replacement of the spine view (twin of
    `Write.toBC_replaceAt_struct`). -/
theorem Write.spineView_replaceAt_struct_m275B :
    ∀ (P : PathElems) {source old new target : Value},
      source.StructAlong P → Read source P old → Write source P new target →
      BC.Ty.ReplaceAt source.spineView_m275B (PathElems.toBCS P) old.spineView_m275B
        new.spineView_m275B target.spineView_m275B
  | [], source, old, new, target, _, hr, hw => by
      obtain rfl : old = source := hr.det (.base rfl rfl)
      cases hw with
      | base hp ho => subst ho; exact .nil
      | _ => simp_all
  | e :: P, source, old, new, target, hP, hr, hw => by
      cases source with
      | box v =>
          cases e with
          | deref =>
              cases hw with
              | derefBox hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.spineView_m275B, PathElems.toBCS]
                  exact .box (Write.spineView_replaceAt_struct_m275B P hP hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | mutBorrow ℓ α₀ α τ_p_0 τ_p v =>
          cases e with
          | deref =>
              cases hw with
              | derefMutBorrow hv hp ho hin =>
                  cases hv; cases hp; subst ho
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.spineView_m275B, PathElems.toBCS]
                  exact .mutBorrow (Write.spineView_replaceAt_struct_m275B P hP hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨v, hv, hPv⟩ := hP
              cases hw with
              | fieldTuple hvs hget hp ho hin =>
                  cases hvs; cases hp; subst ho
                  rw [hv] at hget; cases hget
                  obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                  simp only [Value.childAt, hv, Option.some.injEq] at hcc; subst hcc
                  simp only [Value.spineView_m275B, PathElems.toBCS, List.map_set]
                  exact .tuple (by simp [hv]) (Write.spineView_replaceAt_struct_m275B P hPv hrc hin)
              | _ => simp_all
          | _ => exact hP.elim
      | adt T n cons αs? τs vs ηs ζ φ =>
          cases cons with
          | false =>
              cases e with
              | _ => exact hP.elim
          | true =>
              cases e with
              | field i =>
                  obtain ⟨v, hv, hPv⟩ := hP
                  cases hw with
                  | fieldAdt hvs hget hp ho hin =>
                      cases hvs; cases hp; subst ho
                      rw [hv] at hget; cases hget
                      obtain ⟨c, hcc, hrc⟩ := Read.cons_iff.mp hr
                      simp only [Value.childAt, hv, Option.some.injEq] at hcc; subst hcc
                      simp only [Value.spineView_m275B, PathElems.toBCS, List.map_set]
                      exact .cons (by simp [hv])
                        (Write.spineView_replaceAt_struct_m275B P hPv hrc hin)
                  | _ => simp_all
              | _ => exact hP.elim
      | _ =>
          cases e with
          | _ => exact hP.elim

/-- A structural path of a value has no `loan` step in its BC form. -/
theorem PathElems.toBCS_noLoan_m275B :
    ∀ (P : PathElems), ∀ e ∈ PathElems.toBCS P, e ≠ BC.PathElem.loan
  | [], _, h => by simp [PathElems.toBCS] at h
  | .field i :: P, e, h => by
      simp only [PathElems.toBCS, List.mem_cons] at h
      rcases h with rfl | h
      · exact fun h => by cases h
      · exact PathElems.toBCS_noLoan_m275B P e h
  | .var :: P, e, h | .deref :: P, e, h | .loan :: P, e, h | .cycle :: P, e, h
  | .bot :: P, e, h | .ifThenElse :: P, e, h => by
      simp only [PathElems.toBCS, List.mem_cons] at h
      rcases h with rfl | h
      · exact fun h => by cases h
      · exact PathElems.toBCS_noLoan_m275B P e h

/-! ## The stored type passes a loan along a path -/

/-- Proof-only (round m275B): **`T` passes the loan `ρ` along `π`, above every walk**: every walk of
    `T` along `π` is dominated (as a set of kills) by a walk along `π` that passes `ρ`. -/
def TyPassesLoan_m275B (T : BC.Ty) (π : List RStep_m257I) (ρ : Lifetime) : Prop :=
  ∀ K₁, RWalk_m257I T π K₁ → ∃ K₂, RWalk_m257I T π K₂ ∧ some ρ ∈ K₂ ∧ ∀ x ∈ K₁, x ∈ K₂

/-- The empty walk is dominated: a walk passing `ρ` along `π`. -/
theorem TyPassesLoan_m275B.exists_m275B {T : BC.Ty} {π : List RStep_m257I} {ρ : Lifetime}
    (h : TyPassesLoan_m275B T π ρ) (hw : ∃ K, RWalk_m257I T π K) :
    ∃ K, RWalk_m257I T π K ∧ some ρ ∈ K :=
  let ⟨_, hK⟩ := hw
  let ⟨K₂, hK₂, hρ, _⟩ := h _ hK
  ⟨K₂, hK₂, hρ⟩

/-- **R-WV-TOP at the stored type's own head**: `mut_loan ρ T` passes `ρ` along the empty path. -/
theorem TyPassesLoan_m275B.head_m275B (ρ : Lifetime) (T : BC.Ty) :
    TyPassesLoan_m275B (.mutLoan (BC.LftVar.ofOpt (some ρ)) T) [] ρ := by
  intro K₁ hw
  cases hw with
  | nil => exact ⟨[some ρ], .mutLoan rfl .nil, List.mem_singleton_self _, fun x hx => by simp at hx⟩
  | @mutLoan _ a _ _ K₀ he hw₀ =>
      obtain rfl := BC.LftVar.ofOpt_inj.mp he
      exact ⟨_, .mutLoan rfl hw₀, List.mem_cons_self .., fun x hx => hx⟩

/-- **WRAP-V-IN at a structural image**: the stored type `mut_loan β τ_f` has `⌊ρ mut τ'⌋` at the
    structural path `P`. -/
theorem TyPassesLoan_m275B.of_structAt_m275B {β : Option Lifetime} {τ_f τ' : BC.Ty}
    {P : BC.PathElems} {ρ : Lifetime}
    (h : BC.Ty.StructAt τ_f P (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ')) :
    TyPassesLoan_m275B (.mutLoan (BC.LftVar.ofOpt β) τ_f) (BC.PathElems.toRSteps_m269A P) ρ := by
  intro K₁ hw
  have hlay : ∀ K, RWalk_m257I τ_f (BC.PathElems.toRSteps_m269A P) K →
      ∃ K', RWalk_m257I τ_f (BC.PathElems.toRSteps_m269A P) K' ∧ some ρ ∈ K' ∧
        ∀ x ∈ K, x ∈ K' := by
    intro K hK
    have hK' := (RWalk_m257I.structAt_iff_m269A h [] K).mp (by simpa using hK)
    cases hK' with
    | nil =>
        refine ⟨[some ρ], ?_, List.mem_singleton_self _, fun x hx => by simp at hx⟩
        simpa using (RWalk_m257I.structAt_iff_m269A h [] [some ρ]).mpr (.mutLoan rfl .nil)
    | @mutLoan _ a _ _ K₀ he hw₀ =>
        obtain rfl := BC.LftVar.ofOpt_inj.mp he
        exact ⟨_, hK, List.mem_cons_self .., fun x hx => hx⟩
  generalize hπ : BC.PathElems.toRSteps_m269A P = π at hw hlay
  cases hw with
  | nil =>
      obtain ⟨K', hK', hρ, -⟩ := hlay [] .nil
      exact ⟨β :: K', .mutLoan rfl hK', List.mem_cons_of_mem _ hρ, fun x hx => by simp at hx⟩
  | @mutLoan _ a _ _ K₀ he hw₀ =>
      obtain rfl := BC.LftVar.ofOpt_inj.mp he
      obtain ⟨K', hK', hρ, hsub⟩ := hlay K₀ hw₀
      refine ⟨_ :: K', .mutLoan rfl hK', List.mem_cons_of_mem _ hρ, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self ..
      · exact List.mem_cons_of_mem _ (hsub x hx)

/-- A closed optional lifetime variable is an embedded lifetime. -/
theorem BC.LftVar.closedIn_nil_ofOpt_m275B {α : Option BC.LftVar} (h : BC.LftVar.ClosedIn [] α) :
    ∃ a, α = BC.LftVar.ofOpt a := by
  rcases α with _ | ⟨a | ⟨d, i⟩⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some a, rfl⟩
  · obtain ⟨hd, -⟩ := h
    exact absurd hd (Nat.not_lt_zero _)

/-- The walks of a reserved loan type along a path without `res` step are the walks of the mutable
    loan type of its future. -/
theorem RWalk_m257I.resLoan_of_mutLoan_m275B {α β : Option BC.LftVar} {p c f : BC.Ty}
    {π : List RStep_m257I} {K : List (Option Lifetime)} (h : RWalk_m257I (.mutLoan β f) π K) :
    RWalk_m257I (.resLoan α p c β f) π K := by
  cases h with
  | nil => exact .nil
  | mutLoan he hw => exact .resFut he hw

/-- **WRAP-V through loan layers of the stored type** (m271's `fix_break`, generalized): the
    stored type reaches `⌊ρ mut τ'⌋` at `P` by `BC.Ty.ArlPathAt` (structural steps, and the loan
    types a structural source passes by a -Right rule), closed, along a path without `loan` step.
    A descent through an ADT type (`consAdt`) has no walk partner: the dominated walk does not
    exist. -/
theorem TyPassesLoan_m275B.of_arlPathAt_m275B {D : BC.DeclCtx} {T τ' : BC.Ty} {P : BC.PathElems}
    {ρ : Lifetime} (h : BC.Ty.ArlPathAt D T P (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ'))
    (hcl : T.LCv []) (hP : ∀ e ∈ P, e ≠ BC.PathElem.loan) :
    TyPassesLoan_m275B T (BC.PathElems.toRSteps_m269A P) ρ := by
  generalize ht : (BC.Ty.mutLoan (BC.LftVar.ofOpt (some ρ)) τ' : BC.Ty) = t at h
  induction h with
  | nil =>
      subst ht
      intro K₁ hw
      cases hw with
      | nil => exact ⟨[some ρ], .mutLoan rfl .nil, List.mem_singleton_self _, fun x hx => by simp at hx⟩
      | @mutLoan _ a _ _ K₀ he hw₀ =>
          obtain rfl := BC.LftVar.ofOpt_inj.mp he
          exact ⟨_, .mutLoan rfl hw₀, List.mem_cons_self .., fun x hx => hx⟩
  | box _ ih =>
      intro K₁ hw
      simp only [BC.Ty.LCv] at hcl
      cases hw with
      | box hw =>
          obtain ⟨K₂, hK₂, hρ, hsub⟩ := ih hcl (fun e he => hP e (List.mem_cons_of_mem _ he)) ht _ hw
          exact ⟨K₂, .box hK₂, hρ, hsub⟩
  | @tuple τs i τ u P hget _ ih =>
      intro K₁ hw
      simp only [BC.Ty.LCv, BC.Tys.LCv_iff] at hcl
      cases hw with
      | @tuple _ k υ _ _ hk hw =>
          rw [hget] at hk
          cases hk
          obtain ⟨K₂, hK₂, hρ, hsub⟩ := ih (hcl _ (List.mem_of_getElem? hget))
            (fun e he => hP e (List.mem_cons_of_mem _ he)) ht _ hw
          exact ⟨K₂, .tuple hget hK₂, hρ, hsub⟩
  | @cons T n τs υs k υ u P hget _ ih =>
      intro K₁ hw
      simp only [BC.Ty.LCv, BC.Tys.LCv_iff] at hcl
      cases hw with
      | @cons _ _ _ _ j υ' _ _ hk hw =>
          rw [hget] at hk
          cases hk
          obtain ⟨K₂, hK₂, hρ, hsub⟩ := ih (hcl _ (List.mem_of_getElem? hget))
            (fun e he => hP e (List.mem_cons_of_mem _ he)) ht _ hw
          exact ⟨K₂, .cons hget hK₂, hρ, hsub⟩
  | mutBorrow _ ih =>
      intro K₁ hw
      simp only [BC.Ty.LCv] at hcl
      cases hw with
      | mutBorrow hw =>
          obtain ⟨K₂, hK₂, hρ, hsub⟩ := ih hcl.2.2 (fun e he => hP e (List.mem_cons_of_mem _ he)) ht
            _ hw
          exact ⟨K₂, .mutBorrow hK₂, hρ, hsub⟩
  | @mutLoan ρ' τ u P _ ih =>
      intro K₁ hw
      simp only [BC.Ty.LCv] at hcl
      obtain ⟨a, rfl⟩ := BC.LftVar.closedIn_nil_ofOpt_m275B hcl.1
      generalize hπ : BC.PathElems.toRSteps_m269A P = π at hw
      cases hw with
      | nil =>
          obtain ⟨K₂, hK₂, hρ, -⟩ := ih hcl.2 hP ht [] (by rw [hπ]; exact .nil)
          rw [hπ] at hK₂
          exact ⟨a :: K₂, .mutLoan rfl hK₂, List.mem_cons_of_mem _ hρ, fun x hx => by simp at hx⟩
      | @mutLoan _ a' _ _ K₀ he hw₀ =>
          subst hπ
          obtain rfl := BC.LftVar.ofOpt_inj.mp he
          obtain ⟨K₂, hK₂, hρ, hsub⟩ := ih hcl.2 hP ht K₀ hw₀
          refine ⟨_ :: K₂, .mutLoan rfl hK₂, List.mem_cons_of_mem _ hρ, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · exact List.mem_cons_self ..
          · exact List.mem_cons_of_mem _ (hsub x hx)
  | @shrLoan ρ' τ u P _ ih =>
      intro K₁ hw
      simp only [BC.Ty.LCv] at hcl
      generalize hπ : BC.PathElems.toRSteps_m269A P = π at hw
      cases hw with
      | nil =>
          obtain ⟨K₂, hK₂, hρ, -⟩ := ih hcl.2 hP ht [] (by rw [hπ]; exact .nil)
          rw [hπ] at hK₂
          exact ⟨K₂, .shrLoan hK₂, hρ, fun x hx => by simp at hx⟩
      | shrLoan hw =>
          subst hπ
          obtain ⟨K₂, hK₂, hρ, hsub⟩ := ih hcl.2 hP ht _ hw
          exact ⟨K₂, .shrLoan hK₂, hρ, hsub⟩
  | @resLoan α β τ_p τ_c τ_f u P _ ih =>
      intro K₁ hw
      simp only [BC.Ty.LCv] at hcl
      have hcl' : (BC.Ty.mutLoan β τ_f).LCv [] := by
        simp only [BC.Ty.LCv]
        exact ⟨hcl.2.2.2.1, hcl.2.2.2.2⟩
      generalize hπ : BC.PathElems.toRSteps_m269A P = π at hw
      cases hw with
      | nil =>
          obtain ⟨K₂, hK₂, hρ, -⟩ := ih hcl' hP ht [] (by rw [hπ]; exact .nil)
          rw [hπ] at hK₂
          exact ⟨K₂, hK₂.resLoan_of_mutLoan_m275B, hρ, fun x hx => by simp at hx⟩
      | resFut he hw =>
          subst hπ
          obtain ⟨K₂, hK₂, hρ, hsub⟩ := ih hcl' hP ht _ (.mutLoan he hw)
          exact ⟨K₂, hK₂.resLoan_of_mutLoan_m275B, hρ, hsub⟩
      | resCur hw =>
          cases P with
          | nil => simp [BC.PathElems.toRSteps_m269A] at hπ
          | cons e P =>
              cases e with
              | loan => exact absurd rfl (hP _ (List.mem_cons_self ..))
              | deref => simp [BC.PathElems.toRSteps_m269A] at hπ
              | field k => simp [BC.PathElems.toRSteps_m269A] at hπ
  | @resBorrow α β τ_p τ_f u P _ ih =>
      intro K₁ hw
      simp only [BC.Ty.LCv] at hcl
      have hcl' : (BC.Ty.mutBorrow β τ_f τ_p).LCv [] := by
        simp only [BC.Ty.LCv]
        exact ⟨hcl.2.2.1, hcl.2.2.2, hcl.2.1⟩
      generalize hπ : BC.PathElems.toRSteps_m269A P = π at hw
      cases hw with
      | nil =>
          obtain ⟨K₂, hK₂, hρ, -⟩ := ih hcl' hP ht [] (by rw [hπ]; exact .nil)
          rw [hπ] at hK₂
          cases hK₂ with
          | nil => simp at hρ
      | resBorrow hw =>
          obtain ⟨K₂, hK₂, hρ, hsub⟩ := ih hcl' hP ht _
            (hπ ▸ RWalk_m257I.mutBorrow (α := β) (τp := τ_f) hw)
          rw [hπ] at hK₂
          cases hK₂ with
          | mutBorrow hK₂ => exact ⟨K₂, .resBorrow hK₂, hρ, hsub⟩
  | consAdt _ _ _ _ _ =>
      intro K₁ hw
      cases hw

/-- The re-check type of a well-formed activated reserved loan is closed. -/
theorem Value.WellFormed.arlStoredLCv_m275B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {a β : Option Lifetime} {τ_p τ_c τ_f : BC.Ty} {c : Value}
    (hD : D.WellFormed) (hwf : (Value.activatedResLoan a τ_p τ_c β τ_f c).WellFormed D Δ Γ Α) :
    (BC.Ty.mutLoan (BC.LftVar.ofOpt β) τ_f).LCv [] := by
  have h := BC.Ty.ClosedIn.toLCv (A := []) (hwf.weak hD).toBC_closed
  simp only [Value.toBC, BC.Ty.LCv, BC.LftVar.monadLift_eq_ofOpt] at h
  simp only [BC.Ty.LCv]
  exact ⟨h.2.2.2.1, h.2.2.2.2⟩

/-! ## The node fact of the new content -/

/-- The spine view of a virtual loan written by WRAP-V: its head only. -/
theorem Value.spineView_vml_m275B (α₀ ρ : Lifetime) (n : Value) (X : BC.Ty) (τs : List BC.Ty) :
    (Value.virtualMutLoan α₀ ρ n X τs).spineView_m275B =
      .mutLoan (BC.LftVar.ofOpt (some ρ)) cutTy_m275B := by
  simp [Value.spineView_m275B, BC.LftVar.ofOpt]

/-- The walks of a virtual loan's spine view: the empty one and its head. -/
theorem RWalk_m257I.vml_m275B {ρ : Lifetime} {π : List RStep_m257I} {K : List (Option Lifetime)}
    (h : RWalk_m257I (.mutLoan (BC.LftVar.ofOpt (some ρ)) cutTy_m275B) π K) :
    π = [] ∧ (K = [] ∨ K = [some ρ]) := by
  cases h with
  | nil => exact ⟨rfl, .inl rfl⟩
  | @mutLoan _ a _ _ K₀ he hw =>
      obtain rfl := BC.LftVar.ofOpt_inj.mp he
      obtain ⟨rfl, rfl⟩ := RWalk_m257I.bot_m275B hw
      exact ⟨rfl, .inr rfl⟩

/-- **R-WV-TOP (both forms)**: the wrapped content's spine view is realized as soon as the stored
    type passes `ρ` along the empty path (m271's `fix_break`). -/
theorem TyRef0_m257I.wrapVTop_m275B {ρ : Lifetime} {T : BC.Ty} (h : TyPassesLoan_m275B T [] ρ) :
    TyRef0_m257I (.mutLoan (BC.LftVar.ofOpt (some ρ)) cutTy_m275B) T := by
  intro π K hw
  obtain ⟨rfl, hK⟩ := RWalk_m257I.vml_m275B hw
  obtain ⟨K₂, hK₂, hρ, -⟩ := h [] .nil
  refine ⟨K₂, hK₂, fun x hx => .inr ?_⟩
  rcases hK with rfl | rfl
  · simp at hx
  · simp only [List.mem_singleton] at hx
    exact hx ▸ hρ

/-- **R-WV-TOP, node fact.** -/
theorem Value.ArlOk0_m257I.wrapVTop_m275B {β : Option Lifetime} {τ_f : BC.Ty} {ρ : Lifetime}
    {n : Value} {X : BC.Ty}
    (h : TyPassesLoan_m275B (.mutLoan (BC.LftVar.ofOpt β) τ_f) [] ρ) :
    (Value.virtualMutLoan ρ ρ n X []).ArlOk0_m257I β τ_f :=
  .inl (by rw [Value.spineView_vml_m275B]; exact TyRef0_m257I.wrapVTop_m275B h)

/-- **WRAP-V-IN, node fact (keep form).** The content `FML(γ, v)` of an activated reserved loan with
    stored future `τ_f` has the node `N` at the structural path `R` of `v`; `N` is wrapped as
    `VML(ρ, ρ, N, X, [])`. When the stored type passes `ρ` along `R`'s type path, the node fact of the
    old content gives the one of the new content. -/
theorem Value.ArlOk0_m257I.wrapVIn_m275B {β γ : Option Lifetime} {τ_f : BC.Ty} {v v' N : Value}
    {R : PathElems} {ρ : Lifetime} {X : BC.Ty} (hR : v.StructAlong R) (hrN : Read v R N)
    (hw : Write v R (.virtualMutLoan ρ ρ N X []) v')
    (hpass : TyPassesLoan_m275B (.mutLoan (BC.LftVar.ofOpt β) τ_f)
      (BC.PathElems.toRSteps_m269A (PathElems.toBCS R)) ρ)
    (h : (Value.fakeMutLoan γ v).ArlOk0_m257I β τ_f) :
    (Value.fakeMutLoan γ v').ArlOk0_m257I β τ_f := by
  rcases h with h | ⟨hres, -⟩
  · refine .inl ?_
    have hst := Read.structAt_spineView_m275B hrN hR
    have hrep := Write.spineView_replaceAt_struct_m275B R hR hrN hw
    rw [Value.spineView_vml_m275B] at hrep
    simp only [Value.spineView_m275B] at h ⊢
    rw [BC.LftVar.monadLift_eq_ofOpt] at h ⊢
    intro π K hwk
    cases hwk with
    | nil => exact h [] [] .nil
    | @mutLoan _ a _ _ K₀ he hw₀ =>
        obtain rfl := BC.LftVar.ofOpt_inj.mp he
        rcases RWalk_m257I.replaceAt_m269A hrep hw₀ with ⟨π', rfl, hw'⟩ | hw'
        · obtain ⟨rfl, hK₀⟩ := RWalk_m257I.vml_m275B hw'
          -- the old walk to the node's position
          have hold : RWalk_m257I (.mutLoan (BC.LftVar.ofOpt γ) v.spineView_m275B)
              (BC.PathElems.toRSteps_m269A (PathElems.toBCS R) ++ []) [γ] :=
            .mutLoan rfl ((RWalk_m257I.structAt_iff_m269A hst [] []).mpr .nil)
          obtain ⟨K₁, hK₁, hk₁⟩ := h _ _ hold
          rw [List.append_nil] at hK₁
          obtain ⟨K₂, hK₂, hρ, hsub⟩ := hpass K₁ hK₁
          refine ⟨K₂, by simpa using hK₂, fun x hx => ?_⟩
          rcases List.mem_cons.mp hx with rfl | hx
          · rcases hk₁ x (List.mem_singleton_self _) with hn | hm
            · exact .inl hn
            · exact .inr (hsub x hm)
          · rcases hK₀ with rfl | rfl
            · simp at hx
            · simp only [List.mem_singleton] at hx
              exact .inr (hx ▸ hρ)
        · exact h _ _ (.mutLoan rfl hw')
  · exact hres.elim

end BorrowCheck.LLBCA

end
