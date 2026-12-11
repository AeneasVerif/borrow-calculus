module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DeadGoodPath256
public import BorrowCheck.BC.Proofs.FieldTypesExists
public import BorrowCheck.BC.Proofs.Variance

/-!
# T1: the declared variance of a header comparison as a node certificate (round m559B)

`reports/bc3-wB-m559.md`; T1 of `reports/bc3-wI-m535.md` (TOP-ABSORB), the composition of m535I cp. 2.
Two instantiations `F = T_d.fieldTypesExists n αs τs γs [k]` and `F' = T_d.fieldTypesExists n αs' τs' γs [k]`
of a declared field, whose arguments are compared as Subtype-Adt compares them (lifetimes by `LftComp` at the
declared variance, types by `SubtypeMV` at the declared variance), are related NODE BY NODE along every
transparent path (`BC.Ty.GPath_m256A`): a mutable-borrow node `&β mut (p | c)` of `F` has a twin
`&β' mut (p' | c')` of `F'` at the same path with `β ≥ β'`, `c ≤ c'` and `p' ≤ p` (at `∅`)
(`BC.Ty.NPN_m559B`) — provided the type arguments are themselves node-related at every covariant-usable
binder (true when they coincide, `BC.Ty.NPN_m559B.refl`). The lifetime-argument part of a header
comparison is therefore congruence-only: it never absorbs.

* `BC.Ty.NPN_m559B`: the node relation at paths of length at most `k`;
* `BC.npSkel_m559B`: the relation between two instantiations of a declared skeleton (`WfVariance`, at a
  polarity accommodating covariance), by induction on the path bound and the skeleton's size;
  `WfVariance.substDeclM` compares the node's components; an ADT node of the skeleton re-enters at the
  nested declaration (`BC.npField_m559B`) with instantiated arguments compared by variance soundness;
* `BC.npField_m559B` / `BC.npFieldsExists_m559B`: the relation between instantiated field types
  (`TypeDecl.fieldTypesExists_subtype`'s side conditions).

Proof-only; no rule, invariant or definition of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- Proof-only (round m559B): **node relation along transparent paths of length at most `k`**: every
    mutable-borrow node `&β mut (p | c)` of `σ` at a transparent path `P` has a twin `&β' mut (p' | c')` of
    `σ'` at `P` with `β ≥ β'`, `c ≤ c'` and `p' ≤ p` at `∅`. -/
def Ty.NPN_m559B (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (ok : Option Lifetime → Prop) (k : Nat)
    (σ σ' : Ty) : Prop :=
  ∀ (P : PathElems) (β : Option Lifetime) (p c : Ty), P.length ≤ k →
    Ty.GPath_m256A D ok σ P (.mutBorrow (LftVar.ofOpt β) p c) →
    ∃ (β' : Option Lifetime) (p' c' : Ty),
      Ty.GPath_m256A D ok σ' P (.mutBorrow (LftVar.ofOpt β') p' c') ∧
      LftGe Γ β β' ∧ Subtype D Δ Γ ∅ c c' ∧ Subtype D Δ Γ ∅ p' p

namespace Ty.NPN_m559B

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ok : Option Lifetime → Prop}

/-- A smaller bound. -/
theorem mono {k k' : Nat} (hk : k' ≤ k) {σ σ' : Ty} (h : Ty.NPN_m559B D Δ Γ ok k σ σ') :
    Ty.NPN_m559B D Δ Γ ok k' σ σ' :=
  fun P β p c hP hg => h P β p c (le_trans hP hk) hg

/-- **A type is node-related to itself** (reflexivity at every node). -/
theorem refl (k : Nat) (σ : Ty) : Ty.NPN_m559B D Δ Γ ok k σ σ :=
  fun _ β p c _ hg => ⟨β, p, c, hg, LftLe.refl, .refl, .refl⟩

end Ty.NPN_m559B

/-- The coercion of optional lifetimes is injective. -/
theorem LftVar.ofOpt_injective_m559B : Function.Injective LftVar.ofOpt :=
  fun _ _ h => LftVar.ofOpt_inj.mp h

/-- `cov ≤ p` and `cov ≤ q` give `cov ≤ p ∘ q`. -/
theorem Variance.cov_le_compose_m559B {p q : Variance} (hp : Variance.covariant ≤ p)
    (hq : Variance.covariant ≤ q) : Variance.covariant ≤ p.compose q := by
  cases p with
  | covariant => exact hq
  | contravariant => exact absurd hp (by simp [LE.le, Variance.Le])
  | invariant => exact Variance.le_invariant

/-- `cov ≤ p` gives `contra ≤ p.reverse`. -/
theorem Variance.contra_le_reverse_m559B {p : Variance} (hp : Variance.covariant ≤ p) :
    Variance.contravariant ≤ p.reverse := by
  cases p with
  | covariant => exact Variance.le_refl
  | contravariant => exact absurd hp (by simp [LE.le, Variance.Le])
  | invariant => exact Variance.le_invariant

/-- A covariant-accommodating comparison gives the forward subtyping at `∅`. -/
theorem SubtypeMV.out_cov_m559B {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ τ' : Ty} (hp : Variance.covariant ≤ p) (h : SubtypeMV D Δ Γ .regular p τ τ') :
    Subtype D Δ Γ ∅ τ τ' := by
  have h' := SubtypeMV.of_leM hp h
  cases h' with
  | covariant h₀ => exact h₀

/-- A contravariant-accommodating comparison gives the backward subtyping at `∅`. -/
theorem SubtypeMV.out_contra_m559B {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {p : Variance}
    {τ τ' : Ty} (hp : Variance.contravariant ≤ p) (h : SubtypeMV D Δ Γ .regular p τ τ') :
    Subtype D Δ Γ ∅ τ' τ := by
  have h' := SubtypeMV.of_leM hp h
  cases h' with
  | contravariant h₀ => exact h₀

/-- A covariant-accommodating lifetime comparison is `≥`. -/
theorem LftComp.ge_m559B {Γ : LftCtx} {p : Variance} {α β : Option Lifetime}
    (hp : Variance.covariant ≤ p) (h : LftComp Γ p α β) : LftGe Γ α β :=
  LftComp.of_le hp h

/-- The inversion of a transparent path at an ADT type whose lifetime arguments are coerced. -/
theorem Ty.GPath_m256A.adt_inv_m559B {D : DeclCtx} {ok : Option Lifetime → Prop} {T : String}
    {αs : List (Option Lifetime)} {τs : List Ty} {P : PathElems} {u : Ty}
    (h : Ty.GPath_m256A D ok (.adt T (αs.map LftVar.ofOpt) τs) P u) :
    P = [] ∧ u = .adt T (αs.map LftVar.ofOpt) τs ∨
      ∃ (T_d : TypeDecl) (n k : Nat) (γs : List (Option Lifetime)) (F : Ty) (P' : PathElems),
        P = .field k :: P' ∧ D.HasTypeDecl T T_d ∧ γs.length = (T_d.ctorExists n).length ∧
        (∀ g ∈ γs, ok g) ∧ (T_d.fieldTypesExists n αs τs γs)[k]? = some F ∧
        Ty.GPath_m256A D ok F P' u := by
  generalize hσ : Ty.adt T (αs.map LftVar.ofOpt) τs = σ at h
  cases h with
  | nil => exact .inl ⟨rfl, rfl⟩
  | @adt T' T_d n k αs' τs' γs F u' P' hd hl hok hF hg =>
      injection hσ with hT hαs hτs
      subst hT hτs
      have hαe : αs = αs' := List.map_injective_iff.mpr LftVar.ofOpt_injective_m559B hαs
      subst hαe
      exact .inr ⟨T_d, n, k, γs, F, P', rfl, hd, hl, hok, hF, hg⟩
  | box => cases hσ
  | tuple => cases hσ
  | cons => cases hσ
  | mutBorrow => cases hσ
  | mutLoan => cases hσ
  | shrLoan => cases hσ
  | resLoan => cases hσ
  | resLoanCur => cases hσ
  | resBorrow => cases hσ
  | ite0 => cases hσ
  | ite1 => cases hσ
  | variants => cases hσ

/-! ### The relation between two instantiations of a declared skeleton -/

/-- Proof-only (round m559B): **the skeleton statement at bound `k`** — two instantiations of a declared
    skeleton `f` (well-formed variance at a polarity accommodating covariance, the side conditions of
    `WfVariance.substDeclM`), at arguments compared as Subtype-Adt compares them, whose type arguments are
    node-related at every covariant-usable binder, are node-related. -/
def NPSkelStmt_m559B (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (ok : Option Lifetime → Prop)
    (k : Nat) (f : Ty) : Prop :=
  ∀ {T_d : TypeDecl} {p : Variance} {αs αs' : List (Option Lifetime)} {τs τs' : List Ty},
    Variance.covariant ≤ p → WfVariance D p T_d f → Ty.fnVars D f ⊆ T_d.callVars →
    τs.map Ty.shape = τs'.map Ty.shape →
    (∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance
        (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name)) →
    VarHyp D Δ Γ T_d .regular τs τs' f.typeVars →
    SubstWfOkC D T_d Δ τs τs' →
    f.WellFormed D T_d.tyVarCtx → f.ArityOk D → f.noEmptyLifetime →
    (∀ j (hj : j < T_d.typeVars.length), Variance.covariant ≤ (T_d.typeVars[j]).variance →
      Ty.NPN_m559B D Δ Γ ok k
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))) →
    Ty.NPN_m559B D Δ Γ ok k (f.substDecl T_d (αs.map LftVar.ofOpt) τs)
      (f.substDecl T_d (αs'.map LftVar.ofOpt) τs')

/-- Proof-only (round m559B): **the field statement at bound `k`** — the instantiated field types of a
    declaration at arguments compared as Subtype-Adt compares them (`TypeDecl.fieldTypesExists_subtype`'s
    hypotheses), the type arguments node-related at every covariant-usable binder, are node-related, for
    the same existential arguments. -/
def NPFieldStmt_m559B (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (ok : Option Lifetime → Prop)
    (k : Nat) : Prop :=
  ∀ {U : String} {U_d : TypeDecl} {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List Ty},
    D.WellFormed → D.HasTypeDecl U U_d → SubstWfOk D U_d Δ τs τs' →
    (hlenα : αs.length = αs'.length) →
    (∀ i (hi : i < αs.length), LftComp Γ (U_d.lftVariance i) αs[i] αs'[i]) →
    (hlenτ : τs.length = τs'.length) →
    (∀ j (hj : j < τs.length),
      SubtypeMV D Δ Γ (U_d.adtMode j .regular) (U_d.tyVarVariance j) τs[j] τs'[j]) →
    (∀ v ∈ τs, v.WellFormed D Δ) → (∀ v ∈ τs', v.WellFormed D Δ) →
    (∀ j (hj : j < τs.length), Variance.covariant ≤ U_d.tyVarVariance j →
      Ty.NPN_m559B D Δ Γ ok k τs[j] τs'[j]) →
    ∀ (γs : List (Option Lifetime)) (kf : Nat) (hk : kf < (U_d.fieldTypesExists n αs τs γs).length),
      Ty.NPN_m559B D Δ Γ ok k (U_d.fieldTypesExists n αs τs γs)[kf]
        ((U_d.fieldTypesExists n αs' τs' γs)[kf]'(by
          simpa only [TypeDecl.length_fieldTypesExists] using hk))

/-- **The field statement from the skeleton statement** (the plumbing of
    `TypeDecl.fieldTypesExists_subtype`: the binders of the constructor, `WfVariance.extendLfts`). -/
theorem npField_of_skel_m559B {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ok : Option Lifetime → Prop} {k : Nat} (hS : ∀ f, NPSkelStmt_m559B D Δ Γ ok k f) :
    NPFieldStmt_m559B D Δ Γ ok k := by
  intro U U_d n αs αs' τs τs' hD hd hok hlenα hα hlenτ hτ hargs hargs' hnp γs kf hk
  have hcons := hD.consistent hd
  have hvar := hD.wfVarianceCond hd
  have hctors := hD.wellFormedCtors hd
  have hcall := hD.wfCall hd
  have hshape : τs.map Ty.shape = τs'.map Ty.shape := by
    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
    simp only [List.getElem_map]
    exact (hτ j (by simpa using hj)).toShape
  simp only [TypeDecl.fieldTypesExists_eq_substDecl, List.length_map] at hk
  simp only [TypeDecl.fieldTypesExists_eq_substDecl, List.getElem_map]
  have hn : n < U_d.constructors.length := by
    by_contra hn
    have hempty : U_d.ctor n = ⟨none, [], []⟩ := by
      simp only [TypeDecl.ctor,
        List.getElem?_eq_none (show U_d.constructors.length ≤ n by omega),
        Option.getD_none]
    rw [hempty] at hk
    simp at hk
  have hwf : WfVariance D .covariant (U_d.ctorBinders n) ((U_d.ctor n).types[kf]'hk) :=
    WfVariance.extendLfts (γs := U_d.ctorExists n) _ _ (Nat.lt_succ_self _)
      (hvar.types (TypeDecl.ctor_mem hn) (List.getElem_mem hk))
  have hwff : ((U_d.ctor n).types[kf]'hk).WellFormed D U_d.tyVarCtx :=
    hctors.types (TypeDecl.ctor_mem hn) kf hk
  have hnd : (U_d.typeVars.map TyVarBinder.name).Nodup := hcons.2.2.2.2.2.1
  refine hS _ Variance.le_refl hwf
    (hcall.field hctors (TypeDecl.ctor_mem hn) (List.getElem_mem hk)) hshape
    (TypeDecl.lftArg_bridge_ctorBinders hcons hn hlenα hα γs)
    (fun j hj _ => TypeDecl.tyArg_bridge (T_d := U_d) hnd hlenτ hτ j hj)
    ((SubstWfOkC.of_positional hok hargs hargs' hnd).ctorBinders n) hwff
    (Ty.WellFormed.arityOk hwff)
    (hcons.2.2.1 _ (TypeDecl.ctor_mem hn) _ (List.getElem_mem hk)) ?_
  intro j hj hcov
  have hj' : j < τs.length := by
    have := hok.len
    simp only [TypeDecl.ctorBinders] at hj
    omega
  have hj'' : j < U_d.typeVars.length := by simpa [TypeDecl.ctorBinders] using hj
  have e₁ : (U_d.tyArg τs (U_d.typeVars[j]).name).getD (.var (U_d.typeVars[j]).name) = τs[j] := by
    rw [TypeDecl.tyArg_getElem hnd hj'', List.getElem?_eq_getElem hj', Option.getD_some]
  have e₂ : (U_d.tyArg τs' (U_d.typeVars[j]).name).getD (.var (U_d.typeVars[j]).name) =
      τs'[j]'(by omega) := by
    rw [TypeDecl.tyArg_getElem hnd hj'', List.getElem?_eq_getElem (show j < τs'.length by omega),
      Option.getD_some]
  have hcov' : Variance.covariant ≤ U_d.tyVarVariance j := by
    rw [TypeDecl.tyVarVariance_getElem hj'']
    exact hcov
  have h := hnp j hj' hcov'
  change Ty.NPN_m559B D Δ Γ ok k
    ((U_d.tyArg τs (U_d.typeVars[j]).name).getD (.var (U_d.typeVars[j]).name))
    ((U_d.tyArg τs' (U_d.typeVars[j]).name).getD (.var (U_d.typeVars[j]).name))
  rw [e₁, e₂]
  exact h

/-- **T1, the skeleton statement at every bound** (round m559B): strong induction on the path bound `k`
    and, inside, induction on the skeleton's size. A node of the skeleton is compared componentwise by
    variance soundness (`WfVariance.substDeclM`); a type variable is an argument (the hypothesis); an ADT
    node of the skeleton is entered at the nested declaration, whose instantiated arguments are compared
    by variance soundness and node-related by the induction at the smaller bound. -/
theorem npSkel_m559B {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ok : Option Lifetime → Prop} :
    ∀ k f, NPSkelStmt_m559B D Δ Γ ok k f := by
  intro k
  induction k using Nat.strong_induction_on with
  | _ k IHk =>
  suffices H : ∀ N f, f.nodes < N → NPSkelStmt_m559B D Δ Γ ok k f from
    fun f => H _ f (Nat.lt_succ_self _)
  intro N
  induction N with
  | zero => intro f hN; exact absurd hN (Nat.not_lt_zero _)
  | succ N IH =>
  intro f hN T_d p αs αs' τs τs' hp h hfv hs hα hτ hok hw ha hne hnp
  cases h with
  | lit heq =>
      subst heq
      intro P β pp cc _ hg
      simp only [Ty.substDecl] at hg
      generalize hu : Ty.mutBorrow (LftVar.ofOpt β) pp cc = u at hg
      cases hg with
      | nil => cases hu
  | bot heq =>
      subst heq
      intro P β pp cc _ hg
      simp only [Ty.substDecl] at hg
      generalize hu : Ty.mutBorrow (LftVar.ofOpt β) pp cc = u at hg
      cases hg with
      | nil => cases hu
  | @var _ _ _ a i hi heq hname hle =>
      subst heq hname
      simp only [Ty.substDecl]
      exact hnp i hi (Variance.le_trans hp hle)
  | @tuple _ _ _ vs heq hvs =>
      subst heq
      simp only [Ty.nodes] at hN
      rw [Ty.WellFormed.tuple_iff] at hw
      simp only [Ty.noEmptyLifetime] at hne
      simp only [Ty.ArityOk] at ha
      intro P β pp cc hP hg
      simp only [Ty.substDecl] at hg ⊢
      generalize hu : Ty.mutBorrow (LftVar.ofOpt β) pp cc = u at hg
      cases hg with
      | nil => cases hu
      | @tuple _ i τ _ P' hget hg' =>
          subst hu
          rw [List.getElem?_map] at hget
          cases hvi : vs[i]? with
          | none => simp [hvi] at hget
          | some v =>
              simp only [hvi, Option.map_some, Option.some.injEq] at hget
              subst hget
              obtain ⟨hi', rfl⟩ := List.getElem?_eq_some_iff.mp hvi
              obtain ⟨β', p', c', hg'', hge, hc, hp'⟩ :=
                IH vs[i] (by have := Tys.nodes_getElem_le vs i hi'; omega) hp (hvs i hi')
                  (fun a ha' => hfv (Ty.InFnVars.tuple rfl hi' ha')) hs hα
                  (hτ.mono (Ty.typeVars_tuple_sub (List.getElem_mem hi'))) hok
                  (hw vs[i] (List.getElem_mem hi')) (ha.get i hi') (hne _ (List.getElem_mem hi'))
                  hnp P' β pp cc (by simp at hP; omega) hg'
              exact ⟨β', p', c', .tuple (by simp [hvi]) hg'', hge, hc, hp'⟩
  | @box _ _ _ v₀ heq hv₀ =>
      subst heq
      simp only [Ty.nodes] at hN
      rw [Ty.WellFormed.box_iff] at hw
      simp only [Ty.noEmptyLifetime] at hne
      intro P β pp cc hP hg
      simp only [Ty.substDecl] at hg ⊢
      generalize hu : Ty.mutBorrow (LftVar.ofOpt β) pp cc = u at hg
      cases hg with
      | nil => cases hu
      | box hg' =>
          subst hu
          obtain ⟨β', p', c', hg'', hge, hc, hp'⟩ :=
            IH v₀ (by omega) hp hv₀ (fun a ha' => hfv (Ty.InFnVars.box rfl ha')) hs hα
              (hτ.mono (by simp only [Ty.typeVars]; rfl)) hok hw ha hne hnp _ β pp cc
              (by simp at hP; omega) hg'
          exact ⟨β', p', c', .box hg'', hge, hc, hp'⟩
  | @mutBorrow _ _ _ ℓ τ_p τ_c heq hℓ hpv hcv =>
      subst heq
      simp only [Ty.nodes] at hN
      rw [Ty.WellFormed.mutBorrow_iff] at hw
      simp only [Ty.noEmptyLifetime] at hne
      intro P β pp cc hP hg
      simp only [Ty.substDecl] at hg ⊢
      generalize hu : Ty.mutBorrow (LftVar.ofOpt β) pp cc = u at hg
      cases hg with
      | nil =>
          simp only [Ty.mutBorrow.injEq] at hu
          obtain ⟨hβ, rfl, rfl⟩ := hu
          have hβ' : β = ℓ.bind (T_d.lftArg αs) := by
            simp only [LftVar.monadLift_eq_ofOpt,
              TypeDecl.substLftVar_ofOpt, LftVar.ofOpt_inj] at hβ
            exact hβ
          subst hβ'
          refine ⟨ℓ.bind (T_d.lftArg αs'), τ_p.substDecl T_d (αs'.map LftVar.ofOpt) τs',
            τ_c.substDecl T_d (αs'.map LftVar.ofOpt) τs', ?_, LftComp.ge_m559B hp (hℓ.lftComp hα), ?_, ?_⟩
          · simp only [LftVar.monadLift_eq_ofOpt,
              TypeDecl.substLftVar_ofOpt]
            exact .nil
          · exact SubtypeMV.out_cov_m559B hp
              (hcv.substDeclM (fun a ha' => hfv (Ty.InFnVars.mutBorrowCurrent rfl ha')) .regular
                hs hα (hτ.mono fun _ hm => by
                  simp only [Ty.typeVars, Finset.mem_union]; exact .inr hm) hok hw.2.2.1 ha.2
                hne.2.2)
          · exact SubtypeMV.out_contra_m559B (Variance.contra_le_reverse_m559B hp)
              (hpv.substDeclM (fun a ha' => hfv (Ty.InFnVars.mutBorrowPromised rfl ha')) .regular
                hs hα (hτ.mono fun _ hm => by
                  simp only [Ty.typeVars, Finset.mem_union]; exact .inl hm) hok hw.2.1 ha.1
                hne.2.1)
      | mutBorrow hg' =>
          subst hu
          obtain ⟨β', p', c', hg'', hge, hc, hp'⟩ :=
            IH τ_c (by omega) hp hcv (fun a ha' => hfv (Ty.InFnVars.mutBorrowCurrent rfl ha')) hs hα
              (hτ.mono fun _ hm => by simp only [Ty.typeVars, Finset.mem_union]; exact .inr hm)
              hok hw.2.2.1 ha.2 hne.2.2 hnp _ β pp cc (by simp at hP; omega) hg'
          exact ⟨β', p', c', .mutBorrow hg'', hge, hc, hp'⟩
  | @shrBorrow _ _ _ ℓ τ₀ heq _ _ =>
      subst heq
      intro P β pp cc _ hg
      simp only [Ty.substDecl] at hg
      generalize hu : Ty.mutBorrow (LftVar.ofOpt β) pp cc = u at hg
      cases hg with
      | nil => cases hu
  | @mutLoan _ _ _ ℓ τ₀ heq _ h₀ =>
      subst heq
      simp only [Ty.nodes] at hN
      rw [Ty.WellFormed.mutLoan_iff] at hw
      simp only [Ty.noEmptyLifetime] at hne
      intro P β pp cc hP hg
      simp only [Ty.substDecl] at hg ⊢
      generalize hu : Ty.mutBorrow (LftVar.ofOpt β) pp cc = u at hg
      cases hg with
      | nil => cases hu
      | mutLoan hg' =>
          subst hu
          obtain ⟨β', p', c', hg'', hge, hc, hp'⟩ :=
            IH τ₀ (by omega) hp h₀ (fun a ha' => hfv (Ty.InFnVars.mutLoan rfl ha')) hs hα
              (hτ.mono (by simp only [Ty.typeVars]; rfl)) hok hw.1 ha hne.2 hnp _ β pp cc hP hg'
          exact ⟨β', p', c', .mutLoan hg'', hge, hc, hp'⟩
  | @shrLoan _ _ _ ℓ τ₀ heq _ h₀ =>
      subst heq
      simp only [Ty.nodes] at hN
      rw [Ty.WellFormed.shrLoan_iff] at hw
      simp only [Ty.noEmptyLifetime] at hne
      intro P β pp cc hP hg
      simp only [Ty.substDecl] at hg ⊢
      generalize hu : Ty.mutBorrow (LftVar.ofOpt β) pp cc = u at hg
      cases hg with
      | nil => cases hu
      | shrLoan hg' =>
          subst hu
          obtain ⟨β', p', c', hg'', hge, hc, hp'⟩ :=
            IH τ₀ (by omega) hp h₀ (fun a ha' => hfv (Ty.InFnVars.shrLoan rfl ha')) hs hα
              (hτ.mono (by simp only [Ty.typeVars]; rfl)) hok hw.1 ha hne.2 hnp _ β pp cc hP hg'
          exact ⟨β', p', c', .shrLoan hg'', hge, hc, hp'⟩
  | @resBorrow _ _ _ ℓ ℓ' τ_p τ_f heq _ hℓ' hpv hfv' =>
      subst heq
      simp only [Ty.nodes] at hN
      rw [Ty.WellFormed.resBorrow_iff] at hw
      simp only [Ty.noEmptyLifetime] at hne
      intro P β pp cc hP hg
      simp only [Ty.substDecl] at hg ⊢
      generalize hu : Ty.mutBorrow (LftVar.ofOpt β) pp cc = u at hg
      cases hg with
      | nil => cases hu
      | resBorrow hg₁ =>
          subst hu
          generalize hu : Ty.mutBorrow (LftVar.ofOpt β) pp cc = u at hg₁
          cases hg₁ with
          | nil =>
              simp only [Ty.mutBorrow.injEq] at hu
              obtain ⟨hβ, rfl, rfl⟩ := hu
              have hβ' : β = ℓ'.bind (T_d.lftArg αs) := by
                simp only [LftVar.monadLift_eq_ofOpt,
                  TypeDecl.substLftVar_ofOpt, LftVar.ofOpt_inj] at hβ
                exact hβ
              subst hβ'
              refine ⟨ℓ'.bind (T_d.lftArg αs'), τ_f.substDecl T_d (αs'.map LftVar.ofOpt) τs',
                τ_p.substDecl T_d (αs'.map LftVar.ofOpt) τs', ?_,
                LftComp.ge_m559B hp (hℓ'.lftComp hα), ?_, ?_⟩
              · simp only [LftVar.monadLift_eq_ofOpt,
                  TypeDecl.substLftVar_ofOpt]
                exact .resBorrow .nil
              · exact SubtypeMV.out_cov_m559B hp
                  (hpv.substDeclM (fun a ha' => hfv (Ty.InFnVars.resBorrowPromised rfl ha'))
                    .regular hs hα (hτ.mono fun _ hm => by
                      simp only [Ty.typeVars, Finset.mem_union]; exact .inl hm) hok hw.2.1 ha.1
                    hne.2.2.1)
              · exact SubtypeMV.out_contra_m559B (Variance.contra_le_reverse_m559B hp)
                  (hfv'.substDeclM (fun a ha' => hfv (Ty.InFnVars.resBorrowFuture rfl ha'))
                    .regular hs hα (hτ.mono fun _ hm => by
                      simp only [Ty.typeVars, Finset.mem_union]; exact .inr hm) hok hw.2.2.1 ha.2
                    hne.2.2.2)
          | mutBorrow hg' =>
              subst hu
              obtain ⟨β', p', c', hg'', hge, hc, hp'⟩ :=
                IH τ_p (by omega) hp hpv
                  (fun a ha' => hfv (Ty.InFnVars.resBorrowPromised rfl ha')) hs hα
                  (hτ.mono fun _ hm => by simp only [Ty.typeVars, Finset.mem_union]; exact .inl hm)
                  hok hw.2.1 ha.1 hne.2.2.1 hnp _ β pp cc (by simp at hP; omega) hg'
              exact ⟨β', p', c', .resBorrow (.mutBorrow hg''), hge, hc, hp'⟩
  | @resLoan _ _ _ ℓ ℓ' τ_p τ_c τ_f heq _ _ _ hcv hfv' =>
      subst heq
      simp only [Ty.nodes] at hN
      rw [Ty.WellFormed.resLoan_iff] at hw
      simp only [Ty.noEmptyLifetime] at hne
      intro P β pp cc hP hg
      simp only [Ty.substDecl] at hg ⊢
      generalize hu : Ty.mutBorrow (LftVar.ofOpt β) pp cc = u at hg
      cases hg with
      | nil => cases hu
      | resLoan hg₁ =>
          subst hu
          generalize hu : Ty.mutBorrow (LftVar.ofOpt β) pp cc = u at hg₁
          cases hg₁ with
          | nil => cases hu
          | mutLoan hg' =>
              subst hu
              obtain ⟨β', p', c', hg'', hge, hc, hp'⟩ :=
                IH τ_f (by omega) hp hfv'
                  (fun a ha' => hfv (Ty.InFnVars.resLoanFuture rfl ha')) hs hα
                  (hτ.mono fun _ hm => by simp only [Ty.typeVars, Finset.mem_union]; exact .inr hm)
                  hok hw.2.2.2.2.1 ha.2.2 hne.2.2.2.2 hnp _ β pp cc hP hg'
              exact ⟨β', p', c', .resLoan (.mutLoan hg''), hge, hc, hp'⟩
      | resLoanCur hg' =>
          subst hu
          obtain ⟨β', p', c', hg'', hge, hc, hp'⟩ :=
            IH τ_c (by omega) hp hcv (fun a ha' => hfv (Ty.InFnVars.resLoanCurrent rfl ha')) hs hα
              (hτ.mono fun _ hm => by
                simp only [Ty.typeVars, Finset.mem_union]; exact .inl (.inr hm))
              hok hw.2.2.2.1 ha.2.1 hne.2.2.2.1 hnp _ β pp cc (by simp at hP; omega) hg'
          exact ⟨β', p', c', .resLoanCur hg'', hge, hc, hp'⟩
  | @cons _ _ _ U n₀ ts υs heq hυs =>
      subst heq
      simp only [Ty.nodes] at hN
      rw [Ty.WellFormed.cons_iff] at hw
      simp only [Ty.noEmptyLifetime] at hne
      simp only [Ty.ArityOk] at ha
      obtain ⟨-, -, -, -, hArityFields⟩ := ha
      intro P β pp cc hP hg
      simp only [Ty.substDecl] at hg ⊢
      generalize hu : Ty.mutBorrow (LftVar.ofOpt β) pp cc = u at hg
      cases hg with
      | nil => cases hu
      | @cons _ _ _ _ kk υ _ P' hget hg' =>
          subst hu
          rw [List.getElem?_map] at hget
          cases hvi : υs[kk]? with
          | none => simp [hvi] at hget
          | some v =>
              simp only [hvi, Option.map_some, Option.some.injEq] at hget
              subst hget
              obtain ⟨hk', rfl⟩ := List.getElem?_eq_some_iff.mp hvi
              obtain ⟨β', p', c', hg'', hge, hc, hp'⟩ :=
                IH υs[kk] (by have := Tys.nodes_getElem_le υs kk hk'; omega) hp (hυs kk hk')
                  (fun a ha' => hfv (Ty.InFnVars.cons rfl hk' ha')) hs hα
                  (hτ.mono (Ty.typeVars_cons_sub (List.getElem_mem hk'))) hok
                  (hw.2.2 _ (List.getElem_mem hk')) (hArityFields.get kk hk')
                  (hne.2 _ (List.getElem_mem hk')) hnp P' β pp cc (by simp at hP; omega) hg'
              exact ⟨β', p', c', .cons (by simp [hvi]) hg'', hge, hc, hp'⟩
  | @fnPtr _ _ _ n₀ C fs f₀ βs₀ heq _ _ _ _ _ =>
      subst heq
      intro P β pp cc _ hg
      simp only [Ty.substDecl] at hg
      generalize hu : Ty.mutBorrow (LftVar.ofOpt β) pp cc = u at hg
      cases hg with
      | nil => cases hu
  | @adt _ _ _ U U_d as ts heq hd _ _ hlftarg hts =>
      subst heq
      simp only [Ty.nodes] at hN
      rw [Ty.WellFormed.adt_iff] at hw
      simp only [Ty.noEmptyLifetime] at hne
      simp only [Ty.ArityOk] at ha
      obtain ⟨⟨U_d', hd', _, hlenU⟩, hwfArgs, -⟩ := hw
      cases hd.unique hd'
      obtain ⟨U_d', hd', _, hArityArgs⟩ := ha
      cases hd.unique hd'
      intro P β pp cc hP hg
      simp only [Ty.substDecl, TypeDecl.map_substLftVar_ofOpt] at hg ⊢
      rcases Ty.GPath_m256A.adt_inv_m559B hg with ⟨-, hu⟩ |
        ⟨U_d₂, n, kf, γs, F, P', rfl, hd₂, hl, hokγ, hF, hg'⟩
      · cases hu
      cases hd.unique hd₂
      obtain ⟨k₁, rfl⟩ : ∃ k₁, k = k₁ + 1 := ⟨k - 1, by simp at hP; omega⟩
      have hP' : P'.length ≤ k₁ := by simp at hP; omega
      /- the instantiated type arguments are well formed and compared by variance soundness -/
      have hfvj : ∀ j (hj : j < ts.length), Ty.fnVars D ts[j] ⊆ T_d.callVars := by
        intro j hj
        by_cases hcj : U_d.varIsCall j = true
        · exact fun a ha' => hfv (Ty.InFnVars.adtCall rfl hd hj hcj (Ty.InFnVars.mem_tyvars ha'))
        · exact fun a ha' => hfv (Ty.InFnVars.adtNotCall rfl hd hj hcj ha')
      have hτU : ∀ j (hj : j < (ts.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs)).length),
          SubtypeMV D Δ Γ (U_d.adtMode j .regular) (U_d.tyVarVariance j)
            (ts.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs))[j]
            ((ts.map (Ty.substDecl T_d (αs'.map LftVar.ofOpt) τs'))[j]'(by simpa using hj)) := by
        intro j hj
        have hj' : j < ts.length := by simpa using hj
        simp only [List.getElem_map]
        have hsub := Ty.typeVars_adt_sub (T := U) (αs := as.map LftVar.ofOpt)
          (List.getElem_mem hj')
        have hτj : VarHyp D Δ Γ T_d (U_d.adtMode j .regular) τs τs' ts[j].typeVars := by
          by_cases hcj : U_d.varIsCall j = true
          · unfold TypeDecl.adtMode
            rw [if_pos hcj]
            exact VarHyp.fnptrOf hok.nodup (hτ.mono hsub)
              (fun a ha' => hfv (Ty.InFnVars.adtCall rfl hd hj' hcj ha'))
          · unfold TypeDecl.adtMode
            rw [if_neg hcj]
            exact hτ.mono hsub
        exact SubtypeMV.of_leM (Variance.le_compose hp)
          ((hts j hj').substDeclM (hfvj j hj') (U_d.adtMode j .regular) hs hα hτj hok
            (hwfArgs ts[j] (List.getElem_mem hj')) (hArityArgs.get j hj')
            (hne.2 _ (List.getElem_mem hj')))
      have hargsU : ∀ v ∈ ts.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs), v.WellFormed D Δ := by
        intro v hv
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
        exact hok.wfInst (hwfArgs t ht)
      have hargsU' : ∀ v ∈ ts.map (Ty.substDecl T_d (αs'.map LftVar.ofOpt) τs'),
          v.WellFormed D Δ := by
        intro v hv
        obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hv
        exact hok.wfInst' (hwfArgs t ht)
      have hshU : (ts.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs)).map Ty.shape =
          (ts.map (Ty.substDecl T_d (αs'.map LftVar.ofOpt) τs')).map Ty.shape := by
        refine List.ext_getElem (by simp) fun j hj _ => ?_
        simp only [List.getElem_map]
        have h := (hτU j (by simpa using hj)).toShape
        simpa only [List.getElem_map] using h
      have hokU : SubstWfOk D U_d Δ (ts.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs))
          (ts.map (Ty.substDecl T_d (αs'.map LftVar.ofOpt) τs')) :=
        ⟨hok.decls, by simpa using hlenU, by simpa using hlenU, fun v hv => (hargsU v hv).toL,
          fun v hv => (hargsU' v hv).toL, hshU, fun v hv => (hargsU v hv).closed,
          fun v hv => (hargsU' v hv).closed⟩
      have hαU : ∀ i (hi : i < (as.map fun b => b.bind (T_d.lftArg αs)).length),
          LftComp Γ (U_d.lftVariance i) (as.map fun b => b.bind (T_d.lftArg αs))[i]
            ((as.map fun b => b.bind (T_d.lftArg αs'))[i]'(by simpa using hi)) := by
        intro i hi
        have hi' : i < as.length := by simpa using hi
        simp only [List.getElem_map]
        exact LftComp.of_le (Variance.le_compose hp) ((hlftarg i hi').lftComp hα)
      have hnpU : ∀ j (hj : j < (ts.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs)).length),
          Variance.covariant ≤ U_d.tyVarVariance j →
          Ty.NPN_m559B D Δ Γ ok k₁ (ts.map (Ty.substDecl T_d (αs.map LftVar.ofOpt) τs))[j]
            ((ts.map (Ty.substDecl T_d (αs'.map LftVar.ofOpt) τs'))[j]'(by simpa using hj)) := by
        intro j hj hcov
        have hj' : j < ts.length := by simpa using hj
        have hsub := Ty.typeVars_adt_sub (T := U) (αs := as.map LftVar.ofOpt)
          (List.getElem_mem hj')
        simp only [List.getElem_map]
        exact IHk k₁ (by omega) ts[j] (Variance.cov_le_compose_m559B hp hcov) (hts j hj')
          (hfvj j hj') hs hα (hτ.mono hsub) hok (hwfArgs ts[j] (List.getElem_mem hj'))
          (hArityArgs.get j hj') (hne.2 _ (List.getElem_mem hj'))
          (fun j' hj'' hc => (hnp j' hj'' hc).mono (by omega))
      obtain ⟨hkf, rfl⟩ := List.getElem?_eq_some_iff.mp hF
      have hfield := npField_of_skel_m559B (fun f => IHk k₁ (by omega) f) hok.decls hd hokU
        (by simp) hαU (by simp) hτU hargsU hargsU' hnpU γs kf hkf
      obtain ⟨β', p', c', hg'', hge, hc, hp'⟩ := hfield P' β pp cc hP' hg'
      exact ⟨β', p', c', .adt hd hl hokγ (List.getElem?_eq_getElem _) hg'', hge, hc, hp'⟩

/-- **T1 at a Subtype-Adt header comparison** (round m559B): the premises of the trans-free
    Subtype-Adt `T⟨αs, τs⟩ ≤ T⟨αs', τs'⟩` (lifetimes by `LftComp` at the declared variance, type arguments
    by `SubtypeVTF`, `Call` parameters in the `fnptr` mode, both argument lists well formed, the declared
    arity), with the type arguments node-related at every covariant-usable binder, relate the instantiated
    field types node by node at every bound. -/
theorem npFieldsExists_m559B {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {ok : Option Lifetime → Prop} (hD : D.WellFormed) {T : String} {T_d : TypeDecl}
    (hT : D.HasTypeDecl T T_d) {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (hτs : τs.length = T_d.typeVars.length) (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length), SubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j])
    (hcall : ∀ j (hj : j < τs.length), T_d.varIsCall j = true →
      SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance j) τs[j] τs'[j])
    (hwτ' : ∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ)
    (hwτ : ∀ j (hj : j < τs.length), τs[j].WellFormed D Δ)
    (hnp : ∀ j (hj : j < τs.length), Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ k, Ty.NPN_m559B D Δ Γ ok k τs[j] τs'[j])
    (n : Nat) (γs : List (Option Lifetime)) (kf : Nat)
    (hk : kf < (T_d.fieldTypesExists n αs τs γs).length) (k : Nat) :
    Ty.NPN_m559B D Δ Γ ok k (T_d.fieldTypesExists n αs τs γs)[kf]
      ((T_d.fieldTypesExists n αs' τs' γs)[kf]'(by
        simpa only [TypeDecl.length_fieldTypesExists] using hk)) := by
  have hwτs : ∀ v ∈ τs, v.WellFormed D Δ := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    exact hwτ j hj
  have hwτs' : ∀ v ∈ τs', v.WellFormed D Δ := by
    intro v hv
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hv
    exact hwτ' j hj
  have hshape : τs.map Ty.shape = τs'.map Ty.shape := by
    refine List.ext_getElem (by simpa using hlenτ) fun j hj _ => ?_
    simp only [List.getElem_map]
    exact (hτ j (by simpa using hj)).toSubtypeV.toShape
  have hok : SubstWfOk D T_d Δ τs τs' :=
    ⟨hD, hτs.symm, hlenτ ▸ hτs.symm, fun v hv => (hwτs v hv).toL, fun v hv => (hwτs' v hv).toL,
      hshape, fun v hv => (hwτs v hv).closed, fun v hv => (hwτs' v hv).closed⟩
  refine npField_of_skel_m559B (fun f => npSkel_m559B k f) hD hT hok hlenα hα hlenτ
    (fun j hj => by
      unfold TypeDecl.adtMode
      split
      · exact hcall j hj ‹_›
      · exact (hτ j hj).toSubtypeV) hwτs hwτs' (fun j hj hc => hnp j hj hc k) γs kf hk

/-- Proof-only (round m559B): **the premises of a trans-free Subtype-Adt `T⟨αs, τs⟩ ≤ T⟨αs', τs'⟩` with
    node-related type arguments** (at every covariant-usable binder, at every bound): what T1
    (`BC.npFieldsExists_m559B`) reads. -/
def AdtNP_m559B (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (ok : Option Lifetime → Prop)
    (T_d : TypeDecl) (αs αs' : List (Option Lifetime)) (τs τs' : List Ty) : Prop :=
  ∃ (_ : αs.length = αs'.length) (hlenτ : τs.length = τs'.length),
    (∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) ∧
    (∀ j (hj : j < τs.length), SubtypeVTF D Δ Γ (T_d.tyVarVariance j) τs[j] τs'[j]) ∧
    (∀ j (hj : j < τs.length), T_d.varIsCall j = true →
      SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance j) τs[j] τs'[j]) ∧
    (∀ j (hj : j < τs'.length), τs'[j].WellFormed D Δ) ∧
    (∀ j (hj : j < τs.length), τs[j].WellFormed D Δ) ∧
    (∀ j (hj : j < τs.length), Variance.covariant ≤ T_d.tyVarVariance j →
      ∀ k, Ty.NPN_m559B D Δ Γ ok k τs[j] τs'[j])

/-- **T1 from `BC.AdtNP_m559B`**: the instantiated field types are node-related at every bound. -/
theorem AdtNP_m559B.np {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {ok : Option Lifetime → Prop}
    {T_d : TypeDecl} {αs αs' : List (Option Lifetime)} {τs τs' : List Ty}
    (h : AdtNP_m559B D Δ Γ ok T_d αs αs' τs τs') (hD : D.WellFormed) {T : String}
    (hT : D.HasTypeDecl T T_d) (hτs : τs.length = T_d.typeVars.length) (n : Nat)
    (γs : List (Option Lifetime)) (kf : Nat) (hk : kf < (T_d.fieldTypesExists n αs τs γs).length)
    (k : Nat) :
    Ty.NPN_m559B D Δ Γ ok k (T_d.fieldTypesExists n αs τs γs)[kf]
      ((T_d.fieldTypesExists n αs' τs' γs)[kf]'(by
        simpa only [TypeDecl.length_fieldTypesExists] using hk)) :=
  let ⟨hlenα, hlenτ, hα, hτ, hcall, hwτ', hwτ, hnp⟩ := h
  npFieldsExists_m559B hD hT hτs hlenα hα hlenτ hτ hcall hwτ' hwτ hnp n γs kf hk k

end BorrowCheck.BC

end
