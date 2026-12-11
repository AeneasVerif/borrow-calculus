module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassRelaxDead576

/-!
# RELAX-DEAD followed by Dead-Right of the re-headed fold's field (round m581B)

`reports/bc3-wB-m581.md` (agent F, round 2 of `reports/bc3-wI-m576.md`). Proof-only lemmas for
case F of the pass residue `fold_pass_residual_open_m398A`, stated BELOW `Reorg/FoldPassRun.lean`
(the wiring round calls them from there), shrinking the leftover `Env.RelaxDeadLeft_m576F` of
`Reorg/FoldPassRelaxDead576.lean`.

* **DR-FIELD** `fold_pass_relaxDeadDR_m581B`: at an (LS1) level (`Env.LS1RAt_m576F`), a P-RELAX of
  the nested fold `K` to a header whose instantiated field type `k` is a mutable-borrow type with a
  DEAD region, followed by DEAD-RIGHT-F (`Env.FoldDescDRCandO_m326A`, the fourth disjunct of
  `Env.PassReRun_m484A.doneP`) of `K`'s FIELD VALUE itself when it is a mutable borrow. The move
  does not look below the field value: the subject may lie at ANY depth below it (deeper folds
  included), and no index is read (a mutable borrow's forgettability is index-free).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ## DR-FIELD: P-RELAX, then Dead-Right of the field value -/

/-- **DR-FIELD** (round m581B): at an (LS1) level with its rebuild (`Env.LS1RAt_m576F`: the nested
    unanchored fold `K` at the loan spine `R` of the field `k₀` of `K₀`, judged node `N` at `R₁`),
    a header `(αs', τs')` of `K` with P-RELAX's data at `K`'s LLBCα index, valid arguments and the
    node judgement at the re-headed node (`hNJ`), such that `K`'s NEW instantiated field type `k`
    is a mutable-borrow type `&β mut (P' | C')` with `β` dead, and `K`'s field value `f` is a
    mutable borrow, forgettable (at any index) and compatible with it: ONE current-frame P-RELAX,
    after which DEAD-RIGHT-F of `f` (at the empty path of the field) is a candidate — the data of
    `Env.PassReRun_m484A.doneP`'s fourth disjunct (the wiring writes `.relax … (.doneP …)`). The
    subject may be ANYWHERE below `f`. -/
theorem fold_pass_relaxDeadDR_m581B {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b)
    {Q₀ R S₁ : PathElems} {k₀ : Nat} {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs₀ : List BC.Ty} {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool}
    {f₀ : Value} {T_d₀ : BC.TypeDecl} {τ₀ : BC.Ty} {k : Nat} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {f : Value} {R₁ R₂ : PathElems} {N : Value} {t : BC.Ty}
    {Α' : BC.LftSet} {T_d : BC.TypeDecl} {αs' : List (Option Lifetime)} {τs' : List BC.Ty}
    (hat : Env.LS1RAt_m576F D Δ Γ₀ Ω root π_b Q₀ R S₁ k₀ T₀ n₀ αs₀ θ₀ τs₀ vs₀ ηs₀ φ₀ f₀ T_d₀ τ₀ k
      T n αs θ τs vs ηs φ f R₁ R₂ N t Α')
    (hT : D.HasTypeDecl T T_d)
    (hdata : Env.RelaxHeaderData D Δ (Env.hctx Γ₀ Ω)
      (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f₀ R)
      T T_d n αs αs' τs τs' ηs)
    (hτval : ∀ v ∈ τs', v.ValidLifetimes (Env.hctx Γ₀ Ω))
    (hαval : ∀ a ∈ αs', BC.LftValid (Env.hctx Γ₀ Ω) a)
    (hNJ : ∀ N', Write N R₂ (.adt T n false (some (αs', θ)) τs' vs ηs none φ) N' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α' N'.toBC t)
    {ℓf : LoanId} {αf₀ : Lifetime} {αf : Option Lifetime} {τf_0 τf : BC.Ty} {wf : Value}
    (hfMB : f = .mutBorrow ℓf αf₀ αf τf_0 τf wf)
    {β : Option Lifetime} {P' C' : BC.Ty}
    (hF' : (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k]? = some (.mutBorrow β P' C'))
    (hβ : BC.LftDead (Env.hctx Γ₀ Ω) β)
    (hfg : ∀ Α, BC.Forgettable D Δ.toBC (Env.hctx Γ₀ Ω) Α false (.mutBorrow αf τf wf.toBC))
    (hcomp : BC.Compat D (.mutBorrow αf τf wf.toBC) (.mutBorrow β P' C')) :
    ∃ (Ω₁ : Env) (root₁ : Value), Relation.ReflTransGen (Env.PassRelaxOne_m484A D Δ Γ₀) Ω Ω₁ ∧
      π_b.pos < Ω₁.curFrame.bindings.length ∧
      Ω₁.bindings[π_b.pos]? = some (.named x, root₁) ∧ root₁.PinAlong π_b.projs ∧
      Env.FoldDescDRCandO_m326A D Δ Γ₀ Ω₁ root₁ π_b := by
  have hhf := hat.2.2.2.2.2.2.2.2.1
  obtain ⟨out, hrelax, hcur₁, hget₁, -, hpa₁, -, hrK₁, -, hΘ⟩ :=
    fold_pass_ls1Relax_m576F hinv hcur hget hrr hpa hpin hat hT hdata hτval hαval hNJ
  have hP := hat.1
  have hP' : π_b.projs = (Q₀ ++ .field k₀ :: R) ++ .field k :: ([] ++ S₁) := by simp [hP]
  obtain ⟨hk', hFk⟩ := List.getElem?_eq_some_iff.mp hF'
  subst hfMB
  set Ω₁ := Ω.update π_b.pos out with hΩ₁
  refine ⟨Ω₁, out, .single hrelax, hcur₁, hget₁, hpa₁, Q₀ ++ .field k₀ :: R, [], S₁, k, T, n, αs',
    θ, τs', vs, ηs, φ, _, [], T_d, ℓf, αf₀, αf, τf_0, τf, wf,
    Value.alphaAt (Env.hctx Γ₀ Ω₁) ∅ out (Q₀ ++ .field k₀ :: R), β, P', C', hP', hcur₁, hrK₁,
    hhf, .nil, .base rfl rfl, hT, hk', ?_, ?_, ?_, ?_, ?_⟩
  · rw [hFk]
    exact BC.SubtypeTF.DescTgt_m186B.refl
  · intro w' σ' hrep hsub
    have hto : (Value.mutBorrow ℓf αf₀ αf τf_0 τf wf).toBC = .mutBorrow αf τf wf.toBC := by
      rw [Value.toBC]
    rw [hto] at hrep
    cases hrep
    rw [hFk]
    exact hsub
  · rw [hΘ]
    exact hβ
  · rw [hΘ]
    exact hfg _
  · exact hcomp

/-- Proof-only (round m581B): **an admissible DR-FIELD header** `(αs', τs')` for the nested fold `K`
    (`T`, declaration `T_d`, LLBCα index `ΑK`) below the judged node `N` (`K` at `R₂` below `N`;
    judgement `t` at `Α'`), `K`'s field `k` holding `f`: P-RELAX's header data, the new arguments
    valid, the node judgement at the re-headed `N'`, and the DR-F data of `f` at the new field
    type: `f` a mutable borrow, the new instantiated field type `k` a mutable-borrow type with a
    DEAD region, `f` forgettable (any index) and compatible with it. -/
def Env.DrFieldAdm_m581B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (ΑK : BC.LftSet)
    (T : String) (T_d : BC.TypeDecl) (n : Nat) (αs αs' : List (Option Lifetime)) (θ : BC.Ty)
    (τs τs' : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (N : Value)
    (R₂ : PathElems) (Α' : BC.LftSet) (t : BC.Ty) (k : Nat) (f : Value) : Prop :=
  Env.RelaxHeaderData D Δ Γh ΑK T T_d n αs αs' τs τs' ηs ∧
  (∀ v ∈ τs', v.ValidLifetimes Γh) ∧ (∀ a ∈ αs', BC.LftValid Γh a) ∧
  (∀ N', Write N R₂ (.adt T n false (some (αs', θ)) τs' vs ηs none φ) N' →
    BC.SubtypeTF D Δ.toBC Γh Α' N'.toBC t) ∧
  ∃ (ℓf : LoanId) (αf₀ : Lifetime) (αf : Option Lifetime) (τf_0 τf : BC.Ty) (wf : Value)
    (β : Option Lifetime) (P' C' : BC.Ty),
    f = .mutBorrow ℓf αf₀ αf τf_0 τf wf ∧
    (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k]? = some (.mutBorrow β P' C') ∧
    BC.LftDead Γh β ∧ (∀ Α, BC.Forgettable D Δ.toBC Γh Α false (.mutBorrow αf τf wf.toBC)) ∧
    BC.Compat D (.mutBorrow αf τf wf.toBC) (.mutBorrow β P' C')

/-- **The old header of a fold judged at an (LS1) node is forgettable** (round m581B): a folded
    `K` judged by `t` (Bot / Dead-Right shape) is judged by Subtype-Bot (a fold has no Dead-Right
    judgement: `Compat` keeps the shape), whose premise is the forgettability of `K`'s header. -/
theorem Env.ls1BotKForg_m581B {Γh : BC.LftCtx} {Α : BC.LftSet} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {t : BC.Ty}
    (hj : BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).toBC t)
    (ht : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p) :
    BC.Forgettable D Δ.toBC Γh Α false (.adt T (αs.map BC.LftVar.ofOpt) τs) := by
  rw [Value.toBC_adt_folded_m460A T n αs θ τs vs ηs none φ] at hj
  rcases hj with ⟨A, rfl, hb⟩ | ⟨ρ, τ', rfl, -, -, -⟩ | ⟨hdr, -, hcomp⟩
  · cases hb with
    | bot h0 h1 hfg _ _ =>
        subst h0
        exact hfg
    | refl he => cases he
    | _ => simp only [reduceCtorEq] at *
  · exfalso
    rcases ht with ⟨A, h⟩ | ⟨β, p, c, h | h⟩
    · cases h
    · cases h
    · cases h
  · exfalso
    have hsh := hcomp.toShape
    rcases hdr with ⟨_, _, _, rfl, -⟩ | ⟨_, _, rfl, -⟩
    · simp [BC.Ty.shape] at hsh
    · simp [BC.Ty.shape] at hsh

/-- **A field declared as a type variable is forgettable once the header is** (round m581B):
    `BC.ForgetHead` of an ADT makes every instantiated field type forgettable at the header's
    index. -/
theorem Env.fieldVarForg_m581B (hD : D.WellFormed) {Γh : BC.LftCtx} {Α : BC.LftSet} {T : String}
    {T_d : BC.TypeDecl} {n k j : Nat} {a' : String} {αs : List (Option Lifetime)}
    {τs : List BC.Ty} {ηs : List Lifetime} (hT : D.HasTypeDecl T T_d)
    (hty : (T_d.ctor n).types[k]? = some (.var a'))
    (hfind : (T_d.typeVars.map BC.TyVarBinder.name).findIdx? (fun b => decide (b = a')) = some j)
    (hj : j < τs.length)
    (hKwf : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ.toBC)
    (hfg : BC.Forgettable D Δ.toBC Γh Α false (.adt T (αs.map BC.LftVar.ofOpt) τs)) :
    BC.Forgettable D Δ.toBC Γh Α false τs[j] := by
  have hh := hfg.forgetHead hD hKwf
  simp only [BC.ForgetHead] at hh
  have hαs : (αs.map BC.LftVar.ofOpt).map BC.LftVar.toFree? = αs := by
    simp [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt]
  have hmem := List.mem_of_getElem?
    (BC.TypeDecl.fieldTypesExists_var_m576F (αs := αs) (γs := ηs.map some) hty hfind hj)
  rw [← hαs] at hmem
  exact hh T_d hT n (ηs.map some) _ hmem

/-- **DR-FIELD's header in the TYPE-VARIABLE class** (round m581B): the judged node is the nested
    fold `K` itself (`R₂ = []`, judged by `t`), `K`'s field `k` is declared `var a'` for the
    COVARIANT `j`-th type parameter whose argument is a mutable-borrow type `&β mut (P | C)` (any
    `β`), and `K`'s field value `f` is a mutable borrow typed against it at `K`'s index. Then
    `τs.set j (&∅ mut (P | C))` is an admissible DR-FIELD header as soon as the re-headed fold is
    BC-forgettable at `Α'` outside a box (`hfg`). No condition on where the subject lies below `f`
    and none on the index (`f`'s forgettability comes from the OLD header's, the premise of
    `K`'s Subtype-Bot judgement, through Forgettable-Subtype). -/
theorem Env.drFieldAdmTV_m581B (hD : D.WellFormed) {Γh : BC.LftCtx} {ΑK Α' : BC.LftSet}
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {t : BC.Ty}
    {k j : Nat} {a' : String} {β : Option Lifetime} {P C : BC.Ty} {f : Value}
    {ℓf : LoanId} {αf₀ : Lifetime} {αf : Option Lifetime} {τf_0 τf : BC.Ty} {wf : Value}
    (hT : D.HasTypeDecl T T_d)
    (hj' : BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α'
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).toBC t)
    (ht : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p)
    (hty : (T_d.ctor n).types[k]? = some (.var a'))
    (hfind : (T_d.typeVars.map BC.TyVarBinder.name).findIdx? (fun b => decide (b = a')) = some j)
    (hvar : T_d.tyVarVariance j = .covariant) (hj : j < τs.length)
    (hτj : τs[j] = .mutBorrow β P C)
    (hKwf : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ.toBC)
    (hτwf : ∀ v ∈ τs, v.WellFormed D Δ.toBC) (hτv : ∀ v ∈ τs, v.ValidLifetimes Γh)
    (hαv : ∀ x ∈ αs, BC.LftValid Γh x)
    (hfMB : f = .mutBorrow ℓf αf₀ αf τf_0 τf wf)
    (hfwf : (BC.Ty.mutBorrow αf τf wf.toBC).WellFormed D Δ.toBC)
    (hfty : ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
      BC.Subtype D Δ.toBC Γh ΑK f.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k])
    (hfg : BC.Forgettable D Δ.toBC Γh Α' false
      (.adt T (αs.map BC.LftVar.ofOpt) (τs.set j (.mutBorrow (none : Option Lifetime) P C)))) :
    Env.DrFieldAdm_m581B D Δ Γh ΑK T T_d n αs αs θ τs
      (τs.set j (.mutBorrow (none : Option Lifetime) P C)) vs ηs φ
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ) [] Α' t k f := by
  set τ' : BC.Ty := .mutBorrow (none : Option Lifetime) P C with hτ'
  have hτjm : τs[j] ∈ τs := List.getElem_mem hj
  have hwfj := hτwf _ hτjm
  rw [hτj] at hwfj
  obtain ⟨hcPC, hPwf, hCwf, -⟩ := BC.Ty.WellFormed.mutBorrow_iff.mp hwfj
  have hτ'wf : τ'.WellFormed D Δ.toBC :=
    BC.Ty.WellFormed.mutBorrow_iff.mpr ⟨hcPC, hPwf, hCwf, by simp [BC.LftVar.ClosedIn]⟩
  have hτ'v : τ'.ValidLifetimes Γh := by
    have hvj := hτv _ hτjm
    rw [hτj] at hvj
    refine BC.Ty.allValidLifetimes_iff_lifetimes.mpr fun x hx => ?_
    refine BC.Ty.allValidLifetimes_iff_lifetimes.mp hvj x ?_
    simp only [hτ', BC.Ty.lifetimes, Finset.mem_union] at hx ⊢
    rcases hx with (hx | hx) | hx
    · simp [BC.LftVar.freeLifetimes, BC.LftVar.toFree?] at hx
    · exact .inl (.inr hx)
    · exact .inr hx
  have hlenτ : τs.length = (τs.set j τ').length := (List.length_set ..).symm
  have hdata : Env.RelaxHeaderData D Δ Γh ΑK T T_d n αs αs τs (τs.set j τ') ηs := by
    refine .inl ⟨rfl, hlenτ, fun i hi => BC.LftComp.refl_self, fun i hi => ?_, fun i hi => ?_,
      fun v hv => ?_⟩
    · rw [List.getElem_set]
      split
      · rename_i hij
        subst hij
        rw [hvar, hτj]
        exact .covariant (.mutBorrow rfl rfl (.deadLe (.emptyDead rfl)) .refl .refl)
      · exact BC.SubtypeMV.refl_self
    · rw [List.getElem_set]
      split
      · rename_i hij
        subst hij
        rw [hτj]
        exact .mutBorrow rfl rfl .refl .refl
      · exact .refl
    · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
      · exact hτwf v hv
      · exact hτ'wf
  /- the old field type `τs[j]` is forgettable (the old header's forgettability), hence `f` -/
  have hfgj : BC.Forgettable D Δ.toBC Γh Α' false τs[j] :=
    Env.fieldVarForg_m581B (ηs := ηs) hD hT hty hfind hj hKwf (Env.ls1BotKForg_m581B hj' ht)
  rw [hτj] at hfgj
  have hft := BC.TypeDecl.fieldTypesExists_var_m576F (αs := αs) (γs := ηs.map some) hty hfind hj
  obtain ⟨hk, hft'⟩ := List.getElem_of_getElem? hft
  have hfty' := hfty hk
  rw [hft', hτj] at hfty'
  have hto : f.toBC = .mutBorrow αf τf wf.toBC := by rw [hfMB, Value.toBC]
  rw [hto] at hfty'
  have hfgK : BC.Forgettable D Δ.toBC Γh ΑK false (.mutBorrow β P C) :=
    BC.Forgettable.mutBorrow_anyIndex_m361I hD hwfj hfgj ΑK false
  have hffK : BC.Forgettable D Δ.toBC Γh ΑK false (.mutBorrow αf τf wf.toBC) := .subtype hfty' hfgK
  have hcomp₁ : BC.Compat D (.mutBorrow αf τf wf.toBC) (.mutBorrow β P C) :=
    BC.Subtype.toCompat_target hD hfty' hwfj
  have hcomp₂ : BC.Compat D (.mutBorrow β P C) τ' := .mutBorrow rfl rfl .refl .refl
  refine ⟨hdata, fun v hv => ?_, hαv, Env.relaxDeadBotK_m576F hj' hdata ht hfg,
    ℓf, αf₀, αf, τf_0, τf, wf, none, P, C, hfMB, ?_, .emptyDead rfl,
    fun Α => BC.Forgettable.mutBorrow_anyIndex_m361I hD hfwf hffK Α false, .trans hcomp₁ hcomp₂⟩
  · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
    · exact hτv v hv
    · exact hτ'v
  · have h := BC.TypeDecl.fieldTypesExists_var_m576F (αs := αs) (γs := ηs.map some) hty hfind
      (hlenτ ▸ hj)
    rw [List.getElem_set_self] at h
    exact h

/-- **DR-FIELD's header at the judged nested fold, any header class** (round m581B; the general
    form of `Env.drFieldAdmTV_m581B`): the judged node is `K` itself (`R₂ = []`), `K`'s OLD
    instantiated field type `k` is `&β mut (P | C)` and the NEW one (header `(αs', τs')`, with
    P-RELAX's data and valid) is `&β' mut (P | C)` with `β'` dead, `K`'s field value `f` is a
    mutable borrow typed against the old one at `K`'s index: DR-FIELD is admissible as soon as the
    new header is BC-forgettable at `Α'`. (`f`'s forgettability: the old header's, `BC.ForgetHead`
    at the old field type, Forgettable-Subtype.) -/
theorem Env.drFieldAdmK_m581B (hD : D.WellFormed) {Γh : BC.LftCtx} {ΑK Α' : BC.LftSet}
    {T : String} {T_d : BC.TypeDecl} {n : Nat} {αs αs' : List (Option Lifetime)} {θ : BC.Ty}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {t : BC.Ty}
    {k : Nat} {β β' : Option Lifetime} {P C : BC.Ty} {f : Value}
    {ℓf : LoanId} {αf₀ : Lifetime} {αf : Option Lifetime} {τf_0 τf : BC.Ty} {wf : Value}
    (hT : D.HasTypeDecl T T_d)
    (hj' : BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α'
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).toBC t)
    (ht : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p)
    (hKwf : (BC.Ty.adt T (αs.map BC.LftVar.ofOpt) τs).WellFormed D Δ.toBC)
    (hdata : Env.RelaxHeaderData D Δ Γh ΑK T T_d n αs αs' τs τs' ηs)
    (hτ'v : ∀ v ∈ τs', v.ValidLifetimes Γh) (hα'v : ∀ a ∈ αs', BC.LftValid Γh a)
    (hFk : (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some (.mutBorrow β P C))
    (hFwf : (BC.Ty.mutBorrow β P C).WellFormed D Δ.toBC)
    (hF'k : (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k]? = some (.mutBorrow β' P C))
    (hβ' : BC.LftDead Γh β')
    (hfMB : f = .mutBorrow ℓf αf₀ αf τf_0 τf wf)
    (hfwf : (BC.Ty.mutBorrow αf τf wf.toBC).WellFormed D Δ.toBC)
    (hfty : BC.Subtype D Δ.toBC Γh ΑK f.toBC (.mutBorrow β P C))
    (hfg : BC.Forgettable D Δ.toBC Γh Α' false (.adt T (αs'.map BC.LftVar.ofOpt) τs')) :
    Env.DrFieldAdm_m581B D Δ Γh ΑK T T_d n αs αs' θ τs τs' vs ηs φ
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ) [] Α' t k f := by
  have hh := (Env.ls1BotKForg_m581B hj' ht).forgetHead hD hKwf
  simp only [BC.ForgetHead] at hh
  have hαs : (αs.map BC.LftVar.ofOpt).map BC.LftVar.toFree? = αs := by
    simp [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt]
  have hmem := List.mem_of_getElem? hFk
  rw [← hαs] at hmem
  have hfgF : BC.Forgettable D Δ.toBC Γh Α' false (.mutBorrow β P C) :=
    hh T_d hT n (ηs.map some) _ hmem
  have hto : f.toBC = .mutBorrow αf τf wf.toBC := by rw [hfMB, Value.toBC]
  rw [hto] at hfty
  have hffK : BC.Forgettable D Δ.toBC Γh ΑK false (.mutBorrow αf τf wf.toBC) :=
    .subtype hfty (BC.Forgettable.mutBorrow_anyIndex_m361I hD hFwf hfgF ΑK false)
  have hcomp₁ : BC.Compat D (.mutBorrow αf τf wf.toBC) (.mutBorrow β P C) :=
    BC.Subtype.toCompat_target hD hfty hFwf
  have hcomp₂ : BC.Compat D (.mutBorrow β P C) (.mutBorrow β' P C) := .mutBorrow rfl rfl .refl .refl
  exact ⟨hdata, hτ'v, hα'v, Env.relaxDeadBotK_m576F hj' hdata ht hfg,
    ℓf, αf₀, αf, τf_0, τf, wf, β', P, C, hfMB, hF'k, hβ',
    fun Α => BC.Forgettable.mutBorrow_anyIndex_m361I hD hfwf hffK Α false, .trans hcomp₁ hcomp₂⟩

/-! ## The (LS1) producer with DR-FIELD -/

/-- Proof-only (round m581B): **the (LS1) leftover after RELAX-DEAD's NORM and DR-FIELD** — an
    (LS1) level with its rebuild where neither RELAX-DEAD followed by NORM
    (`Env.RelaxDeadAdm_m576F`, needs the subject at a loan spine of the nested fold's field) nor
    DR-FIELD (`Env.DrFieldAdm_m581B`) has an admissible header (`Env.RelaxDeadLeft_m576F` with the
    DR-FIELD clause added). -/
def Env.RelaxDeadLeftB_m581B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (π : Path) (nM : Value) : Prop :=
  ∃ (Q₀ R S₁ : PathElems) (k₀ : Nat) (T₀ : String) (n₀ : Nat) (αs₀ : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs₀ : List BC.Ty) (vs₀ : List Value) (ηs₀ : List Lifetime) (φ₀ : Bool)
    (f₀ : Value) (T_d₀ : BC.TypeDecl) (τ₀ : BC.Ty) (k : Nat) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (f : Value) (R₁ R₂ : PathElems) (N : Value) (t : BC.Ty)
    (Α' : BC.LftSet),
    Env.LS1RAt_m576F D Δ Γ Ω root π Q₀ R S₁ k₀ T₀ n₀ αs₀ θ₀ τs₀ vs₀ ηs₀ φ₀ f₀ T_d₀ τ₀ k T n αs θ
      τs vs ηs φ f R₁ R₂ N t Α' ∧
    (¬ f.LoanSpineAlong false S₁ ∨
      ∀ (T_d : BC.TypeDecl) (αs' : List (Option Lifetime)) (τs' : List BC.Ty),
        D.HasTypeDecl T T_d →
        ¬ Env.RelaxDeadAdm_m576F D Δ (Env.hctx Γ Ω)
          (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f₀ R) T T_d n αs
          αs' θ τs τs' vs ηs φ N R₂ Α' t k f S₁ nM) ∧
    ∀ (T_d : BC.TypeDecl) (αs' : List (Option Lifetime)) (τs' : List BC.Ty),
      D.HasTypeDecl T T_d →
      ¬ Env.DrFieldAdm_m581B D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f₀ R) T T_d n αs
        αs' θ τs τs' vs ηs φ N R₂ Α' t k f

/-- **The (LS1) producer with DR-FIELD** (round m581B; `fold_pass_ls1_m576F` with a third
    outcome): at an (LS1) level with its rebuild of the current-frame subject, RELAX-DEAD followed
    by NORM (m577B), or RELAX-DEAD followed by DEAD-RIGHT-F of the nested fold's field value
    (`fold_pass_relaxDeadDR_m581B`), or the narrower leftover `Env.RelaxDeadLeftB_m581B`. -/
theorem fold_pass_ls1B_m581B {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b) (h : Env.ChainLeftLRS1R_m576F D Δ Γ₀ Ω root π_b) :
    (∃ (Ω₁ : Env) (root₁ : Value), Relation.ReflTransGen (Env.PassRelaxOne_m484A D Δ Γ₀) Ω Ω₁ ∧
      π_b.pos < Ω₁.curFrame.bindings.length ∧
      Ω₁.bindings[π_b.pos]? = some (.named x, root₁) ∧
      Read root₁ π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ root₁.PinAlong π_b.projs ∧
      Ω₁.PinnablePath α₀ π_b ∧ ¬ Ω₁.VisiblePath π_b ∧
      root₁.NormReadyGuarded_m171C D Δ Γ₀ Ω₁ π_b.pos
        (fun a => Ω₁.curFrame.bindings.length ≤ π_b.pos → a ∈ Γ₀.frozen ∨ a ∈ Ω₁.hidden)
        π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) ∨
    (∃ (Ω₁ : Env) (root₁ : Value), Relation.ReflTransGen (Env.PassRelaxOne_m484A D Δ Γ₀) Ω Ω₁ ∧
      π_b.pos < Ω₁.curFrame.bindings.length ∧
      Ω₁.bindings[π_b.pos]? = some (.named x, root₁) ∧ root₁.PinAlong π_b.projs ∧
      Env.FoldDescDRCandO_m326A D Δ Γ₀ Ω₁ root₁ π_b) ∨
    Env.RelaxDeadLeftB_m581B D Δ Γ₀ Ω root π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
  rcases fold_pass_ls1_m576F hinv hcur hget hrr hpa hpin h with hrun | hleft
  · exact .inl hrun
  obtain ⟨Q₀, R, S₁, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, f₀, T_d₀, τ₀, k, T, n, αs, θ, τs,
    vs, ηs, φ, f, R₁, R₂, N, t, Α', hat, hnorm⟩ := hleft
  by_cases hdr : ∃ (T_d : BC.TypeDecl) (αs' : List (Option Lifetime)) (τs' : List BC.Ty),
      D.HasTypeDecl T T_d ∧ Env.DrFieldAdm_m581B D Δ (Env.hctx Γ₀ Ω)
        (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f₀ R) T T_d n αs
        αs' θ τs τs' vs ηs φ N R₂ Α' t k f
  · obtain ⟨T_d, αs', τs', hT, hdata, hτval, hαval, hNJ, ℓf, αf₀, αf, τf_0, τf, wf, β, P', C',
      hfMB, hF', hβ, hfg, hcomp⟩ := hdr
    exact .inr (.inl (fold_pass_relaxDeadDR_m581B hinv hcur hget hrr hpa hpin hat hT hdata hτval
      hαval hNJ hfMB hF' hβ hfg hcomp))
  · exact .inr (.inr ⟨Q₀, R, S₁, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, f₀, T_d₀, τ₀, k, T, n, αs,
      θ, τs, vs, ηs, φ, f, R₁, R₂, N, t, Α', hat, hnorm,
      fun T_d αs' τs' hT hA => hdr ⟨T_d, αs', τs', hT, hA⟩⟩)

/-! ## Deeper chains: one level below the re-headable fold, no index read -/

/-- Proof-only (round m581B): **a nested HIDING fold reached by an ADT image** — the fold `K` read
    at the pin path `Q₀` (field `k` holding `f`, field type `τK`), the nested unanchored fold `K₂`
    at the loan spine `R` of `f` with a constructor that HAS existentials, `K₂`'s field `k₂` holding
    the rest `S` of the subject's path as a chain, and `K`'s field typing reaching `K₂` at an ADT
    image `T₂⟨αs'', τs''⟩` (trans-free, at `Α''`) with its rebuild. This is where the pass's chain
    walk would P-RELAX `K₂` to the image and continue below it (its leaf reads `K₂`'s index: the
    index gap of `reports/bc3-wI-m576.md` cp. 2). -/
def Env.DeepImgAt_m581B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (π : Path) : Prop :=
  ∃ (Q₀ R S : PathElems) (k : Nat) (T : String) (n : Nat) (αs : List (Option Lifetime))
    (θ : BC.Ty) (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (f : Value)
    (T_d : BC.TypeDecl) (τK : BC.Ty) (k₂ : Nat) (T₂ : String) (n₂ : Nat)
    (αs₂ : List (Option Lifetime)) (θ₂ : BC.Ty) (τs₂ : List BC.Ty) (vs₂ : List Value)
    (ηs₂ : List Lifetime) (φ₂ : Bool) (f₂ : Value) (T_d₂ : BC.TypeDecl)
    (αs'' : List (Option Lifetime)) (τs'' : List BC.Ty) (Α'' : BC.LftSet),
    π.projs = Q₀ ++ .field k :: (R ++ .field k₂ :: S) ∧
    Read root Q₀ (.adt T n false (some (αs, θ)) τs vs ηs none φ) ∧ root.PinAlong Q₀ ∧
    vs[k]? = some f ∧ D.HasTypeDecl T T_d ∧
    (T_d.fieldTypesExists n αs τs (ηs.map some))[k]? = some τK ∧
    f.LoanSpineAlong false R ∧ Read f R (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ vs₂ ηs₂ none φ₂) ∧
    vs₂[k₂]? = some f₂ ∧ Env.ExitChainLR_m527B f₂ S ∧ D.HasTypeDecl T₂ T_d₂ ∧
    T_d₂.ctorExists n₂ ≠ [] ∧
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'' (.adt T₂ (αs₂.map BC.LftVar.ofOpt) τs₂)
      (.adt T₂ (αs''.map BC.LftVar.ofOpt) τs'') ∧
    ∀ N' f'', Write f R N' f'' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α'' N'.toBC (.adt T₂ (αs''.map BC.LftVar.ofOpt) τs'') →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f''.toBC τK

/-- **One level deeper, without reading an index** (round m581B, deeper chains of
    `Env.RelaxDeadLeft_m576F`): at an (LS1) level whose subject lies below a FURTHER fold `K₂` in
    the nested fold `K`'s field (`K₂` at the loan spine `R'` of `K`'s field value `f`), RES-DESC of
    `K`'s OWN field typing (`Value.resDescS_of_wf_m527B`, at `K`'s LLBCα index, whatever it is) along
    `R'` gives — at the SAME state — a progress candidate (WRAP-V / the X6 `⊥`-wrap at a node
    judgement, `Env.nodeJCandW_m518B`; WRAP-V-RES or SLR-W at a crossed live reservation), a NUNFOLD
    candidate (`K₂` existential-free), a DEEPER (LS1) level with its rebuild (`Env.LS1RAt_m576F` with
    `K₀ := K`, `K := K₂`), or `K₂` hiding and reached at an ADT image (`Env.DeepImgAt_m581B`). This
    is the pass's chain-walk step (`fold_pass_chainAtLR_m527B`) with the P-RELAX of `K₂` replaced by
    the leftover: nothing in it reads `K`'s index. -/
theorem fold_pass_ls1Deep_m581B {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root)) (hpa : root.PinAlong π_b.projs)
    {Q₀ R S₁ : PathElems} {k₀ : Nat} {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs₀ : List BC.Ty} {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool}
    {f₀ : Value} {T_d₀ : BC.TypeDecl} {τ₀ : BC.Ty} {k : Nat} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {f : Value} {R₁ R₂ : PathElems} {N : Value} {t : BC.Ty}
    {Α' : BC.LftSet}
    (hat : Env.LS1RAt_m576F D Δ Γ₀ Ω root π_b Q₀ R S₁ k₀ T₀ n₀ αs₀ θ₀ τs₀ vs₀ ηs₀ φ₀ f₀ T_d₀ τ₀ k
      T n αs θ τs vs ηs φ f R₁ R₂ N t Α')
    {R' S₂ : PathElems} {k₂ : Nat} {T₂ : String} {n₂ : Nat} {αs₂ : List (Option Lifetime)}
    {θ₂ : BC.Ty} {τs₂ : List BC.Ty} {vs₂ : List Value} {ηs₂ : List Lifetime} {φ₂ : Bool}
    {f₂ : Value} (hS₁ : S₁ = R' ++ .field k₂ :: S₂) (hR' : f.LoanSpineAlong false R')
    (hK₂ : Read f R' (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ vs₂ ηs₂ none φ₂))
    (hf₂ : vs₂[k₂]? = some f₂) (hnext : Env.ExitChainLR_m527B f₂ S₂) :
    Env.FoldCurBotWrap_m326A D Δ Γ₀ Ω root π_b ∨
      Env.FoldWrapVAnyCand_m433A D Δ Γ₀ Ω root π_b.projs ∨
      Env.PassSlrWCand_m570B D Δ Γ₀ Ω ∨ Env.UnfoldCand_m533B D Ω ∨
      (∃ (T_d : BC.TypeDecl) (τK : BC.Ty) (R₁' R₂' : PathElems) (N₂ : Value) (t₂ : BC.Ty)
        (Α₂ : BC.LftSet),
        Env.LS1RAt_m576F D Δ Γ₀ Ω root π_b (Q₀ ++ .field k₀ :: R) R' S₂ k T n αs θ τs vs ηs φ f
          T_d τK k₂ T₂ n₂ αs₂ θ₂ τs₂ vs₂ ηs₂ φ₂ f₂ R₁' R₂' N₂ t₂ Α₂) ∨
      Env.DeepImgAt_m581B D Δ Γ₀ Ω root π_b := by
  obtain ⟨hP, hK₀, -, hf₀, -, -, hR, hK, hf, -⟩ := hat
  obtain ⟨hk₀, rfl⟩ := List.getElem?_eq_some_iff.mp hf₀
  obtain ⟨hkv, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hhw : Env.HiddenWf Γ₀ Ω := hcons ▸ hinv.hiddenWf
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  set Q : PathElems := Q₀ ++ .field k₀ :: R with hQdef
  have hPQ : π_b.projs = Q ++ .field k :: (R' ++ .field k₂ :: S₂) := by
    rw [hP, hS₁]
    simp [hQdef]
  have hrK : Read root Q (.adt T n false (some (αs, θ)) τs vs ηs none φ) :=
    hK₀.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl hK)
  have hpaQ : root.PinAlong Q := Value.PinAlong.prefix_of_append Q (hPQ ▸ hpa)
  have hspQ : root.FoldedSpineAlong Q := Value.PinAlong.foldedSpine Q hpaQ
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem) hspQ
  set Γh := Env.hctx Γ₀ Ω with hΓh
  set ΑK := Value.alphaAt Γh ∅ root Q with hΑK
  have hKto := Value.toBC_adt_folded_m460A T₂ n₂ αs₂ θ₂ τs₂ vs₂ ηs₂ none φ₂
  /- `K₂`'s well-formedness, and the NUNFOLD candidate at an existential-free `K₂` -/
  have hrK₂ : Read root (Q ++ .field k :: R') (.adt T₂ n₂ false (some (αs₂, θ₂)) τs₂ vs₂ ηs₂ none φ₂) :=
    hrK.append (.fieldAdt rfl (List.getElem?_eq_getElem hkv) rfl hK₂)
  have hpaK₂ : root.PinAlong (Q ++ .field k :: R') :=
    Value.PinAlong.prefix_of_append (Q ++ .field k :: R') (S := .field k₂ :: S₂)
      (by simpa [hPQ] using hpa)
  have hwfK₂ := Value.WellFormed.read_at_spine hrK₂ (hwf.bindingsWf _ hmem)
    (Value.PinAlong.foldedSpine _ hpaK₂)
  obtain ⟨T_d₂, hT₂, -, -, -, hn₂, -, hηs₂, -⟩ := id hwfK₂
  have hUF : T_d₂.ctorExists n₂ = [] → Env.UnfoldCand_m533B D Ω := by
    intro hex
    obtain ⟨hlen₂, -⟩ := hηs₂ rfl
    rw [hex] at hlen₂
    obtain rfl : ηs₂ = [] := List.eq_nil_of_length_eq_zero hlen₂
    exact ⟨π_b.pos, x, root, Q, R', k, T, n, αs, θ, τs, vs, ηs, φ, hkv, T₂, n₂, αs₂, θ₂, τs₂, vs₂,
      φ₂, T_d₂, hcur, hget, hspQ, hrK, hR', hK₂, hT₂, hex⟩
  /- a node judgement at a prefix of `R'`: WRAP-V, the X6 `⊥`-wrap, or a deeper (LS1) level -/
  have hnodeOut : ∀ (T_d : BC.TypeDecl) (hT : D.HasTypeDecl T T_d)
      (hk : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length)
      (R₁' R₂' : PathElems) (N₂ : Value) (t₂ : BC.Ty) (Α₂ : BC.LftSet),
      R' = R₁' ++ R₂' → Read vs[k] R₁' N₂ →
      ((∃ A, t₂ = .bot A) ∨ (∃ (ρ : Option Lifetime) (τ' : BC.Ty),
          t₂ = .mutLoan (BC.LftVar.ofOpt ρ) τ') ∨
        BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] t₂) →
      BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α₂ N₂.toBC t₂ →
      (∀ N' f'', Write vs[k] R₁' N' f'' → BC.SubtypeTF D Δ.toBC Γh Α₂ N'.toBC t₂ →
        BC.SubtypeTF D Δ.toBC Γh ΑK f''.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) →
      Env.FoldCurBotWrap_m326A D Δ Γ₀ Ω root π_b ∨
        Env.FoldWrapVAnyCand_m433A D Δ Γ₀ Ω root π_b.projs ∨
        Env.PassSlrWCand_m570B D Δ Γ₀ Ω ∨ Env.UnfoldCand_m533B D Ω ∨
        (∃ (T_d : BC.TypeDecl) (τK : BC.Ty) (R₁' R₂' : PathElems) (N₂ : Value) (t₂ : BC.Ty)
          (Α₂ : BC.LftSet),
          Env.LS1RAt_m576F D Δ Γ₀ Ω root π_b Q R' S₂ k T n αs θ τs vs ηs φ vs[k]
            T_d τK k₂ T₂ n₂ αs₂ θ₂ τs₂ vs₂ ηs₂ φ₂ f₂ R₁' R₂' N₂ t₂ Α₂) ∨
        Env.DeepImgAt_m581B D Δ Γ₀ Ω root π_b := by
    intro T_d hT hk R₁' R₂' N₂ t₂ Α₂ hRe hrN hDesc hj hrb
    have hls₁ : vs[k].LoanSpineAlong false R₁' := by
      have h := hR'
      rw [hRe] at h
      exact Value.LoanSpineAlong.prefix_m518B h
    rcases Env.nodeJCandW_m518B (R₂ := R₂' ++ .field k₂ :: S₂) hwf hhw hget hspQ hrK
        (List.getElem?_eq_getElem hkv) hls₁ hrN hT hk hDesc hj hrb with
      hfwv | ⟨Rm, R₃, c₀, τ_b, f'', hR₂, hcand⟩ | ⟨hsh, hno⟩
    · refine .inr (.inl ?_)
      rw [hPQ, hRe]
      simpa only [List.append_assoc] using hfwv
    · refine .inl (Env.FoldWrapCandR_m230I.curBotWrap_m518B (S := R₃) hcur ?_ hrK
        (List.getElem?_eq_getElem hkv) hcand)
      simp only [hPQ, hRe, List.append_assoc, hR₂]
    · exact .inr (.inr (.inr (.inr (.inl ⟨T_d, _, R₁', R₂', N₂, t₂, Α₂, hPQ, hrK, hpaQ,
        List.getElem?_eq_getElem hkv, hT, List.getElem?_eq_getElem hk, hR', hK₂, hf₂, hnext, hRe,
        hrN, hj, hsh, hno, hrb⟩))))
  obtain ⟨T_d, hT, hk, hres⟩ := Value.resDescS_of_wf_m527B hD hwfK hkv hR' hK₂
  rcases hres with ⟨N₂, t₂, Β, hrN, hs, hDt, hTl, hB, -, hr⟩ |
    ⟨R₁', R₂', N₂, t₂, Β, hRe, hrN, hj, hDt, hTl, hB, hr⟩ |
    ⟨P₁, P₂, ℓ', a₀', a', σ_p, w', vis, b₀, b, σ_f, σs, t₂, Β, hRe, hrRL, hx2, hDt, hTl, hB, hr⟩
  rotate_left
  · -- a node judgement strictly above (or at) `K₂` on `R'`
    exact hnodeOut T_d hT hk R₁' R₂' N₂ t₂ Β hRe hrN (.inr (.inr hDt)) hj hr
  · -- X2 at a reservation crossed by `R'`
    have hls₁ : vs[k].LoanSpineAlong false P₁ := by
      have h := hR'
      rw [hRe] at h
      exact Value.LoanSpineAlong.prefix_m518B h
    obtain ⟨b', rfl, hb'⟩ := Env.resLive_m518B hwf hget hspQ hrK
      (List.getElem?_eq_getElem hkv) hls₁ hrRL
    by_cases hff : BC.Forgettable D Δ.toBC Γh ∅ true (latestFuture σ_f σs)
    · refine .inr (.inl ?_)
      have h := Env.resX2WrapV_m518B (R₂ := P₂ ++ .field k₂ :: S₂) hwf hhw hget hspQ hrK
        (List.getElem?_eq_getElem hkv) hls₁ hrRL hT hk hx2 hr hx2.recheck BC.LftLe.refl hb' hff
      rw [hPQ, hRe]
      simpa only [List.append_assoc, List.cons_append] using h
    · exact .inr (.inr (.inl ⟨π_b.pos, x, root, Q, P₁, T, n, αs, θ, τs, vs, ηs, φ, k,
        T_d, ℓ', a₀', a', σ_p, w', vis, b₀, some b', σ_f, σs, t₂, Β, hcur, hget, hspQ, hrK, hkv,
        hls₁, hrRL, hT, hk, hx2, hr⟩))
  -- the descent reaches `K₂`
  cases Read.det hrN hK₂
  rw [hKto] at hs
  rcases BC.SubtypeTF.reachedAdtTr_m460A (σ := .adt T₂ (αs₂.map BC.LftVar.ofOpt) τs₂) (P := [])
      (τ := t₂) (Α := Β) _ (Nat.lt_succ_self t₂.size) hs .refl .nil .refl
      (fun w₁ σ₁ hr₁ hw₁ => by cases hr₁; exact hw₁) with
    ⟨t', Α'', hjK, hrbK⟩ | ⟨t', Α'', himg, hsub, -, -, -, hrb'⟩
  · -- a node judgement at `K₂` itself
    have hDK : (∃ A, t' = .bot A) ∨ (∃ (ρ : Option Lifetime) (τ' : BC.Ty),
        t' = .mutLoan (BC.LftVar.ofOpt ρ) τ') ∨
        BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] t' := by
      rcases hjK with ⟨A', rfl, -⟩ | ⟨ρ, τ', rfl, -⟩ | ⟨hdead, -, hcomp⟩
      · exact .inl ⟨A', rfl⟩
      · exact .inr (.inl ⟨ρ, τ', rfl⟩)
      · exfalso
        have hsh := hcomp.toShape
        rcases hdead with ⟨_, _, _, rfl, -⟩ | ⟨_, _, rfl, -⟩
        · simp [BC.Ty.shape] at hsh
        · simp [BC.Ty.shape] at hsh
    rw [← hKto] at hjK
    exact hnodeOut T_d hT hk R' [] _ t' Α'' (List.append_nil R').symm hK₂ hDK hjK
      (fun N' f'' hw hN' => hr N' f'' hw (hrbK _ _ .nil hN'))
  -- an image: NUNFOLD at an existential-free `K₂`, else the ADT image of a hiding `K₂`
  by_cases hex : T_d₂.ctorExists n₂ = []
  · exact .inr (.inr (.inr (.inl (hUF hex))))
  have hns := BC.TypeDecl.notStruct_of_hiding_m576F
    (n := n₂) (T_d := T_d₂) hn₂ hex
  rcases himg with ⟨αs', τs', rfl⟩ | ⟨τs', υs, rfl⟩ | ⟨τs', V', rfl⟩
  · exact .inr (.inr (.inr (.inr (.inr ⟨Q, R', S₂, k, T, n, αs, θ, τs, vs, ηs, φ, vs[k], T_d, _,
      k₂, T₂, n₂, αs₂, θ₂, τs₂, vs₂, ηs₂, φ₂, f₂, T_d₂, αs', τs', Α'', hPQ, hrK, hpaQ,
      List.getElem?_eq_getElem hkv, hT, List.getElem?_eq_getElem hk, hR', hK₂, hf₂, hnext, hT₂, hex,
      hsub, fun N' f'' hw hN' => hr N' f'' hw (hrb' _ _ .nil hN')⟩))))
  · exact (Env.consImgHiding_m576F hT₂ hns hsub).elim
  · exact (hns (BC.SubtypeTF.adt_variants_struct_m639 hT₂ hsub)).elim

/-! ## The (LS1) chain producer: level by level -/

/-- Proof-only (round m581B): **what is left of an (LS1) leftover after RELAX-DEAD (NORM),
    DR-FIELD and the descent level by level** — either a level whose subject lies at a loan spine of
    the nested fold's field where neither RELAX-DEAD followed by NORM nor DR-FIELD has an admissible
    header, or a nested HIDING fold reached by an ADT image (`Env.DeepImgAt_m581B`, the index gap). -/
def Env.RelaxDeadLeftC_m581B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (π : Path) (nM : Value) : Prop :=
  (∃ (Q₀ R S₁ : PathElems) (k₀ : Nat) (T₀ : String) (n₀ : Nat) (αs₀ : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs₀ : List BC.Ty) (vs₀ : List Value) (ηs₀ : List Lifetime) (φ₀ : Bool)
    (f₀ : Value) (T_d₀ : BC.TypeDecl) (τ₀ : BC.Ty) (k : Nat) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (f : Value) (R₁ R₂ : PathElems) (N : Value) (t : BC.Ty)
    (Α' : BC.LftSet),
    Env.LS1RAt_m576F D Δ Γ Ω root π Q₀ R S₁ k₀ T₀ n₀ αs₀ θ₀ τs₀ vs₀ ηs₀ φ₀ f₀ T_d₀ τ₀ k T n αs θ
      τs vs ηs φ f R₁ R₂ N t Α' ∧ f.LoanSpineAlong false S₁ ∧
    (∀ (T_d : BC.TypeDecl) (αs' : List (Option Lifetime)) (τs' : List BC.Ty),
      D.HasTypeDecl T T_d →
      ¬ Env.RelaxDeadAdm_m576F D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f₀ R) T T_d n αs
        αs' θ τs τs' vs ηs φ N R₂ Α' t k f S₁ nM) ∧
    ∀ (T_d : BC.TypeDecl) (αs' : List (Option Lifetime)) (τs' : List BC.Ty),
      D.HasTypeDecl T T_d →
      ¬ Env.DrFieldAdm_m581B D Δ (Env.hctx Γ Ω)
        (Value.alphaAt (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f₀ R) T T_d n αs
        αs' θ τs τs' vs ηs φ N R₂ Α' t k f) ∨
  Env.DeepImgAt_m581B D Δ Γ Ω root π

/-- **The (LS1) chain producer at a level** (round m581B; strong induction on the rest `S₁` of the
    subject's path below the nested fold): at an (LS1) level with its rebuild, DR-FIELD
    (`fold_pass_relaxDeadDR_m581B`) when a header is admissible; else, the subject at a loan spine
    of the nested fold's field, RELAX-DEAD followed by NORM (`fold_pass_relaxDead_m576F`) when a
    header is admissible; else, the subject below a further fold, one level deeper
    (`fold_pass_ls1Deep_m581B`, no index read): a candidate at the same state, a NUNFOLD candidate,
    `Env.DeepImgAt_m581B`, or a deeper (LS1) level, where the induction applies. -/
theorem fold_pass_ls1ChainAt_m581B {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b) :
    ∀ (m : Nat) {Q₀ R S₁ : PathElems} {k₀ : Nat} {T₀ : String} {n₀ : Nat}
      {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty} {vs₀ : List Value}
      {ηs₀ : List Lifetime} {φ₀ : Bool} {f₀ : Value} {T_d₀ : BC.TypeDecl} {τ₀ : BC.Ty} {k : Nat}
      {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty}
      {vs : List Value} {ηs : List Lifetime} {φ : Bool} {f : Value} {R₁ R₂ : PathElems}
      {N : Value} {t : BC.Ty} {Α' : BC.LftSet},
      S₁.length < m →
      Env.LS1RAt_m576F D Δ Γ₀ Ω root π_b Q₀ R S₁ k₀ T₀ n₀ αs₀ θ₀ τs₀ vs₀ ηs₀ φ₀ f₀ T_d₀ τ₀ k
        T n αs θ τs vs ηs φ f R₁ R₂ N t Α' →
      (∃ (Ω₁ : Env) (root₁ : Value),
          Relation.ReflTransGen (Env.PassRelaxOne_m484A D Δ Γ₀) Ω Ω₁ ∧
          π_b.pos < Ω₁.curFrame.bindings.length ∧
          Ω₁.bindings[π_b.pos]? = some (.named x, root₁) ∧
          Read root₁ π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ root₁.PinAlong π_b.projs ∧
          Ω₁.PinnablePath α₀ π_b ∧ ¬ Ω₁.VisiblePath π_b ∧
          root₁.NormReadyGuarded_m171C D Δ Γ₀ Ω₁ π_b.pos
            (fun a => Ω₁.curFrame.bindings.length ≤ π_b.pos → a ∈ Γ₀.frozen ∨ a ∈ Ω₁.hidden)
            π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) ∨
        (∃ (Ω₁ : Env) (root₁ : Value),
          Relation.ReflTransGen (Env.PassRelaxOne_m484A D Δ Γ₀) Ω Ω₁ ∧
          π_b.pos < Ω₁.curFrame.bindings.length ∧
          Ω₁.bindings[π_b.pos]? = some (.named x, root₁) ∧ root₁.PinAlong π_b.projs ∧
          Env.FoldDescDRCandO_m326A D Δ Γ₀ Ω₁ root₁ π_b) ∨
        Env.FoldCurBotWrap_m326A D Δ Γ₀ Ω root π_b ∨
        Env.FoldWrapVAnyCand_m433A D Δ Γ₀ Ω root π_b.projs ∨
        Env.PassSlrWCand_m570B D Δ Γ₀ Ω ∨ Env.UnfoldCand_m533B D Ω ∨
        Env.RelaxDeadLeftC_m581B D Δ Γ₀ Ω root π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
  intro m
  induction m with
  | zero =>
      intro Q₀ R S₁ k₀ T₀ n₀ αs₀ θ₀ τs₀ vs₀ ηs₀ φ₀ f₀ T_d₀ τ₀ k T n αs θ τs vs ηs φ f R₁ R₂ N
        t Α' hlen _
      exact absurd hlen (Nat.not_lt_zero _)
  | succ m ih =>
      intro Q₀ R S₁ k₀ T₀ n₀ αs₀ θ₀ τs₀ vs₀ ηs₀ φ₀ f₀ T_d₀ τ₀ k T n αs θ τs vs ηs φ f R₁ R₂ N
        t Α' hlen hat
      set ΑK := Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f₀ R
        with hΑK
      /- DR-FIELD first -/
      by_cases hdr : ∃ (T_d : BC.TypeDecl) (αs' : List (Option Lifetime)) (τs' : List BC.Ty),
          D.HasTypeDecl T T_d ∧ Env.DrFieldAdm_m581B D Δ (Env.hctx Γ₀ Ω) ΑK T T_d n αs αs' θ τs
            τs' vs ηs φ N R₂ Α' t k f
      · obtain ⟨T_d, αs', τs', hT, hdata, hτval, hαval, hNJ, ℓf, αf₀, αf, τf_0, τf, wf, β, P',
          C', hfMB, hF', hβ, hfg, hcomp⟩ := hdr
        exact .inr (.inl (fold_pass_relaxDeadDR_m581B hinv hcur hget hrr hpa hpin hat hT hdata
          hτval hαval hNJ hfMB hF' hβ hfg hcomp))
      have hndr : ∀ (T_d : BC.TypeDecl) (αs' : List (Option Lifetime)) (τs' : List BC.Ty),
          D.HasTypeDecl T T_d →
          ¬ Env.DrFieldAdm_m581B D Δ (Env.hctx Γ₀ Ω) ΑK T T_d n αs αs' θ τs τs' vs ηs φ N R₂
            Α' t k f := fun T_d αs' τs' hT hA => hdr ⟨T_d, αs', τs', hT, hA⟩
      have hchain := hat.2.2.2.2.2.2.2.2.2.1
      by_cases hS : f.LoanSpineAlong false S₁
      · /- RELAX-DEAD followed by NORM, else the leftover -/
        by_cases hadm : ∃ (T_d : BC.TypeDecl) (αs' : List (Option Lifetime)) (τs' : List BC.Ty),
            D.HasTypeDecl T T_d ∧ Env.RelaxDeadAdm_m576F D Δ (Env.hctx Γ₀ Ω) ΑK T T_d n αs αs' θ
              τs τs' vs ηs φ N R₂ Α' t k f S₁ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
        · obtain ⟨T_d, αs', τs', hT, hdata, hτval, hαval, hNJ, hnorm⟩ := hadm
          have hre := Env.LS1RAt_m576F.parentRecheck hat hNJ
          obtain ⟨hP, hK₀, -, hf₀, -, -, hR, hK, hf, -⟩ := hat
          obtain ⟨hk₀, rfl⟩ := List.getElem?_eq_some_iff.mp hf₀
          exact .inl (fold_pass_relaxDead_m576F hinv hcur hget hrr hpa hpin hP hK₀ hk₀ hR hK hf
            hS hT hdata hτval hαval hre hnorm)
        · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨Q₀, R, S₁, k₀, T₀, n₀, αs₀, θ₀, τs₀,
            vs₀, ηs₀, φ₀, f₀, T_d₀, τ₀, k, T, n, αs, θ, τs, vs, ηs, φ, f, R₁, R₂, N, t, Α', hat,
            hS, fun T_d αs' τs' hT hA => hadm ⟨T_d, αs', τs', hT, hA⟩, hndr⟩))))))
      · /- the subject below a further fold: one level deeper -/
        cases hchain with
        | leaf hQ => exact absurd hQ hS
        | @step _ R' S₂ k₂ T₂ n₂ αs₂ θ₂ τs₂ vs₂ ηs₂ φ₂ f₂ hR' hK₂ hf₂ hnext =>
            rcases fold_pass_ls1Deep_m581B hinv hcur hget hpa hat rfl hR' hK₂ hf₂ hnext with
              hbw | hwv | hsw | huf | ⟨T_d, τK, R₁', R₂', N₂, t₂, Α₂, hat₂⟩ | himg
            · exact .inr (.inr (.inl hbw))
            · exact .inr (.inr (.inr (.inl hwv)))
            · exact .inr (.inr (.inr (.inr (.inl hsw))))
            · exact .inr (.inr (.inr (.inr (.inr (.inl huf)))))
            · refine ih ?_ hat₂
              simp only [List.length_append, List.length_cons] at hlen
              omega
            · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr himg))))))

/-- **The (LS1) chain producer** (round m581B; for the wiring round, after `hnCHRP`'s P-RELAX
    prefix): the (LS1) leftover with its rebuild of the current-frame subject (`Env.ChainLeftLRS1R_m576F`)
    gives a P-RELAX run followed by NORM (RELAX-DEAD, `PassReRun_m484A.done`'s NORM-ready
    disjunct), a P-RELAX run followed by DEAD-RIGHT-F (DR-FIELD, `.doneP`'s fourth disjunct), a
    progress candidate at the same state (the X6 `⊥`-wrap / WRAP-V for `.done`, SLR-W for `.doneP`),
    a NUNFOLD candidate (refuted at the residue by `hnUF`), or the leftover
    `Env.RelaxDeadLeftC_m581B` (`fold_pass_ls1ChainAt_m581B` at the level, level by level). -/
theorem fold_pass_ls1Chain_m581B {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b) (h : Env.ChainLeftLRS1R_m576F D Δ Γ₀ Ω root π_b) :
    (∃ (Ω₁ : Env) (root₁ : Value),
        Relation.ReflTransGen (Env.PassRelaxOne_m484A D Δ Γ₀) Ω Ω₁ ∧
        π_b.pos < Ω₁.curFrame.bindings.length ∧
        Ω₁.bindings[π_b.pos]? = some (.named x, root₁) ∧
        Read root₁ π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ root₁.PinAlong π_b.projs ∧
        Ω₁.PinnablePath α₀ π_b ∧ ¬ Ω₁.VisiblePath π_b ∧
        root₁.NormReadyGuarded_m171C D Δ Γ₀ Ω₁ π_b.pos
          (fun a => Ω₁.curFrame.bindings.length ≤ π_b.pos → a ∈ Γ₀.frozen ∨ a ∈ Ω₁.hidden)
          π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) ∨
      (∃ (Ω₁ : Env) (root₁ : Value),
        Relation.ReflTransGen (Env.PassRelaxOne_m484A D Δ Γ₀) Ω Ω₁ ∧
        π_b.pos < Ω₁.curFrame.bindings.length ∧
        Ω₁.bindings[π_b.pos]? = some (.named x, root₁) ∧ root₁.PinAlong π_b.projs ∧
        Env.FoldDescDRCandO_m326A D Δ Γ₀ Ω₁ root₁ π_b) ∨
      Env.FoldCurBotWrap_m326A D Δ Γ₀ Ω root π_b ∨
      Env.FoldWrapVAnyCand_m433A D Δ Γ₀ Ω root π_b.projs ∨
      Env.PassSlrWCand_m570B D Δ Γ₀ Ω ∨ Env.UnfoldCand_m533B D Ω ∨
      Env.RelaxDeadLeftC_m581B D Δ Γ₀ Ω root π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
  obtain ⟨Q₀, R, S₁, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, f₀, T_d₀, τ₀, k, T, n, αs, θ, τs,
    vs, ηs, φ, f, R₁, R₂, N, t, Α', hat⟩ := h
  exact fold_pass_ls1ChainAt_m581B hinv hcur hget hrr hpa hpin (S₁.length + 1)
    (Nat.lt_succ_self _) hat

end BorrowCheck.LLBCA

end
