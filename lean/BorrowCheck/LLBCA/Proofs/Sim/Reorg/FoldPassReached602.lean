module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassReached600

/-!
# The (Reached) class through general levels, at both containers (round m602A)

`reports/bc3-wA-m602.md`. Round m600A derived the DR-RUN-G2 datum at the (Reached) clause of the
activated container for a SINGLE activated level `V` above the subject `M`. This file derives it
through GENERAL levels and at both containers:

* (R-a) with fold hops: the congruent descent of a trans-free subtyping to a MULTI-HOP location
  (`BC.SubtypeTF.congrLsDesc_m602A`): `BC.SubtypeTF.congrPDesc_m600A` along the extended path, at
  each hop the target peeled down to an ADT pair (`BC.SubtypeTF.adtPeel_m602A`), Subtype-Adt at a
  covariant non-`Call` argument, the descent continued in the argument; or a classified stop
  (`BC.CongrLsStop_m602A`);
* (i)/(ii) any number of ACT and FOLD levels between `V` and `M`, `V` itself a fold included
  (`Value.LevelsG_m602A`, the fold levels' re-head locations chosen): the bottom-up descents of the
  ACT levels' stored typings (`Env.descG_m602A`) give the structural chain `Env.DescG_m602A` (a
  `Env.DrChainG2_m595A` without `t_M`, with what the levels owe at `t_M`: node steps, the
  compatibility of the level below a fold level, the fold levels' acceptance by the re-headed field
  type — P-RELAX / NORM-F / DEAD-RIGHT-F) or stop at some level (`Env.DescStopG_m602A`); the chain
  is built top-down once `t_M` is chosen (`Env.DescG_m602A.toChain`), ANY `t_M` below the
  container's image re-checking the container by the one-sided rebuild
  (`Env.reachedClassGB_m602A`);
* (iii) the FOLD-FIELD container's (Reached) clause: `t_M`'s region is dead because no lifetime of
  the FIELD TYPE is `NormBad` — the fold's existential lifetimes included — in the pass's context
  (`Env.foldPass_fieldType_not_normBad`, passed in by the caller).

What is left at the (Reached) clause is `Env.ReachedLeftG_m602A`, carried by
`Env.JAboveLeftR_m602A` / `Env.JAboveLeftF_m602A`. Proof-only; no rule or invariant changed.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- The target node is a mutable-borrow type behind the head step `e`. -/
def MBAt_m602A (e : PathElem) (Pt : PathElems) (t : Ty) : Prop :=
  ∃ (P₀ : PathElems) (r : Option Lifetime) (PM CM : Ty), Pt = e :: P₀ ∧
    t = .mutBorrow (LftVar.ofOpt r) PM CM

/-- The node at a multi-hop location of a valid type is valid. -/
theorem Ty.AtLs_m595A.allValid_m602A {Γ : LftCtx} {σ u : Ty} {P : PathElems}
    {hs : Hops_m595A} (h : Ty.AtLs_m595A σ P hs u) (hv : σ.ValidLifetimes Γ) :
    u.ValidLifetimes Γ := by
  induction h with
  | x h => exact h.allValid hv
  | hop hA hj _ ih =>
      exact ih ((Ty.ValidLifetimes_adt.mp (hA.allValid hv)).2 _ (List.mem_of_getElem? hj))


/-- A multi-hop location below a node read along an extended path. -/
theorem Ty.AtLs_m595A.prepend_m602A {σ n u : Ty} {P Q : PathElems} {hs : Hops_m595A}
    (hP : Ty.AtX_m571A σ P n) (h : Ty.AtLs_m595A n Q hs u) : Ty.AtLs_m595A σ (P ++ Q) hs u := by
  cases h with
  | x h => exact .x (hP.append h)
  | hop hA hj hin => exact .hop (hP.append hA) hj hin

/-! ### The congruent descent through FOLD HOPS (round m602A, (R-a) with hops) -/

/-- Two lists of optional lifetimes with the same `LftVar.ofOpt` images are equal. -/
theorem mapOfOpt_inj_m602A : ∀ {a b : List (Option Lifetime)},
    a.map LftVar.ofOpt = b.map LftVar.ofOpt → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
      simp only [List.map_cons, List.cons.injEq, LftVar.ofOpt_inj] at h
      rw [h.1, mapOfOpt_inj_m602A h.2]

namespace CongrP_m595A

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- **Composition of two-path congruences**: a decomposition continued from its leaf. -/
theorem comp_m602A {Α Α' Β : LftSet} {σ τ u t u' t' : Ty} {Ps Pt Ps' Pt' : PathElems}
    (h : CongrP_m595A D Δ Γ Α σ τ Ps Pt u t Α')
    (h' : CongrP_m595A D Δ Γ Α' u t Ps' Pt' u' t' Β) :
    CongrP_m595A D Δ Γ Α σ τ (Ps ++ Ps') (Pt ++ Pt') u' t' Β := by
  induction h with
  | nil _ => exact h'
  | box _ ih => exact .box (ih h')
  | mutBorrow hge hp hwf _ ih => exact .mutBorrow hge hp hwf (ih h')
  | tuple hget hget' hlen hall _ ih => exact .tuple hget hget' hlen hall (ih h')
  | cons hget hget' hlenτ hcomp hlen hall hwf _ ih =>
      exact .cons hget hget' hlenτ hcomp hlen hall hwf (ih h')
  | mutLoan hle _ ih => exact .mutLoan hle (ih h')
  | shrLoan hle _ ih => exact .shrLoan hle (ih h')
  | ite0 h1 _ ih => exact .ite0 h1 (ih h')
  | ite1 h0 _ ih => exact .ite1 h0 (ih h')
  | resCur hle hge hf hwf _ ih => exact .resCur hle hge hf hwf (ih h')
  | resFut hge hle hp hc hwf _ ih => exact .resFut hge hle hp hc hwf (ih h')
  | resCurL hge hle hp hf hwf _ ih => exact .resCurL hge hle hp hf hwf (ih h')
  | mutLoanDL hd _ ih => exact .mutLoanDL hd (ih h')
  | shrLoanDL hd _ ih => exact .shrLoanDL hd (ih h')
  | shrLoanSub hβ hle _ ih => exact .shrLoanSub hβ hle (ih h')
  | mutLoanR _ ih => exact .mutLoanR (ih h')
  | shrLoanR _ ih => exact .shrLoanR (ih h')
  | resBorrowR _ hwτ ih => exact .resBorrowR (ih h') hwτ
  | resBorrowL hd _ ih => exact .resBorrowL hd (ih h')
  | variants hw hs hl hl' hk hk' hreb _ ih => exact .variants hw hs hl hl' hk hk' hreb (ih h')

end CongrP_m595A

/-- Proof-only (round m602A): **Subtype-Adt's premises between two ADT types of `T`** (those of
    `BC.CongrLs_m595A.hop` that do not depend on the hop's argument). -/
def AdtHopData_m602A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (T : String) (T_d : TypeDecl)
    (αs αs' : List (Option Lifetime)) (τs τs' : List Ty) : Prop :=
  D.HasTypeDecl T T_d ∧
  ∃ (hlenα : αs.length = αs'.length),
    (∀ i (hi : i < αs.length), LftComp Γ (T_d.lftVariance i) αs[i] αs'[i]) ∧
  ∃ (hlenτ : τs.length = τs'.length),
    (∀ k (hk : k < τs.length), SubtypeVTF D Δ Γ (T_d.tyVarVariance k) τs[k] τs'[k]) ∧
    (∀ k (hk : k < τs.length), T_d.varIsCall k = true →
      SubtypeMV D Δ Γ .fnptr (T_d.tyVarVariance k) τs[k] τs'[k]) ∧
    (∀ k (hk : k < τs'.length), Ty.WellFormed D Δ τs'[k]) ∧
    (∀ k (hk : k < τs.length), Ty.WellFormed D Δ τs[k])

/-- Proof-only (round m602A): **where the target peel at an ADT source stops**: a node judgement or
    a reserved step (`BC.SubtypeTF.CongrStop_m600A`), a constructor target (Subtype-Adt-Struct), or
    a struct's unfold / refold comparison (Subtype-Adt-Struct-Adt). Merge m639: a set-of-variants
    target (a structure below a set of variants) is a stop, like a constructor target. -/
def AdtPeelStop_m602A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet) (u t : Ty) : Prop :=
  SubtypeTF.CongrStop_m600A D Δ Γ Α u t ∨
  ((∃ (T : String) (n : Nat) (τs υs : List Ty), t = .cons T n τs υs) ∨
    (∃ (T : String) (τs' : List Ty) (V' : List (Option (List Ty))), t = .variants T τs' V')) ∨
  (∃ (T : String) (αs' : List (Option Lifetime)) (τs' : List Ty) (T_d : TypeDecl),
    t = .adt T (αs'.map LftVar.ofOpt) τs' ∧ D.HasTypeDecl T T_d ∧ T_d.constructors.length = 1 ∧
    T_d.ctorExists 0 = [])

/-- **The target peel at an ADT source** (round m602A): `adt ≤ t` (trans-free) is decomposed, the
    target's loans peeled (MutableLoan-Right, RightForget at a dead region, SharedLoan-Right), down to
    an ADT pair related by Subtype-Adt (or Refl), or a stop (`BC.AdtPeelStop_m602A`). By induction on
    the target's size. -/
theorem SubtypeTF.adtPeel_m602A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} :
    ∀ (m : Nat) {Β : LftSet} {T : String} {αs : List (Option Lifetime)} {τs : List Ty} {t : Ty},
      t.size < m → (Ty.adt T (αs.map LftVar.ofOpt) τs).WellFormed D Δ →
      SubtypeTF D Δ Γ Β (.adt T (αs.map LftVar.ofOpt) τs) t →
      (∃ (Pt : PathElems) (αs' : List (Option Lifetime)) (τs' : List Ty) (Β' : LftSet)
          (T_d : TypeDecl),
        CongrP_m595A D Δ Γ Β (.adt T (αs.map LftVar.ofOpt) τs) t [] Pt
          (.adt T (αs.map LftVar.ofOpt) τs) (.adt T (αs'.map LftVar.ofOpt) τs') Β' ∧
        AdtHopData_m602A D Δ Γ T T_d αs αs' τs τs') ∨
      (∃ (Pt : PathElems) (t' : Ty) (Β' : LftSet),
        CongrP_m595A D Δ Γ Β (.adt T (αs.map LftVar.ofOpt) τs) t [] Pt
          (.adt T (αs.map LftVar.ofOpt) τs) t' Β' ∧
        AdtPeelStop_m602A D Δ Γ Β' (.adt T (αs.map LftVar.ofOpt) τs) t') := by
  intro m
  induction m with
  | zero => exact fun hm => absurd hm (Nat.not_lt_zero _)
  | succ m ihm =>
  intro Β T αs τs t hm hwf h
  have hkeep := h
  have stop : AdtPeelStop_m602A D Δ Γ Β (.adt T (αs.map LftVar.ofOpt) τs) t →
      (∃ (Pt : PathElems) (t' : Ty) (Β' : LftSet),
        CongrP_m595A D Δ Γ Β (.adt T (αs.map LftVar.ofOpt) τs) t [] Pt
          (.adt T (αs.map LftVar.ofOpt) τs) t' Β' ∧
        AdtPeelStop_m602A D Δ Γ Β' (.adt T (αs.map LftVar.ofOpt) τs) t') :=
    fun hs => ⟨[], t, Β, .nil hkeep, hs⟩
  obtain ⟨⟨T_d₀, hT₀, -, -⟩, hτwf, -⟩ := Ty.WellFormed.adt_iff.mp hwf
  cases h with
  | refl he =>
      subst he
      refine .inl ⟨[], αs, τs, Β, T_d₀, .nil hkeep, hT₀, rfl, fun i hi => LftComp.refl_self, rfl,
        fun k hk => SubtypeVTF.refl_m585, fun k hk _ => SubtypeMV.refl_self,
        fun k hk => hτwf _ (List.getElem_mem hk), fun k hk => hτwf _ (List.getElem_mem hk)⟩
  | @adt _ _ _ _ T' T_d αs₀ αs' τs₀ τs' h0 h1 hT hlenα hα hlenτ hτ hcall hwτ' hwτ =>
      simp only [Ty.adt.injEq] at h0
      obtain ⟨rfl, hαe, rfl⟩ := h0
      obtain rfl := mapOfOpt_inj_m602A hαe
      subst h1
      exact .inl ⟨[], αs', τs', Β, T_d, .nil hkeep, hT, hlenα, hα, hlenτ, hτ, hcall, hwτ', hwτ⟩
  | @mutLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [Ty.size] at hm
        omega
      simp only [LftVar.monadLift_eq_ofOpt]
      rcases ihm hlt hwf hsub with ⟨Pt, αs', τs', Β', T_d, hc, hd⟩ | ⟨Pt, t', Β', hc, hs⟩
      · exact .inl ⟨_, αs', τs', Β', T_d, .mutLoanR hc, hd⟩
      · exact .inr ⟨_, t', Β', .mutLoanR hc, hs⟩
  | @mutLoanRightForget _ _ _ _ ρ _ τ' h0 h1 hsub hf =>
      subst h0 h1
      by_cases hρ : LftDead Γ ρ
      · rw [LftCtx.kill_eq_of_dead hρ] at hsub
        have hlt : τ'.size < m := by
          simp only [Ty.size] at hm
          omega
        simp only [LftVar.monadLift_eq_ofOpt]
        rcases ihm hlt hwf hsub with ⟨Pt, αs', τs', Β', T_d, hc, hd⟩ | ⟨Pt, t', Β', hc, hs⟩
        · exact .inl ⟨_, αs', τs', Β', T_d, .mutLoanR hc, hd⟩
        · exact .inr ⟨_, t', Β', .mutLoanR hc, hs⟩
      · exact .inr (stop (.inl (.inl (.inr (.inl ⟨ρ, τ', by simp only [LftVar.monadLift_eq_ofOpt],
          hρ, hsub, hf⟩)))))
  | @shrLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [Ty.size] at hm
        omega
      simp only [LftVar.monadLift_eq_ofOpt]
      rcases ihm hlt hwf hsub with ⟨Pt, αs', τs', Β', T_d, hc, hd⟩ | ⟨Pt, t', Β', hc, hs⟩
      · exact .inl ⟨_, αs', τs', Β', T_d, .shrLoanR hc, hd⟩
      · exact .inr ⟨_, t', Β', .shrLoanR hc, hs⟩
  | @bot _ _ _ _ _ A h0 h1 _ _ _ =>
      subst h1
      exact .inr (stop (.inl (.inl (.inl ⟨A, rfl, h0 ▸ hkeep⟩))))
  | mutBorrowDeadRight h1 hd hf _ hc =>
      exact .inr (stop (.inl (.inl (.inr (.inr ⟨.inl ⟨_, _, _, h1, hd⟩, hf, h1 ▸ hc⟩)))))
  | shrBorrowDeadRight h1 hd hf hc =>
      exact .inr (stop (.inl (.inl (.inr (.inr ⟨.inr ⟨_, _, h1, hd⟩, hf, h1 ▸ hc⟩)))))
  | @resLoanRight _ _ _ _ α β τ_p τ_c τ_f h1 hd _ _ hsub _ _ =>
      subst h1
      exact .inr (stop (.inl (.inr (.inr (.inl ⟨α, β, τ_p, τ_c, τ_f,
        by simp only [LftVar.monadLift_eq_ofOpt], hd,
        by simpa only [LftVar.monadLift_eq_ofOpt] using hsub⟩)))))
  | @resBorrowRight _ _ _ _ α β τ_p τ_f h1 hsub _ =>
      subst h1
      exact .inr (stop (.inl (.inr (.inr (.inr (.inl ⟨α, β, τ_p, τ_f,
        by simp only [LftVar.monadLift_eq_ofOpt],
        by simpa only [LftVar.monadLift_eq_ofOpt] using hsub⟩))))))
  | @adtStruct _ _ _ _ T' T_d αs₀ τs₀ τs' υs τf _ _ h1 =>
      subst h1
      exact .inr (stop (.inr (.inl (.inl ⟨T', 0, τs', υs, rfl⟩))))
  | @adtStructAdt _ _ _ _ T' T_d αs₀ αs' τs₀ τs' _ h0 h1 hT hc1 hc0 =>
      simp only [Ty.adt.injEq] at h0
      obtain ⟨rfl, -, -⟩ := h0
      subst h1
      exact .inr (stop (.inr (.inr ⟨T, αs', τs', T_d, rfl, hT, hc1, hc0⟩)))
  | @adtVariants _ _ _ _ T' T_d αs₀ τs₀ τs' υs' V' _ h1 =>
      subst h1
      exact .inr (stop (.inr (.inl (.inr ⟨T', τs', V', rfl⟩))))
  | _ => simp only [reduceCtorEq] at *

/-- Proof-only (round m602A): **where the congruent descent to a multi-hop location stops** (by
    recursion on the hops): along the extended path (`BC.SubtypeTF.CongrStop_m600A`), or at a hop's
    ADT node — the target peel stops (`BC.AdtPeelStop_m602A`), or Subtype-Adt holds but the hop's
    argument is not covariant or is a `Call` parameter —, or inside the hop's argument (at `∅`). -/
def CongrLsStop_m602A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) :
    LftSet → Ty → Ty → PathElems → Hops_m595A → Ty → Prop
  | Α, σ, τ, P, [], u =>
      ∃ (P₁ P₂ Pt : PathElems) (u₁ t₁ : Ty) (Β : LftSet), P = P₁ ++ P₂ ∧
        CongrP_m595A D Δ Γ Α σ τ P₁ Pt u₁ t₁ Β ∧ Ty.AtX_m571A u₁ P₂ u ∧
        SubtypeTF.CongrStop_m600A D Δ Γ Β u₁ t₁
  | Α, σ, τ, P, (T, j, Pa) :: hs, u =>
      (∃ (αs : List (Option LftVar)) (τs : List Ty) (P₁ P₂ Pt : PathElems) (u₁ t₁ : Ty)
          (Β : LftSet), P = P₁ ++ P₂ ∧ CongrP_m595A D Δ Γ Α σ τ P₁ Pt u₁ t₁ Β ∧
        Ty.AtX_m571A u₁ P₂ (.adt T αs τs) ∧ SubtypeTF.CongrStop_m600A D Δ Γ Β u₁ t₁) ∨
      (∃ (αs : List (Option Lifetime)) (τs : List Ty) (Pt : PathElems) (t₁ : Ty) (Β : LftSet),
        CongrP_m595A D Δ Γ Α σ τ P Pt (.adt T (αs.map LftVar.ofOpt) τs) t₁ Β ∧
        AdtPeelStop_m602A D Δ Γ Β (.adt T (αs.map LftVar.ofOpt) τs) t₁) ∨
      (∃ (αs αs' : List (Option Lifetime)) (τs τs' : List Ty) (T_d : TypeDecl) (Pt : PathElems)
          (Β : LftSet),
        CongrP_m595A D Δ Γ Α σ τ P Pt (.adt T (αs.map LftVar.ofOpt) τs)
          (.adt T (αs'.map LftVar.ofOpt) τs') Β ∧ AdtHopData_m602A D Δ Γ T T_d αs αs' τs τs' ∧
        (T_d.tyVarVariance j ≠ .covariant ∨ T_d.varIsCall j = true)) ∨
      (∃ (αs αs' : List (Option Lifetime)) (τs τs' : List Ty) (T_d : TypeDecl) (Pt : PathElems)
          (Β : LftSet) (σj τj : Ty),
        CongrP_m595A D Δ Γ Α σ τ P Pt (.adt T (αs.map LftVar.ofOpt) τs)
          (.adt T (αs'.map LftVar.ofOpt) τs') Β ∧ AdtHopData_m602A D Δ Γ T T_d αs αs' τs τs' ∧
        T_d.tyVarVariance j = .covariant ∧ T_d.varIsCall j = false ∧
        τs[j]? = some σj ∧ τs'[j]? = some τj ∧ CongrLsStop_m602A D Δ Γ ∅ σj τj Pa hs u)

/-- **The congruent descent of a trans-free subtyping to a multi-hop location** (round m602A, (R-a)
    with fold hops): along the extended path by `BC.SubtypeTF.congrPDesc_m600A`; at each hop the ADT
    node's target is peeled (`BC.SubtypeTF.adtPeel_m602A`) to an ADT pair related by Subtype-Adt,
    the hop's argument must be covariant and not a `Call` parameter, and the descent continues in
    the argument at `∅`. Result: a two-path multi-hop decomposition `BC.CongrLs_m595A`, or
    `BC.CongrLsStop_m602A`. -/
theorem SubtypeTF.congrLsDesc_m602A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed) :
    ∀ {hs : Hops_m595A} {Α : LftSet} {σ τ : Ty} {P : PathElems} {u : Ty},
      Ty.AtLs_m595A σ P hs u → σ.WellFormed D Δ → SubtypeTF D Δ Γ Α σ τ →
      (∃ (Pt : PathElems) (hsT : Hops_m595A) (t : Ty) (Α' : LftSet),
        CongrLs_m595A D Δ Γ Α σ τ P Pt hs hsT u t Α') ∨ CongrLsStop_m602A D Δ Γ Α σ τ P hs u := by
  intro hs
  induction hs with
  | nil =>
      intro Α σ τ P u hat hwf h
      cases hat with
      | x hx =>
          rcases SubtypeTF.congrPDesc_m600A hD (σ.size + 1) (τ.size + 1) (Nat.lt_succ_self _)
              (Nat.lt_succ_self _) hx hwf h with ⟨Pt, t, Β, hc⟩ | hstop
          · exact .inl ⟨Pt, [], t, Β, .x hc⟩
          · exact .inr hstop
  | cons hop hs ih =>
      obtain ⟨T, j, Pa⟩ := hop
      intro Α σ τ P u hat hwf h
      cases hat with
      | @hop _ _ σj _ _ _ _ αs₀ τs _ hA hj hin =>
          have hadt := hA.wellFormed hwf
          obtain ⟨-, hτwf, hcl⟩ := Ty.WellFormed.adt_iff.mp hadt
          obtain ⟨αs, rfl⟩ := listOfOpt_m585 hcl
          rcases SubtypeTF.congrPDesc_m600A hD (σ.size + 1) (τ.size + 1) (Nat.lt_succ_self _)
              (Nat.lt_succ_self _) hA hwf h with
            ⟨Pt, t₁, Β, hc⟩ | ⟨P₁, P₂, Pt, u₁, t₁, Β, hP, hc, hat₁, hst⟩
          swap
          · exact .inr (.inl ⟨_, τs, P₁, P₂, Pt, u₁, t₁, Β, hP, hc, hat₁, hst⟩)
          rcases SubtypeTF.adtPeel_m602A (t₁.size + 1) (Nat.lt_succ_self _) hadt hc.leaf with
            ⟨Pt', αs', τs', Β', T_d, hcp, hd⟩ | ⟨Pt', t', Β', hcp, hs'⟩
          swap
          · have hcc := hc.comp_m602A hcp
            rw [List.append_nil] at hcc
            exact .inr (.inr (.inl ⟨αs, τs, Pt ++ Pt', t', Β', hcc, hs'⟩))
          have hcc := hc.comp_m602A hcp
          rw [List.append_nil] at hcc
          obtain ⟨hT, hlenα, hα, hlenτ, hτ, hcall, hwτ', hwτ⟩ := hd
          by_cases hok : T_d.tyVarVariance j = .covariant ∧ T_d.varIsCall j = false
          swap
          · refine .inr (.inr (.inr (.inl ⟨αs, αs', τs, τs', T_d, Pt ++ Pt', Β', hcc,
              ⟨hT, hlenα, hα, hlenτ, hτ, hcall, hwτ', hwτ⟩, ?_⟩)))
            by_cases hv : T_d.tyVarVariance j = .covariant
            · refine .inr ?_
              cases hc' : T_d.varIsCall j
              · exact absurd ⟨hv, hc'⟩ hok
              · rfl
            · exact .inl hv
          obtain ⟨hcov, hnc⟩ := hok
          obtain ⟨hjl, rfl⟩ := List.getElem?_eq_some_iff.mp hj
          have hj' : τs'[j]? = some τs'[j] := List.getElem?_eq_getElem (hlenτ ▸ hjl)
          have hvj := hτ j hjl
          rw [hcov] at hvj
          cases hvj with
          | covariant hsj =>
              rcases ih hin (hτwf _ (List.getElem_mem hjl)) hsj with
                ⟨Pat, hsT, t, Α', hcg⟩ | hstop
              · exact .inl ⟨Pt ++ Pt', (T, j, Pat) :: hsT, t, Α', .hop hT hj hj' hcov hnc hlenα hα
                  hlenτ hτ hcall hwτ' hwτ hcc hcg⟩
              · exact .inr (.inr (.inr (.inr ⟨αs, αs', τs, τs', T_d, Pt ++ Pt', Β', τs[j], τs'[j],
                  hcc, ⟨hT, hlenα, hα, hlenτ, hτ, hcall, hwτ', hwτ⟩, hcov, hnc, hj, hj', hstop⟩)))

end BorrowCheck.BC

namespace BorrowCheck.LLBCA

/-! ### Levels with FOLDS and multi-hop locations (item (i)) -/

/-- The stored type reads the component at a multi-hop location behind `compStep`. -/
theorem Value.atLs_comp_of_stored_m602A {X : Value} {σ u : BC.Ty} {P : BC.PathElems}
    {hs : BC.Hops_m595A} (hst : X.actStored = some σ)
    (h : BC.Ty.AtLs_m595A σ (X.compStep_m571A :: P) hs u) :
    BC.Ty.AtLs_m595A X.comp_m571A P hs u := by
  cases h with
  | x h => exact .x (Value.atX_comp_of_stored_m600A hst h)
  | hop hA hj hin => exact .hop (Value.atX_comp_of_stored_m600A hst hA) hj hin

/-- The header reads the component at a multi-hop location by `loan`. -/
theorem Value.atLs_toBC_of_comp_m602A {X : Value} {σ u : BC.Ty} {P : BC.PathElems}
    {hs : BC.Hops_m595A} (hst : X.actStored = some σ) (h : BC.Ty.AtLs_m595A X.comp_m571A P hs u) :
    BC.Ty.AtLs_m595A X.toBC (.loan :: P) hs u := by
  cases h with
  | x h => exact .x (Value.atX_toBC_of_comp_m600A hst h)
  | hop hA hj hin => exact .hop (Value.atX_toBC_of_comp_m600A hst hA) hj hin

/-- Proof-only (round m602A): **the acceptance of the re-headed field at a fold LEAF** (`M` at the
    loan spine `Q` of the field `k` of the fold level, the argument `j` re-headed to `τj'`): the
    field with `M` NORMED is accepted by the re-headed field type (NORM-F, `DrChainG2.foldNorm`), or
    DEAD-RIGHT-F's datum holds (`M` at an `SLPathFP` path, forgettable, the rebuild with any node
    below `t_M` accepted — `DrChainG2.foldLeaf`). -/
def Env.FoldLeafAcc_m602A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Ι : BC.LftSet)
    (Mv : Value) (T : String) (n : Nat) (αs : List (Option Lifetime)) (τs : List BC.Ty)
    (ηs : List Lifetime) (j k : Nat) (τj' : BC.Ty) (f : Value) (Q : PathElems)
    (tM : BC.Ty) : Prop :=
  (∀ f', Write f Q Mv.normMB_m597A f' → ∀ T_d, D.HasTypeDecl T T_d →
    ∀ (hk' : k < (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some)).length),
      BC.Subtype D Δ.toBC Γh Ι f'.toBC
        (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some))[k]) ∨
  ∃ (Q' : BC.PathElems) (Α' : BC.LftSet), f.SLPathFP Q Q' ∧
    ∀ T_d, D.HasTypeDecl T T_d →
      ∃ hk' : k < (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some)).length,
        BC.SubtypeTF.DescTgt_m186B D Δ.toBC
          (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some))[k] tM ∧
        (∀ w' σ', BC.Ty.LoanReplaceFP f.toBC Q' Mv.toBC w' σ' →
          BC.SubtypeTF D Δ.toBC Γh Α' w' tM →
          BC.SubtypeTF D Δ.toBC Γh Ι σ'
            (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some))[k]) ∧
        BC.Forgettable D Δ.toBC Γh Α' false Mv.toBC ∧ BC.Compat D Mv.toBC tM

/-- Proof-only (round m602A): **the structural part of a general DR-RUN-G2 chain** — ACT levels
    (the stored typing decomposed by a two-path multi-hop congruence `BC.CongrLs_m595A` down to `Mv`
    or to the next level's stale image) and FOLD levels (a stale mutable-borrow node `u_K` at a
    covariant multi-hop location `(T, j, Pa) :: hs` of the fold's header, the field `k` holding
    `Mv` or the next level at a loan spine), WITHOUT the image `t_M`. The last index `acc` collects
    what the levels still owe once `t_M = &r mut (PM | CM)` is chosen: every level's node step, the
    compatibility of the level below a fold level (it is not related to the fold's `u_K`), and
    the fold levels' acceptances (`Env.FoldLeafAcc_m602A`, the re-headed field accepting the
    re-chosen next level). -/
inductive Env.DescG_m602A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Mv : Value) :
    BC.LftSet → Value → PathElems → BC.PathElems → BC.Hops_m595A → BC.Ty →
    (Option Lifetime → BC.Ty → BC.Ty → Prop) → Prop
  | actLeaf {Ι Β : BC.LftSet} {X cX : Value} {σX : BC.Ty} {PX : PathElems} {PX' P₀ : BC.PathElems}
      {hs : BC.Hops_m595A} {rX : Option Lifetime} {τmp τmc : BC.Ty} :
      X.actStored = some σX → X.childAt .loan = some cX → cX.SLPathRX_m585 PX PX' →
      BC.CongrLs_m595A D Δ.toBC Γh Ι cX.toBC σX PX' (X.compStep_m571A :: P₀) [] hs Mv.toBC
        (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) Β →
      (BC.Ty.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc).WellFormed D Δ.toBC →
      Env.DescG_m602A D Δ Γh Mv Ι X (.loan :: PX) (.loan :: P₀) hs
        (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
        (fun r PM CM => BC.NodeStep_m595A D Δ.toBC Γh (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
          (.mutBorrow (BC.LftVar.ofOpt r) PM CM))
  | actNode {Ι Β : BC.LftSet} {X cX Y : Value} {σX uY : BC.Ty} {SY PY : PathElems}
      {SY' LY P₀ : BC.PathElems} {hs hsY : BC.Hops_m595A} {rX : Option Lifetime} {τmp τmc : BC.Ty}
      {acc : Option Lifetime → BC.Ty → BC.Ty → Prop} :
      X.actStored = some σX → X.childAt .loan = some cX → cX.SLPathRX_m585 SY SY' →
      Read cX SY Y →
      BC.CongrLs_m595A D Δ.toBC Γh Ι cX.toBC σX (SY' ++ LY) (X.compStep_m571A :: P₀) hsY hs uY
        (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc) Β →
      (BC.Ty.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc).WellFormed D Δ.toBC →
      Env.DescG_m602A D Δ Γh Mv (Value.alphaAt Γh Ι cX SY) Y PY LY hsY uY acc →
      Env.DescG_m602A D Δ Γh Mv Ι X (.loan :: (SY ++ PY)) (.loan :: P₀) hs
        (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
        (fun r PM CM => BC.NodeStep_m595A D Δ.toBC Γh (.mutBorrow (BC.LftVar.ofOpt rX) τmp τmc)
          (.mutBorrow (BC.LftVar.ofOpt r) PM CM) ∧ acc r PM CM)
  | foldLeaf {Ι : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
      {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {j k : Nat}
      {τj : BC.Ty} {Pa : BC.PathElems} {hs : BC.Hops_m595A} {rK : Option Lifetime}
      {τmp τmc : BC.Ty} {f : Value} {Q : PathElems} :
      τs[j]? = some τj → BC.Ty.AtLs_m595A τj Pa hs (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc) →
      (BC.Ty.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc).WellFormed D Δ.toBC →
      BC.CovHs_m595A D ((T, j, Pa) :: hs) →
      vs[k]? = some f → f.LoanSpineAlong false Q → Read f Q Mv →
      Env.DescG_m602A D Δ Γh Mv Ι (.adt T n false (some (αs, θ)) τs vs ηs none φ) (.field k :: Q)
        [] ((T, j, Pa) :: hs) (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
        (fun r PM CM => BC.NodeStep_m595A D Δ.toBC Γh (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
            (.mutBorrow (BC.LftVar.ofOpt r) PM CM) ∧
          ∀ τj', BC.Ty.ReplLs_m595A τj Pa hs (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
              (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τj' →
            Env.FoldLeafAcc_m602A D Δ Γh Ι Mv T n αs τs ηs j k τj' f Q
              (.mutBorrow (BC.LftVar.ofOpt r) PM CM))
  | foldNode {Ι : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
      {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {j k : Nat}
      {τj uY : BC.Ty} {Pa LY : BC.PathElems} {hs hsY : BC.Hops_m595A} {rK : Option Lifetime}
      {τmp τmc : BC.Ty} {f Y : Value} {P PY : PathElems}
      {acc : Option Lifetime → BC.Ty → BC.Ty → Prop} :
      τs[j]? = some τj → BC.Ty.AtLs_m595A τj Pa hs (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc) →
      (BC.Ty.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc).WellFormed D Δ.toBC →
      BC.CovHs_m595A D ((T, j, Pa) :: hs) →
      vs[k]? = some f → f.LoanSpineAlong false P → Read f P Y →
      Env.DescG_m602A D Δ Γh Mv (Value.alphaAt Γh Ι f P) Y PY LY hsY uY acc →
      Env.DescG_m602A D Δ Γh Mv Ι (.adt T n false (some (αs, θ)) τs vs ηs none φ)
        (.field k :: (P ++ PY)) [] ((T, j, Pa) :: hs) (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
        (fun r PM CM => BC.NodeStep_m595A D Δ.toBC Γh (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
            (.mutBorrow (BC.LftVar.ofOpt r) PM CM) ∧
          BC.Compat D uY (.mutBorrow (BC.LftVar.ofOpt r) PM CM) ∧
          (∀ τj', BC.Ty.ReplLs_m595A τj Pa hs (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc)
              (.mutBorrow (BC.LftVar.ofOpt r) PM CM) τj' →
            ∀ Y', BC.Ty.ReplLs_m595A Y.toBC LY hsY uY (.mutBorrow (BC.LftVar.ofOpt r) PM CM)
              Y'.toBC →
            ∀ f', Write f P Y' f' → ∀ T_d, D.HasTypeDecl T T_d →
              ∀ (hk' : k < (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some)).length),
                BC.Subtype D Δ.toBC Γh Ι f'.toBC
                  (T_d.fieldTypesExists n αs (τs.set j τj') (ηs.map some))[k]) ∧
          acc r PM CM)

namespace Env.DescG_m602A

variable {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx} {Mv : Value}

/-- The stale image of the top level is a well-formed node read in the level's header at its
    multi-hop location. -/
theorem top {Ι : BC.LftSet} {X : Value} {PX : PathElems} {LX : BC.PathElems}
    {hsX : BC.Hops_m595A} {uX : BC.Ty} {acc : Option Lifetime → BC.Ty → BC.Ty → Prop}
    (h : Env.DescG_m602A D Δ Γh Mv Ι X PX LX hsX uX acc) :
    uX.WellFormed D Δ.toBC ∧ BC.Ty.AtLs_m595A X.toBC LX hsX uX := by
  cases h with
  | actLeaf hs _ _ hc hw =>
      exact ⟨hw, Value.atLs_toBC_of_comp_m602A hs (Value.atLs_comp_of_stored_m602A hs hc.readT)⟩
  | actNode hs _ _ _ hc hw _ =>
      exact ⟨hw, Value.atLs_toBC_of_comp_m602A hs (Value.atLs_comp_of_stored_m602A hs hc.readT)⟩
  | foldLeaf hj hat hw _ _ _ _ =>
      refine ⟨hw, ?_⟩
      rw [Value.toBC_adt_folded_m460A]
      exact .hop .nil hj hat
  | foldNode hj hat hw _ _ _ _ _ =>
      refine ⟨hw, ?_⟩
      rw [Value.toBC_adt_folded_m460A]
      exact .hop .nil hj hat

/-- **The general chain, built top-down once `t_M` is chosen** (round m602A): from the levels'
    descents, what they owe (`acc`) and the top's compatibility with `t_M`, a
    `Env.DrChainG2_m595A` chain (ACT leaf / node, FOLD leaf as `foldNorm` or `foldLeaf`, FOLD node);
    the compatibility of every level below an ACT level is derived (leaf + `BC.Compat.trans`). -/
theorem toChain (hD : D.WellFormed) {r : Option Lifetime} {PM CM : BC.Ty} :
    ∀ {Ι : BC.LftSet} {X : Value} {PX : PathElems} {LX : BC.PathElems} {hsX : BC.Hops_m595A}
      {uX : BC.Ty} {acc : Option Lifetime → BC.Ty → BC.Ty → Prop},
      Env.DescG_m602A D Δ Γh Mv Ι X PX LX hsX uX acc → acc r PM CM →
      BC.Compat D uX (.mutBorrow (BC.LftVar.ofOpt r) PM CM) →
      ∃ X', Env.DrChainG2_m595A D Δ Γh Mv r PM CM Ι X X' PX LX hsX uX := by
  intro Ι X PX LX hsX uX acc h
  induction h with
  | actLeaf hs hc hSX hcg _ =>
      intro hns hcomp
      obtain ⟨τ', hrep⟩ := (Value.atLs_comp_of_stored_m602A hs hcg.readT).replace_exists
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM)
      exact ⟨_, .actLeaf hs hc hSX hcg hns hcomp hrep⟩
  | actNode hs hc hSY hrY hcg _ hY ih =>
      intro hacc hcomp
      obtain ⟨hns, hacc'⟩ := hacc
      obtain ⟨hwY, -⟩ := hY.top
      have hcY : BC.Compat D _ (.mutBorrow (BC.LftVar.ofOpt r) PM CM) :=
        BC.Compat.trans (BC.Subtype.toCompat hD hcg.leaf.toSubtype hwY) hcomp
      obtain ⟨Y', hchY⟩ := ih hacc' hcY
      obtain ⟨τ', hrep⟩ := (Value.atLs_comp_of_stored_m602A hs hcg.readT).replace_exists
        (.mutBorrow (BC.LftVar.ofOpt r) PM CM)
      exact ⟨_, .actNode hs hc hSY hrY hcg hns hcomp hrep hchY⟩
  | foldLeaf hj hat _ hcov hf hQ hrM =>
      intro hacc hcomp
      obtain ⟨hns, hacc'⟩ := hacc
      obtain ⟨τj', hrep⟩ := hat.replace_exists (.mutBorrow (BC.LftVar.ofOpt r) PM CM)
      rcases hacc' τj' hrep with hnorm | ⟨Q', Α', hsQ, hdat⟩
      · exact ⟨_, .foldNorm hj hrep hcov hns hcomp hf hQ hrM hnorm⟩
      · exact ⟨_, .foldLeaf (Α' := Α') hj hrep hcov hns hcomp hf hsQ hrM hdat⟩
  | foldNode hj hat _ hcov hf hP hrY _ ih =>
      intro hacc hcomp
      obtain ⟨hns, hcY, hfacc, hacc'⟩ := hacc
      obtain ⟨Y', hchY⟩ := ih hacc' hcY
      obtain ⟨τj', hrep⟩ := hat.replace_exists (.mutBorrow (BC.LftVar.ofOpt r) PM CM)
      exact ⟨_, .foldNode hj hrep hcov hns hcomp hf hP hrY (hfacc τj' hrep _ hchY.view) hchY⟩

end Env.DescG_m602A

/-- Proof-only (round m602A): **the subject below `X` through general levels, with the re-head
    location CHOSEN at every fold level** — ACT levels (content reaching `Mv` or the next level along
    an `SLPathRX` path) and FOLD levels (a mutable borrow `u_K` at a covariant non-call multi-hop
    location `(T, j, Pa) :: hs` of the header chosen; the field `k` reaching `Mv` or the next level
    along a loan spine). -/
inductive Value.LevelsG_m602A (D : BC.DeclCtx) (Mv : Value) : Value → PathElems → Prop
  | actLeaf {X cX : Value} {σX : BC.Ty} {PX : PathElems} {PX' : BC.PathElems} :
      X.actStored = some σX → X.childAt .loan = some cX → cX.SLPathRX_m585 PX PX' →
      Read cX PX Mv → Value.LevelsG_m602A D Mv X (.loan :: PX)
  | actNode {X cX Y : Value} {σX : BC.Ty} {SY PY : PathElems} {SY' : BC.PathElems} :
      X.actStored = some σX → X.childAt .loan = some cX → cX.SLPathRX_m585 SY SY' →
      Read cX SY Y → Value.LevelsG_m602A D Mv Y PY →
      Value.LevelsG_m602A D Mv X (.loan :: (SY ++ PY))
  | foldLeaf {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
      {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {j k : Nat}
      {τj : BC.Ty} {Pa : BC.PathElems} {hs : BC.Hops_m595A} {rK : Option Lifetime}
      {τmp τmc : BC.Ty} {f : Value} {Q : PathElems} :
      τs[j]? = some τj → BC.Ty.AtLs_m595A τj Pa hs (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc) →
      BC.CovHs_m595A D ((T, j, Pa) :: hs) →
      vs[k]? = some f → f.LoanSpineAlong false Q → Read f Q Mv →
      Value.LevelsG_m602A D Mv (.adt T n false (some (αs, θ)) τs vs ηs none φ) (.field k :: Q)
  | foldNode {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
      {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {j k : Nat}
      {τj : BC.Ty} {Pa : BC.PathElems} {hs : BC.Hops_m595A} {rK : Option Lifetime}
      {τmp τmc : BC.Ty} {f Y : Value} {P PY : PathElems} :
      τs[j]? = some τj → BC.Ty.AtLs_m595A τj Pa hs (.mutBorrow (BC.LftVar.ofOpt rK) τmp τmc) →
      BC.CovHs_m595A D ((T, j, Pa) :: hs) →
      vs[k]? = some f → f.LoanSpineAlong false P → Read f P Y → Value.LevelsG_m602A D Mv Y PY →
      Value.LevelsG_m602A D Mv (.adt T n false (some (αs, θ)) τs vs ηs none φ)
        (.field k :: (P ++ PY))

/-- Proof-only (round m602A): **the bottom-up descent through general levels STOPS** at an ACT level
    `X` below which it succeeded: the congruent multi-hop descent (`BC.SubtypeTF.congrLsDesc_m602A`)
    of `X`'s stored typing to `Mv` (leaf) or to the next level's stale image (node) stops
    (`BC.CongrLsStop_m602A`) or reaches it at no mutable borrow behind `compStep`; or it stops
    further down (below an ACT or a FOLD level). FOLD levels never stop (their location is chosen). -/
inductive Env.DescStopG_m602A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Mv : Value) :
    BC.LftSet → Value → PathElems → Prop
  | actLeaf {Ι : BC.LftSet} {X cX : Value} {σX : BC.Ty} {PX : PathElems} {PX' : BC.PathElems} :
      X.actStored = some σX → X.childAt .loan = some cX → cX.SLPathRX_m585 PX PX' →
      Read cX PX Mv →
      (BC.CongrLsStop_m602A D Δ.toBC Γh Ι cX.toBC σX PX' [] Mv.toBC ∨
        ∃ (Pt : BC.PathElems) (hsT : BC.Hops_m595A) (t : BC.Ty) (Β : BC.LftSet),
          BC.CongrLs_m595A D Δ.toBC Γh Ι cX.toBC σX PX' Pt [] hsT Mv.toBC t Β ∧
          ¬ BC.MBAt_m602A X.compStep_m571A Pt t) →
      Env.DescStopG_m602A D Δ Γh Mv Ι X (.loan :: PX)
  | actNode {Ι : BC.LftSet} {X cX Y : Value} {σX uY : BC.Ty} {SY PY : PathElems}
      {SY' LY : BC.PathElems} {hsY : BC.Hops_m595A} {acc : Option Lifetime → BC.Ty → BC.Ty → Prop} :
      X.actStored = some σX → X.childAt .loan = some cX → cX.SLPathRX_m585 SY SY' →
      Read cX SY Y → Env.DescG_m602A D Δ Γh Mv (Value.alphaAt Γh Ι cX SY) Y PY LY hsY uY acc →
      (BC.CongrLsStop_m602A D Δ.toBC Γh Ι cX.toBC σX (SY' ++ LY) hsY uY ∨
        ∃ (Pt : BC.PathElems) (hsT : BC.Hops_m595A) (t : BC.Ty) (Β : BC.LftSet),
          BC.CongrLs_m595A D Δ.toBC Γh Ι cX.toBC σX (SY' ++ LY) Pt hsY hsT uY t Β ∧
          ¬ BC.MBAt_m602A X.compStep_m571A Pt t) →
      Env.DescStopG_m602A D Δ Γh Mv Ι X (.loan :: (SY ++ PY))
  | actDeeper {Ι : BC.LftSet} {X cX Y : Value} {σX : BC.Ty} {SY PY : PathElems}
      {SY' : BC.PathElems} :
      X.actStored = some σX → X.childAt .loan = some cX → cX.SLPathRX_m585 SY SY' →
      Read cX SY Y → Env.DescStopG_m602A D Δ Γh Mv (Value.alphaAt Γh Ι cX SY) Y PY →
      Env.DescStopG_m602A D Δ Γh Mv Ι X (.loan :: (SY ++ PY))
  | foldDeeper {Ι : BC.LftSet} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
      {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat}
      {f Y : Value} {P PY : PathElems} :
      vs[k]? = some f → f.LoanSpineAlong false P → Read f P Y →
      Env.DescStopG_m602A D Δ Γh Mv (Value.alphaAt Γh Ι f P) Y PY →
      Env.DescStopG_m602A D Δ Γh Mv Ι (.adt T n false (some (αs, θ)) τs vs ηs none φ)
        (.field k :: (P ++ PY))

/-- **The bottom-up descent through general levels** (round m602A): from the levels' structure with
    the fold re-head locations chosen and the top level's well-formedness at its index, the
    multi-hop congruent descents of every ACT level succeed (`Env.DescG_m602A`) or one stops
    (`Env.DescStopG_m602A`). -/
theorem Env.descG_m602A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx} {Mv : Value}
    (hD : D.WellFormed) {X : Value} {PX : PathElems} (hlev : Value.LevelsG_m602A D Mv X PX) :
    ∀ {Ι : BC.LftSet} {ad : Bool}, X.WellFormed D Δ Γh Ι ad →
      (∃ (LX : BC.PathElems) (hsX : BC.Hops_m595A) (uX : BC.Ty)
          (acc : Option Lifetime → BC.Ty → BC.Ty → Prop),
        Env.DescG_m602A D Δ Γh Mv Ι X PX LX hsX uX acc) ∨
        Env.DescStopG_m602A D Δ Γh Mv Ι X PX := by
  induction hlev with
  | @actLeaf X cX σX PX PX' hs hc hSX hrM =>
      intro Ι ad hwf
      obtain ⟨-, -, hσwf, hty⟩ := Value.comp_facts_m571A hs hc hwf
      have hwfc := Value.actStored_wellFormed hs hc hwf
      have hcwf : cX.toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
      rcases BC.SubtypeTF.congrLsDesc_m602A hD (.x (hSX.read_toBC hrM)) hcwf
          (hty.toTransFree hD hcwf) with ⟨Pt, hsT, t, Β, hcg⟩ | hstop
      · by_cases hok : BC.MBAt_m602A X.compStep_m571A Pt t
        · obtain ⟨P₀, rX, τmp, τmc, rfl, rfl⟩ := hok
          exact .inl ⟨_, _, _, _, .actLeaf hs hc hSX hcg (hcg.readT.wellFormed hσwf)⟩
        · exact .inr (.actLeaf hs hc hSX hrM (.inr ⟨Pt, hsT, t, Β, hcg, hok⟩))
      · exact .inr (.actLeaf hs hc hSX hrM (.inl hstop))
  | @actNode X cX Y σX SY PY SY' hs hc hSY hrY _ ih =>
      intro Ι ad hwf
      obtain ⟨-, -, hσwf, hty⟩ := Value.comp_facts_m571A hs hc hwf
      have hwfc := Value.actStored_wellFormed hs hc hwf
      have hcwf : cX.toBC.WellFormed D Δ.toBC := (hwfc.weak hD).toBCWF
      have hwfY := Value.WellFormed.read_at_spine hrY hwfc
        (Value.LoanSpineAlong.foldedSpine SY hSY.loanSpine)
      rcases ih hwfY with ⟨LY, hsY, uY, acc, hY⟩ | hY
      swap
      · exact .inr (.actDeeper hs hc hSY hrY hY)
      rcases BC.SubtypeTF.congrLsDesc_m602A hD
          (BC.Ty.AtLs_m595A.prepend_m602A (hSY.read_toBC hrY) hY.top.2) hcwf
          (hty.toTransFree hD hcwf) with ⟨Pt, hsT, t, Β, hcg⟩ | hstop
      · by_cases hok : BC.MBAt_m602A X.compStep_m571A Pt t
        · obtain ⟨P₀, rX, τmp, τmc, rfl, rfl⟩ := hok
          exact .inl ⟨_, _, _, _, .actNode hs hc hSY hrY hcg (hcg.readT.wellFormed hσwf) hY⟩
        · exact .inr (.actNode hs hc hSY hrY hY (.inr ⟨Pt, hsT, t, Β, hcg, hok⟩))
      · exact .inr (.actNode hs hc hSY hrY hY (.inl hstop))
  | foldLeaf hj hat hcov hf hQ hrM =>
      intro Ι ad hwf
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hτwf⟩ := hwf
      exact .inl ⟨_, _, _, _, .foldLeaf hj hat (hat.wellFormed (hτwf _ (List.mem_of_getElem? hj)))
        hcov hf hQ hrM⟩
  | foldNode hj hat hcov hf hP hrY _ ih =>
      intro Ι ad hwf
      obtain ⟨hkv, hfk⟩ := List.getElem?_eq_some_iff.mp hf
      obtain ⟨hwff, -⟩ := hwf.foldedField hkv
      rw [hfk] at hwff
      have hwfY := Value.WellFormed.read_at_spine hrY hwff (Value.LoanSpineAlong.foldedSpine _ hP)
      obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hτwf⟩ := hwf
      rcases ih hwfY with ⟨LY, hsY, uY, acc, hY⟩ | hY
      · exact .inl ⟨_, _, _, _, .foldNode hj hat (hat.wellFormed (hτwf _ (List.mem_of_getElem? hj)))
          hcov hf hP hrY hY⟩
      · exact .inr (.foldDeeper hf hP hrY hY)

/-- Proof-only (round m602A): **what is left of the (Reached) class through GENERAL levels** (ACT and
    FOLD levels, multi-hop locations; `V` itself may be a fold): for every structural chain below
    `V` (`Env.DescG_m602A`, its stale image `uV` at `(LV, hsV)`) — for every choice of the fold
    levels' re-head locations (`Value.LevelsG_m602A`) such a chain exists or an ACT level's descent
    stops (`Env.DescStopG_m602A`) —, the container's multi-hop descent of `V.toBC ≤ t` to `uV`
    reaches it or stops (`BC.CongrLsStop_m602A`), and for every congruent multi-hop
    decomposition of the container's image `V.toBC ≤ t` down to `uV` (target node `tV` at `Β`), and
    EVERY mutable-borrow type `t_M = &r mut (PM | CM)` below `tV` at `Β` (well formed, valid; its
    region dead, or below the subject's view with `t_M`'s lifetimes among `t`'s — then dead by the
    container's goodness), either some level's debt at `t_M` fails (a node step — NF-IMG at that
    level —, the compatibility of the level below a fold level, a fold level's acceptance of the
    re-chosen next level / of the normed or `⊥`-wrapped subject by the re-headed field type) or the
    leaf fails (the subject forgettable at no index and its normed form not below `t_M` at `∅`).
    (`t_M := tV` is m597A's choice; any `t_M ≤ tV` re-checks the container by the one-sided rebuild.) -/
def Env.ReachedLeftG_m602A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Ι : BC.LftSet)
    (V : Value) (PV : PathElems) (t : BC.Ty) (Α' : BC.LftSet) (a : Lifetime) (Mv : Value) :
    Prop :=
  (Value.LevelsG_m602A D Mv V PV →
    (∃ (LV : BC.PathElems) (hsV : BC.Hops_m595A) (uV : BC.Ty)
        (acc : Option Lifetime → BC.Ty → BC.Ty → Prop),
      Env.DescG_m602A D Δ Γh Mv Ι V PV LV hsV uV acc) ∨
      Env.DescStopG_m602A D Δ Γh Mv Ι V PV) ∧
  ∀ (LV : BC.PathElems) (hsV : BC.Hops_m595A) (uV : BC.Ty)
    (acc : Option Lifetime → BC.Ty → BC.Ty → Prop),
    Env.DescG_m602A D Δ Γh Mv Ι V PV LV hsV uV acc →
    ((∃ (Pt : BC.PathElems) (hsT : BC.Hops_m595A) (tV : BC.Ty) (Β : BC.LftSet),
        BC.CongrLs_m595A D Δ.toBC Γh Α' V.toBC t LV Pt hsV hsT uV tV Β) ∨
      BC.CongrLsStop_m602A D Δ.toBC Γh Α' V.toBC t LV hsV uV) ∧
    ∀ (Pt : BC.PathElems) (hsT : BC.Hops_m595A) (tV : BC.Ty) (Β : BC.LftSet),
      BC.CongrLs_m595A D Δ.toBC Γh Α' V.toBC t LV Pt hsV hsT uV tV Β →
      ∀ (r : Option Lifetime) (PM CM : BC.Ty),
        (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).WellFormed D Δ.toBC →
        (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).ValidLifetimes Γh →
        BC.SubtypeTF D Δ.toBC Γh Β (.mutBorrow (BC.LftVar.ofOpt r) PM CM) tV →
        (BC.LftDead Γh r ∨ (BC.LftLe Γh r (some a) ∧
          (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).lifetimes ⊆ t.lifetimes)) →
        ¬ (acc r PM CM ∧
          ((∃ Α₁, BC.Forgettable D Δ.toBC Γh Α₁ false Mv.toBC) ∨
            BC.SubtypeTF D Δ.toBC Γh ∅ Mv.normMB_m597A.toBC
              (.mutBorrow (BC.LftVar.ofOpt r) PM CM)))

/-- **The general chain below any `t_M` under the container's image** (round m602A): a structural
    chain, the container's decomposition down to `uV` (target node `tV` at `Β`), a well-formed
    `t_M ≤ tV` at `Β` and the levels' debts at `t_M` give the chain (the top's compatibility with
    `t_M` from the two leaves into `tV`), and the container's re-check of the re-chosen `V'` from
    any semantic rebuild `hreb` (one-sided rebuild `BC.CongrLs_m595A.replaceS`, leaf `t_M ≤ tV`). -/
theorem Env.reachedClassGB_m602A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γh : BC.LftCtx} {Mv : Value}
    (hD : D.WellFormed) {Ι Α' Β : BC.LftSet} {V : Value} {PV : PathElems} {t uV tV : BC.Ty}
    {LV Pt : BC.PathElems} {hsV hsT : BC.Hops_m595A} {acc : Option Lifetime → BC.Ty → BC.Ty → Prop}
    {r : Option Lifetime} {PM CM : BC.Ty}
    (hdesc : Env.DescG_m602A D Δ Γh Mv Ι V PV LV hsV uV acc)
    (hcg : BC.CongrLs_m595A D Δ.toBC Γh Α' V.toBC t LV Pt hsV hsT uV tV Β)
    (htwf : t.WellFormed D Δ.toBC)
    (hmwf : (BC.Ty.mutBorrow (BC.LftVar.ofOpt r) PM CM).WellFormed D Δ.toBC)
    (hmt : BC.SubtypeTF D Δ.toBC Γh Β (.mutBorrow (BC.LftVar.ofOpt r) PM CM) tV)
    (hacc : acc r PM CM) :
    ∃ V', Env.DrChainG2_m595A D Δ Γh Mv r PM CM Ι V V' PV LV hsV uV ∧
      BC.SubtypeTF D Δ.toBC Γh Α' V'.toBC t := by
  have huw := hdesc.top.1
  have hcu : BC.Compat D uV (.mutBorrow (BC.LftVar.ofOpt r) PM CM) :=
    BC.Compat.trans (BC.Subtype.toCompat hD hcg.leaf.toSubtype huw)
      (BC.Compat.symm (BC.Subtype.toCompat hD hmt.toSubtype hmwf))
  obtain ⟨V', hch⟩ := hdesc.toChain hD hacc hcu
  exact ⟨V', hch, hcg.replaceS hmwf (hcg.readT.wellFormed htwf) hcu hmt hch.view⟩

/-! ### The two containers -/

/-- Proof-only (round m602A): **the activated container's J-ABOVE leftover, refined at the (Reached)
    clause through GENERAL levels** — `Env.JAboveLeftR_m596B` whose (Reached) clause also carries
    `Env.ReachedLeftG_m602A` (ACT and FOLD levels, any number, multi-hop locations, `V` itself a
    fold included; else DR-RUN-G2 from the container is a datum, `Env.reachedClassGB_m602A`).
    Supersedes m600A's `Env.JAboveLeftR_m600A` (removed; its single activated level is a special
    case). The ARL-none clause is `Env.JAboveLeftR_m596B`'s, verbatim. -/
def Env.JAboveLeftR_m602A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (root : Value)
    (Q : PathElems) (c : Value) (τ_s : BC.Ty) (S : PathElems) (V : Value) (PV : PathElems)
    (Mv : Value) (a : Lifetime) : Prop :=
  (∃ (t : BC.Ty) (Α' : BC.LftSet), BC.SubtypeTF D Δ.toBC Γh Α' V.toBC t ∧
    BC.SubtypeTF.DescTgt_m186B D Δ.toBC τ_s t ∧ t.lifetimes ⊆ τ_s.lifetimes ∧
    BC.LftSet.ArlBound Γh (Value.alphaAt Γh ∅ root Q) τ_s Α' ∧
    Value.SrcFiltV_m584A Γh τ_s c S Α' ∧
    (∀ N' c', Write c S N' c' → BC.SubtypeTF D Δ.toBC Γh Α' N'.toBC t →
      BC.SubtypeTF D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q) c'.toBC τ_s) ∧
    ¬ BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' V.toBC t ∧
    Env.ReachedLeftG_m602A D Δ Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) c S) V PV t Α' a
      Mv) ∨
  (∃ (R₁ R₂ : PathElems) (N : Value) (P₂ : BC.PathElems) (t : BC.Ty) (Α' : BC.LftSet),
    S = R₁ ++ R₂ ∧ c.LoanSpineAlong false R₁ ∧ Read c R₁ N ∧ N.SLPathFP R₂ P₂ ∧
    BC.PathElem.deref ∉ P₂ ∧ BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' N.toBC t ∧
    ((∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p) ∧
    (∀ N'' c'', Write c R₁ N'' c'' → BC.SubtypeTF D Δ.toBC Γh Α' N''.toBC t →
      BC.SubtypeTF D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q) c''.toBC τ_s) ∧
    (∃ Α'' : BC.LftSet, BC.Forgettable D Δ.toBC Γh Α'' false V.toBC) ∧
    ¬ Forgettable D Δ Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q) c S) false V ∧
    ∃ (α : Option Lifetime) (τp τc τf : BC.Ty) (v : Value), V = .activatedResLoan α τp τc none τf v)

/-- **Refining the activated container's (Reached) clause through general levels** (round m602A;
    supersedes m600A's `refine_m600A`, removed): at a GOOD activated container with no DR-RUN-G2
    datum on the subject's path, `Env.JAboveLeftR_m596B` is `Env.JAboveLeftR_m602A`: the levels'
    descents (`Env.descG_m602A`), the container's multi-hop descent (`BC.SubtypeTF.congrLsDesc_m602A`),
    and for a chain + a congruent image + any `t_M` below it with its debts and the leaf, the datum
    `Env.DrRunDG2A_m597A` (`Env.reachedClassGB_m602A`, `t_M` dead by the container's goodness),
    which contradicts `hnG2`. -/
theorem Env.JAboveLeftR_m596B.refine_m602A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root)) (hpa : root.PinAlong π_b.projs)
    {Q S PV : PathElems} {u c V : Value} {τ_s : BC.Ty}
    (hπ : π_b.projs = Q ++ .loan :: (S ++ PV)) (hrK : Read root Q u)
    (hs : u.actStored = some τ_s) (hc : u.childAt .loan = some c)
    (hS : c.LoanSpineAlong false S) (hrV : Read c S V)
    (hgood : ∀ y ∈ τ_s.lifetimes, ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y))
    (hJA : Env.JAboveLeftR_m596B D Δ (Env.hctx Γ₀ Ω) root Q c τ_s S V)
    (hnG2 : ¬ Env.DrG2On_m597A D Δ Γ₀ Ω root π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) :
    Env.JAboveLeftR_m602A D Δ (Env.hctx Γ₀ Ω) root Q c τ_s S V PV
      (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) a := by
  rcases hJA with ⟨t, Α', hst, htg, hT', hB, hFv, hrb, hjV⟩ | harl
  swap
  · exact .inr harl
  · have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
    have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
    have hD : D.WellFormed := hwf.declsWf
    have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    have hpQ : root.PinAlong Q := Value.PinAlong.prefix (B := .loan :: (S ++ PV)) (hπ ▸ hpa)
    have hwfu := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem)
      (Value.PinAlong.foldedSpine Q hpQ)
    have hfty : τ_s.WellFormed D Δ.toBC := Value.actStored_tyWf_m473A hs hwfu
    have hwfV := Value.WellFormed.read_at_spine hrV (Value.actStored_wellFormed hs hc hwfu)
      (Value.LoanSpineAlong.foldedSpine S hS)
    have htwf₀ := htg.1 hD hfty
    refine .inl ⟨t, Α', hst, htg, hT', hB, hFv, hrb, hjV, fun hlev => Env.descG_m602A hD hlev hwfV,
      fun LV hsV uV acc hdesc =>
        ⟨BC.SubtypeTF.congrLsDesc_m602A hD hdesc.top.2 (hwfV.weak hD).toBCWF hst, ?_⟩⟩
    intro Pt hsT tV Β hcg r PM CM hmwf hmv hmt hdl ⟨hacc, hM⟩
    obtain ⟨V', hch, hre⟩ := Env.reachedClassGB_m602A hD hdesc hcg htwf₀ hmwf hmt hacc
    have hrd : BC.LftDead (Env.hctx Γ₀ Ω) r := by
      rcases hdl with hd | ⟨hle, hsub⟩
      · exact hd
      · exact Env.drDead_m576A hgood (hsub.trans hT') (.inl hle)
    exact hnG2 (.inl ⟨Q, S, PV, u, c, V, τ_s, hπ, hrK, hs, hc, hS, hrV,
      r, PM, CM, V', LV, hsV, uV, hch, hmwf, hmv, hrd, hM,
      fun c' hw => (hrb V' c' hw hre).toSubtype⟩)

/-- Proof-only (round m602A): **the fold-field container's J-ABOVE leftover, refined at the
    (Reached) clause through GENERAL levels** — `Env.JAboveLeftF_m596B` whose (Reached) clause also
    carries `Env.ReachedLeftG_m602A` (else DR-RUN-G2 from the fold field is a datum,
    `Env.reachedClassGB_m602A`; `t_M` dead by the FIELD TYPE's goodness, the fold's existential
    lifetimes included). The ARL-none clause is `Env.JAboveLeftF_m596B`'s, verbatim. -/
def Env.JAboveLeftF_m602A (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (root : Value)
    (Q₀ : PathElems) (T : String) (n : Nat) (αs : List (Option Lifetime)) (τs : List BC.Ty)
    (ηs : List Lifetime) (k : Nat) (f : Value) (S : PathElems) (V : Value) (PV : PathElems)
    (Mv : Value) (a : Lifetime) : Prop :=
  ∃ (T_d : BC.TypeDecl), D.HasTypeDecl T T_d ∧
    ∃ hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length,
    (∃ (t : BC.Ty) (Α' : BC.LftSet), BC.SubtypeTF D Δ.toBC Γh Α' V.toBC t ∧
      BC.SubtypeTF.DescTgt_m186B D Δ.toBC (T_d.fieldTypesExists n αs τs (ηs.map some))[k] t ∧
      t.lifetimes ⊆ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes ∧
      BC.LftSet.ArlBound Γh (Value.alphaAt Γh ∅ root Q₀)
        (T_d.fieldTypesExists n αs τs (ηs.map some))[k] Α' ∧
      Value.SrcFiltV_m584A Γh (T_d.fieldTypesExists n αs τs (ηs.map some))[k] f S Α' ∧
      (∀ N' f', Write f S N' f' → BC.SubtypeTF D Δ.toBC Γh Α' N'.toBC t →
        BC.SubtypeTF D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q₀) f'.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
      ¬ BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' V.toBC t ∧
      Env.ReachedLeftG_m602A D Δ Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) f S) V PV t Α'
        a Mv) ∨
    (∃ (R₁ R₂ : PathElems) (N : Value) (P₂ : BC.PathElems) (t : BC.Ty) (Α' : BC.LftSet),
      S = R₁ ++ R₂ ∧ f.LoanSpineAlong false R₁ ∧ Read f R₁ N ∧ N.SLPathFP R₂ P₂ ∧
      BC.PathElem.deref ∉ P₂ ∧ BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α' N.toBC t ∧
      ((∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p) ∧
      (∀ N'' f'', Write f R₁ N'' f'' → BC.SubtypeTF D Δ.toBC Γh Α' N''.toBC t →
        BC.SubtypeTF D Δ.toBC Γh (Value.alphaAt Γh ∅ root Q₀) f''.toBC
          (T_d.fieldTypesExists n αs τs (ηs.map some))[k]) ∧
      (∃ Α'' : BC.LftSet, BC.Forgettable D Δ.toBC Γh Α'' false V.toBC) ∧
      ¬ Forgettable D Δ Γh (Value.alphaAt Γh (Value.alphaAt Γh ∅ root Q₀) f S) false V ∧
      ∃ (α : Option Lifetime) (τp τc τf : BC.Ty) (v : Value),
        V = .activatedResLoan α τp τc none τf v)

/-- **Refining the fold-field container's (Reached) clause through general levels** (round
    m602A, item (iii)): at an unanchored fold-field container whose FIELD TYPE has no lifetime
    `NormBad` for the subject's view (`hgoodF`; the fold's existential lifetimes are covered by
    `Env.foldPass_fieldType_not_normBad` in the pass's context), with no DR-RUN-G2 datum on the
    subject's path, `Env.JAboveLeftF_m596B` is `Env.JAboveLeftF_m602A`. -/
theorem Env.JAboveLeftF_m596B.refine_m602A {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {Ω : Env} (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value}
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root)) (hpa : root.PinAlong π_b.projs)
    {Q₀ S PV : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {k : Nat} {f V : Value}
    (hπ : π_b.projs = Q₀ ++ .field k :: (S ++ PV))
    (hrK : Read root Q₀ (.adt T n false (some (αs, θ)) τs vs ηs none φ)) (hf : vs[k]? = some f)
    (hS : f.LoanSpineAlong false S) (hrV : Read f S V)
    (hgoodF : ∀ T_d, D.HasTypeDecl T T_d →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length),
        ∀ y ∈ (T_d.fieldTypesExists n αs τs (ηs.map some))[k].lifetimes,
          ¬ BC.NormBad (Env.hctx Γ₀ Ω) a (some y))
    (hJF : Env.JAboveLeftF_m596B D Δ (Env.hctx Γ₀ Ω) root Q₀ T n αs τs ηs k f S V)
    (hnG2 : ¬ Env.DrG2On_m597A D Δ Γ₀ Ω root π_b (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w)) :
    Env.JAboveLeftF_m602A D Δ (Env.hctx Γ₀ Ω) root Q₀ T n αs τs ηs k f S V PV
      (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) a := by
  obtain ⟨T_d, hT, hk', ⟨t, Α', hst, htg, hT', hB, hFv, hrb, hjV⟩ | harl⟩ := hJF
  swap
  · exact ⟨T_d, hT, hk', .inr harl⟩
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hpQ : root.PinAlong Q₀ := Value.PinAlong.prefix (B := .field k :: (S ++ PV)) (hπ ▸ hpa)
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem)
    (Value.PinAlong.foldedSpine Q₀ hpQ)
  obtain ⟨hkv, hfk⟩ := List.getElem?_eq_some_iff.mp hf
  obtain ⟨hwff, -⟩ := hwfK.foldedField hkv
  rw [hfk] at hwff
  have hwfV := Value.WellFormed.read_at_spine hrV hwff (Value.LoanSpineAlong.foldedSpine S hS)
  have hFwf : (T_d.fieldTypesExists n αs τs (ηs.map some))[k].WellFormed D Δ.toBC := by
    obtain ⟨T_d', hT'', -, -, hlenτ, -, -, -, -, -, -, -, hτwf⟩ := hwfK
    obtain rfl := hT.unique hT''
    exact BC.TypeDecl.fieldTypesExists_wellFormed_of_args hD hT hlenτ.symm hτwf k hk'
  have htwf₀ := htg.1 hD hFwf
  refine ⟨T_d, hT, hk', .inl ⟨t, Α', hst, htg, hT', hB, hFv, hrb, hjV,
    fun hlev => Env.descG_m602A hD hlev hwfV, fun LV hsV uV acc hdesc =>
      ⟨BC.SubtypeTF.congrLsDesc_m602A hD hdesc.top.2 (hwfV.weak hD).toBCWF hst, ?_⟩⟩⟩
  intro Pt hsT tV Β hcg r PM CM hmwf hmv hmt hdl ⟨hacc, hM⟩
  obtain ⟨V', hch, hre⟩ := Env.reachedClassGB_m602A hD hdesc hcg htwf₀ hmwf hmt hacc
  have hrd : BC.LftDead (Env.hctx Γ₀ Ω) r := by
    rcases hdl with hd | ⟨hle, hsub⟩
    · exact hd
    · exact Env.drDead_m576A (hgoodF T_d hT hk') (hsub.trans hT') (.inl hle)
  refine hnG2 (.inr ⟨Q₀, S, PV, T, n, αs, θ, τs, vs, ηs, φ, k, f, V, hπ, hrK, hf, hS, hrV,
    r, PM, CM, V', LV, hsV, uV, hch, hmwf, hmv, hrd, hM, ?_⟩)
  intro f' hw T_d' hT'' hk''
  obtain rfl := hT.unique hT''
  exact (hrb V' f' hw hre).toSubtype

end BorrowCheck.LLBCA

end
