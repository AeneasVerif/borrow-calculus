module

public import BorrowCheck.BL.Typing.FragI
public import BorrowCheck.BL.Typing.Invariants

@[expose] public noncomputable section

set_option linter.unusedSectionVars false
set_option linter.concreteInstances false
set_option linter.unusedVariables false

/-! Trimming on the fragment judgements: an invariant kept by BC's rules (`Inv.Preserves`) is kept by
    `EvalStmtF` / `EvalBlockF` after trimming outcomes. At the names: the last clause of `BorrowChecksF` is free. -/

namespace BorrowCheck.BL.Inv

open BorrowCheck.BC

variable [BorrowCheck.BL.Adts] {D : DeclCtx} {Δ : TyVarCtx} {Inv : LftCtx → Env → Prop}

def TrimStmtF (D : DeclCtx) (Δ : TyVarCtx) (Inv : LftCtx → Env → Prop) (Γ : LftCtx) (Ω : Env) (s : Statement)
    (Out : Set Outcome) : Prop :=
  ∃ Out' ⊆ Out, EvalStmtF D Δ Γ Ω s Out' ∧ OutInv Inv Out'

def TrimBlockF (D : DeclCtx) (Δ : TyVarCtx) (Inv : LftCtx → Env → Prop) (Γ : LftCtx) (Ω : Env) (b : Block)
    (Out : Set Outcome) : Prop :=
  ∃ Out' ⊆ Out, EvalBlockF D Δ Γ Ω b Out' ∧ OutInv Inv Out'

theorem trimStmtF_single {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome} {r : Result} {Γ' : LftCtx}
    {Ω' : Env} (h : EvalStmtF D Δ Γ Ω s Out) (e : Out = {.state r Γ' Ω'}) (hi : Inv Γ' Ω') :
    TrimStmtF D Δ Inv Γ Ω s Out :=
  ⟨Out, subset_rfl, h, e ▸ outInv_single hi⟩

open Classical in
mutual
theorem Preserves.stmtF (H : Preserves D Δ Inv) : ∀ {Γ : LftCtx} {Ω : Env} {s : Statement} {Out : Set Outcome},
    EvalStmtF D Δ Γ Ω s Out → Inv Γ Ω → TrimStmtF D Δ Inv Γ Ω s Out
  | _, _, _, _, h@(.abort _ e), _ => ⟨_, subset_rfl, h, by subst e; intro _ _ _ h; exact h.elim⟩
  | _, _, _, _, h@(.nop _ e), hi => trimStmtF_single h e hi
  | _, _, _, _, h@(.return _ e), hi => trimStmtF_single h e hi
  | _, _, _, _, h@(.break _ e), hi => trimStmtF_single h e hi
  | _, _, _, _, h@(.continue _ e), hi => trimStmtF_single h e hi
  | _, _, _, _, h@(.assign _ hrv hp _ hc hw e), hi => trimStmtF_single h e (H.assign hrv.toBC hp.toBC hc hw hi)
  | _, _, _, _, h@(.free _ hp _ hc hw e), hi =>
    trimStmtF_single h e (H.write (by simp [Ty.ValidLifetimes, Ty.allLifetimes]) hp.toBC (.bot rfl hc) hw hi)
  | Γ, Ω, _, Out, .switch (b_other := b_other) (Out_other := Out_other) e hp hlit hcov hb hsub ho hosub, hi => by
    have ih := fun lit hlit => Preserves.blockF H (hb lit hlit) hi
    choose O hO hev hinv using ih
    have iho : ∃ Oo, Oo ⊆ Out ∧ (∀ b, b_other = some b → EvalBlockF D Δ Γ Ω b Oo) ∧ OutInv Inv Oo := by
      cases hbo : b_other with
      | none =>
        refine ⟨∅, Set.empty_subset _, fun b h => ?_, fun _ _ _ h => ?_⟩
        · cases h
        · simp at h
      | some b =>
        obtain ⟨Oo, hOo, hevo, hinvo⟩ := Preserves.blockF H (ho b hbo) hi
        exact ⟨Oo, hOo.trans (hosub b hbo), fun b' h => by cases h; exact hevo, hinvo⟩
    obtain ⟨Oo, hOo, hevo, hinvo⟩ := iho
    refine ⟨(⋃ lit, ⋃ hlit, O lit hlit) ∪ Oo, ?_, ?_, ?_⟩
    · exact Set.union_subset (Set.iUnion₂_subset fun lit hlit => (hO lit hlit).trans (hsub lit hlit)) hOo
    · exact .switch e hp hlit hcov hev (fun lit hlit => Set.subset_union_of_subset_left
        (Set.subset_iUnion₂ (s := fun lit hlit => O lit hlit) lit hlit) _)
        hevo (fun _ _ => Set.subset_union_right)
    · intro r Γ' Ω' hm
      rcases hm with hm | hm
      · rw [Set.mem_iUnion₂] at hm
        obtain ⟨lit, hlit, hm⟩ := hm
        exact hinv lit hlit r Γ' Ω' hm
      · exact hinvo r Γ' Ω' hm
  | _, _, _, _, .matchCons e hp hn hbl hb hsub, hi => by
    obtain ⟨O, hO, hev, hinv⟩ := Preserves.blockF H hb hi
    exact ⟨O, hO.trans hsub, .matchCons e hp hn hbl hev subset_rfl, hinv⟩
  | _, _, _, _, .matchAdt e hp hT hk hn hσ hw hb hsub, hi => by
    subst hσ
    have ih := fun k hk' => Preserves.blockF H (hb k hk') (H.matchAdt hp.toBC hT (hk k hk') (hw k hk') hi)
    choose O hO hev hinv using ih
    refine ⟨⋃ k, ⋃ hk, O k hk, Set.iUnion₂_subset fun k hk => (hO k hk).trans (hsub k hk), ?_, ?_⟩
    · exact .matchAdt e hp hT hk hn rfl hw hev
        (fun k hk => Set.subset_iUnion₂ (s := fun k hk => O k hk) k hk)
    · intro r Γ' Ω' hm
      rw [Set.mem_iUnion₂] at hm
      obtain ⟨k, hk, hm⟩ := hm
      exact hinv k hk r Γ' Ω' hm
  | _, _, _, _, .loop e hle hsub hv hb hout e', hi => by
    subst e'
    obtain ⟨O, hO, hev, hinv⟩ := Preserves.blockF H hb (H.loop hle hsub hv hi)
    refine ⟨{o' | ∃ o ∈ O, o.lift = some o'}, fun o' ⟨o, ho, hl⟩ => ⟨o, hO ho, hl⟩, ?_, ?_⟩
    · exact .loop e hle hsub hv hev (fun r' Γ' Ω' ho => hout r' Γ' Ω' (hO ho)) rfl
    · intro r Γ' Ω' ⟨o, ho, hl⟩
      obtain ⟨r', rfl⟩ := lift_state hl
      exact hinv r' Γ' Ω' ho
  | _, _, _, _, h@(.call _ _ _ _ hm _ hσ hαs hτs _ _ _ _ _ hΩs h0 _ hops _ hτo hp _ hc hw e), hi => by
    refine trimStmtF_single h e ?_
    subst hm hτo hσ
    have hch := chain (I := Inv _) hΩs (by rw [h0]; exact hi) (fun i hi hvi => H.op (hops i hi).toBC hvi)
    exact H.write (callOutput_valid hαs hτs _) hp.toBC hc hw (hch _ le_rfl)
  | _, _, _, _, h@(.callPtr _ hΩs hopf _ _ _ _ _ _ _ hlive hm _ _ _ hops _ hp _ hc hw e), hi => by
    refine trimStmtF_single h e ?_
    subst hm
    have hch := chain (I := Inv _) hΩs (H.op hopf.toBC hi) (fun i hi hvi => H.op (hops i hi).toBC hvi)
    exact H.write (Ty.LiveLifetimes.allValid _ hlive) hp.toBC hc hw (hch _ le_rfl)
  | _, _, _, _, .switchSymbolic e hdom ht hf hp het hbt hef hbf hsub, hi => by
    obtain ⟨Ot, hOt, hevt, hinvt⟩ := Preserves.blockF H hbt (H.expand het hi)
    obtain ⟨Of, hOf, hevf, hinvf⟩ := Preserves.blockF H hbf (H.expand hef hi)
    refine ⟨Ot ∪ Of, (Set.union_subset_union hOt hOf).trans hsub, ?_, ?_⟩
    · exact .switchSymbolic e hdom ht hf hp het hevt hef hevf subset_rfl
    · intro r Γ' Ω' hm
      rcases hm with hm | hm
      · exact hinvt r Γ' Ω' hm
      · exact hinvf r Γ' Ω' hm

theorem Preserves.blockF (H : Preserves D Δ Inv) : ∀ {Γ : LftCtx} {Ω : Env} {b : Block} {Out : Set Outcome},
    EvalBlockF D Δ Γ Ω b Out → Inv Γ Ω → TrimBlockF D Δ Inv Γ Ω b Out
  | _, _, _, _, h@(.empty _ hr e), hi => ⟨_, subset_rfl, h, by subst e; exact outInv_single (H.reorg hr.toBC hi)⟩
  | _, _, _, _, .seq (b_tail := b_tail) (Out := Os) (cont := cont) e hr hs hk hcont e', hi => by
    subst e'
    obtain ⟨Os', hOs, hevs, hinvs⟩ := Preserves.stmtF H hs (H.reorg hr.toBC hi)
    have ih : ∀ o (ho : o ∈ Os'), ∃ O : Set Outcome,
        (∀ Γo Ωo, o = .state .unit Γo Ωo → O ⊆ cont o (hOs ho) ∧ EvalBlockF D Δ Γo Ωo b_tail O ∧
          OutInv Inv O) ∧ ((∀ Γo Ωo, o ≠ .state .unit Γo Ωo) → O = {o}) := by
      intro o ho
      by_cases hu : ∃ Γo Ωo, o = .state .unit Γo Ωo
      · obtain ⟨Γo, Ωo, rfl⟩ := hu
        obtain ⟨O, hO, hev, hinv⟩ := Preserves.blockF H (hk _ (hOs ho) Γo Ωo rfl) (hinvs _ _ _ ho)
        refine ⟨O, fun Γ' Ω' e => ?_, fun hne => absurd rfl (hne Γo Ωo)⟩
        simp only [Outcome.state.injEq, true_and] at e
        obtain ⟨rfl, rfl⟩ := e
        exact ⟨hO, hev, hinv⟩
      · simp only [not_exists] at hu
        exact ⟨{o}, fun Γo Ωo e => absurd e (hu Γo Ωo), fun _ => rfl⟩
    choose cont' hcont' using ih
    refine ⟨⋃ o, ⋃ ho, cont' o ho, ?_, ?_, ?_⟩
    · refine Set.iUnion₂_subset fun o ho => ?_
      refine subset_trans ?_ (Set.subset_iUnion₂ (s := fun o ho => cont o ho) o (hOs ho))
      by_cases hu : ∃ Γo Ωo, o = .state .unit Γo Ωo
      · obtain ⟨Γo, Ωo, e⟩ := hu
        exact ((hcont' o ho).1 Γo Ωo e).1
      · simp only [not_exists] at hu
        rw [(hcont' o ho).2 hu, hcont o (hOs ho) hu]
    · exact .seq e hr hevs (fun o ho Γo Ωo eo => ((hcont' o ho).1 Γo Ωo eo).2.1)
        (fun o ho hne => (hcont' o ho).2 hne) rfl
    · intro r Γ' Ω' hm
      rw [Set.mem_iUnion₂] at hm
      obtain ⟨o, ho, hm⟩ := hm
      by_cases hu : ∃ Γo Ωo, o = .state .unit Γo Ωo
      · obtain ⟨Γo, Ωo, eo⟩ := hu
        exact ((hcont' o ho).1 Γo Ωo eo).2.2 r Γ' Ω' hm
      · simp only [not_exists] at hu
        rw [(hcont' o ho).2 hu, Set.mem_singleton_iff] at hm
        subst hm
        exact hinvs _ _ _ ho
end

end BorrowCheck.BL.Inv

namespace BorrowCheck.BC

variable [BorrowCheck.BL.Adts]

open BorrowCheck.BL.Inv

theorem evalBlockF_names {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env} {b : Block} {Out : Set Outcome}
    (h : EvalBlockF D Δ Γ Ω b Out) :
    ∃ Out' ⊆ Out, EvalBlockF D Δ Γ Ω b Out' ∧
      ∀ r Γ' Ω', .state r Γ' Ω' ∈ Out' → Ω'.bindings.map Prod.fst = Ω.bindings.map Prod.fst :=
  (preserves_names _).blockF h rfl

/-- The names clause of `BorrowChecksF` is free. -/
theorem FunDecl.FragChecks.named {D : DeclCtx} {f_d : FunDecl} {hwf : f_d.WellFormed D}
    (h : f_d.FragChecks D hwf) : f_d.BorrowChecksF D hwf := by
  obtain ⟨Out, hb, ho⟩ := h
  obtain ⟨Out', hsub, hb', hn⟩ := evalBlockF_names hb
  refine ⟨Out', hb', fun o hmem => ?_⟩
  obtain ⟨Γ', Ω', rfl, h₁, h₂, h₃⟩ := ho o (hsub hmem)
  exact ⟨Γ', Ω', rfl, h₁, h₂, h₃, hn _ _ _ hmem⟩

theorem DeclCtx.FragChecks.named {D : DeclCtx} (h : D.FragChecks) :
    ∃ hD : D.WellFormed, ∀ f f_d (hf : D.HasFunDecl f f_d), f_d.BorrowChecksF D (hD.funDecl hf) :=
  let ⟨hD, hf⟩ := h
  ⟨hD, fun f f_d hfd => (hf f f_d hfd).named⟩

end BorrowCheck.BC
