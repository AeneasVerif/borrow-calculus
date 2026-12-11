module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.UnfoldOwnView

/-!
# The promise landing of the unfolded binding at the plain unfold (round m25, w1)

The promise half of the landing of the unfolded binding (`Env.UnfoldBindingPromiseLanded`), the
twin of `Env.unfoldBindingLanded_m25`: the landing walk across the unfolded node
(`Value.StructAtD.adtIns_m25`, `Value.StructAtD.foldIns_m20` for any flags), the witnesses below
the unfolded node moved to the unfolded form (`Value.LandedAt.unfold_m25`), and the borrows off the
slot unchanged. Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### The landing walk across the unfold of a node -/

section AdtWalk

variable {T : String} {n : Nat} {c₁ c₂ : Bool} {hd₁ hd₂ : Option AdtHeader}
  {τs₁ τs₂ : List BC.Ty} {υs : List Value} {ηs₁ ηs₂ : List Lifetime} {ζ₁ ζ₂ : Option Lifetime}
  {φ₁ φ₂ : Bool}

/-- **A landing walk from an ADT is one from the ADT with the same children** (round m25;
    `Value.StructAtD.foldNode_m20` for any flags): the walk reads the same children; at a field
    step against the ADT type, the declared field type differs only in its existential lifetimes,
    which the landing walk does not read. -/
theorem Value.StructAtD.adtNode_m25 {x : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D true x τ P u)
    (hx : x = .adt T n c₁ hd₁ τs₁ υs ηs₁ ζ₁ φ₁) :
    ∃ u', Value.StructAtD D true (.adt T n c₂ hd₂ τs₂ υs ηs₂ ζ₂ φ₂) τ P u' ∧
      ∀ A, u = .bot A → ∃ A', u' = .bot A' := by
  induction h with
  | nil => exact ⟨_, .nil, fun A hA => ⟨A, hA⟩⟩
  | @tyIte v s τ₀ τ₁ A₀ A₁ P hlt _ _ ih₀ ih₁ =>
      subst hx
      obtain ⟨u₀, hu₀, hb₀⟩ := ih₀ rfl
      obtain ⟨u₁, hu₁, hb₁⟩ := ih₁ rfl
      obtain ⟨B₀, rfl⟩ := hb₀ A₀ rfl
      obtain ⟨B₁, rfl⟩ := hb₁ A₁ rfl
      exact ⟨_, .tyIte hlt hu₀ hu₁, fun A hA => ⟨B₀, rfl⟩⟩
  | botBelow hlt => exact ⟨_, .botBelow hlt, fun A hA => ⟨A, hA⟩⟩
  | tyMutLoan hlt _ ih =>
      obtain ⟨u', hu', hb⟩ := ih hx
      exact ⟨u', .tyMutLoan hlt hu', hb⟩
  | tyShrLoan hlt _ ih =>
      obtain ⟨u', hu', hb⟩ := ih hx
      exact ⟨u', .tyShrLoan hlt hu', hb⟩
  | tyMutLoanE _ ih =>
      obtain ⟨u', hu', hb⟩ := ih hx
      exact ⟨u', .tyMutLoanE hu', hb⟩
  | tyShrLoanE _ ih =>
      obtain ⟨u', hu', hb⟩ := ih hx
      exact ⟨u', .tyShrLoanE hu', hb⟩
  | tyResLoan hlt _ _ ih =>
      obtain ⟨u', hu', hb⟩ := ih hx
      exact ⟨u', .tyResLoan hlt (by simp [Value.HoldsLiveRes]) hu', hb⟩
  | resLoanCur => cases hx
  | ite => cases hx
  | vIte => cases hx
  | vLoan hl =>
      subst hx
      simp [Value.childAt] at hl
  | box => cases hx
  | mutBorrow => cases hx
  | resBorrow => cases hx
  | tuple => cases hx
  | cons hwk hυ h' _ =>
      cases hx
      exact ⟨_, .cons hwk hυ h', fun A hA => ⟨A, hA⟩⟩
  | variants hltV hnV hwk hυ h' _ =>
      cases hx
      exact ⟨_, .variants hltV hnV hwk hυ h', fun A hA => ⟨A, hA⟩⟩
  | vField => cases hx
  | @adt T₀ n₀ c₀ h₀ τs₀ vs ηs ζ₀ φ₀ T_d αsT τsT k w τk u P hT hwk hτk hst _ =>
      cases hx
      obtain ⟨τk', hτk', he⟩ := BC.TypeDecl.fieldTypesExists_lftErase_m20 T_d n (αs' := αsT)
        _ (if c₂ then [] else ηs₂.map some) rfl hτk
      obtain ⟨u', hu', he'⟩ := hst.lftErase_m20 he
      refine ⟨u', .adt hT hwk hτk' hu', fun A hA => ?_⟩
      subst hA
      cases u' with
      | bot A' => exact ⟨A', rfl⟩
      | _ => simp [BC.Ty.lftErase_m20] at he'

/-- **A landing walk through an ADT node is one through the ADT with the same children** written
    in its place (round m25; `Value.StructAtD.foldIns_m20` for any flags, used at the unfold). -/
theorem Value.StructAtD.adtIns_m25 {x : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D true x τ P u) :
    ∀ {W Y : PathElems} {x' : Value}, P = W ++ Y →
      Read x W (.adt T n c₁ hd₁ τs₁ υs ηs₁ ζ₁ φ₁) →
      Write x W (.adt T n c₂ hd₂ τs₂ υs ηs₂ ζ₂ φ₂) x' →
      ∃ u', Value.StructAtD D true x' τ P u' ∧ ∀ A, u = .bot A → ∃ A', u' = .bot A' := by
  induction h with
  | nil =>
      intro W Y x' hP hr hw
      exact ⟨_, .nil, fun A hA => ⟨A, hA⟩⟩
  | @tyIte v s τ₀ τ₁ A₀ A₁ P hlt h₀ h₁ ih₀ ih₁ =>
      intro W Y x' hP hr hw
      cases W with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          rw [Write.nil_eq_tuD hw]
          exact Value.StructAtD.adtNode_m25 (c₁ := c₁) (hd₁ := hd₁) (τs₁ := τs₁) (ηs₁ := ηs₁)
            (ζ₁ := ζ₁) (φ₁ := φ₁) (.tyIte hlt h₀ h₁) rfl
      | cons e W =>
          obtain ⟨u₀, hu₀, hb₀⟩ := ih₀ hP hr hw
          obtain ⟨u₁, hu₁, hb₁⟩ := ih₁ hP hr hw
          obtain ⟨B₀, rfl⟩ := hb₀ A₀ rfl
          obtain ⟨B₁, rfl⟩ := hb₁ A₁ rfl
          exact ⟨_, .tyIte hlt hu₀ hu₁, fun A hA => ⟨B₀, rfl⟩⟩
  | botBelow hlt =>
      intro W Y x' hP hr hw
      exact ⟨_, .botBelow hlt, fun A hA => ⟨A, hA⟩⟩
  | tyMutLoan hlt h' ih =>
      intro W Y x' hP hr hw
      obtain ⟨u', hu', hb⟩ := ih hP hr hw
      exact ⟨u', .tyMutLoan hlt hu', hb⟩
  | tyShrLoan hlt h' ih =>
      intro W Y x' hP hr hw
      obtain ⟨u', hu', hb⟩ := ih hP hr hw
      exact ⟨u', .tyShrLoan hlt hu', hb⟩
  | tyMutLoanE h' ih =>
      intro W Y x' hP hr hw
      obtain ⟨u', hu', hb⟩ := ih hP hr hw
      exact ⟨u', .tyMutLoanE hu', hb⟩
  | tyShrLoanE h' ih =>
      intro W Y x' hP hr hw
      obtain ⟨u', hu', hb⟩ := ih hP hr hw
      exact ⟨u', .tyShrLoanE hu', hb⟩
  | tyResLoan hlt hres h' ih =>
      intro W Y x' hP hr hw
      obtain ⟨u', hu', hb⟩ := ih hP hr hw
      cases W with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          rw [Write.nil_eq_tuD hw] at hu' ⊢
          exact ⟨u', .tyResLoan hlt (by simp [Value.HoldsLiveRes]) hu', hb⟩
      | cons e W =>
          exact ⟨u', .tyResLoan hlt
            ((Write.headKept_tuD (lt := true) hw fun h n hn => by
              simp [Value.HoldsLiveRes] at h) hlt hres) hu', hb⟩
  | @resLoanCur ℓ₁ α₀ α₁ τp w vis₁ β₀ β₁ τf τs₁ α' τ_p τ_c β' τ_f u P hlt h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .resLoanCur hlt hu', hb⟩
  | @ite s b w τ_i_0 τ' τ₀ τ₁ u P h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .ite hu', hb⟩
  | @vIte s b w τ_i_0 τ' τ u P h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .vIte hu', hb⟩
  | @vLoan v₀ w τ u P hl hsp hres h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp [Value.childAt] at hl
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          rw [hl] at hc hc₀
          cases hc
          cases hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .vLoan (Value.childAt_setChildTuD_self hl)
            (fun hlt => Value.foldedSpineAlong_loan_setChildTuD (hsp hlt))
            (fun h₁ => hres (Value.isLiveRes_setChildTuD.mp h₁)) hu', hb⟩
  | @box w τ u P h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .box hu', hb⟩
  | @mutBorrow ℓ₁ α₀ α₁ τp0 τp w β τ_p τ_c u P h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .mutBorrow hu', hb⟩
  | @resBorrow ℓ₁ α₀ α₁ τp0 τp w α' τ_c β τ_f u P hlt h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .resBorrow hlt hu', hb⟩
  | @tuple ws τsC i w τ u P hwi hτ h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc hc₀
          rw [hwi] at hc hc₀
          cases hc
          cases hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .tuple (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwi).1) hτ hu',
            hb⟩
  | @cons T₀ n₀ cn hd₀ τs₀ vs ηs ζ₀ φ₀ τsC υsC k w υ u P hwk hυ h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          rw [Write.nil_eq_tuD hw]
          exact Value.StructAtD.adtNode_m25 (c₁ := c₁) (hd₁ := hd₁) (τs₁ := τs₁) (ηs₁ := ηs₁)
            (ζ₁ := ζ₁) (φ₁ := φ₁) (.cons hwk hυ h') rfl
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc hc₀
          rw [hwk] at hc hc₀
          cases hc
          cases hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .cons (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ hu',
            hb⟩
  | @variants T₀ n₀ cn hd₀ τs₀ vs ηs ζ₀ φ₀ τsC Vv υsC k w υ u P hltV hnV hwk hυ h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          rw [Write.nil_eq_tuD hw]
          exact Value.StructAtD.adtNode_m25 (c₁ := c₁) (hd₁ := hd₁) (τs₁ := τs₁) (ηs₁ := ηs₁)
            (ζ₁ := ζ₁) (φ₁ := φ₁) (.variants hltV hnV hwk hυ h') rfl
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc hc₀
          rw [hwk] at hc hc₀
          cases hc
          cases hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .variants hltV hnV (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ hu',
            hb⟩
  | @vField T₀ n₀ τsF vs VF τF k w υ u P hltV hwk hυ h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil => cases Read.det hr (.base rfl rfl)
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc hc₀
          rw [hwk] at hc hc₀
          cases hc
          cases hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .vField hltV (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ hu',
            hb⟩
  | @adt T₀ n₀ cn hd₀ τs₀ vs ηs ζ₀ φ₀ T_d αsT τsT k w τ u P hT hwk hτ h' ih =>
      intro W Y x' hP hr hw
      cases W with
      | nil =>
          cases Read.det hr (.base rfl rfl)
          rw [Write.nil_eq_tuD hw]
          exact Value.StructAtD.adtNode_m25 (c₁ := c₁) (hd₁ := hd₁) (τs₁ := τs₁) (ηs₁ := ηs₁)
            (ζ₁ := ζ₁) (φ₁ := φ₁) (.adt hT hwk hτ h') rfl
      | cons e W =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc hc₀
          rw [hwk] at hc hc₀
          cases hc
          cases hc₀
          obtain ⟨u', hu', hb⟩ := ih hP hr' hw'
          exact ⟨u', .adt hT (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hτ hu',
            hb⟩

end AdtWalk


/-! ### Promise witnesses -/

/-- A landing of the content's subject gives the promise landing. -/
theorem Value.PromiseLanded.of_landedAt_m25 {E : Env} {root w : Value} {S X : PathElems}
    {τ_p : BC.Ty} {a : Lifetime} (hrw : Read root (S ++ [.deref]) w) (h : w.LandedAt D E X a) :
    Value.PromiseLanded D E root S w τ_p X a := by
  rcases h with hns | hbb | harl | hfc
  · exact .inr (.inl hns)
  · exact .inr (.inr (.inl hbb))
  · exact .inr (.inr (.inr (.inl harl)))
  · exact .inr (.inr (.inr (.inr (by simpa [List.append_assoc] using hfc.under_m18 hrw))))

/-- The hiding chain of a hiding fold of the unfolded binding survives the unfold (as in
    `Env.LoansLanded.of_unfold`). -/
theorem Value.InsideFoldedHidingChainAlong.unfoldChain_m25 {Ω Ω' : Env} {γs : List Lifetime}
    {i : Nat} {r : Value} {P : PathElems} {α₀ : Lifetime} (hl' : Ω'.lookup i = some r)
    (hnd : Ω.hidden.Nodup) (hfU : (γs, none) ∈ Ω.folds)
    (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ Ω'.hidden ∨ a ∈ γs)
    (h : r.InsideFoldedHidingChainAlong Ω P α₀) : r.InsideFoldedHidingChainAlong Ω' P α₀ := by
  obtain ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, hη⟩ := h
  refine ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hrQ, ?_⟩
  rcases hη with hη | ⟨η, hm, hch⟩
  · exact .inl hη
  · refine .inr ⟨η, hm, ?_⟩
    have hηH : η ∈ Ω'.hidden :=
      EnvRead.hidden_subset (π := ⟨i, Q⟩) (.base hl' hrQ) η (by simp [Value.hidden, hm])
    exact Env.chain_of_hidden (fun p hp => (hA p).mpr hp)
      (fun y z hyz hz => ((hmemH z).mp hz).resolve_right fun hγ =>
        Env.not_anchor_target_of_fold_none hnd hfU hγ y hyz) hch hηH

/-- The promise landing of a borrow of the unfolded binding survives the unfold's hiding chain. -/
theorem Value.PromiseLanded.unfoldChain_m25 {Ω Ω' : Env} {γs : List Lifetime} {i : Nat}
    {root w : Value} {S X : PathElems} {τ_p : BC.Ty} {a : Lifetime}
    (hl' : Ω'.lookup i = some root) (hnd : Ω.hidden.Nodup) (hfU : (γs, none) ∈ Ω.folds)
    (hA : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ Ω'.hidden ∨ a ∈ γs)
    (h : Value.PromiseLanded D Ω root S w τ_p X a) : Value.PromiseLanded D Ω' root S w τ_p X a := by
  rcases h with h | h | h | h | h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · exact .inr (.inr (.inr (.inl h)))
  · exact .inr (.inr (.inr (.inr (h.unfoldChain_m25 hl' hnd hfU hA hmemH))))

/-! ### The unfolded binding -/

/-- **`Env.UnfoldBindingPromiseLanded`** (round m25): after the plain unfold of the folded value
    `K` read at the mutable unfolded path `Q` of the current-frame binding `i`, the subjects of the
    exposed borrows of the binding are promise-landed. A borrow inside `K` was exposed in the
    source (its own-anchor exposure excluded by `Value.ownViewExposed_m26`) and keeps its
    promise; a borrow above
    `K` has `K` unfolded in its content (the promise's walk across the node,
    `Value.StructAtD.adtIns_m25`; the other witnesses below `K` moved to the unfolded form,
    `Value.LandedAt.unfold_m25`); a borrow off the slot is the old one. `hU3` as in
    `Env.unfoldBindingLanded_m25`; `hU3P` its promise twin (residue P-U3a; the former row
    `Env.SimKitOpen.ownViewChainPromise`, deleted in round m127I, had no user). `hloan`,
    `hloanMB`: the own-view residues at a hard loan node (`Value.OwnViewLoanLanded_m127I`,
    `Value.OwnViewLoanMB_m127I`, round m127I; before, the rows `ownViewU2` / `ownViewRRes` /
    `ownViewExposedLoan`). Not used by the simulation since rounds m90I / m98I (the current-frame
    `promise_landed` is derived, not transported). -/
theorem Env.unfoldBindingPromiseLanded_m25 {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : BC.Binder}
    {root root' : Value} {Q : PathElems} {T : String} {n : Nat} {αs : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs : List BC.Ty} {υs : List Value} {γs : List Lifetime} {φ : Bool}
    (hpl : Env.PromiseLandedInv D Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hi : i < Ω.curFrame.bindings.length)
    (hm : MutRead root Q (.adt T n false (some (αs, θ₀)) τs υs γs none φ))
    (hu : root.UnfoldedPath Q)
    (hw : Write root Q (.adt T n true none τs υs [] none false) root')
    (hfit : Value.FieldsFitExact D T n αs τs γs υs)
    (hnn : ∀ (k : Nat) (c : Value), υs[k]? = some c →
      c.NoNoneHdr_m25 ∧ c.IteAgree_m26)
    (hnd : Ω.hidden.Nodup) (hfU : (γs, none) ∈ Ω.folds)
    (hA : ∀ p, p ∈ (Ω.update i root').anchors ↔ p ∈ Ω.anchors)
    (hmemH : ∀ a, a ∈ Ω.hidden ↔ a ∈ (Ω.update i root').hidden ∨ a ∈ γs)
    (hγnh : ∀ a ∈ γs, a ∉ (Ω.update i root').hidden)
    (hU3 : ∀ (X : PathElems) (a η : Lifetime),
      (Value.adt T n false (some (αs, θ₀)) τs υs γs none φ).LandSubjectAt X a →
      root.FoldedSpineAlong (Q ++ X) → a ∈ (Ω.update i root').hidden → a ∉ γs → η ∈ γs →
      η ∈ Env.chain Ω a → (Value.adt T n true none τs υs [] none false).LandedAt D Ω X a)
    (hU3P : ∀ (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value) (X Y : PathElems) (a η : Lifetime),
      Read root' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → root'.ExposedMB D S →
      w.LandSubjectAt X a → S ++ .deref :: X = Q ++ Y → a ∈ (Ω.update i root').hidden →
      a ∉ γs → η ∈ γs → η ∈ Env.chain Ω a → Value.PromiseLanded D Ω root' S w τ_p X a)
    (hloan : ∀ a, Value.OwnViewLoanLanded_m127I D Ω a)
    (hloanMB : Value.OwnViewLoanMB_m127I D) :
    Env.UnfoldBindingPromiseLanded D (Γ.extend γs []) (Ω.update i root') i := by
  have hbind := Env.bindings_update Ω i root' hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i root'
  have hr := hm.toRead
  have hrK' : Read root' Q (.adt T n true none τs υs [] none false) := hw.readback
  intro x r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hsub hexp hlX ha
  have hl' : (Ω.update i root').lookup i = some r := by simp [Env.lookup, hb]
  rw [hbind, List.getElem?_set_self hlt] at hb
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  have hH : ∀ a, a ∈ (Ω.update i root').hidden → a ∈ Ω.hidden :=
    fun a ha => (hmemH a).mpr (.inl ha)
  have hsub₀ : Env.PromiseSubject Γ Ω i α₀ α := by
    rcases hsub with (hh | ⟨c, hc, hch⟩) | ⟨hj, -⟩
    · exact .inl (.inl (hH _ hh))
    · exact .inl (.inr ⟨c, hc, hH _ hch⟩)
    · exact absurd hj (by rw [hcur]; omega)
  have ha' : a ∈ (Ω.update i root').hidden := by
    rcases ha with ha | ⟨hj, -⟩
    · exact ha
    · exact absurd hj (by rw [hcur]; omega)
  have ha₀ : a ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ i ∧ a ∉ Γ.frozen) := .inl (hH _ ha')
  have hγa : a ∉ γs := fun h => hγnh a h ha'
  have hxH : (Value.adt T n true none τs υs [] none false).HoldsLiveRes →
      (Value.adt T n false (some (αs, θ₀)) τs υs γs none φ).HoldsLiveRes := fun h => by
    simp [Value.HoldsLiveRes] at h
  refine Value.PromiseLanded.unfoldChain_m25 hl' hnd hfU hA hmemH ?_
  by_cases hQS : Q <+: S
  · -- a borrow inside the unfolded value
    obtain ⟨X₀, rfl⟩ := hQS
    have hrb := Read.down_m18 hrK' hrS
    cases X₀ with
    | nil => cases Read.det hrb (.base rfl rfl)
    | cons e S₀ =>
    have hrbK := Read.foldSwap_m20 (cons' := false) (hd₂ := some (αs, θ₀)) (ηs₂ := γs)
      (ζ₂ := none) (φ₂ := φ) (τs₂ := τs) hrb
    have hspQ' : root'.FoldedSpineAlong Q := Value.FoldedSpineAlong.of_append_m18 hexp.1
    have hspQ : root.FoldedSpineAlong Q := (Value.FoldedSpineAlong.writeAt_iff_m18 hr hw).mp hspQ'
    have hspK' := ((Value.FoldedSpineAlong.append_iff_tuD hrK').mp hexp.1).2
    have hexp₀ : root.ExposedMB D (Q ++ e :: S₀) := by
      refine ⟨(Value.FoldedSpineAlong.append_iff_tuD hr).mpr
          ⟨hspQ, Value.foldedSpineAlong_adtSwap_m20.mp hspK'⟩, fun hbb => ?_,
        fun harl => hexp.2.2 ((harl.down_m18 hm hu).unfoldSwap_m25.under_m18 hrK')⟩
      rcases (hbb.down_m18 hm hu).unfoldSwap_m25 with
        ⟨k, T_d, x', τ, S₁, S₂, A, he, hx, hT, hk, hst⟩ | hbb'
      · have hτ : τ = x'.toBC := by
          obtain ⟨hlt', hxe⟩ := List.getElem?_eq_some_iff.mp hx
          obtain ⟨hlt'', hke⟩ := List.getElem?_eq_some_iff.mp hk
          rw [← hxe, ← hke, hfit T_d hT k hlt' hlt'']
        subst hτ
        simp only [List.cons.injEq] at he
        obtain ⟨rfl, rfl⟩ := he
        have hcK' : (Value.adt T n true none τs υs [] none false).childAt (.field k) = some x' := by
          simpa [Value.childAt] using hx
        have hrx : Read root' (Q ++ [.field k]) x' :=
          hrK'.append (Read.cons_iff.mpr ⟨x', hcK', .base rfl rfl⟩)
        have hsp' : root'.FoldedSpineAlong ((Q ++ [.field k]) ++ (S₁ ++ S₂)) := by
          simpa [List.append_assoc] using hexp.1
        have hspx := (Value.FoldedSpineAlong.append_iff_tuD hrx).mp hsp'
        refine Value.ownViewExposed_m26 hloanMB (hnn k x' hx).1 (hnn k x' hx).2 hst
          (Read.down_m18 hrx (by simpa [List.append_assoc] using hrS)) ⟨hspx.2, fun hbx => ?_,
            fun hax => ?_⟩
        · exact hexp.2.1 (by simpa [List.append_assoc] using hbx.under_m18 hrx hspx.1)
        · exact hexp.2.2 (by simpa [List.append_assoc] using hax.under_m18 hrx)
      · exact hexp.2.1 (hbb'.under_m18 hrK' hspQ')
    have hp := hpl i x root (Q ++ e :: S₀) ℓ α₀ α τ_p_0 τ_p w X a hget (hr.append hrbK) hsub₀
      hexp₀ hlX ha₀
    rcases hp with hp | hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr (.inl hp)))
    · have hd := Value.InsideFoldedHidingChainAlong.down_m18 (Y := e :: S₀ ++ .deref :: X)
        (by simpa [List.append_assoc] using hp) hm hu
      rcases hd.unfoldSwap_m25 with hK | hd'
      · rcases hK with hK | ⟨η, hη, hch⟩
        · exact absurd hK hγa
        · exact hU3P _ ℓ α₀ α τ_p_0 τ_p w X (e :: S₀ ++ .deref :: X) a η hrS hexp hlX
            (by simp) ha' hγa hη hch
      · exact .inr (.inr (.inr (.inr (by simpa [List.append_assoc] using hd'.under_m18 hrK'))))
  by_cases hSQ : S <+: Q
  · -- strictly above the unfolded value: the unfold in the borrow's content
    obtain ⟨Z, rfl⟩ := hSQ
    obtain ⟨n₁, out, hr₁, hw₁, hw₂⟩ := Write.split hw
    obtain rfl := Read.det hw₂.readback hrS
    cases Z with
    | nil => exact absurd ⟨[], by simp⟩ hQS
    | cons e Z' =>
    obtain ⟨w₀, rfl, hwZ, rfl⟩ := Write.cons_inv_mutBorrow_m18 hw₁
    obtain ⟨n₂, hn₂, hrold⟩ := Read.split hr
    obtain rfl := Read.det hn₂ hr₁
    obtain ⟨c₀, hc₀, hrold'⟩ := Read.cons_iff.mp hrold
    simp only [Value.childAt, Option.some.injEq] at hc₀
    subst hc₀
    have hmZ : MutRead w₀ Z' (.adt T n false (some (αs, θ₀)) τs υs γs none φ) := by
      obtain ⟨n₃, hm₁, hm₂⟩ := MutRead.split_m18 (P₀ := S) (P₁ := .deref :: Z') hm
      obtain rfl := Read.det hm₁.toRead hr₁
      exact MutRead.derefMutBorrow_m18 hm₂
    have huZ : w₀.UnfoldedPath Z' :=
      Value.UnfoldedPath.drop_m18 (A := S ++ [.deref]) (by simpa using hu)
        (hr₁.append (Read.cons_iff.mpr ⟨w₀, rfl, .base rfl rfl⟩))
    have hSlt : ∀ e Y, S ≠ (S ++ .deref :: Z') ++ e :: Y := fun e Y he => by
      have := congrArg List.length he
      simp at this
    have hQS' : ¬ (S ++ .deref :: Z') <+: S := fun hp => by
      have := hp.length_le
      simp only [List.length_append, List.length_cons] at this
      omega
    have hexp₀ : root.ExposedMB D S :=
      ⟨Value.FoldedSpineAlong.write_tuD hexp.1 (Write.reverse_tuD hw hr) hSlt,
        fun hbb => hexp.2.1 (hbb.write_tuD hw hQS' fun hx n hn => by
          rw [Read.det hn hr]
          exact hxH hx),
        fun harl => hexp.2.2 (harl.write_tuD hw hQS')⟩
    have hrw : Read root' (S ++ [.deref]) w := hrS.append (Read.cons_iff.mpr ⟨w, rfl, .base rfl rfl⟩)
    have hrK'w : Read w Z' (.adt T n true none τs υs [] none false) := hwZ.readback
    by_cases hZX : Z' <+: X
    · obtain ⟨X₁, rfl⟩ := hZX
      obtain ⟨y, hry, hy⟩ := Value.LandSubjectAt.split_tuD hlX
      have hryK' := Read.down_m18 hrK'w hry
      cases X₁ with
      | nil =>
          cases Read.det hryK' (.base rfl rfl)
          exact absurd hy Value.adt_not_landSubjectAt_nil_m20
      | cons e₁ Y =>
      have hryK := Read.foldSwap_m20 (cons' := false) (hd₂ := some (αs, θ₀)) (ηs₂ := γs)
        (ζ₂ := none) (φ₂ := φ) (τs₂ := τs) hryK'
      have hsubK := Value.LandSubjectAt.of_read_tuD hryK hy
      have hl₀ : w₀.LandSubjectAt (Z' ++ e₁ :: Y) a :=
        Value.LandSubjectAt.of_read_tuD (hmZ.toRead.append hryK) hy
      have hp := hpl i x root S ℓ α₀ α τ_p_0 τ_p w₀ (Z' ++ e₁ :: Y) a hget hr₁ hsub₀ hexp₀ hl₀
        ha₀
      have hFS : w.FoldedSpineAlong Z' ↔ w₀.FoldedSpineAlong Z' :=
        Value.FoldedSpineAlong.writeAt_iff_m18 hmZ.toRead hwZ
      have hFS2 : w.FoldedSpineAlong (Z' ++ e₁ :: Y) ↔ w₀.FoldedSpineAlong (Z' ++ e₁ :: Y) := by
        rw [Value.FoldedSpineAlong.append_iff_tuD hrK'w,
          Value.FoldedSpineAlong.append_iff_tuD hmZ.toRead, hFS,
          Value.foldedSpineAlong_adtSwap_m20 (cons' := false) (hd' := some (αs, θ₀))
            (τs' := τs) (ηs' := γs) (ζ' := none) (φ' := φ)]
      rcases hp with ⟨S₁, S₂, B, hX, hst⟩ | hns | hbb | harl | hfc
      · by_cases hZS : Z' <+: S₁
        · obtain ⟨R, rfl⟩ := hZS
          obtain ⟨u', hu', hb'⟩ := hst.adtIns_m25 (W := Z') (Y := R) rfl hmZ.toRead hwZ
          obtain ⟨B', rfl⟩ := hb' B rfl
          exact .inl ⟨Z' ++ R, S₂, B', hX, hu'⟩
        · obtain ⟨e', R, hZ⟩ := List.strict_prefix_of_not_m18 ⟨S₂, hX.symm⟩ hZS
          refine .inl ⟨S₁, S₂, B, hX, hst.write_tuD hwZ ?_ ?_⟩
          · intro e'' Y' he'
            rw [hZ] at he'
            have := congrArg List.length he'
            simp at this
          · intro he'
            rw [hZ] at he'
            have := congrArg List.length he'
            simp at this
      · exact .inr (.inl fun hs => hns (hFS2.mp hs))
      · by_cases hZ : w₀.FoldedSpineAlong Z'
        · exact Value.PromiseLanded.of_landedAt_m25 hrw
            ((Value.LandedAt.unfold_m25 (hloan a) hfit hnn hsubK hγa
              (fun η hη hch hsp => hU3 (e₁ :: Y) a η hsubK
                ((Value.FoldedSpineAlong.append_iff_tuD hr).mpr
                  ⟨(Value.FoldedSpineAlong.append_iff_tuD hr₁).mpr ⟨hexp₀.1, hZ⟩, hsp⟩)
                ha' hγa hη hch)
              (.inr (.inl (hbb.down_m18 hmZ huZ)))).under_m18 hrK'w)
        · exact .inr (.inl fun hs => hZ (hFS.mp (Value.FoldedSpineAlong.of_append_m18 hs)))
      · exact .inr (.inr (.inr (.inl ((harl.down_m18 hmZ huZ).unfoldSwap_m25.under_m18 hrK'w))))
      · have hd := Value.InsideFoldedHidingChainAlong.down_m18 (Q := S ++ .deref :: Z')
          (Y := e₁ :: Y) (by simpa [List.append_assoc] using hfc) hm hu
        rcases hd.unfoldSwap_m25 with hK | hd'
        · rcases hK with hK | ⟨η, hη, hch⟩
          · exact absurd hK hγa
          · exact hU3P S ℓ α₀ α τ_p_0 τ_p w (Z' ++ e₁ :: Y) (e₁ :: Y) a η hrS hexp hlX
              (by simp) ha' hγa hη hch
        · exact .inr (.inr (.inr (.inr (by simpa [List.append_assoc] using hd'.under_m18 hrK'))))
    · have hl₀ : w₀.LandSubjectAt X a :=
        Value.LandSubjectAt.write_tuD hlX (Write.reverse_tuD hwZ hrold') hZX
      have hp := hpl i x root S ℓ α₀ α τ_p_0 τ_p w₀ X a hget hr₁ hsub₀ hexp₀ hl₀ ha₀
      refine hp.writeContentH_m18 hwZ hrold' hZX hxH fun hfc => hfc.write_tuD hw ?_
      intro hp'
      exact hZX (List.cons_prefix_cons.mp ((List.prefix_append_right_inj S).mp hp')).2
  · -- off the slot: the old root's borrow, with the same content
    have hoff : ∀ Y, ¬ Q <+: S ++ Y := fun Y hp => by
      rcases List.prefix_or_prefix_of_prefix hp (List.prefix_append S Y) with h' | h'
      · exact hQS h'
      · exact hSQ h'
    obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD (Write.reverse_tuD hw hr) hrS hQS
    rcases hn' with rfl | ⟨Z, he, -, -⟩
    swap
    · exact absurd ⟨Z, he.symm⟩ hSQ
    have hexp₀ : root.ExposedMB D S :=
      ⟨Value.FoldedSpineAlong.write_tuD hexp.1 (Write.reverse_tuD hw hr)
          fun e Y he => hQS ⟨e :: Y, he.symm⟩,
        fun hbb => hexp.2.1 (hbb.write_tuD hw hQS fun hx n hn => by
          rw [Read.det hn hr]
          exact hxH hx),
        fun harl => hexp.2.2 (harl.write_tuD hw hQS)⟩
    have hp := hpl i x root S ℓ α₀ α τ_p_0 τ_p w X a hget hrn' hsub₀ hexp₀ hlX ha₀
    rcases hp with hp | hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr (.inl hp)))
    · exact .inr (.inr (.inr (.inr (hp.write_tuD hw (hoff _)))))

end BorrowCheck.LLBCA

end
