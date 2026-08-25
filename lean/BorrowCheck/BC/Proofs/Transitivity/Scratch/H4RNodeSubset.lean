/-
  BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RNodeSubset —
  ⭐ laneRec module (UNREGISTERED — tell the supervisor to register
  `BorrowCheck.BC.Proofs.Transitivity.Scratch.H4RNodeSubset`).

  ⭐⭐⭐ **ASSEMBLING `denote(σ).nodes ⊆ Gen.nodes` — the residual `H4RGateComp1`
  named.**  `Gen.denote (.subst … ps) = Value.substDeclT hα ps … σ`
  (`SubtypeTGen.lean:200`) and `Gen.nodes (.subst … ps) = flatMapUpTo …
  (ps i).nodes` (`SubtypeTNodes.lean:955`).  This module proves, by induction on
  the substituted value `σ`, that the denotation's ADT-unfolding nodes are all
  drawn from the premise family `ps` — `substDeclT` relays family nodes and emits
  none of its own (`ForgetCoverage §64`, `subTag_adt_cons_not_unfold`).

  ⚠ Only the `⊆` (uniform, non-strict) is needed for the `comp₁` bound of the
  `MLt` drop; strictness (`ForgetCoverage §64.1`) is a different, unneeded route.
-/
import BorrowCheck.BC.Proofs.Transitivity.SubtypeTVariance
import BorrowCheck.BC.Proofs.Transitivity.GenNodes
import BorrowCheck.BC.Proofs.Transitivity.Scratch.DeclineSpec

namespace BorrowCheck.BC
namespace H4RNodeSubset

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-! ## §1 — the `SubtypeVT` constructor node lemmas `substDeclT` uses

Each is stated as `⊆` (all that the `comp₁` bound needs) and is polarity-general:
`cases`ing the child `SubtypeVT`s reduces the `by cases p` constructor, then the
matching `SubtypeT.nodes_*` equality finishes.  `nodes_mutBorrowV_cov`
(`ForgetCoverage.lean:5543`) is the covariant instance of the pattern. -/

/-- `boxV` holds exactly its child's nodes. -/
theorem nodes_boxV {p : Variance} {τ τ' : Value} (h : SubtypeVT D Δ Γ p τ τ') :
    (SubtypeVT.boxV h).nodes = h.nodes := by
  cases h with
  | covariant h =>
      simp only [SubtypeVT.boxV, SubtypeVT.nodes_covariant, SubtypeT.nodes_box,
        SubtypeVT.out_cov]
  | contravariant h =>
      simp only [SubtypeVT.boxV, SubtypeVT.nodes_contravariant, SubtypeT.nodes_box,
        SubtypeVT.out_contra]
  | invariant h h' =>
      simp only [SubtypeVT.boxV, SubtypeVT.nodes_invariant, SubtypeT.nodes_box,
        SubtypeVT.out_inv]

/-- `mutBorrowV`'s nodes are drawn from its two children (reordered at invariant,
    hence `⊆`). -/
theorem nodes_mutBorrowV_subset {p : Variance} {α β : Option Lifetime}
    {τp τp' τc τc' : Value} (hlft : LftComp Γ p α β)
    (hp : SubtypeVT D Δ Γ p.reverse τp τp') (hc : SubtypeVT D Δ Γ p τc τc') :
    (SubtypeVT.mutBorrowV hlft hp hc).nodes ⊆ hp.nodes ++ hc.nodes := by
  cases p <;> cases hp <;> cases hc <;>
    (intro x hx <;>
      simp only [SubtypeVT.mutBorrowV, SubtypeVT.out_cov, SubtypeVT.out_contra,
        SubtypeVT.out_inv, SubtypeVT.nodes, SubtypeVT.skel, SubtypeT.nodes,
        SubtypeT.skel, DerivSkel.nodes, DerivSkel.nodes_ordinary, List.map_cons,
        List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil,
        List.mem_append] at hx ⊢ <;> tauto)

/-- `shrBorrowV` holds no ADT-unfolding node — `Subtype-SharedBorrow`'s skeleton
    has no derivation child (`SubtypeT.nodes_shrBorrow = []`). -/
theorem nodes_shrBorrowV {p : Variance} {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p α β) (h : SharedSubtypeV D Δ Γ p τ τ') :
    (SubtypeVT.shrBorrowV hlft h).nodes = [] := by
  cases p <;>
    simp only [SubtypeVT.shrBorrowV, SubtypeVT.nodes_covariant,
      SubtypeVT.nodes_contravariant, SubtypeVT.nodes_invariant,
      SubtypeT.nodes_shrBorrow, List.append_nil]

/-- `mutLoanV` holds exactly its child's nodes. -/
theorem nodes_mutLoanV {p : Variance} {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p.reverse α β) (h : SubtypeVT D Δ Γ p τ τ') :
    (SubtypeVT.mutLoanV hlft h).nodes = h.nodes := by
  cases h with
  | covariant h =>
      simp only [SubtypeVT.mutLoanV, SubtypeVT.nodes_covariant,
        SubtypeT.nodes_mutLoan, SubtypeVT.out_cov]
  | contravariant h =>
      simp only [SubtypeVT.mutLoanV, SubtypeVT.nodes_contravariant,
        SubtypeT.nodes_mutLoan, SubtypeVT.out_contra]
  | invariant h h' =>
      simp only [SubtypeVT.mutLoanV, SubtypeVT.nodes_invariant,
        SubtypeT.nodes_mutLoan, SubtypeVT.out_inv]

/-- `shrLoanV` holds exactly its child's nodes. -/
theorem nodes_shrLoanV {p : Variance} {α β : Option Lifetime} {τ τ' : Value}
    (hlft : LftComp Γ p.reverse α β) (h : SubtypeVT D Δ Γ p τ τ') :
    (SubtypeVT.shrLoanV hlft h).nodes = h.nodes := by
  cases h with
  | covariant h =>
      simp only [SubtypeVT.shrLoanV, SubtypeVT.nodes_covariant,
        SubtypeT.nodes_shrLoan, SubtypeVT.out_cov]
  | contravariant h =>
      simp only [SubtypeVT.shrLoanV, SubtypeVT.nodes_contravariant,
        SubtypeT.nodes_shrLoan, SubtypeVT.out_contra]
  | invariant h h' =>
      simp only [SubtypeVT.shrLoanV, SubtypeVT.nodes_invariant,
        SubtypeT.nodes_shrLoan, SubtypeVT.out_inv]

/-! ## §2 — projection/`tuple` node helpers for the list-recursion arms -/

/-- The covariant projection keeps the nodes. -/
theorem out_cov_nodes {τ τ' : Value} (g : SubtypeVT D Δ Γ .covariant τ τ') :
    g.out_cov.nodes = g.nodes := by
  cases g with | covariant t => simp only [SubtypeVT.out_cov, SubtypeVT.nodes_covariant]

/-- The contravariant projection keeps the nodes. -/
theorem out_contra_nodes {τ τ' : Value} (g : SubtypeVT D Δ Γ .contravariant τ τ') :
    g.out_contra.nodes = g.nodes := by
  cases g with
  | contravariant t => simp only [SubtypeVT.out_contra, SubtypeVT.nodes_contravariant]

/-- Both invariant projections' nodes are inside the derivation's. -/
theorem out_inv_nodes_subset {τ τ' : Value} (g : SubtypeVT D Δ Γ .invariant τ τ') :
    g.out_inv.1.nodes ⊆ g.nodes ∧ g.out_inv.2.nodes ⊆ g.nodes := by
  cases g with
  | invariant t t' =>
      refine ⟨?_, ?_⟩ <;>
        simp only [SubtypeVT.out_inv, SubtypeVT.nodes_invariant] <;>
        intro x hx <;> simp only [List.mem_append] <;> tauto

/-- `Subtype-Tuple`'s nodes are the concatenation of its field derivations'. -/
theorem SubtypeT.nodes_tuple_eq {v₀ v₁ : Value} {τs τs' : List Value}
    (h₀ : v₀ = .tuple τs) (h₁ : v₁ = .tuple τs') (hlen : τs.length = τs'.length)
    (hs : ∀ i (hi : i < τs.length), SubtypeT D Δ Γ τs[i] τs'[i]) :
    (SubtypeT.tuple h₀ h₁ hlen hs).nodes
      = flatMapUpTo τs.length fun i hi => (hs i hi).nodes := by
  simp only [SubtypeT.nodes, SubtypeT.skel, DerivSkel.nodes_ordinary .tuple rfl,
    map_listUpTo]
  exact flatten_listUpTo _

/-- ⭐ **`tupleV` relays its fields' nodes.**  If every field derivation's nodes
    lie in `S`, so do the tuple's. -/
theorem nodes_tupleV_subset_of {p : Variance} {τs τs' : List Value}
    {S : List DerivSkel} (hlen : τs.length = τs'.length)
    (h : ∀ i (hi : i < τs.length), SubtypeVT D Δ Γ p τs[i] τs'[i])
    (H : ∀ i (hi : i < τs.length), (h i hi).nodes ⊆ S) :
    (SubtypeVT.tupleV hlen h).nodes ⊆ S := by
  intro x hx
  cases p
  · simp only [SubtypeVT.tupleV, SubtypeVT.nodes_covariant,
      SubtypeT.nodes_tuple_eq] at hx
    obtain ⟨i, hi, hxi⟩ := mem_flatMapUpTo hx
    rw [out_cov_nodes] at hxi
    exact H i hi hxi
  · simp only [SubtypeVT.tupleV, SubtypeVT.nodes_contravariant,
      SubtypeT.nodes_tuple_eq] at hx
    obtain ⟨i, hi, hxi⟩ := mem_flatMapUpTo hx
    rw [out_contra_nodes] at hxi
    exact H i (by omega) hxi
  · simp only [SubtypeVT.tupleV, SubtypeVT.nodes_invariant,
      SubtypeT.nodes_tuple_eq, List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨i, hi, hxi⟩ := mem_flatMapUpTo hx
      exact H i hi ((out_inv_nodes_subset (h i hi)).1 hxi)
    · obtain ⟨i, hi, hxi⟩ := mem_flatMapUpTo hx
      exact H i (by omega) ((out_inv_nodes_subset (h i (by omega))).2 hxi)

/-- The variance-reversal projection keeps its derivation's nodes (reordered at
    invariant, hence `⊆`). -/
theorem of_reverse_nodes_subset {p : Variance} {τ τ' : Value}
    (g : SubtypeVT D Δ Γ p.reverse τ τ') :
    (SubtypeVT.of_reverse g).nodes ⊆ g.nodes := by
  cases p <;> cases g <;>
    (intro x hx <;>
      simp only [SubtypeVT.of_reverse, SubtypeVT.nodes, SubtypeVT.skel,
        SubtypeT.nodes, DerivSkel.nodes, List.map_cons, List.map_nil,
        List.flatten_cons, List.flatten_nil, List.append_nil, List.mem_append]
        at hx ⊢ <;> tauto)

/-- `Subtype-Cons`'s nodes are its header's plus its fields'. -/
theorem SubtypeT.nodes_cons_eq {v₀ v₁ : Value} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' υs υs' : List Value}
    (h₀ : v₀ = .cons T n αs τs υs) (h₁ : v₁ = .cons T n αs' τs' υs')
    (hadt : SubtypeT D Δ Γ (.adt T αs τs) (.adt T αs' τs'))
    (hlen : υs.length = υs'.length)
    (hf : ∀ k (hk : k < υs.length), SubtypeT D Δ Γ υs[k] υs'[k]) :
    (SubtypeT.cons h₀ h₁ hadt hlen hf).nodes
      = hadt.nodes ++ flatMapUpTo υs.length fun k hk => (hf k hk).nodes := by
  simp only [SubtypeT.nodes, SubtypeT.skel, DerivSkel.nodes_ordinary .cons rfl,
    List.map_cons, List.flatten_cons, map_listUpTo]
  rw [flatten_listUpTo]

/-- ⭐ **`adtV` relays its type-argument derivations' nodes.** -/
theorem nodes_adtV_subset_of {p : Variance} {U : String}
    {αs αs' : List (Option Lifetime)} {τs τs' : List Value} {S : List DerivSkel}
    (hlenα : αs.length = αs'.length)
    (hα : ∀ i (hi : i < αs.length),
      LftComp Γ (p.compose ((D.lookup U).lftVariance i)) αs[i] αs'[i])
    (hlenτ : τs.length = τs'.length)
    (hτ : ∀ j (hj : j < τs.length),
      SubtypeVT D Δ Γ (p.compose ((D.lookup U).tyVarVariance j)) τs[j] τs'[j])
    (H : ∀ j (hj : j < τs.length), (hτ j hj).nodes ⊆ S) :
    (SubtypeVT.adtV hlenα hα hlenτ hτ).nodes ⊆ S := by
  intro x hx
  cases p
  · simp only [SubtypeVT.adtV, SubtypeVT.nodes_covariant, SubtypeT.nodes_adt] at hx
    obtain ⟨j, hj, hxj⟩ := mem_flatMapUpTo hx
    exact H j hj hxj
  · simp only [SubtypeVT.adtV, SubtypeVT.nodes_contravariant, SubtypeT.nodes_adt]
      at hx
    obtain ⟨j, hj, hxj⟩ := mem_flatMapUpTo hx
    exact H j (by omega) (of_reverse_nodes_subset _ hxj)
  · simp only [SubtypeVT.adtV, SubtypeVT.nodes_invariant, SubtypeT.nodes_adt,
      List.mem_append] at hx
    rcases hx with hx | hx
    · obtain ⟨j, hj, hxj⟩ := mem_flatMapUpTo hx
      exact H j hj ((SubtypeVT.of_le_nodes_subset _ _).subset hxj)
    · obtain ⟨j, hj, hxj⟩ := mem_flatMapUpTo hx
      exact H j (by omega)
        ((SubtypeVT.of_le_nodes_subset _ _).subset (of_reverse_nodes_subset _ hxj))

/-- ⭐ **`consV` relays its header's and fields' nodes.** -/
theorem nodes_consV_subset_of {p : Variance} {U : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {τs τs' υs υs' : List Value}
    {S : List DerivSkel}
    (hadt : SubtypeVT D Δ Γ p (.adt U αs τs) (.adt U αs' τs'))
    (hlen : υs.length = υs'.length)
    (h : ∀ k (hk : k < υs.length), SubtypeVT D Δ Γ p υs[k] υs'[k])
    (Hadt : hadt.nodes ⊆ S) (H : ∀ k (hk : k < υs.length), (h k hk).nodes ⊆ S) :
    (SubtypeVT.consV (n := n) hadt hlen h).nodes ⊆ S := by
  intro x hx
  cases p
  · simp only [SubtypeVT.consV, SubtypeVT.nodes_covariant, SubtypeT.nodes_cons_eq,
      List.mem_append] at hx
    rcases hx with hx | hx
    · rw [out_cov_nodes] at hx; exact Hadt hx
    · obtain ⟨k, hk, hxk⟩ := mem_flatMapUpTo hx
      rw [out_cov_nodes] at hxk; exact H k hk hxk
  · simp only [SubtypeVT.consV, SubtypeVT.nodes_contravariant,
      SubtypeT.nodes_cons_eq, List.mem_append] at hx
    rcases hx with hx | hx
    · rw [out_contra_nodes] at hx; exact Hadt hx
    · obtain ⟨k, hk, hxk⟩ := mem_flatMapUpTo hx
      rw [out_contra_nodes] at hxk; exact H k (by omega) hxk
  · simp only [SubtypeVT.consV, SubtypeVT.nodes_invariant, SubtypeT.nodes_cons_eq,
      List.mem_append] at hx
    rcases hx with (hx | hx) | (hx | hx)
    · exact Hadt ((out_inv_nodes_subset hadt).1 hx)
    · obtain ⟨k, hk, hxk⟩ := mem_flatMapUpTo hx
      exact H k hk ((out_inv_nodes_subset (h k hk)).1 hxk)
    · exact Hadt ((out_inv_nodes_subset hadt).2 hx)
    · obtain ⟨k, hk, hxk⟩ := mem_flatMapUpTo hx
      exact H k (by omega) ((out_inv_nodes_subset (h k (by omega))).2 hxk)

/-! ## §3 — the `∀ σ` induction: `substDeclT(σ)` relays only family nodes -/

/-- Transport `nodes` across the `Eq.mpr` each `substDeclT` arm opens with. -/
theorem nodes_mpr {p : Variance} {x x' y y' : Value} (hx : x = x') (hy : y = y')
    (heq : SubtypeVT D Δ Γ p x y = SubtypeVT D Δ Γ p x' y')
    (w : SubtypeVT D Δ Γ p x' y') : (Eq.mpr heq w).nodes = w.nodes := by
  subst hx; subst hy; rfl

/-- ⭐⭐⭐ **THE INDUCTION.**  For every substituted value `σ`, the denotation
    `Value.substDeclT hα hτ hτsh hok σ p …` holds only ADT-unfolding nodes drawn
    from the premise family `hτ` — i.e. `⊆ flatMapUpTo … (hτ i).nodes`, which is
    `Gen.nodes` of the block.  `substDeclT` builds only ordinary-tagged rules, so
    it emits no node of its own (`ForgetCoverage §64`). -/
theorem substDeclT_nodes_subset {T_d : TypeDecl} {αs αs' : List (Option Lifetime)}
    {τs τs' : List Value}
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτ : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i))))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs') (σ : Value) (p : Variance)
    (hv : WfVariance D false p T_d σ) (hwf : σ.WellFormed D T_d.boundTyVarCtx)
    (har : σ.ArityOk D) :
    (Value.substDeclT hα hτ hτsh hok σ p hv hwf har).nodes ⊆
      flatMapUpTo T_d.typeVars.length fun i hi => (hτ i hi).nodes := by
  induction σ, p, hv, hwf, har using Value.substDeclT.induct (αs := αs) (τs := τs) with
  | case1 =>
      simp only [Value.substDeclT]
      rw [nodes_mpr (by rw [Value.substDecl]) (by rw [Value.substDecl]),
        SubtypeVT.nodes_refl_self]
      exact List.nil_subset _
  | case2 =>
      simp only [Value.substDeclT]
      rw [nodes_mpr (by rw [Value.substDecl]) (by rw [Value.substDecl]),
        SubtypeVT.nodes_botV]
      exact List.nil_subset _
  | case3 =>
      rename_i hv _ _ _ _
      simp only [Value.substDeclT]
      intro x hx
      have hi := hv.var_inv.choose_spec.1
      have hle := hv.var_inv.choose_spec.2.2
      rw [nodes_mpr (by rw [Value.substDecl]) (by rw [Value.substDecl])] at hx
      have hkill : ∀ {v v' : String} {q : Variance} (h : v = v')
          (w : SubtypeVT D Δ Γ q ((T_d.tyArg τs v).getD (Value.var v))
            ((T_d.tyArg τs' v).getD (Value.var v))),
          (h ▸ w : SubtypeVT D Δ Γ q ((T_d.tyArg τs v').getD (Value.var v'))
            ((T_d.tyArg τs' v').getD (Value.var v'))).nodes = w.nodes := by
        intro v v' q h w; cases h; rfl
      rw [hkill] at hx
      exact (SubtypeVT.of_le_nodes_subset hle (hτ hv.var_inv.choose hi)).subset.trans
        (subset_flatMapUpTo (fun i hi => (hτ i hi).nodes) hv.var_inv.choose hi) hx
  | case4 =>
      simp only [Value.substDeclT]
      rw [nodes_mpr (by rw [Value.substDecl]) (by rw [Value.substDecl]), nodes_boxV]
      assumption
  | case5 =>
      rename_i ih
      simp only [Value.substDeclT]
      rw [nodes_mpr (by rw [Value.substDecl]) (by rw [Value.substDecl])]
      exact nodes_tupleV_subset_of _ _ (fun i hi => by
        rw [nodes_mpr (by rw [List.getElem_map]) (by rw [List.getElem_map])]
        exact ih i (by simpa using hi))
  | case6 =>
      simp only [Value.substDeclT]
      rw [nodes_mpr (by rw [Value.substDecl]) (by rw [Value.substDecl])]
      exact (nodes_mutBorrowV_subset _ _ _).trans
        (List.append_subset.mpr ⟨by assumption, by assumption⟩)
  | case7 =>
      simp only [Value.substDeclT]
      rw [nodes_mpr (by rw [Value.substDecl]) (by rw [Value.substDecl]),
        nodes_shrBorrowV]
      exact List.nil_subset _
  | case8 =>
      simp only [Value.substDeclT]
      rw [nodes_mpr (by rw [Value.substDecl]) (by rw [Value.substDecl]), nodes_mutLoanV]
      assumption
  | case9 =>
      simp only [Value.substDeclT]
      rw [nodes_mpr (by rw [Value.substDecl]) (by rw [Value.substDecl]), nodes_shrLoanV]
      assumption
  | case10 =>
      rename_i ih
      simp only [Value.substDeclT]
      rw [nodes_mpr (by rw [Value.substDecl]) (by rw [Value.substDecl])]
      exact nodes_adtV_subset_of _ _ _ _ (fun j hj => by
        rw [nodes_mpr (by rw [List.getElem_map]) (by rw [List.getElem_map])]
        exact ih j (by simpa using hj))
  | case11 =>
      rename_i ihτ ihυ
      simp only [Value.substDeclT]
      rw [nodes_mpr (by rw [Value.substDecl]) (by rw [Value.substDecl])]
      exact nodes_consV_subset_of _ _ _
        (nodes_adtV_subset_of _ _ _ _ (fun j hj => by
          rw [nodes_mpr (by rw [List.getElem_map]) (by rw [List.getElem_map])]
          exact ihτ j (by simpa using hj)))
        (fun k hk => by
          rw [nodes_mpr (by rw [List.getElem_map]) (by rw [List.getElem_map])]
          exact ihυ k (by simpa using hk))

/-- ⭐⭐⭐ **`SpliceNodesSubset` DISCHARGED at the block.**  Materialising a
    substitution block (`Gen.denote` of a `Gen.subst`) introduces **no**
    ADT-unfolding node the block did not already hold: `denote.nodes ⊆ Gen.nodes`.
    This is `ForgetCoverage §64`'s missing theorem, and the block-level content of
    the `comp₁` bound `H4RGateComp1.SpliceNodesSubset` reduces the `MLt` drop to. -/
theorem denote_subst_nodes_subset {Γ : LftCtx} {p : Variance} {T_d : TypeDecl}
    {σ : Value} {αs αs' : List (Option Lifetime)} {τs τs' : List Value}
    (hv : WfVariance D false p T_d σ) (hwf : σ.WellFormed D T_d.boundTyVarCtx)
    (har : σ.ArityOk D)
    (hα : ∀ l (hl : l < T_d.lifetimes.length),
      LftComp Γ (T_d.lifetimes[l]).variance (T_d.lftArg αs (T_d.lifetimes[l]).name)
        (T_d.lftArg αs' (T_d.lifetimes[l]).name))
    (hτsh : ∀ j (hj : j < T_d.typeVars.length),
      SharedSubtypeV D Δ Γ (T_d.typeVars[j]).variance
        ((T_d.tyArg τs (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name))
        ((T_d.tyArg τs' (T_d.typeVars[j]).name).getD (.var (T_d.typeVars[j]).name)))
    (hok : SubstWfOk D T_d Δ τs τs')
    (ps : ∀ i, i < T_d.typeVars.length →
      SubtypeVT D Δ Γ (T_d.tyVarVariance i)
        ((T_d.tyArg τs (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))
        ((T_d.tyArg τs' (T_d.tyVarName i)).getD (.var (T_d.tyVarName i)))) :
    (Gen.subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps).denote.nodes ⊆
      (Gen.subst T_d σ αs αs' τs τs' hv hwf har hα hτsh hok ps).nodes := by
  simp only [Gen.denote, Gen.nodes]
  exact substDeclT_nodes_subset hα ps hτsh hok σ p hv hwf har

end H4RNodeSubset
end BorrowCheck.BC

/-! ## AUDIT — scope BY FILE PATH; wrapping control (defect 7). -/

section Audit
#print axioms BorrowCheck.BC.H4RNodeSubset.substDeclT_nodes_subset
#print axioms BorrowCheck.BC.H4RNodeSubset.denote_subst_nodes_subset
#print axioms BorrowCheck.BC.H4RNodeSubset.nodes_boxV
#print axioms BorrowCheck.BC.H4RNodeSubset.nodes_mutBorrowV_subset
#print axioms BorrowCheck.BC.H4RNodeSubset.nodes_adtV_subset_of
#print axioms BorrowCheck.BC.H4RNodeSubset.nodes_consV_subset_of
-- ⭐ wrap-exercising positive control (defect 7): carries a wrapped sorryAx.
#print axioms BorrowCheck.BC.DeclineSpec.declineInhabitedWeak_of_declineInhabited
end Audit
