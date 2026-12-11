module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.DrFold585

/-!
# The congruent descent of a trans-free subtyping along a source path (round m600A)

`reports/bc3-wA-m600.md`, item (R-a) of `reports/bc3-wA-m597.md`. A trans-free subtyping `σ ≤ τ`
whose source `σ` reads a node `u` along an extended path `P` (`BC.Ty.AtX_m571A`: structural
heads, loans, if-then-else branches, reserved-borrow currents, reserved-loan futures and currents)
is inverted rule by rule, the target arbitrary, into round E2's two-path congruence
`BC.CongrP_m595A`:

* the congruences (Subtype-Box, -Tuple, -Cons, -MutableBorrow, -MutableLoan, -SharedLoan,
  -IfThenElse, -ReservedBorrow, -ReservedLoan) and Subtype-Refl descend to the child;
* the source peels (Subtype-MutableLoan-Dead-Left, -SharedLoan-Dead-Left, -SharedLoan-Subsumed) and
  the ACTIVATION (Subtype-ReservedBorrow-Left) descend against the same target;
* the target peels (Subtype-MutableLoan-Right, -RightForget at a dead region, -SharedLoan-Right,
  -ReservedBorrow-Right when the peeled descent enters the mutable borrow's current) keep the
  source;
* everything else STOPS at the current prefix (`BC.SubtypeTF.CongrStop_m600A`): a node judgement
  (`BC.SubtypeTF.ArlPreJ`: Subtype-Bot, RightForget at a region not dead, Dead-Right), or one of the
  steps `BC.CongrP_m595A` has no constructor for (Subtype-ReservedLoan-Left / -Right,
  Subtype-Cons-Adt, a ReservedBorrow-Right or an activation whose continuation stops at once), or
  (merge m639A) a set-of-variants step that is no congruence (Subtype-Variants-Adt, -Variants-Cons,
  -Variants-Struct, Subtype-Cons-Variants); Subtype-Variants between two sets of variants descends
  (`BC.CongrP_m595A.variants`).

The measure is lexicographic: the source's size, then the target's. Proof-only; no rule or
invariant changed.
-/

@[expose] public section

namespace BorrowCheck.BC

/-- Proof-only (round m600A): **where the congruent descent of `u ≤ t` stops** (the source node
    `u` at the prefix reached, against the target node `t`, at the index `Α` reached):
    * (J) a node judgement (`SubtypeTF.ArlPreJ`: Subtype-Bot, MutableLoan-RightForget at a region
      not dead, MutableBorrow / SharedBorrow-Dead-Right);
    * (RLL) Subtype-ReservedLoan-Left: `u` a reserved loan whose future's mutable-loan form is below
      `t` (the current relaxed through a core intermediate `e`; round m604A: with ALL the rule's
      premises — the activation guard on `e` — so that the de-reservation `Subtype.resLoan`
      (`res' = false`, ACT-LIFT) can be built from the stop);
    * (RLR) Subtype-ReservedLoan-Right: `t` a reserved loan with a dead reservation, `u` below its
      future's mutable-loan form;
    * (RBR) Subtype-ReservedBorrow-Right whose peeled descent does not enter the mutable borrow's
      current;
    * (ACT) an activation (Subtype-ReservedBorrow-Left, dead reservation) whose continuation stops
      at the activated mutable-borrow form itself;
    * (CA) Subtype-Cons-Adt (`u` an unfolded constructor, `t` a folded ADT);
    * (VN, merge m639A) a set of variants `u` against no set of variants (Subtype-Variants-Adt,
      -Variants-Cons, -Variants-Struct);
    * (CV, merge m639A) Subtype-Cons-Variants (`u` a constructor, `t` a set of variants). -/
def SubtypeTF.CongrStop_m600A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (u t : Ty) : Prop :=
  SubtypeTF.ArlPreJ D Δ Γ Α u t ∨
  (∃ (α β : Option Lifetime) (τ_p τ_c τ_f e : Ty),
    u = .resLoan (LftVar.ofOpt α) τ_p τ_c (LftVar.ofOpt β) τ_f ∧
    SubtypeTF D Δ Γ Α (.mutLoan (LftVar.ofOpt β) τ_f) t ∧
    Compat D τ_p τ_c ∧ Compat D τ_c τ_f ∧ Subtype D Δ Γ (LftSet.filterLe Γ α Α) τ_c e ∧
    Compat D τ_c e ∧ Forgettable D Δ Γ ∅ false (.mutBorrow none τ_p e) ∧
    Ty.WellFormed D Δ τ_p) ∨
  (∃ (α β : Option Lifetime) (τ_p τ_c τ_f : Ty),
    t = .resLoan (LftVar.ofOpt α) τ_p τ_c (LftVar.ofOpt β) τ_f ∧ LftDead Γ α ∧
    SubtypeTF D Δ Γ Α u (.mutLoan (LftVar.ofOpt β) τ_f)) ∨
  (∃ (α β : Option Lifetime) (τ_p τ_f : Ty),
    t = .resBorrow (LftVar.ofOpt α) τ_p (LftVar.ofOpt β) τ_f ∧
    SubtypeTF D Δ Γ Α u (.mutBorrow (LftVar.ofOpt β) τ_f τ_p)) ∨
  (∃ (α β : Option Lifetime) (τ_p τ_f : Ty),
    u = .resBorrow (LftVar.ofOpt α) τ_p (LftVar.ofOpt β) τ_f ∧ LftDead Γ α ∧
    SubtypeTF D Δ Γ Α (.mutBorrow (LftVar.ofOpt β) τ_f τ_p) t) ∨
  (∃ (T : String) (n : Nat) (τs υs : List Ty) (αs' : List (Option Lifetime)) (τs' : List Ty),
    u = .cons T n τs υs ∧ t = .adt T (αs'.map LftVar.ofOpt) τs') ∨
  (∃ (T : String) (τs : List Ty) (V : List (Option (List Ty))),
    u = .variants T τs V ∧ ∀ T' τs' V', t ≠ .variants T' τs' V') ∨
  (∃ (T : String) (n : Nat) (τs υs τs' : List Ty) (V' : List (Option (List Ty))),
    u = .cons T n τs υs ∧ t = .variants T τs' V')

/-- Proof-only (round m600A): **the outcome of the congruent descent** of `σ ≤ τ` along the source
    path `P` to `u`: `u` REACHED by a two-path congruent decomposition (target path `Pt`, target
    node `t`, index `Α'`), or a STOP at a prefix `P₁` of `P` (`BC.SubtypeTF.CongrStop_m600A`), the
    rest `P₂` of the path below the stopping node. -/
def SubtypeTF.CongrPDescRes_m600A (D : DeclCtx) (Δ : TyVarCtx) (Γ : LftCtx) (Α : LftSet)
    (σ τ : Ty) (P : PathElems) (u : Ty) : Prop :=
  (∃ (Pt : PathElems) (t : Ty) (Α' : LftSet), CongrP_m595A D Δ Γ Α σ τ P Pt u t Α') ∨
  (∃ (P₁ P₂ Pt : PathElems) (u₁ t : Ty) (Α' : LftSet), P = P₁ ++ P₂ ∧
    CongrP_m595A D Δ Γ Α σ τ P₁ Pt u₁ t Α' ∧ Ty.AtX_m571A u₁ P₂ u ∧
    SubtypeTF.CongrStop_m600A D Δ Γ Α' u₁ t)

namespace SubtypeTF.CongrPDescRes_m600A

variable {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}

/-- Through a source step `e` (a congruence or a source peel). -/
theorem down {Α Α₀ : LftSet} {σ σ₀ τ τ₀ u : Ty} {e : PathElem} {P : PathElems}
    (h : SubtypeTF.CongrPDescRes_m600A D Δ Γ Α₀ σ₀ τ₀ P u)
    (hw : ∀ {Ps Pt : PathElems} {x t : Ty} {Α' : LftSet},
      CongrP_m595A D Δ Γ Α₀ σ₀ τ₀ Ps Pt x t Α' →
      ∃ Pt', CongrP_m595A D Δ Γ Α σ τ (e :: Ps) Pt' x t Α') :
    SubtypeTF.CongrPDescRes_m600A D Δ Γ Α σ τ (e :: P) u := by
  rcases h with ⟨Pt, t, Β, hc⟩ | ⟨P₁, P₂, Pt, u₁, t, Β, hP, hc, hat, hst⟩
  · obtain ⟨Pt', hc'⟩ := hw hc
    exact .inl ⟨Pt', t, Β, hc'⟩
  · obtain ⟨Pt', hc'⟩ := hw hc
    exact .inr ⟨e :: P₁, P₂, Pt', u₁, t, Β, by rw [hP]; rfl, hc', hat, hst⟩

/-- Through two source steps `e₁ e₂` (a field of a present variant of a set of variants, merge
    m639A). -/
theorem downV {Α Α₀ : LftSet} {σ σ₀ τ τ₀ u : Ty} {e₁ e₂ : PathElem} {P : PathElems}
    (h : SubtypeTF.CongrPDescRes_m600A D Δ Γ Α₀ σ₀ τ₀ P u)
    (hw : ∀ {Ps Pt : PathElems} {x t : Ty} {Α' : LftSet},
      CongrP_m595A D Δ Γ Α₀ σ₀ τ₀ Ps Pt x t Α' →
      ∃ Pt', CongrP_m595A D Δ Γ Α σ τ (e₁ :: e₂ :: Ps) Pt' x t Α') :
    SubtypeTF.CongrPDescRes_m600A D Δ Γ Α σ τ (e₁ :: e₂ :: P) u := by
  rcases h with ⟨Pt, t, Β, hc⟩ | ⟨P₁, P₂, Pt, u₁, t, Β, hP, hc, hat, hst⟩
  · obtain ⟨Pt', hc'⟩ := hw hc
    exact .inl ⟨Pt', t, Β, hc'⟩
  · obtain ⟨Pt', hc'⟩ := hw hc
    exact .inr ⟨e₁ :: e₂ :: P₁, P₂, Pt', u₁, t, Β, by rw [hP]; rfl, hc', hat, hst⟩

/-- Through a target peel (the source and its path unchanged). -/
theorem peel {Α Α₀ : LftSet} {σ τ τ₀ u : Ty} {P : PathElems}
    (h : SubtypeTF.CongrPDescRes_m600A D Δ Γ Α₀ σ τ₀ P u)
    (hw : ∀ {Ps Pt : PathElems} {x t : Ty} {Α' : LftSet},
      CongrP_m595A D Δ Γ Α₀ σ τ₀ Ps Pt x t Α' →
      ∃ Pt', CongrP_m595A D Δ Γ Α σ τ Ps Pt' x t Α') :
    SubtypeTF.CongrPDescRes_m600A D Δ Γ Α σ τ P u := by
  rcases h with ⟨Pt, t, Β, hc⟩ | ⟨P₁, P₂, Pt, u₁, t, Β, hP, hc, hat, hst⟩
  · obtain ⟨Pt', hc'⟩ := hw hc
    exact .inl ⟨Pt', t, Β, hc'⟩
  · obtain ⟨Pt', hc'⟩ := hw hc
    exact .inr ⟨P₁, P₂, Pt', u₁, t, Β, hP, hc', hat, hst⟩

/-- A stop at the root. -/
theorem stopRoot {Α : LftSet} {σ τ u : Ty} {P : PathElems} (h : SubtypeTF D Δ Γ Α σ τ)
    (hσ : Ty.AtX_m571A σ P u) (hs : SubtypeTF.CongrStop_m600A D Δ Γ Α σ τ) :
    SubtypeTF.CongrPDescRes_m600A D Δ Γ Α σ τ P u :=
  .inr ⟨[], P, [], σ, τ, Α, rfl, .nil h, hσ, hs⟩

end SubtypeTF.CongrPDescRes_m600A

/-- Proof-only (merge m639A): **Subtype-Variants after replacing a field of a present variant on
    BOTH sides** (trans-free; the two-sided rebuild of `BC.CongrP_m595A.variants`): two sets of
    variants related by a trans-free subtyping stay related when the field `k` of the variant `n` is
    replaced on each side by related types. -/
theorem SubtypeTF.variants_setField2_m600V {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx}
    {Α : LftSet} (hD : D.WellFormed) {T : String} {τs τs' : List Ty}
    {V V' : List (Option (List Ty))} {n : Nat} {υs υs' : List Ty} {k : Nat} {σ' τ' : Ty}
    (hwf : (Ty.variants T τs V).WellFormed D Δ)
    (h : SubtypeTF D Δ Γ Α (.variants T τs V) (.variants T τs' V'))
    (hl : Variants.lookup V n = some υs) (hl' : Variants.lookup V' n = some υs')
    (hσ : SubtypeTF D Δ Γ Α σ' τ') :
    SubtypeTF D Δ Γ Α (.variants T τs (V.set n (some (υs.set k σ'))))
      (.variants T τs' (V'.set n (some (υs'.set k τ')))) := by
  obtain ⟨hcore, hnone, hlen, hall⟩ : Subtype D Δ Γ Α (.variants T τs V) (.variants T τs' V') ∧
      (∀ m, Variants.lookup V m ≠ none → Variants.lookup V' m ≠ none) ∧
      (∀ m μs μs', Variants.lookup V m = some μs ∧ Variants.lookup V' m = some μs' →
        μs.length = μs'.length) ∧
      (∀ m μs μs', Variants.lookup V m = some μs ∧ Variants.lookup V' m = some μs' →
        ∀ j (hj : j < μs.length) (hj' : j < μs'.length), SubtypeTF D Δ Γ Α μs[j] μs'[j]) := by
    cases h with
    | refl he =>
        simp only [Ty.variants.injEq, true_and] at he
        obtain ⟨rfl, rfl⟩ := he
        refine ⟨.refl, fun _ hm => hm, fun m μs μs' ⟨h1, h2⟩ => ?_,
          fun m μs μs' ⟨h1, h2⟩ j _ _ => ?_⟩
        · rw [h1] at h2
          cases h2
          rfl
        · rw [h1] at h2
          cases h2
          exact .refl rfl
    | variants h0 h1 hc hn hle hf =>
        cases h0
        cases h1
        exact ⟨hc, hn, hle, hf⟩
    | _ =>
        subst_vars
        simp only [reduceCtorEq] at *
  have hnV : n < V.length := Variants.lt_length_of_lookup hl
  have hnV' : n < V'.length := Variants.lt_length_of_lookup hl'
  have hlen₀ := hlen n υs υs' ⟨hl, hl'⟩
  have hnone' : ∀ m, Variants.lookup (V.set n (some (υs.set k σ'))) m ≠ none →
      Variants.lookup (V'.set n (some (υs'.set k τ'))) m ≠ none := by
    intro m hm
    by_cases hmn : m = n
    · subst hmn
      rw [Variants.lookup_set_self hnV']
      exact Option.some_ne_none _
    · rw [Variants.lookup_set_ne hmn] at hm ⊢
      exact hnone m hm
  have hlen' : ∀ m μs μs', Variants.lookup (V.set n (some (υs.set k σ'))) m = some μs ∧
      Variants.lookup (V'.set n (some (υs'.set k τ'))) m = some μs' →
        μs.length = μs'.length := by
    rintro m μs μs' ⟨h1, h2⟩
    by_cases hmn : m = n
    · subst hmn
      rw [Variants.lookup_set_self hnV, Option.some.injEq] at h1
      rw [Variants.lookup_set_self hnV', Option.some.injEq] at h2
      subst h1 h2
      simpa using hlen₀
    · rw [Variants.lookup_set_ne hmn] at h1 h2
      exact hlen m μs μs' ⟨h1, h2⟩
  have hall' : ∀ m μs μs', Variants.lookup (V.set n (some (υs.set k σ'))) m = some μs ∧
      Variants.lookup (V'.set n (some (υs'.set k τ'))) m = some μs' →
        ∀ j (hj : j < μs.length) (hj' : j < μs'.length), SubtypeTF D Δ Γ Α μs[j] μs'[j] := by
    rintro m μs μs' ⟨h1, h2⟩ j hj hj'
    by_cases hmn : m = n
    · subst hmn
      rw [Variants.lookup_set_self hnV, Option.some.injEq] at h1
      rw [Variants.lookup_set_self hnV', Option.some.injEq] at h2
      subst h1 h2
      by_cases hjk : j = k
      · subst hjk
        simp only [List.getElem_set_self]
        exact hσ
      · simp only [List.getElem_set_ne (Ne.symm hjk)]
        exact hall m υs υs' ⟨hl, hl'⟩ j (by simpa using hj) (by simpa using hj')
    · rw [Variants.lookup_set_ne hmn] at h1 h2
      exact hall m μs μs' ⟨h1, h2⟩ j hj hj'
  have hside : ∀ m μs', Variants.lookup (V.set n (some (υs.set k σ'))) m = none ∧
      Variants.lookup (V'.set n (some (υs'.set k τ'))) m = some μs' →
        Variants.lookup V' m = some μs' := by
    rintro m μs' ⟨h1, h2⟩
    by_cases hmn : m = n
    · subst hmn
      rw [Variants.lookup_set_self hnV] at h1
      cases h1
    · rw [Variants.lookup_set_ne hmn] at h2
      exact h2
  have hw' := hcore.wf_fwd hD hwf
  obtain ⟨-, ⟨T_d, hd, hτlen, hVlen', hflen, hfcompat⟩, -⟩ :=
    Ty.WellFormedL.variants_iff.mp hw'.toL
  obtain ⟨-, ⟨T_d₀, hd₀, -, hVlen₀, -, -⟩, -⟩ := Ty.WellFormedL.variants_iff.mp hwf.toL
  obtain rfl := hd₀.unique hd
  obtain ⟨hτs', -⟩ := Ty.WellFormed.variants_inv hw'
  obtain ⟨hτs, -⟩ := Ty.WellFormed.variants_inv hwf
  have hshape := (hcore.toCompat hD hwf).toShape
  simp only [Ty.shape, Shape.adt.injEq, true_and] at hshape
  have hlenτ : τs.length = τs'.length := by simpa using congrArg List.length hshape
  refine .variants rfl rfl (.variants rfl rfl hd hlenτ hτlen.symm (fun j hj => ?_)
    (by simp; omega) (by rw [List.length_set]; exact hVlen'.symm) hnone' hlen'
    (fun m μs μs' hm j hj hj' => (hall' m μs μs' hm j hj hj').toSubtype) rfl
    (fun m μs' hm => (hflen m μs' (hside m μs' hm)).symm)
    (fun m μs' hm j hj hj' => hfcompat m μs' (hside m μs' hm) j hj hj')) hnone' hlen' hall'
  refine Compat.ofShape (hτs _ (List.getElem_mem hj)) (hτs' _ (List.getElem_mem (hlenτ ▸ hj))) ?_
  have := congrArg (fun l => l[j]?) hshape
  simpa [List.getElem?_map, List.getElem?_eq_getElem hj,
    List.getElem?_eq_getElem (hlenτ ▸ hj)] using this

/-- **The congruent descent of a trans-free subtyping along a source path** (round m600A, (R-a)):
    see the module docstring. By induction on the source's size, then the target's. -/
theorem SubtypeTF.congrPDesc_m600A {D : DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} (hD : D.WellFormed) :
    ∀ (n m : Nat) {Α : LftSet} {σ τ : Ty} {P : PathElems} {u : Ty},
      σ.size < n → τ.size < m → Ty.AtX_m571A σ P u → σ.WellFormed D Δ →
      SubtypeTF D Δ Γ Α σ τ → SubtypeTF.CongrPDescRes_m600A D Δ Γ Α σ τ P u := by
  intro n
  induction n with
  | zero =>
      intro m Α σ τ P u hn
      exact absurd hn (Nat.not_lt_zero _)
  | succ n ihn =>
  intro m
  induction m with
  | zero =>
      intro Α σ τ P u hn hm
      exact absurd hm (Nat.not_lt_zero _)
  | succ m ihm =>
  intro Α σ τ P u hn hm hσ hwf h
  have child : ∀ {Α₀ : LftSet} {σ₀ τ₀ : Ty} {P₀ : PathElems}, σ₀.size < σ.size →
      Ty.AtX_m571A σ₀ P₀ u → σ₀.WellFormed D Δ → SubtypeTF D Δ Γ Α₀ σ₀ τ₀ →
      SubtypeTF.CongrPDescRes_m600A D Δ Γ Α₀ σ₀ τ₀ P₀ u := fun {_ _ τ₀ _} hlt hσ₀ hw₀ h₀ =>
    ihn (τ₀.size + 1) (by omega) (Nat.lt_succ_self _) hσ₀ hw₀ h₀
  cases P with
  | nil =>
      cases hσ
      exact .inl ⟨[], τ, Α, .nil h⟩
  | cons e P =>
  have hkeep := h
  cases h with
  | refl he =>
      subst he
      obtain ⟨Α', hcg⟩ := CongrX_m571A.refl (Γ := Γ) (Α := Α) hσ hwf
      exact .inl ⟨_, _, _, CongrP_m595A.ofX hcg⟩
  | ifThenElse h0 h1 hc₀ hc₁ =>
      subst h0 h1
      have hw := Ty.WellFormed.ifThenElse_iff.mp hwf
      cases hσ with
      | ite0 hσ' =>
          exact (child (by simp only [Ty.size]; omega) hσ' hw.2.1 hc₀).down
            fun hc => ⟨_, .ite0 hc₁ hc⟩
      | ite1 hσ' =>
          exact (child (by simp only [Ty.size]; omega) hσ' hw.2.2 hc₁).down
            fun hc => ⟨_, .ite1 hc₀ hc⟩
  | mutBorrow h0 h1 hge hp hc hwfp =>
      subst h0 h1
      simp only [LftVar.monadLift_eq_ofOpt] at hσ hwf ⊢
      cases hσ with
      | mutBorrow hσ' =>
          have hwc := (Ty.WellFormed.mutBorrow_iff.mp hwf).2.2.1
          exact (child (by simp only [Ty.size]; omega) hσ' hwc hc).down
            fun hcg => ⟨_, .mutBorrow hge hp hwfp hcg⟩
  | mutLoan h0 h1 hle hc =>
      subst h0 h1
      simp only [LftVar.monadLift_eq_ofOpt] at hσ hwf ⊢
      cases hσ with
      | mutLoan hσ' =>
          have hwc := (Ty.WellFormed.mutLoan_iff.mp hwf).1
          exact (child (by simp only [Ty.size]; omega) hσ' hwc hc).down
            fun hcg => ⟨_, .mutLoan hle hcg⟩
  | shrLoan h0 h1 hle hc =>
      subst h0 h1
      simp only [LftVar.monadLift_eq_ofOpt] at hσ hwf hc ⊢
      cases hσ with
      | shrLoan hσ' =>
          have hwc := (Ty.WellFormed.shrLoan_iff.mp hwf).1
          exact (child (by simp only [Ty.size]; omega) hσ' hwc hc).down
            fun hcg => ⟨_, .shrLoan hle hcg⟩
  | resLoan h0 h1 hge hle hp hc hf hwfp =>
      subst h0 h1
      simp only [LftVar.monadLift_eq_ofOpt] at hσ hwf ⊢
      have hw := Ty.WellFormed.resLoan_iff.mp hwf
      cases hσ with
      | resFut hσ' =>
          exact (child (by simp only [Ty.size]; omega) hσ' hw.2.2.2.2.1 hf).down
            fun hcg => ⟨_, .resFut hge hle hp hc hwfp hcg⟩
      | resCurL hσ' =>
          exact (child (by simp only [Ty.size]; omega) hσ' hw.2.2.2.1 hc).down
            fun hcg => ⟨_, .resCurL hge hle hp hf hwfp hcg⟩
  | resBorrow h0 h1 hle hge hc hf hwfp =>
      subst h0 h1
      simp only [LftVar.monadLift_eq_ofOpt] at hσ hwf ⊢
      have hw := Ty.WellFormed.resBorrow_iff.mp hwf
      cases hσ with
      | resCur hσ' =>
          exact (child (by simp only [Ty.size]; omega) hσ' hw.2.1 hc).down
            fun hcg => ⟨_, .resCur hle hge hf hwfp hcg⟩
  | @resLoanLeft _ _ _ _ α β τ_p τ_c τ_f e h0 hpc hcf hs hce hf hcont hwp =>
      subst h0
      refine SubtypeTF.CongrPDescRes_m600A.stopRoot hkeep hσ
        (.inr (.inl ⟨α, β, τ_p, τ_c, τ_f, e, by simp only [LftVar.monadLift_eq_ofOpt], ?_, hpc, hcf,
          hs, hce, hf, hwp⟩))
      simpa only [LftVar.monadLift_eq_ofOpt] using hcont
  | @resBorrowLeft _ _ _ _ α β τ_p τ_f h0 hd hcont =>
      subst h0
      simp only [LftVar.monadLift_eq_ofOpt] at hσ hwf hcont hkeep ⊢
      obtain ⟨hpf, hwp, hwff, -, hβ⟩ := Ty.WellFormed.resBorrow_iff.mp hwf
      have hwm : (Ty.mutBorrow (LftVar.ofOpt β) τ_f τ_p).WellFormed D Δ :=
        Ty.WellFormed.mutBorrow_iff.mpr ⟨Compat.symm hpf, hwff, hwp, hβ⟩
      cases hσ with
      | resCur hσ' =>
          rcases child (by simp only [Ty.size]; omega) (.mutBorrow hσ') hwm hcont with
            ⟨Pt, t, Β, hcg⟩ | ⟨P₁, P₂, Pt, u₁, t, Β, hP, hcg, hat, hst⟩
          · exact .inl ⟨Pt, t, Β, .resBorrowL hd hcg⟩
          · cases P₁ with
            | nil =>
                exact SubtypeTF.CongrPDescRes_m600A.stopRoot hkeep (.resCur hσ')
                  (.inr (.inr (.inr (.inr (.inl ⟨α, β, τ_p, τ_f, rfl, hd, hcont⟩)))))
            | cons e₁ P₁' =>
                simp only [List.cons_append, List.cons.injEq] at hP
                obtain ⟨rfl, rfl⟩ := hP
                exact .inr ⟨.loan :: P₁', P₂, Pt, u₁, t, Β, rfl, .resBorrowL hd hcg, hat, hst⟩
  | @resLoanRight _ _ _ _ α β τ_p τ_c τ_f h1 hd _ _ hsub _ _ =>
      subst h1
      refine SubtypeTF.CongrPDescRes_m600A.stopRoot hkeep hσ
        (.inr (.inr (.inl ⟨α, β, τ_p, τ_c, τ_f, by simp only [LftVar.monadLift_eq_ofOpt], hd, ?_⟩)))
      simpa only [LftVar.monadLift_eq_ofOpt] using hsub
  | @resBorrowRight _ _ _ _ α β τ_p τ_f h1 hsub hwτ =>
      subst h1
      simp only [LftVar.monadLift_eq_ofOpt] at hsub hkeep ⊢
      have hlt : Ty.size (.mutBorrow (LftVar.ofOpt β) τ_f τ_p) < m := by
        simp only [Ty.size] at hm ⊢
        omega
      have hstop : SubtypeTF.CongrPDescRes_m600A D Δ Γ Α σ
          (.resBorrow (LftVar.ofOpt α) τ_p (LftVar.ofOpt β) τ_f) (e :: P) u :=
        SubtypeTF.CongrPDescRes_m600A.stopRoot hkeep hσ
          (.inr (.inr (.inr (.inl ⟨α, β, τ_p, τ_f, rfl, hsub⟩))))
      rcases ihm hn hlt hσ hwf hsub with
        ⟨Pt, t, Β, hcg⟩ | ⟨P₁, P₂, Pt, u₁, t, Β, hP, hcg, hat, hst⟩
      · cases Pt with
        | nil => exact hstop
        | cons e' Pt' =>
            cases e' with
            | deref => exact .inl ⟨.loan :: Pt', t, Β, .resBorrowR hcg hwτ⟩
            | field _ => exact hstop
            | loan => exact hstop
      · cases Pt with
        | nil => exact hstop
        | cons e' Pt' =>
            cases e' with
            | deref => exact .inr ⟨P₁, P₂, .loan :: Pt', u₁, t, Β, hP, .resBorrowR hcg hwτ, hat, hst⟩
            | field _ => exact hstop
            | loan => exact hstop
  | shrLoanSubsumed h0 h1 hβ hle hc =>
      subst h0 h1
      simp only [LftVar.monadLift_eq_ofOpt] at hσ hwf ⊢
      cases hσ with
      | shrLoan hσ' =>
          have hwc := (Ty.WellFormed.shrLoan_iff.mp hwf).1
          exact (child (by simp only [Ty.size]; omega) hσ' hwc hc).down
            fun hcg => ⟨_, .shrLoanSub hβ hle hcg⟩
  | box h0 h1 hc =>
      subst h0 h1
      cases hσ with
      | box hσ' =>
          exact (child (by simp only [Ty.size]; omega) hσ' (Ty.WellFormed.box_iff.mp hwf) hc).down
            fun hcg => ⟨_, .box hcg⟩
  | @tuple _ _ _ _ τs τs' h0 h1 hlen hall =>
      subst h0 h1
      cases hσ with
      | @tuple _ i σ₀ _ _ hget hσ' =>
          obtain ⟨hi, e₀⟩ := List.getElem?_eq_some_iff.mp hget
          have hc := hall i hi
          rw [e₀] at hc
          have hget' : τs'[i]? = some τs'[i] := List.getElem?_eq_getElem (hlen ▸ hi)
          have hlt : σ₀.size < (Ty.tuple τs).size := by
            have := Tys.size_lt_of_mem (List.mem_of_getElem? hget)
            simp only [Ty.size]
            omega
          exact (child hlt hσ' (Ty.WellFormed.tuple_iff.mp hwf _ (List.mem_of_getElem? hget))
            hc).down fun hcg => ⟨_, .tuple hget hget' hlen hall hcg⟩
  | @bot _ _ _ _ _ A h0 h1 _ _ _ =>
      subst h0 h1
      exact SubtypeTF.CongrPDescRes_m600A.stopRoot hkeep hσ (.inl (.inl ⟨A, rfl, hkeep⟩))
  | mutBorrowDeadRight h1 hd hf _ hc =>
      exact SubtypeTF.CongrPDescRes_m600A.stopRoot hkeep hσ
        (.inl (.inr (.inr ⟨.inl ⟨_, _, _, h1, hd⟩, hf, h1 ▸ hc⟩)))
  | shrBorrowDeadRight h1 hd hf hc =>
      exact SubtypeTF.CongrPDescRes_m600A.stopRoot hkeep hσ
        (.inl (.inr (.inr ⟨.inr ⟨_, _, h1, hd⟩, hf, h1 ▸ hc⟩)))
  | mutLoanDeadLeft h0 h1 hd hc =>
      subst h0 h1
      simp only [LftVar.monadLift_eq_ofOpt] at hσ hwf ⊢
      cases hσ with
      | mutLoan hσ' =>
          have hwc := (Ty.WellFormed.mutLoan_iff.mp hwf).1
          exact (child (by simp only [Ty.size]; omega) hσ' hwc hc).down
            fun hcg => ⟨_, .mutLoanDL hd hcg⟩
  | shrLoanDeadLeft h0 h1 hd hc =>
      subst h0 h1
      simp only [LftVar.monadLift_eq_ofOpt] at hσ hwf ⊢
      cases hσ with
      | shrLoan hσ' =>
          have hwc := (Ty.WellFormed.shrLoan_iff.mp hwf).1
          exact (child (by simp only [Ty.size]; omega) hσ' hwc hc).down
            fun hcg => ⟨_, .shrLoanDL hd hcg⟩
  | @mutLoanRightForget _ _ _ _ ρ _ τ' h0 h1 hsub hf =>
      subst h0 h1
      by_cases hρ : LftDead Γ ρ
      · rw [LftCtx.kill_eq_of_dead hρ] at hsub
        have hlt : τ'.size < m := by
          simp only [Ty.size] at hm
          omega
        simp only [LftVar.monadLift_eq_ofOpt]
        exact (ihm hn hlt hσ hwf hsub).peel fun hcg => ⟨_, .mutLoanR hcg⟩
      · exact SubtypeTF.CongrPDescRes_m600A.stopRoot hkeep hσ
          (.inl (.inr (.inl ⟨ρ, τ', by simp only [LftVar.monadLift_eq_ofOpt], hρ, hsub, hf⟩)))
  | @mutLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [Ty.size] at hm
        omega
      simp only [LftVar.monadLift_eq_ofOpt]
      exact (ihm hn hlt hσ hwf hsub).peel fun hcg => ⟨_, .mutLoanR hcg⟩
  | @shrLoanRight _ _ _ _ ρ _ τ' h0 h1 hsub =>
      subst h0 h1
      have hlt : τ'.size < m := by
        simp only [Ty.size] at hm
        omega
      simp only [LftVar.monadLift_eq_ofOpt]
      exact (ihm hn hlt hσ hwf hsub).peel fun hcg => ⟨_, .shrLoanR hcg⟩
  | @cons _ _ _ _ T n τs τs' υs υs' h0 h1 hlenτ hcomp hlenυ hall hwf' =>
      subst h0 h1
      cases hσ with
      | @cons _ _ _ _ k σ₀ _ _ hget hσ' =>
          obtain ⟨hk, e₀⟩ := List.getElem?_eq_some_iff.mp hget
          have hc := hall k hk
          rw [e₀] at hc
          have hget' : υs'[k]? = some υs'[k] := List.getElem?_eq_getElem (hlenυ ▸ hk)
          have hlt : σ₀.size < (Ty.cons T n τs υs).size := by
            have := Tys.size_lt_of_mem (List.mem_of_getElem? hget)
            simp only [Ty.size]
            omega
          exact (child hlt hσ' ((Ty.WellFormed.cons_iff.mp hwf).2.2 _
            (List.mem_of_getElem? hget)) hc).down
            fun hcg => ⟨_, .cons hget hget' hlenτ hcomp hlenυ hall hwf' hcg⟩
  | @consAdt _ _ _ _ T T_d n' αs' τs τs' υs τf _ h0 h1 =>
      subst h0 h1
      exact SubtypeTF.CongrPDescRes_m600A.stopRoot hkeep hσ
        (.inr (.inr (.inr (.inr (.inr (.inl ⟨T, n', τs, υs, αs', τs', rfl, rfl⟩))))))
  | @variants _ _ _ _ T τs τs' V V' h0 h1 _ hnone hlen hall =>
      subst h0 h1
      cases hσ with
      | @variants _ _ _ nv υs k σ₀ _ P' hl hk hσ' =>
          obtain ⟨υs', hl'⟩ := Option.ne_none_iff_exists'.mp
            (hnone nv (by rw [hl]; exact Option.some_ne_none _))
          obtain ⟨hkl, e₀⟩ := List.getElem?_eq_some_iff.mp hk
          have hkl' : k < υs'.length := hlen nv υs υs' ⟨hl, hl'⟩ ▸ hkl
          have hc := hall nv υs υs' ⟨hl, hl'⟩ k hkl hkl'
          rw [e₀] at hc
          have hk' : υs'[k]? = some υs'[k] := List.getElem?_eq_getElem hkl'
          have hlt : σ₀.size < (Ty.variants T τs V).size := by
            have h₁ := Tys.size_lt_of_mem (List.mem_of_getElem? hk)
            have h₂ := Variants.size_lt_of_mem (Variants.lookup_mem hl)
            simp only [Ty.size]
            omega
          have hw₀ : σ₀.WellFormed D Δ := by
            rw [← e₀]
            exact (Ty.WellFormed.variants_inv hwf).2 _ _ hl _ hkl
          exact (child hlt hσ' hw₀ hc).downV fun hcg => ⟨_, .variants hwf hkeep hl hl' hk hk'
            (fun _ _ hστ => SubtypeTF.variants_setField2_m600V hD hwf hkeep hl hl' hστ) hcg⟩
  | variantsAdt h0 h1 =>
      subst h0 h1
      exact SubtypeTF.CongrPDescRes_m600A.stopRoot hkeep hσ
        (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl, fun _ _ _ he => by cases he⟩)))))))
  | variantsStruct h0 h1 =>
      subst h0 h1
      exact SubtypeTF.CongrPDescRes_m600A.stopRoot hkeep hσ
        (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl, fun _ _ _ he => by cases he⟩)))))))
  | variantsCons h0 h1 =>
      subst h0 h1
      exact SubtypeTF.CongrPDescRes_m600A.stopRoot hkeep hσ
        (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl, fun _ _ _ he => by cases he⟩)))))))
  | consVariants h0 h1 =>
      subst h0 h1
      exact SubtypeTF.CongrPDescRes_m600A.stopRoot hkeep hσ
        (.inr (.inr (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, _, _, _, rfl, rfl⟩)))))))
  | _ =>
      subst_vars
      cases hσ

end BorrowCheck.BC

end
