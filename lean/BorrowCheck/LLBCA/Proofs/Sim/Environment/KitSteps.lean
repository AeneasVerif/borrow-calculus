module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.KitValue

@[expose] public section

namespace BorrowCheck.LLBCA

open BorrowCheck.BC (LftCtx)

/-! # The invariant kit at the evaluation steps (proof layer)

`reports/bc3-hcs-design-v17.md` R27.16 (KI-c). Per-binding helpers for the step transports of
`Env.SimKitB` (`SimKitHTransports.lean`) at the shapes of the evaluation producers:

* wrappers, leaves, copies and nodes with visible children (`phi_fold_exists`,
  `pmb_anchors_hidden` per value);
* `Env.SimKitH.pushPlain` (R27.26 route (K)): the kit `Env.SimKitH` across pushing a held value with
  no mutable borrow and no hidden lifetime. -/

/-! ### Per-binding monotonicity and class transfer -/

theorem Value.InsideFoldedHidingIn.mono {α₀ : Lifetime} {ch ch' : Finset Lifetime} {v : Value}
    {Q : PathElems} (h : v.InsideFoldedHidingIn α₀ ch Q) (hs : ch ⊆ ch') :
    v.InsideFoldedHidingIn α₀ ch' Q := by
  obtain ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hQ, hr, hη⟩ := h
  exact ⟨Q_f, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hQ, hr,
    hη.imp_right fun ⟨η, hm, hc⟩ => ⟨η, hm, hs hc⟩⟩

/-! ### Assembling the kit -/

/-- The constructed ADT values of a well-formed environment hide nothing. -/
theorem Env.WellFormed.consHides {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    {ad : Bool} (hwf : Env.WellFormed D Δ Γ Ω ad) :
    ∀ b v, (b, v) ∈ Ω.bindings → v.ConsHidesNothing :=
  fun b v hm => (hwf.bindingsWf (b, v) hm).consHidesNothing hwf.declsWf

/-- **The conjuncts `Env.SimKitB` from their per-binding forms.** -/
theorem Env.SimKitB.of_parts {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {Ω : Env}
    (hpfe : Env.PhiFoldExistsIn Ω) (hpmb : Env.PmbAnchorsHiddenIn (Env.hctx Γ Ω) Ω) :
    Env.SimKitB D Δ Γ Ω :=
  ⟨Env.pmbAnchorsHidden_iff_in.mpr hpmb, Env.phiFoldExists_iff_in.mpr hpfe⟩

/-! ### Wrappers -/

/-- `u` wraps `v`: its only child is `v`, at the visible projection `e₀`. -/
def Value.WrapOf (u v : Value) (e₀ : PathElem) : Prop :=
  (∀ e c, u.childAt e = some c ↔ e = e₀ ∧ c = v) ∧ u.visibleChildAt e₀ = some v

theorem Value.WrapOf.read_cases {u v r : Value} {e₀ : PathElem} {Q : PathElems}
    (hw : Value.WrapOf u v e₀) (hr : Read u Q r) :
    (Q = [] ∧ r = u) ∨ ∃ S, Q = e₀ :: S ∧ Read v S r := by
  cases Q with
  | nil => exact .inl ⟨rfl, Read.det hr (.base rfl rfl)⟩
  | cons e S =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hr
      obtain ⟨rfl, rfl⟩ := (hw.1 e c).mp hc
      exact .inr ⟨S, rfl, hcr⟩

theorem Value.WrapOf.read_child {u v : Value} {e₀ : PathElem} (hw : Value.WrapOf u v e₀) :
    Read u [e₀] v :=
  Read.cons_iff.mpr ⟨v, (hw.1 e₀ v).mpr ⟨rfl, rfl⟩, .base rfl rfl⟩

theorem Value.WrapOf.visible {u v : Value} {e₀ : PathElem} (hw : Value.WrapOf u v e₀) :
    u.VisibleAlong [e₀] :=
  Value.visibleAlong_cons.mpr ⟨v, hw.2, Value.visibleAlong_nil v⟩

theorem Value.PhiFoldExistsV.wrap {u v : Value} {e₀ : PathElem} (hw : Value.WrapOf u v e₀)
    (h : Value.PhiFoldExistsV v)
    (hnode : ∀ T n cons hdr τs vs ηs ζ, u = .adt T n cons hdr τs vs ηs ζ true → ηs ≠ []) :
    Value.PhiFoldExistsV u := by
  intro Q T n cons hdr τs vs ηs ζ hr
  rcases hw.read_cases hr with ⟨rfl, he⟩ | ⟨S, rfl, hS⟩
  · exact hnode T n cons hdr τs vs ηs ζ he.symm
  · exact h S T n cons hdr τs vs ηs ζ hS

theorem Value.PmbAnchorsHidden.wrap {K : LftCtx} {u v : Value} {e₀ : PathElem}
    (hw : Value.WrapOf u v e₀) (h : Value.PmbAnchorsHidden K v)
    (hnode : ∀ ℓ α₀ β τ_p_0 τ_p τ_c c, u ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c c) :
    Value.PmbAnchorsHidden K u := by
  intro Q ℓ α₀ β τ_p_0 τ_p τ_c c hr hα
  rcases hw.read_cases hr with ⟨rfl, he⟩ | ⟨S, rfl, hS⟩
  · exact absurd he.symm (hnode ℓ α₀ β τ_p_0 τ_p τ_c c)
  · exact h S ℓ α₀ β τ_p_0 τ_p τ_c c hS hα

/-! ### Fixed-context forms at a new anonymous binding -/

theorem Env.PmbAnchorsHiddenIn.consAnon {K : LftCtx} {Ω : Env} {v : Value}
    (h : Env.PmbAnchorsHiddenIn K Ω) (hv : Value.PmbAnchorsHidden K v) :
    Env.PmbAnchorsHiddenIn K (Env.consAnon v Ω) := by
  intro b u hm
  rw [Env.bindings_consAnon, List.mem_cons] at hm
  rcases hm with he | hm
  · cases he
    exact hv
  · exact h b u hm

theorem Env.PmbAnchorsHiddenIn.of_consAnon {K : LftCtx} {Ω : Env} {v : Value}
    (h : Env.PmbAnchorsHiddenIn K (Env.consAnon v Ω)) : Env.PmbAnchorsHiddenIn K Ω :=
  fun b u hm => h b u (by rw [Env.bindings_consAnon]; exact List.mem_cons_of_mem _ hm)

/-! ### Pushing and popping a value without hidden lifetimes -/

/-- **Pushing a held value without mutable borrow nor hidden lifetime keeps the kit** (the
    `Env.SimKitH` form of `Env.SimKitB.consAnon_plain`, route (K)): `Ω_(u :: H)` is `Ω_H` with
    `u` pushed. `u` reads no mutable borrow, so it adds no subject; the other subjects are the
    source's, shifted by one, with the same exemptions, classes and context (`u` hides nothing and
    anchors nothing). E2's extra premise (`u` endable) is only dropped. -/
theorem Env.SimKitH.pushPlain {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {held : List Value}
    {Ω : Env} {u : Value} (hk : Env.SimKitH D Δ Γ held Ω) (hu : u.hidden = [])
    (hmb : ∀ {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
      {τ_p_0 τ_p : BC.Ty} {w : Value}, ¬ Read u P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hpfe : Value.PhiFoldExistsV u)
    (hpmb : Value.PmbAnchorsHidden (Env.hctx Γ (Env.consAnonList held Ω)) u) :
    Env.SimKitH D Δ Γ (u :: held) Ω := by
  have hT : Env.consAnonList (u :: held) Ω = Env.consAnon u (Env.consAnonList held Ω) := rfl
  have hK : Env.hctx Γ (Env.consAnon u (Env.consAnonList held Ω)) =
      Env.hctx Γ (Env.consAnonList held Ω) := Env.hctx_consAnon_of_hidden_nil hu
  have hHe : (Env.consAnon u (Env.consAnonList held Ω)).hidden = (Env.consAnonList held Ω).hidden := by
    rw [Env.hidden_consAnon, hu, List.nil_append]
  have hAe : (Env.consAnon u (Env.consAnonList held Ω)).anchors =
      (Env.consAnonList held Ω).anchors := by
    rw [Env.anchors_consAnon, Value.anchorList_eq_nil_of_hidden hu, List.nil_append]
  have hC : ∀ α₀, Env.chain (Env.consAnon u (Env.consAnonList held Ω)) α₀ =
      Env.chain (Env.consAnonList held Ω) α₀ := Env.chain_congr hHe hAe
  have hF : Env.frz Γ (Env.consAnon u (Env.consAnonList held Ω)) =
      Env.frz Γ (Env.consAnonList held Ω) := by
    unfold Env.frz
    exact Env.prot_congr (Γ := ⟨Γ.frozen, Γ.frozen, ∅, fun _ h => h, fun c h => by simp at h⟩)
      (Γ' := ⟨Γ.frozen, Γ.frozen, ∅, fun _ h => h, fun c h => by simp at h⟩) rfl hHe hAe
  -- a subject of the target is a source subject at the next index
  have hshift : ∀ {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value},
      EnvRead (Env.consAnon u (Env.consAnonList held Ω)) π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) →
      ∃ k P, π_b = ⟨k + 1, P⟩ ∧
        EnvRead (Env.consAnonList held Ω) ⟨k, P⟩ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
    rintro ⟨pos, P⟩ ℓ α₀ τ_p_0 τ_p w hr
    cases pos with
    | zero => exact absurd (consAnon_envRead_zero.mp hr) hmb
    | succ k => exact ⟨k, P, rfl, consAnon_envRead_succ.mp hr⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [hT, Env.pmbAnchorsHidden_iff_in, hK]
    exact (Env.pmbAnchorsHidden_iff_in.mp hk.pmbAnchorsHidden).consAnon hpmb
  · rw [hT, Env.phiFoldExists_iff_in]
    exact (Env.phiFoldExists_iff_in.mp hk.phiFoldExists).consAnon hpfe
  · intro π_b ℓ α₀ τ_p_0 τ_p w hr hex ho hvis hh hp hnf
    obtain ⟨k, P, rfl, hr₀⟩ := hshift hr
    have hP : Env.prot Γ (Env.consAnon u (Env.consAnonList held Ω)) =
        Env.prot Γ (Env.consAnonList held Ω) := Env.prot_congr rfl hHe hAe
    rw [hT, Env.insideFoldedHidingChain_consAnon_succ (hC α₀)] at hex
    rw [hT] at ho hvis hh hp hnf ⊢
    rw [hK]
    rw [hF] at hnf
    rw [hP] at hp
    rw [hHe] at hh
    refine hk.outerProtForms ⟨k, P⟩ ℓ α₀ τ_p_0 τ_p w hr₀ hex
      (Env.outsideCurFrame_consAnon_succ.mp ho) (fun hv => hvis ?_) hh hp hnf
    simpa [Env.VisiblePath, Env.bindings_consAnon] using hv

/-! ### Leaves and copies -/

theorem Value.PmbAnchorsHidden.of_leafNode {K : LftCtx} {v : Value} (hleaf : ∀ e, v.childAt e = none)
    (hnode : ∀ ℓ α₀ β τ_p_0 τ_p τ_c c, v ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c c) :
    Value.PmbAnchorsHidden K v := by
  intro Q ℓ α₀ β τ_p_0 τ_p τ_c c hr _
  obtain ⟨-, he⟩ := Read.eq_of_leaf hleaf hr
  exact absurd he.symm (hnode ℓ α₀ β τ_p_0 τ_p τ_c c)

theorem Value.PhiFoldExistsV.of_node {v : Value}
    (hroot : ∀ T n cons hdr τs vs ηs ζ, v = .adt T n cons hdr τs vs ηs ζ true → ηs ≠ [])
    (hch : ∀ e c, v.childAt e = some c → Value.PhiFoldExistsV c) : Value.PhiFoldExistsV v := by
  intro Q T n cons hdr τs vs ηs ζ hr
  cases Q with
  | nil => exact hroot T n cons hdr τs vs ηs ζ (Read.det hr (.base rfl rfl)).symm
  | cons e S =>
      obtain ⟨c, hc, hcS⟩ := Read.cons_iff.mp hr
      exact hch e c hc S T n cons hdr τs vs ηs ζ hcS

theorem Value.PhiFoldExistsV.child {v c : Value} {e : PathElem} (h : Value.PhiFoldExistsV v)
    (hc : v.childAt e = some c) : Value.PhiFoldExistsV c :=
  h.read (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)

/-- **A copy keeps `phi_fold_exists`**: Copy-Adt copies `φ` only from a source fold with the same
    (empty) hidden lifetimes. -/
theorem Copy.phiFoldExists {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : LftCtx} {v v' : Value}
    (hcopy : Copy D Δ Γ v v') (h : Value.PhiFoldExistsV v) : Value.PhiFoldExistsV v' := by
  induction hcopy with
  | var hv hout _ _ ih =>
      subst hv hout
      refine Value.PhiFoldExistsV.of_node (fun _ _ _ _ _ _ _ _ he => by cases he) ?_
      intro e c hc
      cases e with
      | var =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih (h.child (e := .var) rfl)
      | _ => simp [Value.childAt] at hc
  | lit hv hout | literalValue hv hout _ | shrBorrow hv hout _ _ | fnPtr hv hout _ _ _ =>
      subst hout
      exact Value.PhiFoldExistsV.of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ _ _ he => by cases he)
  | symbolicElim hv hout _ _ =>
      subst hout
      exact Value.PhiFoldExistsV.of_leaf (fun e => by cases e with | deref | loan | bot | var | cycle | field | ifThenElse => rfl)
        (fun _ _ _ _ _ _ _ _ he => by cases he)
  | tuple hv hout hlen _ ih =>
      subst hv hout
      refine Value.PhiFoldExistsV.of_node (fun _ _ _ _ _ _ _ _ he => by cases he) ?_
      intro e c hc
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact ih i (by omega) (h.child (e := .field i)
            (by simp only [Value.childAt]; exact List.getElem?_eq_getElem (by omega)))
      | _ => simp [Value.childAt] at hc
  | adt hv hout hlen _ _ _ _ hφ _ _ _ ih =>
      subst hv hout
      refine Value.PhiFoldExistsV.of_node ?_ ?_
      · intro T' n' cons'' hdr' τs'' vs'' ηs'' ζ'' he
        injection he with _ _ _ _ _ _ hη _ hφ'
        subst hη
        rw [hφ] at hφ'
        simp only [Bool.and_eq_true] at hφ'
        exact absurd rfl (h [] _ _ _ _ _ _ _ _ (by rw [hφ'.1]; exact .base rfl rfl))
      · intro e c hc
        cases e with
        | field i =>
            simp only [Value.childAt] at hc
            obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
            exact ih i (by omega) (h.child (e := .field i)
              (by simp only [Value.childAt]; exact List.getElem?_eq_getElem (by omega)))
        | _ => simp [Value.childAt] at hc
  | adtVariants hv hout hlen _ _ _ _ _ _ _ _ _ _ _ ih =>
      subst hv hout
      refine Value.PhiFoldExistsV.of_node (fun _ _ _ _ _ _ _ _ he => by cases he) ?_
      intro e c hc
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.mp hc
          exact ih i (by omega) (h.child (e := .field i)
            (by simp only [Value.childAt]; exact List.getElem?_eq_getElem (by omega)))
      | _ => simp [Value.childAt] at hc
  | variantsSkip hv _ ih =>
      subst hv
      refine ih (Value.PhiFoldExistsV.of_node (fun _ _ _ _ _ _ _ _ he => by cases he) ?_)
      intro e c hc
      cases e with
      | field i =>
          simp only [Value.childAt] at hc
          exact h.child (e := .field i) (by simp only [Value.childAt]; exact hc)
      | _ => simp [Value.childAt] at hc
  | shrLoan hv _ ih | virtualMutLoanSkip hv _ ih | fakeMutLoanSkip hv _ ih
  | activatedResBorrowSkip hv _ ih | activatedResLoanSkip hv _ ih =>
      subst hv
      exact ih (h.child (e := .loan) rfl)
  | botSkip hv _ ih =>
      subst hv
      exact ih (h.child (e := .bot) rfl)
  | deadMutBorrowSkip hv _ ih =>
      subst hv
      exact ih (h.child (e := .bot) rfl)
  | deadShrBorrowSkip hv _ ih =>
      subst hv
      exact ih (h.child (e := .bot) rfl)
  | ifThenElseSkip hv _ ih =>
      subst hv
      exact ih (h.child (e := .ifThenElse) rfl)
  | ifThenElse hv hout _ _ _ ih =>
      subst hv hout
      refine Value.PhiFoldExistsV.of_node (fun _ _ _ _ _ _ _ _ he => by cases he) ?_
      intro e c hc
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact ih (h.child (e := .ifThenElse) rfl)
      | _ => simp [Value.childAt] at hc

/-! ### Nodes whose children are all visible -/

theorem Value.PmbAnchorsHidden.of_node {K : LftCtx} {w : Value}
    (hnode : ∀ ℓ α₀ β τ_p_0 τ_p τ_c c, w ≠ .pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c c)
    (hch : ∀ e c, w.childAt e = some c → Value.PmbAnchorsHidden K c) :
    Value.PmbAnchorsHidden K w := by
  intro Q ℓ α₀ β τ_p_0 τ_p τ_c c hr hα
  cases Q with
  | nil => exact absurd (Read.det hr (.base rfl rfl)).symm (hnode ℓ α₀ β τ_p_0 τ_p τ_c c)
  | cons e S =>
      obtain ⟨d, hd, hdS⟩ := Read.cons_iff.mp hr
      exact hch e d hd S ℓ α₀ β τ_p_0 τ_p τ_c c hdS hα

/-! ### Collapsing the stack into a tuple or a constructor application -/

theorem Env.consHides_of_consAnon {Ω : Env} {u : Value}
    (h : ∀ b v, (b, v) ∈ (Env.consAnon u Ω).bindings → v.ConsHidesNothing) :
    ∀ b v, (b, v) ∈ Ω.bindings → v.ConsHidesNothing :=
  fun b v hm => h b v (by rw [Env.bindings_consAnon]; exact List.mem_cons_of_mem _ hm)

/-! ### Moving the value of a visible place onto the stack -/

end BorrowCheck.LLBCA

end
