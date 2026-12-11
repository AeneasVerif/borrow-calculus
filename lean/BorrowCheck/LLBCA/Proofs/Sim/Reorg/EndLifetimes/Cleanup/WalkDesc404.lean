module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.EscWrap404
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldWrapV

/-!
# B-ST: the field descent's target is a `StructAtD` image (round m404B)

`reports/bc3-wI-m381.md` cp. 4 (B-ST): along a loan-spine path of a fold field, the target node
reached by the descent of the field's own trans-free typing is the `Value.StructAtD D true` image
of the declared field type at the same path. The descent here (`wdesc_m404B`) is
`arlDesc_m329A` (`Cleanup/ArlDescent329.lean`) to an ARBITRARY node, carrying the image
(`WDImg_m404B`): a `StructAtD` derivation reaching a type from which the current target is
obtained by the target-side peels (`BC.Ty.TPeel_m404B`). The image is lost (`Value.ResMis_m404B`)
only where the derivation crosses a node holding a live reservation by Subtype-ReservedLoan-Left
or peels Subtype-ReservedLoan-Right there (`StructAtD` passes a live reservation only by its
current, `Value.StructAtD.resLoanCur`, and never peels a reserved-loan type at it).

Proof-only; no rule, invariant or row changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-- Proof-only (round m404B): **the target-side peels** of the descent — the type-level mutable,
    shared and reserved loan layers and the reserved-borrow reversal. -/
inductive BC.Ty.TPeel_m404B : BC.Ty → BC.Ty → Prop
  | refl {X : BC.Ty} : BC.Ty.TPeel_m404B X X
  | mutLoan {a : Option BC.LftVar} {τ t : BC.Ty} :
      BC.Ty.TPeel_m404B τ t → BC.Ty.TPeel_m404B (.mutLoan a τ) t
  | shrLoan {a : Option BC.LftVar} {τ t : BC.Ty} :
      BC.Ty.TPeel_m404B τ t → BC.Ty.TPeel_m404B (.shrLoan a τ) t
  | resLoan {a b : Option BC.LftVar} {p c f t : BC.Ty} :
      BC.Ty.TPeel_m404B (.mutLoan b f) t → BC.Ty.TPeel_m404B (.resLoan a p c b f) t
  | resBorrow {a b : Option BC.LftVar} {p f t : BC.Ty} :
      BC.Ty.TPeel_m404B (.mutBorrow b f p) t → BC.Ty.TPeel_m404B (.resBorrow a p b f) t

/-- Proof-only (round m404B): **the image is lost**: a node at a strict prefix of `P` holds a live
    reservation. -/
def Value.ResMis_m404B (v : Value) (P : PathElems) : Prop :=
  ∃ (P₀ : PathElems) (e : PathElem) (P₀' : PathElems) (M : Value),
    P = P₀ ++ e :: P₀' ∧ Read v P₀ M ∧ M.HoldsLiveRes

/-- Proof-only (round m404B): **the image of the target `t'` reached at `P` from the type `t` of
    `v`**: at the node itself (`P = []`) `t'` is a peel of `t`; below it some `StructAtD` image
    `X` of `t` at `P` peels to `t'`; or the image is lost. -/
def WDImg_m404B (D : BC.DeclCtx) (v : Value) (t : BC.Ty) (P : PathElems) (t' : BC.Ty) : Prop :=
  ((P = [] → BC.Ty.TPeel_m404B t t') ∧
    (P ≠ [] → ∃ X, Value.StructAtD D true v t P X ∧ BC.Ty.TPeel_m404B X t')) ∨
  v.ResMis_m404B P

/-- Proof-only (round m404B): **the outcome of the descent of `v ≤ t` (at `A`) along `P`**: the
    node at `P` reached, typed `N ≤ t'` at `A'` with its image and the rebuild of `v ≤ t` from any
    node below `t'`; or a stop strictly above it, at a forgetting rule or
    Subtype-MutableLoan-RightForget at a live lifetime (`ArlEscRule_m329A`), with its image and
    rebuild. -/
def WDRes_m404B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value) (P : PathElems)
    (A : BC.LftSet) (t : BC.Ty) : Prop :=
  (∃ (N : Value) (t' : BC.Ty) (A' : BC.LftSet), Read v P N ∧ BC.SubtypeTF D Δ Γ A' N.toBC t' ∧
    WDImg_m404B D v t P t' ∧
    ∀ u v', BC.SubtypeTF D Δ Γ A' u.toBC t' → Write v P u v' → BC.SubtypeTF D Δ Γ A v'.toBC t) ∨
  (∃ (P₁ : PathElems) (e : PathElem) (P₂ : PathElems) (N : Value) (A₁ : BC.LftSet) (t₁ : BC.Ty),
    P = P₁ ++ e :: P₂ ∧ Read v P₁ N ∧ BC.SubtypeTF D Δ Γ A₁ N.toBC t₁ ∧ WDImg_m404B D v t P₁ t₁ ∧
    (∀ u v', BC.SubtypeTF D Δ Γ A₁ u.toBC t₁ → Write v P₁ u v' → BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
    ArlEscRule_m329A D Δ Γ A₁ N.toBC t₁ (e :: P₂))

/-! ### `StructAtD` helpers -/

section SAD

variable {D : BC.DeclCtx}

/-- Below a `⊥` type at the end of a path the image is that `⊥`. -/
theorem Value.StructAtD.nil_bot_m404B {lt : Bool} {v : Value} {A Y : BC.Ty}
    (h : Value.StructAtD D lt v (.bot A) [] Y) : Y = .bot A := by
  cases h with
  | nil => rfl
  | botBelow _ => rfl

/-- **Extending a `StructAtD` derivation at its end node** (round m404B): the end node's image
    `X` is continued (at the empty path) to `Y`; at a `⊥` end the image stays. -/
theorem Value.StructAtD.endExt_m404B {lt : Bool} {v : Value} {τ : BC.Ty} {P : PathElems}
    {X Y : BC.Ty} (h : Value.StructAtD D lt v τ P X)
    (hY : ∀ N, Read v P N → Value.StructAtD D lt N X [] Y) (hbot : ∀ A, X = .bot A → Y = X) :
    Value.StructAtD D lt v τ P Y := by
  induction h generalizing Y with
  | nil => exact hY _ (.base rfl rfl)
  | tyIte hlt h₀ h₁ _ _ =>
      rw [hbot _ rfl]
      exact .tyIte hlt h₀ h₁
  | botBelow hlt =>
      rw [hbot _ rfl]
      exact .botBelow hlt
  | tyMutLoan hlt _ ih => exact .tyMutLoan hlt (ih hY hbot)
  | tyShrLoan hlt _ ih => exact .tyShrLoan hlt (ih hY hbot)
  | tyMutLoanE _ ih => exact .tyMutLoanE (ih hY hbot)
  | tyShrLoanE _ ih => exact .tyShrLoanE (ih hY hbot)
  | tyResLoan hlt hn _ ih => exact .tyResLoan hlt hn (ih hY hbot)
  | resLoanCur hlt _ ih =>
      exact .resLoanCur hlt (ih (fun N hN => hY N (Read.cons_iff.mpr ⟨_, rfl, hN⟩)) hbot)
  | ite _ ih => exact .ite (ih (fun N hN => hY N (Read.cons_iff.mpr ⟨_, rfl, hN⟩)) hbot)
  | vIte _ ih => exact .vIte (ih (fun N hN => hY N (Read.cons_iff.mpr ⟨_, rfl, hN⟩)) hbot)
  | vLoan hc hsp hnl _ ih =>
      exact .vLoan hc hsp hnl (ih (fun N hN => hY N (Read.cons_iff.mpr ⟨_, hc, hN⟩)) hbot)
  | box _ ih => exact .box (ih (fun N hN => hY N (Read.cons_iff.mpr ⟨_, rfl, hN⟩)) hbot)
  | mutBorrow _ ih =>
      exact .mutBorrow (ih (fun N hN => hY N (Read.cons_iff.mpr ⟨_, rfl, hN⟩)) hbot)
  | resBorrow hlt _ ih =>
      exact .resBorrow hlt (ih (fun N hN => hY N (Read.cons_iff.mpr ⟨_, rfl, hN⟩)) hbot)
  | tuple hw hτ _ ih =>
      exact .tuple hw hτ (ih (fun N hN => hY N (Read.cons_iff.mpr ⟨_, hw, hN⟩)) hbot)
  | cons hw hυ _ ih =>
      exact .cons hw hυ (ih (fun N hN => hY N (Read.cons_iff.mpr ⟨_, hw, hN⟩)) hbot)
  | variants hltV hnV hw hυ _ ih =>
      exact .variants hltV hnV hw hυ (ih (fun N hN => hY N (Read.cons_iff.mpr ⟨_, hw, hN⟩)) hbot)
  | vField hltV hw hυ _ ih =>
      exact .vField hltV hw hυ (ih (fun N hN => hY N (Read.cons_iff.mpr ⟨_, hw, hN⟩)) hbot)
  | adt hT hw hτ _ ih =>
      exact .adt hT hw hτ (ih (fun N hN => hY N (Read.cons_iff.mpr ⟨_, hw, hN⟩)) hbot)

/-- **A mutable-borrow image below a reserved-borrow type** (round m404B): the reversal
    Subtype-ReservedBorrow-Right is followed by `StructAtD` at the borrow's dereference, or kept
    as a peel when the path ends before it. -/
theorem Value.StructAtD.toResBorrow_m404B {v : Value} {P : PathElems} {X : BC.Ty}
    {a b : Option BC.LftVar} {p f : BC.Ty}
    (h : Value.StructAtD D true v (.mutBorrow b f p) P X) :
    ∃ X', Value.StructAtD D true v (.resBorrow a p b f) P X' ∧
      ∀ t, BC.Ty.TPeel_m404B X t → BC.Ty.TPeel_m404B X' t := by
  generalize ht : BC.Ty.mutBorrow b f p = t at h
  induction h with
  | nil =>
      subst ht
      exact ⟨_, .nil, fun _ h => .resBorrow h⟩
  | tyIte | botBelow | tyMutLoan | tyShrLoan | tyMutLoanE | tyShrLoanE | tyResLoan
  | resLoanCur | ite | box | resBorrow | tuple | cons | adt | variants => cases ht
  | vField _ _ hυ _ _ =>
      subst ht
      cases hυ
  | vIte _ ih =>
      obtain ⟨X', h', hp⟩ := ih ht
      exact ⟨X', .vIte h', hp⟩
  | vLoan hc hsp hnl _ ih =>
      obtain ⟨X', h', hp⟩ := ih ht
      exact ⟨X', .vLoan hc hsp hnl h', hp⟩
  | mutBorrow h' _ =>
      cases ht
      exact ⟨_, .resBorrow rfl h', fun _ h => h⟩

/-- **A reserved-loan image below a mutable-loan one** (round m404B): Subtype-ReservedLoan-Right
    is followed by `StructAtD`'s future step at a node holding no live reservation, or kept as a
    peel when the path ends before a type-level step. -/
theorem Value.StructAtD.toResLoan_m404B {v : Value} {P : PathElems} {X : BC.Ty}
    {a b : Option BC.LftVar} {p c f : BC.Ty} (hP : v.LoanSpineAlong false P)
    (hn : ¬ v.HoldsLiveRes) (h : Value.StructAtD D true v (.mutLoan b f) P X) :
    ∃ X', Value.StructAtD D true v (.resLoan a p c b f) P X' ∧
      ∀ t, BC.Ty.TPeel_m404B X t → BC.Ty.TPeel_m404B X' t := by
  generalize ht : BC.Ty.mutLoan b f = t at h
  induction h with
  | nil =>
      subst ht
      exact ⟨_, .nil, fun _ h => .resLoan h⟩
  | tyIte | botBelow | tyShrLoan | tyShrLoanE | tyResLoan | resLoanCur | ite | box | mutBorrow
  | resBorrow | tuple | cons | adt | variants => cases ht
  | vField _ _ hυ _ _ =>
      subst ht
      cases hυ
  | tyMutLoan hlt h' _ =>
      cases ht
      exact ⟨_, .tyResLoan hlt hn h', fun _ h => h⟩
  | tyMutLoanE h' _ =>
      cases ht
      exact ⟨_, .tyResLoan rfl hn h', fun _ h => h⟩
  | @vIte s b' w τi τ' τ u P' h' ih =>
      have hP' : w.LoanSpineAlong false P' := hP
      have hn' : ¬ w.HoldsLiveRes := hn
      obtain ⟨X', h'', hp⟩ := ih hP' hn' ht
      exact ⟨X', .vIte h'', hp⟩
  | @vLoan v' w τ u P' hc hsp hnl h' ih =>
      have key : w.LoanSpineAlong false P' ∧ ¬ w.HoldsLiveRes := by
        cases v' with
        | fakeMutLoan a' w' =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨hP, hn⟩
        | shrLoan vis ℓ a' w' =>
            simp only [Value.childAt, Option.some.injEq] at hc
            subst hc
            exact ⟨hP, hn⟩
        | resLoan res ℓ a₀ a' τp w' vis' b₀ b' τf τs =>
            cases res with
            | true => exact absurd trivial hnl
            | false => exact hP.elim
        | activatedResLoan | activatedResBorrow => exact absurd hP.1 Bool.false_ne_true
        | virtualMutLoan | cyclicResLoan => exact hP.elim
        | lit | var | tuple | variants | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan
        | cyclicMutBorrow | pinnedMutBorrow | shrBorrow | deadShrBorrow
        | resBorrow | cyclicResBorrow | box | adt | bot | fnPtr | ifThenElse =>
            simp [Value.childAt] at hc
      obtain ⟨X', h'', hp⟩ := ih key.1 key.2 ht
      exact ⟨X', .vLoan hc hsp hnl h'', hp⟩

/-- **The end of a peel at a node holding no live reservation, to a mutable-loan type**
    (round m404B): `StructAtD` reaches it from the peeled type, unless the loan is the future
    loan layer of a reserved-loan type. -/
theorem BC.Ty.TPeel_m404B.toSAD_m404B {N : Value} (hn : ¬ N.HoldsLiveRes) :
    ∀ {X : BC.Ty} {a : Option BC.LftVar} {τ' : BC.Ty}, BC.Ty.TPeel_m404B X (.mutLoan a τ') →
      Value.StructAtD D true N X [] (.mutLoan a τ') ∨
      ∃ (a₀ : Option BC.LftVar) (p c : BC.Ty), BC.Ty.TPeel_m404B X (.resLoan a₀ p c a τ')
  | _, _, _, .refl => .inl .nil
  | _, _, _, .mutLoan h => (BC.Ty.TPeel_m404B.toSAD_m404B hn h).imp (fun h' => .tyMutLoan rfl h')
      fun ⟨a₀, p, c, h'⟩ => ⟨a₀, p, c, .mutLoan h'⟩
  | _, _, _, .shrLoan h => (BC.Ty.TPeel_m404B.toSAD_m404B hn h).imp (fun h' => .tyShrLoan rfl h')
      fun ⟨a₀, p, c, h'⟩ => ⟨a₀, p, c, .shrLoan h'⟩
  | _, _, _, .resLoan (a := a₀) (p := p) (c := c) h => by
      cases h with
      | refl => exact .inr ⟨a₀, p, c, .refl⟩
      | mutLoan h' =>
          rcases BC.Ty.TPeel_m404B.toSAD_m404B hn h' with h'' | ⟨a₁, p₁, c₁, h''⟩
          · exact .inl (.tyResLoan rfl hn h'')
          · exact .inr ⟨a₁, p₁, c₁, .resLoan (.mutLoan h'')⟩
  | _, _, _, .resBorrow h => by cases h

end SAD

/-! ### The descent's steps -/

namespace WDRes_m404B

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}

/-- The descent reaches the node itself. -/
theorem reach {v : Value} {A : BC.LftSet} {t : BC.Ty} (hs : BC.SubtypeTF D Δ Γ A v.toBC t) :
    WDRes_m404B D Δ Γ v [] A t :=
  .inl ⟨v, t, A, .base rfl rfl, hs, .inl ⟨fun _ => .refl, fun h => absurd rfl h⟩,
    fun u v' hu hw => by
      rw [Write.det hw (.base rfl rfl)]
      exact hu⟩

/-- The descent stops at the node itself (the path continuing below). -/
theorem here {v : Value} {e : PathElem} {P : PathElems} {A : BC.LftSet} {t : BC.Ty}
    (hs : BC.SubtypeTF D Δ Γ A v.toBC t) (hrule : ArlEscRule_m329A D Δ Γ A v.toBC t (e :: P)) :
    WDRes_m404B D Δ Γ v (e :: P) A t :=
  .inr ⟨[], e, P, v, A, t, rfl, .base rfl rfl, hs,
    .inl ⟨fun _ => .refl, fun h => absurd rfl h⟩, fun u v' hu hw => by
      rw [Write.det hw (.base rfl rfl)]
      exact hu, hrule⟩

/-- **A target-side peel at the node** (the path continuing below), the image followed by
    `StructAtD` (`himg`). -/
theorem peel {v : Value} {e : PathElem} {P : PathElems} {A A' : BC.LftSet} {t t' : BC.Ty}
    (h : WDRes_m404B D Δ Γ v (e :: P) A' t')
    (hr : ∀ w, BC.SubtypeTF D Δ Γ A' w t' → BC.SubtypeTF D Δ Γ A w t)
    (hpe : ∀ s, BC.Ty.TPeel_m404B t' s → BC.Ty.TPeel_m404B t s)
    (hPs : v.LoanSpineAlong false (e :: P))
    (himg : ∀ (Q : PathElems) X, Q ≠ [] → v.LoanSpineAlong false Q →
      Value.StructAtD D true v t' Q X →
      (∃ X', Value.StructAtD D true v t Q X' ∧
        ∀ s, BC.Ty.TPeel_m404B X s → BC.Ty.TPeel_m404B X' s) ∨ v.ResMis_m404B Q) :
    WDRes_m404B D Δ Γ v (e :: P) A t := by
  have hI : ∀ {Q : PathElems} {t₁ : BC.Ty}, v.LoanSpineAlong false Q → WDImg_m404B D v t' Q t₁ →
      WDImg_m404B D v t Q t₁ := by
    intro Q t₁ hQs hi
    rcases hi with ⟨h0, h1⟩ | hm
    · by_cases hQ : Q = []
      · exact .inl ⟨fun _ => hpe _ (h0 hQ), fun h => absurd hQ h⟩
      · obtain ⟨X, hX, hp⟩ := h1 hQ
        rcases himg Q X hQ hQs hX with ⟨X', hX', hp'⟩ | hm
        · exact .inl ⟨fun h => absurd h hQ, fun _ => ⟨X', hX', hp' _ hp⟩⟩
        · exact .inr hm
    · exact .inr hm
  rcases h with ⟨N, t₁, A₁, hrN, hs, hi, hreb⟩ | ⟨P₁, e', P₂, N, A₁, t₁, hP, hrN, hs, hi, hreb, hrule⟩
  · exact .inl ⟨N, t₁, A₁, hrN, hs, hI hPs hi, fun u v' hu hw => hr _ (hreb u v' hu hw)⟩
  · have hP₁s : v.LoanSpineAlong false P₁ :=
      Value.LoanSpineAlong.prefix_m322B (S := e' :: P₂) (hP ▸ hPs)
    exact .inr ⟨P₁, e', P₂, N, A₁, t₁, hP, hrN, hs, hI hP₁s hi,
      fun u v' hu hw => hr _ (hreb u v' hu hw), hrule⟩

/-- **A target-side peel at a node holding a live reservation**: the image below is lost. -/
theorem peelMis {v : Value} {e : PathElem} {P : PathElems} {A A' : BC.LftSet} {t t' : BC.Ty}
    (h : WDRes_m404B D Δ Γ v (e :: P) A' t')
    (hr : ∀ w, BC.SubtypeTF D Δ Γ A' w t' → BC.SubtypeTF D Δ Γ A w t)
    (hpe : ∀ s, BC.Ty.TPeel_m404B t' s → BC.Ty.TPeel_m404B t s) (hn : v.HoldsLiveRes)
    (hPs : v.LoanSpineAlong false (e :: P)) :
    WDRes_m404B D Δ Γ v (e :: P) A t :=
  h.peel hr hpe hPs fun Q _ hQ _ _ => .inr (by
    obtain ⟨e₀, Q', rfl⟩ := List.exists_cons_of_ne_nil hQ
    exact ⟨[], e₀, Q', v, rfl, .base rfl rfl, hn⟩)

/-- **One step down** into the child `c` at `e`, the congruence rebuilding the node from any
    rewritten child below the child's target, `StructAtD` following the step (`hstep`), or the
    image lost (`hmis`: the node holds a live reservation). -/
theorem child {v c : Value} {e : PathElem} {P : PathElems} {A A' : BC.LftSet} {t t' : BC.Ty}
    (hc : v.childAt e = some c)
    (hcong : ∀ c', BC.SubtypeTF D Δ Γ A' c'.toBC t' →
      BC.SubtypeTF D Δ Γ A (v.setChildTuD e c').toBC t)
    (hstep : (∀ (Q : PathElems) X, Value.StructAtD D true c t' Q X →
      Value.StructAtD D true v t (e :: Q) X) ∨ v.HoldsLiveRes)
    (h : WDRes_m404B D Δ Γ c P A' t') :
    WDRes_m404B D Δ Γ v (e :: P) A t := by
  have hI : ∀ {Q : PathElems} {t₁ : BC.Ty}, WDImg_m404B D c t' Q t₁ →
      WDImg_m404B D v t (e :: Q) t₁ := by
    intro Q t₁ hi
    rcases hstep with hstep | hn
    · rcases hi with ⟨h0, h1⟩ | ⟨P₀, e₀, P₀', M, rfl, hrM, hM⟩
      · refine .inl ⟨fun h => (by cases h), fun _ => ?_⟩
        by_cases hQ : Q = []
        · subst hQ
          exact ⟨t', hstep [] t' .nil, h0 rfl⟩
        · obtain ⟨X, hX, hp⟩ := h1 hQ
          exact ⟨X, hstep Q X hX, hp⟩
      · exact .inr ⟨e :: P₀, e₀, P₀', M, rfl, Read.cons_iff.mpr ⟨c, hc, hrM⟩, hM⟩
    · exact .inr ⟨[], e, Q, v, rfl, .base rfl rfl, hn⟩
  rcases h with ⟨N, t₁, A₁, hrN, hs, hi, hreb⟩ | ⟨P₁, e', P₂, N, A₁, t₁, hP, hrN, hs, hi, hreb, hrule⟩
  · refine .inl ⟨N, t₁, A₁, Read.cons_iff.mpr ⟨c, hc, hrN⟩, hs, hI hi, fun u v' hu hw => ?_⟩
    obtain ⟨c₀, c', hc₀, hw', rfl⟩ := Write.cons_tuD hw
    rw [hc] at hc₀
    cases hc₀
    exact hcong c' (hreb u c' hu hw')
  · refine .inr ⟨e :: P₁, e', P₂, N, A₁, t₁, by simp [hP], Read.cons_iff.mpr ⟨c, hc, hrN⟩, hs,
      hI hi, fun u v' hu hw => ?_, hrule⟩
    obtain ⟨c₀, c', hc₀, hw', rfl⟩ := Write.cons_tuD hw
    rw [hc] at hc₀
    cases hc₀
    exact hcong c' (hreb u c' hu hw')

/-! #### The target-side rules -/

section Tgt

variable {v : Value} {e : PathElem} {P : PathElems} {A : BC.LftSet} {t : BC.Ty}

theorem mutLoanRight {a : Option Lifetime} {τ τ' : BC.Ty}
    (hPs : v.LoanSpineAlong false (e :: P))
    (ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' v.toBC t' →
      WDRes_m404B D Δ Γ v (e :: P) A' t')
    (h0 : v.toBC = τ) (h1 : t = .mutLoan a τ') (h : BC.SubtypeTF D Δ Γ A τ τ') :
    WDRes_m404B D Δ Γ v (e :: P) A t := by
  subst h0 h1
  exact (ih A τ' (ABS.sz_mutLoan _ _) h).peel (fun w hw => .mutLoanRight rfl rfl hw)
    (fun _ hp => .mutLoan hp) hPs fun _ X _ _ hX => .inl ⟨X, .tyMutLoan rfl hX, fun _ h => h⟩

theorem shrLoanRight {a : Option Lifetime} {τ τ' : BC.Ty}
    (hPs : v.LoanSpineAlong false (e :: P))
    (ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' v.toBC t' →
      WDRes_m404B D Δ Γ v (e :: P) A' t')
    (h0 : v.toBC = τ) (h1 : t = .shrLoan a τ') (h : BC.SubtypeTF D Δ Γ (insert a A) τ τ') :
    WDRes_m404B D Δ Γ v (e :: P) A t := by
  subst h0 h1
  exact (ih _ τ' (ABS.sz_shrLoan _ _) h).peel (fun w hw => .shrLoanRight rfl rfl hw)
    (fun _ hp => .shrLoan hp) hPs fun _ X _ _ hX => .inl ⟨X, .tyShrLoan rfl hX, fun _ h => h⟩

theorem resLoanRight {a b : Option Lifetime} {p c f : BC.Ty}
    (hPs : v.LoanSpineAlong false (e :: P))
    (ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' v.toBC t' →
      WDRes_m404B D Δ Γ v (e :: P) A' t')
    (h1 : t = .resLoan a p c b f) (hd : BC.LftDead Γ a) (hc1 : BC.Compat D p c)
    (hc2 : BC.Compat D c f) (h : BC.SubtypeTF D Δ Γ A v.toBC (.mutLoan b f))
    (hw1 : p.WellFormed D Δ) (hw2 : c.WellFormed D Δ) :
    WDRes_m404B D Δ Γ v (e :: P) A t := by
  subst h1
  have hR := ih A _ (ABS.sz_resLoan_mutLoan _ _ _ _ _) h
  have hr : ∀ w, BC.SubtypeTF D Δ Γ A w (.mutLoan b f) →
      BC.SubtypeTF D Δ Γ A w (.resLoan a p c b f) :=
    fun w hw => .resLoanRight rfl hd hc1 hc2 hw hw1 hw2
  by_cases hn : v.HoldsLiveRes
  · exact hR.peelMis hr (fun _ hp => .resLoan hp) hn hPs
  · exact hR.peel hr (fun _ hp => .resLoan hp) hPs fun _ X _ hQs hX =>
      .inl (Value.StructAtD.toResLoan_m404B hQs hn hX)

theorem resBorrowRight {a b : Option Lifetime} {p f : BC.Ty}
    (hPs : v.LoanSpineAlong false (e :: P))
    (ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' v.toBC t' →
      WDRes_m404B D Δ Γ v (e :: P) A' t')
    (h1 : t = .resBorrow a p b f) (h : BC.SubtypeTF D Δ Γ A v.toBC (.mutBorrow b f p))
    (hw : f.WellFormed D Δ) :
    WDRes_m404B D Δ Γ v (e :: P) A t := by
  subst h1
  exact (ih A _ (ABS.sz_resBorrow _ _ _ _) h).peel (fun w hw' => .resBorrowRight rfl hw' hw)
    (fun _ hp => .resBorrow hp) hPs fun _ X _ _ hX => .inl (Value.StructAtD.toResBorrow_m404B hX)

theorem rightForget {a : Option Lifetime} {τ τ' : BC.Ty}
    (hPs : v.LoanSpineAlong false (e :: P))
    (ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' v.toBC t' →
      WDRes_m404B D Δ Γ v (e :: P) A' t')
    (hs : BC.SubtypeTF D Δ Γ A v.toBC t)
    (h0 : v.toBC = τ) (h1 : t = .mutLoan a τ') (h : BC.SubtypeTF D Δ (Γ.killOpt a) A τ τ')
    (hf : BC.Forgettable D Δ Γ A true τ) :
    WDRes_m404B D Δ Γ v (e :: P) A t := by
  subst h0
  by_cases hd : BC.LftDead Γ a
  · rw [BC.LftCtx.kill_eq_of_dead hd] at h
    exact mutLoanRight hPs ih rfl h1 h
  · exact here hs (.inr (.inr (.inr (.inl ⟨a, τ', hd, h1, h, hf⟩))))

theorem bot {τ τ_b : BC.Ty} (hs : BC.SubtypeTF D Δ Γ A v.toBC t) (h0 : v.toBC = τ)
    (h1 : t = .bot τ_b) (hf : BC.Forgettable D Δ Γ A false τ) (hc : BC.Compat D τ_b τ)
    (hw : BC.Ty.WellFormed D Δ τ_b) :
    WDRes_m404B D Δ Γ v (e :: P) A t := by
  subst h0
  exact here hs (.inl ⟨τ_b, h1, hf, hc, hw⟩)

theorem mutBorrowDeadRight {a : Option Lifetime} {p c : BC.Ty}
    (hs : BC.SubtypeTF D Δ Γ A v.toBC t) (h1 : t = .mutBorrow a p c) (hd : BC.LftDead Γ a)
    (hf : BC.Forgettable D Δ Γ A false v.toBC) (hpc : BC.Compat D p c)
    (hcm : BC.Compat D v.toBC (.mutBorrow a p c)) :
    WDRes_m404B D Δ Γ v (e :: P) A t :=
  here hs (.inr (.inl ⟨a, p, c, h1, hd, hf, hpc, h1 ▸ hcm⟩))

theorem shrBorrowDeadRight {a : Option Lifetime} {τ : BC.Ty}
    (hs : BC.SubtypeTF D Δ Γ A v.toBC t) (h1 : t = .shrBorrow a τ) (hd : BC.LftDead Γ a)
    (hf : BC.Forgettable D Δ Γ A false v.toBC) (hcm : BC.Compat D v.toBC (.shrBorrow a τ)) :
    WDRes_m404B D Δ Γ v (e :: P) A t :=
  here hs (.inr (.inr (.inl ⟨a, τ, h1, hd, hf, h1 ▸ hcm⟩)))

end Tgt

/-! #### The nodes of the path -/

theorem box {w : Value} {P : PathElems}
    (ihc : ∀ A t, w.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A w.toBC t →
      WDRes_m404B D Δ Γ w P A t) (hPs : (Value.box w).LoanSpineAlong false (.deref :: P)) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.box w).toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A (Value.box w).toBC t →
      WDRes_m404B D Δ Γ (Value.box w) (.deref :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' (Value.box w).toBC t' →
          WDRes_m404B D Δ Γ (Value.box w) (.deref :: P) A' t' :=
        fun A' t' h' hs => box ihc hPs n A' t' (by omega) hwf hs
      have hs := h
      have hw : w.toBC.WellFormed D Δ :=
        BC.Ty.WellFormed.box_iff.mp (by simpa only [Value.toBC] using hwf)
      cases h with
      | refl he =>
          subst he
          exact (ihc A _ hw (.refl rfl)).child rfl (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .box rfl rfl hc') (.inl fun _ _ hX => by
              simp only [Value.toBC]
              exact .box hX)
      | box h0 h1 hc =>
          simp only [Value.toBC, BC.Ty.box.injEq] at h0
          subst h0 h1
          exact (ihc A _ hw hc).child rfl (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .box rfl rfl hc') (.inl fun _ _ hX => .box hX)
      | mutLoanRight h0 h1 hm => exact WDRes_m404B.mutLoanRight hPs ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact WDRes_m404B.shrLoanRight hPs ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact WDRes_m404B.resLoanRight hPs ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact WDRes_m404B.resBorrowRight hPs ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact WDRes_m404B.rightForget hPs ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact WDRes_m404B.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm =>
          exact WDRes_m404B.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact WDRes_m404B.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

theorem mutBorrow {ℓ : LoanId} {α₀ : Lifetime} {a : Option Lifetime} {τp0 τp : BC.Ty} {w : Value}
    {P : PathElems}
    (ihc : ∀ A t, w.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A w.toBC t →
      WDRes_m404B D Δ Γ w P A t) (hPs : (Value.mutBorrow ℓ α₀ a τp0 τp w).LoanSpineAlong false (.deref :: P)) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.mutBorrow ℓ α₀ a τp0 τp w).toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A (Value.mutBorrow ℓ α₀ a τp0 τp w).toBC t →
      WDRes_m404B D Δ Γ (Value.mutBorrow ℓ α₀ a τp0 τp w) (.deref :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' (Value.mutBorrow ℓ α₀ a τp0 τp w).toBC t' →
          WDRes_m404B D Δ Γ (Value.mutBorrow ℓ α₀ a τp0 τp w) (.deref :: P) A' t' :=
        fun A' t' h' hs => mutBorrow ihc hPs n A' t' (by omega) hwf hs
      have hs := h
      obtain ⟨-, hwp, hw, -⟩ :=
        BC.Ty.WellFormed.mutBorrow_iff.mp (by simpa only [Value.toBC] using hwf)
      cases h with
      | refl he =>
          subst he
          exact (ihc _ _ hw (.refl rfl)).child rfl (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .mutBorrow rfl rfl .refl (.refl rfl) hc' hwp) (.inl fun _ _ hX => by
              simp only [Value.toBC]
              exact .mutBorrow hX)
      | mutBorrow h0 h1 hge hp hc hwf' =>
          simp only [Value.toBC, BC.Ty.mutBorrow.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl, rfl⟩ := h0
          subst h1
          exact (ihc _ _ hw hc).child rfl (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .mutBorrow rfl rfl hge hp hc' hwf') (.inl fun _ _ hX => .mutBorrow hX)
      | mutLoanRight h0 h1 hm => exact WDRes_m404B.mutLoanRight hPs ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact WDRes_m404B.shrLoanRight hPs ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact WDRes_m404B.resLoanRight hPs ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact WDRes_m404B.resBorrowRight hPs ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact WDRes_m404B.rightForget hPs ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact WDRes_m404B.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm =>
          exact WDRes_m404B.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact WDRes_m404B.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

theorem fakeMutLoan {a : Option Lifetime} {w : Value} {P : PathElems}
    (ihc : ∀ A t, w.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A w.toBC t →
      WDRes_m404B D Δ Γ w P A t) (hPs : (Value.fakeMutLoan a w).LoanSpineAlong false (.loan :: P)) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.fakeMutLoan a w).toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A (Value.fakeMutLoan a w).toBC t →
      WDRes_m404B D Δ Γ (Value.fakeMutLoan a w) (.loan :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' (Value.fakeMutLoan a w).toBC t' →
          WDRes_m404B D Δ Γ (Value.fakeMutLoan a w) (.loan :: P) A' t' :=
        fun A' t' h' hs => fakeMutLoan ihc hPs n A' t' (by omega) hwf hs
      have hs := h
      have hw : w.toBC.WellFormed D Δ :=
        (BC.Ty.WellFormed.mutLoan_iff.mp (by simpa only [Value.toBC] using hwf)).1
      cases h with
      | refl he =>
          subst he
          exact (ihc A _ hw (.refl rfl)).child rfl (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .mutLoan rfl rfl .refl hc')
            (.inl fun _ _ hX => by
              simp only [Value.toBC]
              exact .vLoan rfl (fun h => by cases h) (by simp [Value.IsLiveRes]) (.tyMutLoan rfl hX))
      | mutLoan h0 h1 hle hc =>
          simp only [Value.toBC, BC.Ty.mutLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          subst h1
          exact (ihc A _ hw hc).child rfl (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .mutLoan rfl rfl hle hc')
            (.inl fun _ _ hX => .vLoan rfl (fun h => by cases h) (by simp [Value.IsLiveRes]) (.tyMutLoan rfl hX))
      | mutLoanDeadLeft h0 h1 hd hc =>
          simp only [Value.toBC, BC.Ty.mutLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          subst h1
          exact (ihc A _ hw hc).child rfl (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .mutLoanDeadLeft rfl rfl hd hc')
            (.inl fun _ _ hX => .vLoan rfl (fun h => by cases h) (by simp [Value.IsLiveRes]) hX)
      | mutLoanRight h0 h1 hm => exact WDRes_m404B.mutLoanRight hPs ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact WDRes_m404B.shrLoanRight hPs ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact WDRes_m404B.resLoanRight hPs ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact WDRes_m404B.resBorrowRight hPs ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact WDRes_m404B.rightForget hPs ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact WDRes_m404B.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm =>
          exact WDRes_m404B.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact WDRes_m404B.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

theorem shrLoanVis {ℓ : LoanId} {a : Option Lifetime} {w : Value} {P : PathElems}
    (ihc : ∀ A t, w.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A w.toBC t →
      WDRes_m404B D Δ Γ w P A t) (hPs : (Value.shrLoan true ℓ a w).LoanSpineAlong false (.loan :: P)) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.shrLoan true ℓ a w).toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A (Value.shrLoan true ℓ a w).toBC t →
      WDRes_m404B D Δ Γ (Value.shrLoan true ℓ a w) (.loan :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' (Value.shrLoan true ℓ a w).toBC t' →
          WDRes_m404B D Δ Γ (Value.shrLoan true ℓ a w) (.loan :: P) A' t' :=
        fun A' t' h' hs => shrLoanVis ihc hPs n A' t' (by omega) hwf hs
      have hs := h
      have hw : w.toBC.WellFormed D Δ :=
        (BC.Ty.WellFormed.shrLoan_iff.mp (by simpa only [Value.toBC] using hwf)).1
      cases h with
      | refl he =>
          subst he
          exact (ihc _ _ hw (.refl rfl)).child rfl (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .shrLoan rfl rfl .refl hc')
            (.inl fun _ _ hX => by
              simp only [Value.toBC]
              exact .vLoan rfl (fun h => by cases h) (by simp [Value.IsLiveRes]) (.tyShrLoan rfl hX))
      | shrLoan h0 h1 hle hc =>
          simp only [Value.toBC, BC.Ty.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          subst h1
          exact (ihc _ _ hw hc).child rfl (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .shrLoan rfl rfl hle hc')
            (.inl fun _ _ hX => .vLoan rfl (fun h => by cases h) (by simp [Value.IsLiveRes]) (.tyShrLoan rfl hX))
      | shrLoanSubsumed h0 h1 hb hle hc =>
          simp only [Value.toBC, BC.Ty.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          subst h1
          exact (ihc A _ hw hc).child rfl (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .shrLoanSubsumed rfl rfl hb hle hc')
            (.inl fun _ _ hX => .vLoan rfl (fun h => by cases h) (by simp [Value.IsLiveRes]) hX)
      | shrLoanDeadLeft h0 h1 hd hc =>
          simp only [Value.toBC, BC.Ty.shrLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl⟩ := h0
          subst h1
          exact (ihc A _ hw hc).child rfl (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .shrLoanDeadLeft rfl rfl hd hc')
            (.inl fun _ _ hX => .vLoan rfl (fun h => by cases h) (by simp [Value.IsLiveRes]) hX)
      | mutLoanRight h0 h1 hm => exact WDRes_m404B.mutLoanRight hPs ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact WDRes_m404B.shrLoanRight hPs ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact WDRes_m404B.resLoanRight hPs ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact WDRes_m404B.resBorrowRight hPs ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact WDRes_m404B.rightForget hPs ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact WDRes_m404B.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm =>
          exact WDRes_m404B.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact WDRes_m404B.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

/-- A hidden shared loan is transparent to the view. -/
theorem shrLoanHid {ℓ : LoanId} {a : Option Lifetime} {w : Value} {P : PathElems}
    (ihc : ∀ A t, w.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A w.toBC t →
      WDRes_m404B D Δ Γ w P A t) (A : BC.LftSet) (t : BC.Ty)
    (hwf : (Value.shrLoan false ℓ a w).toBC.WellFormed D Δ)
    (h : BC.SubtypeTF D Δ Γ A (Value.shrLoan false ℓ a w).toBC t) :
    WDRes_m404B D Δ Γ (.shrLoan false ℓ a w) (.loan :: P) A t :=
  (ihc A t (by simpa only [Value.toBC] using hwf) (by simpa only [Value.toBC] using h)).child rfl
    (fun _ hc' => by simpa only [Value.setChildTuD, Value.toBC] using hc')
    (.inl fun _ _ hX => .vLoan rfl (fun h => by cases h) (by simp [Value.IsLiveRes]) hX)

theorem resLoanIn (hD : D.WellFormed) {ℓ : LoanId} {a₀ b₀ : Lifetime} {a b : Option Lifetime}
    {τp τf : BC.Ty} {w : Value} {vis : Bool} {τs : List BC.Ty} {P : PathElems}
    (ihc : ∀ A t, w.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A w.toBC t →
      WDRes_m404B D Δ Γ w P A t) (hPs : (Value.resLoan true ℓ a₀ a τp w vis b₀ b τf τs).LoanSpineAlong false (.loan :: P)) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.resLoan true ℓ a₀ a τp w vis b₀ b τf τs).toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A (Value.resLoan true ℓ a₀ a τp w vis b₀ b τf τs).toBC t →
      WDRes_m404B D Δ Γ (Value.resLoan true ℓ a₀ a τp w vis b₀ b τf τs) (.loan :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t → BC.SubtypeTF D Δ Γ A' (Value.resLoan true ℓ a₀ a τp w vis b₀ b τf τs).toBC t' →
          WDRes_m404B D Δ Γ (Value.resLoan true ℓ a₀ a τp w vis b₀ b τf τs) (.loan :: P) A' t' :=
        fun A' t' h' hs => resLoanIn hD ihc hPs n A' t' (by omega) hwf hs
      have hs := h
      obtain ⟨-, -, hwp, hw, -, -, -⟩ :=
        BC.Ty.WellFormed.resLoan_iff.mp (by simpa only [Value.toBC] using hwf)
      cases h with
      | refl he =>
          subst he
          exact (ihc _ _ hw (.refl rfl)).child rfl (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .resLoan rfl rfl .refl .refl (.refl rfl) hc' (.refl rfl) hwp)
            (.inl fun _ _ hX => by
              simp only [Value.toBC]
              exact .resLoanCur rfl hX)
      | resLoan h0 h1 hge hle hp hc hf hwp' =>
          simp only [Value.toBC, BC.Ty.resLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h0
          subst h1
          exact (ihc _ _ hw hc).child rfl (fun c' hc' => by
            simp only [Value.setChildTuD, Value.toBC]
            exact .resLoan rfl rfl hge hle hp hc' hf hwp') (.inl fun _ _ hX => .resLoanCur rfl hX)
      | resLoanLeft h0 hc1 hc2 hsub hce hf hm hwp' =>
          simp only [Value.toBC, BC.Ty.resLoan.injEq, BC.LftVar.monadLift_eq_ofOpt,
            BC.LftVar.ofOpt_inj] at h0
          obtain ⟨rfl, rfl, rfl, rfl, rfl⟩ := h0
          have hwe := ((BC.Compat.wellFormedL_iff hD hce (hw.closed _)).mp hw.toL).toWF
            ((BC.Compat.closed_iff hD hce).mp (hw.closed _))
          refine (ihc _ _ hw (hsub.toTransFree hD hw)).child rfl (fun c' hc' => ?_) (.inr trivial)
          simp only [Value.setChildTuD, Value.toBC]
          have hce' : BC.Compat D c'.toBC _ := hc'.toSubtype.toCompat_target hD hwe
          exact .resLoanLeft rfl (hc1.trans (hce.trans hce'.symm)) ((hce'.trans hce.symm).trans hc2)
            hc'.toSubtype hce' hf hm hwp'
      | mutLoanRight h0 h1 hm => exact WDRes_m404B.mutLoanRight hPs ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact WDRes_m404B.shrLoanRight hPs ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact WDRes_m404B.resLoanRight hPs ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact WDRes_m404B.resBorrowRight hPs ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact WDRes_m404B.rightForget hPs ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact WDRes_m404B.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm =>
          exact WDRes_m404B.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact WDRes_m404B.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

/-- A tuple component. -/
theorem tuple {vs : List Value} {i : Nat} {c : Value} {P : PathElems} (hc : vs[i]? = some c)
    (ihc : ∀ A t, c.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A c.toBC t →
      WDRes_m404B D Δ Γ c P A t) (hPs : (Value.tuple vs).LoanSpineAlong false (.field i :: P)) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.tuple vs).toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A (Value.tuple vs).toBC t →
      WDRes_m404B D Δ Γ (.tuple vs) (.field i :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t →
          BC.SubtypeTF D Δ Γ A' (Value.tuple vs).toBC t' →
          WDRes_m404B D Δ Γ (.tuple vs) (.field i :: P) A' t' :=
        fun A' t' h' hs => tuple hc ihc hPs n A' t' (by omega) hwf hs
      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hc).1
      have hci : vs[i] = c := (List.getElem?_eq_some_iff.mp hc).2
      have hw : c.toBC.WellFormed D Δ :=
        (BC.Ty.WellFormed.tuple_iff.mp (by simpa only [Value.toBC] using hwf)) _
          (List.mem_map_of_mem (List.mem_of_getElem? hc))
      have hcc : (Value.tuple vs).childAt (.field i) = some c := hc
      have hs := h
      cases h with
      | refl he =>
          subst he
          refine (ihc A _ hw (.refl rfl)).child hcc (fun c' hc' => ?_)
            (.inl fun _ _ hX => by
              simp only [Value.toBC]
              exact .tuple hc (by simp [hc]) hX)
          simp only [Value.setChildTuD, Value.toBC]
          exact .tuple rfl rfl (by simp) fun j hj =>
            (listSet_m329A (τs' := vs.map Value.toBC) (fun j hj => ⟨hj, .refl rfl⟩)
              (by simpa using hi) (by simpa [hci] using hc') j hj).2
      | @tuple _ _ _ _ τs₀ τs' h0 h1 hlen hall =>
          simp only [Value.toBC, BC.Ty.tuple.injEq] at h0
          subst h0 h1
          have hi' : i < τs'.length := by simpa [← hlen] using hi
          have hsub := hall i (by simpa using hi)
          rw [List.getElem_map, hci] at hsub
          refine (ihc A _ hw hsub).child hcc (fun c' hc' => ?_)
            (.inl fun _ _ hX => .tuple hc (List.getElem?_eq_getElem hi') hX)
          simp only [Value.setChildTuD, Value.toBC]
          exact .tuple rfl rfl (by simpa using hlen) fun j hj =>
            (listSet_m329A (fun j hj => ⟨hlen ▸ hj, hall j hj⟩) hi' hc' j hj).2
      | mutLoanRight h0 h1 hm => exact WDRes_m404B.mutLoanRight hPs ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact WDRes_m404B.shrLoanRight hPs ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact WDRes_m404B.resLoanRight hPs ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact WDRes_m404B.resBorrowRight hPs ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact WDRes_m404B.rightForget hPs ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact WDRes_m404B.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm =>
          exact WDRes_m404B.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact WDRes_m404B.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

/-- A field of a constructed ADT value. -/
theorem cons (hD : D.WellFormed) {T : String} {nc : Nat} {hdr : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {i : Nat} {c : Value}
    {P : PathElems} (hc : vs[i]? = some c)
    (ihc : ∀ A t, c.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A c.toBC t →
      WDRes_m404B D Δ Γ c P A t)
    (hPs : (Value.adt T nc true hdr τs vs ηs ζ φ).LoanSpineAlong false (.field i :: P)) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.adt T nc true hdr τs vs ηs ζ φ).toBC.WellFormed D Δ →
      BC.SubtypeTF D Δ Γ A (Value.adt T nc true hdr τs vs ηs ζ φ).toBC t →
      WDRes_m404B D Δ Γ (.adt T nc true hdr τs vs ηs ζ φ) (.field i :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t →
          BC.SubtypeTF D Δ Γ A' (Value.adt T nc true hdr τs vs ηs ζ φ).toBC t' →
          WDRes_m404B D Δ Γ (.adt T nc true hdr τs vs ηs ζ φ) (.field i :: P) A' t' :=
        fun A' t' h' hs => cons hD hc ihc hPs n A' t' (by omega) hwf hs
      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hc).1
      have hci : vs[i] = c := (List.getElem?_eq_some_iff.mp hc).2
      have hwf' := BC.Ty.WellFormed.cons_iff.mp (by simpa only [Value.toBC] using hwf)
      have hw : c.toBC.WellFormed D Δ :=
        hwf'.2.2 _ (List.mem_map_of_mem (List.mem_of_getElem? hc))
      have hcc : (Value.adt T nc true hdr τs vs ηs ζ φ).childAt (.field i) = some c := hc
      have hs := h
      cases h with
      | refl he =>
          subst he
          refine (ihc A _ hw (.refl rfl)).child hcc (fun c' hc' => ?_)
            (.inl fun _ _ hX => by
              simp only [Value.toBC]
              exact .cons hc (by simp [hc]) hX)
          simp only [Value.setChildTuD, Value.toBC]
          exact .cons rfl rfl rfl (fun _ _ => BC.Compat.refl) (by simp)
            (fun j hj =>
              (listSet_m329A (τs' := vs.map Value.toBC) (fun j hj => ⟨hj, .refl rfl⟩)
                (by simpa using hi) (by simpa [hci] using hc') j hj).2)
            (fun j hj => hwf'.1 _ (List.getElem_mem hj))
      | @cons _ _ _ _ T' n' τs₀ τs' υs₀ υs' h0 h1 hlenτ hcomp hlenυ hall hwfτ =>
          simp only [Value.toBC, BC.Ty.cons.injEq] at h0
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
          subst h1
          have hi' : i < υs'.length := by simpa [← hlenυ] using hi
          have hsub := hall i (by simpa using hi)
          rw [List.getElem_map, hci] at hsub
          refine (ihc A _ hw hsub).child hcc (fun c' hc' => ?_)
            (.inl fun _ _ hX => .cons hc (List.getElem?_eq_getElem hi') hX)
          simp only [Value.setChildTuD, Value.toBC]
          exact .cons rfl rfl hlenτ hcomp (by simpa using hlenυ)
            (fun j hj => (listSet_m329A (fun j hj => ⟨hlenυ ▸ hj, hall j hj⟩) hi' hc' j hj).2)
            hwfτ
      | @consAdt _ _ _ _ T' T_d n' αs' τs₀ τs' υs₀ τf hlen' h0 h1 hT hlα hlenτ hcomp hwfτ hn'
          hex hft hlenυ hall =>
          simp only [Value.toBC, BC.Ty.cons.injEq] at h0
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
          subst h1
          have hi' : i < τf.length := by simpa [← hlenυ] using hi
          have hsub := hall i (by simpa using hi)
          rw [List.getElem_map, hci] at hsub
          have hft' : (T_d.fieldTypesExists nc αs' τs' (if true = true then [] else ηs.map some))[i]?
              = some τf[i] := by
            have e := BC.TypeDecl.fieldTypesExists_replicate_none T_d nc αs' τs' 0
            simp only [List.replicate_zero] at e
            simp only [↓reduceIte, e, hft]
            exact List.getElem?_eq_getElem hi'
          refine (ihc A _ hw hsub).child hcc (fun c' hc' => ?_)
            (.inl fun _ _ hX => .adt hT hc hft' hX)
          simp only [Value.setChildTuD, Value.toBC]
          exact .consAdt hlen' rfl rfl hT hlα hlenτ hcomp hwfτ hn' hex hft (by simpa using hlenυ)
            (fun j hj => (listSet_m329A (fun j hj => ⟨hlenυ ▸ hj, hall j hj⟩) hi' hc' j hj).2)
      | @consVariants _ _ _ _ T' n' τs₀ τs' υs₀ υs' V' h0 h1 hcore hlk hlenυ hall =>
          simp only [Value.toBC, BC.Ty.cons.injEq] at h0
          obtain ⟨rfl, rfl, rfl, rfl⟩ := h0
          subst h1
          simp only [Value.toBC] at hcore
          have hi' : i < υs'.length := by simpa [← hlenυ] using hi
          have hsub := hall i (by simpa using hi)
          rw [List.getElem_map, hci] at hsub
          refine (ihc A _ hw hsub).child hcc (fun c' hc' => ?_)
            (.inl fun _ _ hX => .variants rfl hlk hc (List.getElem?_eq_getElem hi') hX)
          simp only [Value.setChildTuD, Value.toBC]
          have hlen' : ((vs.set i c').map Value.toBC).length = υs'.length := by simpa using hlenυ
          have hf := listSet_m329A (fun j hj => ⟨hlenυ ▸ hj, hall j hj⟩) hi' hc'
          exact .consVariants rfl rfl
            (hcore.cons_variants_fields hD (by simpa only [Value.toBC] using hwf) hlk hlen'
              fun k hk _ => (hf k hk).2.toSubtype)
            hlk hlen' fun k hk => (hf k hk).2
      | mutLoanRight h0 h1 hm => exact WDRes_m404B.mutLoanRight hPs ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact WDRes_m404B.shrLoanRight hPs ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact WDRes_m404B.resLoanRight hPs ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact WDRes_m404B.resBorrowRight hPs ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact WDRes_m404B.rightForget hPs ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact WDRes_m404B.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm =>
          exact WDRes_m404B.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact WDRes_m404B.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

/-- A field of the present variant of a set of variants (merge m638; as
    `ArlDesc_m329A.variants`, the image entering the field by `Value.StructAtD.vField`). -/
theorem variants (hD : D.WellFormed) {T : String} {nv : Nat} {τs : List BC.Ty}
    {vs : List Value} {V : List (Option (List BC.Ty))} {i : Nat} {c : Value} {P : PathElems}
    (hc : vs[i]? = some c) (hnV : nv < V.length)
    (ihc : ∀ A t, c.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A c.toBC t →
      WDRes_m404B D Δ Γ c P A t)
    (hPs : (Value.variants T nv τs vs V).LoanSpineAlong false (.field i :: P)) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.variants T nv τs vs V).toBC.WellFormed D Δ →
      BC.SubtypeTF D Δ Γ A (Value.variants T nv τs vs V).toBC t →
      WDRes_m404B D Δ Γ (.variants T nv τs vs V) (.field i :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t →
          BC.SubtypeTF D Δ Γ A' (Value.variants T nv τs vs V).toBC t' →
          WDRes_m404B D Δ Γ (.variants T nv τs vs V) (.field i :: P) A' t' :=
        fun A' t' h' hs => variants hD hc hnV ihc hPs n A' t' (by omega) hwf hs
      have hi : i < vs.length := (List.getElem?_eq_some_iff.mp hc).1
      have hci : vs[i] = c := (List.getElem?_eq_some_iff.mp hc).2
      have hwf' : (BC.Ty.variants T τs (V.set nv (some (vs.map Value.toBC)))).WellFormed D Δ := by
        simpa only [Value.toBC] using hwf
      have hW0 : BC.Variants.lookup (V.set nv (some (vs.map Value.toBC))) nv =
          some (vs.map Value.toBC) := BC.Variants.lookup_set_self hnV
      have hW1 : ∀ c' : Value, BC.Variants.lookup (V.set nv (some ((vs.set i c').map Value.toBC)))
          nv = some ((vs.set i c').map Value.toBC) := fun _ => BC.Variants.lookup_set_self hnV
      have hw : c.toBC.WellFormed D Δ := by
        have := (BC.Ty.WellFormed.variants_inv hwf').2 nv _ hW0 i (by simpa using hi)
        simpa [hci] using this
      have hcc : (Value.variants T nv τs vs V).childAt (.field i) = some c := hc
      have hs := h
      cases h with
      | refl he =>
          subst he
          have hci' : (vs.map Value.toBC)[i]? = some c.toBC := by simp [hc]
          refine (ihc A _ hw (.refl rfl)).child hcc (fun c' hc' => ?_)
            (.inl fun _ _ hX => by
              simp only [Value.toBC]
              exact .vField rfl hc (.variants hW0 hci') hX)
          simp only [Value.setChildTuD, Value.toBC]
          exact ArlDesc_m329A.tfVariantsSet_m637A hD hnV hwf' .refl (fun _ hm => hm)
            (fun m μs μs'' ⟨h1, h2⟩ => by rw [h1] at h2; cases h2; rfl)
            (fun m μs μs'' ⟨h1, h2⟩ k _ _ => by rw [h1] at h2; cases h2; exact .refl rfl)
            hW0 (by simp)
            (listSet_m329A (τs' := vs.map Value.toBC) (fun j hj => ⟨hj, .refl rfl⟩)
              (by simpa using hi) (by simpa [hci] using hc'))
      | @variants _ _ _ _ T' τs₀ τs' V₀ V' h0 h1 hcore hnone hlen hall =>
          simp only [Value.toBC, BC.Ty.variants.injEq] at h0
          obtain ⟨rfl, rfl, rfl⟩ := h0
          subst h1
          simp only [Value.toBC] at hcore
          obtain ⟨μs', hμ'⟩ := Option.ne_none_iff_exists'.mp
            (hnone nv (by rw [hW0]; exact Option.some_ne_none _))
          have hlenμ := hlen nv _ _ ⟨hW0, hμ'⟩
          have hi' : i < μs'.length := by simpa [← hlenμ] using hi
          have hsub := hall nv _ _ ⟨hW0, hμ'⟩ i (by simpa using hi) hi'
          rw [List.getElem_map, hci] at hsub
          refine (ihc A _ hw hsub).child hcc (fun c' hc' => ?_)
            (.inl fun _ _ hX => .vField rfl hc (.variants hμ' (List.getElem?_eq_getElem hi')) hX)
          simp only [Value.setChildTuD, Value.toBC]
          exact ArlDesc_m329A.tfVariantsSet_m637A hD hnV hwf' hcore hnone hlen hall hμ'
            (by simpa using hlenμ)
            (listSet_m329A (fun j hj => ⟨hlenμ ▸ hj, hall nv _ _ ⟨hW0, hμ'⟩ j hj _⟩) hi' hc')
      | @variantsAdt _ _ _ _ T' T_d αs' τs₀ τs' V₀ h0 h1 hcore hd hex hlen hall =>
          simp only [Value.toBC, BC.Ty.variants.injEq] at h0
          obtain ⟨rfl, rfl, rfl⟩ := h0
          subst h1
          simp only [Value.toBC] at hcore
          have hlenμ := hlen nv _ hW0
          have hi' : i < (T_d.fieldTypes nv αs' τs').length := by simpa [← hlenμ] using hi
          have hsub := hall nv _ hW0 i (by simpa using hi) hi'
          rw [List.getElem_map, hci] at hsub
          refine (ihc A _ hw hsub).child hcc (fun c' hc' => ?_)
            (.inl fun _ _ hX => .vField rfl hc (.adt hd (List.getElem?_eq_getElem hi')) hX)
          simp only [Value.setChildTuD, Value.toBC]
          have hf := listSet_m329A (fun j hj => ⟨hlenμ ▸ hj, hall nv _ hW0 j hj _⟩) hi' hc'
          have hex' : ∀ m υs, BC.Variants.lookup (V.set nv (some ((vs.set i c').map Value.toBC))) m
              = some υs → T_d.ctorExists m = [] := fun m υs h1 => by
            rcases lookupSet_m637A (us₀ := vs.map Value.toBC) hnV h1 with ⟨rfl, -⟩ | ⟨-, h1'⟩
            · exact hex _ _ hW0
            · exact hex m υs h1'
          have hlen' : ∀ m υs, BC.Variants.lookup (V.set nv (some ((vs.set i c').map Value.toBC)))
              m = some υs → υs.length = (T_d.fieldTypes m αs' τs').length := fun m υs h1 => by
            rcases lookupSet_m637A (us₀ := vs.map Value.toBC) hnV h1 with ⟨rfl, rfl⟩ | ⟨-, h1'⟩
            · simpa using hlenμ
            · exact hlen m υs h1'
          have hall' : ∀ m υs, BC.Variants.lookup
              (V.set nv (some ((vs.set i c').map Value.toBC))) m = some υs →
              ∀ k (hk : k < υs.length) (hk' : k < (T_d.fieldTypes m αs' τs').length),
                BC.SubtypeTF D Δ Γ A υs[k] (T_d.fieldTypes m αs' τs')[k] :=
            fun m υs h1 k hk hk' => by
              rcases lookupSet_m637A (us₀ := vs.map Value.toBC) hnV h1 with ⟨rfl, rfl⟩ | ⟨-, h1'⟩
              · exact (hf k hk).2
              · exact hall m υs h1' k hk hk'
          exact .variantsAdt rfl rfl (coreVariantsAdt_m637A hD hcore hwf' (by simp) hd hex' hlen'
            fun m υs hm k hk hk' => (hall' m υs hm k hk hk').toSubtype) hd hex' hlen' hall'
      | @variantsStruct _ _ _ _ T' T_d τs₀ τs' υs' V₀ h0 h1 hcore hd hone hex0 hlen hall =>
          simp only [Value.toBC, BC.Ty.variants.injEq] at h0
          obtain ⟨rfl, rfl, rfl⟩ := h0
          subst h1
          simp only [Value.toBC] at hcore
          obtain ⟨-, ⟨T_d₀, hd₀, -, hVlen₀, -, -⟩, -⟩ := BC.Ty.WellFormedL.variants_iff.mp hwf'.toL
          obtain rfl := hd.unique hd₀
          have hV1 : V.length = 1 := by
            simp only [List.length_set] at hVlen₀
            omega
          have hnv0 : nv = 0 := by omega
          subst hnv0
          have hlenμ := hlen _ hW0
          have hi' : i < υs'.length := by simpa [← hlenμ] using hi
          have hsub := hall _ hW0 i (by simpa using hi) hi'
          rw [List.getElem_map, hci] at hsub
          refine (ihc A _ hw hsub).child hcc (fun c' hc' => ?_)
            (.inl fun _ _ hX => .vField rfl hc (.cons (List.getElem?_eq_getElem hi')) hX)
          simp only [Value.setChildTuD, Value.toBC]
          have hf := listSet_m329A (fun j hj => ⟨hlenμ ▸ hj, hall _ hW0 j hj _⟩) hi' hc'
          have hlen₁ : ((vs.set i c').map Value.toBC).length = υs'.length := by simpa using hlenμ
          have hnone' : ∀ m, m ≠ 0 →
              BC.Variants.lookup (V.set 0 (some ((vs.set i c').map Value.toBC))) m = none :=
            fun m hm => by
              have hle : (V.set 0 (some ((vs.set i c').map Value.toBC))).length ≤ m := by
                simp only [List.length_set]
                omega
              unfold BC.Variants.lookup
              rw [List.getElem?_eq_none hle]
              rfl
          exact .variantsStruct rfl rfl
            (coreVariantsCons_m637A hD hcore hwf' (by simp) (hW1 c') hnone' hlen₁
              fun k hk => (hf k hk).2.toSubtype)
            hd hone hex0 (fun ws hws => by rw [hW1 c'] at hws; cases hws; exact hlen₁)
            (fun ws hws k hk _ => by rw [hW1 c'] at hws; cases hws; exact (hf k hk).2)
      | @variantsCons _ _ _ _ T' n' τs₀ τs' υs' V₀ h0 h1 hcore hnone hlen hall =>
          simp only [Value.toBC, BC.Ty.variants.injEq] at h0
          obtain ⟨rfl, rfl, rfl⟩ := h0
          subst h1
          simp only [Value.toBC] at hcore
          have hn' : nv = n' := by
            by_contra hne
            rw [hnone nv hne] at hW0
            cases hW0
          subst hn'
          have hlenμ := hlen _ hW0
          have hi' : i < υs'.length := by simpa [← hlenμ] using hi
          have hsub := hall _ hW0 i (by simpa using hi) hi'
          rw [List.getElem_map, hci] at hsub
          refine (ihc A _ hw hsub).child hcc (fun c' hc' => ?_)
            (.inl fun _ _ hX => .vField rfl hc (.cons (List.getElem?_eq_getElem hi')) hX)
          simp only [Value.setChildTuD, Value.toBC]
          have hf := listSet_m329A (fun j hj => ⟨hlenμ ▸ hj, hall _ hW0 j hj _⟩) hi' hc'
          have hlen₁ : ((vs.set i c').map Value.toBC).length = υs'.length := by simpa using hlenμ
          have hnone' : ∀ m, m ≠ nv →
              BC.Variants.lookup (V.set nv (some ((vs.set i c').map Value.toBC))) m = none :=
            fun m hm => (BC.Variants.lookup_set_ne hm).trans
              ((BC.Variants.lookup_set_ne (x := some (vs.map Value.toBC)) hm).symm.trans
                (hnone m hm))
          exact .variantsCons rfl rfl
            (coreVariantsCons_m637A hD hcore hwf' (by simp) (hW1 c') hnone' hlen₁
              fun k hk => (hf k hk).2.toSubtype)
            hnone' (fun ws hws => by rw [hW1 c'] at hws; cases hws; exact hlen₁)
            (fun ws hws k hk _ => by rw [hW1 c'] at hws; cases hws; exact (hf k hk).2)
      | mutLoanRight h0 h1 hm => exact WDRes_m404B.mutLoanRight hPs ih h0 h1 hm
      | shrLoanRight h0 h1 hm => exact WDRes_m404B.shrLoanRight hPs ih h0 h1 hm
      | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
          exact WDRes_m404B.resLoanRight hPs ih h1 hd hc1 hc2 hm hw1 hw2
      | resBorrowRight h1 hm hw => exact WDRes_m404B.resBorrowRight hPs ih h1 hm hw
      | mutLoanRightForget h0 h1 hk hf => exact WDRes_m404B.rightForget hPs ih hs h0 h1 hk hf
      | bot h0 h1 hf hcb hwb => exact WDRes_m404B.bot hs h0 h1 hf hcb hwb
      | mutBorrowDeadRight h1 hd hf hpc hcm =>
          exact WDRes_m404B.mutBorrowDeadRight hs h1 hd hf hpc hcm
      | shrBorrowDeadRight h1 hd hf hcm => exact WDRes_m404B.shrBorrowDeadRight hs h1 hd hf hcm
      | _ => simp_all [Value.toBC]

/-- The live branch of an if-then-else value. -/
theorem ite {s : SymbolicId} {b' : Bool} {w : Value} {τi τ : BC.Ty} {P : PathElems}
    (ihc : ∀ A t, w.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A w.toBC t →
      WDRes_m404B D Δ Γ w P A t)
    (hPs : (Value.ifThenElse s b' w τi τ).LoanSpineAlong false (.ifThenElse :: P)) :
    ∀ (n : Nat) (A : BC.LftSet) (t : BC.Ty), sizeOf t < n →
      (Value.ifThenElse s b' w τi τ).toBC.WellFormed D Δ →
      BC.SubtypeTF D Δ Γ A (Value.ifThenElse s b' w τi τ).toBC t →
      WDRes_m404B D Δ Γ (.ifThenElse s b' w τi τ) (.ifThenElse :: P) A t
  | 0, _, _, hn, _, _ => absurd hn (Nat.not_lt_zero _)
  | n + 1, A, t, hn, hwf, h => by
      have ih : ∀ A' t', sizeOf t' < sizeOf t →
          BC.SubtypeTF D Δ Γ A' (Value.ifThenElse s b' w τi τ).toBC t' →
          WDRes_m404B D Δ Γ (.ifThenElse s b' w τi τ) (.ifThenElse :: P) A' t' :=
        fun A' t' h' hs => ite ihc hPs n A' t' (by omega) hwf hs
      have hs := h
      cases b' with
      | true =>
          have hw : w.toBC.WellFormed D Δ :=
            (BC.Ty.WellFormed.ifThenElse_iff.mp
              (by simpa only [Value.toBC, ↓reduceIte] using hwf)).2.1
          cases h with
          | refl he =>
              subst he
              refine (ihc A _ hw (.refl rfl)).child rfl (fun c' hc' => ?_)
                (.inl fun _ _ hX => by
                  simp only [Value.toBC, ↓reduceIte]
                  exact .ite (by simpa using hX))
              simp only [Value.setChildTuD, Value.toBC, ↓reduceIte]
              exact .ifThenElse rfl rfl hc' (.refl rfl)
          | @ifThenElse _ _ _ _ τ₀ τ₁ τ'₀ τ'₁ s' h0 h1 h₀ h₁ =>
              simp only [Value.toBC, ↓reduceIte, BC.Ty.ifThenElse.injEq] at h0
              obtain ⟨rfl, rfl, rfl⟩ := h0
              subst h1
              refine (ihc A _ hw h₀).child rfl (fun c' hc' => ?_)
                (.inl fun _ _ hX => .ite (by simpa using hX))
              simp only [Value.setChildTuD, Value.toBC, ↓reduceIte]
              exact .ifThenElse rfl rfl hc' h₁
          | mutLoanRight h0 h1 hm => exact WDRes_m404B.mutLoanRight hPs ih h0 h1 hm
          | shrLoanRight h0 h1 hm => exact WDRes_m404B.shrLoanRight hPs ih h0 h1 hm
          | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
              exact WDRes_m404B.resLoanRight hPs ih h1 hd hc1 hc2 hm hw1 hw2
          | resBorrowRight h1 hm hw => exact WDRes_m404B.resBorrowRight hPs ih h1 hm hw
          | mutLoanRightForget h0 h1 hk hf => exact WDRes_m404B.rightForget hPs ih hs h0 h1 hk hf
          | bot h0 h1 hf hcb hwb => exact WDRes_m404B.bot hs h0 h1 hf hcb hwb
          | mutBorrowDeadRight h1 hd hf hpc hcm =>
              exact WDRes_m404B.mutBorrowDeadRight hs h1 hd hf hpc hcm
          | shrBorrowDeadRight h1 hd hf hcm => exact WDRes_m404B.shrBorrowDeadRight hs h1 hd hf hcm
          | _ => simp_all [Value.toBC]
      | false =>
          have hw : w.toBC.WellFormed D Δ :=
            (BC.Ty.WellFormed.ifThenElse_iff.mp
              (by simpa only [Value.toBC, Bool.false_eq_true, ↓reduceIte] using hwf)).2.2
          cases h with
          | refl he =>
              subst he
              refine (ihc A _ hw (.refl rfl)).child rfl (fun c' hc' => ?_)
                (.inl fun _ _ hX => by
                  simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte]
                  exact .ite (by simpa using hX))
              simp only [Value.setChildTuD, Value.toBC, Bool.false_eq_true, ↓reduceIte]
              exact .ifThenElse rfl rfl (.refl rfl) hc'
          | @ifThenElse _ _ _ _ τ₀ τ₁ τ'₀ τ'₁ s' h0 h1 h₀ h₁ =>
              simp only [Value.toBC, Bool.false_eq_true, ↓reduceIte, BC.Ty.ifThenElse.injEq] at h0
              obtain ⟨rfl, rfl, rfl⟩ := h0
              subst h1
              refine (ihc A _ hw h₁).child rfl (fun c' hc' => ?_)
                (.inl fun _ _ hX => .ite (by simpa using hX))
              simp only [Value.setChildTuD, Value.toBC, Bool.false_eq_true, ↓reduceIte]
              exact .ifThenElse rfl rfl h₀ hc'
          | mutLoanRight h0 h1 hm => exact WDRes_m404B.mutLoanRight hPs ih h0 h1 hm
          | shrLoanRight h0 h1 hm => exact WDRes_m404B.shrLoanRight hPs ih h0 h1 hm
          | resLoanRight h1 hd hc1 hc2 hm hw1 hw2 =>
              exact WDRes_m404B.resLoanRight hPs ih h1 hd hc1 hc2 hm hw1 hw2
          | resBorrowRight h1 hm hw => exact WDRes_m404B.resBorrowRight hPs ih h1 hm hw
          | mutLoanRightForget h0 h1 hk hf => exact WDRes_m404B.rightForget hPs ih hs h0 h1 hk hf
          | bot h0 h1 hf hcb hwb => exact WDRes_m404B.bot hs h0 h1 hf hcb hwb
          | mutBorrowDeadRight h1 hd hf hpc hcm =>
              exact WDRes_m404B.mutBorrowDeadRight hs h1 hd hf hpc hcm
          | shrBorrowDeadRight h1 hd hf hcm => exact WDRes_m404B.shrBorrowDeadRight hs h1 hd hf hcm
          | _ => simp_all [Value.toBC]

end WDRes_m404B

/-! ### The descent -/

/-- Merge m638: the guard of a child. -/
theorem Value.VariantsGuarded_m637.child_m638 {v c : Value} {e : PathElem}
    (hg : v.VariantsGuarded_m637) (hc : v.childAt e = some c) : c.VariantsGuarded_m637 :=
  hg.read_m638 (P := [e]) (Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩)

/-- **B-ST: the descent of a typing along a loan-spine path, with its `StructAtD` image**
    (round m404B): the node at the end of the path is reached, or the descent stops strictly
    above it at a forgetting rule or at Subtype-MutableLoan-RightForget at a live lifetime; in
    both cases the target there is the `StructAtD D true` image of `t` (up to target-side peels,
    `WDImg_m404B`) unless a node holding a live reservation was crossed by a non-congruence
    rule. -/
theorem wdesc_m404B {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} (hD : D.WellFormed) :
    ∀ (P : PathElems) (v : Value), v.LoanSpineAlong false P → v.VariantsGuarded_m637 →
      ∀ (A : BC.LftSet) (t : BC.Ty), v.toBC.WellFormed D Δ → BC.SubtypeTF D Δ Γ A v.toBC t →
        WDRes_m404B D Δ Γ v P A t
  | [], v, _, _, A, t, _, h => WDRes_m404B.reach h
  | e :: P, v, hP, hg, A, t, hwf, h => by
      cases v with
      | box w =>
          cases e with
          | deref =>
              exact WDRes_m404B.box (fun A t hw hs => wdesc_m404B hD P _ hP (hg.child_m638 (e := .deref) rfl) A t hw hs) hP _ A t
                (Nat.lt_succ_self _) hwf h
          | _ => exact hP.elim
      | mutBorrow ℓ' a₀ a τp0 τp w =>
          cases e with
          | deref =>
              exact WDRes_m404B.mutBorrow (fun A t hw hs => wdesc_m404B hD P _ hP (hg.child_m638 (e := .deref) rfl) A t hw hs) hP
                _ A t (Nat.lt_succ_self _) hwf h
          | _ => exact hP.elim
      | fakeMutLoan a w =>
          cases e with
          | loan =>
              exact WDRes_m404B.fakeMutLoan (fun A t hw hs => wdesc_m404B hD P _ hP (hg.child_m638 (e := .loan) rfl) A t hw hs) hP
                _ A t (Nat.lt_succ_self _) hwf h
          | _ => exact hP.elim
      | shrLoan vis' ℓ' a w =>
          cases e with
          | loan =>
              cases vis' with
              | true =>
                  exact WDRes_m404B.shrLoanVis
                    (fun A t hw hs => wdesc_m404B hD P _ hP (hg.child_m638 (e := .loan) rfl) A t hw hs) hP _ A t
                    (Nat.lt_succ_self _) hwf h
              | false =>
                  exact WDRes_m404B.shrLoanHid
                    (fun A t hw hs => wdesc_m404B hD P _ hP (hg.child_m638 (e := .loan) rfl) A t hw hs) A t hwf h
          | _ => exact hP.elim
      | resLoan res ℓ' a₀ a τp w vis' b₀ b τf τs =>
          cases res with
          | true =>
              cases e with
              | loan =>
                  exact WDRes_m404B.resLoanIn hD
                    (fun A t hw hs => wdesc_m404B hD P _ hP (hg.child_m638 (e := .loan) rfl) A t hw hs) hP _ A t
                    (Nat.lt_succ_self _) hwf h
              | _ => exact hP.elim
          | false =>
              cases e with
              | _ => exact hP.elim
      | ifThenElse s b' w τi τ =>
          cases e with
          | ifThenElse =>
              exact WDRes_m404B.ite (fun A t hw hs => wdesc_m404B hD P _ hP (hg.child_m638 (e := .ifThenElse) rfl) A t hw hs) hP _ A t
                (Nat.lt_succ_self _) hwf h
          | _ => exact hP.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP'⟩ := id hP
              exact WDRes_m404B.tuple hw
                (fun A t hw' hs => wdesc_m404B hD P _ hP' (hg.child_m638 (e := .field i) hw) A t hw' hs) hP
                _ A t (Nat.lt_succ_self _) hwf h
          | _ => exact hP.elim
      | adt T n cn hdr τs vs ηs ζ φ =>
          cases cn with
          | true =>
              cases e with
              | field i =>
                  obtain ⟨w, hw, hP'⟩ := id hP
                  exact WDRes_m404B.cons hD hw
                    (fun A t hw' hs => wdesc_m404B hD P _ hP' (hg.child_m638 (e := .field i) hw) A t hw' hs) hP _ A t
                    (Nat.lt_succ_self _) hwf h
              | _ => exact hP.elim
          | false =>
              cases e with
              | _ => exact hP.elim
      | variants T nv τs vs V =>
          cases e with
          | field i =>
              obtain ⟨w, hw, hP'⟩ := id hP
              exact WDRes_m404B.variants hD hw (hg [] T nv τs vs V (.base rfl rfl))
                (fun A t hw' hs => wdesc_m404B hD P _ hP' (hg.child_m638 (e := .field i) hw) A t hw' hs) hP _ A t
                (Nat.lt_succ_self _) hwf h
          | _ => exact hP.elim
      | activatedResBorrow | activatedResLoan =>
          cases e with
          | loan => exact absurd hP.1 Bool.false_ne_true
          | _ => exact hP.elim
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
      | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
      | bot | fnPtr =>
          cases e with
          | _ => exact hP.elim

/-! ### Using the image -/

/-- A peel from `⊥` is trivial. -/
theorem BC.Ty.TPeel_m404B.of_bot_m404B {A t : BC.Ty} (h : BC.Ty.TPeel_m404B (.bot A) t) :
    t = .bot A := by
  cases h with
  | refl => rfl

/-- **The exact image of a mutable-loan target** (round m404B, B-ST at the end node): when the end
    node holds no live reservation, the image of `t` at `P` IS the target, unless the image was
    lost or the loan is the future layer of a reserved-loan type. -/
theorem WDImg_m404B.exact_m404B {D : BC.DeclCtx} {v N : Value} {t : BC.Ty} {P : PathElems}
    {a : Option BC.LftVar} {τ' : BC.Ty} (h : WDImg_m404B D v t P (.mutLoan a τ'))
    (hrN : Read v P N) (hn : ¬ N.HoldsLiveRes) :
    Value.StructAtD D true v t P (.mutLoan a τ') ∨ v.ResMis_m404B P ∨
      ∃ (X : BC.Ty) (a₀ : Option BC.LftVar) (p c : BC.Ty), BC.Ty.TPeel_m404B X (.resLoan a₀ p c a τ') := by
  rcases h with ⟨h0, h1⟩ | hm
  · by_cases hP : P = []
    · subst hP
      cases Read.det hrN (.base rfl rfl)
      rcases BC.Ty.TPeel_m404B.toSAD_m404B (D := D) hn (h0 rfl) with h' | ⟨a₀, p, c, h'⟩
      · exact .inl h'
      · exact .inr (.inr ⟨t, a₀, p, c, h'⟩)
    · obtain ⟨X, hX, hp⟩ := h1 hP
      rcases BC.Ty.TPeel_m404B.toSAD_m404B (D := D) hn hp with h' | ⟨a₀, p, c, h'⟩
      · refine .inl (hX.endExt_m404B (fun N' hN' => ?_) fun A hA => ?_)
        · cases Read.det hN' hrN
          exact h'
        · subst hA
          cases hp.of_bot_m404B
      · exact .inr (.inr ⟨X, a₀, p, c, h'⟩)
  · exact .inr (.inl hm)

/-- **The activation-site descent from the reached reservation** (round m404B): the reservation's
    own typing, inverted at the node (`ArlDesc_m329A.leaf`), lifted to the field by the
    descent's rebuild. -/
theorem ArlRes_m329A.ofNode_m404B {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {α β : Option Lifetime} {τ_p : BC.Ty} {v_c : Value} {F : BC.Ty} {v N : Value}
    {P : PathElems} {A A' : BC.LftSet} {t t' : BC.Ty} (hrN : Read v P N)
    (h : ArlRes_m329A D Δ Γ α β τ_p v_c F N [] A' t')
    (hreb : ∀ u v', BC.SubtypeTF D Δ Γ A' u.toBC t' → Write v P u v' →
      BC.SubtypeTF D Δ Γ A v'.toBC t) :
    ArlRes_m329A D Δ Γ α β τ_p v_c F v P A t := by
  rcases h with ⟨Αn, e, hg, hf, hr⟩ | ⟨P₁, P₂, N₁, A₁, t₁, hP, hr₁, hs, hr', hrule⟩
  · refine .inl ⟨Αn, e, hg, hf, fun u v' hu hw => hreb u v' ?_ hw⟩
    exact hr u u hu (.base rfl rfl)
  · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hP.symm
    cases Read.det hr₁ (.base rfl rfl)
    refine .inr ⟨P, [], N, A₁, t₁, by simp, hrN, hs, fun u v' hu hw => hreb u v' ?_ hw, hrule⟩
    exact hr' u u hu (.base rfl rfl)

/-! ### RF-DESC: the RightForget site's node in the field's own typing -/

/-- Peels compose. -/
theorem BC.Ty.TPeel_m404B.trans_m404B {X Y Z : BC.Ty} (h₁ : BC.Ty.TPeel_m404B X Y)
    (h₂ : BC.Ty.TPeel_m404B Y Z) : BC.Ty.TPeel_m404B X Z := by
  induction h₁ with
  | refl => exact h₂
  | mutLoan _ ih => exact .mutLoan (ih h₂)
  | shrLoan _ ih => exact .shrLoan (ih h₂)
  | resLoan _ ih => exact .resLoan (ih h₂)
  | resBorrow _ ih => exact .resBorrow (ih h₂)

/-- An image extends along a peel of its target. -/
theorem WDImg_m404B.peel_m404B {D : BC.DeclCtx} {v : Value} {t : BC.Ty} {P : PathElems}
    {t' t'' : BC.Ty} (h : WDImg_m404B D v t P t') (hp : BC.Ty.TPeel_m404B t' t'') :
    WDImg_m404B D v t P t'' := by
  rcases h with ⟨h0, h1⟩ | hm
  · refine .inl ⟨fun hP => (h0 hP).trans_m404B hp, fun hP => ?_⟩
    obtain ⟨X, hX, hX'⟩ := h1 hP
    exact ⟨X, hX, hX'.trans_m404B hp⟩
  · exact .inr hm

/-- Proof-only (round m404B): **the realization of a RightForget site at a node typed `N ≤ t'`
    (at `A'`)**: a live lifetime `ρ` whose mutable-loan layer `mut_loan ρ τ''` is reached from `t'`
    by the derivation's target-side peels, the self-typed view `mut_loan ρ (toBC N)` below it, and
    the rebuild of `t'` from below it. -/
def RfLeaf_m404B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (N : Value) (A' : BC.LftSet)
    (t' : BC.Ty) : Prop :=
  ∃ (ρ : Lifetime) (τ'' : BC.Ty) (A'' : BC.LftSet), BC.LftLive Γ ρ ∧
    BC.Ty.TPeel_m404B t' (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ'') ∧
    BC.SubtypeTF D Δ Γ A'' (.mutLoan (BC.LftVar.ofOpt (some ρ)) N.toBC)
      (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ'') ∧
    ∀ w, BC.SubtypeTF D Δ Γ A'' w (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ'') →
      BC.SubtypeTF D Δ Γ A' w t'

/-- Proof-only (round m404B): **`RfLeaf_m404B` with the exact image**: the layer `mut_loan ρ τ''` IS
    the `StructAtD D true` image of the field type `t` of `v` at `P` (the VML leaf's premise). -/
def RfLeafX_m404B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value) (t : BC.Ty)
    (P : PathElems) (N : Value) (A' : BC.LftSet) (t' : BC.Ty) : Prop :=
  ∃ (ρ : Lifetime) (τ'' : BC.Ty) (A'' : BC.LftSet), BC.LftLive Γ ρ ∧
    Value.StructAtD D true v t P (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ'') ∧
    BC.SubtypeTF D Δ Γ A'' (.mutLoan (BC.LftVar.ofOpt (some ρ)) N.toBC)
      (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ'') ∧
    ∀ w, BC.SubtypeTF D Δ Γ A'' w (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ'') →
      BC.SubtypeTF D Δ Γ A' w t'

namespace RfLeaf_m404B

variable {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx} {N : Value} {A' : BC.LftSet}

/-- Subtype-MutableLoan-RightForget at a live lifetime: the self-typed VML. -/
theorem of_rightForget {ρ : Lifetime} {τ'' : BC.Ty} (hρ : BC.LftLive Γ ρ)
    (hk : BC.SubtypeTF D Δ (Γ.killOpt (some ρ)) A' N.toBC τ'')
    (hf : BC.Forgettable D Δ Γ A' true N.toBC) :
    RfLeaf_m404B D Δ Γ N A' (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ'') :=
  ⟨ρ, τ'', A', hρ, .refl, BC.SubtypeTF.selfRecheck_fwv hk hf, fun _ h => h⟩

/-- Subtype-MutableLoan-Right at a live lifetime: the congruence. -/
theorem of_mutLoanRight {ρ : Lifetime} {τ'' : BC.Ty} (hρ : BC.LftLive Γ ρ)
    (h : BC.SubtypeTF D Δ Γ A' N.toBC τ'') :
    RfLeaf_m404B D Δ Γ N A' (.mutLoan (BC.LftVar.ofOpt (some ρ)) τ'') :=
  ⟨ρ, τ'', A', hρ, .refl, .mutLoan (α := some ρ) (β := some ρ) (by simp) (by simp) .refl h,
    fun _ h => h⟩

/-- Through a type-level mutable loan peeled by Subtype-MutableLoan-Right. -/
theorem peelMut {a : Option Lifetime} {τ'' : BC.Ty} (h : RfLeaf_m404B D Δ Γ N A' τ'') :
    RfLeaf_m404B D Δ Γ N A' (.mutLoan (BC.LftVar.ofOpt a) τ'') := by
  obtain ⟨ρ, τ₀, A'', hρ, hp, hleaf, hreb⟩ := h
  exact ⟨ρ, τ₀, A'', hρ, .mutLoan hp, hleaf,
    fun w hw => .mutLoanRight (α := a) rfl (by simp) (hreb w hw)⟩

/-- Through a type-level shared loan peeled by Subtype-SharedLoan-Right. -/
theorem peelShr {a : Option Lifetime} {τ'' : BC.Ty}
    (h : RfLeaf_m404B D Δ Γ N (insert a A') τ'') :
    RfLeaf_m404B D Δ Γ N A' (.shrLoan a τ'') := by
  obtain ⟨ρ, τ₀, A'', hρ, hp, hleaf, hreb⟩ := h
  exact ⟨ρ, τ₀, A'', hρ, .shrLoan hp, hleaf, fun w hw => .shrLoanRight rfl rfl (hreb w hw)⟩

end RfLeaf_m404B

/-- **B-ST at the RightForget site** (round m404B): a realization of the node's own typing
    (`RfLeaf_m404B`) has the exact image, unless the image was lost, the node holds a live
    reservation, or the layer is a reserved-loan type's future loan. -/
theorem RfLeaf_m404B.exact_m404B {D : BC.DeclCtx} {Δ : BC.TyVarCtx} {Γ : BC.LftCtx}
    {v N : Value} {t : BC.Ty} {P : PathElems} {A' : BC.LftSet} {t' : BC.Ty}
    (h : RfLeaf_m404B D Δ Γ N A' t') (hi : WDImg_m404B D v t P t') (hrN : Read v P N) :
    RfLeafX_m404B D Δ Γ v t P N A' t' ∨ v.ResMis_m404B P ∨ N.HoldsLiveRes ∨
      ∃ (X : BC.Ty) (a₀ : Option BC.LftVar) (p c τ'' : BC.Ty) (ρ : Lifetime),
        BC.Ty.TPeel_m404B X (.resLoan a₀ p c (BC.LftVar.ofOpt (some ρ)) τ'') := by
  obtain ⟨ρ, τ'', A'', hρ, hp, hleaf, hreb⟩ := h
  by_cases hn : N.HoldsLiveRes
  · exact .inr (.inr (.inl hn))
  rcases (hi.peel_m404B hp).exact_m404B hrN hn with hS | hm | ⟨X, a₀, p, c, hX⟩
  · exact .inl ⟨ρ, τ'', A'', hρ, hS, hleaf, hreb⟩
  · exact .inr (.inl hm)
  · exact .inr (.inr (.inr ⟨X, a₀, p, c, τ'', ρ, hX⟩))

/-- Proof-only (round m404B): **the residue of RF-DESC** at a RightForget site `N` read at `P` in the
    field `v` typed `v ≤ t` at `A`: the field's own descent (`wdesc_m404B`) (a) reaches `N`, typed
    `N ≤ t'` at `A'` with its image and rebuild, but no live mutable-loan layer of `t'` reached by
    target-side loan peels has an exact image at `P` whose self-typed VML re-checks
    (`¬ RfLeafX_m404B`); or (b) stops strictly above `N` at a residue stop of ESC-WRAP
    (`ArlEscRes_m404B`: RightForget at a live lifetime with no exact image, or a forgetting rule
    with no mutable borrow below on a transparent, hard-free path). -/
def RfDescRes_m404B (D : BC.DeclCtx) (Δ : BC.TyVarCtx) (Γ : BC.LftCtx) (v : Value)
    (P : PathElems) (A : BC.LftSet) (t : BC.Ty) (N : Value) : Prop :=
  (∃ (t' : BC.Ty) (A' : BC.LftSet), BC.SubtypeTF D Δ Γ A' N.toBC t' ∧ WDImg_m404B D v t P t' ∧
    (∀ u v', BC.SubtypeTF D Δ Γ A' u.toBC t' → Write v P u v' → BC.SubtypeTF D Δ Γ A v'.toBC t) ∧
    ¬ RfLeafX_m404B D Δ Γ v t P N A' t') ∨
  ArlEscRes_m404B D Δ Γ v P A t

end BorrowCheck.LLBCA
