module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.KillStepBlocked
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.AnchorClosed

/-!
# Kill-steps through anchored folds

Proof-only (G-7, `reports/bc3-assess-g7.md` §2–§3.1). `Forgettable.killStep_or_blocked` stops at
every anchored ADT value. In an anchor-closed context (`Value.AnchorClosed`, e.g. `Γ^Ω` for a
binding of `Ω`), Forgettable-Adt's field context of an anchored fold is the context itself
(`Value.AnchorClosed.extend_eq`), so the LLBCα route descends through it. The BC route, entered at
the stored view of a pinned or cyclic mutable borrow, descends through an anchored fold whose anchor
is dead; below a cyclic mutable borrow the anchors are dead (`anchors_contained`).
`Forgettable.killStep_or_pinnedAnchored` is the descent: it stops only at a var payload, or at an
anchored fold with a live anchor below the content of a pinned mutable borrow, with no bottom
between them (the open residue of `reports/bc3-assess-g7.md` §3.1(c)).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Forgettable-Adt at a field, when the field context of the fold is the context. -/
theorem Forgettable.adt_field {Δ : TyVarCtx} {K : BC.LftCtx} {Α : BC.LftSet} {inside : Bool}
    {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {k : Nat} {d : Value}
    (hf : Forgettable D Δ K Α inside (.adt T n cons αs τs vs ηs ζ φ)) (hd : vs[k]? = some d)
    (hΓ : K.extend ηs (ζ.toList.flatMap fun ζ => ηs.map fun η =>
      (⟨some ζ, some η⟩ : BC.LftOptConstraint)) = K) :
    Forgettable D Δ K Α inside d := by
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hd
  cases hf with
  | adt hv _ _ _ _ _ _ hΓh hfields =>
      cases hv
      subst hΓh
      simpa only [hΓ] using hfields k hk
  | _ => simp_all

/-- A field of an anchored fold with a dead anchor has a forgettability source when the fold has
    one: through Forgettable-Adt (`BC.LftCtx.extend_anchor_eq_of_live`), or through the BC view
    and the declared field types, which the well-formedness types in `kill(K, ζ) = K`. -/
theorem Value.ForgetSource.adt_field_dead {Δ : TyVarCtx} {K : BC.LftCtx} (hD : D.WellFormed)
    {T : String} {n : Nat} {cons : Bool} {αs : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {z : Lifetime} {φ : Bool} {k : Nat} {d : Value}
    {Α' : BC.LftSet} {a : Bool}
    (hs : (Value.adt T n cons αs τs vs ηs (some z) φ).ForgetSource D Δ K)
    (hwf : (Value.adt T n cons αs τs vs ηs (some z) φ).WellFormed D Δ K Α' a)
    (hlive : ∀ η ∈ ηs, η ∈ K.live) (hdead : BC.LftDead K (some z)) (hd : vs[k]? = some d) :
    d.ForgetSource D Δ K := by
  rcases hs with ⟨Α, inside, hf⟩ | ⟨τ, hfτ, hty⟩
  · exact .inl ⟨Α, inside, hf.adt_field hd (BC.LftCtx.extend_anchor_eq_of_live hlive hdead)⟩
  · have hbc := BC.Forgettable.of_subtypeRecCS hty hfτ
    have hh := hbc.forgetHead hD (hwf.weak hD).toBCWF
    obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hd
    cases cons with
    | true =>
        simp only [Value.toBC, BC.ForgetHead] at hh
        exact .of_bc (hh _ (List.mem_map_of_mem (List.getElem_mem hk)))
    | false =>
        obtain ⟨T_d, hT, hcn, -, -, -, -, -, hlen, -, hty', -⟩ := hwf
        cases αs with
        | none => exact absurd (hcn.mpr rfl) Bool.false_ne_true
        | some hdr =>
            obtain ⟨αs, θ₀⟩ := hdr
            simp only [Bool.false_eq_true, ↓reduceIte, Option.map_some, Option.getD_some]
              at hlen hty'
            have hk' : k < (T_d.fieldTypesExists n αs τs (ηs.map some)).length := hlen ▸ hk
            have hfield := hty' trivial k hk hk'
            rw [BC.LftCtx.kill_eq_of_dead hdead] at hfield
            simp only [Value.toBC, BC.ForgetHead] at hh
            have hft := hh T_d hT n (ηs.map some) _
              (by
                have hαs : List.map BC.LftVar.toFree? (αs.map BC.LftVar.ofOpt) = αs := by
                  simp [List.map_map, Function.comp_def, BC.LftVar.toFree?_ofOpt]
                rw [coeLft_eq_map, hαs]
                exact List.getElem_mem hk')
            exact .of_bc (BC.Forgettable.of_subtypeRecCS hfield hft.change_alpha_inside)

/-- The mode of the descent `Forgettable.killStep_or_pinnedAnchored` at a value `c` read at `Qc` in
    `v`: LLBCα forgettability; or a forgettability source with dead fold anchors (below a cyclic
    mutable borrow, `anchors_contained`); or a forgettability source below the content `u` of a
    pinned mutable borrow of `v`, along a path without bottoms. -/
def Value.ForgetMode (D : BC.DeclCtx) (Δ : TyVarCtx) (K : BC.LftCtx) (v : Value) (Qc : PathElems)
    (c : Value) : Prop :=
  (∃ Α inside, Forgettable D Δ K Α inside c) ∨
    (c.ForgetSource D Δ K ∧ c.AnchorsDead K) ∨
    (c.ForgetSource D Δ K ∧ ∃ (Q₀ Q₁ : PathElems) (ℓ : LoanId) (α₀ : Lifetime)
      (β : Option Lifetime) (τ_p_0 τ_p τ_c : BC.Ty) (u : Value),
      Qc = Q₀ ++ .deref :: Q₁ ∧ PathElem.bot ∉ Q₁ ∧
      Read v Q₀ (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u) ∧ Read u Q₁ c)

theorem Value.ForgetMode.source {Δ : TyVarCtx} {K : BC.LftCtx} {v : Value} {Qc : PathElems}
    {c : Value} (h : Value.ForgetMode D Δ K v Qc c) : c.ForgetSource D Δ K := by
  rcases h with ⟨Α, inside, hf⟩ | ⟨hs, -⟩ | ⟨hs, -⟩
  · exact .inl ⟨Α, inside, hf⟩
  · exact hs
  · exact hs

/-- **The open residue of the anchored descent** (`reports/bc3-assess-g7.md` §3.1(c)): `y`, read
    at `Q` in `v`, is an anchored fold whose anchor is live in `K`, below the content `u` of a
    pinned mutable borrow of `v`, with no bottom between them. -/
def Value.PinnedAnchoredAt (K : BC.LftCtx) (v : Value) (Q : PathElems) (y : Value) : Prop :=
  ∃ (T : String) (n : Nat) (cons : Bool) (αs : Option AdtHeader) (τs : List BC.Ty)
    (υs : List Value) (ηs : List Lifetime) (z : Lifetime) (φ : Bool),
    y = .adt T n cons αs τs υs ηs (some z) φ ∧ z ∈ K.live ∧
    ∃ (Q₀ Q₁ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (β : Option Lifetime)
      (τ_p_0 τ_p τ_c : BC.Ty) (u : Value),
      Q = Q₀ ++ .deref :: Q₁ ∧ PathElem.bot ∉ Q₁ ∧
      Read v Q₀ (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u) ∧ Read u Q₁ y

/-- **Forgettability sources through anchored folds** (G-7, `reports/bc3-assess-g7.md` §3.1): in
    an anchor-closed context with contained fold anchors, from a value in a descent mode
    (`Value.ForgetMode`), every value read below it has a forgettability source, unless it lies
    below a var payload or below an anchored fold with a live anchor reached only through the
    content of a pinned mutable borrow (`Value.PinnedAnchoredAt`). -/
theorem Forgettable.source_or_pinnedAnchored {Δ : TyVarCtx} {K : BC.LftCtx} (hD : D.WellFormed)
    {t : Value} {v : Value} {Α : BC.LftSet} {a : Bool} (hwf : v.WellFormed D Δ K Α a)
    (hlive : ∀ η ∈ v.hidden, η ∈ K.live) (hac : v.AnchorClosed K)
    (hcont : v.AnchorsContained K) :
    ∀ {R Qc : PathElems} {c : Value}, Read v Qc c → Value.ForgetMode D Δ K v Qc c →
    Read c R t →
    t.ForgetSource D Δ K ∨
      ∃ (Q : PathElems) (e : PathElem) (R' : PathElems) (y d : Value),
        Qc ++ R = Q ++ e :: R' ∧ Read v Q y ∧ y.childAt e = some d ∧
        Read d R' t ∧
        ((∃ name, y = .var name d) ∨ Value.PinnedAnchoredAt K v Q y)
  | [], Qc, c, hQc, hm, hR => by
      obtain rfl := Read.det hR (.base rfl rfl)
      exact .inl hm.source
  | e :: R, Qc, c, hQc, hm, hR => by
      obtain ⟨d, hcd, hdR⟩ := Read.cons_iff.mp hR
      have hcd1 : Read c [e] d := Read.cons_iff.mpr ⟨d, hcd, .base rfl rfl⟩
      have hQd : Read v (Qc ++ [e]) d := hQc.append hcd1
      have hP : Qc ++ e :: R = (Qc ++ [e]) ++ R := by simp
      have hwfc := hwf.read_at hQc
      have hlc : ∀ η ∈ c.hidden, η ∈ K.live := fun η hη => hlive η (hQc.hidden_subset η hη)
      have hs : c.ForgetSource D Δ K := hm.source
      have hrec : Value.ForgetMode D Δ K v (Qc ++ [e]) d →
          t.ForgetSource D Δ K ∨
            ∃ (Q : PathElems) (e' : PathElem) (R' : PathElems) (y d' : Value),
              Qc ++ e :: R = Q ++ e' :: R' ∧ Read v Q y ∧ y.childAt e' = some d' ∧
              Read d' R' t ∧
              ((∃ name, y = .var name d') ∨ Value.PinnedAnchoredAt K v Q y) := by
        intro hmd
        rcases Forgettable.source_or_pinnedAnchored hD hwf hlive hac hcont hQd hmd hdR with
          hk | ⟨Q, e', R', y, d', hP', hQ, hy, hR', hb⟩
        · exact .inl hk
        · exact .inr ⟨Q, e', R', y, d', hP.trans hP', hQ, hy, hR', hb⟩
      have hpin : e ≠ .bot → d.ForgetSource D Δ K →
          (∃ (Q₀ Q₁ : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (β : Option Lifetime)
            (τ_p_0 τ_p τ_c : BC.Ty) (u : Value), Qc = Q₀ ++ .deref :: Q₁ ∧
            PathElem.bot ∉ Q₁ ∧ Read v Q₀ (.pinnedMutBorrow ℓ α₀ β τ_p_0 τ_p τ_c u) ∧
            Read u Q₁ c) →
          Value.ForgetMode D Δ K v (Qc ++ [e]) d := by
        rintro hne hsd ⟨Q₀, Q₁, ℓ', α₀', β, τ₀', τ', τ_c, u, rfl, hb, hpm, hu⟩
        refine .inr (.inr ⟨hsd, Q₀, Q₁ ++ [e], ℓ', α₀', β, τ₀', τ', τ_c, u, by simp, ?_, hpm,
          hu.append hcd1⟩)
        simp only [List.mem_append, List.mem_singleton, not_or]
        exact ⟨hb, hne.symm⟩
      have hgen : (∀ name, c ≠ .var name d) →
          (∀ T n cons αs τs υs ηs z φ, c ≠ .adt T n cons αs τs υs ηs (some z) φ) →
          (∀ ℓ α₀ β_c τ_p_0 τ_p τ_c, c ≠ .pinnedMutBorrow ℓ α₀ β_c τ_p_0 τ_p τ_c d) →
          (∀ ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c, c ≠ .cyclicMutBorrow ℓ Α_c β τ_p_0 τ_p τ_c_0 τ_c d) →
          e ≠ .bot →
          t.ForgetSource D Δ K ∨
            ∃ (Q : PathElems) (e' : PathElem) (R' : PathElems) (y d' : Value),
              Qc ++ e :: R = Q ++ e' :: R' ∧ Read v Q y ∧ y.childAt e' = some d' ∧
              Read d' R' t ∧
              ((∃ name, y = .var name d') ∨ Value.PinnedAnchoredAt K v Q y) := by
        intro hnv hna hnp hnc hne
        have hsd := hs.child hD hwfc hlc hcd hnv hna
        apply hrec
        rcases hm with ⟨Α', i, hf⟩ | ⟨-, had⟩ | ⟨-, hpm⟩
        · cases hfc : c.forgetChildAt e with
          | some d' =>
              obtain rfl : d' = d :=
                Option.some.inj ((Value.childAt_of_forgetChildAt hfc).symm.trans hcd)
              exact .inl (hf.forgetChild hfc hwfc hlc)
          | none =>
              rcases Value.forgetBlocked_cases' hcd hfc with ⟨name, h⟩ |
                  ⟨T, n, cons, αs, τs, υs, ηs, z, φ, h⟩ |
                  ⟨ℓ', α₀', β_c, τ₀', τ', τ_c, h, -⟩ | ⟨ℓ', Α_c, β, τ₀', τ', τ_c0, τ_c, h, -⟩ |
                  ⟨T, n, τs, υs, V, h, hle⟩
              · exact absurd h (hnv name)
              · exact absurd h (hna T n cons αs τs υs ηs z φ)
              · exact absurd h (hnp ℓ' α₀' β_c τ₀' τ' τ_c)
              · exact absurd h (hnc ℓ' Α_c β τ₀' τ' τ_c0 τ_c)
              · subst h
                exact absurd hwfc.variants_lt_length_ksb (by omega)
        · refine .inr (.inl ⟨hsd, hcd1.anchorsDead ?_ had⟩)
          simpa using hne.symm
        · exact hpin hne hsd hpm
      cases c with
      | var name u =>
          cases e with
          | var =>
              simp only [Value.childAt, Option.some.injEq] at hcd
              subst hcd
              exact .inr ⟨Qc, .var, R, _, u, rfl, hQc, rfl, hdR, .inl ⟨name, rfl⟩⟩
          | _ => simp [Value.childAt] at hcd
      | adt T n cons αs τs vs ηs ζ φ =>
          cases ζ with
          | none =>
              refine hgen (fun _ h => nomatch h) (fun _ _ _ _ _ _ _ _ _ h => by cases h)
                (fun _ _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ _ h => nomatch h) ?_
              rintro rfl
              simp [Value.childAt] at hcd
          | some z =>
              cases e with
              | field k =>
                  simp only [Value.childAt] at hcd
                  have hηs : ∀ η ∈ ηs, η ∈ K.live := fun η hη => hlc η (by simp [Value.hidden, hη])
                  rcases hm with ⟨Α', i, hf⟩ | ⟨-, had⟩ | ⟨-, hpm⟩
                  · exact hrec (.inl ⟨Α', i, hf.adt_field hcd ((hac.read hQc).extend_eq hηs)⟩)
                  · obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hcd
                    exact hrec (.inr (.inl ⟨hs.adt_field_dead hD hwfc hηs had.1
                      (List.getElem?_eq_getElem hk), Values.AnchorsDead.get had.2 k hk⟩))
                  · by_cases hz : z ∈ K.live
                    · obtain ⟨Q₀, Q₁, ℓ', α₀', β, τ₀', τ', τ_c, u, hQ, hb, hpmb, hu⟩ := hpm
                      exact .inr ⟨Qc, .field k, R, _, d, rfl, hQc, hcd, hdR,
                        .inr ⟨T, n, cons, αs, τs, vs, ηs, z, φ, rfl, hz, Q₀, Q₁, ℓ', α₀', β, τ₀',
                          τ', τ_c, u, hQ, hb, hpmb, hu⟩⟩
                    · exact hrec (hpin (by simp) (hs.adt_field_dead hD hwfc hηs (.dead rfl hz) hcd) hpm)
              | _ => simp [Value.childAt] at hcd
      | variants T n τs vs V =>
          refine hgen (fun _ h => nomatch h) (fun _ _ _ _ _ _ _ _ _ h => by cases h)
            (fun _ _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ _ h => nomatch h) ?_
          rintro rfl
          simp [Value.childAt] at hcd
      | bot o τ =>
          cases o with
          | none =>
              cases e with
              | _ => simp [Value.childAt] at hcd
          | some u =>
              cases e with
              | bot =>
                  simp only [Value.childAt, Option.some.injEq] at hcd
                  subst hcd
                  exact hrec (.inl ⟨_, _, hwfc.1⟩)
              | _ => simp [Value.childAt] at hcd
      | deadMutBorrow _ _ _ _ _ o =>
          cases o with
          | none =>
              cases e with
              | _ => simp [Value.childAt] at hcd
          | some u =>
              cases e with
              | bot =>
                  simp only [Value.childAt, Option.some.injEq] at hcd
                  subst hcd
                  obtain ⟨-, -, -, -, -, -, -, hfu, -⟩ := hwfc
                  exact hrec (.inl ⟨_, _, hfu⟩)
              | _ => simp [Value.childAt] at hcd
      | deadShrBorrow _ _ _ o =>
          cases o with
          | none =>
              cases e with
              | _ => simp [Value.childAt] at hcd
          | some u =>
              cases e with
              | bot =>
                  simp only [Value.childAt, Option.some.injEq] at hcd
                  subst hcd
                  obtain ⟨-, -, -, -, hfu, -⟩ := hwfc
                  exact hrec (.inl ⟨_, _, hfu⟩)
              | _ => simp [Value.childAt] at hcd
      | cyclicMutBorrow ℓ' Α_c β τ₀' τ' τ_c0 τ_c u =>
          cases e with
          | cycle =>
              have hsd := hs.child hD hwfc hlc hcd (fun _ h => nomatch h)
                (fun _ _ _ _ _ _ _ _ _ h => nomatch h)
              simp only [Value.childAt, Option.some.injEq] at hcd
              subst hcd
              exact hrec (.inr (.inl ⟨hsd, (hQc.anchorsContained hcont).1⟩))
          | _ => simp [Value.childAt] at hcd
      | pinnedMutBorrow ℓ' α₀' β τ₀' τ' τ_c u =>
          cases e with
          | deref =>
              have hsd := hs.child hD hwfc hlc hcd (fun _ h => nomatch h)
                (fun _ _ _ _ _ _ _ _ _ h => nomatch h)
              simp only [Value.childAt, Option.some.injEq] at hcd
              subst hcd
              exact hrec (.inr (.inr ⟨hsd, Qc, [], ℓ', α₀', β, τ₀', τ', τ_c, u, rfl, by simp, hQc,
                .base rfl rfl⟩))
          | _ => simp [Value.childAt] at hcd
      | lit | tuple | mutLoan | mutBorrow | cyclicMutLoan | virtualMutLoan
        | fakeMutLoan | shrLoan | shrBorrow | resBorrow | activatedResBorrow
        | cyclicResBorrow | resLoan | activatedResLoan | cyclicResLoan | box | fnPtr
        | ifThenElse =>
          refine hgen (fun _ h => nomatch h) (fun _ _ _ _ _ _ _ _ _ h => nomatch h)
            (fun _ _ _ _ _ _ h => nomatch h) (fun _ _ _ _ _ _ _ h => nomatch h) ?_
          rintro rfl
          simp [Value.childAt] at hcd

/-- **Kill-steps through anchored folds** (G-7, `reports/bc3-assess-g7.md` §3.1): in an
    anchor-closed context with contained fold anchors, from a value in a descent mode
    (`Value.ForgetMode`), a mutable borrow has its kill-step at its current lifetime, unless it lies
    below a var payload or below an anchored fold with a live anchor reached only through the
    content of a pinned mutable borrow (`Value.PinnedAnchoredAt`). -/
theorem Forgettable.killStep_or_pinnedAnchored {Δ : TyVarCtx} {K : BC.LftCtx} (hD : D.WellFormed)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    {v : Value} {Α : BC.LftSet} {a : Bool} (hwf : v.WellFormed D Δ K Α a)
    (hlive : ∀ η ∈ v.hidden, η ∈ K.live) (hac : v.AnchorClosed K)
    (hcont : v.AnchorsContained K) {R Qc : PathElems} {c : Value} (hQc : Read v Qc c)
    (hm : Value.ForgetMode D Δ K v Qc c) (hR : Read c R (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    HasType D Δ (K.killOpt α) ∅ w τ_p ∨
      ∃ (Q : PathElems) (e : PathElem) (R' : PathElems) (y d : Value),
        Qc ++ R = Q ++ e :: R' ∧ Read v Q y ∧ y.childAt e = some d ∧
        Read d R' (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧
        ((∃ name, y = .var name d) ∨ Value.PinnedAnchoredAt K v Q y) := by
  rcases Forgettable.source_or_pinnedAnchored hD hwf hlive hac hcont hQc hm hR with hs | hb
  · exact .inl (hs.mutBorrow hD (hwf.read_at (hQc.append hR)))
  · exact .inr hb

end BorrowCheck.LLBCA

end
