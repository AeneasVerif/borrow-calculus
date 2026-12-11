module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassFFNormAct574
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldPassHDem484

/-!
# The fold pass at a hiding fold: F-FF chains, RELAX-DEAD, ActNRAISE at a hiding fold (round m577B)

`reports/bc3-wB-m577.md` (agent F, round 1 of `reports/bc3-wI-m576.md`). Proof-only lemmas for case F
of the pass residue `fold_pass_residual_open_m398A`, stated BELOW `Reorg/FoldPassRun.lean` (the
wiring round calls them from there): each producer ends in a current-frame P-RELAX run
(`Relation.ReflTransGen Env.PassRelaxOne_m484A`) followed by the fields of
`Env.PassReRun_m484A.done` written out, or in a named leftover.

* (i) `Env.ffChainShapeLR_m576F` — a pass subject whose pin path crosses no activated node
  (`Value.NoActOn_m576F`, "F-FF": only folds above the innermost fold) and is not visible has the
  loan-spine chain shape through reservations `Env.ExitChainShapeLR_m527B`, so the residue's
  premise `hnCHRP` fires there.
* (ii) `fold_pass_relaxDead_m576F` — RELAX-DEAD: a P-RELAX of a nested fold `K` to a header for
  which the NORMED subject re-checks `K`'s field (the header in which the subject's image region is
  `∅`), then the guarded NORM-ready decomposition.
* (iii) `Env.ChainLeftLRS1R_m576F`, `fold_pass_ls1_m576F` — the (LS1) leftover of the pass's chain
  walk, with the rebuild of its node judgement: RELAX-DEAD's parent re-check is the node judgement
  at the re-headed node (`Env.LS1RAt_m576F.parentRecheck`); RELAX-DEAD applies when the subject lies
  at a loan spine of the nested fold's field and a header is admissible (`Env.RelaxDeadAdm_m576F`),
  else the leftover `Env.RelaxDeadLeft_m576F`. `Env.relaxDeadAdmTV_m576F` derives admissibility in
  HF-LS1's class (a covariant type-variable field holding the subject, the region variant of
  HID-BELOW-VIEW) from the new header's BC forgettability; `fold_pass_ls1Relax_m576F` is the P-RELAX
  alone (deeper chains).
* (iv) `Env.admHiding_m576F` — at a HIDING fold (a constructor with existentials, so no
  one-constructor existential-free structure) reached by a trans-free `adt ≤ adt` judgement, the
  image itself is an admissible ActNRAISE / P-RELAX header (`Env.RelaxHeaderData`'s first,
  index-free disjunct); a constructed image is impossible there (`Env.consImgHiding_m576F`).
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx} {Δ : TyVarCtx}

/-! ## (iv) A hiding fold: the image header is admissible -/

/-- **A fold whose constructor has existentials is no one-constructor existential-free structure**
    (round m577B). -/
theorem BC.TypeDecl.notStruct_of_hiding_m576F {T_d : BC.TypeDecl} {n : Nat}
    (hn : n < T_d.constructors.length) (hex : T_d.ctorExists n ≠ []) :
    ¬ (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = []) := by
  rintro ⟨h1, h0⟩
  obtain rfl : n = 0 := by omega
  exact hex h0

/-- **At a non-structure fold the trans-free image of its header is an admissible P-RELAX /
    ActNRAISE header** (round m577B, G2 of `reports/bc3-wI-m576.md`): `Subtype-Adt`'s premises are
    `LftComp` / `SubtypeMV` without index (`BC.SubtypeTF.relaxData_m420A`), i.e.
    `Env.RelaxHeaderData`'s FIRST disjunct at ANY index `Α`; the other outcome of
    `relaxData_m420A` is a one-constructor existential-free structure. The new header is the image
    itself (`Refl`), valid and good for the view `a` whenever the image's lifetimes are among those of
    a valid type `σ` none of whose lifetimes is `NormBad` (the activated walk: the node's stored
    type `τ_s`; the fold walk: the parent's field type). This is the walk's test `hadm`
    (`fold_pass_actChainAt_m481A`, `fold_pass_chainAtLR_m527B`). -/
theorem Env.admHiding_m576F {Γh : BC.LftCtx} {Α Α'' : BC.LftSet} {a : Lifetime} {T : String}
    {T_d : BC.TypeDecl} {n : Nat} {αs αs' : List (Option Lifetime)} {τs τs' : List BC.Ty}
    {ηs : List Lifetime} {σ : BC.Ty}
    (hT : D.HasTypeDecl T T_d) (hns : ¬ (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = []))
    (hτwf : ∀ v ∈ τs, v.WellFormed D Δ.toBC)
    (hsub : BC.SubtypeTF D Δ.toBC Γh Α'' (.adt T (αs.map BC.LftVar.ofOpt) τs)
      (.adt T (αs'.map BC.LftVar.ofOpt) τs'))
    (hsup : (BC.Ty.adt T (αs'.map BC.LftVar.ofOpt) τs').lifetimes ⊆ σ.lifetimes)
    (hσv : σ.ValidLifetimes Γh) (hσok : ∀ y ∈ σ.lifetimes, ¬ BC.NormBad Γh a (some y)) :
    ∃ (αs₂ : List (Option Lifetime)) (τs₂ : List BC.Ty) (T_d₁ : BC.TypeDecl),
      D.HasTypeDecl T T_d₁ ∧ Env.RelaxHeaderData D Δ Γh Α T T_d₁ n αs αs₂ τs τs₂ ηs ∧
      BC.SubtypeTF D Δ.toBC Γh Α'' (.adt T (αs₂.map BC.LftVar.ofOpt) τs₂)
        (.adt T (αs'.map BC.LftVar.ofOpt) τs') ∧
      (BC.Ty.adt T (αs₂.map BC.LftVar.ofOpt) τs₂).ValidLifetimes Γh ∧
      ∀ l ∈ (BC.Ty.adt T (αs₂.map BC.LftVar.ofOpt) τs₂).lifetimes, ¬ BC.NormBad Γh a (some l) := by
  rcases BC.SubtypeTF.relaxData_m420A hT hτwf hsub with
    ⟨hlen, hlenτ, hαc, hMV, hcτ, hτ'wf⟩ | ⟨hone, hex, -⟩
  · refine ⟨αs', τs', T_d, hT, .inl ⟨hlen, hlenτ, hαc, hMV, hcτ, hτ'wf⟩, .refl rfl, ?_,
      fun l hl => hσok l (hsup hl)⟩
    exact BC.Ty.allValidLifetimes_iff_lifetimes.mpr fun α hα =>
      BC.Ty.allValidLifetimes_iff_lifetimes.mp hσv α (hsup hα)
  · exact absurd ⟨hone, hex⟩ hns

/-- **A non-structure fold has no constructed trans-free image** (round m577B): the only
    trans-free rule from an ADT to a constructor application is Subtype-Adt-Struct
    (`BC.SubtypeTF.adt_cons_struct_m476A`). -/
theorem Env.consImgHiding_m576F {Γh : BC.LftCtx} {Α : BC.LftSet} {T T' : String}
    {T_d : BC.TypeDecl} {n' : Nat} {αs : List (Option Lifetime)} {τs τs' υs : List BC.Ty}
    (hT : D.HasTypeDecl T T_d) (hns : ¬ (T_d.constructors.length = 1 ∧ T_d.ctorExists 0 = []))
    (hsub : BC.SubtypeTF D Δ.toBC Γh Α (.adt T (αs.map BC.LftVar.ofOpt) τs) (.cons T' n' τs' υs)) :
    False :=
  hns (BC.SubtypeTF.adt_cons_struct_m476A hT hsub)

/-! ## (i) F-FF: no activated node on the pin path ⇒ the loan-spine chain shape through reservations -/

/-- Proof-only (round m577B): **no activated node is crossed by `P` from `v`** (the F-FF class of
    the pass residue's case F: only folds are opaque on the subject's pin path). -/
def Value.NoActOn_m576F (v : Value) (P : PathElems) : Prop :=
  ¬ ∃ (Q R : PathElems) (u : Value), P = Q ++ .loan :: R ∧ Read v Q u ∧
    ((∃ (a : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
        u = .activatedResBorrow a τ_p β τ_f c) ∨
      (∃ (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty) (c : Value),
        u = .activatedResLoan a τ_p τ_c β τ_f c))

theorem Value.NoActOn_m576F.append {v c : Value} {Q S : PathElems}
    (h : v.NoActOn_m576F (Q ++ S)) (hr : Read v Q c) : c.NoActOn_m576F S := by
  rintro ⟨Q', R, u, rfl, hr', hu⟩
  exact h ⟨Q ++ Q', R, u, by simp, hr.append hr', hu⟩

/-- **One pin step** (round m577B): a `Value.pinChildAt` step enters a FOLDED field, the content of
    an activated node, or is a loan-spine step. -/
theorem Value.pinChildAt_cases_m576F {v c : Value} {e : PathElem} (h : v.pinChildAt e = some c) :
    (∃ (T : String) (n : Nat) (hd : Option AdtHeader) (τs : List BC.Ty) (vs : List Value)
        (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool) (k : Nat),
        v = .adt T n false hd τs vs ηs ζ φ ∧ e = .field k ∧ vs[k]? = some c) ∨
      ((∃ (a : Option Lifetime) (τ_p : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
          v = .activatedResBorrow a τ_p β τ_f c) ∨
        (∃ (a : Option Lifetime) (τ_p τ_c : BC.Ty) (β : Option Lifetime) (τ_f : BC.Ty),
          v = .activatedResLoan a τ_p τ_c β τ_f c)) ∧ e = .loan ∨
      ∀ P, v.LoanSpineAlong false (e :: P) ↔ c.LoanSpineAlong false P := by
  unfold Value.pinChildAt at h
  split at h
  next vs i =>
    refine .inr (.inr fun P => ?_)
    simp only [Value.LoanSpineAlong]
    exact ⟨fun ⟨c', hc', hP⟩ => by rw [h] at hc'; cases hc'; exact hP, fun hP => ⟨c, h, hP⟩⟩
  next =>
    simp only [Option.some.injEq] at h
    subst h
    exact .inr (.inr fun P => by simp only [Value.LoanSpineAlong])
  next =>
    simp only [Option.some.injEq] at h
    subst h
    exact .inr (.inr fun P => by simp only [Value.LoanSpineAlong])
  next =>
    simp only [Option.some.injEq] at h
    subst h
    exact .inr (.inr fun P => by simp only [Value.LoanSpineAlong])
  next =>
    simp only [Option.some.injEq] at h
    subst h
    exact .inr (.inr fun P => by simp only [Value.LoanSpineAlong])
  next =>
    simp only [Option.some.injEq] at h
    subst h
    exact .inr (.inr fun P => by simp only [Value.LoanSpineAlong])
  next T n cons hd τs vs ηs ζ φ i =>
    cases cons with
    | true =>
        refine .inr (.inr fun P => ?_)
        simp only [Value.LoanSpineAlong]
        exact ⟨fun ⟨c', hc', hP⟩ => by rw [h] at hc'; cases hc'; exact hP, fun hP => ⟨c, h, hP⟩⟩
    | false => exact .inl ⟨T, n, hd, τs, vs, ηs, ζ, φ, i, rfl, rfl, h⟩
  next T n τs vs V i =>
    refine .inr (.inr fun P => ?_)
    simp only [Value.LoanSpineAlong]
    exact ⟨fun ⟨c', hc', hP⟩ => by rw [h] at hc'; cases hc'; exact hP, fun hP => ⟨c, h, hP⟩⟩
  next =>
    simp only [Option.some.injEq] at h
    subst h
    exact .inr (.inr fun P => by simp only [Value.LoanSpineAlong])
  next a τ_p β τ_f c' =>
    simp only [Option.some.injEq] at h
    subst h
    exact .inr (.inl ⟨.inl ⟨a, τ_p, β, τ_f, rfl⟩, rfl⟩)
  next a τ_p τ_c β τ_f c' =>
    simp only [Option.some.injEq] at h
    subst h
    exact .inr (.inl ⟨.inr ⟨a, τ_p, τ_c, β, τ_f, rfl⟩, rfl⟩)
  next => cases h

/-- **The outermost fold of a pin path crossing no activated node** (round m577B; the dual of
    `Value.PinAlong.innermostOpaque_m570B`): a pin path that is not a loan spine and crosses no
    activated node is a loan spine `Q` to a FOLDED ADT, one of its fields, and a pin path below. -/
theorem Value.PinAlong.outermostFold_m576F : ∀ {P : PathElems} {v : Value}, v.PinAlong P →
    v.NoActOn_m576F P → ¬ v.LoanSpineAlong false P →
    ∃ (Q : PathElems) (k : Nat) (R : PathElems) (T : String) (n : Nat) (hd : Option AdtHeader)
      (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (ζ : Option Lifetime) (φ : Bool)
      (c : Value),
      P = Q ++ .field k :: R ∧ v.LoanSpineAlong false Q ∧
      Read v Q (.adt T n false hd τs vs ηs ζ φ) ∧ vs[k]? = some c ∧ c.PinAlong R
  | [], _, _, _, hn => (hn trivial).elim
  | e :: P, v, hpa, hna, hn => by
      obtain ⟨c, hc, hpc⟩ := hpa
      have hcv := Value.pinChildAt_childAt hc
      rcases Value.pinChildAt_cases_m576F hc with
        ⟨T, n, hd, τs, vs, ηs, ζ, φ, k, rfl, rfl, hk⟩ | ⟨hact, rfl⟩ | hsp
      · exact ⟨[], k, P, T, n, hd, τs, vs, ηs, ζ, φ, c, rfl, trivial, .base rfl rfl, hk, hpc⟩
      · exact (hna ⟨[], P, v, rfl, .base rfl rfl, hact.imp (fun ⟨a, τ_p, β, τ_f, h⟩ =>
          ⟨a, τ_p, β, τ_f, c, h⟩) (fun ⟨a, τ_p, τ_c, β, τ_f, h⟩ => ⟨a, τ_p, τ_c, β, τ_f, c, h⟩)⟩).elim
      · have hn' : ¬ c.LoanSpineAlong false P := fun h => hn ((hsp P).mpr h)
        have hna' : c.NoActOn_m576F P :=
          Value.NoActOn_m576F.append (Q := [e]) hna (Read.cons_iff.mpr ⟨c, hcv, .base rfl rfl⟩)
        obtain ⟨Q, k, R, T, n, hd, τs, vs, ηs, ζ, φ, c', hP, hQ, hrK, hk, hpR⟩ :=
          Value.PinAlong.outermostFold_m576F hpc hna' hn'
        exact ⟨e :: Q, k, R, T, n, hd, τs, vs, ηs, ζ, φ, c', by rw [hP]; rfl, (hsp Q).mpr hQ,
          Read.cons_iff.mpr ⟨c, hcv, hrK⟩, hk, hpR⟩

/-- **The chain of folds below a binding's prefix** (round m577B): below the value `f` read at the
    pin prefix `Pre` of a binding, a pin path `S` crossing no activated node is a loan-spine chain
    through reservations (`Env.ExitChainLR_m527B`): each folded ADT crossed is UNANCHORED
    (`Read.adt_anchor_none`) and HEADED (its well-formedness: `cons = false ↔ αs? ≠ none`). By
    induction on the length of `S`. -/
theorem Env.ffChainLR_m576F {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) {x : String} {root : Value}
    (hmem : (BC.Binder.named x, root) ∈ Ω.bindings) :
    ∀ (m : Nat) (S Pre : PathElems) (f : Value), S.length ≤ m → root.PinAlong (Pre ++ S) →
      Read root Pre f → f.NoActOn_m576F S → Env.ExitChainLR_m527B f S := by
  intro m
  induction m with
  | zero =>
      intro S Pre f hlen _ _ _
      obtain rfl := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hlen)
      exact .leaf trivial
  | succ m ih =>
      intro S Pre f hlen hpa hrf hna
      by_cases hs : f.LoanSpineAlong false S
      · exact .leaf hs
      obtain ⟨Q, k, R, T, n, hd, τs, vs, ηs, ζ, φ, c, rfl, hQ, hrK, hk, -⟩ :=
        Value.PinAlong.outermostFold_m576F (Value.PinAlong.append_left hpa hrf) hna hs
      have hrK' : Read root (Pre ++ Q) (.adt T n false hd τs vs ηs ζ φ) := hrf.append hrK
      have hpaQ : root.PinAlong (Pre ++ Q) :=
        Value.PinAlong.prefix_of_append (Pre ++ Q) (S := .field k :: R) (by simpa using hpa)
      obtain rfl := Read.adt_anchor_none hhw (p := (.named x, root)) hmem hrK' hpaQ.bot_not_mem
      have hwfK := Value.WellFormed.read_at_spine hrK' (hwf.bindingsWf _ hmem)
        (Value.PinAlong.foldedSpine _ hpaQ)
      obtain ⟨-, -, hcons, -⟩ := hwfK
      cases hd with
      | none => exact absurd (hcons.mpr rfl) (by simp)
      | some p =>
          obtain ⟨αs, θ⟩ := p
          have hrc : Read (Value.adt T n false (some (αs, θ)) τs vs ηs none φ) [.field k] c :=
            Read.cons_iff.mpr ⟨c, hk, .base rfl rfl⟩
          refine .step hQ hrK hk (ih R (Pre ++ Q ++ [.field k]) c ?_ ?_ ?_ ?_)
          · simp only [List.length_append, List.length_cons] at hlen
            omega
          · simpa using hpa
          · exact hrK'.append hrc
          · exact Value.NoActOn_m576F.append (Q := Q ++ [.field k]) (by simpa using hna)
              (hrK.append hrc)

/-- **(i) F-FF ⇒ the loan-spine chain shape through reservations** (round m577B; the lemma
    "F-FF ⇒ LR shape" of `reports/bc3-wI-m576.md` cp. 1): at a binding, an INVISIBLE pin path
    crossing no activated node has the shape `Env.ExitChainShapeLR_m527B`: its outermost fold is read
    along a loan spine (hence visible), headed (well-formedness), with a declaration and the field's
    bound, and the rest of the path is a chain of unanchored headed folds separated by loan spines
    (`Env.ffChainLR_m576F`). So in case F-FF of the pass residue the premise `hnCHRP` fires. -/
theorem Env.ffChainShapeLR_m576F {Γ : BC.LftCtx} {Ω : Env} (hwf : Env.WellFormedAndLive D Δ Γ Ω)
    (hhw : Env.HiddenWf Γ Ω) {π : Path} {x : String} {root : Value}
    (hget : Ω.bindings[π.pos]? = some (.named x, root)) (hpa : root.PinAlong π.projs)
    (hna : root.NoActOn_m576F π.projs) (hnv : ¬ Ω.VisiblePath π) :
    Env.ExitChainShapeLR_m527B D root π := by
  have hmem : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hns : ¬ root.LoanSpineAlong false π.projs := fun hl =>
    hnv ⟨x, root, hget, Value.LoanSpineAlong.visible_m471B _ hl (hwf.bindingsWf _ hmem).variantsGuarded_m638⟩
  obtain ⟨Q, k, R, T, n, hd, τs, vs, ηs, ζ, φ, c, hP, hQ, hrK, hk, -⟩ :=
    Value.PinAlong.outermostFold_m576F hpa hna hns
  have hpaQ : root.PinAlong Q := Value.PinAlong.prefix_of_append Q (hP ▸ hpa)
  have hwfK := Value.WellFormed.read_at_spine hrK (hwf.bindingsWf _ hmem)
    (Value.PinAlong.foldedSpine _ hpaQ)
  obtain ⟨T_d, hT, hcons, -, -, -, -, -, hlen, -⟩ := hwfK
  cases hd with
  | none => exact absurd (hcons.mpr rfl) (by simp)
  | some p =>
      obtain ⟨αs, θ⟩ := p
      simp only [Bool.false_eq_true, if_false, Option.map_some, Option.getD_some] at hlen
      have hkv : k < vs.length := (List.getElem?_eq_some_iff.mp hk).1
      have hrc : Read (Value.adt T n false (some (αs, θ)) τs vs ηs ζ φ) [.field k] c :=
        Read.cons_iff.mpr ⟨c, hk, .base rfl rfl⟩
      refine ⟨Q, R, k, T, n, αs, θ, τs, vs, ηs, ζ, φ, c, T_d, hlen ▸ hkv, hP, hrK,
        Value.LoanSpineAlong.visible_m471B _ hQ (hwf.bindingsWf _ hmem).variantsGuarded_m638, hk, hT, ?_⟩
      exact Env.ffChainLR_m576F hwf hhw hmem R.length R (Q ++ [.field k]) c le_rfl
        (by simpa [hP] using hpa) (hrK.append hrc)
        (Value.NoActOn_m576F.append (Q := Q ++ [.field k]) (by simpa [hP] using hna)
          (hrK.append hrc))

/-! ## (ii) RELAX-DEAD: P-RELAX of the nested fold, then NORM -/

/-- **One current-frame P-RELAX of a nested fold along a loan spine** (round m577B;
    `fold_pass_relaxLR_m527B` of `FoldPassRun.lean`, restated below it without the index-goodness
    clause, and with the context of the new state): the fold `K` at the loan spine `R` of the field
    `k₀` of the unanchored fold `K₀` read at `P` is re-headed `(αs, τs) ↦ (αs', τs')`; the subject
    (any view) is read, pinned and pinnable at the new state; `K'` is read at `P ++ field k₀ :: R`
    with the same index; the hidden context is unchanged. -/
theorem Env.relaxOne_m576F {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b) {P R Q : PathElems} {k₀ k : Nat}
    {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty}
    {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool}
    (hP : π_b.projs = P ++ .field k₀ :: (R ++ .field k :: Q))
    (hK₀ : Read root P (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hk₀ : k₀ < vs₀.length) (hR : vs₀[k₀].LoanSpineAlong false R)
    (hK : Read vs₀[k₀] R (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    {T_d : BC.TypeDecl} {f₀' : Value} (hT : D.HasTypeDecl T T_d)
    (hdata : Env.RelaxHeaderData D Δ (Env.hctx Γ₀ Ω)
      (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) vs₀[k₀] R)
      T T_d n αs αs' τs τs' ηs)
    (hτval : ∀ v ∈ τs', v.ValidLifetimes (Env.hctx Γ₀ Ω))
    (hαval : ∀ a ∈ αs', BC.LftValid (Env.hctx Γ₀ Ω) a)
    (hwP : Write vs₀[k₀] R (.adt T n false (some (αs', θ)) τs' vs ηs none φ) f₀')
    (hre : ∀ T_d₀', D.HasTypeDecl T₀ T_d₀' →
      ∀ (hk' : k₀ < (T_d₀'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P)
          f₀'.toBC (T_d₀'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀]) :
    ∃ out, Env.RelaxStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      Read out π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ out.PinAlong π_b.projs ∧
      (Ω.update π_b.pos out).PinnablePath α₀ π_b ∧
      Read out (P ++ .field k₀ :: R) (.adt T n false (some (αs', θ)) τs' vs ηs none φ) ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (P ++ .field k₀ :: R) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) vs₀[k₀] R ∧
      Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ Γ₀ Ω := hcons ▸ hinv.core.wellFormedAndLive
  have hD : D.WellFormed := hwf.declsWf
  have hmemΩ : (BC.Binder.named x, root) ∈ Ω.bindings := List.mem_of_getElem? hget
  have hwfR := hwf.bindingsWf _ hmemΩ
  have hP' : π_b.projs = (P ++ .field k₀ :: R) ++ (.field k :: Q) := by simp [hP]
  have hrK : Read root (P ++ .field k₀ :: R) (.adt T n false (some (αs, θ)) τs vs ηs none φ) :=
    hK₀.append (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl hK)
  have hpa' := hpa
  rw [hP'] at hpa'
  have hspK := Value.PinAlong.foldedSpine _ (Value.PinAlong.prefix_of_append _ hpa')
  have hspK₀ : root.FoldedSpineAlong P := by
    have hpa₀ := hpa
    rw [hP] at hpa₀
    exact Value.PinAlong.foldedSpine P (Value.PinAlong.prefix_of_append P hpa₀)
  have hwfK₀ := Value.WellFormed.read_at_spine hK₀ hwfR hspK₀
  have hwfK := Value.WellFormed.read_at_spine hrK hwfR hspK
  set Γh := Env.hctx Γ₀ Ω with hΓh
  have hkill : Γh.killOpt none = Γh := BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  obtain ⟨out, hwK⟩ := read_write_exists hK₀
    (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀)
  have hwAll : Write root (P ++ .field k₀ :: R)
      (.adt T n false (some (αs', θ)) τs' vs ηs none φ) out :=
    Write.append hK₀ (.fieldAdt rfl (List.getElem?_eq_getElem hk₀) rfl rfl hwP) hwK
  have hrelax : Env.RelaxStepAtDepthF D Δ Γ₀ π_b.pos Ω (Ω.update π_b.pos out) := by
    refine ⟨x, root, out, P, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, none, φ₀, k₀, hk₀, R, T, n, αs, αs',
      θ, τs, τs', vs, ηs, φ, T_d, f₀', hget, hspK₀, hK₀, hwK, hwfK₀,
      hR, hK, hwP, hT, hdata, hαval, hτval,
      fun h => absurd h (Nat.not_le.mpr hcur), ?_, ?_, rfl⟩
    · rw [Value.alphaAt_append hK₀] at hwfK
      simpa only [Value.alphaAt, List.getElem?_eq_getElem hk₀] using hwfK
    · intro T_d' hT' hk'
      rw [hkill]
      exact hre T_d' hT' hk'
  obtain ⟨-, -, -, hhid₁, hanc₁⟩ := (hrelax.toLeaf hD).simInvariant_cur hinv hcur
  obtain ⟨hΘ, hchain⟩ := Env.FoldPassCarry.hctx_chain_eq (Γ₀ := Γ₀) hhid₁ (fun q => by rw [hanc₁])
  have hget₁ : (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) := by
    rw [Env.bindings_update Ω π_b.pos out hget]
    simp [(List.getElem?_eq_some_iff.mp hget).1]
  have hch : ∀ e, (Value.adt T n false (some (αs', θ)) τs' vs ηs none φ).childAt e =
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).childAt e := fun e => by
    cases e with
    | _ => rfl
  have hrr₁ : Read out π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    rw [hP'] at hrr ⊢
    exact Write.read_below_foldPass hrK hwAll hch (by simp) hrr
  have hpin₁ : (Ω.update π_b.pos out).PinnablePath α₀ π_b := by
    obtain ⟨x', root', hget', hpa₀⟩ := hpin
    rw [hget] at hget'
    cases hget'
    refine ⟨x, out, hget₁, ?_⟩
    have hpa₀' : root.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π_b.projs := hpa₀
    rw [hP'] at hpa₀' ⊢
    have h := Write.pinnableAlong_header_foldPass hrK hwAll hch id hpa₀'
    intro P₁ e P₂ y hs hy hb
    refine h P₁ e P₂ y hs hy ?_
    simpa only [hchain] using hb
  have hpa₁ : out.PinAlong π_b.projs := by
    obtain ⟨_, _, hg, hpp⟩ := hpin₁
    rw [hget₁] at hg
    cases hg
    exact Value.PinnableAlong.pinAlong hrr₁ hpp hpa.var_not_mem
  have hrK₀₁ : Read out P (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ (vs₀.set k₀ f₀') ηs₀ none φ₀) :=
    hwK.readback
  have hidx : Value.alphaAt Γh ∅ out (P ++ .field k₀ :: R) =
      Value.alphaAt Γh (Value.alphaAt Γh ∅ root P) vs₀[k₀] R := by
    rw [Value.alphaAt_append hrK₀₁]
    simp only [Value.alphaAt, List.getElem?_set_self hk₀]
    rw [Value.alphaAt_write_self hwP]
    have hnp' : ¬ (P ++ .field k₀ :: R) <+: P := fun h => by
      have := h.length_le
      simp only [List.length_append, List.length_cons] at this
      omega
    rw [Value.alphaAt_write hwAll hnp']
  exact ⟨out, hrelax, hget₁, hrr₁, hpa₁, hpin₁, hwAll.readback, hidx, hΘ⟩

/-- **(ii) RELAX-DEAD** (round m577B; F1's move of `reports/bc3-wI-m576.md` cp. 2): at the
    current-frame subject `M` (view `a`) read at the loan spine `S` of the field `k` of a nested
    unanchored fold `K` (at the loan spine `R` of the field `k₀` of the unanchored fold `K₀` read at
    `P`, a pin path), a header `(αs', τs')` for `K` with
    * P-RELAX's header data at `K`'s LLBCα index (`Env.RelaxHeaderData`; its first disjunct is
      index-free), the new arguments valid,
    * the parent's re-check of `K₀`'s field with `K` re-headed (`hre`: in (LS1), the node judgement
      above `K` at the new header and its rebuild — `fold_pass_ls1_m576F`), and
    * the NORMED subject re-checking `K`'s NEW field type at `K`'s index (`hnorm`: the new header is
      the one in which the subject's image region is `∅`; HF-LS1: `H<&'g mut u32> ↦ H<&∅ mut u32>`)
    gives a run of ONE current-frame P-RELAX after which the subject is read, pinned, pinnable,
    invisible and has a guarded NORM-ready decomposition at `K'`'s field: the fields of
    `Env.PassReRun_m484A.done` (the wiring round composes `.relax … (.done …)`). -/
theorem fold_pass_relaxDead_m576F {Γ₀ : BC.LftCtx} {Ω : Env}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) {π_b : Path} {x : String} {root : Value} {ℓ : LoanId}
    {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hcur : π_b.pos < Ω.curFrame.bindings.length)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hpin : Ω.PinnablePath α₀ π_b) {P R S : PathElems} {k₀ k : Nat}
    {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)} {θ₀ : BC.Ty} {τs₀ : List BC.Ty}
    {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool} {T : String} {n : Nat}
    {αs αs' : List (Option Lifetime)} {θ : BC.Ty} {τs τs' : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {f : Value}
    (hP : π_b.projs = P ++ .field k₀ :: (R ++ .field k :: S))
    (hK₀ : Read root P (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀))
    (hk₀ : k₀ < vs₀.length) (hR : vs₀[k₀].LoanSpineAlong false R)
    (hK : Read vs₀[k₀] R (.adt T n false (some (αs, θ)) τs vs ηs none φ))
    (hf : vs[k]? = some f) (hS : f.LoanSpineAlong false S)
    {T_d : BC.TypeDecl} (hT : D.HasTypeDecl T T_d)
    (hdata : Env.RelaxHeaderData D Δ (Env.hctx Γ₀ Ω)
      (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) vs₀[k₀] R)
      T T_d n αs αs' τs τs' ηs)
    (hτval : ∀ v ∈ τs', v.ValidLifetimes (Env.hctx Γ₀ Ω))
    (hαval : ∀ a ∈ αs', BC.LftValid (Env.hctx Γ₀ Ω) a)
    (hre : ∀ f₀', Write vs₀[k₀] R (.adt T n false (some (αs', θ)) τs' vs ηs none φ) f₀' →
      ∀ T_d₀', D.HasTypeDecl T₀ T_d₀' →
      ∀ (hk' : k₀ < (T_d₀'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P)
          f₀'.toBC (T_d₀'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀])
    (hnorm : ∀ f', Write f S (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) f' →
      ∀ (hk' : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω)
          (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root P) vs₀[k₀] R)
          f'.toBC (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k]) :
    ∃ (Ω₁ : Env) (root₁ : Value), Relation.ReflTransGen (Env.PassRelaxOne_m484A D Δ Γ₀) Ω Ω₁ ∧
      π_b.pos < Ω₁.curFrame.bindings.length ∧
      Ω₁.bindings[π_b.pos]? = some (.named x, root₁) ∧
      Read root₁ π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ root₁.PinAlong π_b.projs ∧
      Ω₁.PinnablePath α₀ π_b ∧ ¬ Ω₁.VisiblePath π_b ∧
      root₁.NormReadyGuarded_m171C D Δ Γ₀ Ω₁ π_b.pos
        (fun a => Ω₁.curFrame.bindings.length ≤ π_b.pos → a ∈ Γ₀.frozen ∨ a ∈ Ω₁.hidden)
        π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
  obtain ⟨f₀', hwP⟩ := read_write_exists hK (.adt T n false (some (αs', θ)) τs' vs ηs none φ)
  obtain ⟨out, hrelax, hget₁, hrr₁, hpa₁, hpin₁, hrK₁, hidx, hΘ⟩ :=
    Env.relaxOne_m576F hinv hcur hget hrr hpa hpin hP hK₀ hk₀ hR hK hT hdata hτval hαval hwP
      (hre f₀' hwP)
  have hcur₁ : π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length := by
    rw [Env.curFrame_bindings_length_update]
    exact hcur
  have hl₁ : (Ω.update π_b.pos out).lookup π_b.pos = some out := by simp [Env.lookup, hget₁]
  have hP' : π_b.projs = (P ++ .field k₀ :: R) ++ .field k :: S := by simp [hP]
  have hnv₁ : ¬ (Ω.update π_b.pos out).VisiblePath π_b := by
    have h := Call.Env.not_visiblePath_field (E := Ω.update π_b.pos out) (p := π_b.pos)
      (Q := P ++ .field k₀ :: R) (.base hl₁ hrK₁) k S
    obtain ⟨pos, projs⟩ := π_b
    simp only at hP'
    subst hP'
    exact h
  /- `M` at `S` in `K`'s field `k`, normed -/
  have hrM : Read f S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    have hr := hrr₁
    rw [hP'] at hr
    obtain ⟨m, hm, hmr⟩ := hr.split
    cases Read.det hm hrK₁
    obtain ⟨c', hc', hcr⟩ := Read.cons_iff.mp hmr
    simp only [Value.childAt] at hc'
    rw [hf] at hc'
    cases hc'
    exact hcr
  obtain ⟨f', hW⟩ := read_write_exists hrM (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
  refine ⟨Ω.update π_b.pos out, out, .single ⟨π_b.pos, hcur, hrelax⟩, hcur₁, hget₁, hrr₁, hpa₁,
    hpin₁, hnv₁, Value.NormReadyGuarded_m171C.of_cur hcur₁
      ⟨P ++ .field k₀ :: R, k, S, T, n, αs', θ, τs', vs, ηs, none, φ, f, f', false, hP', hrK₁, hf,
        hS, (fun h => by cases h),
        fun _ _ _ _ _ _ _ _ _ hle => absurd hle (Nat.not_le_of_lt hcur₁), hW,
        fun T_d' hT' hk' => ?_⟩⟩
  cases hT.unique hT'
  have hkill : (Env.hctx Γ₀ Ω).killOpt none = Env.hctx Γ₀ Ω :=
    BC.LftCtx.kill_eq_of_dead (.emptyDead rfl)
  rw [hΘ, hkill, hidx]
  exact hnorm f' hW hk'

/-! ## (iii) The (LS1) producer -/

/-- Proof-only (round m577B): **one (LS1) level of the pass's chain walk through reservations,
    with its rebuild** — at the unanchored fold `K₀` read at the pin path `Q₀` (field `k₀` holding
    `f₀`, field type `τ₀`), the loan spine `R` of `f₀` reaches the NESTED unanchored headed fold
    `K` (field `k` holding `f`, the rest `S₁` of the subject's path a chain below it), and a node
    `N` at the prefix `R₁` of `R` (`R = R₁ ++ R₂`) is judged by Subtype-Bot / Dead-Right (`t`, index
    `Α'`) with no mutable borrow on its continuation; the node judgement's REBUILD (any `N'` below
    `t` at `Α'` written at `R₁` re-checks `K₀`'s field) is recorded — it is in scope at the walk's
    (LS1) exit (`fold_pass_chainAtLR_m527B`'s `hnodeOut`, `hrb`), and `Env.ChainLeftLRS1_m574B`
    drops it. -/
def Env.LS1RAt_m576F (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env) (root : Value)
    (π : Path) (Q₀ R S₁ : PathElems) (k₀ : Nat) (T₀ : String) (n₀ : Nat)
    (αs₀ : List (Option Lifetime)) (θ₀ : BC.Ty) (τs₀ : List BC.Ty) (vs₀ : List Value)
    (ηs₀ : List Lifetime) (φ₀ : Bool) (f₀ : Value) (T_d₀ : BC.TypeDecl) (τ₀ : BC.Ty) (k : Nat)
    (T : String) (n : Nat) (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty)
    (vs : List Value) (ηs : List Lifetime) (φ : Bool) (f : Value) (R₁ R₂ : PathElems) (N : Value)
    (t : BC.Ty) (Α' : BC.LftSet) : Prop :=
  π.projs = Q₀ ++ .field k₀ :: (R ++ .field k :: S₁) ∧
  Read root Q₀ (.adt T₀ n₀ false (some (αs₀, θ₀)) τs₀ vs₀ ηs₀ none φ₀) ∧ root.PinAlong Q₀ ∧
  vs₀[k₀]? = some f₀ ∧ D.HasTypeDecl T₀ T_d₀ ∧
  (T_d₀.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀]? = some τ₀ ∧
  f₀.LoanSpineAlong false R ∧ Read f₀ R (.adt T n false (some (αs, θ)) τs vs ηs none φ) ∧
  vs[k]? = some f ∧ Env.ExitChainLR_m527B f S₁ ∧
  R = R₁ ++ R₂ ∧ Read f₀ R₁ N ∧ BC.SubtypeTF.ArlPreJ D Δ.toBC (Env.hctx Γ Ω) Α' N.toBC t ∧
  ((∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p) ∧
  (¬ ∃ (Rm R₃ : PathElems) (Pm : BC.PathElems) (ℓc : LoanId) (αc₀ : Lifetime)
    (αc : Option Lifetime) (τc_0 τc : BC.Ty) (wc : Value),
    R₂ ++ .field k :: S₁ = Rm ++ R₃ ∧ N.SLPathFP Rm Pm ∧
    Read N Rm (.mutBorrow ℓc αc₀ αc τc_0 τc wc)) ∧
  ∀ N' f'', Write f₀ R₁ N' f'' → BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N'.toBC t →
    BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀) f''.toBC τ₀

/-- Proof-only (round m577B): **the (LS1) leftover with its rebuild** (some level, as
    `Env.LS1RAt_m576F`). The pass walk's (LS1) exit produces it (wiring round). -/
def Env.ChainLeftLRS1R_m576F (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
    (root : Value) (π : Path) : Prop :=
  ∃ (Q₀ R S₁ : PathElems) (k₀ : Nat) (T₀ : String) (n₀ : Nat) (αs₀ : List (Option Lifetime))
    (θ₀ : BC.Ty) (τs₀ : List BC.Ty) (vs₀ : List Value) (ηs₀ : List Lifetime) (φ₀ : Bool)
    (f₀ : Value) (T_d₀ : BC.TypeDecl) (τ₀ : BC.Ty) (k : Nat) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ : BC.Ty) (τs : List BC.Ty) (vs : List Value)
    (ηs : List Lifetime) (φ : Bool) (f : Value) (R₁ R₂ : PathElems) (N : Value) (t : BC.Ty)
    (Α' : BC.LftSet),
    Env.LS1RAt_m576F D Δ Γ Ω root π Q₀ R S₁ k₀ T₀ n₀ αs₀ θ₀ τs₀ vs₀ ηs₀ φ₀ f₀ T_d₀ τ₀ k T n αs θ
      τs vs ηs φ f R₁ R₂ N t Α'

/-- The rebuild-carrying (LS1) is an (LS1) (`Env.ChainLeftLRS1_m574B`, the residue premise
    `hnCHRP`'s leftover). -/
theorem Env.ChainLeftLRS1R_m576F.toLS1 {Γ : BC.LftCtx} {Ω : Env} {root : Value} {π : Path}
    (h : Env.ChainLeftLRS1R_m576F D Δ Γ Ω root π) : Env.ChainLeftLRS1_m574B D Δ Γ Ω root π := by
  obtain ⟨Q₀, R, S₁, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, f₀, T_d₀, τ₀, k, T, n, αs, θ, τs,
    vs, ηs, φ, f, R₁, R₂, N, t, Α', hP, hK₀, hpa₀, hf₀, hT₀, hτ₀, hR, -, -, -, hRe, hrN, hj, hsh,
    hno, -⟩ := h
  obtain ⟨hk₀, rfl⟩ := List.getElem?_eq_some_iff.mp hf₀
  obtain ⟨hk₀', -⟩ := List.getElem?_eq_some_iff.mp hτ₀
  exact ⟨Q₀, R, .field k :: S₁, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, T_d₀, hk₀, hk₀', hP, hK₀,
    hpa₀, hT₀, hR, List.cons_ne_nil _ _, R₁, R₂, N, t, Α', hRe, hrN, hj, hsh, hno⟩

/-- Proof-only (round m577B): **an admissible RELAX-DEAD header** `(αs', τs')` for the nested fold
    `K` (`T`, declaration `T_d`, at the LLBCα index `ΑK`) below the judged node `N` (`K` at `R₂`
    below `N`; judgement `t` at `Α'`), the subject at `S₁` in `K`'s field `k` (holding `f`), `nM`
    the normed subject: P-RELAX's header data, the new arguments valid, the node judgement at the
    re-headed `N'` (for `N = K`, `R₂ = []`: Subtype-Bot at the new header —
    `Env.relaxDeadBotK_m576F` reduces it to the new header's BC forgettability), and the normed
    subject re-checking `K`'s new field type at `ΑK`. -/
def Env.RelaxDeadAdm_m576F (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (ΑK : BC.LftSet)
    (T : String) (T_d : BC.TypeDecl) (n : Nat) (αs αs' : List (Option Lifetime)) (θ : BC.Ty)
    (τs τs' : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (N : Value)
    (R₂ : PathElems) (Α' : BC.LftSet) (t : BC.Ty) (k : Nat) (f : Value) (S₁ : PathElems)
    (nM : Value) : Prop :=
  Env.RelaxHeaderData D Δ Γh ΑK T T_d n αs αs' τs τs' ηs ∧
  (∀ v ∈ τs', v.ValidLifetimes Γh) ∧ (∀ a ∈ αs', BC.LftValid Γh a) ∧
  (∀ N', Write N R₂ (.adt T n false (some (αs', θ)) τs' vs ηs none φ) N' →
    BC.SubtypeTF D Δ.toBC Γh Α' N'.toBC t) ∧
  ∀ f', Write f S₁ nM f' → ∀ (hk' : k < (T_d.fieldTypesExists n αs' τs' (ηs.map some)).length),
    BC.Subtype D Δ.toBC Γh ΑK f'.toBC (T_d.fieldTypesExists n αs' τs' (ηs.map some))[k]

/-- Proof-only (round m577B): **the (LS1) leftover RELAX-DEAD does not take** (F1-INV and the deeper
    chains): an (LS1) level with its rebuild where the subject is NOT at a loan spine of the nested
    fold's field (a further fold below it: the walk would continue below the re-headed fold), or no
    header of the nested fold is admissible (`Env.RelaxDeadAdm_m576F`: e.g. the subject's image region
    at an invariant / contravariant header position, the re-headed node not forgettable for the
    parent, or the normed subject not re-checking). -/
def Env.RelaxDeadLeft_m576F (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω : Env)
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
          αs' θ τs τs' vs ηs φ N R₂ Α' t k f S₁ nM)

/-- **The node judgement at the judged nested fold itself, at the new header** (round m577B; the
    BC core `relaxDead_parent` of HF-LS1, `Tests/M576IHFLSScratch.lean`): a fold `K` judged by
    `t` (Bot / Dead-Right) at `Α'` is judged by Subtype-Bot (a fold has no Dead-Right judgement:
    `Compat` keeps the shape), so at a header `(αs', τs')` with P-RELAX's data the re-headed fold is
    judged by `t` again as soon as its new header is BC-forgettable at `Α'` (outside a box): `Compat`
    with `⊥`'s type goes through the header's (`Compat-Adt`, the arguments by the data). -/
theorem Env.relaxDeadBotK_m576F {Γh : BC.LftCtx} {Α ΑK : BC.LftSet} {T : String}
    {T_d : BC.TypeDecl} {n : Nat} {αs αs' : List (Option Lifetime)} {θ : BC.Ty}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {φ : Bool} {t : BC.Ty}
    (hj : BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).toBC t)
    (hdata : Env.RelaxHeaderData D Δ Γh ΑK T T_d n αs αs' τs τs' ηs)
    (ht : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p)
    (hfg : BC.Forgettable D Δ.toBC Γh Α false (.adt T (αs'.map BC.LftVar.ofOpt) τs')) :
    ∀ N', Write (Value.adt T n false (some (αs, θ)) τs vs ηs none φ) []
        (.adt T n false (some (αs', θ)) τs' vs ηs none φ) N' →
      BC.SubtypeTF D Δ.toBC Γh Α N'.toBC t := by
  intro N' hW
  cases Write.det hW (.base rfl rfl)
  have hKto := Value.toBC_adt_folded_m460A T n αs θ τs vs ηs none φ
  have hK'to := Value.toBC_adt_folded_m460A T n αs' θ τs' vs ηs none φ
  rw [hKto] at hj
  rw [hK'to]
  have hcK : BC.Compat D (.adt T (αs.map BC.LftVar.ofOpt) τs) (.adt T (αs'.map BC.LftVar.ofOpt) τs') := by
    rcases hdata with ⟨hlen, hlenτ, -, -, hcτ, -⟩ | ⟨hlen, hlenτ, hcτ, -⟩
    · exact .adt rfl rfl hlen hlenτ hcτ
    · exact .adt rfl rfl hlen hlenτ hcτ
  rcases hj with ⟨A, rfl, hb⟩ | ⟨ρ, τ', rfl, -, -, -⟩ | ⟨hdr, -, hcomp⟩
  · cases hb with
    | bot h0 h1 _ hcA hwA =>
        simp only [BC.Ty.bot.injEq] at h1
        subst h1
        subst h0
        exact .bot rfl rfl hfg (.trans hcA hcK) hwA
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

/-- **The instantiated field type of a field declared as a type variable** (round m577B): the
    field `k` of constructor `n` declared `var a`, `a` the `j`-th type parameter, is instantiated
    by the `j`-th type argument. -/
theorem BC.TypeDecl.fieldTypesExists_var_m576F {T_d : BC.TypeDecl} {n k j : Nat} {a : String}
    {αs γs : List (Option Lifetime)} {τs : List BC.Ty}
    (hty : (T_d.ctor n).types[k]? = some (.var a))
    (hfind : (T_d.typeVars.map BC.TyVarBinder.name).findIdx? (fun b => decide (b = a)) = some j)
    (hj : j < τs.length) :
    (T_d.fieldTypesExists n αs τs γs)[k]? = some τs[j] := by
  simp only [BC.TypeDecl.fieldTypesExists, List.getElem?_map, hty, Option.map_some,
    BC.Ty.subst, BC.TypeDecl.substParamsExists, BC.Subst.ofParams, hfind,
    List.getElem?_eq_getElem hj, Option.getD_some]

/-- **RELAX-DEAD's header in the TYPE-VARIABLE class** (round m577B; HF-LS1's class): the judged
    node is the nested fold `K` itself (`R₂ = []`, judged by `t`), the subject `M` (view `a`) IS
    `K`'s field `k` (`S₁ = []`), declared `var a'` for the COVARIANT `j`-th type parameter, whose
    argument is a mutable-borrow type `&β mut (P | C)` with `β` NOT dead, `M` typed against it by the
    trans-free congruence at an index whose filter below the view is empty (the region variant of
    HID-BELOW-VIEW: `β` a hidden lifetime). Then `τs.set j (&∅ mut (P | C))` (the argument with the
    image region `∅`; Lft-Dead-Le) is an admissible header as soon as the re-headed fold is
    BC-forgettable at `Α'` outside a box (`hfg`: the leftover "`&∅ mut (P|C)` not forgettable for the
    parent", m576I cp. 2). -/
theorem Env.relaxDeadAdmTV_m576F {Γh : BC.LftCtx} {ΑK Α' : BC.LftSet} {T : String}
    {T_d : BC.TypeDecl} {n : Nat} {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {φ : Bool} {t : BC.Ty} {k j : Nat} {a' : String}
    {ℓ : LoanId} {α₀ a : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value} {β : Option Lifetime}
    {P C : BC.Ty}
    (hj' : BC.SubtypeTF.ArlPreJ D Δ.toBC Γh Α'
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ).toBC t)
    (ht : (∃ A, t = .bot A) ∨ ∃ β τ'_p τ'_c, t = .mutBorrow β τ'_p τ'_c ∨ t = .shrBorrow β τ'_p)
    (hty : (T_d.ctor n).types[k]? = some (.var a'))
    (hfind : (T_d.typeVars.map BC.TyVarBinder.name).findIdx? (fun b => decide (b = a')) = some j)
    (hvar : T_d.tyVarVariance j = .covariant) (hj : j < τs.length)
    (hτj : τs[j] = .mutBorrow β P C)
    (hτwf : ∀ v ∈ τs, v.WellFormed D Δ.toBC) (hτv : ∀ v ∈ τs, v.ValidLifetimes Γh)
    (hαv : ∀ x ∈ αs, BC.LftValid Γh x)
    (hM : BC.SubtypeTF D Δ.toBC Γh ΑK (.mutBorrow (some a : Option Lifetime) τ_p w.toBC)
      (.mutBorrow β P C))
    (hβ : ¬ BC.LftDead Γh β) (hF : BC.LftSet.filterLe Γh (some a) ΑK = ∅)
    (hfg : BC.Forgettable D Δ.toBC Γh Α' false
      (.adt T (αs.map BC.LftVar.ofOpt) (τs.set j (.mutBorrow (none : Option Lifetime) P C)))) :
    Env.RelaxDeadAdm_m576F D Δ Γh ΑK T T_d n αs αs θ τs
      (τs.set j (.mutBorrow (none : Option Lifetime) P C)) vs ηs φ
      (Value.adt T n false (some (αs, θ)) τs vs ηs none φ) [] Α' t k
      (.mutBorrow ℓ α₀ (some a) τ_p_0 τ_p w) [] (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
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
  refine ⟨hdata, fun v hv => ?_, hαv, Env.relaxDeadBotK_m576F hj' hdata ht hfg, ?_⟩
  · rcases List.mem_or_eq_of_mem_set hv with hv | rfl
    · exact hτv v hv
    · exact hτ'v
  · intro f' hW hk'
    cases Write.det hW (.base rfl rfl)
    have hft := BC.TypeDecl.fieldTypesExists_var_m576F (αs := αs) (γs := ηs.map some) hty hfind
      (hlenτ ▸ hj)
    rw [List.getElem_set_self] at hft
    obtain ⟨_, hft'⟩ := List.getElem_of_getElem? hft
    rw [hft']
    have hto : (Value.mutBorrow ℓ α₀ none τ_p_0 τ_p w).toBC =
        .mutBorrow (none : Option Lifetime) τ_p w.toBC := by rw [Value.toBC]
    rw [hto]
    cases hM with
    | refl he =>
        simp only [BC.Ty.mutBorrow.injEq] at he
        obtain ⟨-, rfl, rfl⟩ := he
        exact .refl
    | mutBorrow h0 h1 _ hp hc hwf =>
        simp only [BC.Ty.mutBorrow.injEq] at h0 h1
        obtain ⟨hα, rfl, rfl⟩ := h0
        obtain ⟨-, rfl, rfl⟩ := h1
        rename_i α'
        have hα'' := congrArg BC.LftVar.toFree? hα
        simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hα''
        subst hα''
        refine (BC.SubtypeTF.mutBorrow rfl rfl .refl hp ?_ hwf).toSubtype
        rw [show BC.LftSet.filterLe Γh none ΑK = ∅ from rfl, ← hF]
        exact hc
    | mutBorrowDeadRight h1 hd =>
        simp only [BC.Ty.mutBorrow.injEq] at h1
        obtain ⟨hβ', rfl, rfl⟩ := h1
        have hβ'' := congrArg BC.LftVar.toFree? hβ'
        simp only [BC.LftVar.monadLift_eq_ofOpt, BC.LftVar.toFree?_ofOpt] at hβ''
        subst hβ''
        exact absurd hd hβ
    | _ => simp only [reduceCtorEq] at *

/-- **The parent's re-check at an (LS1) level, from the node judgement at the re-headed node**
    (round m577B): re-heading the nested fold `K` (at `R₂` below the judged node `N`) to
    `(αs', τs')`, if the re-headed node `N'` is judged by `t` at `Α'` again, the rebuild re-checks
    `K₀`'s field (`Write.append` / `Write.det` along `R = R₁ ++ R₂`) — P-RELAX's premise `hre`. -/
theorem Env.LS1RAt_m576F.parentRecheck {Γ : BC.LftCtx} {Ω : Env} {root : Value} {π : Path}
    {Q₀ R S₁ : PathElems} {k₀ : Nat} {T₀ : String} {n₀ : Nat} {αs₀ : List (Option Lifetime)}
    {θ₀ : BC.Ty} {τs₀ : List BC.Ty} {vs₀ : List Value} {ηs₀ : List Lifetime} {φ₀ : Bool}
    {f₀ : Value} {T_d₀ : BC.TypeDecl} {τ₀ : BC.Ty} {k : Nat} {T : String} {n : Nat}
    {αs : List (Option Lifetime)} {θ : BC.Ty} {τs : List BC.Ty} {vs : List Value}
    {ηs : List Lifetime} {φ : Bool} {f : Value} {R₁ R₂ : PathElems} {N : Value} {t : BC.Ty}
    {Α' : BC.LftSet} {αs' : List (Option Lifetime)} {τs' : List BC.Ty}
    (hat : Env.LS1RAt_m576F D Δ Γ Ω root π Q₀ R S₁ k₀ T₀ n₀ αs₀ θ₀ τs₀ vs₀ ηs₀ φ₀ f₀ T_d₀ τ₀ k T n
      αs θ τs vs ηs φ f R₁ R₂ N t Α')
    (hNJ : ∀ N', Write N R₂ (.adt T n false (some (αs', θ)) τs' vs ηs none φ) N' →
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ Ω) Α' N'.toBC t) :
    ∀ f₀', Write f₀ R (.adt T n false (some (αs', θ)) τs' vs ηs none φ) f₀' →
      ∀ T_d₀', D.HasTypeDecl T₀ T_d₀' →
      ∀ (hk' : k₀ < (T_d₀'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some)).length),
        BC.Subtype D Δ.toBC (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q₀)
          f₀'.toBC (T_d₀'.fieldTypesExists n₀ αs₀ τs₀ (ηs₀.map some))[k₀] := by
  obtain ⟨-, -, -, -, hT₀, hτ₀, -, hK, -, -, hRe, hrN, -, -, -, hrb⟩ := hat
  intro f₀' hwP T_d₀' hT₀' hk'
  cases hT₀.unique hT₀'
  obtain ⟨_, rfl⟩ := List.getElem?_eq_some_iff.mp hτ₀
  have hrK : Read f₀ (R₁ ++ R₂) (.adt T n false (some (αs, θ)) τs vs ηs none φ) := hRe ▸ hK
  obtain ⟨m, hm, hmK⟩ := hrK.split
  cases Read.det hm hrN
  obtain ⟨N', hWN⟩ := read_write_exists hmK (.adt T n false (some (αs', θ)) τs' vs ηs none φ)
  obtain ⟨f'', hWf⟩ := read_write_exists hrN N'
  have hW' := Write.append hrN hWN hWf
  rw [← hRe] at hW'
  cases Write.det hW' hwP
  exact (hrb N' _ hWf (hNJ N' hWN)).toSubtype

/-- **RELAX-DEAD's P-RELAX alone at an (LS1) level** (round m577B; for the deeper chains of
    `Env.RelaxDeadLeft_m576F`'s first disjunct, where the subject lies below a further fold: the
    wiring round continues the pass's chain walk below the re-headed `K'`): a header with P-RELAX's
    data, valid, with the node judgement at the re-headed node, is one current-frame P-RELAX; the
    subject is read, pinned and pinnable after it, `K'` is read at `Q₀ ++ field k₀ :: R` with the
    same index, the hidden context unchanged. -/
theorem fold_pass_ls1Relax_m576F {Γ₀ : BC.LftCtx} {Ω : Env}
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
      BC.SubtypeTF D Δ.toBC (Env.hctx Γ₀ Ω) Α' N'.toBC t) :
    ∃ out, Env.PassRelaxOne_m484A D Δ Γ₀ Ω (Ω.update π_b.pos out) ∧
      π_b.pos < (Ω.update π_b.pos out).curFrame.bindings.length ∧
      (Ω.update π_b.pos out).bindings[π_b.pos]? = some (.named x, out) ∧
      Read out π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ out.PinAlong π_b.projs ∧
      (Ω.update π_b.pos out).PinnablePath α₀ π_b ∧
      Read out (Q₀ ++ .field k₀ :: R) (.adt T n false (some (αs', θ)) τs' vs ηs none φ) ∧
      Value.alphaAt (Env.hctx Γ₀ Ω) ∅ out (Q₀ ++ .field k₀ :: R) =
        Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f₀ R ∧
      Env.hctx Γ₀ (Ω.update π_b.pos out) = Env.hctx Γ₀ Ω := by
  have hre := Env.LS1RAt_m576F.parentRecheck hat hNJ
  obtain ⟨hP, hK₀, -, hf₀, -, -, hR, hK, -⟩ := hat
  obtain ⟨hk₀, rfl⟩ := List.getElem?_eq_some_iff.mp hf₀
  obtain ⟨f₀', hwP⟩ := read_write_exists hK (.adt T n false (some (αs', θ)) τs' vs ηs none φ)
  obtain ⟨out, hrelax, hget₁, hrr₁, hpa₁, hpin₁, hrK₁, hidx, hΘ⟩ :=
    Env.relaxOne_m576F hinv hcur hget hrr hpa hpin hP hK₀ hk₀ hR hK hT hdata hτval hαval hwP
      (hre f₀' hwP)
  refine ⟨out, ⟨π_b.pos, hcur, hrelax⟩, ?_, hget₁, hrr₁, hpa₁, hpin₁, hrK₁, hidx, hΘ⟩
  rw [Env.curFrame_bindings_length_update]
  exact hcur

/-- **(iii) The (LS1) producer** (round m577B; `fold_pass_ls1_m576F` of `reports/bc3-wI-m576.md`
    cp. 4): at an (LS1) level with its rebuild (`Env.ChainLeftLRS1R_m576F`) of the current-frame
    subject, where the subject lies at a loan spine of the nested fold's field and the nested fold
    has an admissible RELAX-DEAD header (`Env.RelaxDeadAdm_m576F`), RELAX-DEAD applies
    (`fold_pass_relaxDead_m576F`; the parent's re-check is the node judgement at the re-headed node
    through the rebuild); otherwise the leftover `Env.RelaxDeadLeft_m576F` holds. -/
theorem fold_pass_ls1_m576F {Γ₀ : BC.LftCtx} {Ω : Env}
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
      Env.RelaxDeadLeft_m576F D Δ Γ₀ Ω root π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := by
  obtain ⟨Q₀, R, S₁, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, f₀, T_d₀, τ₀, k, T, n, αs, θ, τs,
    vs, ηs, φ, f, R₁, R₂, N, t, Α', hat⟩ := h
  have hat' := hat
  obtain ⟨hP, hK₀, -, hf₀, -, -, hR, hK, hf, -⟩ := hat'
  by_cases hS : f.LoanSpineAlong false S₁
  swap
  · exact .inr ⟨Q₀, R, S₁, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, f₀, T_d₀, τ₀, k, T, n, αs, θ,
      τs, vs, ηs, φ, f, R₁, R₂, N, t, Α', hat, .inl hS⟩
  by_cases hadm : ∃ (T_d : BC.TypeDecl) (αs' : List (Option Lifetime)) (τs' : List BC.Ty),
      D.HasTypeDecl T T_d ∧ Env.RelaxDeadAdm_m576F D Δ (Env.hctx Γ₀ Ω)
        (Value.alphaAt (Env.hctx Γ₀ Ω) (Value.alphaAt (Env.hctx Γ₀ Ω) ∅ root Q₀) f₀ R) T T_d n αs
        αs' θ τs τs' vs ηs φ N R₂ Α' t k f S₁ (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)
  swap
  · exact .inr ⟨Q₀, R, S₁, k₀, T₀, n₀, αs₀, θ₀, τs₀, vs₀, ηs₀, φ₀, f₀, T_d₀, τ₀, k, T, n, αs, θ,
      τs, vs, ηs, φ, f, R₁, R₂, N, t, Α', hat,
      .inr fun T_d αs' τs' hT hA => hadm ⟨T_d, αs', τs', hT, hA⟩⟩
  obtain ⟨T_d, αs', τs', hT, hdata, hτval, hαval, hNJ, hnorm⟩ := hadm
  have hre := Env.LS1RAt_m576F.parentRecheck hat hNJ
  obtain ⟨hk₀, rfl⟩ := List.getElem?_eq_some_iff.mp hf₀
  exact .inl (fold_pass_relaxDead_m576F hinv hcur hget hrr hpa hpin hP hK₀ hk₀ hR hK hf hS hT hdata
    hτval hαval hre hnorm)

end BorrowCheck.LLBCA

end
