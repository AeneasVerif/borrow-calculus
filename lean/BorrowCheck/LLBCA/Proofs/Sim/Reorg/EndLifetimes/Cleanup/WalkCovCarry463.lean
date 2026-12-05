module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.WalkCov456
public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.Cleanup.PostWalkFF605

/-!
# The walk's cover across every post-phase walk step (round m463B)

`reports/bc3-wB-m463.md`, item 1 (m456A's open item 1). The cover `Env.WalkCov_m437A` (every
subject of the narrowed class `Value.ArlFml_m456A` — a mutable borrow `M` below
`ARL(…, FML(γ, v))`, structural in `v` — is forgettable or has a dead-good node at a visible
prefix of its path) is kept by every step of the post-phase walk:

* W, DRG, ARL-LIFT and RAISE-DR rewrite ONE opaque anchor `K` (a fold, or an activated reserved
  borrow) into `K'` with the same BC view. A subject strictly inside `K'` corresponds to a subject
  of `K` with the SAME mutable borrow (`Value.SubjBack_m463B`): the chains are loan spines
  (`Value.LoanSpineAlong false`), which never cross an activated reserved loan, so a subject's
  ARL never sits on a chain strictly above its leaf and the subject is never crossed; below a
  leaf it is blocked (`⊥`, VML, `RL(false)`, a dead borrow) or shifted by an ARL / shared-loan
  wrap whose ARL is never the subject's (`Value.HoldsLiveResW.not_arlFml_m456A`). A subject
  outside `K'` sees at most a rewrite of `K` below it, which keeps its BC view
  (`Write.toBC_congr`). `Env.WalkCov_m437A.anchor_m463B` is the one root-level lemma; the
  per-kind correspondences are `Value.RaiseWrap.subjBack_m463B`,
  `Value.RaiseDR_m385I.subjBack_m463B`, and the one-level DRG / ARL-LIFT cases.
* AWc writes a leaf on a loan spine of an activated reserved BORROW's content at an invisible
  position (`Env.WalkCov_m437A.awc_m463B`, m456A's argument with the dead-good node kept).

Proof-only.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### The correspondence of subjects inside a rewritten node -/

/-- Proof-only (round m463B): **every subject-shaped mutable borrow of `nt` is one of `old`**:
    a mutable borrow read at a pin path `T` of `nt`, pinnable for `H`, below an activated
    reserved loan with a fake mutable loan whose content reaches it structurally
    (`Value.ArlFml_m456A`), is the same mutable borrow at such a path `T₀` of `old`. -/
def Value.SubjBack_m463B (old nt : Value) : Prop :=
  ∀ (T : PathElems) (H : Lifetime → Prop) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
    (τ_p_0 τ_p : BC.Ty) (w : Value),
    Read nt T (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) → nt.PinAlong T → nt.PinnableAlong H T →
    nt.ArlFml_m456A T →
    ∃ T₀, Read old T₀ (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ old.PinAlong T₀ ∧
      old.PinnableAlong H T₀ ∧ old.ArlFml_m456A T₀

/-- The class below a node: an ARL at or below the node read at `P`, or an ARL strictly above
    it with `P` continuing through its content. -/
theorem Value.ArlFml_m456A.split_m463B {v c : Value} {P U : PathElems}
    (h : v.ArlFml_m456A (P ++ U)) (hr : Read v P c) :
    c.ArlFml_m456A U ∨ ∃ (Q' T : PathElems) (a : Option Lifetime) (τ_p τ_c : BC.Ty)
      (β : Option Lifetime) (τ_f : BC.Ty) (y : Value), P = Q' ++ .loan :: T ∧
      Read v Q' (.activatedResLoan a τ_p τ_c β τ_f y) := by
  obtain ⟨Q, S, a, τ_p, τ_c, β, τ_f, γ, x, hP, hQ, hsp, hst⟩ := h
  rcases List.append_eq_append_iff.mp hP with ⟨a', hQa, hU⟩ | ⟨c', hPc, hc'⟩
  · subst hQa
    obtain ⟨m, hm, hma⟩ := Read.split hQ
    obtain rfl := Read.det hm hr
    exact .inl ⟨a', S, a, τ_p, τ_c, β, τ_f, γ, x, hU, hma, hsp, hst⟩
  · cases c' with
    | nil =>
        simp only [List.append_nil] at hPc
        subst hPc
        obtain rfl := Read.det hQ hr
        simp only [List.nil_append] at hc'
        exact .inl ⟨[], S, a, τ_p, τ_c, β, τ_f, γ, x, by rw [← hc']; rfl, .base rfl rfl, hsp, hst⟩
    | cons e c'' =>
        simp only [List.cons_append, List.cons.injEq] at hc'
        obtain ⟨rfl, -⟩ := hc'
        exact .inr ⟨Q, c'', a, τ_p, τ_c, β, τ_f, _, hPc, hQ⟩

/-- The class of a node read at `P` lifts to the class of the path through `P`. -/
theorem Value.ArlFml_m456A.lift_m463B {v c : Value} {P U : PathElems} (hr : Read v P c)
    (h : c.ArlFml_m456A U) : v.ArlFml_m456A (P ++ U) := by
  obtain ⟨Q, S, a, τ_p, τ_c, β, τ_f, γ, x, hU, hQ, hsp, hst⟩ := h
  exact ⟨P ++ Q, S, a, τ_p, τ_c, β, τ_f, γ, x, by rw [hU, List.append_assoc], Read.append hr hQ,
    hsp, hst⟩

/-- A folded spine is a pin path. -/
theorem Value.FoldedSpineAlong.pinAlong_m463B : ∀ (P : PathElems) {v : Value},
    v.FoldedSpineAlong P → v.PinAlong P
  | [], _, _ => trivial
  | e :: P, v, h => by
      cases v with
      | box w =>
          cases e with
          | deref => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m463B P h⟩
          | _ => exact h.elim
      | mutBorrow _ _ _ _ _ w =>
          cases e with
          | deref => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m463B P h⟩
          | _ => exact h.elim
      | tuple vs =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hcP⟩ := h
              exact ⟨c, hc, Value.FoldedSpineAlong.pinAlong_m463B P hcP⟩
          | _ => exact h.elim
      | adt T n cons hd τs vs ηs ζ φ =>
          cases e with
          | field i =>
              obtain ⟨c, hc, hcP⟩ := h
              exact ⟨c, hc, Value.FoldedSpineAlong.pinAlong_m463B P hcP⟩
          | _ => exact h.elim
      | fakeMutLoan _ w =>
          cases e with
          | loan => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m463B P h⟩
          | _ => exact h.elim
      | shrLoan _ _ _ w =>
          cases e with
          | loan => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m463B P h⟩
          | _ => exact h.elim
      | resLoan res _ _ _ _ w =>
          cases res with
          | true =>
              cases e with
              | loan => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m463B P h⟩
              | _ => exact h.elim
          | false => simp [Value.FoldedSpineAlong] at h
      | activatedResLoan _ _ _ _ _ w =>
          cases e with
          | loan => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m463B P h⟩
          | _ => exact h.elim
      | activatedResBorrow _ _ _ _ w =>
          cases e with
          | loan => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m463B P h⟩
          | _ => exact h.elim
      | ifThenElse _ _ w _ _ =>
          cases e with
          | ifThenElse => exact ⟨w, rfl, Value.FoldedSpineAlong.pinAlong_m463B P h⟩
          | _ => exact h.elim
      | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
        | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow
        | cyclicResLoan | bot | fnPtr => simp [Value.FoldedSpineAlong] at h

/-- A loan-spine step without activation enters a visible child. -/
theorem Value.LoanSpineAlong.visChild_m463B {x : Value} {e : PathElem} {S : PathElems}
    (h : x.LoanSpineAlong false (e :: S)) : ∃ c, x.visibleChildAt e = some c := by
  cases x with
  | box w =>
      cases e with
      | deref => exact ⟨w, rfl⟩
      | _ => exact h.elim
  | mutBorrow _ _ _ _ _ w =>
      cases e with
      | deref => exact ⟨w, rfl⟩
      | _ => exact h.elim
  | tuple vs =>
      cases e with
      | field i =>
          obtain ⟨c, hc, -⟩ := h
          exact ⟨c, hc⟩
      | _ => exact h.elim
  | adt T n cons hd τs vs ηs ζ φ =>
      cases cons with
      | true =>
          cases e with
          | field i =>
              obtain ⟨c, hc, -⟩ := h
              exact ⟨c, hc⟩
          | _ => exact h.elim
      | false =>
          cases e with
          | var | deref | loan | cycle | bot | ifThenElse | field _ => exact h.elim
  | fakeMutLoan _ w =>
      cases e with
      | loan => exact ⟨w, rfl⟩
      | _ => exact h.elim
  | shrLoan _ _ _ w =>
      cases e with
      | loan => exact ⟨w, rfl⟩
      | _ => exact h.elim
  | resLoan res _ _ _ _ w =>
      cases res with
      | true =>
          cases e with
          | loan => exact ⟨w, rfl⟩
          | _ => exact h.elim
      | false => simp [Value.LoanSpineAlong] at h
  | activatedResLoan =>
      cases e with
      | loan => exact absurd h.1 Bool.false_ne_true
      | _ => exact h.elim
  | activatedResBorrow =>
      cases e with
      | loan => exact absurd h.1 Bool.false_ne_true
      | _ => exact h.elim
  | ifThenElse _ _ w _ _ =>
      cases e with
      | ifThenElse => exact ⟨w, rfl⟩
      | _ => exact h.elim
  | lit | var | mutLoan | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow | pinnedMutBorrow
    | virtualMutLoan | shrBorrow | deadShrBorrow | resBorrow | cyclicResBorrow | cyclicResLoan
    | bot | fnPtr => simp [Value.LoanSpineAlong] at h

/-- A pinnable prefix of the target of a write at `P` is a pinnable prefix of the source (the
    nodes strictly above `P` keep their heads, `Write.head_cons`). -/
theorem Write.pinnable_self_back_m463B {c c' old nt : Value} {P : PathElems} {H : Lifetime → Prop}
    (hw : Write c P nt c') (hr : Read c P old) (h : c'.PinnableAlong H P) :
    c.PinnableAlong H P := by
  intro P₁ e P₂ y hP hy hb
  have hQ₁ : ∀ U, P₁ ≠ P ++ U := fun U hU => by
    have := congrArg List.length hP
    rw [hU] at this
    simp at this
  obtain ⟨y', hy', hrel⟩ := Write.read_fwd_nonext hw hr hQ₁ hy
  refine h P₁ e P₂ y' hP hy' ?_
  rcases hrel with rfl | ⟨T, hPT, hwT, -⟩
  · exact hb
  · cases T with
    | nil => exact (hQ₁ [] (by simp [hPT])).elim
    | cons e₁ T => exact ((Write.head_cons hwT).1 _).mpr hb

/-- A pinnable path of the target of a write not extending the write position is one of the
    source. -/
theorem Write.pinnable_nonext_back_m463B {c c' old nt : Value} {P U : PathElems}
    {H : Lifetime → Prop} (hw : Write c P nt c') (hr : Read c P old) (hU : ∀ T, U ≠ P ++ T)
    (h : c'.PinnableAlong H U) : c.PinnableAlong H U := by
  intro P₁ e P₂ y hP₁ hy hb
  have hQ₁ : ∀ T, P₁ ≠ P ++ T := fun T hT => hU (T ++ e :: P₂) (by rw [hP₁, hT]; simp)
  obtain ⟨y', hy', hrel⟩ := Write.read_fwd_nonext hw hr hQ₁ hy
  refine h P₁ e P₂ y' hP₁ hy' ?_
  rcases hrel with rfl | ⟨T, hPT, hwT, -⟩
  · exact hb
  · cases T with
    | nil => exact (hQ₁ [] (by simp [hPT])).elim
    | cons e₁ T => exact ((Write.head_cons hwT).1 _).mpr hb

/-- The prefix of a pinnable path is pinnable. -/
theorem Value.PinnableAlong.prefix_m463B {H : Lifetime → Prop} {v : Value} {P U : PathElems}
    (h : v.PinnableAlong H (P ++ U)) : v.PinnableAlong H P :=
  fun P₁ e P₂ y hP hy => h P₁ e (P₂ ++ U) y (by rw [hP]; simp) hy

/-- **A write on a loan spine carries the subject correspondence of the written node to the
    rewritten value** (round m463B): a subject of `c'` at or below the written position `P` is
    one of the new node (its ARL is not strictly above `P`: a loan spine crosses no activated
    reserved loan), corresponded by `hnt`; a subject elsewhere is the source's, with the same
    mutable borrow (it is not crossed: its ARL would be on the loan spine). -/
theorem Value.subjBack_write_m463B {c c' old nt : Value} {P : PathElems}
    (hw : Write c P nt c') (hr : Read c P old) (hsp : c.LoanSpineAlong false P)
    (hnt : Value.SubjBack_m463B old nt) : Value.SubjBack_m463B c c' := by
  intro U H ℓ α₀ α τ_p_0 τ_p w hrd hpa hpin hcls
  by_cases hext : ∃ T, U = P ++ T
  · obtain ⟨T, rfl⟩ := hext
    have hrb : Read c' P nt := hw.readback
    obtain ⟨m, hm, hmT⟩ := Read.split hrd
    obtain rfl := Read.det hm hrb
    rcases hcls.split_m463B hrb with hc | ⟨Q', T', a, τ_p₁, τ_c₁, β, τ_f, y, hPQ, hrA⟩
    · obtain ⟨T₀, h1, h2, h3, h4⟩ :=
        hnt T H ℓ α₀ α τ_p_0 τ_p w hmT (hpa.append_left hrb) (hpin.drop hrb) hc
      have hpaP : c.PinAlong P :=
        Value.FoldedSpineAlong.pinAlong_m463B P (Value.LoanSpineAlong.foldedSpine P hsp)
      exact ⟨P ++ T₀, Read.append hr h1, h2.append_read hpaP hr,
        Value.PinnableAlong.append
          (Write.pinnable_self_back_m463B hw hr (hpin.prefix_m463B)) hr h3,
        h4.lift_m463B hr⟩
    · exfalso
      have hQW : ∀ U, Q' ≠ P ++ U := fun U hU => by
        have := congrArg List.length hPQ
        rw [hU] at this
        simp at this
      obtain ⟨r, hr', hrel⟩ := Write.read_back_nonext hw hr hQW hrA
      have hrA₀ : ∃ a' τ_p' τ_c' β' τ_f' y', Read c Q' (.activatedResLoan a' τ_p' τ_c' β' τ_f' y') := by
        rcases hrel with he | ⟨T₁, hWT, hwT, -⟩
        · exact ⟨a, τ_p₁, τ_c₁, β, τ_f, y, he ▸ hr'⟩
        · cases T₁ with
          | nil => exact (hQW [] (by simp [hWT])).elim
          | cons e₁ Z =>
              obtain ⟨c₀, rfl, -, -⟩ := Write.cons_inv_arl_m154D hwT
              exact ⟨_, _, _, _, _, _, hr'⟩
      obtain ⟨a', τ_p', τ_c', β', τ_f', y', hA⟩ := hrA₀
      rw [hPQ] at hsp
      exact Value.LoanSpineAlong.not_arl_m456A hsp hA
  · have hU : ∀ T, U ≠ P ++ T := fun T hT => hext ⟨T, hT⟩
    have hcls₀ := Value.arlFml_back_nonext_m456A hw hr hU hpa hcls
    obtain ⟨m, hm, hrel⟩ := Write.read_back_nonext hw hr hU hrd
    refine ⟨U, ?_, hw.pinAlong_back hpa hU, Write.pinnable_nonext_back_m463B hw hr hU hpin,
      hcls₀⟩
    rcases hrel with rfl | ⟨T, hPT, -, -⟩
    · exact hm
    · exfalso
      obtain ⟨Q₀, S, a, τ_p₁, τ_c₁, β, τ_f, γ, x, hUQ, hQ₀, -, -⟩ := hcls₀
      rw [hPT, hUQ, List.append_assoc] at hsp
      exact Value.LoanSpineAlong.not_arl_m456A hsp hQ₀

/-- **A blocking node is a subject of nothing.** -/
theorem Value.subjBack_block_m463B {old nt : Value} (hb : ∀ H, nt.PinBlocks H)
    (hm : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w) :
    Value.SubjBack_m463B old nt := by
  intro T H ℓ α₀ α τ_p_0 τ_p w hrd _ hpin _
  cases T with
  | nil => exact absurd (Read.det hrd (.base rfl rfl)).symm (hm _ _ _ _ _ _)
  | cons e T => exact (hpin [] e T nt rfl (.base rfl rfl) (hb H)).elim

/-- **An ARL wrap of a holder of a live reservation** (the `arl` leaf): its subjects are the
    wrapped node's (the new ARL is never a subject's, `Value.HoldsLiveResW.not_arlFml_m456A`). -/
theorem Value.subjBack_arl_m463B {N : Value} (hN : N.HoldsLiveResW) {α' β' : Option Lifetime}
    {τ_p' τ_c' X : BC.Ty} : Value.SubjBack_m463B N (.activatedResLoan α' τ_p' τ_c' β' X N) := by
  intro T H ℓ α₀ α τ_p_0 τ_p w hrd hpa hpin hcls
  cases T with
  | nil => cases Read.det hrd (.base rfl rfl)
  | cons e T =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hrd
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          obtain ⟨Q, S, a, τ_p₁, τ_c₁, β, τ_f, γ, x, hP, hQ, hsp, hst⟩ := hcls
          cases Q with
          | nil =>
              cases Read.det hQ (.base rfl rfl)
              simp only [List.nil_append, List.cons.injEq, true_and] at hP
              subst hP
              obtain ⟨c₁, hc₁, hcr₁⟩ := Read.cons_iff.mp hcr
              simp only [Value.childAt, Option.some.injEq] at hc₁
              subst hc₁
              exact (hN.not_arlFml_m456A rfl hsp hst hcr₁).elim
          | cons q Q =>
              simp only [List.cons_append, List.cons.injEq] at hP
              obtain ⟨rfl, hP⟩ := hP
              obtain ⟨c₁, hc₁, hQ₁⟩ := Read.cons_iff.mp hQ
              simp only [Value.childAt, Option.some.injEq] at hc₁
              subst hc₁
              obtain ⟨d, hd, hpd⟩ := Value.pinAlong_cons.mp hpa
              simp only [Value.pinChildAt, Option.some.injEq] at hd
              subst hd
              exact ⟨T, hcr, hpd, hpin.cons_inv rfl, ⟨Q, S, a, τ_p₁, τ_c₁, β, τ_f, γ, x, hP, hQ₁,
                hsp, hst⟩⟩
      | var | deref | cycle | bot | ifThenElse | field _ => simp [Value.childAt] at hc

/-- **A node with one pin child and no ARL head carries the correspondence of its child.** -/
theorem Value.subjBack_wrap1_m463B {old nt d : Value} {e : PathElem}
    (hpc : ∀ e' c, nt.pinChildAt e' = some c → e' = e ∧ c = d)
    (hch : ∀ e' c, nt.childAt e' = some c → e' = e ∧ c = d)
    (hm : ∀ ℓ α₀ α τ_p_0 τ_p w, nt ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w)
    (ha : ∀ a τ_p τ_c β τ_f y, nt ≠ .activatedResLoan a τ_p τ_c β τ_f y)
    (hd : Value.SubjBack_m463B old d) : Value.SubjBack_m463B old nt := by
  intro T H ℓ α₀ α τ_p_0 τ_p w hrd hpa hpin hcls
  cases T with
  | nil => exact absurd (Read.det hrd (.base rfl rfl)).symm (hm _ _ _ _ _ _)
  | cons e' T =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hrd
      obtain ⟨rfl, rfl⟩ := hch e' c hc
      have hrc : Read nt [e'] c := Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
      obtain ⟨d', hd', hpd⟩ := Value.pinAlong_cons.mp hpa
      obtain ⟨-, rfl⟩ := hpc e' d' hd'
      rcases (show nt.ArlFml_m456A ([e'] ++ T) from hcls).split_m463B hrc with hc' |
        ⟨Q', T', a, τ_p₁, τ_c₁, β, τ_f, y, hPQ, hrA⟩
      · exact hd T H ℓ α₀ α τ_p_0 τ_p w hcr hpd (hpin.cons_inv hc) hc'
      · cases Q' with
        | nil => exact (ha _ _ _ _ _ _ (Read.det (.base rfl rfl) hrA)).elim
        | cons q Q' => simp at hPQ

/-- **A shared-loan wrap carries the correspondence of the wrapped node.** -/
theorem Value.subjBack_shrWrap_m463B {old nt : Value} (h : Value.SubjBack_m463B old nt) :
    ∀ L : List (LoanId × Option Lifetime), Value.SubjBack_m463B old (Value.shrWrap_m117C L nt)
  | [] => h
  | (ℓ, γ) :: L =>
      Value.subjBack_wrap1_m463B (e := .loan)
        (fun e' c hc => by
          cases e' with
          | loan =>
              simp only [Value.shrWrap_m117C, Value.pinChildAt, Option.some.injEq] at hc
              exact ⟨rfl, hc.symm⟩
          | var | deref | cycle | bot | ifThenElse | field _ =>
              simp [Value.shrWrap_m117C, Value.pinChildAt] at hc)
        (fun e' c hc => by
          cases e' with
          | loan =>
              simp only [Value.shrWrap_m117C, Value.childAt, Option.some.injEq] at hc
              exact ⟨rfl, hc.symm⟩
          | var | deref | cycle | bot | ifThenElse | field _ =>
              simp [Value.shrWrap_m117C, Value.childAt] at hc)
        (fun _ _ _ _ _ _ he => by simp [Value.shrWrap_m117C] at he)
        (fun _ _ _ _ _ _ he => by simp [Value.shrWrap_m117C] at he)
        (Value.subjBack_shrWrap_m463B h L)

/-- **The correspondence lifts through a field of an ADT value** whose other fields, hidden list
    and kind are kept (the header's type arguments may change). -/
theorem Value.subjBack_adtField_m463B {T : String} {n : Nat} {cons : Bool} {hd : Option AdtHeader}
    {τs τs' : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {k : Nat} (hk : k < vs.length) {f' : Value}
    (hf : Value.SubjBack_m463B vs[k] f') :
    Value.SubjBack_m463B (.adt T n cons hd τs vs ηs ζ φ) (.adt T n cons hd τs' (vs.set k f') ηs ζ φ) := by
  intro U H ℓ α₀ α τ_p_0 τ_p w hrd hpa hpin hcls
  cases U with
  | nil => cases Read.det hrd (.base rfl rfl)
  | cons e U =>
      obtain ⟨c, hc, hcr⟩ := Read.cons_iff.mp hrd
      cases e with
      | field j =>
          simp only [Value.childAt] at hc
          have hrc : Read (.adt T n cons hd τs' (vs.set k f') ηs ζ φ) [.field j] c :=
            Read.cons_iff.mpr ⟨c, hc, .base rfl rfl⟩
          obtain ⟨d', hd', hpd⟩ := Value.pinAlong_cons.mp hpa
          simp only [Value.pinChildAt] at hd'
          rw [hc] at hd'
          cases hd'
          have hnb : ¬ (Value.adt T n cons hd τs vs ηs ζ φ).PinBlocks H := by
            have h0 := hpin [] (.field j) U _ rfl (.base rfl rfl)
            simpa [Value.PinBlocks, Value.ownHidden, Value.foldInfo] using h0
          have hcls' : c.ArlFml_m456A U := by
            rcases (show (Value.adt T n cons hd τs' (vs.set k f') ηs ζ φ).ArlFml_m456A
                ([.field j] ++ U) from hcls).split_m463B hrc with h' |
              ⟨Q', T', a, τ_p₁, τ_c₁, β, τ_f, y, hPQ, hrA⟩
            · exact h'
            · cases Q' with
              | nil => cases Read.det hrA (.base rfl rfl)
              | cons q Q' => simp at hPQ
          have hpinc : c.PinnableAlong H U := hpin.cons_inv (by simpa [Value.childAt] using hc)
          by_cases hjk : j = k
          · subst hjk
            rw [List.getElem?_set_self hk, Option.some.injEq] at hc
            subst hc
            obtain ⟨T₀, h1, h2, h3, h4⟩ := hf U H ℓ α₀ α τ_p_0 τ_p w hcr hpd hpinc hcls'
            have hrk : Read (.adt T n cons hd τs vs ηs ζ φ) [.field j] vs[j] :=
              Read.cons_iff.mpr ⟨vs[j], by simp [Value.childAt, hk], .base rfl rfl⟩
            refine ⟨.field j :: T₀, Read.cons_iff.mpr ⟨vs[j], by simp [Value.childAt, hk], h1⟩,
              ⟨vs[j], by simp [Value.pinChildAt, hk], h2⟩, ?_, h4.lift_m463B hrk⟩
            exact Value.PinnableAlong.append (Q := [.field j])
              (fun P₁ e P₂ y hP hy => by
                cases P₁ with
                | nil =>
                    cases Read.det hy (.base rfl rfl)
                    exact hnb
                | cons q P₁ => simp at hP) hrk h3
          · rw [List.getElem?_set_ne (Ne.symm hjk)] at hc
            have hrk : Read (.adt T n cons hd τs vs ηs ζ φ) [.field j] c :=
              Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hc, .base rfl rfl⟩
            refine ⟨.field j :: U, Read.cons_iff.mpr ⟨c, by simpa [Value.childAt] using hc, hcr⟩,
              ⟨c, by simpa [Value.pinChildAt] using hc, hpd⟩, ?_, hcls'.lift_m463B hrk⟩
            exact Value.PinnableAlong.append (Q := [.field j])
              (fun P₁ e P₂ y hP hy => by
                cases P₁ with
                | nil =>
                    cases Read.det hy (.base rfl rfl)
                    exact hnb
                | cons q P₁ => simp at hP) hrk hpinc
      | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc

/-- **The correspondence lifts through the content of an activated reserved borrow** (its
    stored current may change). -/
theorem Value.subjBack_arb_m463B {a β : Option Lifetime} {τ_p τ_p' τ_f τ_f' : BC.Ty}
    {c c' : Value} (hf : Value.SubjBack_m463B c c') :
    Value.SubjBack_m463B (.activatedResBorrow a τ_p β τ_f c)
      (.activatedResBorrow a τ_p' β τ_f' c') := by
  intro U H ℓ α₀ α τ_p_0 τ_p₀ w hrd hpa hpin hcls
  cases U with
  | nil => cases Read.det hrd (.base rfl rfl)
  | cons e U =>
      obtain ⟨d, hd, hcr⟩ := Read.cons_iff.mp hrd
      cases e with
      | loan =>
          simp only [Value.childAt, Option.some.injEq] at hd
          subst hd
          have hrc : Read (.activatedResBorrow a τ_p' β τ_f' c') [.loan] c' := Read.arbLoan_m428B
          obtain ⟨d', hd', hpd⟩ := Value.pinAlong_cons.mp hpa
          simp only [Value.pinChildAt, Option.some.injEq] at hd'
          subst hd'
          have hcls' : c'.ArlFml_m456A U := by
            rcases (show (Value.activatedResBorrow a τ_p' β τ_f' c').ArlFml_m456A
                ([.loan] ++ U) from hcls).split_m463B hrc with h' |
              ⟨Q', T', a₁, τ_p₁, τ_c₁, β₁, τ_f₁, y, hPQ, hrA⟩
            · exact h'
            · cases Q' with
              | nil => cases Read.det hrA (.base rfl rfl)
              | cons q Q' => simp at hPQ
          obtain ⟨T₀, h1, h2, h3, h4⟩ :=
            hf U H ℓ α₀ α τ_p_0 τ_p₀ w hcr hpd (hpin.cons_inv rfl) hcls'
          have hrk : Read (.activatedResBorrow a τ_p β τ_f c) [.loan] c := Read.arbLoan_m428B
          refine ⟨.loan :: T₀, Read.cons_iff.mpr ⟨c, rfl, h1⟩, ⟨c, rfl, h2⟩, ?_,
            h4.lift_m463B hrk⟩
          exact Value.PinnableAlong.append (Q := [.loan])
            (fun P₁ e P₂ y hP hy => by
              cases P₁ with
              | nil =>
                  cases Read.det hy (.base rfl rfl)
                  simp [Value.PinBlocks, Value.ownHidden, Value.foldInfo]
              | cons q P₁ => simp at hP) hrk h3
      | var | deref | cycle | bot | ifThenElse | field _ => simp [Value.childAt] at hd

/-! ### The per-kind correspondences -/

/-- **The subjects of a W chain's result are its source's** (round m463B): by induction on the
    chain; every leaf blocks pinning (`⊥`, VML, `RL(false)`) or is an ARL wrap of a holder of a
    live reservation, every level is a loan-spine write in one field. -/
theorem Value.RaiseWrap.subjBack_m463B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {K K' c : Value} {P : PathElems} {lf : Value.WrapLeaf}
    (h : Value.RaiseWrap D Δ Γ Α K K' P c lf) : Value.SubjBack_m463B K K' := by
  induction h with
  | leafBot hk _ _ _ _ hP hrc hwP =>
      exact Value.subjBack_adtField_m463B hk (Value.subjBack_write_m463B hwP hrc hP
        (Value.subjBack_block_m463B (fun _ => by simp [Value.PinBlocks])
          (fun _ _ _ _ _ _ he => by cases he)))
  | leafVml hk _ _ _ _ hP hrc hwP =>
      exact Value.subjBack_adtField_m463B hk (Value.subjBack_write_m463B hwP hrc hP
        (Value.subjBack_block_m463B (fun _ => by simp [Value.PinBlocks])
          (fun _ _ _ _ _ _ he => by cases he)))
  | leafRes hk _ _ _ _ hP hrc hwP =>
      exact Value.subjBack_adtField_m463B hk (Value.subjBack_write_m463B hwP hrc hP
        (Value.subjBack_block_m463B (fun _ => by simp [Value.PinBlocks])
          (fun _ _ _ _ _ _ he => by cases he)))
  | leafArl hk _ _ _ _ hP hrc hwP _ _ _ hN =>
      exact Value.subjBack_adtField_m463B hk (Value.subjBack_write_m463B hwP hrc hP
        (Value.subjBack_arl_m463B hN))
  | step hk _ _ _ _ hR hrK _ hwR _ _ _ ih =>
      exact Value.subjBack_adtField_m463B hk (Value.subjBack_write_m463B hwR hrK hR ih)

/-- **The subjects of a RAISE-DR chain's result are its source's** (round m463B): the leaf is a
    dead borrow (pin-blocking), every level a loan-spine write in a fold field or in an activated
    reserved borrow's content. -/
theorem Value.RaiseDR_m385I.subjBack_m463B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {K K' : Value} {P : PathElems} {C : Value}
    (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) : Value.SubjBack_m463B K K' := by
  induction h with
  | leafDR hk _ _ _ _ hP hrC hwP =>
      exact Value.subjBack_adtField_m463B hk (Value.subjBack_write_m463B hwP hrC hP
        (Value.subjBack_block_m463B (fun _ => by simp [Value.PinBlocks])
          (fun _ _ _ _ _ _ he => by cases he)))
  | step hk _ _ _ _ hR hrK _ hwR _ ih =>
      exact Value.subjBack_adtField_m463B hk (Value.subjBack_write_m463B hwR hrK hR ih)
  | arbLeaf _ _ _ hP hrC hwP =>
      exact Value.subjBack_arb_m463B (Value.subjBack_write_m463B hwP hrC hP
        (Value.subjBack_block_m463B (fun _ => by simp [Value.PinBlocks])
          (fun _ _ _ _ _ _ he => by cases he)))
  | arbStep _ _ _ hR hrK _ hwR _ ih =>
      exact Value.subjBack_arb_m463B (Value.subjBack_write_m463B hwR hrK hR ih)
  | arbLeafA _ _ _ _ hP hrC hleaf hwP =>
      exact Value.subjBack_arb_m463B (Value.subjBack_write_m463B hwP hrC hP
        (Value.subjBack_block_m463B hleaf.pinBlocks hleaf.ne_mb))

/-- A folded ADT value has no visible child. -/
theorem Value.visibleChildAt_fold_m463B {T : String} {n : Nat} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (e : PathElem) : (Value.adt T n false hd τs vs ηs ζ φ).visibleChildAt e = none := by
  cases e with
  | var | deref | loan | cycle | bot | ifThenElse | field _ => rfl

/-- An activated reserved borrow has no visible child. -/
theorem Value.visibleChildAt_arb_m463B {a β : Option Lifetime} {τ_p τ_f : BC.Ty} {c : Value}
    (e : PathElem) : (Value.activatedResBorrow a τ_p β τ_f c).visibleChildAt e = none := by
  cases e with
  | var | deref | loan | cycle | bot | ifThenElse | field _ => rfl

/-- **The anchor and result of a RAISE-DR chain are opaque, and the result is no activated
    reserved loan** (a fold, or an activated reserved borrow). -/
theorem Value.RaiseDR_m385I.shape_m463B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Α : BC.LftSet} {K K' : Value} {P : PathElems} {C : Value}
    (h : Value.RaiseDR_m385I D Δ Γ Α K K' P C) :
    (∀ e, K.visibleChildAt e = none) ∧ (∀ e, K'.visibleChildAt e = none) ∧
      ∀ a τ_p τ_c β τ_f y, K' ≠ .activatedResLoan a τ_p τ_c β τ_f y := by
  cases h with
  | leafDR | step =>
      exact ⟨Value.visibleChildAt_fold_m463B, Value.visibleChildAt_fold_m463B,
        fun _ _ _ _ _ _ he => by cases he⟩
  | arbLeaf | arbStep | arbLeafA =>
      exact ⟨Value.visibleChildAt_arb_m463B, Value.visibleChildAt_arb_m463B,
        fun _ _ _ _ _ _ he => by cases he⟩

/-! ### The root-level carry -/

/-- A node at a position not strictly extending the written position keeps its BC view when the
    written node keeps its own. -/
theorem Write.read_fwd_bc_m463B {root out K K' n : Value} {Q Q₀ : PathElems}
    (hw : Write root Q K' out) (hr : Read root Q K) (hbc : K'.toBC = K.toBC)
    (hQ₀ : ∀ e S, Q₀ ≠ Q ++ e :: S) (hn : Read root Q₀ n) :
    ∃ n', Read out Q₀ n' ∧ n'.toBC = n.toBC := by
  by_cases hq : Q₀ = Q
  · subst hq
    obtain rfl := Read.det hn hr
    exact ⟨K', hw.readback, hbc⟩
  · have hS : ∀ T, Q₀ ≠ Q ++ T := fun T hT => by
      cases T with
      | nil => exact hq (by simpa using hT)
      | cons e S => exact hQ₀ e S hT
    obtain ⟨n', hn', hrel⟩ := Write.read_fwd_nonext hw hr hS hn
    rcases hrel with rfl | ⟨T, -, hwT, hrT⟩
    · exact ⟨n', hn', rfl⟩
    · exact ⟨n', hn', Write.toBC_congr hwT hrT hbc⟩

/-- **The walk's cover across the rewrite of one opaque anchor keeping its BC view** (round
    m463B): `K ↦ K'` at the folded spine `Q` of binding `i`, both opaque, `K'` no activated
    reserved loan, with the subject correspondence `Value.SubjBack_m463B K K'`. A subject outside
    `K'` is the source's (possibly crossed above `K`: its content keeps its BC view,
    `Write.toBC_congr`); a subject inside is the corresponded one of `K`, whose visible dead-good
    node lies at or above `K` (opaque), where the BC views are kept. -/
theorem Env.WalkCov_m437A.anchor_m463B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω : Env} {i : Nat} {x₀ : String} {root out K K' : Value}
    {Q : PathElems} (h : Env.WalkCov_m437A D Δ Γ E Ω)
    (hget : Ω.bindings[i]? = some (.named x₀, root)) (hfs : root.FoldedSpineAlong Q)
    (hr : Read root Q K) (hw : Write root Q K' out) (hbc : K'.toBC = K.toBC)
    (hop : ∀ e, K.visibleChildAt e = none) (hop' : ∀ e, K'.visibleChildAt e = none)
    (ha' : ∀ a τ_p τ_c β τ_f y, K' ≠ .activatedResLoan a τ_p τ_c β τ_f y)
    (hsb : Value.SubjBack_m463B K K')
    (hhid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden)
    (hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors) :
    Env.WalkCov_m437A D Δ Γ E (Ω.update i out) := by
  have hK'mb : ∀ ℓ α₀ α τ_p_0 τ_p w, K' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    intro ℓ α₀ α τ_p_0 τ_p w he
    have h0 := hop' .deref
    rw [he] at h0
    cases h0
  have hKmb : ∀ ℓ α₀ α τ_p_0 τ_p w, K ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    intro ℓ α₀ α τ_p_0 τ_p w he
    have h0 := hop .deref
    rw [he] at h0
    cases h0
  intro π x root' ℓ α₀ α τ_p_0 τ_p w' hs
  obtain ⟨hcur, hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv, harl⟩ := hs
  have hP : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  have hch : Env.chain (Ω.update i out) α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm hhid hanc α₀
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := Env.hctx_congr hhid hanc
  rw [hK]
  rw [hP] at hα₀p hαp
  rw [hhid α₀] at hα₀
  rw [hhid α] at hα
  rw [hch] at hal
  have hcur' : ¬ Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at hcur ⊢
    rwa [Env.curFrame_bindings_length_update] at hcur
  rw [Env.bindings_update Ω i out hget] at hget'
  by_cases hπi : π.pos = i
  · rw [hπi, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hget'
    simp only [Option.some.injEq, Prod.mk.injEq, BC.Binder.named.injEq] at hget'
    obtain ⟨rfl, rfl⟩ := hget'
    have hget₀ : Ω.bindings[π.pos]? = some (.named x₀, root) := hπi ▸ hget
    by_cases hext : ∃ U, π.projs = Q ++ U
    · /- the subject inside the rewritten anchor -/
      obtain ⟨U, hU⟩ := hext
      rw [hU] at hrr hpa hal harl
      have hrb : Read out Q K' := hw.readback
      obtain ⟨m, hm, hmU⟩ := Read.split hrr
      obtain rfl := Read.det hm hrb
      have hcls : m.ArlFml_m456A U := by
        obtain ⟨Q', S, a, τ_p₁, τ_c₁, β, τ_f, γ, v, hPQ, hQ', hsp, hst⟩ := harl
        rcases List.append_eq_append_iff.mp hPQ with ⟨a', hQa, hUa⟩ | ⟨c', hQc, hc'⟩
        · subst hQa
          obtain ⟨m', hm', hma⟩ := Read.split hQ'
          obtain rfl := Read.det hm' hrb
          exact ⟨a', S, a, τ_p₁, τ_c₁, β, τ_f, γ, v, hUa, hma, hsp, hst⟩
        · exfalso
          cases c' with
          | nil =>
              simp only [List.append_nil] at hQc
              subst hQc
              exact ha' _ _ _ _ _ _ (Read.det hrb hQ')
          | cons e₁ c'' =>
              simp only [List.cons_append, List.cons.injEq] at hc'
              obtain ⟨rfl, hc''⟩ := hc'
              have hrA : Read out (Q' ++ [.loan]) (.fakeMutLoan γ v) :=
                hQ'.append (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
              cases c'' with
              | nil =>
                  rw [← hQc] at hrA
                  obtain rfl := Read.det hrb hrA
                  have h0 := hop' .loan
                  simp [Value.visibleChildAt] at h0
              | cons e₂ S₁ =>
                  simp only [List.cons_append, List.cons.injEq] at hc''
                  obtain ⟨rfl, hS⟩ := hc''
                  have hrv : Read out (Q' ++ [.loan] ++ [.loan]) v :=
                    hrA.append (Read.cons_iff.mpr ⟨_, rfl, .base rfl rfl⟩)
                  rw [hQc] at hrb
                  have hrb' : Read out ((Q' ++ [.loan] ++ [.loan]) ++ S₁) m := by
                    simpa [List.append_assoc] using hrb
                  obtain ⟨v₁, hv₁, hv₁S⟩ := Read.split hrb'
                  obtain rfl := Read.det hv₁ hrv
                  rw [hS] at hsp
                  have hsU := Value.LoanSpineAlong.read_suffix S₁ hsp hv₁S
                  cases U with
                  | nil => exact hK'mb _ _ _ _ _ _ (Read.det (.base rfl rfl) hmU)
                  | cons e U' =>
                      obtain ⟨d, hd⟩ := Value.LoanSpineAlong.visChild_m463B hsU
                      rw [hop' e] at hd
                      cases hd
      obtain ⟨U₀, h1, h2, h3, h4⟩ := hsb U _ ℓ α₀ (some α) τ_p_0 τ_p w' hmU (hpa.append_left hrb)
        (hal.drop hrb) hcls
      have hpaQ : root.PinAlong Q := Value.FoldedSpineAlong.pinAlong_m463B Q hfs
      have hpinQ := Write.pinnable_self_back_m463B hw hr hal.prefix_m463B
      have hU₀ne : U₀ ≠ [] := by
        rintro rfl
        exact hKmb _ _ _ _ _ _ (Read.det (.base rfl rfl) h1)
      have hnv₀ : ¬ root.VisibleAlong (Q ++ U₀) := fun hv => by
        obtain ⟨-, hvK⟩ := (Read.visibleAlong_append hr U₀).mp hv
        cases U₀ with
        | nil => exact hU₀ne rfl
        | cons e U₁ =>
            obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hvK
            rw [hop e] at hc
            cases hc
      have hcov := h ⟨π.pos, Q ++ U₀⟩ x₀ root ℓ α₀ α τ_p_0 τ_p w'
        ⟨hcur', hnE, hget₀, Read.append hr h1, h2.append_read hpaQ hr,
          Value.PinnableAlong.append hpinQ hr h3, hα₀, hα₀p, hα, hαp, hnv₀, h4.lift_m463B hr⟩
      rcases hcov with hf | ⟨Q₀, R₀, n, hPQ, hvis, hrn, hdg⟩
      · exact .inl hf
      · have hQ₀ : ∀ e S, Q₀ ≠ Q ++ e :: S := fun e S hQS => by
          rw [hQS] at hvis
          obtain ⟨-, hvK⟩ := (Read.visibleAlong_append hr _).mp hvis
          obtain ⟨c, hc, -⟩ := Value.visibleAlong_cons.mp hvK
          rw [hop e] at hc
          cases hc
        obtain ⟨X, hQX⟩ : ∃ X, Q = Q₀ ++ X := by
          rcases List.append_eq_append_iff.mp hPQ with ⟨a', hQa, -⟩ | ⟨c', hQc, -⟩
          · cases a' with
            | nil => exact ⟨[], by simpa using hQa.symm⟩
            | cons e S => exact (hQ₀ e S hQa).elim
          · exact ⟨c', hQc⟩
        obtain ⟨n', hrn', hnn⟩ := Write.read_fwd_bc_m463B hw hr hbc hQ₀ hrn
        exact .inr ⟨Q₀, X ++ U, n', by rw [hU, hQX, List.append_assoc],
          (hw.visibleAlong_iff Q₀ hQ₀).mpr hvis, hrn', hnn ▸ hdg⟩
    · /- the subject outside: unchanged, or crossed above the anchor -/
      have hS : ∀ U, π.projs ≠ Q ++ U := fun U hU => hext ⟨U, hU⟩
      have harl₀ : root.ArlFml_m456A π.projs := Value.arlFml_back_nonext_m456A hw hr hS hpa harl
      obtain ⟨m, hm₀, hrel⟩ := Write.read_back_nonext hw hr hS hrr
      obtain ⟨w, rfl, hwrel⟩ := Value.WrapRel.mutBorrow_back (nt := K') (v_a := K)
        (hrel.imp_right fun ⟨T, _, hwT, hrT⟩ => ⟨T, hwT, hrT⟩) hK'mb rfl
      have hww : w'.toBC = w.toBC := hwrel.toBC_eq hbc
      have hnv₀ : ¬ root.VisibleAlong π.projs := fun hv => hnv ((hw.visibleAlong_nonext hS).mpr hv)
      have hcov := h π x₀ root ℓ α₀ α τ_p_0 τ_p w
        ⟨hcur', hnE, hget₀, hm₀, hw.pinAlong_back hpa hS,
          Write.pinnable_nonext_back_m463B hw hr hS hal, hα₀, hα₀p, hα, hαp, hnv₀, harl₀⟩
      rcases hcov with hf | ⟨Q₀, R₀, n, hPQ, hvis, hrn, hdg⟩
      · exact .inl (by rw [hww]; exact hf)
      · have hQ₀ : ∀ e S, Q₀ ≠ Q ++ e :: S := fun e S hQS =>
          hS (e :: S ++ R₀) (by rw [hPQ, hQS]; simp)
        have hQ₀' : ∀ U, Q₀ ≠ Q ++ U := fun U hU => hS (U ++ R₀) (by rw [hPQ, hU]; simp)
        obtain ⟨n', hrn', hnn⟩ := Write.read_fwd_bc_m463B hw hr hbc hQ₀ hrn
        exact .inr ⟨Q₀, R₀, n', hPQ, (hw.visibleAlong_nonext hQ₀').mpr hvis, hrn', hnn ▸ hdg⟩
  · rw [List.getElem?_set_ne (Ne.symm hπi)] at hget'
    exact h π x root' ℓ α₀ α τ_p_0 τ_p w'
      ⟨hcur', hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv, harl⟩

/-- **The walk's cover across an AWc step** (round m463B; m456A's `Env.WalkFM_m456A.awc_m456A`
    with the dead-good node kept): the leaf is a one-node rewrite at an invisible position on a
    loan spine of an ARB's content; a crossed subject of the class does not see it
    (`Env.AWcArb_m456A.noCross_m456A`), a visible dead-good node never lies at or below it. -/
theorem Env.WalkCov_m437A.awc_m463B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {E : String → Prop} {Ω Ω' : Env} (h : Env.WalkCov_m437A D Δ Γ E Ω)
    (hs : Env.PostWalkStepAWc_m419I D Δ Γ Ω Ω') (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden)
    (hanc : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) : Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨-, πw, n, d, hrn, hwd, hdw, -, hnvw, -, -, harb⟩ := hs
  obtain ⟨root₀, out, hl, hwr, rfl⟩ : ∃ root₀ out, Ω.lookup πw.pos = some root₀ ∧
      Write root₀ πw.projs d out ∧ Ω' = Ω.update πw.pos out := by
    cases hwd with
    | base hl hwr he => exact ⟨_, _, hl, hwr, he⟩
  have hrn₀ : Read root₀ πw.projs n := (EnvRead.root_iff_m380A hl).mp hrn
  obtain ⟨b, hgetb⟩ : ∃ b, Ω.bindings[πw.pos]? = some (b, root₀) := by
    simp only [Env.lookup] at hl
    obtain ⟨⟨b, r⟩, hbr, hr⟩ := Option.map_eq_some_iff.mp hl
    simp only at hr
    subst hr
    exact ⟨b, hbr⟩
  intro π x root' ℓ α₀ α τ_p_0 τ_p w' hsubj
  obtain ⟨hcur, hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv, hasp⟩ := hsubj
  have hP : Env.prot Γ (Ω.update πw.pos out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  have hch : Env.chain (Ω.update πw.pos out) α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm hhid hanc α₀
  have hK : Env.hctx Γ (Ω.update πw.pos out) = Env.hctx Γ Ω := Env.hctx_congr hhid hanc
  rw [hK]
  rw [hP] at hα₀p hαp
  rw [hhid α₀] at hα₀
  rw [hhid α] at hα
  rw [hch] at hal
  have hcur' : ¬ Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at hcur ⊢
    rwa [Env.curFrame_bindings_length_update] at hcur
  rw [Env.bindings_update Ω πw.pos out hgetb] at hget'
  by_cases hπi : π.pos = πw.pos
  · rw [hπi, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hgetb).1] at hget'
    simp only [Option.some.injEq, Prod.mk.injEq] at hget'
    obtain ⟨rfl, rfl⟩ := hget'
    have hget₀ : Ω.bindings[π.pos]? = some (.named x, root₀) := hπi ▸ hgetb
    /- the write position is invisible: a visible node lies neither at nor below it -/
    have hinv : ∀ (Q₀ : PathElems) (n₀ : Value), root₀.VisibleAlong Q₀ → Read root₀ Q₀ n₀ →
        ∃ n', Read out Q₀ n' ∧ n'.toBC = n₀.toBC ∧ out.VisibleAlong Q₀ := by
      intro Q₀ n₀ hvis hrn₀'
      have hQ₀ : ∀ U, Q₀ ≠ πw.projs ++ U := fun U hU => by
        rw [hU] at hvis
        obtain ⟨hv₁, -⟩ := (Read.visibleAlong_append hrn₀ U).mp hvis
        exact hnvw ⟨x, root₀, hπi ▸ hget₀, hv₁⟩
      obtain ⟨n', hn', hrel⟩ := Write.read_fwd_nonext hwr hrn₀ hQ₀ hrn₀'
      refine ⟨n', hn', ?_, (hwr.visibleAlong_nonext hQ₀).mpr hvis⟩
      rcases hrel with rfl | ⟨T, hWT, hwT, -⟩
      · rfl
      · by_cases hvs : n₀.VisibleAlong T
        · exact absurd ⟨x, root₀, hπi ▸ hget₀,
            by rw [hWT]; exact (Read.visibleAlong_append hrn₀' T).mpr ⟨hvis, hvs⟩⟩ hnvw
        · exact Write.toBC_invisible_m437A hwT hvs
    /- round m507A: no subject lies at or below the leaf (`Value.ActLeaf_m452I.nonext_m507A`; the
       SLR-W leaf is no one-node rewrite of the cover) -/
    have hSn : ∀ U, π.projs ≠ πw.projs ++ U := Value.ActLeaf_m452I.nonext_m507A hdw hwr hrr hal
    have hpa₀ : root₀.PinAlong π.projs := hwr.pinAlong_back hpa hSn
    have hal₀ : root₀.PinnableAlong (fun η => η = α₀ ∨ η ∈ Ω.chain α₀) π.projs := by
      intro P₁ e P₂ y hP₁ hy hb
      have hQ₁ : ∀ U, P₁ ≠ πw.projs ++ U := fun U hU =>
        hSn (U ++ e :: P₂) (by rw [hP₁, hU]; simp)
      obtain ⟨y', hy', hrel'⟩ := Write.read_fwd_nonext hwr hrn₀ hQ₁ hy
      refine hal P₁ e P₂ y' hP₁ hy' ?_
      rcases hrel' with rfl | ⟨T, hWT, hwT, -⟩
      · exact hb
      · cases T with
        | nil => exact (hQ₁ [] (by simp [hWT])).elim
        | cons e₁ T => exact ((Write.head_cons hwT).1 _).mpr hb
    have hnv₀ : ¬ root₀.VisibleAlong π.projs := fun hv => hnv ((hwr.visibleAlong_nonext hSn).mpr hv)
    have hasp₀ : root₀.ArlFml_m456A π.projs :=
      Value.arlFml_back_nonext_m456A hwr hrn₀ hSn hpa hasp
    have hgv : ∀ w₀ : Value, Env.CovAt_m437A D Δ (Env.hctx Γ Ω) root₀ π.projs α τ_p w₀ →
        w'.toBC = w₀.toBC → Env.CovAt_m437A D Δ (Env.hctx Γ Ω) out π.projs α τ_p w' := by
      intro w₀ hcov hww
      rcases hcov with hf | ⟨Q₀, R₀, n₀, hPQ, hvis, hrn', hdg⟩
      · exact .inl (by rw [hww]; exact hf)
      · obtain ⟨n', hn', hnn, hvis'⟩ := hinv Q₀ n₀ hvis hrn'
        exact .inr ⟨Q₀, R₀, n', hPQ, hvis', hn', hnn ▸ hdg⟩
    obtain ⟨m, hm₀, hrel⟩ := Write.read_back_nonext hwr hrn₀ hSn hrr
    rcases hrel with rfl | ⟨S, hS, hwo, -⟩
    · exact hgv w' (h π x root₀ ℓ α₀ α τ_p_0 τ_p w'
        ⟨hcur', hnE, hget₀, hm₀, hpa₀, hal₀, hα₀, hα₀p, hα, hαp, hnv₀, hasp₀⟩) rfl
    · cases S with
      | nil => exact (hSn [] (by simp [hS])).elim
      | cons e S' =>
          obtain ⟨w₀, hw₀, hww, rfl⟩ := Write.cons_inv_mutBorrow hwo
          rw [hw₀] at hm₀
          have hvs := Env.AWcArb_m456A.noCross_m456A hl harb hS hm₀ hasp₀
          exact hgv w₀ (h π x root₀ ℓ α₀ α τ_p_0 τ_p w₀
            ⟨hcur', hnE, hget₀, hm₀, hpa₀, hal₀, hα₀, hα₀p, hα, hαp, hnv₀, hasp₀⟩)
            (Write.toBC_invisible_m437A hww hvs)
  · rw [List.getElem?_set_ne (Ne.symm hπi)] at hget'
    exact h π x root' ℓ α₀ α τ_p_0 τ_p w'
      ⟨hcur', hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv, hasp⟩

/-! ### Round m605B: FF-NORM -/

/-- **The subjects of the walk's cover inside a rewritten fold are the old fold's** (round m605B,
    FF-NORM): a subject-shaped borrow lies below an activated reserved loan whose content is a fake
    mutable loan, strictly below the fold (the fold is no such loan); across the fields' VGE the loan is
    one of the old fields with the SAME content (`Value.VGE_m123D.inv_arl_m605B`), so the borrow is the
    old fold's at the same path, its pin path and pinnability going back across the VGE. -/
theorem Value.subjBack_fold_m605B {Δ : TyVarCtx} {Γh : BC.LftCtx} {A : BC.LftSet} {T : String}
    {n : Nat} {hd : Option AdtHeader} {τs : List BC.Ty} {vs vs' : List Value}
    {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hv : Value.VGE_m123D D Δ Γh A (.tuple vs) (.tuple vs')) :
    Value.SubjBack_m463B (.adt T n false hd τs vs ηs ζ φ) (.adt T n false hd τs vs' ηs ζ φ) := by
  intro P H ℓ α₀ α τ_p_0 τ_p w hrd hpa hpin harl
  obtain ⟨Qa, S', a, τ_pa, τ_ca, βa, τ_fa, γ, v, hPQ, hrQ, hls, hst⟩ := harl
  cases Qa with
  | nil => cases hrQ.det (.base rfl rfl)
  | cons e Qa =>
      obtain ⟨A', y, hry, hvy⟩ := Value.VGE_m123D.read_back (e :: Qa) hv
        (Value.read_adt_tuple_m605B.mp hrQ)
      obtain ⟨τ_c₀, τ_f₀, rfl⟩ := hvy.inv_arl_m605B
      have hrQ₀ : Read (Value.adt T n false hd τs vs ηs ζ φ) (e :: Qa)
          (.activatedResLoan a τ_pa τ_c₀ βa τ_f₀ (.fakeMutLoan γ v)) :=
        Value.read_adt_tuple_m605B.mpr hry
      have hsplit : ∀ {r : Value} {τ_c' τ_f' : BC.Ty},
          Read (.activatedResLoan a τ_pa τ_c' βa τ_f' (.fakeMutLoan γ v)) (.loan :: .loan :: S') r ↔
            Read (.fakeMutLoan γ v) (.loan :: S') r := fun {r τ_c' τ_f'} => by
        rw [Read.cons_iff]
        simp [Value.childAt]
      have hrd' := hrd
      rw [hPQ] at hrd'
      obtain ⟨m, hm, hmS⟩ := hrd'.split
      cases Read.det hm hrQ
      have hm₀ : Read (Value.adt T n false hd τs vs ηs ζ φ) P (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
        rw [hPQ]
        exact hrQ₀.append (hsplit.mpr (hsplit.mp hmS))
      obtain ⟨e₁, P₁, rfl⟩ : ∃ e₁ P₁, P = e₁ :: P₁ := by
        cases P with
        | nil => cases hrd.det (.base rfl rfl)
        | cons e₁ P₁ => exact ⟨e₁, P₁, rfl⟩
      refine ⟨e₁ :: P₁, hm₀, Value.pinAlong_adt_tuple_m605B.mpr (hv.pinAlong_back_m605B (e₁ :: P₁)
          (Value.pinAlong_adt_tuple_m605B.mp hpa)), ?_,
        ⟨e :: Qa, S', a, τ_pa, τ_c₀, βa, τ_f₀, γ, v, hPQ, hrQ₀, hls, hst⟩⟩
      obtain ⟨hb0, hT⟩ := Value.pinnableAlong_adt_iff_m605B.mp hpin
      exact Value.pinnableAlong_adt_iff_m605B.mpr
        ⟨fun hb => hb0 (Value.pinBlocks_adt_fields_m605B (vs := vs') hb),
          hv.pinnableAlong_back_m605B hT⟩

/-- **The walk's cover across FF-NORM** (round m605B; `Env.WalkCov_m437A.anchor_m463B` with the subject
    correspondence `Value.subjBack_fold_m605B`). -/
theorem Env.WalkCov_m437A.ffStep_m605B {Δ : TyVarCtx} {Γ : BC.LftCtx} {E : String → Prop}
    {Ω Ω' : Env} (h : Env.WalkCov_m437A D Δ Γ E Ω) (hs : Env.PostWalkStepFF_m605B D Δ Γ Ω Ω')
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hanc : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, φ, hget, -, hfs, hrK, hwK, -, hvge,
    -, -, -, -, -, -, rfl⟩ := hs
  exact h.anchor_m463B hget hfs hrK hwK (by simp [Value.toBC]) Value.visibleChildAt_fold_m605B
    Value.visibleChildAt_fold_m605B (fun _ _ _ _ _ _ he => by cases he)
    (Value.subjBack_fold_m605B hvge) hhid hanc

/-- **The walk's cover across RC-W** (round m620A; the pattern of `Env.WalkCov_m437A.anchor_m463B` with
    the container `X` rewritten at `Q`, its BC view kept): a subject in the realized content has a
    view that is not hidden (the step's conjunct, its path pinnable for its chain, so off the folds
    hiding it), so none is a subject of the cover; a subject below another child of `X` is `X`'s; a
    subject elsewhere is the source's, possibly crossed above `X` (its content keeps its BC view);
    every visible node keeps its BC view. -/
theorem Env.WalkCov_m437A.rcw_m620A {Δ : TyVarCtx} {Γ : BC.LftCtx} {E : String → Prop}
    {Ω Ω' : Env} (h : Env.WalkCov_m437A D Δ Γ E Ω) (hs : Env.PostWalkStepRC_m620A D Δ Γ Ω Ω') :
    Env.WalkCov_m437A D Δ Γ E Ω' := by
  obtain ⟨i, x₀, root, out, X, c, c', Q, e₀, hget, -, -, hrX, hpc, hop, hop', -, hwc, hbc, hh, ha,
    hin, rfl⟩ := hs.walkData
  have hhid : ∀ a, a ∈ (Ω.update i out).hidden ↔ a ∈ Ω.hidden := fun a => by rw [hh]
  have hanc : ∀ p, p ∈ (Ω.update i out).anchors ↔ p ∈ Ω.anchors := fun p => by rw [ha]
  have hcX : X.childAt e₀ = some c := Value.pinChildAt_childAt hpc
  have hw : Write root Q (X.setChildTuD e₀ c') out := Write.liftChild_m620A hrX hcX hwc
  have hrc : Read root (Q ++ [e₀]) c := hrX.append (Read.cons_iff.mpr ⟨c, hcX, .base rfl rfl⟩)
  have hK'mb : ∀ ℓ α₀ α τ_p_0 τ_p w, X.setChildTuD e₀ c' ≠ .mutBorrow ℓ α₀ α τ_p_0 τ_p w := by
    intro ℓ α₀ α τ_p_0 τ_p w he
    have h0 := hop' .deref
    rw [he] at h0
    cases h0
  intro π x root' ℓ α₀ α τ_p_0 τ_p w' hs
  obtain ⟨hcur, hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv, harl⟩ := hs
  have hP : Env.prot Γ (Ω.update i out) = Env.prot Γ Ω := Env.prot_congr_perm rfl hanc
  have hch : Env.chain (Ω.update i out) α₀ = Env.chain Ω α₀ :=
    Env.chain_congr_perm hhid hanc α₀
  have hK : Env.hctx Γ (Ω.update i out) = Env.hctx Γ Ω := Env.hctx_congr hhid hanc
  have hcur' : ¬ Ω.OutsideCurFrame π := by
    unfold Env.OutsideCurFrame at hcur ⊢
    rwa [Env.curFrame_bindings_length_update] at hcur
  have hgetU := hget'
  rw [Env.bindings_update Ω i out hget] at hget'
  by_cases hπi : π.pos = i
  · rw [hπi, List.getElem?_set_self (List.getElem?_eq_some_iff.mp hget).1] at hget'
    simp only [Option.some.injEq, Prod.mk.injEq, BC.Binder.named.injEq] at hget'
    obtain ⟨rfl, rfl⟩ := hget'
    have hget₀ : Ω.bindings[π.pos]? = some (.named x₀, root) := hπi ▸ hget
    by_cases hin' : ∃ S, π.projs = Q ++ e₀ :: S
    · /- in the realized content: its view is not hidden -/
      exfalso
      obtain ⟨S, hS⟩ := hin'
      have hrc' : Read out (Q ++ [e₀]) c' := hwc.readback
      have hS' : π.projs = (Q ++ [e₀]) ++ S := by rw [hS]; simp
      rw [hS'] at hrr hpa
      obtain ⟨m, hm, hmS⟩ := Read.split hrr
      obtain rfl := Read.det hm hrc'
      have hnh : ¬ (Ω.update i out).InsideFoldedHidingChain ⟨i, Q ++ e₀ :: S⟩ α₀ := by
        have := Value.PinnableAlong.not_ifhc_m437A (π := π) hgetU hal
        obtain ⟨p, P⟩ := π
        simp only at hπi hS
        subst hπi hS
        exact this
      exact (hin S ℓ α₀ (some α) τ_p_0 τ_p w' (hpa.append_left hrc') hmS
        (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hα₀, hα₀p⟩) hnh).1 α rfl hα
    have hS2 : ∀ U, π.projs ≠ (Q ++ [e₀]) ++ U := fun U hU => hin' ⟨U, by rw [hU]; simp⟩
    rw [hP] at hα₀p hαp
    rw [hhid α₀] at hα₀
    rw [hhid α] at hα
    rw [hch] at hal
    have hpa₀ : root.PinAlong π.projs := hwc.pinAlong_back hpa hS2
    have hal₀ := Write.pinnable_nonext_back_m463B hwc hrc hS2 hal
    have harl₀ : root.ArlFml_m456A π.projs := Value.arlFml_back_nonext_m456A hwc hrc hS2 hpa harl
    have hnv₀ : ¬ root.VisibleAlong π.projs := fun hv => hnv ((hwc.visibleAlong_nonext hS2).mpr hv)
    /- the subject in the source, with a content of the same BC view -/
    obtain ⟨w, hm₀, hww⟩ : ∃ w, Read root π.projs (.mutBorrow ℓ α₀ (some α) τ_p_0 τ_p w) ∧
        w'.toBC = w.toBC := by
      by_cases hext : ∃ U, π.projs = Q ++ U
      · obtain ⟨U, hU⟩ := hext
        rw [hU] at hrr
        obtain ⟨m, hm, hmU⟩ := Read.split hrr
        obtain rfl := Read.det hm hw.readback
        cases U with
        | nil => exact absurd (Read.det (.base rfl rfl) hmU) (hK'mb _ _ _ _ _ _)
        | cons f U' =>
            have hfe : f ≠ e₀ := fun hfe => hin' ⟨U', by rw [hU, hfe]⟩
            obtain ⟨d, hd, hdU⟩ := Read.cons_iff.mp hmU
            rw [Value.childAt_setChildTuD_ne hcX hfe] at hd
            exact ⟨w', by rw [hU]; exact hrX.append (Read.cons_iff.mpr ⟨d, hd, hdU⟩), rfl⟩
      · have hS : ∀ U, π.projs ≠ Q ++ U := fun U hU => hext ⟨U, hU⟩
        obtain ⟨m, hm₀, hrel⟩ := Write.read_back_nonext hw hrX hS hrr
        obtain ⟨w, rfl, hwrel⟩ := Value.WrapRel.mutBorrow_back (nt := X.setChildTuD e₀ c')
          (v_a := X) (hrel.imp_right fun ⟨T, _, hwT, hrT⟩ => ⟨T, hwT, hrT⟩) hK'mb rfl
        exact ⟨w, hm₀, hwrel.toBC_eq hbc⟩
    rw [hK]
    have hcov := h π x₀ root ℓ α₀ α τ_p_0 τ_p w
      ⟨hcur', hnE, hget₀, hm₀, hpa₀, hal₀, hα₀, hα₀p, hα, hαp, hnv₀, harl₀⟩
    rcases hcov with hf | ⟨Q₀, R₀, n, hPQ, hvis, hrn, hdg⟩
    · exact .inl (by rw [hww]; exact hf)
    · have hQ₀ : ∀ e S, Q₀ ≠ Q ++ e :: S := fun e S hQS => by
        rw [hQS] at hvis
        obtain ⟨-, hvK⟩ := (Read.visibleAlong_append hrX _).mp hvis
        obtain ⟨c₁, hc₁, -⟩ := Value.visibleAlong_cons.mp hvK
        rw [hop e] at hc₁
        cases hc₁
      obtain ⟨n', hrn', hnn⟩ := Write.read_fwd_bc_m463B hw hrX hbc hQ₀ hrn
      exact .inr ⟨Q₀, R₀, n', hPQ, (hw.visibleAlong_iff Q₀ hQ₀).mpr hvis, hrn', hnn ▸ hdg⟩
  · rw [List.getElem?_set_ne (Ne.symm hπi)] at hget'
    rw [hK]
    rw [hP] at hα₀p hαp
    rw [hhid α₀] at hα₀
    rw [hhid α] at hα
    rw [hch] at hal
    exact h π x root' ℓ α₀ α τ_p_0 τ_p w'
      ⟨hcur', hnE, hget', hrr, hpa, hal, hα₀, hα₀p, hα, hαp, hnv, harl⟩

/-- **The walk's cover is kept by every post-phase walk step** (round m463B, m456A's open item 1):
    W, DRG, ARL-LIFT and RAISE-DR by the anchor rewrite (`Env.WalkCov_m437A.anchor_m463B`, with
    the per-kind subject correspondence), AWc by `Env.WalkCov_m437A.awc_m463B`; the hidden
    lifetimes and the anchor pairs are kept (`Env.PostWalkCarry`). -/
theorem Env.WalkCov_m437A.postWalkStep_m463B {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx}
    {Tr : Nat → Lifetime → Prop} {E : String → Prop} {Ω Ω' : Env}
    (h : Env.WalkCov_m437A D Δ Γ E Ω) (hs : Env.PostWalkStep D Δ Γ Tr Ω Ω')
    (hhid : ∀ a, a ∈ Ω'.hidden ↔ a ∈ Ω.hidden) (hanc : ∀ p, p ∈ Ω'.anchors ↔ p ∈ Ω.anchors) :
    Env.WalkCov_m437A D Δ Γ E Ω' := by
  rcases hs with hW | hDR | hAL | hAWc | hRD | hFF
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, ζ, φ, P, c, lf, hget, hfs, hrK,
      hrw, -, -, -, -, -, -, -, hwr, rfl, -⟩ := hW
    exact h.anchor_m463B hget hfs hrK hwr (by simp [Value.toBC]) Value.visibleChildAt_fold_m463B
      Value.visibleChildAt_fold_m463B (fun _ _ _ _ _ _ he => by cases he) hrw.subjBack_m463B
      hhid hanc
  · obtain ⟨i, hfd, -⟩ := hDR
    obtain ⟨x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, φ, k, hk, P, f', ℓ, α₀, α, τ_p_0, τ_p, w,
      β, τ'_p, τ'_c, hget, hfs, hrK, hwr, hsp, hrM, hwM, -, -, -, -, -, rfl⟩ := hfd
    exact h.anchor_m463B hget hfs hrK hwr (by simp [Value.toBC]) Value.visibleChildAt_fold_m463B
      Value.visibleChildAt_fold_m463B (fun _ _ _ _ _ _ he => by cases he)
      (Value.subjBack_adtField_m463B hk (Value.subjBack_write_m463B hwM hrM hsp
        (Value.subjBack_block_m463B (fun _ => by simp [Value.PinBlocks])
          (fun _ _ _ _ _ _ he => by cases he))))
      hhid hanc
  · obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, k, hk, P, N, L, α', β', τ_p',
      τ_c', X, f', -, hget, hfs, hrK, hwr, -, -, hsp, hrN, hwN, -, -, -, -, -, -, hN, rfl,
      -⟩ := hAL
    exact h.anchor_m463B hget hfs hrK hwr (by simp [Value.toBC]) Value.visibleChildAt_fold_m463B
      Value.visibleChildAt_fold_m463B (fun _ _ _ _ _ _ he => by cases he)
      (Value.subjBack_adtField_m463B hk (Value.subjBack_write_m463B hwN hrN hsp
        (Value.subjBack_shrWrap_m463B (Value.subjBack_arl_m463B hN) L)))
      hhid hanc
  · exact h.awc_m463B hAWc hhid hanc
  · obtain ⟨i, x, root, out, Q, K, K', P, C, -, hget, hfs, hrK, hwr, hrd, hbc, rfl, -⟩ := hRD
    obtain ⟨hop, hop', ha'⟩ := hrd.shape_m463B
    exact h.anchor_m463B hget hfs hrK hwr hbc hop hop' ha' hrd.subjBack_m463B hhid hanc
  · /- round m605B: FF-NORM -/
    exact h.ffStep_m605B hFF hhid hanc

end BorrowCheck.LLBCA

end
