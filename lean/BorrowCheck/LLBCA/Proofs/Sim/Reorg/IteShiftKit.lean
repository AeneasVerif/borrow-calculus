module

public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WriteLandingKit
public import BorrowCheck.LLBCA.Proofs.Sim.Rvalue.NestedReadRelocation

@[expose] public section

/-! # The landing kits across the insertion of a conditional node (proof layer)

Round m18 (`reports/bc3-w1-m18.md`). Reorg-AddIfThenElse wraps the value `m` read at a mutable,
unfolded path `Q` of a binding in a conditional `ite(s, b, m, τ, τ)`. The landing predicates of
`Environment/DeepBot.lean` read only node heads along a path, and a conditional is transparent to
all of them: folded spines and both structural walks pass it through `.ifThenElse`, it anchors
nothing, holds a live reservation exactly when `m` does, and is no landing subject. Along a
mutable unfolded path no node anchors a typing, opens activated content or hides lifetimes (it is
no folded value, no activated reservation): every witness of a landing below `Q` lies at or below
`Q` (the `down` lemmas), so it is a witness of `m`, and it lifts back under the conditional (the
`under` lemmas). -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-! ### Local copies (round m18; the originals sit downstream of Reorg-AddIfThenElse) -/

/-- A prefix of a folded spine is a folded spine (copy of `Value.FoldedSpineAlong.of_append_m18`). -/
theorem Value.FoldedSpineAlong.of_append_m18 : ∀ {A B : PathElems} {v : Value},
    v.FoldedSpineAlong (A ++ B) → v.FoldedSpineAlong A
  | [], _, _, _ => trivial
  | e :: A, B, v, h => by
      obtain ⟨hs, c, hc, h'⟩ := Value.foldedSpineAlong_cons_iff.mp h
      exact Value.foldedSpineAlong_cons_iff.mpr ⟨hs, c, hc, Value.FoldedSpineAlong.of_append_m18 h'⟩

/-- A typing anchor of a node read on a folded spine is one of the root (copy of
    `Value.TypeAnchor.under_tuD`). -/
theorem Value.TypeAnchor.under_m18 {root v x : Value} {Q Q' : PathElems} {τ : BC.Ty}
    (h : v.TypeAnchor D Q' x τ) (hr : Read root Q v) (hQ : root.FoldedSpineAlong Q) :
    root.TypeAnchor D (Q ++ Q') x τ := by
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  refine ⟨Q ++ Q₀, (Value.FoldedSpineAlong.append_iff_tuD hr).mpr ⟨hQ, hsp⟩, hr.append hrQ, ?_⟩
  rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hr₀, hT, hk⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hr₀, hτ⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hr₀, hc, hlr, hτ⟩
  · exact .inl ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, by simp, hr.append hr₀, hT, hk⟩
  · exact .inr (.inl ⟨α, τ_p, β, τ_f, c, by simp, hr.append hr₀, hτ⟩)
  · exact .inr (.inr ⟨α, τ_p, τ_c, β, τ_f, c, by simp, hr.append hr₀, hc, hlr, hτ⟩)

/-- A landing is kept by a larger anchor chain (copy of `Value.LandedAt.of_chain_kst`). -/
theorem Value.LandedAt.of_chain_m18 {Ω Ω' : Env} {root : Value} {P : PathElems}
    {α₀ : Lifetime} (h : root.LandedAt D Ω P α₀) (hC : Env.chain Ω α₀ ⊆ Env.chain Ω' α₀) :
    root.LandedAt D Ω' P α₀ := by
  rcases h with h | h | h | ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))
  · refine .inr (.inr (.inr ⟨Q, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, ?_⟩))
    rcases hη with hη | ⟨η, hm, hc⟩
    · exact .inl hη
    · exact .inr ⟨η, hm, hC hc⟩

/-- A write through a mutable borrow keeps it and writes its content (copy of
    `Write.cons_inv_mutBorrow`). -/
theorem Write.cons_inv_mutBorrow_m18 {old nv : Value} {e : PathElem} {S : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w' : Value}
    (h : Write old (e :: S) nv (.mutBorrow ℓ α₀ α τ_p_0 τ_p w')) :
    ∃ w, old = .mutBorrow ℓ α₀ α τ_p_0 τ_p w ∧ Write w S nv w' ∧ e = .deref := by
  cases h with
  | derefMutBorrow hv hP hout hinner =>
      injection hP with he hS
      subst he hS hv
      injection hout with h1 h2 h3 h4 h5 h6
      subst h1 h2 h3 h4 h5 h6
      exact ⟨_, rfl, hinner, rfl⟩
  | _ => simp_all

/-- A landing is kept by a write not above the subject whose node holds a live reservation only
    when the old one does (round m18). -/
theorem Value.LandedAt.writeH_m18 {E : Env} {root root' x u : Value} {W P : PathElems}
    {α₀ : Lifetime} (h : root.LandedAt D E P α₀) (hw : Write root W x root') (hr : Read root W u)
    (hW : ¬ W <+: P) (hxH : x.HoldsLiveRes → u.HoldsLiveRes) : root'.LandedAt D E P α₀ := by
  rcases h with hns | hbb | harl | hfc
  · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_tuD hs' (Write.reverse_tuD hw hr)
      fun e Y he => hW ⟨e :: Y, he.symm⟩)
  · exact .inr (.inl (hbb.write_tuD hw hW fun hx n hn => by
      rw [Read.det hn hr]
      exact hxH hx))
  · exact .inr (.inr (.inl (harl.write_tuD hw hW)))
  · exact .inr (.inr (.inr (hfc.write_tuD hw hW)))

/-! ### Witnesses below a mutable unfolded path -/

/-- An unfolded path selects no field of a folded value it crosses (round m18). -/
theorem Value.UnfoldedPath.not_folded_m18 {T : String} {n : Nat} {a : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} {e : PathElem} {S : PathElems} : ∀ {v : Value} {Q : PathElems},
    v.UnfoldedPath (Q ++ e :: S) → Read v Q (.adt T n false a τs vs ηs ζ φ) → False
  | v, [], hu, hr => by
      cases Read.det hr (.base rfl rfl)
      cases hu with
      | nil h => simp at h
      | step hP hc hadt _ =>
          injection hP with he _
          subst he
          cases e with
          | field f => exact absurd (hadt rfl rfl) (by simp)
          | var | deref | loan | cycle | bot | ifThenElse => simp [Value.childAt] at hc
  | v, q :: Q, hu, hr => by
      obtain ⟨c, hc, hcQ⟩ := Read.cons_iff.mp hr
      exact Value.UnfoldedPath.not_folded_m18 (Value.UnfoldedPath.tail (by simpa using hu) hc) hcQ

/-- A prefix of `Q ++ Y` not below `Q` is a strict prefix of `Q` (round m18). -/
theorem List.strict_prefix_of_not_m18 {Q Y Q₀ : PathElems} (h : Q₀ <+: Q ++ Y)
    (hn : ¬ Q <+: Q₀) : ∃ e R, Q = Q₀ ++ e :: R := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append Q Y) with h' | h'
  · obtain ⟨R, rfl⟩ := h'
    cases R with
    | nil => exact absurd (by simp) hn
    | cons e R => exact ⟨e, R, rfl⟩
  · exact absurd h' hn

/-- No node strictly above the end of a mutable unfolded path anchors a typing, opens an
    activated content or is folded: such a witness lies at or below the path (round m18). -/
theorem MutRead.below_m18 {root m n : Value} {Q Q₀ : PathElems} (hm : MutRead root Q m)
    (hu : root.UnfoldedPath Q) (hr : Read root Q₀ n) (hQ : ∃ e R, Q = Q₀ ++ e :: R) :
    n.mutableSpineHead = true ∧
      ∀ T k a τs vs ηs ζ φ, n ≠ .adt T k false a τs vs ηs ζ φ := by
  obtain ⟨e, R, rfl⟩ := hQ
  refine ⟨MutRead.ancestor_head hm hr (List.prefix_append _ _) (by simp), ?_⟩
  rintro T k a τs vs ηs ζ φ rfl
  exact Value.UnfoldedPath.not_folded_m18 hu hr

/-- A read below the end of a read path is a read of the node there (round m18). -/
theorem Read.down_m18 {root m x : Value} {Q R : PathElems} (hrm : Read root Q m)
    (h : Read root (Q ++ R) x) : Read m R x := by
  obtain ⟨m', hm', hR⟩ := Read.split h
  obtain rfl := Read.det hm' hrm
  exact hR

/-- **A typing anchor on `Q ++ Y`** for a mutable unfolded path `Q` reading `m` is below `Q`, an
    anchor of `m` (round m18). -/
theorem Value.TypeAnchor.down_m18 {root m v : Value} {Q Q' Y : PathElems} {τ : BC.Ty}
    (h : root.TypeAnchor D Q' v τ) (hQ' : Q' <+: Q ++ Y) (hm : MutRead root Q m)
    (hu : root.UnfoldedPath Q) : ∃ R, Q' = Q ++ R ∧ m.TypeAnchor D R v τ := by
  have hrm := hm.toRead
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  have hQ₀ : Q₀ <+: Q' := by
    rcases hcase with ⟨k, -, -, -, -, -, -, -, -, -, -, rfl, -⟩ | ⟨-, -, -, -, -, rfl, -⟩ |
        ⟨-, -, -, -, -, -, rfl, -⟩
    · exact List.prefix_append _ _
    · exact List.prefix_append _ _
    · exact List.prefix_append _ _
  by_cases hle : Q <+: Q₀
  · obtain ⟨R₀, rfl⟩ := hle
    obtain ⟨S, rfl⟩ := hQ₀
    refine ⟨R₀ ++ S, by simp, R₀, ((Value.FoldedSpineAlong.append_iff_tuD hrm).mp hsp).2,
      Read.down_m18 hrm (by simpa [List.append_assoc] using hrQ), ?_⟩
    rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, hS, hr₀, hT, hk⟩ |
        ⟨α, τ_p, β, τ_f, c, hS, hr₀, hτ⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, hS, hr₀, hc, hlr, hτ⟩
    · simp only [List.append_assoc, List.append_cancel_left_eq] at hS
      exact .inl ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, by rw [hS], Read.down_m18 hrm hr₀,
        hT, hk⟩
    · simp only [List.append_assoc, List.append_cancel_left_eq] at hS
      exact .inr (.inl ⟨α, τ_p, β, τ_f, c, by rw [hS], Read.down_m18 hrm hr₀, hτ⟩)
    · simp only [List.append_assoc, List.append_cancel_left_eq] at hS
      exact .inr (.inr ⟨α, τ_p, τ_c, β, τ_f, c, by rw [hS], Read.down_m18 hrm hr₀, hc, hlr, hτ⟩)
  · have hQs := List.strict_prefix_of_not_m18 (hQ₀.trans hQ') hle
    rcases hcase with ⟨-, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, -, -, hr₀, -⟩ |
        ⟨α, τ_p, β, τ_f, c, -, hr₀, -⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, -, hr₀, -⟩
    · exact absurd rfl ((MutRead.below_m18 hm hu hr₀ hQs).2 T n _ τs vs ηs ζ φ)
    · have h := (MutRead.below_m18 hm hu hr₀ hQs).1
      simp [Value.mutableSpineHead] at h
    · have h := (MutRead.below_m18 hm hu hr₀ hQs).1
      simp [Value.mutableSpineHead] at h

/-- Deep below ⊥ on `Q ++ Y` below a mutable unfolded path `Q`: deep below ⊥ in `m` (round m18). -/
theorem Value.BelowBotD.down_m18 {root m : Value} {Q Y : PathElems}
    (h : root.BelowBotD D (Q ++ Y)) (hm : MutRead root Q m) (hu : root.UnfoldedPath Q) :
    m.BelowBotD D Y := by
  obtain ⟨Q', v, τ, S₁, S₂, A, hS, hanc, hst⟩ := h
  obtain ⟨R, rfl, hanc'⟩ := hanc.down_m18 ⟨S₁ ++ S₂, by rw [hS, List.append_assoc]⟩ hm hu
  refine ⟨R, v, τ, S₁, S₂, A, ?_, hanc', hst⟩
  simp only [List.append_assoc, List.append_cancel_left_eq] at hS
  simp [hS]

/-- Activated content on `Q ++ Y` below a mutable unfolded path `Q`: activated content in `m`
    (round m18). -/
theorem Value.InArlArbContent.down_m18 {root m : Value} {Q Y : PathElems}
    (h : root.InArlArbContent (Q ++ Y)) (hm : MutRead root Q m) (hu : root.UnfoldedPath Q) :
    m.InArlArbContent Y := by
  obtain ⟨Q₀, R, u, hP, hru, hu'⟩ := h
  by_cases hle : Q <+: Q₀
  · obtain ⟨R₀, rfl⟩ := hle
    refine ⟨R₀, R, u, ?_, Read.down_m18 hm.toRead hru, hu'⟩
    simpa [List.append_assoc] using hP
  · have h := (MutRead.below_m18 hm hu hru
      (List.strict_prefix_of_not_m18 ⟨.loan :: R, hP.symm⟩ hle)).1
    rcases hu' with ⟨_, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, rfl⟩
    · simp [Value.mutableSpineHead] at h
    · simp [Value.mutableSpineHead] at h

/-- A hiding fold on `Q ++ Y` below a mutable unfolded path `Q`: a hiding fold of `m`
    (round m18). -/
theorem Value.InsideFoldedHidingChainAlong.down_m18 {E : Env} {root m : Value} {Q Y : PathElems}
    {a : Lifetime} (h : root.InsideFoldedHidingChainAlong E (Q ++ Y) a)
    (hm : MutRead root Q m) (hu : root.UnfoldedPath Q) :
    m.InsideFoldedHidingChainAlong E Y a := by
  obtain ⟨Q₀, e, S, T, n, αs, τs, υs, ηs, ζ, φ, hP, hr, hη⟩ := h
  by_cases hle : Q <+: Q₀
  · obtain ⟨R₀, rfl⟩ := hle
    exact ⟨R₀, e, S, T, n, αs, τs, υs, ηs, ζ, φ, by simpa [List.append_assoc] using hP,
      Read.down_m18 hm.toRead hr, hη⟩
  · exact absurd rfl ((MutRead.below_m18 hm hu hr
      (List.strict_prefix_of_not_m18 ⟨e :: S, hP.symm⟩ hle)).2 T n αs τs υs ηs ζ φ)

/-- **A landing on `Q ++ Y`** below a mutable unfolded path `Q` on a folded spine is a landing in
    `m` (round m18). -/
theorem Value.LandedAt.down_m18 {E : Env} {root m : Value} {Q Y : PathElems} {a : Lifetime}
    (h : root.LandedAt D E (Q ++ Y) a) (hm : MutRead root Q m) (hu : root.UnfoldedPath Q)
    (hQ : root.FoldedSpineAlong Q) : m.LandedAt D E Y a := by
  rcases h with hns | hbb | harl | hfc
  · exact .inl fun hs => hns ((Value.FoldedSpineAlong.append_iff_tuD hm.toRead).mpr ⟨hQ, hs⟩)
  · exact .inr (.inl (hbb.down_m18 hm hu))
  · exact .inr (.inr (.inl (harl.down_m18 hm hu)))
  · exact .inr (.inr (.inr (hfc.down_m18 hm hu)))

/-! ### Witnesses lifted under a read path -/

/-- Deep below ⊥ in a node read on a folded spine is deep below ⊥ in the root (round m18). -/
theorem Value.BelowBotD.under_m18 {root v : Value} {R Y : PathElems} (h : v.BelowBotD D Y)
    (hr : Read root R v) (hR : root.FoldedSpineAlong R) : root.BelowBotD D (R ++ Y) := by
  obtain ⟨Q', x, τ, S₁, S₂, A, rfl, hanc, hst⟩ := h
  exact ⟨R ++ Q', x, τ, S₁, S₂, A, by simp, hanc.under_m18 hr hR, hst⟩

/-- Activated content in a read node is activated content in the root (round m18). -/
theorem Value.InArlArbContent.under_m18 {root v : Value} {R Y : PathElems}
    (h : v.InArlArbContent Y) (hr : Read root R v) : root.InArlArbContent (R ++ Y) := by
  obtain ⟨Q₀, R', u, rfl, hru, hu⟩ := h
  exact ⟨R ++ Q₀, R', u, by simp, hr.append hru, hu⟩

/-- A hiding fold in a read node is a hiding fold in the root (round m18). -/
theorem Value.InsideFoldedHidingChainAlong.under_m18 {E : Env} {root v : Value} {R Y : PathElems}
    {a : Lifetime} (h : v.InsideFoldedHidingChainAlong E Y a) (hr : Read root R v) :
    root.InsideFoldedHidingChainAlong E (R ++ Y) a := by
  obtain ⟨Q₀, e, S, T, n, αs, τs, υs, ηs, ζ, φ, rfl, hr₀, hη⟩ := h
  exact ⟨R ++ Q₀, e, S, T, n, αs, τs, υs, ηs, ζ, φ, by simp, hr.append hr₀, hη⟩

/-- **A landing in a read node is a landing in the root** (round m18): off a folded spine at `R`
    the whole subtree is off-spine. -/
theorem Value.LandedAt.under_m18 {E : Env} {root v : Value} {R Y : PathElems} {a : Lifetime}
    (h : v.LandedAt D E Y a) (hr : Read root R v) : root.LandedAt D E (R ++ Y) a := by
  by_cases hR : root.FoldedSpineAlong R
  · rcases h with hns | hbb | harl | hfc
    · exact .inl fun hs => hns ((Value.FoldedSpineAlong.append_iff_tuD hr).mp hs).2
    · exact .inr (.inl (hbb.under_m18 hr hR))
    · exact .inr (.inr (.inl (harl.under_m18 hr)))
    · exact .inr (.inr (.inr (hfc.under_m18 hr)))
  · exact .inl fun hs => hR (Value.FoldedSpineAlong.of_append_m18 hs)

/-! ### The structural walk across the inserted conditional -/

/-- The walk passes an inserted conditional node through `.ifThenElse` (round m18). -/
theorem Value.StructAtD.iteIns_nil_m18 {lt : Bool} {x m x' : Value} {τ u : BC.Ty}
    {P Y : PathElems} {sI : SymbolicId} {cI : Bool} {τI τI' : BC.Ty}
    (h : Value.StructAtD D lt x τ P u) (hP : P = [] ++ Y) (hr : Read x [] m)
    (hw : Write x [] (.ifThenElse sI cI m τI τI') x') :
    Value.StructAtD D lt x' τ ([] ++ .ifThenElse :: Y) u := by
  obtain rfl := Read.det hr (.base rfl rfl)
  rw [Write.nil_eq_tuD hw]
  simp only [List.nil_append] at hP ⊢
  subst hP
  exact .vIte h

/-- **A walk through `W` is a walk through the conditional inserted at `W`** (round m18; the
    conditional twin of `Value.StructAtD.iteIns_m18`). -/
theorem Value.StructAtD.iteIns_m18 {lt : Bool} {x : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D lt x τ P u) :
    ∀ {T Y : PathElems} {m x' : Value} {sI : SymbolicId} {cI : Bool} {τI τI' : BC.Ty},
      P = T ++ Y → Read x T m → Write x T (.ifThenElse sI cI m τI τI') x' →
      Value.StructAtD D lt x' τ (T ++ .ifThenElse :: Y) u := by
  induction h with
  | nil =>
      intro T Y m x' sI cI τI τI' hP hr hw
      cases T with
      | nil => exact Value.StructAtD.iteIns_nil_m18 .nil hP hr hw
      | cons e T => simp at hP
  | @tyIte v s τ₀ τ₁ A₀ A₁ P hlt h₀ h₁ ih₀ ih₁ =>
      intro T Y m x' sI cI τI τI' hP hr hw
      cases T with
      | nil => exact Value.StructAtD.iteIns_nil_m18 (.tyIte hlt h₀ h₁) hP hr hw
      | cons e T => exact .tyIte hlt (ih₀ hP hr hw) (ih₁ hP hr hw)
  | botBelow hlt =>
      intro T Y m x' sI cI τI τI' hP hr hw
      exact .botBelow hlt
  | tyMutLoan hlt h' ih =>
      intro T Y m x' sI cI τI τI' hP hr hw
      cases T with
      | nil => exact Value.StructAtD.iteIns_nil_m18 (.tyMutLoan hlt h') hP hr hw
      | cons e T => exact .tyMutLoan hlt (ih hP hr hw)
  | tyShrLoan hlt h' ih =>
      intro T Y m x' sI cI τI τI' hP hr hw
      cases T with
      | nil => exact Value.StructAtD.iteIns_nil_m18 (.tyShrLoan hlt h') hP hr hw
      | cons e T => exact .tyShrLoan hlt (ih hP hr hw)
  | tyMutLoanE h' ih =>
      intro T Y m x' sI cI τI τI' hP hr hw
      cases T with
      | nil => exact Value.StructAtD.iteIns_nil_m18 (.tyMutLoanE h') hP hr hw
      | cons e T => exact .tyMutLoanE (ih hP hr hw)
  | tyShrLoanE h' ih =>
      intro T Y m x' sI cI τI τI' hP hr hw
      cases T with
      | nil => exact Value.StructAtD.iteIns_nil_m18 (.tyShrLoanE h') hP hr hw
      | cons e T => exact .tyShrLoanE (ih hP hr hw)
  | tyResLoan hlt hres h' ih =>
      intro T Y m x' sI cI τI τI' hP hr hw
      cases T with
      | nil => exact Value.StructAtD.iteIns_nil_m18 (.tyResLoan hlt hres h') hP hr hw
      | cons e T =>
          exact .tyResLoan hlt
            ((Write.headKept_tuD (lt := lt) hw fun h n hn => by
              obtain rfl := Read.det hr hn
              exact h) hlt hres)
            (ih hP hr hw)
  | @resLoanCur ℓ₁ α₀ α₁ τp w vis₁ β₀ β₁ τf τs₁ α' τ_p τ_c β' τ_f u P hlt h' ih =>
      intro T Y m x' sI cI τI τI' hP hr hw
      cases T with
      | nil => exact Value.StructAtD.iteIns_nil_m18 (.resLoanCur hlt h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          exact .resLoanCur hlt (ih hP hr' hw')
  | @ite s b w τ_i_0 τ' τ₀ τ₁ u P h' ih =>
      intro T Y m x' sI cI τI τI' hP hr hw
      cases T with
      | nil => exact Value.StructAtD.iteIns_nil_m18 (.ite h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          exact .ite (ih hP hr' hw')
  | @vIte s b w τ_i_0 τ' τ u P h' ih =>
      intro T Y m x' sI cI τI τI' hP hr hw
      cases T with
      | nil => exact Value.StructAtD.iteIns_nil_m18 (.vIte h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          exact .vIte (ih hP hr' hw')
  | @vLoan v₀ w τ u P hl hsp hres h' ih =>
      intro T Y m x' sI cI τI τI' hP hr hw
      cases T with
      | nil => exact Value.StructAtD.iteIns_nil_m18 (.vLoan hl hsp hres h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          rw [hl] at hc hc₀
          cases hc
          cases hc₀
          exact .vLoan (Value.childAt_setChildTuD_self hl)
            (fun hlt => Value.foldedSpineAlong_loan_setChildTuD (hsp hlt))
            (fun h₁ => hres (Value.isLiveRes_setChildTuD.mp h₁)) (ih hP hr' hw')
  | @box w τ u P h' ih =>
      intro T Y m x' sI cI τI τI' hP hr hw
      cases T with
      | nil => exact Value.StructAtD.iteIns_nil_m18 (.box h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          exact .box (ih hP hr' hw')
  | @mutBorrow ℓ₁ α₀ α₁ τp0 τp w β τ_p τ_c u P h' ih =>
      intro T Y m x' sI cI τI τI' hP hr hw
      cases T with
      | nil => exact Value.StructAtD.iteIns_nil_m18 (.mutBorrow h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          exact .mutBorrow (ih hP hr' hw')
  | @resBorrow ℓ₁ α₀ α₁ τp0 τp w α' τ_c β τ_f u P hlt h' ih =>
      intro T Y m x' sI cI τI τI' hP hr hw
      cases T with
      | nil => exact Value.StructAtD.iteIns_nil_m18 (.resBorrow hlt h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt, Option.some.injEq] at hc hc₀
          subst hc hc₀
          exact .resBorrow hlt (ih hP hr' hw')
  | @tuple ws τs i w τ u P hwi hτ h' ih =>
      intro T Y m x' sI cI τI τI' hP hr hw
      cases T with
      | nil => exact Value.StructAtD.iteIns_nil_m18 (.tuple hwi hτ h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc hc₀
          rw [hwi] at hc hc₀
          cases hc
          cases hc₀
          exact .tuple (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwi).1) hτ
            (ih hP hr' hw')
  | @cons T₀ n cn hd τs' vs ηs ζ φ τs υs k w υ u P hwk hυ h' ih =>
      intro T Y m x' sI cI τI τI' hP hr hw
      cases T with
      | nil => exact Value.StructAtD.iteIns_nil_m18 (.cons hwk hυ h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc hc₀
          rw [hwk] at hc hc₀
          cases hc
          cases hc₀
          exact .cons (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ
            (ih hP hr' hw')
  | @variants T₀ n cn hd τs' vs ηs ζ φ τs Vv υs k w υ u P hltV hnV hwk hυ h' ih =>
      intro T Y m x' sI cI τI τI' hP hr hw
      cases T with
      | nil => exact Value.StructAtD.iteIns_nil_m18 (.variants hltV hnV hwk hυ h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc hc₀
          rw [hwk] at hc hc₀
          cases hc
          cases hc₀
          exact .variants hltV hnV (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ
            (ih hP hr' hw')
  | @vField T₀ n τsF vs VF τF k w υ u P hltV hwk hυ h' ih =>
      intro T Y m x' sI cI τI τI' hP hr hw
      cases T with
      | nil => exact Value.StructAtD.iteIns_nil_m18 (.vField hltV hwk hυ h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc hc₀
          rw [hwk] at hc hc₀
          cases hc
          cases hc₀
          exact .vField hltV (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hυ
            (ih hP hr' hw')
  | @adt T₀ n cn hd τs' vs ηs ζ φ T_d αsT τsT k w τ u P hT hwk hτ h' ih =>
      intro T Y m x' sI cI τI τI' hP hr hw
      cases T with
      | nil => exact Value.StructAtD.iteIns_nil_m18 (.adt hT hwk hτ h') hP hr hw
      | cons e T =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, hP⟩ := hP
          obtain ⟨c, c', hc, hw', rfl⟩ := Write.cons_tuD hw
          obtain ⟨c₀, hc₀, hr'⟩ := Read.cons_iff.mp hr
          simp only [Value.childAt] at hc hc₀
          rw [hwk] at hc hc₀
          cases hc
          cases hc₀
          exact .adt hT (List.getElem?_set_self (List.getElem?_eq_some_iff.mp hwk).1) hτ
            (ih hP hr' hw')

/-! ### The inserted conditional -/

/-- A conditional is no landing subject at its head (round m18). -/
theorem Value.ite_not_landSubjectAt_nil_m18 {s : SymbolicId} {c : Bool} {m : Value}
    {τ τ' : BC.Ty} {a : Lifetime} : ¬ (Value.ifThenElse s c m τ τ').LandSubjectAt [] a := by
  intro hx
  rcases Value.LandSubjectAt.nil_cases hx with ⟨_, _, _, _, _, h⟩ | ⟨_, _, _, _, h⟩ |
      ⟨_, _, _, _, _, _, _, _, _, _, h⟩ | h
  · cases h
  · cases h
  · cases h
  · simp [Value.SoftNode] at h

/-- The node below a conditional through `.ifThenElse` is its payload (round m18). -/
theorem Read.ite_m18 {s : SymbolicId} {c : Bool} {m : Value} {τ τ' : BC.Ty} :
    Read (Value.ifThenElse s c m τ τ') [.ifThenElse] m :=
  Read.cons_iff.mpr ⟨m, rfl, .base rfl rfl⟩

/-- A read below the inserted conditional enters it through `.ifThenElse` (round m18). -/
theorem Read.iteBack_m18 {s : SymbolicId} {c : Bool} {m n : Value} {τ τ' : BC.Ty}
    {X : PathElems} (h : Read (Value.ifThenElse s c m τ τ') X n) :
    X = [] ∨ ∃ Y, X = .ifThenElse :: Y ∧ Read m Y n := by
  cases X with
  | nil => exact .inl rfl
  | cons e Y =>
      obtain ⟨c', hc, hY⟩ := Read.cons_iff.mp h
      cases e with
      | ifThenElse =>
          simp only [Value.childAt, Option.some.injEq] at hc
          subst hc
          exact .inr ⟨Y, rfl, hY⟩
      | var | deref | loan | cycle | bot | field => simp [Value.childAt] at hc

/-- **A landing subject below the inserted conditional is one of its payload** (round m18). -/
theorem Value.LandSubjectAt.iteBack_m18 {root new m : Value} {Q X : PathElems} {s : SymbolicId}
    {c : Bool} {τ τ' : BC.Ty} {a : Lifetime} (hw : Write root Q (.ifThenElse s c m τ τ') new)
    (h : new.LandSubjectAt (Q ++ X) a) : ∃ Y, X = .ifThenElse :: Y ∧ m.LandSubjectAt Y a := by
  obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD h
  rcases Read.iteBack_m18 (Read.down_m18 hw.readback hrn) with rfl | ⟨Y, rfl, hY⟩
  · cases Read.det (Read.down_m18 hw.readback hrn) (.base rfl rfl)
    exact absurd hn Value.ite_not_landSubjectAt_nil_m18
  · exact ⟨Y, rfl, Value.LandSubjectAt.of_read_tuD hY hn⟩

/-- A path is no strict extension of itself (round m18). -/
theorem PathElems.ne_append_cons_m18 (Q : PathElems) (e : PathElem) (Y : PathElems) :
    Q ≠ Q ++ e :: Y := fun he => by
  have := congrArg List.length he
  simp at this

/-- The folded spine down to the written node is kept (round m18). -/
theorem Value.FoldedSpineAlong.writeAt_iff_m18 {root new x old : Value} {Q : PathElems}
    (hr : Read root Q old) (hw : Write root Q x new) :
    new.FoldedSpineAlong Q ↔ root.FoldedSpineAlong Q :=
  ⟨fun h => Value.FoldedSpineAlong.write_tuD h (Write.reverse_tuD hw hr)
      (PathElems.ne_append_cons_m18 Q),
    fun h => Value.FoldedSpineAlong.write_tuD h hw (PathElems.ne_append_cons_m18 Q)⟩

/-- **A landing of the payload's subject, lifted under the inserted conditional** (round m18): a
    subject of `root` at `Q ++ Y`, `Q` a mutable unfolded path reading `m`, landed there, is landed
    at `Q ++ .ifThenElse :: Y` once `m` is wrapped in a conditional. -/
theorem Value.LandedAt.iteIns_m18 {E E' : Env} {root new m : Value} {Q Y : PathElems}
    {s : SymbolicId} {c : Bool} {τ τ' : BC.Ty} {a : Lifetime} (hm : MutRead root Q m)
    (hu : root.UnfoldedPath Q) (hw : Write root Q (.ifThenElse s c m τ τ') new)
    (h : root.LandedAt D E (Q ++ Y) a) (hC : ∀ a, Env.chain E a ⊆ Env.chain E' a) :
    new.LandedAt D E' (Q ++ .ifThenElse :: Y) a := by
  by_cases hQ : root.FoldedSpineAlong Q
  · have hm' := (h.down_m18 hm hu hQ).of_chain_m18 (hC a)
    have hr' : Read new (Q ++ [.ifThenElse]) m := hw.readback.append Read.ite_m18
    simpa [List.append_assoc] using hm'.under_m18 hr'
  · refine .inl fun hs => hQ ?_
    exact (Value.FoldedSpineAlong.writeAt_iff_m18 hm.toRead hw).mp
      (Value.FoldedSpineAlong.of_append_m18 hs)

/-! ### The environment kits -/

/-- **`loans_landed` across Reorg-AddIfThenElse** (round m18): the value `m` read at a mutable
    unfolded path `Q` of any binding wrapped in a conditional. A subject below the conditional is
    one of `m` (`Value.LandSubjectAt.iteBack_m18`), landed relative to it and lifted back
    (`Value.LandedAt.iteIns_m18`); any other subject is off the written slot
    (`Value.LandedAt.write_tuD`). -/
theorem Env.LoansLanded.iteIns_m18 {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {root new m : Value} {Q : PathElems} {s : SymbolicId} {c : Bool} {τ τ' : BC.Ty}
    (h : Env.LoansLanded D Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : MutRead root Q m) (hu : root.UnfoldedPath Q)
    (hw : Write root Q (.ifThenElse s c m τ τ') new)
    (hH : ∀ a, a ∈ (Ω.update i new).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i new).anchors ↔ p ∈ Ω.anchors) :
    Env.LoansLanded D Γ (Ω.update i new) := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i new) a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  have hr := hm.toRead
  intro j x' r P α₀ hb hlP hc
  have hc₀ : α₀ ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ α₀ ∉ Γ.frozen) := by
    rcases hc with hc | ⟨hj, hf⟩
    · exact .inl ((hH α₀).mp hc)
    · exact .inr ⟨hcur ▸ hj, hf⟩
  by_cases hji : j = i
  · subst hji
    rw [hbind, List.getElem?_set_self hlt] at hb
    obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
    subst hb'
    by_cases hQP : Q <+: P
    · obtain ⟨X, rfl⟩ := hQP
      obtain ⟨Y, rfl, hY⟩ := Value.LandSubjectAt.iteBack_m18 hw hlP
      obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hY
      exact Value.LandedAt.iteIns_m18 hm hu hw
        (h j x' root (Q ++ Y) α₀ hget (Value.LandSubjectAt.of_read_tuD (hr.append hrn) hn) hc₀) hC
    · have hl₀ : root.LandSubjectAt P α₀ :=
        Value.LandSubjectAt.write_tuD hlP (Write.reverse_tuD hw hr) hQP
      exact ((h j x' root P α₀ hget hl₀ hc₀).writeH_m18 hw hr hQP id).of_chain_m18 (hC α₀)
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r P α₀ hb hlP hc₀).of_chain_m18 (hC α₀)

/-- A mutable read splits at any prefix (round m18; a public copy of `MoveReloc`'s private
    `MutRead.split`). -/
theorem MutRead.split_m18 {v₀ v₂ : Value} {P₀ P₁ : PathElems}
    (h : MutRead v₀ (P₀ ++ P₁) v₂) :
    ∃ v₁, MutRead v₀ P₀ v₁ ∧ MutRead v₁ P₁ v₂ := by
  induction P₀ generalizing v₀ with
  | nil => exact ⟨v₀, .base rfl rfl, h⟩
  | cons e P ih =>
      cases h with
      | base hP hv => simp at hP
      | derefBox hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .derefBox hv rfl hleft, hright⟩
      | derefMutBorrow hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .derefMutBorrow hv rfl hleft, hright⟩
      | fakeMutLoan hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .fakeMutLoan hv rfl hleft, hright⟩
      | resLoan hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .resLoan hv rfl hleft, hright⟩
      | virtualBottom hv hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .virtualBottom hv rfl hleft, hright⟩
      | fieldTuple hv hlookup hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .fieldTuple hv hlookup rfl hleft, hright⟩

      | fieldAdt hv hlookup hP hinner =>
          injection hP with he hrest
          subst he
          subst hrest
          obtain ⟨v₁, hleft, hright⟩ := ih hinner
          exact ⟨v₁, .fieldAdt hv hlookup rfl hleft, hright⟩

/-- An unfolded path stays unfolded from any node it reads (round m18). -/
theorem Value.UnfoldedPath.drop_m18 : ∀ {A B : PathElems} {v w : Value},
    v.UnfoldedPath (A ++ B) → Read v A w → w.UnfoldedPath B
  | [], B, v, w, h, hr => by
      cases Read.det hr (.base rfl rfl)
      simpa using h
  | e :: A, B, v, w, h, hr => by
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      exact Value.UnfoldedPath.drop_m18 (Value.UnfoldedPath.tail (by simpa using h) hc) hrc

/-- **`promise_landed`'s conclusion for a subject below a conditional inserted in the borrow's
    content** at a mutable unfolded path `Z` of the content (round m18): the promise's walk
    passes the conditional (`Value.StructAtD.iteIns_m18`), the other witnesses lie below `Z`. -/
theorem Value.PromiseLanded.iteInsContent_m18 {E E' : Env} {root root' w₀ w m : Value}
    {S Z Y : PathElems} {s : SymbolicId} {c : Bool} {τ τ' τ_p : BC.Ty} {a : Lifetime}
    (h : Value.PromiseLanded D E root S w₀ τ_p (Z ++ Y) a)
    (hm : MutRead w₀ Z m) (hu : w₀.UnfoldedPath Z) (hw : Write w₀ Z (.ifThenElse s c m τ τ') w)
    (hroot : root.InsideFoldedHidingChainAlong E (S ++ .deref :: (Z ++ Y)) a →
      root'.InsideFoldedHidingChainAlong E' (S ++ .deref :: (Z ++ .ifThenElse :: Y)) a) :
    Value.PromiseLanded D E' root' S w τ_p (Z ++ .ifThenElse :: Y) a := by
  have hrm := hm.toRead
  have hr' : Read w (Z ++ [.ifThenElse]) m := hw.readback.append Read.ite_m18
  have hFS : w.FoldedSpineAlong (Z ++ [.ifThenElse]) ↔ w₀.FoldedSpineAlong Z := by
    rw [Value.FoldedSpineAlong.append_iff_tuD hw.readback,
      Value.FoldedSpineAlong.writeAt_iff_m18 hrm hw]
    simp [Value.FoldedSpineAlong]
  rcases h with ⟨S₁, S₂, B, hX, hst⟩ | hns | hbb | harl | hfc
  · by_cases hZS : Z <+: S₁
    · obtain ⟨R, rfl⟩ := hZS
      refine .inl ⟨Z ++ .ifThenElse :: R, S₂, B, ?_, hst.iteIns_m18 rfl hrm hw⟩
      simp only [List.append_assoc, List.append_cancel_left_eq] at hX
      simp [hX]
    · obtain ⟨e, R, hZ⟩ := List.strict_prefix_of_not_m18 ⟨S₂, hX.symm⟩ hZS
      refine .inl ⟨S₁, e :: R ++ .ifThenElse :: Y, B, by rw [hZ]; simp, hst.write_tuD hw ?_ ?_ ?_⟩
      · intro e' Y' he'
        rw [hZ] at he'
        have := congrArg List.length he'
        simp at this
      · intro he'
        rw [hZ] at he'
        have := congrArg List.length he'
        simp at this
      · intro _ hx n hn
        rw [Read.det hn hrm]
        exact hx
  · refine .inr (.inl fun hs => hns ?_)
    have h₁ := (Value.FoldedSpineAlong.append_iff_tuD hr').mp (by simpa [List.append_assoc] using hs)
    exact (Value.FoldedSpineAlong.append_iff_tuD hrm).mpr ⟨hFS.mp h₁.1, h₁.2⟩
  · by_cases hZ : w₀.FoldedSpineAlong Z
    · refine .inr (.inr (.inl ?_))
      simpa [List.append_assoc] using (hbb.down_m18 hm hu).under_m18 hr' (hFS.mpr hZ)
    · exact .inr (.inl fun hs => hZ (hFS.mp (Value.FoldedSpineAlong.of_append_m18
        (by simpa [List.append_assoc] using hs))))
  · refine .inr (.inr (.inr (.inl ?_)))
    simpa [List.append_assoc] using (harl.down_m18 hm hu).under_m18 hr'
  · exact .inr (.inr (.inr (.inr (hroot hfc))))

/-- `Value.PromiseLanded.writeContentNH_m13` for a written node holding a live reservation only
    when the old one does (round m18). -/
theorem Value.PromiseLanded.writeContentH_m18 {E E' : Env} {root root' w w' x u : Value}
    {S Z X : PathElems} {τ_p : BC.Ty} {a : Lifetime}
    (h : Value.PromiseLanded D E root S w τ_p X a) (hw : Write w Z x w') (hr : Read w Z u)
    (hZ : ¬ Z <+: X) (hxH : x.HoldsLiveRes → u.HoldsLiveRes)
    (hroot : root.InsideFoldedHidingChainAlong E (S ++ .deref :: X) a →
      root'.InsideFoldedHidingChainAlong E' (S ++ .deref :: X) a) :
    Value.PromiseLanded D E' root' S w' τ_p X a := by
  rcases h with ⟨S₁, S₂, B, rfl, hst⟩ | hns | hbb | harl | hfc
  · exact .inl ⟨S₁, S₂, B, rfl, hst.write_tuD hw
      (fun e Y he => hZ ⟨e :: Y ++ S₂, by rw [he]; simp⟩)
      (fun he => absurd ⟨S₂, by rw [← he]⟩ hZ)
      (fun _ hx n hn => by
        rw [Read.det hn hr]
        exact hxH hx)⟩
  · exact .inr (.inl fun hs => hns (Value.FoldedSpineAlong.write_tuD hs
      (Write.reverse_tuD hw hr) fun e Y he => hZ ⟨e :: Y, he.symm⟩))
  · exact .inr (.inr (.inl (hbb.write_tuD hw hZ fun hx n hn => by
      rw [Read.det hn hr]
      exact hxH hx)))
  · exact .inr (.inr (.inr (.inl (harl.write_tuD hw hZ))))
  · exact .inr (.inr (.inr (.inr (hroot hfc))))

/-- The content of a mutable borrow on a mutable path is read mutably from there (round m18). -/
theorem MutRead.derefMutBorrow_m18 {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w₀ m : Value} {Z : PathElems}
    (h : MutRead (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) (.deref :: Z) m) : MutRead w₀ Z m := by
  cases h with
  | base hP _ => simp at hP
  | derefMutBorrow hv hP hinner =>
      cases hv
      cases hP
      exact hinner
  | derefBox hv => cases hv
  | fakeMutLoan hv => cases hv
  | resLoan hv => cases hv
  | virtualBottom hv => cases hv
  | fieldTuple hv => cases hv
  | fieldAdt hv => cases hv

/-- **`promise_landed` across Reorg-AddIfThenElse** (round m18), at any binding: a borrow below the
    conditional is one of `m`, its witnesses below the mutable unfolded path; a borrow above it has
    the conditional inserted in its content (`Value.PromiseLanded.iteInsContent_m18` for a subject
    below the conditional, `Value.PromiseLanded.writeContentH_m18` otherwise); a borrow off the slot
    is the old one. -/
theorem Env.PromiseLandedInv.iteIns_m18 {Γ : BC.LftCtx} {Ω : Env} {i : Nat} {b : Binder}
    {root new m : Value} {Q : PathElems} {s : SymbolicId} {c : Bool} {τ τ' : BC.Ty}
    (h : Env.PromiseLandedInv D Γ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hm : MutRead root Q m) (hu : root.UnfoldedPath Q)
    (hw : Write root Q (.ifThenElse s c m τ τ') new)
    (hH : ∀ a, a ∈ (Ω.update i new).hidden ↔ a ∈ Ω.hidden)
    (hA : ∀ p, p ∈ (Ω.update i new).anchors ↔ p ∈ Ω.anchors) :
    Env.PromiseLandedInv D Γ (Ω.update i new) := by
  have hC : ∀ a, Env.chain Ω a ⊆ Env.chain (Ω.update i new) a := fun a =>
    (Env.chain_congr_perm hH hA a).symm.subset
  have hbind := Env.bindings_update Ω i new hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  have hcur := Env.curFrame_bindings_length_update Ω i new
  have hr := hm.toRead
  have hr' : Read new (Q ++ [.ifThenElse]) m := hw.readback.append Read.ite_m18
  have hxH : (Value.ifThenElse s c m τ τ').HoldsLiveRes → m.HoldsLiveRes := id
  intro j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hsub hexp hlX ha
  have hsub₀ : Env.PromiseSubject Γ Ω j α₀ α := by
    rcases hsub with (hh₀ | ⟨c', hc', hch⟩) | ⟨hj, h'⟩
    · exact .inl (.inl ((hH _).mp hh₀))
    · exact .inl (.inr ⟨c', hc', (hH _).mp hch⟩)
    · exact .inr ⟨hcur ▸ hj, h'⟩
  have ha₀ : a ∈ Ω.hidden ∨ (Ω.curFrame.bindings.length ≤ j ∧ a ∉ Γ.frozen) := by
    rcases ha with ha | ⟨hj, hf⟩
    · exact .inl ((hH _).mp ha)
    · exact .inr ⟨hcur ▸ hj, hf⟩
  by_cases hji : j ≠ i
  · rw [hbind, List.getElem?_set_ne (Ne.symm hji)] at hb
    exact (h j x' r S ℓ α₀ α τ_p_0 τ_p w X a hb hrS hsub₀ hexp hlX ha₀).of_chain (hC a)
  obtain rfl : j = i := Classical.byContradiction hji
  rw [hbind, List.getElem?_set_self hlt] at hb
  obtain ⟨hb', rfl⟩ := Prod.mk.inj (Option.some.inj hb)
  subst hb'
  by_cases hQS : Q <+: S
  · -- below the conditional: a borrow of `m`
    obtain ⟨X₀, rfl⟩ := hQS
    have hite := Read.down_m18 hw.readback hrS
    rcases Read.iteBack_m18 hite with rfl | ⟨S₀, rfl, hS₀⟩
    · cases Read.det hite (.base rfl rfl)
    have hexp₀ : root.ExposedMB D (Q ++ S₀) := by
      have hF : new.FoldedSpineAlong (Q ++ [.ifThenElse]) :=
        Value.FoldedSpineAlong.of_append_m18 (by simpa [List.append_assoc] using hexp.1)
      refine ⟨?_, fun hbb => hexp.2.1 ?_, fun harl => hexp.2.2 ?_⟩
      · have h₁ := (Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hexp.1
        exact (Value.FoldedSpineAlong.append_iff_tuD hr).mpr
          ⟨(Value.FoldedSpineAlong.writeAt_iff_m18 hr hw).mp h₁.1,
            by simpa [Value.FoldedSpineAlong] using h₁.2⟩
      · simpa [List.append_assoc] using (hbb.down_m18 hm hu).under_m18 hr' hF
      · simpa [List.append_assoc] using (harl.down_m18 hm hu).under_m18 hr'
    have hp := h j x' root (Q ++ S₀) ℓ α₀ α τ_p_0 τ_p w X a hget (hr.append hS₀) hsub₀ hexp₀ hlX
      ha₀
    refine (?_ : Value.PromiseLanded D Ω new (Q ++ .ifThenElse :: S₀) w τ_p X a).of_chain (hC a)
    rcases hp with hp | hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr (.inl hp)))
    · refine .inr (.inr (.inr (.inr ?_)))
      have hd := Value.InsideFoldedHidingChainAlong.down_m18 (Y := S₀ ++ .deref :: X)
        (by simpa [List.append_assoc] using hp) hm hu
      simpa [List.append_assoc] using hd.under_m18 hr'
  by_cases hSQ : S <+: Q
  · -- strictly above the conditional: the conditional inserted in the borrow's content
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
    have hmZ : MutRead w₀ Z' m := by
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
    by_cases hZX : Z' <+: X
    · obtain ⟨X', rfl⟩ := hZX
      obtain ⟨Y, rfl, hY⟩ := Value.LandSubjectAt.iteBack_m18 hwZ hlX
      obtain ⟨n, hrn, hn⟩ := Value.LandSubjectAt.split_tuD hY
      have hp := h j x' root S ℓ α₀ α τ_p_0 τ_p w₀ (Z' ++ Y) a hget hr₁ hsub₀ hexp₀
        (Value.LandSubjectAt.of_read_tuD (hrold'.append hrn) hn) ha₀
      refine (hp.iteInsContent_m18 hmZ huZ hwZ fun hfc => ?_).of_chain (hC a)
      have hd := Value.InsideFoldedHidingChainAlong.down_m18 (Q := S ++ .deref :: Z') (Y := Y)
        (by simpa [List.append_assoc] using hfc) hm hu
      simpa [List.append_assoc] using hd.under_m18 hr'
    · have hl₀ : w₀.LandSubjectAt X a :=
        Value.LandSubjectAt.write_tuD hlX (Write.reverse_tuD hwZ hrold') hZX
      have hp := h j x' root S ℓ α₀ α τ_p_0 τ_p w₀ X a hget hr₁ hsub₀ hexp₀ hl₀ ha₀
      refine (hp.writeContentH_m18 hwZ hrold' hZX id fun hfc => hfc.write_tuD hw ?_).of_chain
        (hC a)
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
    have hp := h j x' root S ℓ α₀ α τ_p_0 τ_p w X a hget hrn' hsub₀ hexp₀ hlX ha₀
    refine (?_ : Value.PromiseLanded D Ω new S w τ_p X a).of_chain (hC a)
    rcases hp with hp | hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr (.inl hp)))
    · exact .inr (.inr (.inr (.inr (hp.write_tuD hw (hoff _)))))

end BorrowCheck.LLBCA

end
