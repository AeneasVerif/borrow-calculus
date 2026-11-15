module

public import BorrowCheck.LLBCA.Proofs.Sim.Call.Frame.P3DResidue
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.WriteLandingKit

@[expose] public section

/-! # P3D, the value-level transports across a write (proof layer)

Round 35 (`reports/bc3-w1-r35.md`), design R27.36 §2.4 and §4. The deep crossability
(`Value.CrossableD`) and the landing (`Value.LandedAt`) of `Environment/DeepBot.lean` read a
value along a few paths only: a typing anchor's position and the structural walk
(`Value.StructAtD`) from it. A write elsewhere keeps them.

* `Value.setChildTuD`, `Write.cons_tuD`: a write below a node is a write in one child, the node
  otherwise kept; `Write.reverse_tuD`: a write is undone by writing the old node back.
* `Value.StructAtD.write_tuD`, `Value.FoldedSpineAlong.write_tuD`, `Value.TypeAnchor.write_tuD`,
  `Value.BelowBotD.write_tuD`, `Value.InArlArbContent.write_tuD`: the walk, the spines, the
  anchors, the deep ⊥ and the activated contents are kept by a write that is not strictly above
  (resp. not above) the positions they read. -/

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- **A typing anchor is kept by any write not above it**: `Value.TypeAnchor.write_tuD` when the
    written node holds a live reservation only if the replaced one does, the open obligation
    `Env.P3DTransportOpen.anchorHolder` otherwise (F2′ under fix T). -/
theorem Value.TypeAnchor.write_res_tuD {root root' x n v : Value} {W Q : PathElems}
    {τ : BC.Ty} (h : root.TypeAnchor D Q v τ) (hw : Write root W x root') (hr : Read root W n)
    (hW : ¬ W <+: Q) :
    ∃ v', root'.TypeAnchor D Q v' τ ∧ (v' = v ∨ ∃ Z, W = Q ++ Z ∧ Z ≠ [] ∧ Write v Z x v') := by
  by_cases hxn : x.HoldsLiveRes → n.HoldsLiveRes
  · exact h.write_tuD hw hW fun hx m hm => Read.det hr hm ▸ hxn hx
  · have hx : x.HoldsLiveRes := Classical.byContradiction fun h' => hxn fun h'' => absurd h'' h'
    exact Env.P3DTransportOpen.residue_TODO
      (.anchorHolder h hw hr hW hx fun hn => hxn fun _ => hn)

/-- **Deep below ⊥ is kept by any write not above the path**: `Value.BelowBotD.write_tuD` when the
    written node holds a live reservation only if the replaced one does, the open obligation
    `Env.P3DTransportOpen.writeHolder` otherwise (fix T). -/
theorem Value.BelowBotD.write_res_tuD {root root' x n : Value} {W S : PathElems}
    (h : root.BelowBotD D S) (hw : Write root W x root') (hr : Read root W n) (hW : ¬ W <+: S) :
    root'.BelowBotD D S := by
  by_cases hxn : x.HoldsLiveRes → n.HoldsLiveRes
  · exact h.write_tuD hw hW fun hx m hm => Read.det hr hm ▸ hxn hx
  · have hx : x.HoldsLiveRes := Classical.byContradiction fun h' => hxn fun h'' => absurd h'' h'
    exact Env.P3DTransportOpen.residue_TODO
      (.writeHolder h hw hr hW hx fun hn => hxn fun _ => hn)

/-- **Landing is kept by a write not above the path** (`hr`: the replaced node). -/
theorem Value.LandedAt.write_tuD {E : Env} {root root' x u : Value} {W P : PathElems}
    {α₀ : Lifetime} (h : root.LandedAt D E P α₀) (hw : Write root W x root') (hr : Read root W u)
    (hW : ¬ W <+: P) : root'.LandedAt D E P α₀ := by
  rcases h with hns | hbb | harl | hfc
  · exact .inl fun hs' => hns (Value.FoldedSpineAlong.write_tuD hs' (Write.reverse_tuD hw hr)
      fun e Y he => hW ⟨e :: Y, he.symm⟩)
  · exact .inr (.inl (hbb.write_res_tuD hw hr hW))
  · exact .inr (.inr (.inl (harl.write_tuD hw hW)))
  · exact .inr (.inr (.inr (hfc.write_tuD hw hW)))

/-- **The walk reads the node at each position it passes**: a walk through `A ++ B` continues
    from the node at `A` along `B`. -/
theorem Value.StructAtD.split_tuD {lt : Bool} {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D lt v τ P u) :
    ∀ {A B : PathElems} {n : Value}, P = A ++ B → Read v A n →
      ∃ τ', Value.StructAtD D lt n τ' B u := by
  induction h with
  | nil =>
      intro A B n hP hr
      obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hP.symm
      obtain rfl := Read.det hr (.base rfl rfl)
      exact ⟨_, .nil⟩
  | tyIte _ _ _ _ ih₀ _ => exact fun hP hr => ih₀ hP hr
  | botBelow hlt => exact fun _ _ => ⟨_, .botBelow hlt⟩
  | tyMutLoan _ _ ih => exact fun hP hr => ih hP hr
  | tyShrLoan _ _ ih => exact fun hP hr => ih hP hr
  | tyMutLoanE _ ih => exact fun hP hr => ih hP hr
  | tyShrLoanE _ ih => exact fun hP hr => ih hP hr
  | tyResLoan _ _ _ ih => exact fun hP hr => ih hP hr
  | resLoanCur hlt h' ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .resLoanCur (α' := none) (τ_p := u) (β' := none) (τ_f := u) hlt h'⟩
      | cons a A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact ih rfl (Read.after_child hr rfl)
  | resBorrow hlt h' ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .resBorrow (α' := none) (β := none) (τ_f := u) hlt h'⟩
      | cons a A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact ih rfl (Read.after_child hr rfl)
  | ite h' ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .ite h'⟩
      | cons a A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact ih rfl (Read.after_child hr rfl)
  | vIte h' ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .vIte h'⟩
      | cons a A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact ih rfl (Read.after_child hr rfl)
  | vLoan hc hsp hres h' ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .vLoan hc hsp hres h'⟩
      | cons a A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact ih rfl (Read.after_child hr hc)
  | box h' ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .box h'⟩
      | cons a A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact ih rfl (Read.after_child hr rfl)
  | mutBorrow h' ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .mutBorrow (β := none) (τ_p := u) h'⟩
      | cons a A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact ih rfl (Read.after_child hr rfl)
  | tuple hw hτ h' ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .tuple hw hτ h'⟩
      | cons a A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact ih rfl (Read.after_child hr hw)
  | cons hw hυ h' ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .cons (τs := []) hw hυ h'⟩
      | cons a A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact ih rfl (Read.after_child hr hw)
  | adt hT hw hτ h' ih =>
      intro A B n hP hr
      cases A with
      | nil =>
          obtain rfl := Read.det hr (.base rfl rfl)
          simp only [List.nil_append] at hP
          subst hP
          exact ⟨_, .adt hT hw hτ h'⟩
      | cons a A =>
          simp only [List.cons_append, List.cons.injEq] at hP
          obtain ⟨rfl, rfl⟩ := hP
          exact ih rfl (Read.after_child hr hw)

/-! ### Crossability across a write -/

/-- **Crossability pulls back across a write** (`hr`: the replaced node), unless the write is at or
    above the witness's anchor, or strictly inside its crossing walk (the second disjunct, which
    the caller excludes from the shape of the new node). The crossed borrow is read before the
    write with the same head. (Fix T: the anchor's not-below-⊥ is pulled back when the written
    node holds a live reservation only if the replaced one does, `hxH`.) -/
theorem Value.CrossableD.write_back_tuD {root root' x u : Value} {W S : PathElems}
    (hw : Write root W x root') (hr : Read root W u) (hc : root'.CrossableD D S)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hm : Read root' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hxH : x.HoldsLiveRes → u.HoldsLiveRes := by intro h; simp [Value.HoldsLiveRes] at h) :
    (root.CrossableD D S ∧ ∃ w₀, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀)) ∨
    ∃ (Q : PathElems) (v : Value) (τ : BC.Ty) (R P₂ : PathElems) (A : BC.Ty),
      S = Q ++ R ∧ root'.TypeAnchor D Q v τ ∧
      Value.StructAtD D false v τ (R ++ .deref :: P₂) (.bot A) ∧
      (W <+: Q ∨ ∃ Z e Y, W = Q ++ Z ∧ R ++ .deref :: P₂ = Z ++ e :: Y) := by
  obtain ⟨Q, v, τ, R, P₂, A, rfl, hanc, hnd, hst⟩ := hc
  by_cases hbad : W <+: Q ∨ ∃ Z e Y, W = Q ++ Z ∧ R ++ .deref :: P₂ = Z ++ e :: Y
  · exact .inr ⟨Q, v, τ, R, P₂, A, rfl, hanc, hst, hbad⟩
  have hWQ : ¬ W <+: Q := fun h => hbad (.inl h)
  have hin : ¬ ∃ Z e Y, W = Q ++ Z ∧ R ++ .deref :: P₂ = Z ++ e :: Y := fun h => hbad (.inr h)
  refine .inl ?_
  have hwr := Write.reverse_tuD hw hr
  obtain ⟨v₀, hanc₀, hv₀⟩ := hanc.write_res_tuD hwr hw.readback hWQ
  have hst₀ : Value.StructAtD D false v₀ τ (R ++ .deref :: P₂) (.bot A) := by
    rcases hv₀ with rfl | ⟨Z, hWZ, -, hwZ⟩
    · exact hst
    · exact hst.write_tuD hwZ (fun e Y he => hin ⟨Z, e, Y, hWZ, he⟩)
        (fun _ _ _ => Value.HeadKeptTuD.crossing _ _) (fun hl => absurd hl Bool.false_ne_true)
  have hnd₀ : ¬ root.BelowBotD D Q := fun hb =>
    hnd (hb.write_tuD hw hWQ fun hx n hn => Read.det hr hn ▸ hxH hx)
  have hWS : ¬ W <+: Q ++ R := by
    intro h'
    obtain ⟨Z, rfl, ⟨T, rfl⟩, -⟩ := List.prefix_append_cases_tuD h' hWQ
    cases T with
    | nil => exact hin ⟨Z, .deref, P₂, rfl, by simp⟩
    | cons t T => exact hin ⟨Z, t, T ++ .deref :: P₂, rfl, by simp⟩
  obtain ⟨n', hrn', hn'⟩ := Write.read_not_below_tuD hwr hm hWS
  refine ⟨⟨Q, v₀, τ, R, P₂, A, rfl, hanc₀, hnd₀, hst₀⟩, ?_⟩
  rcases hn' with rfl | ⟨Z, -, hZ, hwZ⟩
  · exact ⟨w, hrn'⟩
  · obtain ⟨w₀, rfl⟩ := Write.mutBorrow_fwd_tuD hwZ hZ
    exact ⟨w₀, hrn'⟩

/-! ### Writes of a dead-end node

A *dead end* is a node that no folded spine and no crossing walk passes (`hxS`, `hxW`): a `⊥`, a
killed or pinned borrow, a loan. Then no typing anchor lies strictly below it either. -/

/-- No folded spine enters a `⊥` value node. -/
theorem Value.not_foldedSpineAlong_bot_tuD {v : Value} {Y : PathElems} :
    ¬ v.FoldedSpineAlong (.bot :: Y) := by
  intro h
  obtain ⟨hs, -⟩ := Value.foldedSpineAlong_cons_iff.mp h
  cases v with
  | resLoan res => cases res with | false | true => simp [Value.FoldedSpineAlong] at hs
  | bot o τ => cases o with | none | some => simp [Value.FoldedSpineAlong] at hs
  | shrLoan vis => cases vis with | false | true => simp [Value.FoldedSpineAlong] at hs
  | lit | var | tuple | mutLoan | mutBorrow | deadMutBorrow | cyclicMutLoan | cyclicMutBorrow
  | pinnedMutBorrow | virtualMutLoan | fakeMutLoan | shrBorrow | deadShrBorrow | resBorrow
  | activatedResBorrow | cyclicResBorrow | activatedResLoan | cyclicResLoan | box | adt
  | fnPtr | ifThenElse => simp [Value.FoldedSpineAlong] at hs

/-- A folded spine has no `.bot` step. -/
theorem Value.FoldedSpineAlong.bot_not_mem_tuD : ∀ {P : PathElems} {v : Value},
    v.FoldedSpineAlong P → PathElem.bot ∉ P
  | [], _, _ => List.not_mem_nil
  | e :: P, v, h => by
      obtain ⟨hs, c, -, hP⟩ := Value.foldedSpineAlong_cons_iff.mp h
      have he : e ≠ .bot := by
        rintro rfl
        exact Value.not_foldedSpineAlong_bot_tuD (Y := []) hs
      simp only [List.mem_cons, not_or]
      exact ⟨Ne.symm he, Value.FoldedSpineAlong.bot_not_mem_tuD hP⟩

/-- No folded spine passes a node whose children are all entered by `.bot`. -/
theorem Value.not_foldedSpineAlong_of_childAt_tuD {x : Value}
    (hxc : ∀ e c, x.childAt e = some c → e = .bot) {e : PathElem} {Y : PathElems} :
    ¬ x.FoldedSpineAlong (e :: Y) := by
  intro h
  obtain ⟨-, c, hc, -⟩ := Value.foldedSpineAlong_cons_iff.mp h
  obtain rfl := hxc e c hc
  exact Value.not_foldedSpineAlong_bot_tuD h

/-- A crossing walk at a node whose children are all entered by `.bot` does not leave it (its
    type-only steps keep the node). -/
theorem Value.StructAtD.nil_of_childAt_tuD {x : Value}
    (hxc : ∀ e c, x.childAt e = some c → e = .bot) {v : Value} {τ u : BC.Ty} {P : PathElems}
    (h : Value.StructAtD D false v τ P u) (hv : v = x) : P = [] := by
  induction h with
  | nil => rfl
  | tyIte hlt => exact absurd hlt Bool.false_ne_true
  | botBelow hlt => exact absurd hlt Bool.false_ne_true
  | tyMutLoan hlt => exact absurd hlt Bool.false_ne_true
  | tyShrLoan hlt => exact absurd hlt Bool.false_ne_true
  | tyMutLoanE _ ih => exact ih hv
  | tyShrLoanE _ ih => exact ih hv
  | tyResLoan hlt => exact absurd hlt Bool.false_ne_true
  | resLoanCur hlt => exact absurd hlt Bool.false_ne_true
  | resBorrow hlt => exact absurd hlt Bool.false_ne_true
  | ite =>
      subst hv
      exact absurd (hxc .ifThenElse _ rfl) (by simp)
  | vIte =>
      subst hv
      exact absurd (hxc .ifThenElse _ rfl) (by simp)
  | vLoan hl =>
      subst hv
      exact absurd (hxc .loan _ hl) (by simp)
  | box =>
      subst hv
      exact absurd (hxc .deref _ rfl) (by simp)
  | mutBorrow =>
      subst hv
      exact absurd (hxc .deref _ rfl) (by simp)
  | tuple hw =>
      subst hv
      exact absurd (hxc (.field _) _ hw) (by simp)
  | cons hw =>
      subst hv
      exact absurd (hxc (.field _) _ hw) (by simp)
  | adt _ hw =>
      subst hv
      exact absurd (hxc (.field _) _ hw) (by simp)

/-- No crossing walk passes a node whose children are all entered by `.bot`. -/
theorem Value.StructAtD.not_of_childAt_tuD {x : Value}
    (hxc : ∀ e c, x.childAt e = some c → e = .bot) {τ u : BC.Ty} {e : PathElem}
    {Y : PathElems} : ¬ Value.StructAtD D false x τ (e :: Y) u := fun h =>
  List.cons_ne_nil e Y (Value.StructAtD.nil_of_childAt_tuD hxc h rfl)

/-- **A typing anchor's position is on a folded spine.** -/
theorem Value.TypeAnchor.spine_tuD {root v : Value} {Q : PathElems} {τ : BC.Ty}
    (h : root.TypeAnchor D Q v τ) : root.FoldedSpineAlong Q := by
  obtain ⟨Q₀, hsp, hrQ, hcase⟩ := h
  rcases hcase with ⟨k, T, n, αs, θ₀, τs, vs, ηs, ζ, φ, T_d, rfl, hrK, -, -⟩ |
      ⟨α, τ_p, β, τ_f, c, rfl, hrB, -⟩ | ⟨α, τ_p, τ_c, β, τ_f, c, rfl, hrL, hcs, -⟩
  · refine (Value.FoldedSpineAlong.append_iff_tuD hrK).mpr ⟨hsp, ?_⟩
    obtain ⟨n', hrn, hrest⟩ := Read.split hrQ
    obtain rfl := Read.det hrn hrK
    obtain ⟨c, hc, -⟩ := Read.cons_iff.mp hrest
    exact ⟨c, hc, trivial⟩
  · exact (Value.FoldedSpineAlong.append_iff_tuD hrB).mpr ⟨hsp, trivial⟩
  · exact (Value.FoldedSpineAlong.append_iff_tuD hrL).mpr ⟨hsp, hcs⟩

/-- **A node no folded spine passes is at most a typing anchor's own position**, never strictly
    above it. -/
theorem Value.TypeAnchor.eq_of_deadEnd_tuD {root x v : Value} {W Q : PathElems} {τ : BC.Ty}
    (h : root.TypeAnchor D Q v τ) (hrx : Read root W x)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hWQ : W <+: Q) : W = Q := by
  obtain ⟨T, rfl⟩ := hWQ
  cases T with
  | nil => simp
  | cons e Y =>
      exact absurd ((Value.FoldedSpineAlong.append_iff_tuD hrx).mp h.spine_tuD).2 (hxS e Y)

/-- **Crossability pulls back across the write of a dead end** (a node no folded spine and no
    crossing walk passes), with the crossed borrow's head (fix N: the `∅` layers read no node). -/
theorem Value.CrossableD.write_back_deadEnd_tuD {root root' x u : Value} {W S : PathElems}
    (hw : Write root W x root') (hr : Read root W u)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxW : ∀ τ e Y A, ¬ Value.StructAtD D false x τ (e :: Y) A) (hc : root'.CrossableD D S)
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hm : Read root' S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    root.CrossableD D S ∧ ∃ w₀, Read root S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w₀) := by
  rcases Value.CrossableD.write_back_tuD hw hr hc hm
      (fun h => absurd h (Value.not_holdsLiveRes_of_noSpine_tuD hxS)) with
    h | ⟨Q, v, τ, R, P₂, A, -, hanc, hst, hbad⟩
  · exact h
  · exfalso
    have hrx := hw.readback
    rcases hbad with hWQ | ⟨Z, e, Y, rfl, hZ⟩
    · obtain rfl := hanc.eq_of_deadEnd_tuD hrx hxS hWQ
      obtain ⟨-, -, hrQ, -⟩ := hanc
      obtain rfl := Read.det hrQ hrx
      cases R with
      | nil => exact hxW _ _ _ _ hst
      | cons r R => exact hxW _ _ _ _ hst
    · obtain ⟨-, -, hrQ, -⟩ := hanc
      obtain ⟨n, hrn, hrest⟩ := Read.split hrx
      obtain rfl := Read.det hrn hrQ
      obtain ⟨τ', hst'⟩ := hst.split_tuD hZ hrest
      exact hxW _ _ _ _ hst'

/-- **A loan after the write of a dead end that is not a loan** is landed (below the dead end,
    off every spine), or was a loan before whose landing carries over. -/
theorem Value.LoanAt.write_back_deadEnd_tuD {E : Env} {root root' x u : Value}
    {W P : PathElems} {α₀ : Lifetime} (hw : Write root W x root') (hr : Read root W u)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ α, ¬ x.LoanAt [] α)
    (h : root'.LoanAt P α₀) :
    root'.LandedAt D E P α₀ ∨
      (root.LoanAt P α₀ ∧ (root.LandedAt D E P α₀ → root'.LandedAt D E P α₀)) := by
  by_cases hWP : W <+: P
  · left
    obtain ⟨T, rfl⟩ := hWP
    cases T with
    | nil =>
        obtain ⟨n, hrn, hn⟩ := h.split_tuD
        rw [List.append_nil] at hrn
        obtain rfl := Read.det hrn hw.readback
        exact absurd hn (hxL α₀)
    | cons e Y =>
        exact .inl fun hs => hxS e Y (((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2)
  · exact .inr ⟨h.write_tuD (Write.reverse_tuD hw hr) hWP, fun hl => hl.write_tuD hw hr hWP⟩

/-- **A hard loan after the write of a dead end that is not a loan** (F6″ subjects): as
    `Value.LoanAt.write_back_deadEnd_tuD`; a dead end is no live reservation. -/
theorem Value.HardLoanAt.write_back_deadEnd_tuD {E : Env} {root root' x u : Value}
    {W P : PathElems} {α₀ : Lifetime} (hw : Write root W x root') (hr : Read root W u)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ α, ¬ x.LoanAt [] α)
    (h : root'.HardLoanAt P α₀) :
    root'.LandedAt D E P α₀ ∨
      (root.HardLoanAt P α₀ ∧ (root.LandedAt D E P α₀ → root'.LandedAt D E P α₀)) := by
  by_cases hWP : W <+: P
  · left
    obtain ⟨T, rfl⟩ := hWP
    cases T with
    | nil =>
        obtain ⟨n, hrn, hn⟩ := h.split_tuD
        rw [List.append_nil] at hrn
        obtain rfl := Read.det hrn hw.readback
        exact absurd hn (Value.not_hardLoanAt_tuD hxL (Value.not_isLiveRes_of_noSpine_tuD hxS) α₀)
    | cons e Y =>
        exact .inl fun hs => hxS e Y (((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2)
  · exact .inr ⟨h.write_tuD (Write.reverse_tuD hw hr) hWP, fun hl => hl.write_tuD hw hr hWP⟩

/-- **A landing subject after the write of a dead end that is neither a hard loan nor a soft
    node** (K11″ D5, the soft twin of `Value.HardLoanAt.write_back_deadEnd_tuD`). -/
theorem Value.LandSubjectAt.write_back_deadEnd_tuD {E : Env} {root root' x u : Value}
    {W P : PathElems} {α₀ : Lifetime} (hw : Write root W x root') (hr : Read root W u)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y)) (hxL : ∀ α, ¬ x.LoanAt [] α)
    (hxs : ∀ α, ¬ x.SoftNode α) (h : root'.LandSubjectAt P α₀) :
    root'.LandedAt D E P α₀ ∨
      (root.LandSubjectAt P α₀ ∧ (root.LandedAt D E P α₀ → root'.LandedAt D E P α₀)) := by
  rcases h with h | h
  · rcases h.write_back_deadEnd_tuD (E := E) hw hr hxS hxL with h' | ⟨h₀, hl⟩
    · exact .inl h'
    · exact .inr ⟨.inl h₀, hl⟩
  · by_cases hWP : W <+: P
    · left
      obtain ⟨T, rfl⟩ := hWP
      cases T with
      | nil =>
          obtain ⟨n, hrn, hn⟩ := Value.softLoanAt_iff.mp h
          rw [List.append_nil] at hrn
          obtain rfl := Read.det hrn hw.readback
          exact absurd hn (hxs α₀)
      | cons e Y =>
          exact .inl fun hs => hxS e Y
            (((Value.FoldedSpineAlong.append_iff_tuD hw.readback).mp hs).2)
    · exact .inr ⟨Value.LandSubjectAt.write_tuD (.inr h) (Write.reverse_tuD hw hr) hWP,
        fun hl => hl.write_tuD hw hr hWP⟩

/-! ### Environment forms -/

/-- A write reads the node it replaces. -/
theorem Write.read_source_tuD {v x v' : Value} {W : PathElems} (hw : Write v W x v') :
    ∃ u, Read v W u := by
  obtain ⟨u, -, hr, -, -⟩ := Write.split (π₀ := W) (π₁ := []) (by rw [List.append_nil]; exact hw)
  exact ⟨u, hr⟩

/-- **P3D across the update of one binding**, given the value-level pull-back of its crossable
    tracked borrows (`hTU`) and push-forward of its loans' landing (`hLL`). -/
theorem Env.P3D.update_tuD {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat} {b : Binder}
    {root out : Value} (h : Env.P3D D L Φ Ω) (hget : Ω.bindings[i]? = some (b, root))
    (hTU : ∀ (k : Nat) (S : PathElems) (ℓ : LoanId) (α₀ : Lifetime) (α : Option Lifetime)
      (τ_p_0 τ_p : BC.Ty) (w : Value), Read out S (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) →
      Env.TrackedAtD L Φ k α₀ α → out.CrossableD D S →
      ∃ (S₀ : PathElems) (ℓ' : LoanId) (α₀' : Lifetime) (α' : Option Lifetime)
        (τ₁ τ₂ : BC.Ty) (w₀ : Value), Read root S₀ (.mutBorrow ℓ' α₀' α' τ₁ τ₂ w₀) ∧
        Env.TrackedAtD L Φ k α₀' α' ∧ root.CrossableD D S₀)
    (hLL : ∀ (k : Nat) (P : PathElems) (α₀ : Lifetime), out.HardLoanAt P α₀ → α₀ ∉ Φ k →
      out.LandedAt D Ω P α₀ ∨ ∃ (P₀ : PathElems) (α₀' : Lifetime),
        root.HardLoanAt P₀ α₀' ∧ α₀' ∉ Φ k ∧ (root.LandedAt D Ω P₀ α₀' → out.LandedAt D Ω P α₀))
    (hC : ∀ k, Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] (Ω.update i out)))
    (hLLs : ∀ (k : Nat) (P : PathElems) (α₀ : Lifetime), out.SoftLoanAt P α₀ → α₀ ∉ Φ k →
      out.LandedAt D Ω P α₀ ∨ ∃ (P₀ : PathElems) (α₀' : Lifetime),
        root.LandSubjectAt P₀ α₀' ∧ α₀' ∉ Φ k ∧
          (root.LandedAt D Ω P₀ α₀' → out.LandedAt D Ω P α₀) :=
      fun _ _ _ hs _ => .inl (Env.P3DTransportOpen.residue_TODO (.softTransport hs))) :
    Env.P3D D L Φ (Ω.update i out) := by
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hew : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hl (.base rfl rfl) rfl
  have hoff := Call.EnvWrite.outOffset_eq hew
  have hbs := Env.bindings_update Ω i out hget
  have hlt : i < Ω.bindings.length := (List.getElem?_eq_some_iff.mp hget).1
  refine ⟨h.1.of_pointwise hoff ?_, h.2.of_pointwise hoff ?_⟩
  · intro k j x v' _ hb S ℓ α₀ α τ_p_0 τ_p w hr htr hcr
    rw [hbs] at hb
    by_cases hj : j = i
    · subst hj
      rw [List.getElem?_set_self hlt] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      obtain ⟨S₀, ℓ', α₀', α', τ₁, τ₂, w₀, hr₀, htr₀, hcr₀⟩ := hTU k S ℓ α₀ α τ_p_0 τ_p w hr htr hcr
      exact ⟨root, S₀, ℓ', α₀', α', τ₁, τ₂, w₀, hget, hr₀, htr₀, hcr₀⟩
    · rw [List.getElem?_set_ne (Ne.symm hj)] at hb
      exact ⟨v', S, ℓ, α₀, α, τ_p_0, τ_p, w, hb, hr, htr, hcr⟩
  · intro k j x v' _ hb P α₀ hl' hn
    rw [hbs] at hb
    by_cases hj : j = i
    · subst hj
      rw [List.getElem?_set_self hlt] at hb
      simp only [Option.some.injEq, Prod.mk.injEq] at hb
      obtain ⟨rfl, rfl⟩ := hb
      have hLL' : out.LandedAt D Ω P α₀ ∨ ∃ (P₀ : PathElems) (α₀' : Lifetime),
          root.LandSubjectAt P₀ α₀' ∧ α₀' ∉ Φ k ∧
            (root.LandedAt D Ω P₀ α₀' → out.LandedAt D Ω P α₀) := by
        rcases hl' with hh | hs
        · rcases hLL k P α₀ hh hn with hL | ⟨P₀, α₀', hl₀, hn₀, hlift⟩
          · exact .inl hL
          · exact .inr ⟨P₀, α₀', .inl hl₀, hn₀, hlift⟩
        · exact hLLs k P α₀ hs hn
      rcases hLL' with hL | ⟨P₀, α₀', hl₀, hn₀, hlift⟩
      · exact .inl (hL.of_chain_kst (hC 0 α₀))
      · exact .inr ⟨root, P₀, α₀', hget, hl₀, hn₀, fun h₀ => (hlift h₀).of_chain_kst (hC 0 α₀)⟩
    · rw [List.getElem?_set_ne (Ne.symm hj)] at hb
      exact .inr ⟨v', P, α₀, hb, hl', hn, fun h₀ => h₀.of_chain_kst (hC 0 α₀)⟩

/-- **P3D across the write of a dead end that is not a loan** at a binding (the `⊥`-wraps, the
    End phase's kill, keep and cyclic steps). -/
theorem Env.P3D.update_deadEnd_tuD {L Φ : Nat → Finset Lifetime} {Ω : Env} {i : Nat}
    {b : Binder} {root out x : Value} {W : PathElems} (h : Env.P3D D L Φ Ω)
    (hget : Ω.bindings[i]? = some (b, root)) (hw : Write root W x out)
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxW : ∀ τ e Y A, ¬ Value.StructAtD D false x τ (e :: Y) A) (hxL : ∀ α, ¬ x.LoanAt [] α)
    (hC : ∀ k, Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] (Ω.update i out)))
    (hxs : ∀ α, ¬ x.SoftNode α := by intro _ h; simp [Value.SoftNode] at h) :
    Env.P3D D L Φ (Ω.update i out) := by
  obtain ⟨u, hr⟩ := Write.read_source_tuD hw
  refine h.update_tuD hget (fun k S ℓ α₀ α τ_p_0 τ_p w hm htr hcr => ?_)
    (fun k P α₀ hl hn => ?_) hC (fun k P α₀ hs hn => ?_)
  · obtain ⟨hcr₀, w₀, hm₀⟩ := Value.CrossableD.write_back_deadEnd_tuD hw hr hxS hxW hcr hm
    exact ⟨S, ℓ, α₀, α, τ_p_0, τ_p, w₀, hm₀, htr, hcr₀⟩
  · rcases Value.HardLoanAt.write_back_deadEnd_tuD hw hr hxS hxL hl with hL | ⟨hl₀, hlift⟩
    · exact .inl hL
    · exact .inr ⟨P, α₀, hl₀, hn, hlift⟩
  · rcases Value.LandSubjectAt.write_back_deadEnd_tuD hw hr hxS hxL hxs (.inr hs) with
      hL | ⟨hl₀, hlift⟩
    · exact .inl hL
    · exact .inr ⟨P, α₀, hl₀, hn, hlift⟩

/-- **P3D across an environment write of a dead end that is not a loan.** -/
theorem Env.P3D.envWrite_deadEnd_tuD {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} {π : Path}
    {x : Value} (h : Env.P3D D L Φ Ω) (hw : EnvWrite Ω π x Ω')
    (hxS : ∀ e Y, ¬ x.FoldedSpineAlong (e :: Y))
    (hxW : ∀ τ e Y A, ¬ Value.StructAtD D false x τ (e :: Y) A) (hxL : ∀ α, ¬ x.LoanAt [] α)
    (hC : ∀ k, Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω'))
    (hxs : ∀ α, ¬ x.SoftNode α := by intro _ h; simp [Value.SoftNode] at h) :
    Env.P3D D L Φ Ω' := by
  cases hw with
  | @base root out hl hwr hΩ =>
      obtain ⟨⟨b, root₀⟩, hget, hroot⟩ := Option.map_eq_some_iff.mp hl
      change root₀ = root at hroot
      subst hroot hΩ
      exact h.update_deadEnd_tuD hget hwr hxS hxW hxL hC hxs

/-- A `⊥` value node is a dead end. -/
theorem Value.bot_deadEnd_tuD {o : Option Value} {τ : BC.Ty} :
    ∀ e c, (Value.bot o τ).childAt e = some c → e = .bot := by
  intro e c hc
  cases o with
  | none =>
      cases e with
      | var | deref | loan | cycle | bot | field | ifThenElse => simp [Value.childAt] at hc
  | some u => cases e with
    | bot => rfl
    | var | deref | loan | cycle | field | ifThenElse => simp [Value.childAt] at hc

/-- A `⊥` value node is not a loan. -/
theorem Value.bot_not_loanAt_tuD {o : Option Value} {τ : BC.Ty} (α : Lifetime) :
    ¬ (Value.bot o τ).LoanAt [] α := by
  rintro (⟨vis, ℓ, a, τ_f, τs, hr⟩ | ⟨a, v, τ_f, τs, hr⟩)
  · cases Read.det hr (.base rfl rfl)
  · cases Read.det hr (.base rfl rfl)

/-- **P3D across a `⊥` insertion** (the wrap of the fold pass and of the post-phase walk; the
    twin of `Env.TrackedUncrossable.envWrite_bot`). -/
theorem Env.P3D.envWrite_bot {L Φ : Nat → Finset Lifetime} {Ω Ω' : Env} {π : Path}
    {o : Option Value} {τ_b : BC.Ty} (h : Env.P3D D L Φ Ω)
    (hw : EnvWrite Ω π (.bot o τ_b) Ω')
    (hC : ∀ k, Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω')) : Env.P3D D L Φ Ω' :=
  h.envWrite_deadEnd_tuD hw (fun _ _ => Value.not_foldedSpineAlong_of_childAt_tuD
    Value.bot_deadEnd_tuD) (fun _ _ _ _ => Value.StructAtD.not_of_childAt_tuD Value.bot_deadEnd_tuD)
    Value.bot_not_loanAt_tuD hC

/-- **A write keeping the hidden lifetimes and the folds keeps the anchor chains at every depth**
    (the `⊥`-wraps with content, the view changes, the pins). -/
theorem Env.ChainSubTuD.iterate_of_envWrite {Ω Ω' : Env} {π : Path} {old new : Value}
    (hr : EnvRead Ω π old) (hw : EnvWrite Ω π new Ω') (hh : new.hidden = old.hidden)
    (hf : new.folds = old.folds) (k : Nat) :
    Env.ChainSubTuD (Env.outFrames^[k] Ω) (Env.outFrames^[k] Ω') := by
  rcases Call.EnvWrite.iterate_outFrames_offset hr hw k with he | ⟨π', -, -, hr', hw'⟩
  · rw [he]
    exact fun _ _ h => h
  · refine Env.ChainSubTuD.of_perm (fun a => ?_) fun p =>
      (EnvWrite.anchors_iff_of_folds hw' hr' hf p).symm
    rw [EnvWrite.hidden_eq hw' hr' hh]

end BorrowCheck.LLBCA

end
