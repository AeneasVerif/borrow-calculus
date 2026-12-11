module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.EndLifetimes.LeafRel561
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesVGE123Def
public import BorrowCheck.LLBCA.Proofs.Sim.Environment.HidingShapesRider119
public import BorrowCheck.LLBCA.Proofs.Typing.FoldedFieldsRec

/-!
# FF-NORM as a step kind of the post-phase walk: the definition (round m605B, FN-W)

`reports/bc3-wB-m605.md` (design `reports/bc3-wB-m603.md` cp. 1 / cp. 3). The sixth kind of
`Env.PostWalkStep` (`Cleanup/PostWalk.lean`): FF-NORM (`reports/bc3-wC-m564.md`) at a fold `K` of a
current-frame named binding read along a folded spine, unanchored, headed, whose fields are NOT typed at
`∅` (`¬ Value.FoldedFieldsLocal`): its fields are rewritten by a value-level guided erasure
(`Value.VGE_m123D`, as a tuple, at `K`'s index), the new fold `K'` keeps the header, the hidden list,
the anchor and the flag, is Subtype-below `K` at the index for every loan set, is well formed there,
has its fields typed at `∅` (the R10.3 node fact), and meets the F‴ₕ K-rider; the fields are related by
the walk interface `Value.LeafRel_m531A` (as tuples: m564C's interface between the folds themselves is
false at a hiding or flagged fold).

It lowers the fourth component of the walk measure (`Env.ffCount_m605B`, the folds not typed at `∅`),
keeping the first three from rising (`Cleanup/PostWalkFF605.lean`).

Proof-only; no rule or invariant of the simulation is changed.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

variable {D : BC.DeclCtx}

/-- Proof-only (round m605B, `reports/bc3-wB-m605.md`): **FF-NORM, the sixth kind of the post-phase
    walk** — at the fold `K = T⟨αs, θ₀; τs⟩{vs}` (hidden list `ηs`, no anchor, flag `φ`) read at the
    folded spine `Q` of the CURRENT-frame named binding `i`, its fields NOT typed at `∅`
    (`¬ Value.FoldedFieldsLocal`), the fields are rewritten into `vs'` by a VGE at `K`'s index (as a
    tuple) and the new fold `K'` (same header, hidden list, anchor, flag) is written: `K'` is
    Subtype-below `K` at the index for every loan set, well formed there, valid when `K` is, has its
    fields typed at `∅`, meets the F‴ₕ K-rider, and the fields are related by `Value.LeafRel_m531A`. -/
def Env.PostWalkStepFF_m605B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ : BC.LftCtx) (Ω Ω' : Env) :
    Prop :=
  ∃ (i : Nat) (x : String) (root out : Value) (Q : PathElems) (T : String) (n : Nat)
    (αs : List (Option Lifetime)) (θ₀ : BC.Ty) (τs : List BC.Ty) (vs vs' : List Value)
    (ηs : List Lifetime) (φ : Bool),
    Ω.bindings[i]? = some (.named x, root) ∧ i < Ω.curFrame.bindings.length ∧
    root.FoldedSpineAlong Q ∧
    Read root Q (.adt T n false (some (αs, θ₀)) τs vs ηs none φ) ∧
    Write root Q (.adt T n false (some (αs, θ₀)) τs vs' ηs none φ) out ∧
    ¬ (Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).FoldedFieldsLocal D Δ (Env.hctx Γ Ω) ∧
    Value.VGE_m123D D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q)
      (.tuple vs) (.tuple vs') ∧
    Value.LeafRel_m531A D Δ (Env.hctx Γ Ω) (.tuple vs) (.tuple vs') ∧
    (∀ Λ, Subtype D Δ (Env.hctx Γ Ω) (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) Λ
      (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
      (.adt T n false (some (αs, θ₀)) τs vs' ηs none φ)) ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs' ηs none φ).FoldedFieldsLocal D Δ (Env.hctx Γ Ω) ∧
    (Value.adt T n false (some (αs, θ₀)) τs vs' ηs none φ).WellFormed D Δ (Env.hctx Γ Ω)
      (Value.alphaAt (Env.hctx Γ Ω) ∅ root Q) ∧
    ((Value.adt T n false (some (αs, θ₀)) τs vs ηs none φ).AllValidLifetimes (Env.hctx Γ Ω) →
      (Value.adt T n false (some (αs, θ₀)) τs vs' ηs none φ).AllValidLifetimes (Env.hctx Γ Ω)) ∧
    Value.MbFoldBackLeK_m126D D Δ (Env.hctx Γ Ω)
      (.adt T n false (some (αs, θ₀)) τs vs ηs none φ)
      (.adt T n false (some (αs, θ₀)) τs vs' ηs none φ) ∧
    Ω' = Ω.update i out

/-! ## A fold and its fields -/

theorem Value.childAt_adt_tuple_m605B {T : String} {n : Nat} {c : Bool} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (e : PathElem) :
    (Value.adt T n c hd τs vs ηs ζ φ).childAt e = (Value.tuple vs).childAt e := by
  cases e with
  | var | deref | loan | cycle | bot | ifThenElse | field _ => rfl

theorem Value.read_adt_tuple_m605B {T : String} {n : Nat} {c : Bool} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    {e : PathElem} {R : PathElems} {x : Value} :
    Read (Value.adt T n c hd τs vs ηs ζ φ) (e :: R) x ↔ Read (Value.tuple vs) (e :: R) x := by
  rw [Read.cons_iff, Read.cons_iff, Value.childAt_adt_tuple_m605B]

/-- A folded ADT has no visible child. -/
theorem Value.visibleChildAt_fold_m605B {T : String} {n : Nat} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (e : PathElem) : (Value.adt T n false hd τs vs ηs ζ φ).visibleChildAt e = none := by
  cases e with
  | var | deref | loan | cycle | bot | ifThenElse | field _ => rfl

/-- The BC view of a folded ADT does not read its fields. -/
theorem Value.toBC_adtFolded_m605B {T : String} {n : Nat} {hd : Option AdtHeader}
    {τs : List BC.Ty} {vs vs' : List Value} {ηs : List Lifetime} {ζ : Option Lifetime}
    {φ : Bool} :
    (Value.adt T n false hd τs vs' ηs ζ φ).toBC = (Value.adt T n false hd τs vs ηs ζ φ).toBC := by
  cases hd with
  | none => simp [Value.toBC]
  | some p =>
      obtain ⟨αs, θ₀⟩ := p
      simp [Value.toBC]

/-! ## The fourth component of the walk measure: the folds not typed at `∅` -/

open Classical in
mutual
/-- Proof-only (round m605B): **the number of ADT nodes of a value whose fields are not typed at `∅`**
    (`¬ Value.FoldedFieldsLocal`: only a headed fold can fail it), every node counted. FF-NORM lowers
    it by one at its fold and raises it nowhere. -/
noncomputable def Value.ffCount_m605B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) :
    Value → Nat
  | .resLoan _ _ _ _ _ v _ _ _ _ _ | .mutBorrow _ _ _ _ _ v | .ifThenElse _ _ v _ _ | .var _ v
  | .pinnedMutBorrow _ _ _ _ _ _ v | .cyclicMutBorrow _ _ _ _ _ _ _ v | .virtualMutLoan _ _ v _ _
  | .fakeMutLoan _ v | .shrLoan _ _ _ v | .activatedResBorrow _ _ _ _ v
  | .activatedResLoan _ _ _ _ _ v
  | .cyclicResLoan _ _ _ _ _ _ _ v | .box v | .bot (some v) _
  | .deadMutBorrow _ _ _ _ _ (some v) | .deadShrBorrow _ _ _ (some v) => v.ffCount_m605B D Δ Γh
  | .tuple vs | .variants _ _ _ vs _ => Values.ffCount_m605B D Δ Γh vs
  | .adt T n cons hd τs vs ηs ζ φ => Values.ffCount_m605B D Δ Γh vs +
      (if (Value.adt T n cons hd τs vs ηs ζ φ).FoldedFieldsLocal D Δ Γh then 0 else 1)
  | .lit _ _ | .mutLoan .. | .deadMutBorrow _ _ _ _ _ none | .cyclicMutLoan .. | .shrBorrow ..
  | .deadShrBorrow _ _ _ none | .resBorrow .. | .cyclicResBorrow .. | .bot none _
  | .fnPtr .. => 0

/-- `Value.ffCount_m605B` of a list of values. -/
noncomputable def Values.ffCount_m605B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) :
    List Value → Nat
  | [] => 0
  | v :: vs => v.ffCount_m605B D Δ Γh + Values.ffCount_m605B D Δ Γh vs
end

/-- Proof-only (round m605B): `Value.ffCount_m605B` summed over the bindings. -/
noncomputable def Env.ffCount_m605B (D : BC.DeclCtx) (Δ : TyVarCtx) (Γh : BC.LftCtx) (Ω : Env) :
    Nat :=
  (Ω.bindings.map fun q => q.2.ffCount_m605B D Δ Γh).sum

/-! ## The measure across a write -/

theorem Values.ffCount_set_m605B {Δ : TyVarCtx} {Γh : BC.LftCtx} :
    ∀ {vs : List Value} {i : Nat} {x y : Value}, vs[i]? = some y →
      Values.ffCount_m605B D Δ Γh (vs.set i x) + y.ffCount_m605B D Δ Γh =
        Values.ffCount_m605B D Δ Γh vs + x.ffCount_m605B D Δ Γh
  | [], _, _, _, h => by simp at h
  | v :: vs, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, Values.ffCount_m605B]
      omega
  | v :: vs, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih : Values.ffCount_m605B D Δ Γh (vs.set i x) + y.ffCount_m605B D Δ Γh =
          Values.ffCount_m605B D Δ Γh vs + x.ffCount_m605B D Δ Γh := Values.ffCount_set_m605B h
      simp only [List.set_cons_succ, Values.ffCount_m605B]
      omega

/-- **The fields' typing at `∅` depends on the fields' BC views only.** -/
theorem Value.FoldedFieldsLocal.of_fields_toBC_m605B {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {T : String} {n : Nat} {c : Bool} {hd : Option AdtHeader} {τs : List BC.Ty}
    {vs vs' : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool}
    (hlen : vs'.length = vs.length)
    (hto : ∀ j (h1 : j < vs.length) (h2 : j < vs'.length), vs'[j].toBC = vs[j].toBC)
    (h : (Value.adt T n c hd τs vs ηs ζ φ).FoldedFieldsLocal D Δ Γh) :
    (Value.adt T n c hd τs vs' ηs ζ φ).FoldedFieldsLocal D Δ Γh := by
  intro T' n' αs θ₀ τs' vs₀ ηs' ζ' φ' T_d heq hT k hk hk'
  cases heq
  have hk₀ : k < vs.length := by omega
  have ht := h T n αs θ₀ τs vs ηs ζ φ T_d rfl hT k hk₀ hk'
  unfold HasType at ht ⊢
  rw [hto k hk₀ hk]
  exact ht

/-- A field replaced by one with the same BC view keeps the fields' typing at `∅`, both ways. -/
theorem Value.foldedFieldsLocal_set_iff_m605B {Δ : TyVarCtx} {Γh : BC.LftCtx}
    {T : String} {n : Nat} {c : Bool} {hd : Option AdtHeader} {τs : List BC.Ty}
    {vs : List Value} {ηs : List Lifetime} {ζ : Option Lifetime} {φ : Bool} {f : Nat}
    {υ υ' : Value} (hf : vs[f]? = some υ) (hto : υ'.toBC = υ.toBC) :
    (Value.adt T n c hd τs (vs.set f υ') ηs ζ φ).FoldedFieldsLocal D Δ Γh ↔
      (Value.adt T n c hd τs vs ηs ζ φ).FoldedFieldsLocal D Δ Γh := by
  have hlt : f < vs.length := (List.getElem?_eq_some_iff.mp hf).1
  have hυ : vs[f] = υ := (List.getElem?_eq_some_iff.mp hf).2
  have hset : ∀ j (h1 : j < vs.length) (h2 : j < (vs.set f υ').length),
      (vs.set f υ')[j].toBC = vs[j].toBC := fun j h1 h2 => by
    rw [List.getElem_set]
    split
    · next he => subst he; rw [hυ, hto]
    · rfl
  constructor
  · exact Value.FoldedFieldsLocal.of_fields_toBC_m605B (by simp)
      (fun j h1 h2 => (hset j h2 h1).symm)
  · exact Value.FoldedFieldsLocal.of_fields_toBC_m605B (by simp) hset

/-- **A write keeping the BC view replaces the measure of the overwritten node by that of the new
    one** (round m605B): the ancestors' fields keep their BC views (`Write.toBC_congr`), so their
    typing at `∅` is kept. -/
theorem Write.ffCount_add_m605B {Δ : TyVarCtx} {Γh : BC.LftCtx} {v nv v' : Value}
    {P : PathElems} (hw : Write v P nv v') :
    ∀ {old : Value}, Read v P old → nv.toBC = old.toBC →
      v'.ffCount_m605B D Δ Γh + old.ffCount_m605B D Δ Γh =
        v.ffCount_m605B D Δ Γh + nv.ffCount_m605B D Δ Γh := by
  induction hw with
  | base hP hout =>
      intro old hr _
      subst hP hout
      cases Read.det hr (.base rfl rfl)
      omega
  | var hv hP hout _ ih | derefBox hv hP hout _ ih | derefMutBorrow hv hP hout _ ih
  | cyclicMutBorrow hv hP hout _ ih | pinnedMutBorrow hv hP hout _ ih
  | virtualMutLoan hv hP hout _ ih | fakeMutLoan hv hP hout _ ih
  | bot hv hP hout _ ih | deadMutBorrow hv hP hout _ ih | deadShrBorrow hv hP hout _ ih
  | shrLoan hv hP hout _ ih | activatedResBorrow hv hP hout _ ih | resLoan hv hP hout _ ih
  | activatedResLoan hv hP hout _ ih | cyclicResLoan hv hP hout _ ih
  | ifThenElse hv hP hout _ ih =>
      intro old hr hto
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt, Option.some.injEq] at hc
      subst hc
      have := ih hrc hto
      simp only [Value.ffCount_m605B]
      omega
  | @fieldTuple v₀ v_n out₀ v_i v_i' vs i projs Pi hv hi hP hout _ ih =>
      intro old hr hto
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hi] at hc
      cases hc
      have := ih hrc hto
      have hs := Values.ffCount_set_m605B (D := D) (Δ := Δ) (Γh := Γh) (x := v_i') hi
      simp only [Value.ffCount_m605B]
      omega
  | @fieldAdt v₀ v_n out₀ υ_f υ' T n cons αs? τs υs ηs ζ φ f projs Pi hv hf hP hout hw' ih =>
      intro old hr hto
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc hto
      have hs := Values.ffCount_set_m605B (D := D) (Δ := Δ) (Γh := Γh) (x := υ') hf
      have hiff := Value.foldedFieldsLocal_set_iff_m605B (D := D) (Δ := Δ) (Γh := Γh) (T := T)
        (n := n) (c := cons) (hd := αs?) (τs := τs) (ηs := ηs) (ζ := ζ) (φ := φ) hf
        (Write.toBC_congr hw' hrc hto)
      simp only [Value.ffCount_m605B]
      by_cases hF : (Value.adt T n cons αs? τs υs ηs ζ φ).FoldedFieldsLocal D Δ Γh
      · rw [if_pos (hiff.mpr hF), if_pos hF]
        omega
      · rw [if_neg (fun h' => hF (hiff.mp h')), if_neg hF]
        omega
  | @fieldVariants v₀ v_n out₀ υ_f υ' T n τs υs V f projs Pi hv hf hP hout _ ih =>
      intro old hr hto
      subst hv hP hout
      obtain ⟨c, hc, hrc⟩ := Read.cons_iff.mp hr
      simp only [Value.childAt] at hc
      rw [hf] at hc
      cases hc
      have := ih hrc hto
      have hs := Values.ffCount_set_m605B (D := D) (Δ := Δ) (Γh := Γh) (x := υ') hf
      simp only [Value.ffCount_m605B]
      omega

private theorem sum_map_set_m605B {f : BC.Binder × Value → Nat} :
    ∀ {l : List (BC.Binder × Value)} {i : Nat} {x y : BC.Binder × Value}, l[i]? = some y →
      ((l.set i x).map f).sum + f y = (l.map f).sum + f x
  | [], _, _, _, h => by simp at h
  | a :: l, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, List.map_cons, List.sum_cons]
      omega
  | a :: l, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := sum_map_set_m605B (f := f) (x := x) h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

/-- A one-binding update replaces the binding's measure. -/
theorem Env.ffCount_update_add_m605B {Δ : TyVarCtx} {Γh : BC.LftCtx} {Ω : Env} {i : Nat}
    {b : BC.Binder} {root : Value} (hget : Ω.bindings[i]? = some (b, root)) (out : Value) :
    (Ω.update i out).ffCount_m605B D Δ Γh + root.ffCount_m605B D Δ Γh =
      Ω.ffCount_m605B D Δ Γh + out.ffCount_m605B D Δ Γh := by
  unfold Env.ffCount_m605B
  rw [Env.bindings_update Ω i out hget]
  exact sum_map_set_m605B (f := fun q => q.2.ffCount_m605B D Δ Γh) hget

/-- A one-binding update replaces the binding's count of open mutable borrows (the twin of
    `Env.openMbCount_update_add_m282B`, below the walk). -/
theorem Env.openMbCount_update_add_m605B {Ω : Env} {i : Nat} {b : BC.Binder} {root : Value}
    (hget : Ω.bindings[i]? = some (b, root)) (out : Value) :
    (Ω.update i out).openMbCount + root.openMbCount = Ω.openMbCount + out.openMbCount := by
  unfold Env.openMbCount
  rw [Env.bindings_update Ω i out hget]
  exact sum_map_set_m605B (f := fun q => q.2.openMbCount) hget

/-- **A lexicographic quadruple decreases when the first three components do not rise and the
    fourth falls.** -/
theorem Prod.lex4_of_le_m605B {a a' b b' c c' d d' : Nat} (ha : a' ≤ a) (hb : b' ≤ b)
    (hc : c' ≤ c) (hd : d' < d) :
    Prod.Lex (· < ·) (Prod.Lex (· < ·) (Prod.Lex (· < ·) (· < ·))) (a', b', c', d')
      (a, b, c, d) := by
  rcases Nat.lt_or_eq_of_le ha with ha | rfl
  · exact .left _ _ ha
  · refine .right _ ?_
    rcases Nat.lt_or_eq_of_le hb with hb | rfl
    · exact .left _ _ hb
    · refine .right _ ?_
      rcases Nat.lt_or_eq_of_le hc with hc | rfl
      · exact .left _ _ hc
      · exact .right _ hd

/-! ## The step's shape -/

namespace Env.PostWalkStepFF_m605B

variable {Δ : TyVarCtx} {Γ : BC.LftCtx} {Ω Ω' : Env}

/-- **FF-NORM is a one-binding update of the current frame.** -/
theorem update (h : Env.PostWalkStepFF_m605B D Δ Γ Ω Ω') :
    ∃ (i : Nat) (out : Value), i < Ω.curFrame.bindings.length ∧ Ω' = Ω.update i out := by
  obtain ⟨i, -, -, out, -, -, -, -, -, -, -, -, -, -, -, hi, -, -, -, -, -, -, -, -, -, -, -,
    he⟩ := h
  exact ⟨i, out, hi, he⟩

/-- **FF-NORM keeps the outer frames.** -/
theorem outFrames_eq (h : Env.PostWalkStepFF_m605B D Δ Γ Ω Ω') :
    Ω'.outFrames = Ω.outFrames := by
  obtain ⟨i, out, hi, rfl⟩ := h.update
  exact Env.outFrames_update_of_lt Ω i out hi

/-- **FF-NORM keeps the current frame's length.** -/
theorem curLen_eq (h : Env.PostWalkStepFF_m605B D Δ Γ Ω Ω') :
    Ω'.curFrame.bindings.length = Ω.curFrame.bindings.length := by
  obtain ⟨i, out, -, rfl⟩ := h.update
  exact Env.curFrame_bindings_length_update Ω i out

/-- **FF-NORM keeps the frames.** -/
theorem frames (h : Env.PostWalkStepFF_m605B D Δ Γ Ω Ω') : Ω'.frames = Ω.frames := by
  obtain ⟨i, out, -, rfl⟩ := h.update
  exact Env.frames_update Ω i out

/-- **FF-NORM at the root of its binding**: the fold keeps its BC view, so the root does. -/
theorem rootData (h : Env.PostWalkStepFF_m605B D Δ Γ Ω Ω') :
    ∃ (i : Nat) (x : String) (root out : Value), Ω.bindings[i]? = some (.named x, root) ∧
      i < Ω.curFrame.bindings.length ∧ out.toBC = root.toBC ∧ Ω' = Ω.update i out := by
  obtain ⟨i, x, root, out, Q, T, n, αs, θ₀, τs, vs, vs', ηs, φ, hget, hi, -, hrK, hwK, -, -, -,
    -, -, -, -, -, he⟩ := h
  exact ⟨i, x, root, out, hget, hi, hwK.toBC_congr hrK (by simp [Value.toBC]), he⟩

/-- **At a position outside the current frame FF-NORM changes nothing** (copy of
    `Env.PostWalkStepRD_m385I.outside`). -/
theorem outside (h : Env.PostWalkStepFF_m605B D Δ Γ Ω Ω') {q : Path}
    (hout : Ω'.OutsideCurFrame q) :
    Ω.OutsideCurFrame q ∧ (∀ v, EnvRead Ω' q v ↔ EnvRead Ω q v) ∧
      (Ω'.VisiblePath q ↔ Ω.VisiblePath q) ∧
      (∀ a, Ω'.InsideFoldedHiding q a ↔ Ω.InsideFoldedHiding q a) ∧
      (∀ a, Ω'.InsideFoldedNotHiding q a ↔ Ω.InsideFoldedNotHiding q a) ∧
      Ω'.bindings[q.pos]? = Ω.bindings[q.pos]? := by
  obtain ⟨i, x, root, out, hget, hi, -, rfl⟩ := h.rootData
  have hl : Ω.lookup i = some root := by simp [Env.lookup, hget]
  have hout₀ : Ω.OutsideCurFrame q := by
    unfold Env.OutsideCurFrame at hout ⊢
    rwa [Env.curFrame_bindings_length_update] at hout
  have hne : i ≠ q.pos := by
    unfold Env.OutsideCurFrame at hout₀
    omega
  have hw : EnvWrite Ω ⟨i, []⟩ out (Ω.update i out) := .base hl (.base rfl rfl) rfl
  have hq : ∀ (e : PathElem) (S : PathElems), q ≠ (⟨i, []⟩ : Path) ++ (e :: S) := by
    intro e S he
    exact hne (congrArg Path.pos he).symm
  have hlk : (Ω.update i out).lookup q.pos = Ω.lookup q.pos := Env.lookup_update_ne hne
  refine ⟨hout₀, fun v => ⟨fun hr => ?_, fun hr => ?_⟩, EnvWrite.visiblePath_iff hw q hq,
    fun a => EnvWrite.insideFoldedHiding_iff hw q hq,
    fun a => EnvWrite.insideFoldedNotHiding_iff hw q hq, ?_⟩
  · obtain ⟨hl', hrd⟩ := hr
    exact .base (hlk ▸ hl') hrd
  · obtain ⟨hl', hrd⟩ := hr
    exact .base (hlk.symm ▸ hl') hrd
  · rw [Env.bindings_update Ω i out hget, List.getElem?_set_ne hne]

end Env.PostWalkStepFF_m605B

end BorrowCheck.LLBCA

end
