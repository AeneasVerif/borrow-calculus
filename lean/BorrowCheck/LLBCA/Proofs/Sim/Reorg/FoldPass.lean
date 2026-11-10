module

public import BorrowCheck.LLBCA.Proofs.Sim.Reorg.FoldEvidence
public import BorrowCheck.LLBCA.Proofs.Typing.BotRegionPin

/-!
# The fold's pin pass (P-PIN / P-WRAP-F)

`reports/bc3-hcs-design-v17.md` §3.0–§3.2. Before Reorg-Fold hides `γ⃗`, every mutable borrow at
a position BC does not see, pinnable for its initial lifetime `α₀ ∈ A`, outside the value to
fold, is pinned (dead: PIN; live: LOWER/NORM, then PIN) or wrapped below a `⊥` (live, `⊥`
region: WRAP). The pass is an iteration on the number of mutable borrows not below a `⊥`
(`Env.openMbCount`): PIN and WRAP decrease it, LOWER and NORM keep it.
-/

@[expose] public section

namespace BorrowCheck.LLBCA

/-! ### The measure: the mutable borrows not below a `⊥` -/

mutual
/-- The number of mutable borrows `MB(…)` of a value that do not lie below a `⊥`. -/
def Value.openMbCount : Value → Nat
  | .mutBorrow _ _ _ _ _ v => v.openMbCount + 1
  | .lit _ _ | .mutLoan .. | .deadMutBorrow .. | .cyclicMutLoan ..
  | .shrBorrow .. | .deadShrBorrow .. | .resBorrow .. | .cyclicResBorrow ..
  | .bot _ _ | .fnPtr .. => 0
  | .ifThenElse _ _ v _ _ | .var _ v | .pinnedMutBorrow _ _ _ _ _ _ v
  | .cyclicMutBorrow _ _ _ _ _ _ _ v
  | .virtualMutLoan _ _ v _ _ | .fakeMutLoan _ v | .shrLoan _ _ _ v
  | .activatedResLoan _ _ _ _ _ v | .resLoan _ _ _ _ _ v _ _ _ _ _
  | .activatedResBorrow _ _ _ _ v | .cyclicResLoan _ _ _ _ _ _ _ v | .box v => v.openMbCount
  | .tuple vs | .adt _ _ _ _ _ vs _ _ _ => Values.openMbCount vs

def Values.openMbCount : List Value → Nat
  | [] => 0
  | v :: vs => v.openMbCount + Values.openMbCount vs
end

theorem Values.openMbCount_set :
    ∀ {vs : List Value} {i : Nat} {x y : Value}, vs[i]? = some y →
      Values.openMbCount (vs.set i x) + y.openMbCount = Values.openMbCount vs + x.openMbCount
  | [], _, _, _, h => by simp at h
  | v :: vs, 0, x, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, Values.openMbCount]
      omega
  | v :: vs, i + 1, x, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := Values.openMbCount_set (x := x) h
      simp only [List.set_cons_succ, Values.openMbCount]
      omega

/-- A pin along a pin path removes exactly one mutable borrow not below a `⊥`. -/
theorem Write.openMbCount_pin {w w' nv : Value} {P : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hw : Write w P nv w') (hnv : nv = .pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) :
    Read w P (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) → w.PinAlong P →
      w'.openMbCount + 1 = w.openMbCount := by
  induction hw with
  | base hP hout =>
      intro hr _
      subst hP hout hnv
      have h := hr.det (.base rfl rfl)
      subst h
      simp [Value.openMbCount]
  | bot hv hP hout hinner ih | deadMutBorrow hv hP hout hinner ih
  | deadShrBorrow hv hP hout hinner ih =>
      intro _ hpa
      subst hv hP
      obtain ⟨c, hc, -⟩ := Value.pinAlong_cons.mp hpa
      simp [Value.pinChildAt] at hc
  | var hv hP hout hinner ih | derefBox hv hP hout hinner ih
  | pinnedMutBorrow hv hP hout hinner ih | cyclicMutBorrow hv hP hout hinner ih
  | virtualMutLoan hv hP hout hinner ih | fakeMutLoan hv hP hout hinner ih
  | shrLoan hv hP hout hinner ih
  | activatedResBorrow hv hP hout hinner ih | resLoan hv hP hout hinner ih
  | activatedResLoan hv hP hout hinner ih | cyclicResLoan hv hP hout hinner ih
  | ifThenElse hv hP hout hinner ih | derefMutBorrow hv hP hout hinner ih =>
      intro hr hpa
      subst hv hP hout
      have h := ih hnv (hr.after_child rfl) (hpa.step hr rfl).1
      simp only [Value.openMbCount]
      omega
  | @fieldTuple v v_n out v_i v_i' vs i projs Pi hv hlookup hP hout hinner ih =>
      intro hr hpa
      subst hv hP hout
      have h := ih hnv (hr.after_child hlookup) (hpa.step hr hlookup).1
      have hs := Values.openMbCount_set (x := v_i') hlookup
      simp only [Value.openMbCount]
      omega
  | @fieldAdt v v_n out υ_f υ' T n cons αs τs υs ηs ζ φ f projs Pi hv hlookup hP hout hinner
      ih =>
      intro hr hpa
      subst hv hP hout
      have h := ih hnv (hr.after_child hlookup) (hpa.step hr hlookup).1
      have hs := Values.openMbCount_set (x := υ') hlookup
      simp only [Value.openMbCount]
      omega

/-- The number of mutable borrows not below a `⊥` of an environment. -/
def Env.openMbCount (Ω : Env) : Nat :=
  (Ω.bindings.map fun q => q.2.openMbCount).sum

private theorem sum_map_set' {f : BC.Binder × Value → Nat} :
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
      have ih := sum_map_set' (f := f) (x := x) h
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons]
      omega

theorem EnvWrite.openMbCount_pin {Ω Ω' : Env} {π : Path} {b : BC.Binder} {root : Value}
    {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hget : Ω.bindings[π.pos]? = some (b, root))
    (hr : Read root π.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hpa : root.PinAlong π.projs)
    (hw : EnvWrite Ω π (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p v_c.toBC v_c) Ω') :
    Ω'.openMbCount < Ω.openMbCount := by
  obtain ⟨hl, hwv, hΩ⟩ := hw
  rename_i root₀ out
  have hl' : Ω.lookup π.pos = some root := by simp [Env.lookup, hget]
  have he : root₀ = root := Option.some.inj (hl.symm.trans hl')
  subst he hΩ
  have hc := hwv.openMbCount_pin rfl hr hpa
  unfold Env.openMbCount
  rw [Env.bindings_update Ω π.pos out hget]
  have hs : ((Ω.bindings.set π.pos (b, out)).map fun q => q.2.openMbCount).sum +
      root₀.openMbCount = (Ω.bindings.map fun q => q.2.openMbCount).sum + out.openMbCount :=
    sum_map_set' hget
  omega

theorem Values.openMbCount_le_of_getElem? :
    ∀ {vs : List Value} {i : Nat} {y : Value}, vs[i]? = some y →
      y.openMbCount ≤ Values.openMbCount vs
  | [], _, _, h => by simp at h
  | v :: vs, 0, y, h => by
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [Values.openMbCount]
      omega
  | v :: vs, i + 1, y, h => by
      simp only [List.getElem?_cons_succ] at h
      have ih := Values.openMbCount_le_of_getElem? h
      simp only [Values.openMbCount]
      omega

/-- A node read off a `⊥` has at most the open mutable borrows of the value. -/
theorem Read.openMbCount_le {u x : Value} {R : PathElems} (hr : Read u R x)
    (hb : PathElem.bot ∉ R) : x.openMbCount ≤ u.openMbCount := by
  induction hr with
  | base hP hv => subst hv; exact le_rfl
  | bot hv hP _ _ | deadMutBorrow hv hP _ _ | deadShrBorrow hv hP _ _ => subst hP; simp at hb
  | var hv hP _ ih | derefBox hv hP _ ih | derefMutBorrow hv hP _ ih
  | cyclicMutBorrow hv hP _ ih | pinnedMutBorrow hv hP _ ih | virtualMutLoan hv hP _ ih
  | fakeMutLoan hv hP _ ih | shrLoan hv hP _ ih | activatedResBorrow hv hP _ ih
  | resLoan hv hP _ ih | activatedResLoan hv hP _ ih | cyclicResLoan hv hP _ ih
  | ifThenElse hv hP _ ih =>
      subst hv hP
      have h := ih (by simpa using hb)
      simp only [Value.openMbCount]
      omega
  | fieldTuple hv hget hP _ ih | fieldAdt hv hget hP _ ih =>
      subst hv hP
      have h := ih (by simpa using hb)
      have hs := Values.openMbCount_le_of_getElem? hget
      simp only [Value.openMbCount]
      omega

/-- A write off a `⊥` replaces the open mutable borrows of the old node by those of the new one. -/
theorem Write.openMbCount_add {w w' nv old : Value} {P : PathElems} (hw : Write w P nv w')
    (hr : Read w P old) (hb : PathElem.bot ∉ P) :
    w'.openMbCount + old.openMbCount = w.openMbCount + nv.openMbCount := by
  induction hw generalizing old with
  | base hP hout =>
      subst hP hout
      have h := hr.det (.base rfl rfl)
      subst h
      omega
  | bot hv hP _ _ _ | deadMutBorrow hv hP _ _ _ | deadShrBorrow hv hP _ _ _ =>
      subst hP; simp at hb
  | var hv hP hout _ ih | derefBox hv hP hout _ ih
  | pinnedMutBorrow hv hP hout _ ih | cyclicMutBorrow hv hP hout _ ih
  | virtualMutLoan hv hP hout _ ih | fakeMutLoan hv hP hout _ ih
  | shrLoan hv hP hout _ ih
  | activatedResBorrow hv hP hout _ ih | resLoan hv hP hout _ ih
  | activatedResLoan hv hP hout _ ih | cyclicResLoan hv hP hout _ ih
  | ifThenElse hv hP hout _ ih | derefMutBorrow hv hP hout _ ih =>
      subst hv hP hout
      have h := ih (hr.after_child rfl) (by simpa using hb)
      simp only [Value.openMbCount]
      omega
  | @fieldTuple v v_n out v_i v_i' vs i projs Pi hv hlookup hP hout _ ih =>
      subst hv hP hout
      have h := ih (hr.after_child hlookup) (by simpa using hb)
      have hs := Values.openMbCount_set (x := v_i') hlookup
      simp only [Value.openMbCount]
      omega
  | @fieldAdt v v_n out υ_f υ' T n cons αs τs υs ηs ζ φ f projs Pi hv hlookup hP hout _ ih =>
      subst hv hP hout
      have h := ih (hr.after_child hlookup) (by simpa using hb)
      have hs := Values.openMbCount_set (x := υ') hlookup
      simp only [Value.openMbCount]
      omega

/-- **WRAP decreases the measure**: wrapping, off a `⊥`, a node with a mutable borrow off a `⊥`
    removes at least one open mutable borrow. -/
theorem Write.openMbCount_wrap_lt {w w' u : Value} {P R : PathElems} {τ_b : BC.Ty}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {v : Value}
    (hw : Write w P (.bot (some u) τ_b) w') (hr : Read w P u) (hb : PathElem.bot ∉ P)
    (hR : Read u R (.mutBorrow ℓ α₀ α τ_p_0 τ_p v)) (hbR : PathElem.bot ∉ R) :
    w'.openMbCount < w.openMbCount := by
  have h1 := hw.openMbCount_add hr hb
  have h2 := hR.openMbCount_le hbR
  simp only [Value.openMbCount] at h1 h2
  omega

/-! ### The visible dead pins are kept by a write at an invisible position -/

/-- A mutable borrow obtained by a write strictly below a node was a mutable borrow with the
    same header. -/
theorem Write.mutBorrow_cons_back {y nv : Value} {e : PathElem} {S : PathElems}
    {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (h : Write y (e :: S) nv (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) :
    ∃ w₀, y = .mutBorrow ℓ α₀ α τ_p_0 τ_p w₀ := by
  cases h with
  | base hP _ => cases hP
  | derefMutBorrow hv _ hout _ =>
      cases hout
      exact ⟨_, hv⟩
  | _ => simp_all

/-- A path strictly above `π` does not extend `π`. -/
theorem Path.not_extends_of_above {π ρ : Path} {e : PathElem} {S : PathElems}
    (h : π.projs = ρ.projs ++ e :: S) :
    ∀ (e' : PathElem) (S' : PathElems), ρ ≠ π ++ (e' :: S') := by
  intro e' S' hρ
  have h' : ρ.projs = π.projs ++ e' :: S' := congrArg Path.projs hρ
  have hl := congrArg List.length h'
  have hl' := congrArg List.length h
  simp only [List.length_append, List.length_cons] at hl hl'
  omega

/-- **The visible dead pins are kept** by a write at an invisible pin path that does not write a
    dead mutable borrow and keeps the children of the replaced node. -/
theorem Env.DeadVisiblePinnedP.write_invisible {A : Lifetime → Prop} {Ω Ω' : Env} {π : Path}
    {root ov nv : Value} (h : Env.DeadVisiblePinnedP A Ω)
    (hl : Ω.lookup π.pos = some root) (hm : Read root π.projs ov) (hpa : root.PinAlong π.projs)
    (hw : EnvWrite Ω π nv Ω') (hc : ∀ e, ov.childAt e = nv.childAt e)
    (hnv : ¬ Ω.VisiblePath π)
    (hnmb : ∀ ℓ α₀ τ_p_0 τ_p v_c, nv ≠ .mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) :
    Env.DeadVisiblePinnedP A Ω' := by
  intro ρ ℓ α₀ τ_p_0 τ_p v_c hx hvis hcur hA
  have hnoself : ∀ (e : PathElem) (S : PathElems), π ≠ π ++ (e :: S) := by
    intro e S he
    have h' : π.projs = π.projs ++ e :: S := congrArg Path.projs he
    simp at h'
  have hπ' : ¬ Ω'.VisiblePath π := fun h' => hnv ((hw.visiblePath_iff π hnoself).mp h')
  have hcur' : ¬ Ω.OutsideCurFrame ρ := by
    unfold Env.OutsideCurFrame at hcur ⊢
    rwa [← hw.curFrame_bindings_length]
  rcases EnvWrite.keepPin_read_back hl hm hpa hw hc hx with ⟨_, he⟩ | hx₀ |
      ⟨e, S, y, hpos, hproj, hy, hwy, -⟩
  · exact hnmb ℓ α₀ τ_p_0 τ_p v_c he.symm
  · have hext : ∀ (e : PathElem) (S : PathElems), ρ ≠ π ++ (e :: S) := by
      intro e S he
      subst he
      exact hπ' ((hw.read_written.visiblePath_append (e :: S)).mp hvis).1
    exact h ρ ℓ α₀ τ_p_0 τ_p v_c hx₀ ((hw.visiblePath_iff ρ hext).mp hvis) hcur' hA
  · obtain ⟨w₀, rfl⟩ := hwy.mutBorrow_cons_back
    exact h ρ ℓ α₀ τ_p_0 τ_p w₀ hy
      ((hw.visiblePath_iff ρ (Path.not_extends_of_above hproj)).mp hvis) hcur' hA

/-! ### The pin premise at a `⊥` region (D1), environment form -/

/-- `P` reaches a `⊥` region (§3.0; deep D1, `reports/bc3-assess-g18.md` §4.1): it goes through
    the field `k` of an unanchored folded value read at `Q₀`, whose field type has a `⊥` at the
    structural path `Q`, and continues inside the field along `Q ++ R`, where `R` follows the
    recursion of `Forgettable` (structural steps and fake-mutable / shared loan contents). -/
def Value.BotRegionAlong (D : BC.DeclCtx) (root : Value) (P : PathElems) : Prop :=
  ∃ (Q₀ Q R : PathElems) (k : Nat) (T : String) (n : Nat) (αs? : Option AdtHeader)
    (τs : List BC.Ty) (vs : List Value) (ηs : List Lifetime) (φ : Bool) (T_d : BC.TypeDecl)
    (f u : Value) (τk A : BC.Ty),
    P = Q₀ ++ .field k :: (Q ++ R) ∧
    Read root Q₀ (.adt T n false αs? τs vs ηs none φ) ∧ D.HasTypeDecl T T_d ∧
    vs[k]? = some f ∧
    (T_d.fieldTypesExists n ((αs?.map Prod.fst).getD []) τs (ηs.map some))[k]? = some τk ∧
    BC.Ty.StructAt τk (PathElems.toBCS Q) (.bot A) ∧
    Read f Q u ∧ f.StructAlong Q ∧ u.ForgetRecAlong R

/-- **The pin premise at a `⊥` region** (D1, `reports/bc3-hcs-design-v17.md` §3.1 step 3): a dead
    mutable borrow at a `⊥` region of a well-formed value has its content typed at its promise. -/
theorem Value.WellFormed.pinPremise_of_botRegionAlong {D : BC.DeclCtx} (hD : D.WellFormed)
    {Δ : TyVarCtx} {Γ : BC.LftCtx} {Α : BC.LftSet} {allowDead : Bool} {root : Value}
    {P : PathElems} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {v_c : Value}
    (hwf : root.WellFormed D Δ Γ Α allowDead)
    (hr : Read root P (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c))
    (hreg : root.BotRegionAlong D P) : BC.Subtype D Δ.toBC Γ ∅ v_c.toBC τ_p := by
  obtain ⟨Q₀, Q, R, k, T, n, αs?, τs, vs, ηs, φ, T_d, f, u, τk, A, rfl, hK, hT, hf, hτk, hbot,
    hQ, hsQ, hsR⟩ := hreg
  have hKwf := hwf.read_at hK hD
  obtain ⟨T_d', hT', -, -, -, -, -, -, hlen, -, htyped, -⟩ := hKwf
  cases hT.unique hT'
  simp only [Bool.false_eq_true, if_false] at hlen htyped
  obtain ⟨hk, rfl⟩ := List.getElem?_eq_some_iff.mp hf
  obtain ⟨hk', hτeq⟩ := List.getElem?_eq_some_iff.mp hτk
  have hty := htyped trivial k hk hk'
  rw [hτeq] at hty
  have hKf : Read root (Q₀ ++ [.field k]) vs[k] :=
    hK.append (Read.cons_iff.mpr ⟨vs[k], by simp [Value.childAt, hk], .base rfl rfl⟩)
  have hfwf := ((hwf.read_at hKf hD).weak hD).toBCWF
  have hKu : Read root (Q₀ ++ .field k :: Q) u := by
    have h := hKf.append hQ
    simpa using h
  have hr' : Read root ((Q₀ ++ .field k :: Q) ++ R) (.mutBorrow ℓ α₀ none τ_p_0 τ_p v_c) := by
    simpa using hr
  obtain ⟨u', hu', hR⟩ := Read.split hr'
  cases Read.det hu' hKu
  exact HasType.pinPremise_of_botRegion hD hty hfwf hQ hsQ hbot hR hsR

/-! ### One step of the pass -/

/-- What a step of the fold's pin pass keeps: a reorganization in `Γ₀` keeping `sim_inv`, the BC
    view, the visible dead pins, the hidden lifetimes and the anchor pairs. -/
def Env.FoldPassStep (D : BC.DeclCtx) (Δ : TyVarCtx) (Γ₀ : BC.LftCtx) (A : Lifetime → Prop)
    (Ω Ω' : Env) : Prop :=
  Reorg D Δ Γ₀ Ω Γ₀ Ω' ∧ Env.SimInvariant D Δ Γ₀ [] Ω' ∧ Ω'.toBC = Ω.toBC ∧
    Env.DeadVisiblePinnedP A Ω' ∧ Ω'.hidden = Ω.hidden ∧ (∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors)

theorem Env.FoldPassStep.trans {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx}
    {A : Lifetime → Prop} {Ω Ω' Ω'' : Env} (h : Env.FoldPassStep D Δ Γ₀ A Ω Ω')
    (h' : Env.FoldPassStep D Δ Γ₀ A Ω' Ω'') : Env.FoldPassStep D Δ Γ₀ A Ω Ω'' :=
  ⟨h.1.trans h'.1, h'.2.1, h'.2.2.1.trans h.2.2.1, h'.2.2.2.1, h'.2.2.2.2.1.trans h.2.2.2.2.1,
    fun q => (h'.2.2.2.2.2 q).trans (h.2.2.2.2.2 q)⟩

/-- **PIN** (§3.0; §3.1 steps 2–3): pinning a dead mutable borrow at an invisible pin path, whose
    content is typed at its promise, is a step of the pass that removes one mutable borrow. -/
theorem fold_pass_pin {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ₀ : BC.LftCtx} {A : Lifetime → Prop}
    {Ω : Env} {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hinv : Env.SimInvariant D Δ Γ₀ [] Ω) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w))
    (hpa : root.PinAlong π_b.projs) (hnv : ¬ Ω.VisiblePath π_b)
    (hsub : BC.Subtype D Δ.toBC (Env.hctx Γ₀ Ω) ∅ w.toBC τ_p) :
    ∃ Ω', Env.FoldPassStep D Δ Γ₀ A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount := by
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w) := .base hl hrr
  obtain ⟨out, hwv⟩ := read_write_exists hrr (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w)
  have hw : EnvWrite Ω π_b (.pinnedMutBorrow ℓ α₀ none τ_p_0 τ_p w.toBC w)
      (Ω.update π_b.pos out) := .base hl hwv rfl
  obtain ⟨hr₁, hinv₁, hto₁⟩ :=
    hinv.pinDeadMutBorrow hget hrr hpa hsub hw (.inr fun h => hnv ⟨x, root, hget, h⟩)
  have hdvp₁ : Env.DeadVisiblePinnedP A (Ω.update π_b.pos out) :=
    hdvp.write_invisible hl hrr hpa hw pin_childAt hnv (fun _ _ _ _ _ h => by cases h)
  exact ⟨_, ⟨hr₁, hinv₁, hto₁, hdvp₁, EnvWrite.hidden_eq hw hr (by simp only [Value.hidden]),
    hw.anchors_iff_of_folds hr (by simp [Value.folds])⟩, EnvWrite.openMbCount_pin hget hrr hpa hw⟩

/-- The lifetimes of `A` are not frozen: `γ⃗` by `HideCtx`, the hidden ones by `hidden_wf`. -/
theorem HideCtx.not_frozen_of_hidden {Γ : BC.LftCtx} {γs : List Lifetime} {Ω : Env}
    (hh : HideCtx Γ γs) (hhw : Env.HiddenWf (hideBase Γ γs) Ω) {a : Lifetime}
    (ha : a ∈ γs ∨ a ∈ Ω.hidden) : a ∉ (hideBase Γ γs).frozen := by
  intro hf
  rcases ha with hγ | hh'
  · rw [hh.base_frozen] at hf
    exact (Finset.eq_empty_iff_forall_notMem.mp hh.notFrozen a)
      (Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hγ, hf⟩)
  · have h : a ∈ Ω.hidden.toFinset ∩ (hideBase Γ γs).lifetimes :=
      Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr hh', by simp [BC.LftCtx.lifetimes, hf]⟩
    rw [hhw.2.1] at h
    simp at h

/-- The pass's position facts at a borrow: the root binding, the read, and the pin path (a
    pinnable path enters no variable payload, since `var_frozen` would freeze `α₀`). -/
theorem fold_pass_root {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    {Ω : Env} (hh : HideCtx Γ γs) (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w))
    (hα₀ : α₀ ∈ γs ∨ α₀ ∈ Ω.hidden) (hpin : Ω.PinnablePath α₀ π_b) :
    ∃ x root, Ω.bindings[π_b.pos]? = some (.named x, root) ∧
      Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) ∧ root.PinAlong π_b.projs := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  have hvf : Env.VarPayloadsFrozen (hideBase Γ γs) Ω := hcons ▸ hinv.varFrozen
  have hnf := hh.not_frozen_of_hidden hhw hα₀
  obtain ⟨x, root, hget, hal⟩ := hpin
  have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
  have hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w) := by
    cases hr with
    | base hl' hr' =>
        rw [hl] at hl'
        cases hl'
        exact hr'
  have hvar : PathElem.var ∉ π_b.projs := hvf.envRead_no_var hr (fun hfz => hnf hfz.1)
  exact ⟨x, root, hget, hrr, Value.PinnableAlong.pinAlong hrr hal hvar⟩

/-! ### The selection: initial lifetimes unprotected after the fold (R6.1) -/

/-- `a` is protected after the fold hiding `γ⃗` (`reports/bc3-hcs-design-v17.md` R6.1): it is
    reached from a lifetime live in `kill(Γ, γ⃗)` along the anchor pairs of `Ω` whose upper end is
    hidden after the fold (hidden in `Ω` or in `γ⃗`). The fold adds no anchor pair, so this is
    `a ∈ prot(kill(Γ, γ⃗), Ω')` computed before the fold. -/
def Env.ProtAfterHide (Γ : BC.LftCtx) (γs : List Lifetime) (Ω : Env) (a : Lifetime) : Prop :=
  ∃ ζ ∈ (Γ.kill γs.toFinset).live, Relation.TransGen
    (fun ζ η => (ζ, η) ∈ Ω.anchors ∧ (η ∈ Ω.hidden ∨ η ∈ γs)) ζ a

theorem Env.protAfterHide_congr {Γ : BC.LftCtx} {γs : List Lifetime} {Ω Ω' : Env}
    (hhid : Ω'.hidden = Ω.hidden) (hanc : ∀ q, q ∈ Ω'.anchors ↔ q ∈ Ω.anchors) (a : Lifetime) :
    Ω'.ProtAfterHide Γ γs a ↔ Ω.ProtAfterHide Γ γs a := by
  unfold Env.ProtAfterHide
  simp only [hhid, hanc]

/-- **G-18** (`reports/bc3-hcs-design-v17.md` R6.1, `reports/bc3-assess-g18.md`): the pin premise
    of a dead mutable borrow of an outer frame, off every `⊥` region (deep D1 settles those,
    `Value.WellFormed.pinPremise_of_botRegionAlong`), whose hidden initial lifetime is protected
    before the fold and loses its protection at it (Lost). -/
theorem fold_pass_lost {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    {Ω : Env} (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hnv : ¬ Ω.VisiblePath π_b) (hpin : Ω.PinnablePath α₀ π_b) (hout : Ω.OutsideCurFrame π_b)
    (hhid : α₀ ∈ Ω.hidden) (hprot : α₀ ∈ Env.prot (hideBase Γ γs) Ω)
    (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hreg : ¬ root.BotRegionAlong D π_b.projs) :
    BC.Subtype D Δ.toBC (Env.hctx (hideBase Γ γs) Ω) ∅ w.toBC τ_p := by
  /- TODO(selfref): G-18 residue (bc3-assess-g18.md §3 (ii), §4.1), TRUE by reachability: an
     outer-frame dead MB with hidden, Lost `α₀` lies below a `⊥` region of a folded value (it came
     in by a callee give-back, forced to a `noEmptyLifetime` snapshot), and the `⊥` regions are
     settled by deep D1 (`hreg`). What is left is the positional fact that no such MB sits off
     every `⊥` region (no `⊥` on its chain of folded containers, or typed by a dead borrow in a
     header type argument); `sim_inv` does not state it, and no invariant carries the premise:
     FKS v1 covers only unprotected `α₀`, L7.2 gives only protection, E1 only the current
     frame. -/
  sorry

/-- **The residual steps of the pass** (`reports/bc3-hcs-design-v17.md` §3.0–§3.2, R6.2–R6.3), at
    a live borrow: WRAP at a `⊥` region; LOWER/NORM elsewhere, leaving the same borrow dead. The
    step keeps the pass's facts and does not add a mutable borrow outside a `⊥`; it removes one,
    or leaves the borrow at `π_b` dead, invisible and pinnable. -/
theorem fold_pass_residual {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hend : BC.Env.Endable D Δ.toBC Γ Ω.toBC) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    {π_b : Path} {x : String} {root : Value} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime}
    {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hget : Ω.bindings[π_b.pos]? = some (.named x, root))
    (hrr : Read root π_b.projs (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hpa : root.PinAlong π_b.projs)
    (hA : A α₀) (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hnv : ¬ Ω.VisiblePath π_b)
    (hpin : Ω.PinnablePath α₀ π_b) (hα : α ≠ none)
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S) :
    ∃ Ω_n, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω_n ∧
      Ω_n.openMbCount ≤ Ω.openMbCount ∧
      (Ω_n.openMbCount < Ω.openMbCount ∨ ∃ τ_p' w',
        EnvRead Ω_n π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p' w') ∧
        ¬ Ω_n.VisiblePath π_b ∧ Ω_n.PinnablePath α₀ π_b) := by
  /- TODO(selfref): the live residual cases of the pass, TRUE per v17.6 §3.0–§3.2, R6.2–R6.3:
     (1) WRAP (`⊥` region; §3.2 P-WRAP-F, R5.3, R6.2): `Env.WrapStepAtDepth` over a spine visible
         up to folded values (`Subtype.congr_of_toBC_eq`); missing: that variant, its data from
         the region (`c`'s Forgettable, `τ_b`, `Compat A (⊥ τ_b)`) and `ResKept` across the wrap,
         then `Env.SimInvariant.updateCur_retarget`; the borrow goes below the `⊥` (`<`);
     (2) LOWER / NORM (other region; §3.0, §3.1 step 2, R6.3): `Subtype.lowerFoldedHeader`, then
         Subtype-MutableBorrow at `π_b` to `β = ∅` with congruence above through folded fields
         (enclosing fold's bound dead; `Cross_NORM` for MBs in between); `sim_inv` by
         `updateCur_retarget`; the borrow at `π_b` becomes dead, invisible and pinnable, and the
         count does not grow. -/
  sorry

/-- **The dead case of the pass** (§3.1 steps 2–3): a dead mutable borrow at an invisible position
    pinnable for its initial lifetime `α₀ ∈ A` is pinned. At a `⊥` region the premise is D1
    (`Value.WellFormed.pinPremise_of_botRegionAlong`). -/
theorem fold_pass_dead {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) {A : Lifetime → Prop} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hend : BC.Env.Endable D Δ.toBC Γ Ω.toBC) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {τ_p_0 τ_p : BC.Ty} {w : Value}
    (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ none τ_p_0 τ_p w)) (hA : A α₀)
    (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hnv : ¬ Ω.VisiblePath π_b) (hpin : Ω.PinnablePath α₀ π_b) :
    ∃ Ω', Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount := by
  have hcons : Env.consAnonList [] Ω = Ω := by simp [Env.consAnonList]
  have hwf : Env.WellFormedAndLive D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.core.wellFormedAndLive
  obtain ⟨x, root, hget, hrr, hpa⟩ := fold_pass_root hh hinv hr (hAh α₀ hA) hpin
  by_cases hcur : π_b.pos < Ω.curFrame.bindings.length
  · -- current frame: the endable evidence of BC's `endable(Γ, Ω)`, carried from the root
    have hh₀ : HideCtx (hideBase Γ γs) [] := ⟨by simp, by simp, fun _ _ _ => by simp⟩
    have hall₀ : BC.Env.Endable D Δ.toBC (hideBase Γ γs) Ω.toBC := fun x τ hq =>
      BC.Ty.Endable.of_ctxLe hh.ctxLe_base hh.ctxLe_of_base (hend x τ hq)
    have hl : Ω.lookup π_b.pos = some root := by simp [Env.lookup, hget]
    have hρ : EnvRead Ω ⟨π_b.pos, []⟩ root := .base hl (.base rfl rfl)
    have hk := hinv.mutBorrow_killSetW_of_visible hh₀ hall₀ hρ
      ⟨x, root, hget, Value.visibleAlong_nil root⟩ hcur (by simp) hrr (.emptyDead rfl)
    rw [List.toFinset_nil, BC.LftCtx.killSet_empty] at hk
    exact fold_pass_pin hinv hdvp hget hrr hpa hnv hk
  have hhw : Env.HiddenWf (hideBase Γ γs) Ω := hcons ▸ hinv.hiddenWf
  by_cases hsubj : α₀ ∈ Ω.hidden.toFinset \ Env.prot (hideBase Γ γs) Ω ∨
      (Ω.OutsideCurFrame π_b ∧ α₀ ∉ (hideBase Γ γs).frozen ∪ Ω.hidden.toFinset)
  · -- a subject of `frozen_kill_steps`: its dead form is the premise
    have hfks : Env.FrozenKillStepsV1 D Δ (hideBase Γ γs) Ω := hcons ▸ hinv.frozenKillSteps.1
    exact fold_pass_pin hinv hdvp hget hrr hpa hnv
      ((hfks π_b ℓ α₀ none τ_p_0 τ_p w ⟨hr, hnv, hsubj, .inl rfl⟩).1 (.inl rfl))
  -- otherwise `α₀` is hidden and protected (`α₀ ∈ γ⃗` is live, hence not hidden: a subject)
  have hprot : α₀ ∈ Ω.hidden ∧ α₀ ∈ Env.prot (hideBase Γ γs) Ω := by
    have hnf := hh.not_frozen_of_hidden hhw (hAh α₀ hA)
    rcases hAh α₀ hA with hγ | hhid
    · exfalso
      have hnh : α₀ ∉ Ω.hidden := fun hx =>
        hhw.not_live α₀ hx (hh.base_live.mpr (hh.live (List.mem_toFinset.mpr hγ)))
      exact hsubj (.inr ⟨by unfold Env.OutsideCurFrame; omega, by simp [hnf, hnh]⟩)
    · refine ⟨hhid, ?_⟩
      by_contra hnp
      exact hsubj (.inl (Finset.mem_sdiff.mpr ⟨List.mem_toFinset.mpr hhid, hnp⟩))
  by_cases hreg : root.BotRegionAlong D π_b.projs
  · exact fold_pass_pin hinv hdvp hget hrr hpa hnv
      ((hwf.bindingsWf _ (List.mem_of_getElem? hget)).pinPremise_of_botRegionAlong hwf.declsWf
        hrr hreg)
  · -- G-18: outer frame, `α₀` hidden, protected before the fold and not after it
    exact fold_pass_pin hinv hdvp hget hrr hpa hnv
      (fold_pass_lost hinv hget hrr hpa hnv hpin (by unfold Env.OutsideCurFrame; omega) hprot.1
        hprot.2 hnp hreg)

/-- **One step of the pass** (§3.1–§3.2): a mutable borrow at an invisible position pinnable for
    its initial lifetime `α₀ ∈ A`, outside the value to fold, is pinned (dead), LOWERed/NORMed then
    pinned (live, region not `⊥`), or wrapped below a `⊥` (live, `⊥` region). Each step removes
    a mutable borrow not below a `⊥`. -/
theorem fold_pass_step {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) {A : Lifetime → Prop} {p : BC.Place} {Ω : Env}
    (hinv : Env.SimInvariant D Δ (hideBase Γ γs) [] Ω)
    (hend : BC.Env.Endable D Δ.toBC Γ Ω.toBC) (hdvp : Env.DeadVisiblePinnedP A Ω)
    (hAh : ∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden)
    {π_b : Path} {ℓ : LoanId} {α₀ : Lifetime} {α : Option Lifetime} {τ_p_0 τ_p : BC.Ty}
    {w : Value} (hr : EnvRead Ω π_b (.mutBorrow ℓ α₀ α τ_p_0 τ_p w)) (hA : A α₀)
    (hnp : ¬ Ω.ProtAfterHide Γ γs α₀) (hnv : ¬ Ω.VisiblePath π_b) (hpin : Ω.PinnablePath α₀ π_b)
    (hnU : ¬ ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S) :
    ∃ Ω', Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω' ∧ Ω'.openMbCount < Ω.openMbCount := by
  cases α with
  | none => exact fold_pass_dead hh hinv hend hdvp hAh hr hA hnp hnv hpin
  | some a =>
      obtain ⟨x, root, hget, hrr, hpa⟩ := fold_pass_root hh hinv hr (hAh α₀ hA) hpin
      obtain ⟨Ω_n, hstep, hle, hcase⟩ := fold_pass_residual hh hinv hend hdvp hAh hget hrr hpa hA
        hnp hnv hpin (by simp) hnU
      rcases hcase with hlt | ⟨τ_p', w', hr', hnv', hpin'⟩
      · exact ⟨Ω_n, hstep, hlt⟩
      · have hend' : BC.Env.Endable D Δ.toBC Γ Ω_n.toBC := by rw [hstep.2.2.1]; exact hend
        have hAh' : ∀ a, A a → a ∈ γs ∨ a ∈ Ω_n.hidden := by
          rw [hstep.2.2.2.2.1]; exact hAh
        have hnp' : ¬ Ω_n.ProtAfterHide Γ γs α₀ := by
          rw [Env.protAfterHide_congr hstep.2.2.2.2.1 hstep.2.2.2.2.2]; exact hnp
        obtain ⟨Ω', hstep', hlt⟩ :=
          fold_pass_dead hh hstep.2.1 hend' hstep.2.2.2.1 hAh' hr' hA hnp' hnv' hpin'
        exact ⟨Ω', hstep.trans hstep', by omega⟩

/-- **The fold's pin pass** (§3.1–§3.2), by induction on the number of mutable borrows not below
    a `⊥`: while a mutable borrow at an invisible position pinnable for its initial lifetime
    `α₀ ∈ A` lies outside the value to fold, take a step of the pass. -/
theorem fold_pass_aux {D : BC.DeclCtx} {Δ : TyVarCtx} {Γ : BC.LftCtx} {γs : List Lifetime}
    (hh : HideCtx Γ γs) (A : Lifetime → Prop) (p : BC.Place) :
    ∀ (n : Nat) (Ω : Env), Ω.openMbCount = n →
      Env.SimInvariant D Δ (hideBase Γ γs) [] Ω → BC.Env.Endable D Δ.toBC Γ Ω.toBC →
      Env.DeadVisiblePinnedP A Ω → (∀ a, A a → a ∈ γs ∨ a ∈ Ω.hidden) →
      ∃ Ω₁, Env.FoldPassStep D Δ (hideBase Γ γs) A Ω Ω₁ ∧
        Ω₁.FoldPassDone (fun a => A a ∧ ¬ Ω₁.ProtAfterHide Γ γs a)
          (fun π_b => ∀ π_U v, Place (hideBase Γ γs) Ω₁ p .mut v π_U →
          ∃ S : PathElems, π_b = π_U ++ S) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro Ω hn hinv hend hdvp hAh
  by_cases hdone : Ω.FoldPassDone (fun a => A a ∧ ¬ Ω.ProtAfterHide Γ γs a)
      (fun π_b => ∀ π_U v, Place (hideBase Γ γs) Ω p .mut v π_U → ∃ S : PathElems, π_b = π_U ++ S)
  · exact ⟨Ω, ⟨.refl, hinv, rfl, hdvp, rfl, fun _ => Iff.rfl⟩, hdone⟩
  · simp only [Env.FoldPassDone, not_forall] at hdone
    obtain ⟨π_b, ℓ, α₀, α, τ_p_0, τ_p, w, hr, ⟨hA, hnp⟩, hnv, hpin, hnU⟩ := hdone
    obtain ⟨Ω', hstep, hlt⟩ := fold_pass_step hh hinv hend hdvp hAh hr hA hnp hnv hpin
      (fun h => by
        obtain ⟨π_U, v, hpl, hn⟩ := hnU
        exact hn (h π_U v hpl))
    have hend' : BC.Env.Endable D Δ.toBC Γ Ω'.toBC := by rw [hstep.2.2.1]; exact hend
    have hAh' : ∀ a, A a → a ∈ γs ∨ a ∈ Ω'.hidden := by rw [hstep.2.2.2.2.1]; exact hAh
    obtain ⟨Ω₁, hstep₁, hdone₁⟩ :=
      ih _ (hn ▸ hlt) Ω' rfl hstep.2.1 hend' hstep.2.2.2.1 hAh'
    exact ⟨Ω₁, hstep.trans hstep₁, hdone₁⟩

end BorrowCheck.LLBCA

end
